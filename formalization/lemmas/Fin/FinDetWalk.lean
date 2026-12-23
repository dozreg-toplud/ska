import lemmas.Fin.FinDetTree
import lemmas.Total.ShapeRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The tree of a run of `+run-shape` (track FIN, run sixteen, task 1)

`FinDetTree.lean` takes a tree `Tr` of one run of `+run-shape` as a hypothesis.  Here the tree is a THEOREM of
the model: **`runShape_walk`**: under (S-STATIC) (`ShOK`, `SupOK`, of the totality track), from a goal with the
invariant of the totality track (`LazeOK`) and with `KeyFn` (the entries that are not soft have one sure need for
an identifier), a run of `runShape` that returns gives a tree `Tr env.need (env.pure · = some true) nm goal l` of
its result `l`, and `l` has `KeyFn` again.

`KeyFn` is the fact `+laze-copy` needs (`lazeCopy_agr`): it merges an entry of the first with the LAST entry of
the second at its identifier and drops the other entries of the second with that identifier.  It is kept by
every arm (`lazeSplit_key`, `lazeInto_key`, `lazeFrom_key`, `lazeCopy_key`, `lazeSect_key`, `lazePast_key`,
`lazePastIf_key`, `lazeBound_key`); `sofs.gen` only grows (`SofLe`).  Executed before the proof on the 191
compiles of the driver's log (row K16): 0 false.

The invariant of the totality track at the points between the steps comes from its theorems (`runShape_ret`,
`lazePast_ret`, ..) and the determinism of the monad (`sr_det`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

/-! ## 1. The monad -/

/-- A step that returns with `Q` (totality track) and its result. -/
theorem sr_det {α : Type} {m : SM LS α} {st : Comp.RSt LS} {Q : α → Comp.RSt LS → Prop} (h : SR m st Q)
    {a : α} {st' : Comp.RSt LS} (e : m st = some (a, st')) : Q a st' := by
  obtain ⟨a', st'', e', q⟩ := h
  rw [e'] at e
  cases e
  exact q

theorem shLift_inv {α : Type} {o : Option α} {st st1 : Comp.RSt LS} {a : α}
    (e : (shLiftS o : SM LS α) st = some (a, st1)) : o = some a ∧ st = st1 := by
  cases o with
  | none => cases e
  | some x => cases e; exact ⟨rfl, rfl⟩

/-! ## 2. `sofs.gen` grows; `KeyFn` -/

/-- `sofs.gen` grows. -/
def SofLe (s s' : LS) : Prop := ∀ o, sofsHas s o = true → sofsHas s' o = true

theorem SofLe.refl (s : LS) : SofLe s s := fun _ h => h

theorem SofLe.trans {a b c : LS} (h1 : SofLe a b) (h2 : SofLe b c) : SofLe a c := fun o h => h2 o (h1 o h)

theorem sofLe_put (s : LS) (i : Nat) : SofLe s (HoonSet.put s i) := by
  intro o h
  simp only [sofsHas, List.contains_iff_mem] at h ⊢
  exact (HoonSet.mem_put s i o).2 (Or.inr h)

theorem keyFn_mono {s s' : LS} {es : List (LazeEnt LS)} (h : SofLe s s') (k : KeyFn s es) : KeyFn s' es := by
  intro e1 h1 e2 h2 eo hs
  refine k e1 h1 e2 h2 eo ?_
  cases hc : sofsHas s e1.o with
  | false => rfl
  | true => rw [h _ hc] at hs; cases hs

theorem keyFn_nil (s : LS) : KeyFn s ([] : List (LazeEnt LS)) := fun _ h => nomatch h

/-- Entries made from the entries of `es` by a function of the sure need, the identifier kept. -/
theorem keyFn_map {sofs : LS} {es es' : List (LazeEnt LS)} (f : SureO LS → Option (SureO LS))
    (h : ∀ e' ∈ es', ∃ e ∈ es, e'.o = e.o ∧ f e.sure = some e'.sure) (k : KeyFn sofs es) : KeyFn sofs es' := by
  intro e1 h1 e2 h2 eo hs
  obtain ⟨a1, m1, o1, f1⟩ := h e1 h1
  obtain ⟨a2, m2, o2, f2⟩ := h e2 h2
  have := k a1 m1 a2 m2 (by rw [← o1, ← o2]; exact eo) (by rw [← o1]; exact hs)
  rw [this] at f1
  rw [f1] at f2
  exact Option.some.inj f2

/-- A new identifier in front. -/
theorem keyFn_cons {sofs : LS} {i : Nat} {w : LazeWay} {s : SureO LS} {es : List (LazeEnt LS)}
    (hf : ∀ e ∈ es, e.o ≠ i) (k : KeyFn sofs es) : KeyFn sofs (⟨i, w, s⟩ :: es) := by
  intro e1 h1 e2 h2 eo hs
  rcases List.mem_cons.1 h1 with rfl | h1 <;> rcases List.mem_cons.1 h2 with rfl | h2
  · rfl
  · exact absurd eo.symm (hf e2 h2)
  · exact absurd eo (hf e1 h1)
  · exact k e1 h1 e2 h2 eo hs

/-- The halves of the entries in `+laze-split` and `+laze-into`. -/
theorem halves_key {sofs : LS} (f : SureO LS → Option (SureO LS × SureO LS)) {es : List (LazeEnt LS)}
    {halves : List (List (LazeEnt LS) × List (LazeEnt LS))}
    (hm : es.mapM (fun e => (f e.sure).map fun (eh, et) => (lazeEntIf e.o e.way eh, lazeEntIf e.o e.way et)) =
      some halves) (k : KeyFn sofs es) :
    KeyFn sofs (halves.map Prod.fst).flatten ∧ KeyFn sofs (halves.map Prod.snd).flatten := by
  constructor
  · refine keyFn_map (fun s => (f s).map Prod.fst) (fun e' he' => ?_) k
    obtain ⟨hl, hhl, hin⟩ := List.mem_flatten.1 he'
    obtain ⟨hv, hhv, rfl⟩ := List.mem_map.1 hhl
    obtain ⟨e, he, hfe⟩ := RunSpec.mapM_mem hm hv hhv
    cases hf : f e.sure with
    | none => rw [hf] at hfe; cases hfe
    | some pr =>
      rw [hf] at hfe
      cases hfe
      obtain ⟨rfl, -⟩ := mem_entIf hin
      exact ⟨e, he, rfl, by rw [hf]; rfl⟩
  · refine keyFn_map (fun s => (f s).map Prod.snd) (fun e' he' => ?_) k
    obtain ⟨hl, hhl, hin⟩ := List.mem_flatten.1 he'
    obtain ⟨hv, hhv, rfl⟩ := List.mem_map.1 hhl
    obtain ⟨e, he, hfe⟩ := RunSpec.mapM_mem hm hv hhv
    cases hf : f e.sure with
    | none => rw [hf] at hfe; cases hfe
    | some pr =>
      rw [hf] at hfe
      cases hfe
      obtain ⟨rfl, -⟩ := mem_entIf hin
      exact ⟨e, he, rfl, by rw [hf]; rfl⟩

theorem lazeSplit_key {sofs : LS} {laz hed tel : Laze LS} (e : lazeSplit laz = some (hed, tel))
    (k : KeyFn sofs laz.ents) : KeyFn sofs hed.ents ∧ KeyFn sofs tel.ents := by
  unfold lazeSplit at e
  obtain ⟨⟨h, t⟩, hs, e⟩ := Option.bind_eq_some_iff.1 e
  simp only at e
  split at e
  · cases e; exact ⟨keyFn_nil _, keyFn_nil _⟩
  · obtain ⟨halves, hm, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact halves_key lazeSplitSure hm k

theorem lazeInto_key {sofs : LS} {a : Nat} {laz don rec : Laze LS} (e : lazeInto a laz = some (don, rec))
    (k : KeyFn sofs laz.ents) : KeyFn sofs don.ents ∧ KeyFn sofs rec.ents := by
  unfold lazeInto at e
  obtain ⟨⟨h, t⟩, hs, e⟩ := Option.bind_eq_some_iff.1 e
  simp only at e
  split at e
  · cases e; exact ⟨keyFn_nil _, keyFn_nil _⟩
  · obtain ⟨halves, hm, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact halves_key (lazeIntoSure a) hm k

theorem lazeFrom_key {sofs : LS} {ax : Nat} {laz l : Laze LS} (e : lazeFrom ax laz = some l)
    (k : KeyFn sofs laz.ents) : KeyFn sofs l.ents := by
  unfold lazeFrom at e
  obtain ⟨sur, hs, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨ents, hm, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  refine keyFn_map (fromSureS ax) (fun e' he' => ?_) k
  obtain ⟨e, he, hfe⟩ := RunSpec.mapM_mem hm e' he'
  obtain ⟨es, hes, hne⟩ := Option.bind_eq_some_iff.1 hfe
  simp only [lazeEntNe] at hne
  split at hne
  · cases hne
  · cases hne; exact ⟨e, he, rfl, hes⟩

theorem mergeEnt_o {sofs : LS} {sec : List (LazeEnt LS)} {en e' : LazeEnt LS}
    (h : lazeMergeEnt sofs sec en = some e') : e'.o = en.o := by
  unfold lazeMergeEnt at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · simp only [lazeEntNe] at h
        split at h
        · cases h
        · cases h; rfl

theorem mergeEnt_det {sofs : LS} {sec : List (LazeEnt LS)} {en1 en2 e1' e2' : LazeEnt LS} (eo : en1.o = en2.o)
    (es : en1.sure = en2.sure) (hsf : sofsHas sofs en1.o = false) (h1 : lazeMergeEnt sofs sec en1 = some e1')
    (h2 : lazeMergeEnt sofs sec en2 = some e2') : e1'.sure = e2'.sure := by
  unfold lazeMergeEnt at h1 h2
  rw [if_neg (by simp [hsf])] at h1
  rw [if_neg (by rw [← eo]; simp [hsf])] at h2
  rw [← eo] at h2
  cases hl : lastE sec en1.o with
  | none => rw [hl] at h1 h2; cases h1; cases h2; exact es
  | some m =>
    rw [hl] at h1 h2
    simp only at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · simp only [lazeEntNe] at h1 h2
        split at h1
        · cases h1
        · split at h2
          · cases h2
          · cases h1; cases h2; simp [es]

/-- **`+laze-copy` keeps `KeyFn`.** -/
theorem lazeCopy_key {sofs : LS} {l1 l2 l : Laze LS} (e : lazeCopy sofs l1 l2 = some l)
    (k1 : KeyFn sofs l1.ents) (k2 : KeyFn sofs l2.ents) : KeyFn sofs l.ents := by
  unfold lazeCopy at e
  simp only at e
  split at e
  · cases e; exact k1
  · split at e
    · cases e; exact k2
    · obtain ⟨merged, hm, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      have hmer : ∀ e' ∈ merged, ∃ en ∈ l1.ents, lazeMergeEnt sofs l2.ents en = some e' :=
        fun e' he' => RunSpec.mapM_mem hm e' he'
      have cross : ∀ e1 ∈ merged, ∀ e2 ∈ l2.ents.filter (fun e =>
          !((l1.ents.any fun x => x.o == e.o) && !sofsHas sofs e.o)), e1.o = e2.o → sofsHas sofs e1.o = false →
          False := by
        intro e1 h1 e2 h2 eo hsf
        obtain ⟨a1, m1, f1⟩ := hmer e1 h1
        have o1 := mergeEnt_o f1
        obtain ⟨m2, hk⟩ := List.mem_filter.1 h2
        have hany : (l1.ents.any fun x => x.o == e2.o) = true :=
          List.any_eq_true.2 ⟨a1, m1, by rw [← o1, eo]; exact beq_self_eq_true _⟩
        have hs2 : sofsHas sofs e2.o = false := by rw [← eo]; exact hsf
        rw [hany, hs2] at hk
        cases hk
      intro e1 h1 e2 h2 eo hsf
      rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
      · obtain ⟨a1, m1, f1⟩ := hmer e1 h1
        obtain ⟨a2, m2, f2⟩ := hmer e2 h2
        have o1 := mergeEnt_o f1
        have o2 := mergeEnt_o f2
        have eoa : a1.o = a2.o := by rw [← o1, ← o2]; exact eo
        have hsa : sofsHas sofs a1.o = false := by rw [← o1]; exact hsf
        exact mergeEnt_det eoa (k1 a1 m1 a2 m2 eoa hsa) hsa f1 f2
      · exact (cross e1 h1 e2 h2 eo hsf).elim
      · exact (cross e2 h2 e1 h1 eo.symm (by rw [← eo]; exact hsf)).elim
      · exact k2 e1 (List.mem_filter.1 h1).1 e2 (List.mem_filter.1 h2).1 eo hsf

theorem lazePast_key {env : ShapeEnv} {laz l : Laze LS} {nom : Nomm} {st st' : Comp.RSt LS}
    (ok : LazeOK st.idg laz) (k : KeyFn st.sofs laz.ents) (e : lazePast env laz nom st = some (l, st')) :
    KeyFn st'.sofs l.ents ∧ st'.sofs = st.sofs := by
  unfold lazePast at e
  split at e
  · cases e; exact ⟨k, rfl⟩
  · obtain ⟨hh, st1, e1, e2⟩ := smInv e
    clear e
    have es := (shLift_inv e1).2
    subst es
    split at e2
    · cases e2; exact ⟨k, rfl⟩
    · have e' : some ((⟨SureO.bunt, ⟨st.idg, [], laz.sure⟩ :: laz.ents⟩ : Laze LS),
          ({ st with idg := st.idg + 1 } : Comp.RSt LS)) = some (l, st') := e2
      cases e'
      exact ⟨keyFn_cons (fun en hen => Nat.ne_of_lt (ok.ent en hen).2.2) k, rfl⟩

theorem lazePastIf_key {env : ShapeEnv} {laz l : Laze LS} {nom : Nomm} {st st' : Comp.RSt LS}
    (ok : LazeOK st.idg laz) (k : KeyFn st.sofs laz.ents) (e : lazePastIf env laz nom st = some (l, st')) :
    KeyFn st'.sofs l.ents ∧ st'.sofs = st.sofs := by
  unfold lazePastIf at e
  obtain ⟨keep, st1, e1, e2⟩ := smInv e
  clear e
  have es : st = st1 := by
    split at e1
    · exact (shLift_inv e1).2
    · cases e1; rfl
  subst es
  split at e2
  · cases e2; exact ⟨k, rfl⟩
  · obtain ⟨i, st2, e3, e4⟩ := smInv e2
    clear e2
    cases e3
    obtain ⟨en, st3, he, e5⟩ := smInv e4
    clear e4
    obtain ⟨he, es⟩ := shLift_inv he
    subst es
    cases e5
    simp only [lazeEntNe] at he
    split at he
    · cases he
    · cases he
      exact ⟨keyFn_cons (fun en hen => Nat.ne_of_lt (ok.ent en hen).2.2) k, rfl⟩

theorem lazeBound_key {sofs : LS} {i : Nat} {lf : Laze LS} (ok : LazeOK i lf) (k : KeyFn sofs lf.ents) :
    KeyFn sofs (lazeBound i lf).ents := by
  unfold lazeBound lazeEntIf
  split
  · simpa using k
  · exact keyFn_cons (fun en hen => Nat.ne_of_lt (ok.ent en hen).2.2) k

theorem lazeSect_key {l0 l1 l : Laze LS} {st st' : Comp.RSt LS} (ok0 : LazeOK st.idg l0)
    (ok1 : LazeOK st.idg l1) (hd : ∀ e0 ∈ l0.ents, ∀ e1 ∈ l1.ents, e0.o ≠ e1.o) (k0 : KeyFn st.sofs l0.ents)
    (k1 : KeyFn st.sofs l1.ents) (e : lazeSect l0 l1 st = some (l, st')) :
    KeyFn st'.sofs l.ents ∧ st'.sofs = st.sofs := by
  have e' : some ((⟨SureO.bunt, lazeSide st.idg true st.idg l0 ++ lazeSide st.idg false (st.idg + 1) l1⟩ :
      Laze LS), ({ idg := st.idg + 1 + 1, sofs := st.sofs } : Comp.RSt LS)) = some (l, st') := e
  cases e'
  refine ⟨?_, rfl⟩
  intro e1 h1 e2 h2 eo hs
  rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
  · rcases Formalization.SkaModel.Total.mem_side h1 with ⟨a1, -, s1, -⟩ | ⟨x1, m1, a1, -, s1⟩ <;>
      rcases Formalization.SkaModel.Total.mem_side h2 with ⟨a2, -, s2, -⟩ | ⟨x2, m2, a2, -, s2⟩
    · rw [s1, s2]
    · have := (ok0.ent x2 m2).2.2; exfalso; omega
    · have := (ok0.ent x1 m1).2.2; exfalso; omega
    · rw [s1, s2]; exact k0 x1 m1 x2 m2 (by omega) (by rw [← a1]; exact hs)
  · rcases Formalization.SkaModel.Total.mem_side h1 with ⟨a1, -, s1, -⟩ | ⟨x1, m1, a1, -, s1⟩ <;>
      rcases Formalization.SkaModel.Total.mem_side h2 with ⟨a2, -, s2, -⟩ | ⟨x2, m2, a2, -, s2⟩
    · exfalso; omega
    · have := (ok1.ent x2 m2).2.2; exfalso; omega
    · have := (ok0.ent x1 m1).2.2; exfalso; omega
    · exact absurd (by omega) (hd x1 m1 x2 m2)
  · rcases Formalization.SkaModel.Total.mem_side h1 with ⟨a1, -, s1, -⟩ | ⟨x1, m1, a1, -, s1⟩ <;>
      rcases Formalization.SkaModel.Total.mem_side h2 with ⟨a2, -, s2, -⟩ | ⟨x2, m2, a2, -, s2⟩
    · exfalso; omega
    · have := (ok0.ent x2 m2).2.2; exfalso; omega
    · have := (ok1.ent x1 m1).2.2; exfalso; omega
    · exact absurd (by omega) (hd x2 m2 x1 m1)
  · rcases Formalization.SkaModel.Total.mem_side h1 with ⟨a1, -, s1, -⟩ | ⟨x1, m1, a1, -, s1⟩ <;>
      rcases Formalization.SkaModel.Total.mem_side h2 with ⟨a2, -, s2, -⟩ | ⟨x2, m2, a2, -, s2⟩
    · rw [s1, s2]
    · have := (ok1.ent x2 m2).2.2; exfalso; omega
    · have := (ok1.ent x1 m1).2.2; exfalso; omega
    · rw [s1, s2]; exact k1 x1 m1 x2 m2 (by omega) (by rw [← a1]; exact hs)

/-! ## 3. The pieces of the walk -/

/-- The bell is flagged pure. -/
def PureE (env : ShapeEnv) (b : Bell) : Prop := env.pure b = some true

/-- **What the walk gives for a sub-run**: the tree `T` of its result, `KeyFn` of the result, `sofs.gen` grown. -/
def WalkOK (T : GoalS LS → Laze LS → Prop) (r : GoalS LS → SM LS (Laze LS)) : Prop :=
  ∀ (g : GoalS LS) (st : Comp.RSt LS) (l : Laze LS) (st' : Comp.RSt LS), LazeOK st.idg (simpleS g) →
    KeyFn st.sofs (simpleS g).ents → r g st = some (l, st') →
    T g l ∧ KeyFn st'.sofs l.ents ∧ SofLe st.sofs st'.sofs

theorem relV_simple {g : GoalS LS} {v v' : Noun} (h : AgrL (simpleS g) v v') : RelV g v v' := by
  cases g with
  | pick => exact relV_eq (agrL_this.1 h)
  | done => exact agrL_this.1 h
  | next l => exact h

theorem relV_pick_cell (a b a' b' : Noun) :
    RelV (GoalS.pick : GoalS LS) (Noun.cell a b) (Noun.cell a' b') :=
  ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, ⟨fun h => (nomatch h), fun h => (nomatch h)⟩⟩

theorem stop_of_not_dyn {t : Nat} (h : hintDynamic t = false) : stopTag t = false := by
  cases hs : stopTag t with
  | false => rfl
  | true =>
    have : hintDynamic t = true := by
      simp only [stopTag, Bool.or_eq_true, decide_eq_true_eq] at hs
      simp only [hintDynamic, Bool.or_eq_true, decide_eq_true_eq]
      rcases hs with (((h1 | h1) | h1) | h1) | h1 <;> simp [h1]
    rw [this] at h
    cases h

/-- `+laze-copy` at the end of a node. -/
theorem copy_walk {n1 n2 : Nat} {l1 l2 l : Laze LS} {st st' : Comp.RSt LS} (ok1 : LazeOK n1 l1)
    (ok2 : LazeOK n2 l2) (k1 : KeyFn st.sofs l1.ents) (k2 : KeyFn st.sofs l2.ents)
    (e : lazeCopyM l1 l2 st = some (l, st')) :
    (∀ x y, AgrL l x y → AgrL l1 x y ∧ AgrL l2 x y) ∧ KeyFn st'.sofs l.ents ∧ st = st' := by
  obtain ⟨ec, es⟩ := lazeCopyM_eq e
  subst es
  exact ⟨fun x y h => lazeCopy_agr ec ok1.sure.1 ok2.sure.1 (fun en he => (ok1.ent en he).1.1)
    (fun en he => (ok2.ent en he).1.1) k2 h, lazeCopy_key ec k1 k2, rfl⟩

/-- The entry of a soft call: a new identifier, into `sofs.gen`. -/
theorem softEnt_inv {α : Type} {ned : NeedOrd} {st : Comp.RSt LS} {k : LazeEnt LS → SM LS α}
    {res : α × Comp.RSt LS}
    (e : (do let j ← idS; putSofs j; let e ← shLiftS (lazeEntNe ⟨j, [], ⟨ned, HoonSet.empty⟩⟩); k e : SM LS α) st =
      some res) :
    k ⟨st.idg, [], ⟨ned, HoonSet.empty⟩⟩ ⟨st.idg + 1, HoonSet.put st.sofs st.idg⟩ = some res := by
  obtain ⟨j, s1, ej, ea⟩ := smInv e
  cases ej
  obtain ⟨u, s2, eu, eb⟩ := smInv ea
  cases eu
  obtain ⟨en, s3, ene, ec⟩ := smInv eb
  obtain ⟨ene', es3⟩ := shLift_inv ene
  subst es3
  simp only [lazeEntNe] at ene'
  split at ene'
  · cases ene'
  · cases ene'; exact ec

/-- Two sub-runs from goals with no entry, `+laze-past` between them, `+laze-copy`. -/
theorem bin_walk {env : ShapeEnv} {p : Nomm} {r1 r2 : GoalS LS → SM LS (Laze LS)}
    {T1 T2 : GoalS LS → Laze LS → Prop} {g1 g2 : GoalS LS} {st st' : Comp.RSt LS} {l : Laze LS}
    (hh : ∃ b, hinted env.pure p = some b) (o1 : RunOK r1) (o2 : RunOK r2) (w1 : WalkOK T1 r1)
    (w2 : WalkOK T2 r2) (hg1 : ∀ n, LazeOK n (simpleS g1)) (hg2 : ∀ n, LazeOK n (simpleS g2))
    (n1 : (simpleS g1).ents = []) (n2 : (simpleS g2).ents = [])
    (e : (do let l2 ← r2 g2; let l2 ← lazePast env l2 p; let l1 ← r1 g1; lazeCopyM l1 l2 : SM LS (Laze LS)) st =
      some (l, st')) :
    ∃ l1 l2, T1 g1 l1 ∧ T2 g2 l2 ∧ (∀ x y, AgrL l x y → AgrL l1 x y) ∧ (∀ x y, AgrL l x y → AgrL l2 x y) ∧
      KeyFn st'.sofs l.ents ∧ SofLe st.sofs st'.sofs := by
  obtain ⟨l2, s1, e1, ea⟩ := smInv e
  obtain ⟨m1, ok2, -⟩ := sr_det (o2 g2 st (hg2 _)) e1
  obtain ⟨t2, k2, f1⟩ := w2 g2 st l2 s1 (hg2 _) (by rw [n2]; exact keyFn_nil _) e1
  obtain ⟨l2', s2, e2, eb⟩ := smInv ea
  obtain ⟨m2, ok2', -⟩ := sr_det (lazePast_ret ok2 hh) e2
  obtain ⟨k2', f2⟩ := lazePast_key ok2 k2 e2
  obtain ⟨l1, s3, e3, ec⟩ := smInv eb
  obtain ⟨m3, ok1, -⟩ := sr_det (o1 g1 s2 (hg1 _)) e3
  obtain ⟨t1, k1, f3⟩ := w1 g1 s2 l1 s3 (hg1 _) (by rw [n1]; exact keyFn_nil _) e3
  obtain ⟨ag, kk, es⟩ := copy_walk ok1 ok2' k1 (keyFn_mono f3 k2') ec
  subst es
  exact ⟨l1, l2, t1, t2, fun x y h => (ag x y h).1, fun x y h => lazePast_agr e2 (ag x y h).2, kk,
    fun o h => f3 o (by rw [f2]; exact f1 o h)⟩

/-- The two halves of a goal (a cell under `%next`, the case `%10`). -/
theorem split_walk {env : ShapeEnv} {x y : Nomm} {r1 r2 : GoalS LS → SM LS (Laze LS)}
    {T1 T2 : GoalS LS → Laze LS → Prop} {hed tel : Laze LS} {st st' : Comp.RSt LS} {l : Laze LS}
    (okh : LazeOK st.idg hed) (okt : LazeOK st.idg tel) (kh : KeyFn st.sofs hed.ents)
    (kt : KeyFn st.sofs tel.ents) (hx : ∃ b, hinted env.pure x = some b) (hy : ∃ b, hinted env.pure y = some b)
    (o1 : RunOK r1) (o2 : RunOK r2) (w1 : WalkOK T1 r1) (w2 : WalkOK T2 r2)
    (e : (do
      let hed ← lazePast env hed x
      let l2 ← r2 (GoalS.next tel)
      let l2 ← lazePast env l2 y
      let l1 ← r1 (GoalS.next hed)
      lazeCopyM l1 l2 : SM LS (Laze LS)) st = some (l, st')) :
    ∃ hed' l1 l2, T1 (GoalS.next hed') l1 ∧ T2 (GoalS.next tel) l2 ∧ (∀ a b, AgrL hed' a b → AgrL hed a b) ∧
      (∀ a b, AgrL l a b → AgrL l1 a b) ∧ (∀ a b, AgrL l a b → AgrL l2 a b) ∧
      KeyFn st'.sofs l.ents ∧ SofLe st.sofs st'.sofs := by
  obtain ⟨hed', s1, e1, ea⟩ := smInv e
  obtain ⟨m1, okh', -⟩ := sr_det (lazePast_ret okh hx) e1
  obtain ⟨kh', f1⟩ := lazePast_key okh kh e1
  obtain ⟨l2, s2, e2, eb⟩ := smInv ea
  have okt1 : LazeOK s1.idg tel := okt.mono m1
  obtain ⟨m2, ok2, -⟩ := sr_det (o2 (GoalS.next tel) s1 okt1) e2
  obtain ⟨t2, k2, f2⟩ := w2 (GoalS.next tel) s1 l2 s2 okt1 (by rw [f1]; exact kt) e2
  obtain ⟨l2', s3, e3, ec⟩ := smInv eb
  obtain ⟨m3, ok2', -⟩ := sr_det (lazePast_ret ok2 hy) e3
  obtain ⟨k2', f3⟩ := lazePast_key ok2 k2 e3
  obtain ⟨l1, s4, e4, ed⟩ := smInv ec
  have okh3 : LazeOK s3.idg hed' := okh'.mono (by omega)
  obtain ⟨m4, ok1, -⟩ := sr_det (o1 (GoalS.next hed') s3 okh3) e4
  obtain ⟨t1, k1, f4⟩ := w1 (GoalS.next hed') s3 l1 s4 okh3 (keyFn_mono (by rw [f3]; exact f2) kh') e4
  obtain ⟨ag, kk, es⟩ := copy_walk ok1 ok2' k1 (keyFn_mono f4 k2') ed
  subst es
  exact ⟨hed', l1, l2, t1, t2, fun a b h => lazePast_agr e1 h, fun a b h => (ag a b h).1,
    fun a b h => lazePast_agr e3 (ag a b h).2, kk,
    fun o h => f4 o (by rw [f3]; exact f2 o (by rw [f1]; exact h))⟩

/-- The branches of a `%6` under a goal with no entry. -/
theorem six_walk {rp rq rr : GoalS LS → SM LS (Laze LS)} {Tp Tq Tx : GoalS LS → Laze LS → Prop}
    {gb : GoalS LS} {st st' : Comp.RSt LS} {l : Laze LS} (hgb : (simpleS gb).ents = [])
    (hok : LazeOK st.idg (simpleS gb)) (op : RunOK rp) (oq : RunOK rq) (ox : RunOK rr) (wp : WalkOK Tp rp)
    (wq : WalkOK Tq rq) (wx : WalkOK Tx rr) (e : sixBranch rp rq rr gb st = some (l, st')) :
    ∃ lc l0 l1, Tp GoalS.pick lc ∧ Tq gb l0 ∧ Tx gb l1 ∧ (∀ x y, AgrL l x y → AgrL lc x y) ∧
      (∀ x y, AgrL l x y → AgrL l0 x y) ∧ (∀ x y, AgrL l x y → AgrL l1 x y) ∧
      KeyFn st'.sofs l.ents ∧ SofLe st.sofs st'.sofs := by
  unfold sixBranch at e
  obtain ⟨l1, s1, e1, ea⟩ := smInv e
  obtain ⟨m1, ok1, old1⟩ := sr_det (ox gb st hok) e1
  obtain ⟨t1, k1, f1⟩ := wx gb st l1 s1 hok (by rw [hgb]; exact keyFn_nil _) e1
  rw [hgb] at old1
  obtain ⟨l0, s2, e2, eb⟩ := smInv ea
  obtain ⟨m2, ok0, old0⟩ := sr_det (oq gb s1 (hok.mono m1)) e2
  obtain ⟨t0, k0, f2⟩ := wq gb s1 l0 s2 (hok.mono m1) (by rw [hgb]; exact keyFn_nil _) e2
  rw [hgb] at old0
  obtain ⟨lz, s3, e3, ec⟩ := smInv eb
  have hd : ∀ x0 ∈ l0.ents, ∀ x1 ∈ l1.ents, x0.o ≠ x1.o := fun x0 h0 x1 h1 => by
    have a := old_nil (old0 x0 h0)
    have b := (ok1.ent x1 h1).2.2
    omega
  obtain ⟨m3, oklz, -⟩ := sr_det (lazeSect_ret ok0 (ok1.mono m2) hd) e3
  obtain ⟨klz, f3⟩ := lazeSect_key ok0 (ok1.mono m2) hd k0 (keyFn_mono f2 k1) e3
  obtain ⟨lc, s4, e4, ed⟩ := smInv ec
  obtain ⟨m4, okc, -⟩ := sr_det (op GoalS.pick s3 (lazeOK_this _)) e4
  obtain ⟨tc, kc, f4⟩ := wp GoalS.pick s3 lc s4 (lazeOK_this _) (keyFn_nil _) e4
  obtain ⟨ag, kk, es⟩ := copy_walk okc oklz kc (keyFn_mono f4 klz) ed
  subst es
  exact ⟨lc, l0, l1, tc, t0, t1, fun x y h => (ag x y h).1, fun x y h => (lazeSect_agr e3 (ag x y h).2).1,
    fun x y h => (lazeSect_agr e3 (ag x y h).2).2, kk, fun o h => f4 o (by rw [f3]; exact f2 o (f1 o h))⟩

/-- The body of a hint (`+laze-past-if`, the sub-run, a new identifier), then `k`. -/
theorem hint_walk {env : ShapeEnv} {q : Nomm} {r : GoalS LS → SM LS (Laze LS)} {T : GoalS LS → Laze LS → Prop}
    {gl : Laze LS} {st : Comp.RSt LS} {α : Type} {k : Laze LS → Nat → SM LS α} {res : α × Comp.RSt LS}
    (hg : LazeOK st.idg gl) (kg : KeyFn st.sofs gl.ents) (hs : SndS env q) (o : RunOK r) (w : WalkOK T r)
    (e : (do let gol ← lazePastIf env gl q; let lf ← r (GoalS.next gol); let i ← idS; k lf i : SM LS α) st =
      some res) :
    ∃ (gol lf : Laze LS) (st2 : Comp.RSt LS), T (GoalS.next gol) lf ∧ (∀ x y, AgrL gol x y → AgrL gl x y) ∧ LazeOK st2.idg lf ∧
      KeyFn st2.sofs lf.ents ∧ SofLe st.sofs st2.sofs ∧ st.idg ≤ st2.idg ∧
      k lf st2.idg ⟨st2.idg + 1, st2.sofs⟩ = some res := by
  obtain ⟨gol, s1, e1, ea⟩ := smInv e
  obtain ⟨m1, okg, -⟩ := sr_det (lazePastIf_ret hg hs) e1
  obtain ⟨kg', f1⟩ := lazePastIf_key hg kg e1
  obtain ⟨lf, s2, e2, eb⟩ := smInv ea
  obtain ⟨m2, okf, -⟩ := sr_det (o (GoalS.next gol) s1 okg) e2
  obtain ⟨t, kf, f2⟩ := w (GoalS.next gol) s1 lf s2 okg kg' e2
  obtain ⟨i, s3, e3, ec⟩ := smInv eb
  cases e3
  exact ⟨gol, lf, s2, t, fun x y h => lazePastIf_agr e1 h, okf, kf, fun o h => f2 o (by rw [f1]; exact h),
    by omega, ec⟩

theorem slot_one (x : Noun) : slot? 1 x = some x := by cases x <;> rfl

/-! ## 4. The walk -/

/-- **What the walk takes of the constants of `+mean-konst`** (run twenty-one): where the environment says that
`+mean-konst` gives a constant for a bell, the arm returns one product on every trap that fits the bell (the
first branch of `MeanCl`).  A semantic premise of the environment: at the table read off a state of the pokes it
is `meanKonstF_static` (`konOK_tabX`, `FinDetPoke.lean`). -/
def KonOK (env : ShapeEnv) : Prop :=
  ∀ b, env.konst b = some true →
    ∃ v, ∀ x, SkaModel.Fits b.less x → Mink libT (A 0) [] x b.fol (Tone.zero v)

/-- **The tree of a run of `+run-shape`.** -/
theorem runShape_walk (env : ShapeEnv) (hkon : KonOK env) : ∀ (nm : Nomm) (sup : Option Nomm), ShOK env nm →
    Formalization.SkaModel.Total.SupOK env sup →
    WalkOK (fun g l => Tr env.need (PureE env) nm g l) (runShape (S := LS) env sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hs hsup goal st l st' hg kg e
    have op := runShape_ret env p sup hs.1 hsup
    have oq := runShape_ret env q sup hs.2 hsup
    have wp := ihp sup hs.1 hsup
    have wq := ihq sup hs.2 hsup
    cases goal with
    | pick =>
      rw [runShape] at e
      obtain ⟨l1, l2, t1, t2, a1, a2, kk, ff⟩ := bin_walk (g1 := GoalS.next noneL) (g2 := GoalS.next noneL)
        hs.1.hinted op oq wp wq (fun n => lazeOK_none n) (fun n => lazeOK_none n) rfl rfl e
      exact ⟨Tr.cons (hed := noneL) (tel := noneL) (fun a a' b b' _ _ => relV_pick_cell a b a' b') t1 t2 a1 a2,
        kk, ff⟩
    | done =>
      rw [runShape] at e
      unfold consNext at e
      obtain ⟨⟨hed, tel⟩, s0, e0, ea⟩ := smInv e
      obtain ⟨es, es0⟩ := shLift_inv e0
      subst es0
      obtain ⟨a, b, es', okh, okt, -, -⟩ := lazeSplit_ret (lazeOK_this st.idg)
      rw [es] at es'
      cases es'
      obtain ⟨kh, kt⟩ := lazeSplit_key (sofs := st.sofs) es (keyFn_nil _)
      obtain ⟨hed', l1, l2, t1, t2, ah, a1, a2, kk, ff⟩ :=
        split_walk okh okt kh kt hs.2.hinted hs.1.hinted op oq wp wq ea
      exact ⟨Tr.cons (fun a a' b b' h1 h2 => agrL_this.1 (lazeSplit_agr es (ah _ _ h1) h2)) t1 t2 a1 a2, kk, ff⟩
    | next laz =>
      rw [runShape] at e
      unfold consNext at e
      obtain ⟨⟨hed, tel⟩, s0, e0, ea⟩ := smInv e
      obtain ⟨es, es0⟩ := shLift_inv e0
      subst es0
      obtain ⟨a, b, es', okh, okt, -, -⟩ := lazeSplit_ret (laz := laz) hg
      rw [es] at es'
      cases es'
      obtain ⟨kh, kt⟩ := lazeSplit_key es kg
      obtain ⟨hed', l1, l2, t1, t2, ah, a1, a2, kk, ff⟩ :=
        split_walk okh okt kh kt hs.2.hinted hs.1.hinted op oq wp wq ea
      exact ⟨Tr.cons (fun a a' b b' h1 h2 => lazeSplit_agr es (ah _ _ h1) h2) t1 t2 a1 a2, kk, ff⟩
  | n0 ax =>
    intro sup hs hsup goal st l st' hg kg e
    rw [runShape] at e
    split at e
    · rename_i h0
      cases e
      subst h0
      exact ⟨Tr.n0 (fun x y _ => Or.inl ⟨rfl, rfl⟩), keyFn_nil _, SofLe.refl _⟩
    · split at e
      · rename_i h0 h1
        cases e
        subst h1
        exact ⟨Tr.n0 (fun x y h => Or.inr ⟨x, y, slot_one x, slot_one y, relV_simple h⟩), kg, SofLe.refl _⟩
      · obtain ⟨el, es⟩ := shLift_inv e
        subst es
        refine ⟨Tr.n0 (fun x y h => ?_), lazeFrom_key el kg, SofLe.refl _⟩
        rcases lazeFrom_agr el hg.sure.2 (fun en hen => (hg.ent en hen).1.2) h with hn | ⟨v, v', e1, e2, hv⟩
        · exact Or.inl hn
        · exact Or.inr ⟨v, v', e1, e2, relV_simple hv⟩
  | n1 x =>
    intro sup hs hsup goal st l st' hg kg e
    rw [runShape] at e
    cases e
    exact ⟨Tr.n1, keyFn_nil _, SofLe.refl _⟩
  | n2 p q info ihp ihq =>
    intro sup hs hsup goal st l st' hg kg e
    have op := runShape_ret env p sup hs.2.1 hsup
    have oq := runShape_ret env q sup hs.2.2 hsup
    have wp := ihp sup hs.2.1 hsup
    have wq := ihq sup hs.2.2 hsup
    cases info with
    | none =>
      rw [runShape] at e
      obtain ⟨l1, l2, t1, t2, a1, a2, kk, ff⟩ := bin_walk (g1 := GoalS.next thisL) (g2 := GoalS.next thisL)
        hs.2.1.hinted op oq wp wq (fun n => lazeOK_this n) (fun n => lazeOK_this n) rfl rfl e
      exact ⟨Tr.two t1 t2 a1 a2, kk, ff⟩
    | some bk =>
      obtain ⟨b, k⟩ := bk
      obtain ⟨⟨⟨pu, epu⟩, ⟨nb, enb, nnb⟩, hless⟩, hsnd⟩ := hs.1 b k rfl
      rw [runShape.eq_def] at e
      dsimp only at e
      obtain ⟨pu', s0, e0, ea⟩ := smInv e
      obtain ⟨epu', es0⟩ := shLift_inv e0
      subst es0
      obtain ⟨lf, s1, e1, eb⟩ := smInv ea
      have hlf : st.idg ≤ s1.idg ∧ LazeOK s1.idg lf ∧ KeyFn s1.sofs lf.ents ∧ SofLe st.sofs s1.sofs ∧
          (safeFolFol q = true ∨ ∃ l2 : Laze LS, Tr env.need (PureE env) q (GoalS.next noneL) l2 ∧
            ∀ x y, AgrL lf x y → AgrL l2 x y) := by
        split at e1
        · rename_i hsf
          cases e1
          exact ⟨Nat.le_refl _, lazeOK_none _, keyFn_nil _, SofLe.refl _, Or.inl hsf⟩
        · obtain ⟨m, ok, -⟩ := sr_det (oq (GoalS.next noneL) st (lazeOK_none _)) e1
          obtain ⟨t, kq, f⟩ := wq (GoalS.next noneL) st lf s1 (lazeOK_none _) (keyFn_nil _) e1
          exact ⟨m, ok, kq, f, Or.inr ⟨lf, t, fun _ _ h => h⟩⟩
      obtain ⟨m1, okf, kf, f1, hq⟩ := hlf
      obtain ⟨lf', s2, e2, ec⟩ := smInv eb
      obtain ⟨m2, okf', -⟩ := sr_det (lazePast_ret okf hs.2.1.hinted) e2
      obtain ⟨kf', f2⟩ := lazePast_key okf kf e2
      obtain ⟨ls, s3, e3, ed⟩ := smInv ec
      have hls : ∃ gp, Tr env.need (PureE env) p gp ls ∧ CallCl env.need (PureE env) b goal gp ∧
          LazeOK s3.idg ls ∧ KeyFn s3.sofs ls.ents ∧ SofLe s2.sofs s3.sofs := by
        generalize hdrop : (pu' && _) = drop at e3
        cases drop with
        | true =>
          rw [if_pos rfl] at e3
          obtain ⟨m, ok, -⟩ := sr_det (op (GoalS.next noneL) s2 (lazeOK_none _)) e3
          obtain ⟨t, kp, f⟩ := wp (GoalS.next noneL) s2 ls s3 (lazeOK_none _) (keyFn_nil _) e3
          refine ⟨_, t, Or.inl ?_, ok, kp, f⟩
          simp only [Bool.and_eq_true] at hdrop
          obtain ⟨hp1, hg1⟩ := hdrop
          refine ⟨?_, by unfold PureE; rw [← hp1]; exact epu'⟩
          cases goal with
          | next lg => exact fun v v' => agrL_noneEq hg1 v v'
          | pick => cases hg1
          | done => cases hg1
        | false =>
          rw [if_neg Bool.false_ne_true] at e3
          obtain ⟨ned, s2a, en, ee⟩ := smInv e3
          have hned : s2 = s2a ∧ NormO ned ∧ ((∀ s s', agO ned s s' → s = s') ∨ env.need b = some ned) := by
            cases k with
            | none =>
              obtain ⟨h, hh⟩ := shLift_inv en
              rw [enb] at h
              cases h
              exact ⟨hh, nnb, Or.inr enb⟩
            | some kn =>
              cases kn with
              | atom a =>
                obtain ⟨h, hh⟩ := shLift_inv en
                rw [enb] at h
                cases h
                exact ⟨hh, nnb, Or.inr enb⟩
              | cell x y =>
                cases en
                exact ⟨rfl, by simp [NormO], Or.inl (fun s s' h => h)⟩
          obtain ⟨es2, hnn, hcl⟩ := hned
          subst es2
          obtain ⟨soft, s2b, est, ef⟩ := smInv ee
          obtain ⟨esf, es3⟩ := shLift_inv est
          subst es3
          have fin : ∀ gp : GoalS LS, (∀ s s', RelV gp s s' → agO ned s s') →
              CallCl env.need (PureE env) b goal gp := by
            intro gp hgp
            rcases hcl with h | h
            · exact Or.inr (Or.inl fun s s' hr => h s s' (hgp s s' hr))
            · exact Or.inr (Or.inr ⟨ned, h, hgp⟩)
          split at ef
          · obtain ⟨m, ok, -⟩ := sr_det (op (GoalS.next (nedL ned)) s2 (lazeOK_ned _ hnn)) ef
            obtain ⟨t, kp, f⟩ := wp (GoalS.next (nedL ned)) s2 ls s3 (lazeOK_ned _ hnn) (keyFn_nil _) ef
            exact ⟨_, t, fin _ (fun s s' hr => agrL_ned.1 hr), ok, kp, f⟩
          · rename_i hsoft
            obtain ⟨sf, esf', hsf⟩ := softTest_some (ned := ned)
              (sur := if env.jet b then NeedOrd.none else env.sure b) (k := k) (sndS_made hsnd hsup) hless
              hs.2.1.hinted hs.2.2.hinted
            rw [esf] at esf'
            cases esf'
            have hne : ned ≠ NeedOrd.none := hsf (by simpa using hsoft)
            have ek := softEnt_inv ef
            have okg := softLaze_ok (n := s2.idg + 1) (j := s2.idg) hnn hne (Nat.lt_succ_self _)
            obtain ⟨m, ok, -⟩ := sr_det (op (GoalS.next ⟨SureO.bunt, [_]⟩) _ okg) ek
            obtain ⟨t, kp, f⟩ := wp (GoalS.next ⟨SureO.bunt, [_]⟩) _ ls s3 okg
              (keyFn_cons (fun _ h => nomatch h) (keyFn_nil _)) ek
            exact ⟨_, t, fin _ (fun s s' hr => (hr.2 _ List.mem_cons_self).1), ok, kp,
              (sofLe_put _ _).trans f⟩
      obtain ⟨gp, tp, hcl, okls, kls, f3⟩ := hls
      obtain ⟨ag, kk, es⟩ := copy_walk okls okf' kls (keyFn_mono f3 kf') ed
      subst es
      refine ⟨?_, kk, fun o h => f3 o (by rw [f2]; exact f1 o h)⟩
      rcases hq with hsf | ⟨l2, t2, a2⟩
      · exact Tr.callS tp hsf (fun x y h => (ag x y h).1) hcl
      · exact Tr.callQ tp t2 (fun x y h => (ag x y h).1) (fun x y h => a2 x y (lazePast_agr e2 (ag x y h).2)) hcl
  | n3 p ih =>
    intro sup hs hsup goal st l st' hg kg e
    have wp := ih sup hs hsup
    have fin : runShape (S := LS) env sup p (GoalS.next thisL) st = some (l, st') →
        Tr env.need (PureE env) (Nomm.n3 p) goal l ∧ KeyFn st'.sofs l.ents ∧ SofLe st.sofs st'.sofs := by
      intro e'
      obtain ⟨t, kk, ff⟩ := wp (GoalS.next thisL) st l st' (lazeOK_this _) (keyFn_nil _) e'
      exact ⟨Tr.three (gp := GoalS.next thisL) (fun v v' h => relV_eq (congrArg wut (agrL_this.1 h))) t
        (fun _ _ h => h), kk, ff⟩
    cases goal with
    | next lg =>
      rw [runShape] at e
      split at e
      · rename_i hne
        obtain ⟨t, kk, ff⟩ := wp (GoalS.next lg) st l st' hg kg e
        exact ⟨Tr.three (fun v v' _ => agrL_noneEq hne _ _) t (fun _ _ h => h), kk, ff⟩
      · exact fin e
    | pick =>
      rw [runShape] at e
      · exact fin e
      · nofun
    | done =>
      rw [runShape] at e
      · exact fin e
      · nofun
  | n4 p ih =>
    intro sup hs hsup goal st l st' hg kg e
    rw [runShape] at e
    obtain ⟨t, kk, ff⟩ := ih sup hs hsup (GoalS.next thisL) st l st' (lazeOK_this _) (keyFn_nil _) e
    exact ⟨Tr.four t (fun _ _ h => h), kk, ff⟩
  | n5 p q ihp ihq =>
    intro sup hs hsup goal st l st' hg kg e
    rw [runShape] at e
    obtain ⟨l1, l2, t1, t2, a1, a2, kk, ff⟩ := bin_walk (g1 := GoalS.next thisL) (g2 := GoalS.next thisL)
      hs.1.hinted (runShape_ret env p sup hs.1 hsup) (runShape_ret env q sup hs.2 hsup) (ihp sup hs.1 hsup)
      (ihq sup hs.2 hsup) (fun n => lazeOK_this n) (fun n => lazeOK_this n) rfl rfl e
    exact ⟨Tr.five t1 t2 a1 a2, kk, ff⟩
  | n6 p q r ihp ihq ihr =>
    intro sup hs hsup goal st l st' hg kg e
    have op := runShape_ret env p sup hs.1 hsup
    have oq := runShape_ret env q sup hs.2.1 hsup
    have ox := runShape_ret env r sup hs.2.2 hsup
    have wp := ihp sup hs.1 hsup
    have wq := ihq sup hs.2.1 hsup
    have wx := ihr sup hs.2.2 hsup
    cases goal with
    | next laz =>
      rw [runShape] at e
      unfold sixShape at e
      split at e
      · obtain ⟨s0, s0', eg, ea⟩ := smInv e
        cases eg
        obtain ⟨ler, s1, el, eb⟩ := smInv ea
        obtain ⟨el', es1⟩ := shLift_inv el
        subst es1
        obtain ⟨o, eo, ho⟩ := lazeLerf_ret st.sofs (laz := laz) hg hs.2.1.axis hs.2.2.axis
        rw [el'] at eo
        cases eo
        cases ler with
        | none =>
          obtain ⟨lc, l0, l1, tc, t0, t1, ac, a0, a1, kk, ff⟩ :=
            six_walk (gb := GoalS.next thisL) rfl (lazeOK_this _) op oq ox wp wq wx eb
          exact ⟨Tr.six tc t0 t1 (fun v v' h => agrL_eq (agrL_this.1 h)) ac a0 a1, kk, ff⟩
        | some ll =>
          obtain ⟨lc, l0, l1, tc, t0, t1, ac, a0, a1, kk, ff⟩ :=
            six_walk (gb := GoalS.next ll) (ho ll rfl).2 (ho ll rfl).1 op oq ox wp wq wx eb
          exact ⟨Tr.six tc t0 t1 (fun v v' h => lazeLerf_agr el' hg.sure.1 (fun en hen => (hg.ent en hen).1.1) h)
            ac a0 a1, kk, ff⟩
      · rename_i hne
        have hne' : noneEq (⟨SureO.bunt, laz.ents⟩ : Laze LS) = true := by simpa using hne
        obtain ⟨lc, l0, l1, tc, t0, t1, ac, a0, a1, kk, ff⟩ :=
          six_walk (gb := GoalS.next ⟨laz.sure, []⟩) rfl
            ⟨hg.sure, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩ op oq ox wp wq wx e
        exact ⟨Tr.six tc t0 t1 (fun v v' h => ⟨h.1, fun en hen => (agrL_noneEq hne' v v').2 en hen⟩) ac a0 a1,
          kk, ff⟩
    | pick =>
      rw [runShape] at e
      · obtain ⟨lc, l0, l1, tc, t0, t1, ac, a0, a1, kk, ff⟩ :=
          six_walk (gb := GoalS.pick) rfl (lazeOK_this _) op oq ox wp wq wx e
        exact ⟨Tr.six tc t0 t1 (fun _ _ h => h) ac a0 a1, kk, ff⟩
      · nofun
    | done =>
      rw [runShape] at e
      · obtain ⟨lc, l0, l1, tc, t0, t1, ac, a0, a1, kk, ff⟩ :=
          six_walk (gb := GoalS.done) rfl (lazeOK_this _) op oq ox wp wq wx e
        exact ⟨Tr.six tc t0 t1 (fun _ _ h => h) ac a0 a1, kk, ff⟩
      · nofun
  | n7 p q ihp ihq =>
    intro sup hs hsup goal st l st' hg kg e
    have hsup' : Formalization.SkaModel.Total.SupOK env (some p) := fun s e => by cases e; exact hs.1
    have oq := runShape_ret env q (some p) hs.2.2 hsup'
    rw [runShape] at e
    obtain ⟨lq, s1, e1, ea⟩ := smInv e
    obtain ⟨m1, okq, -⟩ := sr_det (oq goal st hg) e1
    obtain ⟨tq, kq, f1⟩ := ihq (some p) hs.2.2 hsup' goal st lq s1 hg kg e1
    obtain ⟨tp, kp, f2⟩ := ihp sup hs.2.1 hsup (GoalS.next lq) s1 l st' okq kq ea
    exact ⟨Tr.seven tp tq, kp, f1.trans f2⟩
  | n10 a v q ihv ihq =>
    intro sup hs hsup goal st l st' hg kg e
    have ov := runShape_ret env v sup hs.2.1 hsup
    have oq := runShape_ret env q sup hs.2.2 hsup
    have wv := ihv sup hs.2.1 hsup
    have wq := ihq sup hs.2.2 hsup
    rw [runShape] at e
    obtain ⟨⟨don, rec⟩, s0, e0, ea⟩ := smInv e
    obtain ⟨es, es0⟩ := shLift_inv e0
    subst es0
    obtain ⟨d', r', es', okd, okr, -, -⟩ := lazeInto_ret hs.1 hg
    rw [es] at es'
    cases es'
    obtain ⟨kd, kr⟩ := lazeInto_key es kg
    obtain ⟨rec', lR, lD, tR, tD, ar, aR, aD, kk, ff⟩ :=
      split_walk okr okd kr kd hs.2.1.hinted hs.2.2.hinted oq ov wq wv ea
    exact ⟨Tr.ten (don := don) (rec := rec')
      (fun xv xv' tt tt' e1 e1' he he' hd hr => relV_simple (lazeInto_agr es he he' hd (ar _ _ hr)))
      (fun tt tt' hr => lazeInto_slot es (ar _ _ hr)) tD tR aD aR, kk, ff⟩
  | n11s tag q body ih =>
    intro sup hs hsup goal st l st' hg kg e
    have oq := runShape_ret env q sup hs.2 hsup
    have wq := ih sup hs.2 hsup
    rw [runShape] at e
    split at e
    · obtain ⟨t, kk, ff⟩ := wq goal st l st' hg kg e
      exact ⟨Tr.hintS t (fun _ _ h => h) (fun _ _ h => h), kk, ff⟩
    · obtain ⟨gol, lf, s2, t, ag, okf, kf, f, m, ek⟩ := hint_walk hg kg hs.1 oq wq e
      cases ek
      exact ⟨Tr.hintS t (fun v v' h => relV_simple (ag v v' h)) (fun x y h => lazeBound_agr h),
        lazeBound_key okf kf, f⟩
  | n11d tag h q body ihh ihq =>
    intro sup hs hsup goal st l st' hg kg e
    have oh := runShape_ret env h sup hs.2.1 hsup
    have oq := runShape_ret env q sup hs.2.2 hsup
    have wh := ihh sup hs.2.1 hsup
    have wq := ihq sup hs.2.2 hsup
    rw [runShape] at e
    split at e
    · rename_i hnd
      have hst : stopTag tag = false := stop_of_not_dyn (by simpa using hnd)
      obtain ⟨lf, s1, e1, ea⟩ := smInv e
      obtain ⟨m1, okf, -⟩ := sr_det (oq goal st hg) e1
      obtain ⟨tq, kq, f1⟩ := wq goal st lf s1 hg kg e1
      split at ea
      · rename_i hsafe
        cases ea
        exact ⟨Tr.hintDS hsafe hst tq (fun _ _ h => h) (fun _ _ h => h), kq, f1⟩
      · obtain ⟨lf', s2, e2, eb⟩ := smInv ea
        obtain ⟨m2, okf', -⟩ := sr_det (lazePast_ret okf hs.2.1.hinted) e2
        obtain ⟨kf', f2⟩ := lazePast_key okf kq e2
        obtain ⟨lt, s3, e3, ec⟩ := smInv eb
        obtain ⟨m3, okt, -⟩ := sr_det (oh (GoalS.next noneL) s2 (lazeOK_none _)) e3
        obtain ⟨th, kh, f3⟩ := wh (GoalS.next noneL) s2 lt s3 (lazeOK_none _) (keyFn_nil _) e3
        obtain ⟨ag, kk, es⟩ := copy_walk okt okf' kh (keyFn_mono f3 kf') ec
        subst es
        exact ⟨Tr.hintD (gh := GoalS.next noneL) (fun c c' _ hs' => by rw [hst] at hs'; cases hs') th tq
          (fun _ _ h => h) (fun x y h => (ag x y h).1) (fun x y h => lazePast_agr e2 (ag x y h).2), kk,
          fun o h => f3 o (by rw [f2]; exact f1 o h)⟩
    · obtain ⟨gol, lf, s2, tq, ag, okf, kf, f, m, ek⟩ := hint_walk hg kg hs.1 oq wq e
      obtain ⟨lt, s3, e3, ec⟩ := smInv ek
      obtain ⟨m3, okt, -⟩ := sr_det (oh (GoalS.next thisL) _ (lazeOK_this _)) e3
      obtain ⟨th, kh, f3⟩ := wh (GoalS.next thisL) _ lt s3 (lazeOK_this _) (keyFn_nil _) e3
      obtain ⟨ag2, kk, es⟩ := copy_walk okt (lazeBound_ok okf).1 kh (keyFn_mono f3 (lazeBound_key okf kf)) ec
      subst es
      exact ⟨Tr.hintD (gh := GoalS.next thisL) (fun c c' hr _ => agrL_this.1 hr) th tq
        (fun v v' h => relV_simple (ag v v' h)) (fun x y h => (ag2 x y h).1)
        (fun x y h => lazeBound_agr (ag2 x y h).2), kk, f.trans f3⟩
  | n12 p q ihp ihq =>
    intro sup hs hsup goal st l st' hg kg e
    rw [runShape] at e
    obtain ⟨l1, l2, t1, t2, a1, a2, kk, ff⟩ := bin_walk (g1 := GoalS.next thisL) (g2 := GoalS.next thisL)
      hs.1.hinted (runShape_ret env p sup hs.1 hsup) (runShape_ret env q sup hs.2 hsup) (ihp sup hs.1 hsup)
      (ihq sup hs.2 hsup) (fun n => lazeOK_this n) (fun n => lazeOK_this n) rfl rfl e
    exact ⟨Tr.twelve t1 t2 a1 a2, kk, ff⟩
  | mean p b q body k ihp ihq =>
    intro sup hs hsup goal st l st' hg kg e
    obtain ⟨⟨⟨pu, epu⟩, hneed, hless⟩, hsp, hsq, hshp, hshq⟩ := hs
    have op := runShape_ret env p sup hshp hsup
    have oq := runShape_ret env q sup hshq hsup
    have wp := ihp sup hshp hsup
    have wq := ihq sup hshq hsup
    rw [runShape] at e
    obtain ⟨gol, lf, s2, tq, ag, okf, kf, f, m, ek⟩ := hint_walk hg kg hsq oq wq e
    obtain ⟨kon, sa, e1, ea⟩ := smInv ek
    obtain ⟨ekon, esa⟩ := shLift_inv e1
    subst esa
    obtain ⟨ned, sb, e2, eb⟩ := smInv ea
    have hned : (⟨s2.idg + 1, s2.sofs⟩ : Comp.RSt LS) = sb ∧ NormO ned ∧
        ∀ gp : GoalS LS, (∀ s s', RelV gp s s' → agO ned s s') → MeanCl env.need b gp := by
      split at e2
      · rename_i hk
        cases e2
        exact ⟨rfl, by simp [NormO], fun _ _ => Or.inl (hkon b (by rw [hk] at ekon; exact ekon))⟩
      · rename_i hk
        obtain ⟨h1, h2⟩ := shLift_inv e2
        obtain ⟨nb, enb, nnb⟩ := hneed (by rw [ekon]; simpa using hk)
        rw [enb] at h1
        cases h1
        exact ⟨h2, nnb, fun _ hgp => Or.inr ⟨_, enb, hgp⟩⟩
    obtain ⟨esb, hnn, hmc⟩ := hned
    subst esb
    obtain ⟨snd, sc, e3, ec⟩ := smInv eb
    obtain ⟨esnd, esc⟩ := shLift_inv e3
    subst esc
    obtain ⟨la, s4, e4, ed⟩ := smInv ec
    have hla : LazeOK s4.idg la ∧ KeyFn s4.sofs la.ents ∧ SofLe s2.sofs s4.sofs ∧
        ∀ s s', AgrL la s s' → agO ned s s' := by
      split at e4
      · cases e4
        exact ⟨lazeOK_ned _ hnn, keyFn_nil _, SofLe.refl _, fun s s' hr => agrL_ned.1 hr⟩
      · rename_i hsn
        have hne : ned ≠ NeedOrd.none := fun h => by
          rw [h, soundS_none] at esnd
          cases esnd
          exact hsn rfl
        have ek2 := softEnt_inv e4
        cases ek2
        exact ⟨softLaze_ok hnn hne (Nat.lt_succ_self _), keyFn_cons (fun _ h => nomatch h) (keyFn_nil _),
          sofLe_put _ _, fun s s' hr => (hr.2 _ List.mem_cons_self).1⟩
    obtain ⟨okla, kla, f4, hag⟩ := hla
    obtain ⟨lt, s5, e5, ef⟩ := smInv ed
    obtain ⟨m5, okt, -⟩ := sr_det (op (GoalS.next la) s4 okla) e5
    obtain ⟨tp, kp, f5⟩ := wp (GoalS.next la) s4 lt s5 okla kla e5
    obtain ⟨ag2, kk, es⟩ := copy_walk okt (lazeBound_ok okf).1 kp
      (keyFn_mono (f4.trans f5) (lazeBound_key okf kf)) ef
    subst es
    exact ⟨Tr.mean tp tq (fun v v' h => relV_simple (ag v v' h)) (fun x y h => (ag2 x y h).1)
      (fun x y h => lazeBound_agr (ag2 x y h).2) (hmc _ hag), kk, (f.trans f4).trans f5⟩

/-- **The tree of the run of a member** (goal `%done`, the start state of the arm). -/
theorem tr_of_runShape {env : ShapeEnv} (hkon : KonOK env) {nm : Nomm} (hs : ShOK env nm) {l : Laze LS}
    {st : Comp.RSt LS} (e : runShape (S := LS) env Option.none nm GoalS.done rsSt0 = some (l, st)) :
    Tr env.need (PureE env) nm GoalS.done l :=
  (runShape_walk env hkon nm Option.none hs (fun s e => by cases e) GoalS.done rsSt0 l st (lazeOK_this _)
    (keyFn_nil _) e).1

#print axioms runShape_walk
#print axioms tr_of_runShape

end Drv
end Formalization.SkaModel.RunSpec
