import lemmas.Total.RetSoftMede
import lemmas.RunS.RunNeed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The five clauses of a need that `+copy` wants, and the arms that keep them (track TOT, run four, 2026-12-17)

`+copy-lazy` has four crash sites that the clauses of `GoalOK` (run three) do not exclude, and the need that
`+copy-need-make-ops` makes names every register once only when the two needs name none in common (report,
section 6.5).  The clauses, each a row of the harness HT1 with 0 false (runs T8, T9, T11):

* (TAG) `keys`: no two entries of a need at one label;
* (REGS) `regs`: every register of a need once, over the sure part and the entries together;
* (NE) `ne`: no entry asks nothing;
* (NORM) `norm`: no pair of two `%none`s in the sure part or in an entry;
* (WAY) and the registers BETWEEN two needs: `ApartT`.

All of them are facts about needs alone (no state), so a need that waits keeps them for free.  They are stated
here as `NeedT`, and proved kept in LAW style (if the arm returned, then ...): the laws ask nothing of the state,
the return itself is proved in `RetFrom`, `RetSplit`, `RetPast`, and the two are joined by `Ret.of_law`.

The registers are counted: `RegsLe a b ins outs` says that `outs` has each register at most as often as `ins`,
and at most once more for a register in `[a, b)` (a new one).  Counting is additive, so no permutation and no
disjointness argument is needed along a walk; `RegsLe.nodup` turns it back into "once" at the end.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## Steps that returned -/

theorem bindO_some {σ α β : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (x >>= f) s = some r) : ∃ a s1, x s = some (a, s1) ∧ f a s1 = some r := by
  have h' : (x s).bind (fun p => f p.1 p.2) = some r := h
  cases hx : x s with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

theorem pureO_some {σ α : Type} {a a' : α} {s s' : σ} (h : (pure a : StateT σ Option α) s = some (a', s')) :
    a = a' ∧ s = s' := by
  have h' : some (a, s) = some (a', s') := h
  cases h'; exact ⟨rfl, rfl⟩

/-- What a step that returns leaves holds of what it returned. -/
theorem Ret.law {σ α : Type} {m : StateT σ Option α} {s : σ} {Q : α → σ → Prop} (hm : Ret m s Q) {a : α} {s' : σ}
    (e : m s = Option.some (a, s')) : Q a s' := by
  obtain ⟨a', s'', e', hq⟩ := hm
  rw [e] at e'
  cases e'
  exact hq

/-- A step that returns, with what it returned. -/
theorem Ret.eqn {σ α : Type} {m : StateT σ Option α} {s : σ} {P : α → σ → Prop} (hm : Ret m s P) :
    Ret m s (fun a s' => P a s' ∧ m s = Option.some (a, s')) := hm.of_law fun _ _ e => e

theorem liftS_law {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : Comp.liftS m s = some (a, s')) :
    ∃ g', m s.g = some (a, g') ∧ s' = ⟨g', s.soft, s.sofp⟩ := by
  unfold Comp.liftS at h
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨p.2, hp, rfl⟩

theorem addOps_cnt {o : Nat} {ops : List Pole} {g g' : Gen TM} {u : Unit} (h : addOps o ops g = some (u, g')) :
    g'.re = g.re ∧ g'.bo = g.bo := by
  unfold addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h
    cases h; exact ⟨rfl, rfl⟩
  · rw [if_neg hd] at h
    obtain ⟨b, -, eb⟩ := Option.map_eq_some_iff.mp h
    cases eb; exact ⟨rfl, rfl⟩

theorem softSaneGot_law {l : Nat} {sur : Sure LS} {s s2 : GenSf TM} {q : SoftPart}
    (h : softSaneGot l sur s = some (q, s2)) : s = s2 ∧ HoonMap.get s.sofp l = some q := by
  unfold softSaneGot at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; exact ⟨rfl, hp⟩
  · cases h

/-! ## Counting registers -/

/-- How often the one register `r` is `x`. -/
def c1 (r x : Nat) : Nat := [r].count x

theorem c1_spec (r x : Nat) : (r = x ∧ c1 r x = 1) ∨ (r ≠ x ∧ c1 r x = 0) := by
  unfold c1
  by_cases h : r = x
  · subst h; exact Or.inl ⟨rfl, by simp⟩
  · exact Or.inr ⟨h, by simp [h]⟩

theorem count_cons_c1 (r x : Nat) (l : List Nat) : (r :: l).count x = c1 r x + l.count x := by
  have e : r :: l = [r] ++ l := rfl
  rw [e, List.count_append]; rfl

/-- `outs` names each register at most as often as `ins`, and at most once more a register of `[a, b)`. -/
def RegsLe (a b : Nat) (ins outs : List Nat) : Prop :=
  ∀ x, outs.count x ≤ ins.count x + 1 ∧ (outs.count x ≤ ins.count x ∨ (a ≤ x ∧ x < b))

theorem RegsLe.refl (a b : Nat) (l : List Nat) : RegsLe a b l l := fun _ => ⟨Nat.le_succ _, Or.inl (Nat.le_refl _)⟩

theorem RegsLe.mono {a b a' b' : Nat} {i o : List Nat} (h : RegsLe a b i o) (ha : a' ≤ a) (hb : b ≤ b') :
    RegsLe a' b' i o := by
  intro x
  have := h x
  omega

theorem RegsLe.append {a b c : Nat} {i1 o1 i2 o2 : List Nat} (h1 : RegsLe a b i1 o1) (h2 : RegsLe b c i2 o2)
    (hab : a ≤ b) (hbc : b ≤ c) : RegsLe a c (i1 ++ i2) (o1 ++ o2) := by
  intro x
  have := h1 x
  have := h2 x
  simp only [List.count_append]
  omega

/-- From the count back to "once": when `ins` names every register once and below `a`, `outs` names every
register once, each new (in `[a, b)`) or a register of `ins`. -/
theorem RegsLe.nodup {a b : Nat} {ins outs : List Nat} (h : RegsLe a b ins outs) (hn : ins.Nodup)
    (hlt : ∀ x ∈ ins, x < a) : outs.Nodup ∧ ∀ x ∈ outs, (a ≤ x ∧ x < b) ∨ x ∈ ins := by
  refine ⟨List.nodup_iff_count.2 fun x => ?_, fun x hx => ?_⟩
  · have h1 := h x
    have h2 := List.nodup_iff_count.1 hn x
    by_cases hm : x ∈ ins
    · have := hlt x hm; omega
    · have := List.count_eq_zero.2 hm; omega
  · have h1 := h x
    have h2 : 0 < outs.count x := List.count_pos_iff.2 hx
    by_cases hm : x ∈ ins
    · exact Or.inr hm
    · have := List.count_eq_zero.2 hm
      left; omega

/-! ## The clauses -/

/-- The registers of the entries. -/
def regsE (es : List (LazyEnt LS)) : List Nat := es.flatMap fun e => flattenNeed e.sure.ned

/-- The registers that a need names: the sure part, then the entries. -/
def lazRegs (laz : Lazy LS) : List Nat := flattenNeed laz.sure.ned ++ regsE laz.ents

/-- The adapter to RN1's `lazyRegs`. -/
theorem lazRegs_eq (l : Lazy LS) : lazRegs l = lazyRegs l := (lazyRegs_split l).symm

theorem regsE_map (es : List (LazyEnt LS)) :
    regsE es = (es.map fun e => e.sure).flatMap fun s => flattenNeed s.ned := by
  simp [regsE, List.flatMap_map]

/-- **The clauses of a need that `+copy` wants**: (TAG), (REGS), (NE), (NORM). -/
structure NeedT (laz : Lazy LS) : Prop where
  keys : (laz.ents.map fun e => e.o).Nodup
  regs : (lazRegs laz).Nodup
  ne : ∀ e ∈ laz.ents, sureEmpty e.sure = false
  norm : NoPNN laz.sure.ned ∧ ∀ e ∈ laz.ents, NoPNN e.sure.ned

/-- The adapters to RN1's `KeysOK` and `NormA`. -/
theorem NeedT.keysOK {laz : Lazy LS} (h : NeedT laz) : KeysOK laz := keysOK_iff.2 h.keys

theorem NeedT.normA {laz : Lazy LS} (h : NeedT laz) : NormA laz := ⟨h.norm.1, normE_iff.2 h.norm.2⟩

theorem NeedT.of_sure {sur : Sure LS} (hn : (flattenNeed sur.ned).Nodup) (hp : NoPNN sur.ned) :
    NeedT (ofSure sur) :=
  ⟨(by simp [ofSure]), (by simpa [lazRegs, regsE, ofSure] using hn), fun _ h => (by cases h), hp,
    fun _ h => (by cases h)⟩

theorem lazRegs_bunt : lazRegs (ofSure Sure.bunt : Lazy LS) = [] := by
  simp [lazRegs, regsE, ofSure, Sure.bunt, flattenNeed]

theorem lazRegs_reg (r : Nat) : lazRegs (ofSure (lazyReg r) : Lazy LS) = [r] := by
  simp [lazRegs, regsE, ofSure, lazyReg, flattenNeed]

/-- **Two needs apart**: two entries of the two at one label have one way ((WAY)), and the two name no register in
common. -/
structure ApartT (w g : Lazy LS) : Prop where
  way : ∀ e ∈ w.ents, ∀ x ∈ g.ents, e.o = x.o → e.way = x.way
  regs : ∀ x ∈ lazRegs w, x ∉ lazRegs g

theorem ApartT.symm {w g : Lazy LS} (h : ApartT w g) : ApartT g w :=
  ⟨fun e he x hx eq => (h.way x hx e he eq.symm).symm, fun x hx hx' => h.regs x hx' hx⟩

/-- (ORIGIN) of every entry: an entry of `es'` is at a label that is not below `b` (a new one), or has the label
and the way of an entry of `es`. -/
def OriginW (b : Nat) (es es' : List (LazyEnt LS)) : Prop :=
  ∀ e' ∈ es', b ≤ e'.o ∨ ∃ e ∈ es, e.o = e'.o ∧ e.way = e'.way

theorem OriginW.refl (b : Nat) (es : List (LazyEnt LS)) : OriginW b es es :=
  fun e' he' => Or.inr ⟨e', he', rfl, rfl⟩

theorem OriginW.trans {b b' : Nat} {es es' es'' : List (LazyEnt LS)} (h : OriginW b es es')
    (h' : OriginW b' es' es'') (hb : b ≤ b') : OriginW b es es'' := fun e'' he'' => by
  rcases h' e'' he'' with lo | ⟨e', he', eo, ew⟩
  · exact Or.inl (Nat.le_trans hb lo)
  · rcases h e' he' with lo | ⟨e, he, eo', ew'⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨e, he, eo'.trans eo, ew'.trans ew⟩

/-! ## `+soft-from` and `+from` -/

theorem softFromEnt_tidy {ax : Nat} {e e' : LazyEnt LS} {s s' : GenSf TM} (h : softFromEnt ax e s = some (e', s')) :
    e'.sure = e.sure ∧ e'.way = e.way ∧ s.g.bo ≤ s'.g.bo ∧ (e'.o = e.o ∨ (s.g.bo ≤ e'.o ∧ e'.o < s'.g.bo)) := by
  unfold softFromEnt at h
  obtain ⟨p, s1, h1, h⟩ := bindO_some h
  have e1 : some (HoonMap.get s.sofp e.o, s) = some (p, s1) := h1
  cases e1
  cases hp : HoonMap.get s.sofp e.o with
  | none =>
    rw [hp] at h
    obtain ⟨rfl, rfl⟩ := pureO_some h
    exact ⟨rfl, rfl, Nat.le_refl _, Or.inl rfl⟩
  | some p =>
    rw [hp] at h
    obtain ⟨q, s2, h2, h⟩ := bindO_some h
    obtain ⟨rfl, -⟩ := softSaneGot_law h2
    by_cases hz : p.node ≠ 0 ∧ p.pre = 0
    · rw [if_pos hz] at h; cases h
    rw [if_neg hz] at h
    obtain ⟨u, s3, h3, h⟩ := bindO_some h
    have e3 : some ((), ({ s with sofp := HoonMap.del s.sofp e.o } : GenSf TM)) = some (u, s3) := h3
    cases e3
    obtain ⟨n, s4, h4, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := (softName_ret _ _).law h4
    obtain ⟨rfl, rfl⟩ := pureO_some h
    exact ⟨rfl, rfl, Nat.le_succ _, Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩

/-- The `spin` of `+soft-from`: the needs and the ways of the entries are the same, every entry is at a new
label or at the label of the entry it was, and the labels stay different. -/
theorem softFromEnts_tidy (ax : Nat) : ∀ (es es' : List (LazyEnt LS)) (s s' : GenSf TM),
    softFromEnts ax es s = some (es', s') →
    s.g.bo ≤ s'.g.bo ∧ es'.map (fun e => e.sure) = es.map (fun e => e.sure) ∧ OriginW s.g.bo es es' ∧
    ((∀ e ∈ es, e.o < s.g.bo) → (es.map fun e => e.o).Nodup → (es'.map fun e => e.o).Nodup) := by
  intro es
  induction es with
  | nil =>
    intro es' s s' h
    simp only [softFromEnts] at h
    obtain ⟨rfl, rfl⟩ := pureO_some h
    exact ⟨Nat.le_refl _, rfl, fun _ h => (by cases h), fun _ _ => List.nodup_nil⟩
  | cons e rest ih =>
    intro es' s s' h
    simp only [softFromEnts] at h
    obtain ⟨e1, s1, h1, h⟩ := bindO_some h
    obtain ⟨r, s2, h2, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := pureO_some h
    obtain ⟨a1, a2, a3, a4⟩ := softFromEnt_tidy h1
    obtain ⟨b1, b2, b3, b4⟩ := ih r s1 s2 h2
    refine ⟨Nat.le_trans a3 b1, ?_, ?_, ?_⟩
    · simp only [List.map_cons, a1, b2]
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · rcases a4 with eo | ⟨lo, _⟩
        · exact Or.inr ⟨e, List.mem_cons_self, eo.symm, a2.symm⟩
        · exact Or.inl lo
      · rcases b3 e' he' with lo | ⟨e2, he2, eq⟩
        · exact Or.inl (Nat.le_trans a3 lo)
        · exact Or.inr ⟨e2, List.mem_cons_of_mem _ he2, eq⟩
    · intro hold hnd
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      obtain ⟨hne, hnd'⟩ := hnd
      have ho := hold e List.mem_cons_self
      refine ⟨fun hm => ?_, b4 (fun e2 he2 => Nat.lt_of_lt_of_le (hold e2 (List.mem_cons_of_mem _ he2)) a3) hnd'⟩
      obtain ⟨e', he', eq⟩ := List.mem_map.1 hm
      have eq' : e'.o = e1.o := eq
      rcases b3 e' he' with lo | ⟨e2, he2, eo2, _⟩
      · rcases a4 with eo | ⟨_, hi⟩ <;> omega
      · have ho2 := hold e2 (List.mem_cons_of_mem _ he2)
        rcases a4 with eo | ⟨lo, _⟩
        · exact hne (List.mem_map.2 ⟨e2, he2, (show e2.o = e.o by omega)⟩)
        · omega

theorem softFrom_tidy {ax : Nat} {laz laz' : Lazy LS} {s s' : GenSf TM} (h : softFrom ax laz s = some (laz', s')) :
    s.g.bo ≤ s'.g.bo ∧ laz'.sure = laz.sure ∧
    laz'.ents.map (fun e => e.sure) = laz.ents.map (fun e => e.sure) ∧ OriginW s.g.bo laz.ents laz'.ents ∧
    ((∀ e ∈ laz.ents, e.o < s.g.bo) → (laz.ents.map fun e => e.o).Nodup → (laz'.ents.map fun e => e.o).Nodup) := by
  unfold softFrom at h
  by_cases hE : laz.ents.isEmpty = true
  · rw [if_pos hE] at h
    cases h
    exact ⟨Nat.le_refl _, rfl, rfl, OriginW.refl _ _, fun _ h => h⟩
  · rw [if_neg hE] at h
    by_cases hA : (!(laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true
    · rw [if_pos hA] at h
      cases h
      exact ⟨Nat.le_refl _, rfl, rfl, OriginW.refl _ _, fun _ h => h⟩
    · rw [if_neg hA] at h
      have h' : (softFromEnts ax laz.ents s).bind (fun p => some ((⟨laz.sure, p.1⟩ : Lazy LS), p.2)) =
          some (laz', s') := h
      obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 h'
      cases h2
      obtain ⟨c1, c2, c3, c4⟩ := softFromEnts_tidy ax laz.ents p.1 s p.2 hp
      exact ⟨c1, rfl, c2, c3, c4⟩

theorem noPNN_fromSure {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (hn : NoPNN sur.ned) : NoPNN sur'.ned := by
  rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩
  · rw [h2]; trivial
  · rw [h2]; exact noPNN_fromPath _ h1 hn ax (by omega)

/-- The `turn` of `+from`: the labels and the ways are the same, the registers are the same, every entry asks
something, and normal needs stay normal. -/
theorem fromEnts_tidy {ax : Nat} (hax : 2 ≤ ax) : ∀ (es es' : List (LazyEnt LS)), fromEnts ax es = some es' →
    es'.map (fun e => e.o) = es.map (fun e => e.o) ∧
    (∀ e' ∈ es', ∃ e ∈ es, e.o = e'.o ∧ e.way = e'.way) ∧ regsE es' = regsE es ∧
    (∀ e' ∈ es', sureEmpty e'.sure = false) ∧
    ((∀ e ∈ es, NoPNN e.sure.ned) → ∀ e' ∈ es', NoPNN e'.sure.ned) := by
  intro es
  induction es with
  | nil =>
    intro es' h
    simp only [fromEnts, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ h => (by cases h), rfl, fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | cons e rest ih =>
    intro es' h
    simp only [fromEnts] at h
    obtain ⟨sr, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, h3, rfl⟩ := Option.map_eq_some_iff.1 h
    have hne : sureEmpty sr = false ∧ e1 = { e with sure := sr } := by
      unfold entNe at h2
      split at h2
      · cases h2
      · rename_i hh
        exact ⟨by simpa using hh, (Option.some.inj h2).symm⟩
    obtain ⟨hemp, rfl⟩ := hne
    obtain ⟨c1, c2, c3, c4, c5⟩ := ih r h3
    refine ⟨by simp only [List.map_cons, c1], ?_, ?_, ?_, ?_⟩
    · intro e'' he''
      rcases List.mem_cons.1 he'' with rfl | he''
      · exact ⟨e, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨e2, he2, eq⟩ := c2 e'' he''
        exact ⟨e2, List.mem_cons_of_mem _ he2, eq⟩
    · show flattenNeed sr.ned ++ regsE r = flattenNeed e.sure.ned ++ regsE rest
      rw [flatten_fromSure hax h1, c3]
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hemp
      · exact c4 e' he'
    · intro hn e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact noPNN_fromSure hax h1 (hn e List.mem_cons_self)
      · exact c5 (fun e2 he2 => hn e2 (List.mem_cons_of_mem _ he2)) e' he'

/-- **`+soft-from` and then `+from` keep the clauses of a need**, every entry is at a new label or has the label
and the way of an entry of the need, and the registers are the same. -/
theorem from_tidy {ax : Nat} (hax : 2 ≤ ax) {laz laz' laz'' : Lazy LS} {s s' : GenSf TM}
    (h : softFrom ax laz s = some (laz', s')) (h2 : fromL ax laz' = some laz'') (ht : NeedT laz)
    (hold : ∀ e ∈ laz.ents, e.o < s.g.bo) :
    NeedT laz'' ∧ OriginW s.g.bo laz.ents laz''.ents ∧ lazRegs laz'' = lazRegs laz := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := softFrom_tidy h
  unfold fromL at h2
  obtain ⟨sr, f1, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨es, f2, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨b1, b2, b3, b4, b5⟩ := fromEnts_tidy hax _ _ f2
  have hr' : regsE laz'.ents = regsE laz.ents := by rw [regsE_map, regsE_map laz.ents, a3]
  have hr : flattenNeed sr.ned ++ regsE es = lazRegs laz := by
    unfold lazRegs
    rw [flatten_fromSure hax f1, b3, a2, hr']
  have hn' : ∀ e' ∈ laz'.ents, NoPNN e'.sure.ned := fun e' he' => by
    have hm : e'.sure ∈ laz'.ents.map (fun e => e.sure) := List.mem_map.2 ⟨e', he', rfl⟩
    rw [a3] at hm
    obtain ⟨e, he, ee⟩ := List.mem_map.1 hm
    rw [← ee]; exact ht.norm.2 e he
  refine ⟨⟨(by rw [b1]; exact a5 hold ht.keys), (by show (flattenNeed sr.ned ++ regsE es).Nodup; rw [hr]; exact ht.regs), b4,
    noPNN_fromSure hax f1 (by rw [a2]; exact ht.norm.1), b5 hn'⟩, fun e'' he'' => ?_, hr⟩
  obtain ⟨e', he', eo, ew⟩ := b2 e'' he''
  rcases a4 e' he' with lo | ⟨e, he, eo', ew'⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨e, he, eo'.trans eo, ew'.trans ew⟩

/-! ## `+split`: the sure need -/

theorem must_cnt {ned : Need} {g g' : Gen TM} {r : Nat} {n : Need} (h : must ned g = some ((r, n), g')) :
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ RegsLe g.re g'.re (flattenNeed ned) (flattenNeed n) ∧ (NoPNN ned → NoPNN n) := by
  cases ned with
  | both x a b =>
    simp only [must] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact ⟨Nat.le_refl _, rfl, RegsLe.refl _ _ _, id⟩
  | this x =>
    simp only [must] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact ⟨Nat.le_refl _, rfl, RegsLe.refl _ _ _, id⟩
  | pair p q =>
    simp only [must] at h
    obtain ⟨x, g1, h1, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := (re_retR g).law h1
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    refine ⟨Nat.le_succ _, rfl, fun x => ?_, fun hp => ⟨hp.2.1, hp.2.2⟩⟩
    have := c1_spec g.re x
    simp only [flattenNeed, List.count_append, count_cons_c1]
    show c1 g.re x + _ ≤ _ ∧ (c1 g.re x + _ ≤ _ ∨ (g.re ≤ x ∧ x < g.re + 1))
    omega
  | none =>
    simp only [must] at h
    obtain ⟨x, g1, h1, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := (re_retR g).law h1
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    refine ⟨Nat.le_succ _, rfl, fun x => ?_, fun _ => trivial⟩
    have := c1_spec g.re x
    simp only [flattenNeed, count_cons_c1, List.count_nil]
    show c1 g.re x + _ ≤ _ ∧ (c1 g.re x + _ ≤ _ ∨ (g.re ≤ x ∧ x < g.re + 1))
    omega
  | lax a b c d =>
    simp only [must] at h
    cases h

theorem mustAt_cnt {o : Nat} {ned : Need} {g g' : Gen TM} {r : Nat} {n : Need}
    (h : mustAt o ned g = some ((r, n), g')) :
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ RegsLe g.re g'.re (flattenNeed ned) (flattenNeed n) ∧ (NoPNN ned → NoPNN n) := by
  cases ned with
  | lax gg rr hh tt =>
    simp only [mustAt] at h
    obtain ⟨w, g1, h1, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := (re_retR g).law h1
    obtain ⟨u, g2, h2, h⟩ := bindO_some h
    obtain ⟨e1, e2⟩ := addOps_cnt h2
    obtain ⟨e3, rfl⟩ := pureO_some h
    cases e3
    have e1' : g2.re = g.re + 1 := e1
    have e2' : g2.bo = g.bo := e2
    refine ⟨by omega, e2', fun x => ?_, fun _ => trivial⟩
    have := c1_spec g.re x
    simp only [flattenNeed, List.count_append, count_cons_c1, List.count_nil]
    omega
  | both x a b => exact must_cnt h
  | this x => exact must_cnt h
  | pair p q => exact must_cnt h
  | none => exact must_cnt h

/-- `+split-need`: the registers of the two halves, counted, and normal halves of a normal need. -/
theorem splitNeed_cnt {ned : Need} {o : Nat} {g g' : Gen TM} {a b : Need}
    (h : splitNeed ned o g = some ((a, b), g')) :
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ RegsLe g.re g'.re (flattenNeed ned) (flattenNeed a ++ flattenNeed b) ∧
    (NoPNN ned → NoPNN a ∧ NoPNN b) := by
  cases ned with
  | pair p q =>
    simp only [splitNeed] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact ⟨Nat.le_refl _, rfl, RegsLe.refl _ _ _, fun hn => ⟨hn.2.1, hn.2.2⟩⟩
  | none =>
    simp only [splitNeed] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact ⟨Nat.le_refl _, rfl, RegsLe.refl _ _ _, fun _ => ⟨trivial, trivial⟩⟩
  | this r =>
    simp only [splitNeed] at h
    obtain ⟨x1, g1, h1, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := (re_retR g).law h1
    obtain ⟨x2, g2, h2, h⟩ := bindO_some h
    obtain ⟨rfl, rfl⟩ := (re_retR _).law h2
    obtain ⟨u, g3, h3, h⟩ := bindO_some h
    obtain ⟨e1, e2⟩ := addOps_cnt h3
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    have e1' : g3.re = g.re + 1 + 1 := e1
    have e2' : g3.bo = g.bo := e2
    refine ⟨by omega, e2', fun x => ?_, fun _ => ⟨trivial, trivial⟩⟩
    have := c1_spec g.re x
    have := c1_spec (g.re + 1) x
    simp only [flattenNeed, List.count_append, count_cons_c1, List.count_nil]
    show c1 g.re x + 0 + (c1 (g.re + 1) x + 0) ≤ _ ∧ (c1 g.re x + 0 + (c1 (g.re + 1) x + 0) ≤ _ ∨ _)
    omega
  | both r hd tl =>
    simp only [splitNeed] at h
    obtain ⟨⟨r1, n1⟩, g1, h1, h⟩ := bindO_some h
    obtain ⟨⟨r2, n2⟩, g2, h2, h⟩ := bindO_some h
    obtain ⟨u, g3, h3, h⟩ := bindO_some h
    obtain ⟨e1, e2⟩ := addOps_cnt h3
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    obtain ⟨a1, a2, a3, a4⟩ := mustAt_cnt h1
    obtain ⟨b1, b2, b3, b4⟩ := mustAt_cnt h2
    refine ⟨by omega, by omega, fun x => ?_, fun hn => ⟨a4 hn.1, b4 hn.2⟩⟩
    have := a3 x
    have := b3 x
    simp only [flattenNeed, List.count_append, count_cons_c1]
    omega
  | lax gg rr hh tt =>
    simp only [splitNeed] at h
    obtain ⟨u, g3, h3, h⟩ := bindO_some h
    obtain ⟨e1, e2⟩ := addOps_cnt h3
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    refine ⟨by omega, e2, fun x => ?_, fun hn => ⟨hn.1, hn.2⟩⟩
    simp only [flattenNeed, List.count_append, count_cons_c1]
    omega

theorem splitSure_cnt {sur : Sure LS} {o : Nat} {g g' : Gen TM} {h t : Sure LS}
    (hh : splitSure sur o g = some ((h, t), g')) :
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ RegsLe g.re g'.re (flattenNeed sur.ned) (flattenNeed h.ned ++ flattenNeed t.ned) ∧
    (NoPNN sur.ned → NoPNN h.ned ∧ NoPNN t.ned) := by
  unfold splitSure at hh
  obtain ⟨⟨lh, lt⟩, hl, hh⟩ := Option.bind_eq_some_iff.1 hh
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, hn, e⟩ := Option.map_eq_some_iff.1 hh
  cases e
  exact splitNeed_cnt hn

/-! ## `+split`: the entries -/

/-- One half that a gate of `+split` or `+into` makes of the entry `e`: entries at labels that differ (one entry
at most, but for the edited noun's half of `+soft-into`, which has one entry for each sibling of the way), with
the way of `e`, asking something, at the label of `e` or at a new label in `[b0, b1)`. -/
def HalfOf (b0 b1 : Nat) (e : LazyEnt LS) (xs : List (LazyEnt LS)) : Prop :=
  (xs.map fun x => x.o).Nodup ∧ ∀ x ∈ xs, x.way = e.way ∧ sureEmpty x.sure = false ∧ (x.o = e.o ∨ (b0 ≤ x.o ∧ x.o < b1))

/-- What a gate of `+split` or `+into` leaves at one entry, for the clauses of `NeedT`. -/
structure StepT (s s' : GenSf TM) (e : LazyEnt LS) (bh bt : List (LazyEnt LS)) : Prop where
  bo : s.g.bo ≤ s'.g.bo
  re : s.g.re ≤ s'.g.re
  hed : HalfOf s.g.bo s'.g.bo e bh
  tel : HalfOf s.g.bo s'.g.bo e bt
  regs : RegsLe s.g.re s'.g.re (flattenNeed e.sure.ned) (regsE bh ++ regsE bt)
  norm : NoPNN e.sure.ned → ∀ x, x ∈ bh ∨ x ∈ bt → NoPNN x.sure.ned

theorem entIf_half (b0 b1 : Nat) (e : LazyEnt LS) (sur : Sure LS) : HalfOf b0 b1 e (entIf e.o e.way sur) := by
  unfold entIf
  split
  · exact ⟨by simp, fun _ h => (by cases h)⟩
  · rename_i hh
    refine ⟨by simp, fun x hx => ?_⟩
    have hxe : x = ⟨e.o, e.way, sur⟩ := by simpa using hx
    subst hxe
    exact ⟨rfl, by simpa using hh, Or.inl rfl⟩

theorem entIf_regs (o : Nat) (way : LazyWay) (sur : Sure LS) (x : Nat) :
    (regsE (entIf o way sur)).count x ≤ (flattenNeed sur.ned).count x := by
  unfold entIf
  split
  · simp [regsE]
  · simp [regsE]

theorem entIf_sure {o : Nat} {way : LazyWay} {sur : Sure LS} {x : LazyEnt LS} (h : x ∈ entIf o way sur) :
    x.sure = sur := by
  unfold entIf at h
  split at h
  · cases h
  · have hxe : x = ⟨o, way, sur⟩ := by simpa using h
    subst hxe; rfl

theorem splitEnt_tidy {e : LazyEnt LS} {g g' : Gen TM} {bh bt : List (LazyEnt LS)}
    (h : splitEnt e g = some ((bh, bt), g')) (b1 : Nat) :
    g.re ≤ g'.re ∧ g'.bo = g.bo ∧ HalfOf g.bo b1 e bh ∧ HalfOf g.bo b1 e bt ∧
    RegsLe g.re g'.re (flattenNeed e.sure.ned) (regsE bh ++ regsE bt) ∧
    (NoPNN e.sure.ned → ∀ x, x ∈ bh ∨ x ∈ bt → NoPNN x.sure.ned) := by
  unfold splitEnt at h
  obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bindO_some h
  obtain ⟨e1, rfl⟩ := pureO_some h
  cases e1
  obtain ⟨c1, c2, c3, c4⟩ := splitSure_cnt h1
  refine ⟨c1, c2, entIf_half _ _ e sh, entIf_half _ _ e st, fun x => ?_, fun hn x hx => ?_⟩
  · have h1 := c3 x
    have h2 := entIf_regs e.o e.way sh x
    have h3 := entIf_regs e.o e.way st x
    simp only [List.count_append] at h1 ⊢
    omega
  · rcases hx with hx | hx
    · rw [entIf_sure hx]; exact (c4 hn).1
    · rw [entIf_sure hx]; exact (c4 hn).2

/-- `+soft-make`: no entry for a piece that asks nothing, else one entry at a new label. -/
theorem softMake_tidy {p : SoftPart} {x i : Nat} {way : LazyWay} {sur : Sure LS} {s s' : GenSf TM}
    {r : List (LazyEnt LS)} (h : softMake p x i way sur s = some (r, s')) :
    s'.g.re = s.g.re ∧ s.g.bo ≤ s'.g.bo ∧
    ((r = [] ∧ sureEmpty sur = true) ∨
      ∃ n, r = [⟨n, way, sur⟩] ∧ sureEmpty sur = false ∧ s.g.bo ≤ n ∧ n < s'.g.bo) := by
  unfold softMake at h
  by_cases he : sureEmpty sur = true
  · rw [if_pos he] at h
    obtain ⟨rfl, rfl⟩ := pureO_some h
    exact ⟨rfl, Nat.le_refl _, Or.inl ⟨rfl, he⟩⟩
  · rw [if_neg he] at h
    cases hr : softRel p.node p.pre x with
    | none => rw [hr] at h; cases h
    | some np =>
      obtain ⟨node, pre⟩ := np
      rw [hr] at h
      obtain ⟨n, s1, hn, h⟩ := bindO_some h
      obtain ⟨rfl, rfl⟩ := (softName_ret _ _).law hn
      obtain ⟨rfl, rfl⟩ := pureO_some h
      exact ⟨rfl, Nat.le_succ _, Or.inr ⟨_, rfl, by simpa using he, Nat.le_refl _, Nat.lt_succ_self _⟩⟩

theorem half_of_make {b0 b1 : Nat} {e : LazyEnt LS} {sur : Sure LS} {r : List (LazyEnt LS)}
    (h : (r = [] ∧ sureEmpty sur = true) ∨ ∃ n, r = [⟨n, e.way, sur⟩] ∧ sureEmpty sur = false ∧ b0 ≤ n ∧ n < b1) :
    HalfOf b0 b1 e r ∧ (∀ x, (regsE r).count x ≤ (flattenNeed sur.ned).count x) ∧ ∀ y ∈ r, y.sure = sur := by
  rcases h with ⟨rfl, _⟩ | ⟨n, rfl, hne, lo, hi⟩
  · exact ⟨⟨(by simp), fun _ h => (by cases h)⟩, fun x => (by simp [regsE]), fun _ h => (by cases h)⟩
  · refine ⟨⟨(by simp), fun x hx => ?_⟩, fun x => (by simp [regsE]), fun y hy => ?_⟩
    · have hx' : x = ⟨n, e.way, sur⟩ := by simpa using hx
      subst hx'; exact ⟨rfl, hne, Or.inr ⟨lo, hi⟩⟩
    · have hy' : y = ⟨n, e.way, sur⟩ := by simpa using hy
      subst hy'; rfl

theorem softSplit_tidy {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) : StepT s s' e bh bt := by
  unfold softSplit at h
  obtain ⟨p, s1, h1, h⟩ := bindO_some h
  obtain ⟨rfl, -⟩ := softSaneGot_law h1
  obtain ⟨u, s2, h2, h⟩ := bindO_some h
  have e2 : some ((), ({ s with sofp := HoonMap.del s.sofp e.o } : GenSf TM)) = some (u, s2) := h2
  cases e2
  obtain ⟨⟨sh, st⟩, s3, h3, h⟩ := bindO_some h
  obtain ⟨g3, hg3, rfl⟩ := liftS_law h3
  obtain ⟨c1, c2, c3, c4⟩ := splitSure_cnt hg3
  obtain ⟨xh, s4, h4, h⟩ := bindO_some h
  obtain ⟨xt, s5, h5, h⟩ := bindO_some h
  obtain ⟨e5, rfl⟩ := pureO_some h
  cases e5
  obtain ⟨d1, d2, d3⟩ := softMake_tidy h4
  obtain ⟨f1, f2, f3⟩ := softMake_tidy h5
  have c1' : s.g.re ≤ g3.re := c1
  have c2' : g3.bo = s.g.bo := c2
  have c3' : RegsLe s.g.re g3.re (flattenNeed e.sure.ned) (flattenNeed sh.ned ++ flattenNeed st.ned) := c3
  have d1' : s4.g.re = g3.re := d1
  have d2' : g3.bo ≤ s4.g.bo := d2
  have hbo : s.g.bo ≤ s5.g.bo := by omega
  have d3' := half_of_make (b0 := s.g.bo) (b1 := s5.g.bo) (e := e)
    (d3.imp id fun ⟨n, a, b, c, d⟩ => ⟨n, a, b, (by have c' : g3.bo ≤ n := c; omega), (by omega)⟩)
  have f3' := half_of_make (b0 := s.g.bo) (b1 := s5.g.bo) (e := e)
    (f3.imp id fun ⟨n, a, b, c, d⟩ => ⟨n, a, b, (by omega), d⟩)
  refine ⟨hbo, by omega, d3'.1, f3'.1, fun x => ?_, fun hn x hx => ?_⟩
  · have h1 := c3' x
    have h2 := d3'.2.1 x
    have h3 := f3'.2.1 x
    simp only [List.count_append] at h1 ⊢
    omega
  · rcases hx with hx | hx
    · rw [d3'.2.2 x hx]; exact (c4 hn).1
    · rw [f3'.2.2 x hx]; exact (c4 hn).2

/-- The gate of `+split` at one entry. -/
theorem splitEntS_tidy (e : LazyEnt LS) (s s' : GenSf TM) (bh bt : List (LazyEnt LS))
    (h : splitEntS e s = some ((bh, bt), s')) : StepT s s' e bh bt := by
  unfold splitEntS at h
  obtain ⟨sof, s1, h1, h⟩ := bindO_some h
  have e1 : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  cases e1
  cases hq : HoonMap.get s.sofp e.o with
  | some p =>
    rw [hq] at h
    exact softSplit_tidy h
  | none =>
    rw [hq] at h
    obtain ⟨g1, hg, rfl⟩ := liftS_law h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := splitEnt_tidy hg g1.bo
    exact ⟨Nat.le_of_eq c2.symm, c1, c3, c4, c5, c6⟩

/-- What the `spin` of a gate with `StepT` leaves: the halves `hed` and `tel` of the entries `es`. -/
structure SpinT (s s' : GenSf TM) (es hed tel : List (LazyEnt LS)) : Prop where
  bo : s.g.bo ≤ s'.g.bo
  re : s.g.re ≤ s'.g.re
  rel : ∀ x, x ∈ hed ∨ x ∈ tel → sureEmpty x.sure = false ∧
    ((∃ e ∈ es, e.o = x.o ∧ e.way = x.way) ∨ (s.g.bo ≤ x.o ∧ x.o < s'.g.bo))
  keys : (∀ e ∈ es, e.o < s.g.bo) → (es.map fun e => e.o).Nodup →
    (hed.map fun e => e.o).Nodup ∧ (tel.map fun e => e.o).Nodup ∧
    ∀ x ∈ hed, ∀ y ∈ tel, x.o = y.o → x.way = y.way
  regs : RegsLe s.g.re s'.g.re (regsE es) (regsE hed ++ regsE tel)
  norm : (∀ e ∈ es, NoPNN e.sure.ned) → ∀ x, x ∈ hed ∨ x ∈ tel → NoPNN x.sure.ned

theorem SpinT.nil (s : GenSf TM) : SpinT s s [] [] [] :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun x hx => (by rcases hx with hx | hx <;> cases hx),
    fun _ _ => ⟨List.nodup_nil, List.nodup_nil, fun _ h => (by cases h)⟩, RegsLe.refl _ _ _,
    fun _ x hx => (by rcases hx with hx | hx <;> cases hx)⟩

theorem mem_two {α : Type} {x : α} {b c bs cs : List α} (h : x ∈ b ++ bs ∨ x ∈ c ++ cs) :
    (x ∈ b ∨ x ∈ c) ∨ (x ∈ bs ∨ x ∈ cs) := by
  rcases h with h | h <;> rcases List.mem_append.1 h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem nodup_one (l : List (LazyEnt LS)) (hl : l.length ≤ 1) : (l.map fun e => e.o).Nodup := by
  match l, hl with
  | [], _ => exact List.nodup_nil
  | [a], _ => simp
  | a :: b :: r, hl => simp only [List.length_cons] at hl; omega

/-- **The `spin` of a gate of `+split` or `+into`**, for the clauses of `NeedT`. -/
theorem spinSplit_tidy {f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))}
    (hf : ∀ e s s' bh bt, f e s = some ((bh, bt), s') → StepT s s' e bh bt) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM) (hs ts : List (List (LazyEnt LS))),
      spinSplit f es s = some ((hs, ts), s') → SpinT s s' es hs.flatten ts.flatten := by
  intro es
  induction es with
  | nil =>
    intro s s' hs ts h
    simp only [spinSplit] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact SpinT.nil s
  | cons e rest ih =>
    intro s s' hs ts h
    simp only [spinSplit] at h
    obtain ⟨⟨b, c⟩, s1, h1, h⟩ := bindO_some h
    obtain ⟨⟨bs, cs⟩, s2, h2, h⟩ := bindO_some h
    obtain ⟨e1, rfl⟩ := pureO_some h
    cases e1
    have T := hf e s s1 b c h1
    have I := ih s1 s2 bs cs h2
    simp only [List.flatten_cons]
    refine ⟨Nat.le_trans T.bo I.bo, Nat.le_trans T.re I.re, ?rel, ?keys, ?regs, ?norm⟩
    case rel =>
      intro x hx
      rcases mem_two hx with hx | hx
      · have hh : x.way = e.way ∧ sureEmpty x.sure = false ∧ (x.o = e.o ∨ (s.g.bo ≤ x.o ∧ x.o < s1.g.bo)) := by
          rcases hx with hx | hx
          · exact T.hed.2 x hx
          · exact T.tel.2 x hx
        refine ⟨hh.2.1, ?_⟩
        rcases hh.2.2 with eo | ⟨lo, hi⟩
        · exact Or.inl ⟨e, List.mem_cons_self, eo.symm, hh.1.symm⟩
        · exact Or.inr ⟨lo, Nat.lt_of_lt_of_le hi I.bo⟩
      · obtain ⟨ne, hr⟩ := I.rel x hx
        refine ⟨ne, ?_⟩
        rcases hr with ⟨e2, he2, eq⟩ | ⟨lo, hi⟩
        · exact Or.inl ⟨e2, List.mem_cons_of_mem _ he2, eq⟩
        · exact Or.inr ⟨Nat.le_trans T.bo lo, hi⟩
    case keys =>
      intro hold hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hne, hnd'⟩ := hnd
      have ho := hold e List.mem_cons_self
      have hold1 : ∀ e2 ∈ rest, e2.o < s1.g.bo := fun e2 he2 =>
        Nat.lt_of_lt_of_le (hold e2 (List.mem_cons_of_mem _ he2)) T.bo
      obtain ⟨k1, k2, k3⟩ := I.keys hold1 hnd'
      have sep : ∀ x, x ∈ b ∨ x ∈ c → ∀ y, y ∈ bs.flatten ∨ y ∈ cs.flatten → x.o ≠ y.o := by
        intro x hx y hy eq
        have hxx : x.o = e.o ∨ (s.g.bo ≤ x.o ∧ x.o < s1.g.bo) := by
          rcases hx with hx | hx
          · exact (T.hed.2 x hx).2.2
          · exact (T.tel.2 x hx).2.2
        rcases (I.rel y hy).2 with ⟨e2, he2, eo2, _⟩ | ⟨lo, hi⟩
        · have := hold e2 (List.mem_cons_of_mem _ he2)
          rcases hxx with eo | ⟨lo', _⟩
          · exact hne (List.mem_map.2 ⟨e2, he2, (show e2.o = e.o by omega)⟩)
          · omega
        · have := T.bo
          rcases hxx with eo | ⟨_, hi'⟩ <;> omega
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_append]
        refine List.nodup_append.2 ⟨T.hed.1, k1, fun a ha a' ha' eq => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha'
        exact sep x (Or.inl hx) y (Or.inl hy) eq
      · rw [List.map_append]
        refine List.nodup_append.2 ⟨T.tel.1, k2, fun a ha a' ha' eq => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha'
        exact sep x (Or.inr hx) y (Or.inr hy) eq
      · intro x hx y hy eq
        rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
        · rw [(T.hed.2 x hx).1, (T.tel.2 y hy).1]
        · exact absurd eq (sep x (Or.inl hx) y (Or.inr hy))
        · exact absurd eq.symm (sep y (Or.inr hy) x (Or.inl hx))
        · exact k3 x hx y hy eq
    case regs =>
      intro x
      have h1 := T.regs x
      have h2 := I.regs x
      have := T.re
      have := I.re
      simp only [regsE, List.flatMap_cons, List.flatMap_append, List.count_append] at h1 h2 ⊢
      omega
    case norm =>
      intro hn x hx
      rcases mem_two hx with hx | hx
      · exact T.norm (hn e List.mem_cons_self) x hx
      · exact I.norm (fun e2 he2 => hn e2 (List.mem_cons_of_mem _ he2)) x hx

/-- The halves of a need, from the halves of its sure part and of its entries. -/
theorem halves_tidy {laz hed tel : Lazy LS} {s s1 s' : GenSf TM} (ht : NeedT laz)
    (hold : ∀ e ∈ laz.ents, e.o < s.g.bo) (hreg : ∀ x ∈ lazRegs laz, x < s.g.re)
    (hb : s.g.bo ≤ s1.g.bo) (hre : s.g.re ≤ s1.g.re)
    (hsur : RegsLe s.g.re s1.g.re (flattenNeed laz.sure.ned) (flattenNeed hed.sure.ned ++ flattenNeed tel.sure.ned))
    (hnor : NoPNN laz.sure.ned → NoPNN hed.sure.ned ∧ NoPNN tel.sure.ned)
    (sp : SpinT s1 s' laz.ents hed.ents tel.ents) :
    NeedT hed ∧ NeedT tel ∧ ApartT hed tel ∧ OriginW s.g.bo laz.ents hed.ents ∧
    OriginW s.g.bo laz.ents tel.ents ∧
    ∀ x ∈ lazRegs hed ++ lazRegs tel, (s.g.re ≤ x ∧ x < s'.g.re) ∨ x ∈ lazRegs laz := by
  have R : RegsLe s.g.re s'.g.re (lazRegs laz) (lazRegs hed ++ lazRegs tel) := by
    intro x
    have h1 := hsur x
    have h2 := sp.regs x
    have := sp.re
    simp only [lazRegs, List.count_append] at h1 h2 ⊢
    omega
  obtain ⟨nd, mem⟩ := R.nodup ht.regs hreg
  obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 nd
  obtain ⟨k1, k2, k3⟩ := sp.keys (fun e he => Nat.lt_of_lt_of_le (hold e he) hb) ht.keys
  have orig : ∀ x, x ∈ hed.ents ∨ x ∈ tel.ents → s.g.bo ≤ x.o ∨ ∃ e ∈ laz.ents, e.o = x.o ∧ e.way = x.way :=
    fun x hx => by
      rcases (sp.rel x hx).2 with h | ⟨lo, _⟩
      · exact Or.inr h
      · exact Or.inl (Nat.le_trans hb lo)
  exact ⟨⟨k1, nd1, fun x hx => (sp.rel x (Or.inl hx)).1, (hnor ht.norm.1).1,
      fun x hx => sp.norm ht.norm.2 x (Or.inl hx)⟩,
    ⟨k2, nd2, fun x hx => (sp.rel x (Or.inr hx)).1, (hnor ht.norm.1).2,
      fun x hx => sp.norm ht.norm.2 x (Or.inr hx)⟩,
    ⟨k3, fun x hx hx' => nd3 x hx x hx' rfl⟩, fun x hx => orig x (Or.inl hx), fun x hx => orig x (Or.inr hx), mem⟩

theorem splitLoopS_tidy {laz hed tel : Lazy LS} {o : Nat} {s s' : GenSf TM}
    (h : splitLoopS laz o s = some ((hed, tel), s')) :
    ∃ s1 : GenSf TM, s1.g.bo = s.g.bo ∧ s.g.re ≤ s1.g.re ∧
      RegsLe s.g.re s1.g.re (flattenNeed laz.sure.ned) (flattenNeed hed.sure.ned ++ flattenNeed tel.sure.ned) ∧
      (NoPNN laz.sure.ned → NoPNN hed.sure.ned ∧ NoPNN tel.sure.ned) ∧
      SpinT s1 s' laz.ents hed.ents tel.ents := by
  unfold splitLoopS at h
  obtain ⟨⟨sh, st⟩, s1, h1, h⟩ := bindO_some h
  obtain ⟨g1, hg1, rfl⟩ := liftS_law h1
  obtain ⟨c1, c2, c3, c4⟩ := splitSure_cnt hg1
  dsimp only at h
  by_cases hE : laz.ents.isEmpty = true
  · rw [if_pos hE] at h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    have hnil : laz.ents = [] := List.isEmpty_iff.1 hE
    refine ⟨(⟨g1, s.soft, s.sofp⟩ : GenSf TM), c2, c1, c3, c4, ?_⟩
    rw [hnil]
    exact SpinT.nil _
  · rw [if_neg hE] at h
    obtain ⟨⟨hs, ts⟩, s2, h2, h⟩ := bindO_some h
    obtain ⟨e, rfl⟩ := pureO_some h
    cases e
    exact ⟨(⟨g1, s.soft, s.sofp⟩ : GenSf TM), c2, c1, c3, c4, spinSplit_tidy splitEntS_tidy _ _ _ _ _ h2⟩

/-- **`+split` keeps the clauses of a need**: both halves have them, the halves are apart (one way at one label,
no register in common), every entry of a half is at a new label or has the label and the way of an entry of the
need, and every register of a half is new or a register of the need. -/
theorem splitLS_tidy {nex : NextL LS} {s s' : GenSf TM} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (ht : NeedT nex.laz)
    (hold : ∀ e ∈ nex.laz.ents, e.o < s.g.bo) (hreg : ∀ x ∈ lazRegs nex.laz, x < s.g.re) :
    NeedT hed ∧ NeedT tel ∧ ApartT hed tel ∧ OriginW s.g.bo nex.laz.ents hed.ents ∧
    OriginW s.g.bo nex.laz.ents tel.ents ∧
    ∀ x ∈ lazRegs hed ++ lazRegs tel, (s.g.re ≤ x ∧ x < s'.g.re) ∨ x ∈ lazRegs nex.laz := by
  unfold splitLS at h
  obtain ⟨o1, s1, h1, h⟩ := bindO_some h
  obtain ⟨g1, hg1, rfl⟩ := liftS_law h1
  obtain ⟨-, hbo1, hre⟩ := emit_law hg1
  obtain ⟨⟨hd, tl⟩, s2, h2, h⟩ := bindO_some h
  obtain ⟨e, rfl⟩ := pureO_some h
  cases e
  obtain ⟨sm, m1, m2, m3, m4, m5⟩ := splitLoopS_tidy h2
  have hb1 : s.g.bo ≤ g1.bo := by rw [hbo1]; exact Nat.le_succ _
  have hre' : g1.re = s.g.re := hre
  have m1' : sm.g.bo = g1.bo := m1
  have m2' : g1.re ≤ sm.g.re := m2
  have m3' : RegsLe g1.re sm.g.re (flattenNeed nex.laz.sure.ned)
      (flattenNeed hed.sure.ned ++ flattenNeed tel.sure.ned) := m3
  rw [hre'] at m3'
  exact halves_tidy ht hold hreg (by omega) (by omega) m3' m4 m5

/-! ## `+past` -/

/-- `+past` hands back the need it was given, or the sure part as the entry of the new block `bo-gen`; the
second only for a sure part that asks something. -/
theorem pastL_law {cod : Bell → Option Bool} {nex r : NextL LS} {nom : Nomm} {region : List Nat} {g g' : Gen TM}
    (h : pastL cod nex nom region g = some (r, g')) :
    r = nex ∨ (r = ⟨⟨Sure.bunt, ⟨g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 g.bo⟩ ∧
      sureEmpty nex.laz.sure = false) := by
  unfold pastL at h
  by_cases he : sureEmpty nex.laz.sure = true
  · rw [if_pos he] at h
    obtain ⟨rfl, -⟩ := pureO_some h
    exact Or.inl rfl
  · rw [if_neg he] at h
    cases hh : hinted cod nom with
    | none => rw [hh] at h; cases h
    | some b =>
      rw [hh] at h
      cases b with
      | false =>
        obtain ⟨rfl, -⟩ := pureO_some h
        exact Or.inl rfl
      | true =>
        obtain ⟨o, g1, h1, h⟩ := bindO_some h
        obtain ⟨rfl, -, -⟩ := emit_law h1
        obtain ⟨u, g2, h2, h⟩ := bindO_some h
        obtain ⟨rfl, -⟩ := pureO_some h
        exact Or.inr ⟨rfl, by simpa using he⟩

/-- The need that `+past` makes has the clauses, when the label of the new block is above every entry. -/
theorem NeedT.past {laz : Lazy LS} {b : Nat} (ht : NeedT laz) (hne : sureEmpty laz.sure = false)
    (hold : ∀ e ∈ laz.ents, e.o < b) : NeedT ⟨Sure.bunt, ⟨b, [], laz.sure⟩ :: laz.ents⟩ := by
  refine ⟨?_, ?_, fun e he => ?_, trivial, fun e he => ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by
      obtain ⟨e, he, eq⟩ := List.mem_map.1 hm
      have := hold e he
      have eq' : e.o = b := eq
      omega, ht.keys⟩
  · have e : lazRegs (⟨Sure.bunt, ⟨b, [], laz.sure⟩ :: laz.ents⟩ : Lazy LS) = lazRegs laz := by
      simp [lazRegs, regsE, Sure.bunt, flattenNeed]
    rw [e]; exact ht.regs
  · rcases List.mem_cons.1 he with rfl | he
    · exact hne
    · exact ht.ne e he
  · rcases List.mem_cons.1 he with rfl | he
    · exact ht.norm.1
    · exact ht.norm.2 e he

theorem lazRegs_past (laz : Lazy LS) (b : Nat) :
    lazRegs (⟨Sure.bunt, ⟨b, [], laz.sure⟩ :: laz.ents⟩ : Lazy LS) = lazRegs laz := by
  simp [lazRegs, regsE, Sure.bunt, flattenNeed]

end Formalization.SkaModel.Total
