import proofs.Link.Compile.RetsSccN
import proofs.Link.Compile.RetsKeys
import proofs.Link.Compile.InlOrder
import proofs.Link.Compile.BodyInv
import proofs.Link.Compile.Forms

/-!
# `+rets-scc` of the Nock against the model of the arm

`retsSccN` (`RetsSccN.lean`) is the arm as the Nock computes it, on the cache of the poke model; `retsScc`
(`proofs/Model/Ska/Rets.lean`) is the model that the laws of the table of shapes are about.  **`retsSccN_run`**: at a
class of the table, from a cache whose `sccs.cache` is the one of the call, whose `inl.cache` has the table's nomms and
whose `rets.cache` is good, `retsSccN` returns at some depth, and what it returns is `RetsRun` (`BodyInv.lean`): the
step `RetsStep` of `rets.cache`, `inl.cache` entered at the bells with a new entry, nothing else moved.

* The Nock takes the callees of a member from a set, the model from a list; the model is taken here at the list of
  the set (`kidsR`), which has the same members (`mem_kidsR`), and neither the rank nor (RETS-GOOD) reads the order.
* `Went c c1 ent`: what a stretch of the arm does to the cache: `ent` the members that it entered `+inlined` at.  It
  composes (`Went.trans`, `fold_sim`).
* `retsTrapN_sim`: the fixed point of the forms, on the map `loc`.
* `retsSccN_sim`: the arm, by induction on the depth.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-! ## The fixed point -/

section Trap

variable {T : Drv.Tab} {hot : Bell → Bool}

theorem retsStepN_sim {sc : FinMap Bell Unit} {inlc : FinMap Bell Nomm} {ext : FinMap Bell Rets} {m : Bell}
    (hm : Treap.get inlc m = T.inl m) {any : Bool} {lm : FinMap Bell ProdForm} {y : Bool × Loc}
    (h : retsStep T.inl hot (tapKeys sc) (Treap.get ext) (any, Treap.get lm) m = some y) :
    ∃ lm', retsStepN hot sc inlc ext m any lm = some (y.1, lm') ∧ y.2 = Treap.get lm' := by
  unfold retsStep at h
  unfold retsStepN
  by_cases hh : hot m = true
  · rw [ite_eq_left hh] at h ⊢
    cases h
    exact ⟨lm, rfl, rfl⟩
  · rw [ite_eq_right hh] at h ⊢
    rw [hm]
    cases hn : T.inl m with
    | none => rw [hn] at h; cases h
    | some nm =>
      rw [hn] at h
      simp only [Option.bind_some] at h ⊢
      cases hf : formOf nm ProdForm.one (tapKeys sc) (Treap.get lm) (Treap.get ext) with
      | none => rw [hf] at h; cases h
      | some f0 =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h ⊢
        by_cases hc : formCap f0 formDepth = (Treap.get lm m).getD ProdForm.top
        · rw [ite_eq_left hc] at h ⊢
          cases h
          exact ⟨lm, rfl, rfl⟩
        · rw [ite_eq_right hc] at h ⊢
          cases h
          refine ⟨_, rfl, funext fun b => ?_⟩
          show (if b = m then some (formCap f0 formDepth) else Treap.get lm b) = _
          rw [Treap.get_put]

theorem retsRoundN_sim {sc : FinMap Bell Unit} {inlc : FinMap Bell Nomm} {ext : FinMap Bell Rets} :
    ∀ (l : List Bell), (∀ m ∈ l, Treap.get inlc m = T.inl m) → ∀ (any : Bool) (lm : FinMap Bell ProdForm)
      (y : Bool × Loc), l.foldlM (retsStep T.inl hot (tapKeys sc) (Treap.get ext)) (any, Treap.get lm) = some y →
      ∃ lm', l.foldlM (fun s p => retsStepN hot sc inlc ext p s.1 s.2) (any, lm) = some (y.1, lm') ∧
        y.2 = Treap.get lm'
  | [], _, any, lm, y, h => by
    cases h
    exact ⟨lm, rfl, rfl⟩
  | m :: l, hl, any, lm, y, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lm1, h1, e1⟩ := retsStepN_sim (hl m List.mem_cons_self) hz
    obtain ⟨z1, z2⟩ := z
    simp only at h1 e1
    subst e1
    obtain ⟨lm2, h2, e2⟩ := retsRoundN_sim l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) z1 lm1 y h
    refine ⟨lm2, ?_, e2⟩
    rw [List.foldlM_cons]
    show (retsStepN hot sc inlc ext m any lm).bind _ = _
    rw [h1]
    exact h2

/-- **The trap**, where `inl.cache` has the table's nomm of every member. -/
theorem retsTrapN_sim {sc : FinMap Bell Unit} {c : CacheX}
    (hl : ∀ m ∈ tapKeys sc, Treap.get c.rest.inl m = T.inl m) :
    ∀ (fuel : Nat) (lm : FinMap Bell ProdForm) (loc : Loc),
      retsLoop T.inl hot (tapKeys sc) (Treap.get c.rest.rets) fuel (Treap.get lm) = some loc →
      ∃ lm', retsTrapN hot sc (tapKeys sc) c fuel lm = some (retsEndN (tapKeys sc) c lm') ∧ loc = Treap.get lm'
  | 0, lm, loc, h => by
    rw [retsLoop] at h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lm1, h1, e1⟩ := retsRoundN_sim (tapKeys sc) hl false lm y hy
    refine ⟨if y.1 = true then Treap.empty else lm1, ?_, ?_⟩
    · have h1' : retsRoundN hot sc c.rest.inl c.rest.rets (tapKeys sc) lm = some (y.1, lm1) := h1
      rw [retsTrapN, h1']
      rfl
    · rw [← h]
      by_cases hy1 : y.1 = true
      · rw [ite_eq_left hy1, ite_eq_left hy1]
        exact funext fun b => (Treap.get_empty b).symm
      · rw [ite_eq_right hy1, ite_eq_right hy1, e1]
  | fuel + 1, lm, loc, h => by
    rw [retsLoop] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lm1, h1, e1⟩ := retsRoundN_sim (tapKeys sc) hl false lm y hy
    have hb : retsTrapN hot sc (tapKeys sc) c (fuel + 1) lm =
        if y.1 = true then retsTrapN hot sc (tapKeys sc) c fuel lm1 else some (retsEndN (tapKeys sc) c lm1) := by
      have h1' : retsRoundN hot sc c.rest.inl c.rest.rets (tapKeys sc) lm = some (y.1, lm1) := h1
      rw [retsTrapN, h1']
      rfl
    rw [hb]
    by_cases hy1 : y.1 = true
    · rw [ite_eq_left hy1] at h ⊢
      rw [e1] at h
      exact retsTrapN_sim hl fuel lm1 loc h
    · rw [ite_eq_right hy1] at h ⊢
      cases h
      exact ⟨lm1, rfl, e1⟩

theorem get_loc0 (hot : Bell → Bool) : ∀ (l : List Bell) (acc : FinMap Bell ProdForm) (b : Bell),
    Treap.get ((l.filterMap (retsHotOneN hot)).foldl (fun m p => Treap.put m p.1 p.2) acc) b =
      if b ∈ l ∧ hot b = true then some ProdForm.one else Treap.get acc b
  | [], acc, b => by simp
  | a :: l, acc, b => by
    by_cases ha : hot a = true
    · rw [List.filterMap_cons_some (show retsHotOneN hot a = some (a, ProdForm.one) by
        unfold retsHotOneN; rw [ite_eq_left ha]), List.foldl_cons, get_loc0 hot l]
      simp only [Treap.get_put, List.mem_cons]
      by_cases e : a = b
      · subst e; simp [ha]
      · simp [Ne.symm e]
    · rw [List.filterMap_cons_none (show retsHotOneN hot a = none by
        unfold retsHotOneN; rw [ite_eq_right ha]), get_loc0 hot l]
      by_cases e : b = a
      · subst e; simp [ha]
      · simp [e]

theorem retsLoc0N_get (hot : Bell → Bool) (l : List Bell) :
    Treap.get (retsLoc0N hot l : FinMap Bell ProdForm) = retsLoc0 hot l := by
  funext b
  unfold retsLoc0N retsLoc0
  rw [get_loc0, Treap.get_empty]

theorem get_retsEnd (lm : FinMap Bell ProdForm) : ∀ (l : List Bell) (acc : FinMap Bell Rets) (b : Bell),
    Treap.get ((l.map (retsOneN lm)).foldl (fun m p => Treap.put m p.1 p.2) acc) b =
      if b ∈ l then some (retsOf (Treap.get lm) b) else Treap.get acc b
  | [], acc, b => by simp
  | a :: l, acc, b => by
    rw [List.map_cons, List.foldl_cons, get_retsEnd lm l]
    simp only [retsOneN, Treap.get_put, List.mem_cons]
    by_cases hb : b ∈ l
    · simp [hb]
    · by_cases e : a = b
      · subst e; simp [retsOf]
      · simp [hb, Ne.symm e]

end Trap

/-! ## A stretch of the arm -/

/-- **What a stretch of the arm does to the cache**, `ent` the members it entered `+inlined` at. -/
structure Went (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (c c1 : CacheX) (ent : List Bell) :
    Prop where
  mono : c1.mono = c.mono
  nary : c1.nary = c.nary
  sccs : c1.sccs = c.sccs
  sure : c1.rest.sure = c.rest.sure
  tab : InlTab T c.rest.inl → InlTab T c1.rest.inl
  keep : ∀ b, Treap.get c.rest.rets b ≠ none → Treap.get c1.rest.rets b ≠ none
  inl : ∃ bs : List Bell,
    (∀ b, b ∈ bs ↔ (b ∈ ent ∨ (Treap.get c1.rest.rets b ≠ none ∧ Treap.get c.rest.rets b = none))) ∧
    bs.foldlM (inlEnterO T S n) c.rest.inl = some c1.rest.inl

section

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat}

theorem Went.refl (c : CacheX) : Went T S n c c [] :=
  ⟨rfl, rfl, rfl, rfl, id, fun _ h => h, [], fun b => ⟨fun h => (by cases h), fun h =>
    h.elim (fun h => by cases h) (fun h => absurd h.2 h.1)⟩, rfl⟩

theorem Went.trans {c c1 c2 : CacheX} {e1 e2 : List Bell} (h1 : Went T S n c c1 e1) (h2 : Went T S n c1 c2 e2) :
    Went T S n c c2 (e1 ++ e2) := by
  obtain ⟨b1, m1, f1⟩ := h1.inl
  obtain ⟨b2, m2, f2⟩ := h2.inl
  refine ⟨h2.mono.trans h1.mono, h2.nary.trans h1.nary, h2.sccs.trans h1.sccs, h2.sure.trans h1.sure,
    fun h => h2.tab (h1.tab h), fun b h => h2.keep b (h1.keep b h), b1 ++ b2, fun b => ?_,
    foldlM_app _ _ _ _ _ _ f1 f2⟩
  rw [List.mem_append, m1 b, m2 b, new_trans h1.keep h2.keep b, List.mem_append]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- A bell that was entered has the table's nomm. -/
theorem Went.at_ent {c c1 : CacheX} {ent : List Bell} (h : Went T S n c c1 ent) (hI : InlTab T c.rest.inl) {m : Bell}
    (hm : m ∈ ent) : Treap.get c1.rest.inl m = T.inl m := by
  obtain ⟨bs, hb, hf⟩ := h.inl
  have hc := inlRoots_char n bs _ _ hf m
  by_cases hp : ∃ b, b ∈ bs ∧ InlReach T S c.rest.inl b m
  · exact hc.1 hp
  · rw [hc.2 hp]
    cases hg : Treap.get c.rest.inl m with
    | none => exact absurd ⟨m, (hb m).mpr (Or.inl hm), InlReach.self hg⟩ hp
    | some v => exact (hI m v hg).symm

/-- **What the table `x` of the model and the cache `c` of the Nock have in common** inside the arm; `G` is what
holds of the table. -/
structure StR (T : Drv.Tab) (sccs0 : FinMap Bell (FinMap Bell Unit)) (G : RTbl → Prop) (x : RTbl) (c : CacheX) :
    Prop where
  rd : ∀ b, rget x b = Treap.get c.rest.rets b
  good : G x
  sccs : c.sccs = sccs0
  tab : InlTab T c.rest.inl

/-- **A fold of the model's steps is a fold of the Nock's.** -/
theorem fold_sim {α : Type} {sccs0 : FinMap Bell (FinMap Bell Unit)} {G : RTbl → Prop}
    {f : RTbl → α → Option RTbl} {g : CacheX → α → Option CacheX} (e : α → List Bell) :
    ∀ (l : List α), (∀ a ∈ l, ∀ x c x', StR T sccs0 G x c → f x a = some x' →
        ∃ c', g c a = some c' ∧ StR T sccs0 G x' c' ∧ Went T S n c c' (e a)) →
      ∀ x c x', StR T sccs0 G x c → l.foldlM f x = some x' →
        ∃ c', l.foldlM g c = some c' ∧ StR T sccs0 G x' c' ∧ Went T S n c c' (l.flatMap e)
  | [], _, x, c, x', hs, h => by
    cases h
    exact ⟨c, rfl, hs, Went.refl c⟩
  | a :: l, hl, x, c, x', hs, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1, g1, s1, w1⟩ := hl a List.mem_cons_self x c z hs hz
    obtain ⟨c2, g2, s2, w2⟩ := fold_sim e l (fun a ha => hl a (List.mem_cons_of_mem _ ha)) z c1 x' s1 h
    refine ⟨c2, ?_, s2, ?_⟩
    · rw [List.foldlM_cons, g1]
      exact g2
    · rw [List.flatMap_cons]
      exact w1.trans w2

end

/-! ## The callees as the Nock takes them -/

/-- The callees of a member in the order of the set of the Nock. -/
noncomputable def kidsR (T : Drv.Tab) (kids : Nomm → Nomm → FinMap Bell Unit) (m : Bell) : List Bell :=
  (T.inl m).elim [] fun a => (T.code m).elim [] fun b => rapKeys (kids a b)

/-- The set `kids` has the members of the two callee lists. -/
def KidsAre (kids : Nomm → Nomm → FinMap Bell Unit) : Prop :=
  ∀ a b k, Treap.has (kids a b) k = true ↔ k ∈ nommCallees a ∨ k ∈ nommCallees b

section

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {kids : Nomm → Nomm → FinMap Bell Unit}

theorem mem_kidsR (hk : KidsAre kids) {m : Bell} (hc : (T.code m).isSome = true) (hi : (T.inl m).isSome = true)
    (c : Bell) : c ∈ kidsR T kids m ↔ c ∈ retsKids T m := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hc
  unfold kidsR retsKids
  rw [ha, hb]
  simp only [Option.elim_some, List.mem_append]
  rw [mem_rapKeys, ← hk a b c]
  unfold Treap.has
  rw [Option.isSome_iff_exists]

/-- (RETS-GOOD) reads the callees as a set. -/
theorem retsGood_kids {inl : Bell → Option Nomm} {hot : Bell → Bool} {D : Bell → Prop} {k k' S' : Bell → List Bell}
    (h : ∀ m, D m → ∀ c, c ∈ k' m → c ∈ k m) {r : RTbl} (hg : RetsGood inl hot D k S' r) :
    RetsGood inl hot D k' S' r :=
  ⟨hg.dom, hg.whole, fun b hb c hc => hg.closed b hb c (h b (hg.dom b hb) c hc), hg.fixed⟩

/-- (RETS-GOOD) reads the entries only. -/
theorem retsGood_rget {inl : Bell → Option Nomm} {hot : Bell → Bool} {D : Bell → Prop} {k S' : Bell → List Bell}
    {r r' : RTbl} (e : ∀ b, rget r' b = rget r b) (hg : RetsGood inl hot D k S' r) : RetsGood inl hot D k S' r' := by
  have ehas : ∀ b, RetsHas r' b ↔ RetsHas r b := fun b => by unfold RetsHas; rw [e]
  have ef : rget r' = rget r := funext e
  refine ⟨fun b hb => hg.dom b ((ehas b).mp hb), fun b hb m hm => (ehas m).mpr (hg.whole b ((ehas b).mp hb) m hm),
    fun b hb c hc => (ehas c).mpr (hg.closed b ((ehas b).mp hb) c hc), fun b v hv => ?_⟩
  rw [ef] at hv ⊢
  exact hg.fixed b v hv

end

/-! ## The arm -/

/-- **What the arm asks of the tables of the call**, on a set `P` of bells that is closed under the callees and the
classes: `+inlined` on a cache returns the table's nomm and enters its bells (`inlinedX_closing`), `sccs.cache` has
the class of every bell. -/
structure RetsEnv (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (P : Bell → Prop)
    (sccs0 : FinMap Bell (FinMap Bell Unit)) (inl : Bell → CacheX → Option (Nomm × CacheX))
    (kids : Nomm → Nomm → FinMap Bell Unit) : Prop where
  rank : RRank T S
  nomm : ∀ m, (T.code m).isSome = true → ∃ nm, T.inl m = some nm ∧ Bake.NoEdit0 nm
  kids : KidsAre kids
  kid : ∀ m c, P m → (T.code m).isSome = true → c ∈ retsKids T m → P c
  cls : ∀ b, P b → ∃ s, Treap.get sccs0 b = some s ∧ (S b).1 = tapKeys s ∧ ∀ x ∈ tapKeys s, P x
  inl : ∀ (c : CacheX) b m, P b → T.inl b = some m → c.sccs = sccs0 → InlTab T c.rest.inl →
    ∃ J, inl b c = some (m, setInl c J) ∧ inlEnterO T S n c.rest.inl b = some J ∧ InlTab T J

section

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {P : Bell → Prop}
variable {sccs0 : FinMap Bell (FinMap Bell Unit)} {inl : Bell → CacheX → Option (Nomm × CacheX)}
variable {kids : Nomm → Nomm → FinMap Bell Unit}

theorem RetsEnv.mem (E : RetsEnv T S n P sccs0 inl kids) {m : Bell} (hm : (T.code m).isSome = true) (c : Bell) :
    c ∈ kidsR T kids m ↔ c ∈ retsKids T m :=
  mem_kidsR E.kids hm (by
    obtain ⟨nm, h, -⟩ := E.nomm m hm
    rw [h]; rfl) c

/-- The rank of the callees, on the list of the set. -/
theorem RetsEnv.rankR (E : RetsEnv T S n P sccs0 inl kids) {rk : Bell → Nat}
    (hK : KidRank (fun b => (T.code b).isSome = true) (retsKids T) (fun b => (S b).1) rk) :
    KidRank (fun b => (T.code b).isSome = true) (kidsR T kids) (fun b => (S b).1) rk where
  kid := fun m c hm hc => hK.kid m c hm ((E.mem hm c).mp hc)
  self := hK.self
  cls := hK.cls

theorem RetsEnv.sub (E : RetsEnv T S n P sccs0 inl kids) (hcode : ∀ m nm, T.inl m = some nm → (T.code m).isSome = true) :
    ∀ m nm, T.inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kidsR T kids m := fun m nm h c hc =>
  (E.mem (hcode m nm h) c).mpr (retsKids_inl h hc)

/-- **`+rets-scc` of the Nock is the model's**, at every depth: on a cache that reads as the table `r`, where the model
returns `r'` the Nock returns a cache that reads as `r'`, and the stretch is `Went` with the new entries. -/
theorem retsSccN_sim (E : RetsEnv T S n P sccs0 inl kids)
    (hcode : ∀ m nm, T.inl m = some nm → (T.code m).isSome = true) {rk : Bell → Nat}
    (hK : KidRank (fun b => (T.code b).isSome = true) (retsKids T) (fun b => (S b).1) rk) :
    ∀ (d : Nat) (sc : FinMap Bell Unit) (r r' : RTbl) (c : CacheX),
      (∀ m ∈ tapKeys sc, P m ∧ (T.code m).isSome = true ∧ (S m).1 = tapKeys sc) →
      StR T sccs0 (RetsGood T.inl (fun b => (T.hot b).isSome) (fun b => (T.code b).isSome = true) (kidsR T kids)
        (fun b => (S b).1)) r c →
      retsScc T.inl (fun b => (T.hot b).isSome) (kidsR T kids) (fun b => (S b).1) d (tapKeys sc) r = some r' →
      ∃ c', retsSccN inl T.code kids (fun b => (T.hot b).isSome) d sc c = some c' ∧
        StR T sccs0 (RetsGood T.inl (fun b => (T.hot b).isSome) (fun b => (T.code b).isSome = true) (kidsR T kids)
          (fun b => (S b).1)) r' c' ∧ Went T S n c c' [] := by
  have hK' := E.rankR hK
  have hsub := E.sub hcode
  intro d
  induction d with
  | zero => intro sc r r' c _ _ h; simp [retsScc] at h
  | succ d ih =>
    intro sc r r' c hcl hs h
    have hgood' := (retsScc_spec hK' hsub (d + 1) (tapKeys sc) r r' (fun m hm => (hcl m hm).2) hs.good h).good
    have hall : (tapKeys sc).all (fun m => (rget r m).isSome) = (tapKeys sc).all fun b => Treap.has c.rest.rets b := by
      congr 1
      funext m
      rw [hs.rd m]
      rfl
    unfold retsScc at h
    rw [hall] at h
    rw [retsSccN]
    unfold retsSccStep
    by_cases ha : ((tapKeys sc).all fun b => Treap.has c.rest.rets b) = true
    · rw [ite_eq_left ha] at h ⊢
      cases h
      exact ⟨c, rfl, hs, Went.refl c⟩
    · rw [ite_eq_right ha] at h ⊢
      obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      -- no member has an entry
      have hnone : ∀ m ∈ tapKeys sc, Treap.get c.rest.rets m = none := by
        intro m hm
        cases hg : Treap.get c.rest.rets m with
        | none => rfl
        | some v =>
          refine absurd (List.all_eq_true.mpr fun x hx => ?_) ha
          have := hs.good.whole m (by unfold RetsHas; rw [hs.rd, hg]; rfl) x (by
            show x ∈ (S m).1
            rw [(hcl m hm).2.2]; exact hx)
          unfold RetsHas at this
          rw [hs.rd] at this
          exact this
      -- the walk over the members
      obtain ⟨c1, g1, s1, w1⟩ := fold_sim (S := S) (n := n) (g := fun s p =>
          retsMemN inl T.code kids (retsSccN inl T.code kids (fun b => (T.hot b).isSome) d) sc p s) (fun m => [m])
        (tapKeys sc) (by
          intro m hm x cx x' hx hx'
          obtain ⟨hPm, hDm, hSm⟩ := hcl m hm
          obtain ⟨nm, hnm, hx'⟩ := Option.bind_eq_some_iff.mp hx'
          obtain ⟨nc, hnc⟩ := Option.isSome_iff_exists.mp hDm
          obtain ⟨J, i1, i2, i3⟩ := E.inl cx m nm hPm hnm hx.sccs hx.tab
          have hstart : StR T sccs0 (RetsGood T.inl (fun b => (T.hot b).isSome) (fun b => (T.code b).isSome = true)
              (kidsR T kids) (fun b => (S b).1)) x (setInl cx J) := ⟨hx.rd, hx.good, hx.sccs, i3⟩
          have wstart : Went T S n cx (setInl cx J) [m] :=
            ⟨rfl, rfl, rfl, rfl, fun _ => i3, fun _ h => h, [m], fun b =>
              ⟨fun h => Or.inl h, fun h => h.elim id fun h => absurd h.2 h.1⟩, by
                rw [List.foldlM_cons, i2]; rfl⟩
          have hkm : kidsR T kids m = rapKeys (kids nm nc) := by
            unfold kidsR
            rw [hnm, hnc]
            rfl
          obtain ⟨c2, g2, s2, w2⟩ := fold_sim (S := S) (n := n) (g := fun s k =>
              retsKidN (retsSccN inl T.code kids (fun b => (T.hot b).isSome) d) sc k s) (fun _ => [])
            (kidsR T kids m) (by
              intro k hk y cy y' hy hy'
              unfold retsKidN
              have hcond : (Treap.has sc k || Treap.has cy.rest.rets k) = true ↔
                  (k ∈ tapKeys sc ∨ (rget y k).isSome = true) := by
                rw [Bool.or_eq_true, mem_tapKeys_has, hy.rd]
                rfl
              by_cases hc : k ∈ tapKeys sc ∨ (rget y k).isSome = true
              · rw [ite_eq_left hc] at hy'
                rw [ite_eq_left (hcond.mpr hc)]
                cases hy'
                exact ⟨cy, rfl, hy, Went.refl cy⟩
              · rw [ite_eq_right hc] at hy'
                rw [ite_eq_right (fun h => hc (hcond.mp h))]
                have hPk := E.kid m k hPm hDm ((E.mem hDm k).mp hk)
                obtain ⟨s, hsg, hSk, hPs⟩ := E.cls k hPk
                have hDk := (hK'.kid m k hDm hk).1
                rw [hy.sccs, hsg]
                refine ih s y y' cy (fun b hb => ⟨hPs b hb, ?_⟩) hy (by rw [← hSk]; exact hy')
                have := hK'.cls k b hDk (by show b ∈ (S k).1; rw [hSk]; exact hb)
                exact ⟨this.1, this.2.2.trans hSk⟩)
            x (setInl cx J) x' hstart hx'
          refine ⟨c2, ?_, s2, ?_⟩
          · show retsMemN _ _ _ _ _ _ _ = _
            unfold retsMemN
            rw [i1, Option.bind_some, hnc, Option.bind_some]
            rw [hkm] at g2
            unfold rapKeys at g2
            rw [List.foldlM_map] at g2
            exact g2
          · have := wstart.trans w2
            have e0 : (kidsR T kids m).flatMap (fun _ => ([] : List Bell)) = [] := by simp
            rw [e0, List.append_nil] at this
            exact this)
        r c r1 hs h1
      have w1' : Went T S n c c1 (tapKeys sc) := by
        have e0 : (tapKeys sc).flatMap (fun m => [m]) = tapKeys sc := by simp
        rw [e0] at w1
        exact w1
      -- the fixed point
      unfold retsFix at h2
      obtain ⟨loc, hloc, rfl⟩ := Option.map_eq_some_iff.mp h2
      have er : rget r1 = Treap.get c1.rest.rets := funext s1.rd
      rw [er, ← retsLoc0N_get] at hloc
      obtain ⟨lm, ht, rfl⟩ := retsTrapN_sim (fun m hm => w1'.at_ent hs.tab hm) retsFuel _ loc hloc
      have hrd : ∀ b, Treap.get (retsEndN (tapKeys sc) c1 lm).rest.rets b =
          if b ∈ tapKeys sc then some (retsOf (Treap.get lm) b) else Treap.get c1.rest.rets b :=
        get_retsEnd lm (tapKeys sc) c1.rest.rets
      refine ⟨retsEndN (tapKeys sc) c1 lm, ?_, ⟨fun b => ?_, hgood', s1.sccs, s1.tab⟩, ?_⟩
      · rw [g1]
        exact ht
      · rw [hrd, rget_append_new, s1.rd]
      · obtain ⟨bs, hbs, hf⟩ := w1'.inl
        refine ⟨w1'.mono, w1'.nary, w1'.sccs, w1'.sure, w1'.tab, fun b hb => ?_, bs, fun b => ?_, hf⟩
        · rw [hrd]
          by_cases hm : b ∈ tapKeys sc
          · rw [ite_eq_left hm]; exact fun e => by cases e
          · rw [ite_eq_right hm]; exact w1'.keep b hb
        · rw [hbs b, hrd]
          by_cases hm : b ∈ tapKeys sc
          · rw [ite_eq_left hm]
            exact ⟨fun _ => Or.inr ⟨fun e => (by cases e), hnone b hm⟩, fun _ => Or.inl hm⟩
          · rw [ite_eq_right hm]
            constructor
            · rintro (h | h)
              · exact absurd h hm
              · exact Or.inr h
            · rintro (h | h)
              · cases h
              · exact Or.inr h

/-- **`+rets-scc` of the Nock returns at a class of the table, and what it returns is `RetsRun`.** -/
theorem retsSccN_run (E : RetsEnv T S n P sccs0 inl kids)
    (hcode : ∀ m nm, T.inl m = some nm → (T.code m).isSome = true) {sc : FinMap Bell Unit}
    (hcl : ∀ m ∈ tapKeys sc, P m ∧ (T.code m).isSome = true ∧ (S m).1 = tapKeys sc) (c : CacheX)
    (hc : c.sccs = sccs0) (hI : InlTab T c.rest.inl) (hg : RGood T S (rtab c.rest.rets)) :
    ∃ d c1, retsSccN inl T.code kids (fun b => (T.hot b).isSome) d sc c = some c1 ∧
      RetsRun T S n (tapKeys sc) c c1 := by
  obtain ⟨rk, hK⟩ := E.rank
  have hK' := E.rankR hK
  have hsub := E.sub hcode
  -- a depth above the rank of the members
  have hb : ∃ d, d ≠ 0 ∧ ∀ m ∈ tapKeys sc, rk m < d := by
    generalize tapKeys sc = l
    induction l with
    | nil => exact ⟨1, Nat.one_ne_zero, fun m hm => by cases hm⟩
    | cons a l ih =>
      obtain ⟨d, h0, h⟩ := ih
      refine ⟨d + rk a + 1, Nat.succ_ne_zero _, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with e | hm
      · subst e; omega
      · have := h m hm; omega
  obtain ⟨d, hd0, hd⟩ := hb
  have hg' := retsGood_kids (fun m hm k hk => (E.mem hm k).mp hk) hg
  have hret := retsScc_isSome (inl := T.inl) (hot := fun b => (T.hot b).isSome) hK' E.nomm d (tapKeys sc)
    (rtab c.rest.rets) (fun m hm => ⟨(hcl m hm).2.1, hd m hm, fun x hx => by
      have hx' : x ∈ (S m).1 := hx
      rw [(hcl m hm).2.2] at hx'; exact hx'⟩) hd0
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hret
  obtain ⟨c1, h1, s1, w1⟩ := retsSccN_sim E hcode hK d sc (rtab c.rest.rets) r' c hcl
    ⟨fun b => rget_rtab _ b, hg', hc, hI⟩ hr'
  have hL := retsScc_spec hK' hsub d (tapKeys sc) _ r' (fun m hm => (hcl m hm).2) hg' hr'
  have hhas : ∀ b, RetsHas r' b ↔ Treap.get c1.rest.rets b ≠ none := fun b => by
    unfold RetsHas
    rw [s1.rd b]
    cases Treap.get c1.rest.rets b <;> simp
  refine ⟨d, c1, h1, w1.mono, w1.nary, w1.sccs, w1.sure, ⟨fun _ => ?_, fun b v hv => ?_, fun b hb => ?_,
    fun K hKc hr hX b hb => ?_⟩, ?_⟩
  · exact retsGood_kids (fun m hm k hk => (E.mem hm k).mpr hk)
      (retsGood_rget (fun b => (rget_rtab _ b).trans (s1.rd b).symm) s1.good)
  · rw [← s1.rd b]
    exact hL.ext b v (by rw [rget_rtab]; exact hv)
  · exact (hhas b).mp (hL.mem b hb)
  · -- a closed set, cut to the bells with code
    have hK2 : KClosed (kidsR T kids) (fun b => (S b).1) fun b => K b ∧ (T.code b).isSome = true :=
      ⟨fun b hb m hm => ⟨hKc.mem b hb.1 m hm, (hK'.cls b m hb.2 hm).1⟩,
        fun b hb k hk => ⟨hKc.kid b hb.1 k ((E.mem hb.2 k).mp hk), (hK'.kid b k hb.2 hk).1⟩⟩
    exact (retsScc_min hK2 d (tapKeys sc) _ r' (fun m hm => ⟨hX m hm, (hcl m hm).2.1⟩)
      (fun b hb => ⟨hr b ((hasR_iff _ b).mp hb), hg'.dom b hb⟩) hr' b ((hhas b).mpr hb)).1
  · obtain ⟨bs, hbs, hf⟩ := w1.inl
    exact ⟨bs, fun b => (hbs b).trans ⟨fun h => h.elim (fun h => by cases h) id, Or.inr⟩, hf⟩

end

end Formalization.Link
