import lemmas.Ska.RawInvCLPair

/-!
# The gate of `+collapse-lazy-atom` as a walk that only puts ops in front

README Gaps 14 (b), track D.  The arms `%3`, `%4`, `%5` under `%next` walk
the goal's lazy tree with `collapseGate r there`; its ops read first only
`r` or a proxy of `r`, and define the entry's need except `r` itself and
registers made during the walk.  So the walk lemma is needed with an
exception set `D` for the definitions (`GStepD`, `WalkPD`,
`walkList_prepD`, `walkLazy_prepD`; `walkLazy_prepG` is the case `D := ⊥`).

* `CSt a b`: `AddSt` and "every key of `cond` is below `re`" carried.
* `srcStep`: the source `r` or `+proxy r oLaz` (a fresh key standing for `r`).
* From the records of the walk of `+collapse-lazy-atom` (`CollapseSpec.lean`, track M39):
  `defsOf_colOps` (what a call's ops define), `colOpsAt_reads` (they read first only a call's
  source), **`colWalk_kill`** (they define the call's need but `r` and fresh registers).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Walks with an exception set for the definitions -/

/-- `GStep` with the need's registers in `D` exempt from being defined. -/
def GStepD (R : Comp.Gen Map → Nat → Prop) (D : Nat → Prop) (x : Nat) (s : Sure S) (g g' : Comp.Gen Map) : Prop :=
  ∃ A, Prep (fun k => if k = x then A else []) g.blocks g'.blocks ∧ (∀ r, NMem s.ned r → D r ∨ r ∈ defsOf A) ∧
    ∀ y, OpsRF A y → R g' y

/-- `WalkP` with the exception set `D`. -/
def WalkPD (R : Comp.Gen Map → Nat → Prop) (D : Nat → Prop) (es : List (Nat × Lazy S)) (g g' : Comp.Gen Map) :
    Prop :=
  ∃ P, Prep P g.blocks g'.blocks ∧ (∀ e ∈ es, ∀ r, NMem e.2.sure.ned r → D r ∨ r ∈ defsOf (P e.1)) ∧
    (∀ k y, OpsRF (P k) y → R g' y) ∧ ∀ k, P k ≠ [] → ∃ e ∈ es, e.1 = k

theorem walkList_prepD {f : Nat → Sure S → CM Map Unit} {St : Comp.Gen Map → Comp.Gen Map → Prop}
    (hrf : ∀ a, St a a) (htr : ∀ a b c, St a b → St b c → St a c) {R : Comp.Gen Map → Nat → Prop}
    (hR : ∀ a b y, St a b → R a y → R b y) {D : Nat → Prop} {g0 : Comp.Gen Map}
    (hf : ∀ x s g g', St g0 g → f x s g = some ((), g') → St g g' ∧ GStepD R D x s g g') :
    ∀ (es : List (Nat × Lazy S)) (g g' : Comp.Gen Map), St g0 g → walkList f es g = some ((), g') →
      St g g' ∧ WalkPD R D es g g'
  | [], g, g', _, h => by
    simp only [walkList, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨hrf g, fun _ => [], prep_nil _, fun e he => absurd he List.not_mem_nil, fun _ _ h => h.elim,
      fun _ h => absurd rfl h⟩
  | (x, l) :: rest, g, g', h0, h => by
    simp only [walkList] at h
    obtain ⟨u, g1, h1, h2⟩ := bind_some h
    obtain ⟨s1, A, pA, kA, rA⟩ := hf x l.sure g g1 h0 h1
    obtain ⟨s2, Q, pQ, kQ, rQ, eQ⟩ := walkList_prepD hrf htr hR hf rest g1 g' (htr _ _ _ h0 s1) h2
    refine ⟨htr _ _ _ s1 s2, _, prep_trans pA pQ, fun e he r hr => ?_, fun k y hy => ?_, fun k hk => ?_⟩
    · rw [defsOf_append, List.mem_append]
      rcases List.mem_cons.mp he with rfl | he
      · rcases kA r hr with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by simp only [if_pos rfl]; exact h))
      · rcases kQ e he r hr with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rcases opsRF_append.mp hy with h | ⟨-, h⟩
      · exact rQ k y h
      · by_cases e : k = x
        · rw [if_pos e] at h
          exact hR _ _ _ s2 (rA y h)
        · rw [if_neg e] at h; exact h.elim
    · by_cases e : k = x
      · exact ⟨(x, l), List.mem_cons_self, e.symm⟩
      · have : Q k ≠ [] := by
          intro hq; apply hk; simp [hq, e]
        obtain ⟨e', he', ee⟩ := eQ k this
        exact ⟨e', List.mem_cons_of_mem _ he', ee⟩

theorem walkLazy_prepD {f : Nat → Sure S → CM Map Unit} {St : Comp.Gen Map → Comp.Gen Map → Prop}
    (hrf : ∀ a, St a a) (htr : ∀ a b c, St a b → St b c → St a c) {R : Comp.Gen Map → Nat → Prop}
    (hR : ∀ a b y, St a b → R a y → R b y) {D : Nat → Prop} {g0 : Comp.Gen Map}
    (hf : ∀ x s g g', St g0 g → f x s g = some ((), g') → St g g' ∧ GStepD R D x s g g')
    {o : Nat} {l : Lazy S} {g' : Comp.Gen Map} (h : walkLazy f o l g0 = some ((), g')) :
    St g0 g' ∧ WalkPD R D ((o, l) :: entries l) g0 g' := by
  have e : (walkLazy f o l : CM Map Unit) = walkList f ((o, l) :: wentries l) := by
    rw [walkLazy_flat]; rfl
  rw [e] at h
  obtain ⟨s, P, pP, kP, rP, eP⟩ := walkList_prepD hrf htr hR hf _ g0 g' (hrf g0) h
  have hm : ∀ e, e ∈ (o, l) :: entries l ↔ e ∈ (o, l) :: wentries l := fun e =>
    ((wentries_perm l).cons (o, l)).mem_iff.symm
  refine ⟨s, P, pP, fun e he => kP e ((hm e).mp he), rP, fun k hk => ?_⟩
  obtain ⟨e, he, ee⟩ := eP k hk
  exact ⟨e, (hm e).mpr he, ee⟩

/-! ## The steps of the gate -/

/-- Every key of `cond` is below `re`. -/
def CondLt (g : Comp.Gen Map) : Prop := ∀ k v, HoonMap.get g.cond k = some v → k < g.re

/-- The relation of the walk of `+collapse-lazy-atom`. -/
def CSt (a b : Comp.Gen Map) : Prop := AddSt a b ∧ (CondLt a → CondLt b)

theorem CSt.refl (a : Comp.Gen Map) : CSt a a := ⟨AddSt.refl a, id⟩

theorem CSt.trans {a b c : Comp.Gen Map} (h1 : CSt a b) (h2 : CSt b c) : CSt a c :=
  ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

/-- What the ops of the gate may read first: `r` or a proxy of it. -/
def RCol (r : Nat) (g : Comp.Gen Map) (y : Nat) : Prop := y = r ∨ ∃ t, HoonMap.get g.cond y = some (r, t)

theorem rCol_mono {r : Nat} {a b : Comp.Gen Map} {y : Nat} (h : CSt a b) (hy : RCol r a y) : RCol r b y := by
  rcases hy with hy | ⟨t, ht⟩
  · exact Or.inl hy
  · exact Or.inr ⟨t, h.1.2.2.2.2.1 _ _ ht⟩

/-- **The source of the gate**: `r` itself, or a fresh proxy of `r`. -/
theorem srcStep {r o oLaz src : Nat} {g g' : Comp.Gen Map} (hd : g.drop = false) (hc0 : CondLt g)
    (h : (if oLaz = o then pure r else proxy r oLaz : CM Map Nat) g = some (src, g')) :
    CSt g g' ∧ RCol r g' src ∧ (src = r ∨ g.re ≤ src) ∧ g'.blocks = g.blocks := by
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨CSt.refl _, Or.inl rfl, Or.inl rfl, rfl⟩
  · unfold proxy at h
    dsimp only at h
    simp only [hd, Bool.false_eq_true, if_false] at h
    obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨⟨⟨rfl, hd.symm, rfl, Nat.le_succ _, fun k v hk => ?_, fun k v hk => ?_⟩, fun hc k v hk => ?_⟩,
      Or.inr ⟨tag, by simp [HoonMap.get_put]⟩, Or.inr (Nat.le_refl _), rfl⟩
    · show HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = some v
      rw [HoonMap.get_put]
      split
      · rename_i e
        have := hc0 k v hk; omega
      · exact hk
    · change HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = some v at hk
      rw [HoonMap.get_put] at hk
      split at hk
      · rename_i e; exact Or.inr (Nat.le_of_eq e.symm)
      · exact Or.inl hk
    · change HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = some v at hk
      show k < g.re + 1
      rw [HoonMap.get_put] at hk
      split at hk
      · rename_i e; omega
      · exact Nat.lt_succ_of_lt (hc k v hk)

/-- What the ops of one call of the gate define (`CollapseSpec.lean`): registers of the need, the
source only by a `%mov`. -/
theorem defsOf_colOps {r src y : Nat} {ned : Need} :
    y ∈ defsOf (colOps r src ned) ↔ colPut r ned = true ∧ NMem ned y ∧ (y = src → ned = Need.this y) := by
  unfold colOps
  split
  · rename_i hp
    cases ned with
    | none => simp [colPut] at hp
    | this r' => simp [defsOf, aliasDst, hp, NMem]; exact fun e _ => e.symm
    | pair p q =>
      simp only [defsOf_cons, aliasDst, Option.toList_none, List.nil_append, defsOf_fill, List.mem_filter,
        mem_flatten, bne_iff_ne, ne_eq, hp, true_and]
      exact ⟨fun h => ⟨h.1, fun e => absurd e h.2⟩, fun h => ⟨h.1, fun e => nomatch h.2 e⟩⟩
    | both x p q =>
      simp only [defsOf_cons, aliasDst, Option.toList_none, List.nil_append, defsOf_fill, List.mem_filter,
        mem_flatten, bne_iff_ne, ne_eq, hp, true_and]
      exact ⟨fun h => ⟨h.1, fun e => absurd e h.2⟩, fun h => ⟨h.1, fun e => nomatch h.2 e⟩⟩
  · simp [defsOf, *]

/-- The ops of the walk of the gate read first only the source of a call that puts ops. -/
theorem colOpsAt_reads {r k y : Nat} {vs : List (ColV S)} (h : OpsRF (colOpsAt r k vs) y) :
    ∃ v ∈ vs, colPut r v.ned = true ∧ y = v.src := by
  obtain ⟨op, hop, hy⟩ := opsRF_mem h
  obtain ⟨v, hv, -, hp⟩ := colOpsAt_mem hop
  refine ⟨v, hv, ?_⟩
  unfold colOps at hp
  split at hp
  · refine ⟨‹_›, ?_⟩
    split at hp
    · rw [List.mem_singleton] at hp; subst hp; exact reads_mov.mp hy
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact reads_cel.mp hy
      · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hp; simp [aliasReads, aliasDst, Opt.poleRegs] at hy
  · exact absurd hp List.not_mem_nil

/-- **The ops of the walk of `+collapse-lazy-atom` at a call's block define the call's need** but
`r` and the registers from the walk's start on (from its records, `CollapseSpec.lean`). -/
theorem colWalk_kill {r there : Nat} {g g' : Comp.Gen Map} {vs : List (ColV S)} (W : ColWalk r there g g' vs)
    {v : ColV S} (hv : v ∈ vs) {y : Nat} (hy : NMem v.s.ned y) :
    (y = r ∨ g.re ≤ y) ∨ y ∈ defsOf (colOpsAt r v.o vs) := by
  have hy' := ((W.vis v hv).sureOK ({ g with re := v.lo } : Comp.Gen Map) rfl).old y hy
  cases hp : colPut r v.ned
  · rcases colPut_false hp with e | e <;> rw [e] at hy'
    · exact hy'.elim
    · exact Or.inl (Or.inl hy')
  by_cases ys : y = v.src
  · rcases W.src hv hp with e | ⟨e, -⟩
    · exact Or.inl (Or.inl (ys.trans e))
    · exact Or.inl (Or.inr (ys ▸ e))
  · obtain ⟨op, hop, ed⟩ := mem_defsOf.mp (defsOf_colOps.mpr ⟨hp, hy', fun e => absurd e ys⟩)
    exact Or.inr (mem_defsOf.mpr ⟨op, colOpsAt_of_mem hv hop, ed⟩)

/-! ## Liveness through such a walk -/

/-- A register the gate may read first is `r` once unproxied. -/
theorem rCol_unproxy {r : Nat} {g : Comp.Gen Map} (hr : HoonMap.get g.cond r = Option.none) {x : Nat}
    (h : RCol r g x) : unproxy g.cond x = r := by
  rcases h with rfl | ⟨t, ht⟩
  · exact unproxy_none hr
  · simp [unproxy, ht]

/-- **A register other than the walk's source, live after a walk whose ops
read first only what unproxies to `R0`**, is live before it with the kills
the unproxied ops define (`unpM_prepG`, `liveK_prepK`, `opsRF_ren_back`):
the step of every walking arm (`+collapse-lazy-atom`, `+kern`). -/
theorem liveK_walkR {R0 : Nat} {P : Nat → List Pole} {g g' : Comp.Gen Map} (hP : Prep P g.blocks g'.blocks)
    (hc : ∀ x, x < g.re → HoonMap.get g'.cond x = HoonMap.get g.cond x)
    (hR : ∀ k b, HoonMap.get g.blocks k = some b → BlobIn (· < g.re) b)
    (hread : ∀ k x, OpsRF (P k) x → unproxy g'.cond x = R0) {K : Nat → Nat → Prop} {k y : Nat} (hy : y ≠ R0)
    (h : LiveK (unpM g') K k y) :
    LiveK (unpM g) (fun x z => K x z ∨ z ∈ defsOf ((P x).map (renPole (unproxy g'.cond)))) k y := by
  have pU := unpM_prepG hP hc hR
  refine (liveK_prepK pU (K' := fun x z => z ∈ defsOf ((P x).map (renPole (unproxy g'.cond)))) (fun _ _ h => h)
    h).resolve_right fun ⟨k', hk'⟩ => ?_
  obtain ⟨x, ex, hx⟩ := opsRF_ren_back _ hk'
  exact hy (ex.symm.trans (hread k' x hx))

end Raw
end SkaModel
end Formalization
