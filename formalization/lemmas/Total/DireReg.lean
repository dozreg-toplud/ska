import lemmas.Total.DirePoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# A `%dire` poke of the instance does not read `reg.jets` (track TOT, run twenty-five)

The arms `+compile-unary` and `+compile-scc` of the instance (`unaryArmX`, `sccArmX`) and their fuels (`unaFuelX`,
`sccCFuelX`) read the jets state only through the table of the driver (`tab0X`: `cole` and `flags`); `+scc-of` and
its fuel `sccFuelX` do not take it.  So the compile step at a state with another `reg` is the same compile step,
and the needs a `%dire` answers with are the same:

* `compileStepF_reg`: the step at `{ st with jets := ⟨r, st.jets.cole, st.jets.flags⟩ }`;
* `needOf_reg`: `needOf` there is `needOf` at `st`.

This is the congruence behind the `.fast` clause of `GhostKeeps` (a `%fast` poke without `reset`, and one with
`reset` whose new `cole` is the old one, change `reg` only).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

theorem compiledMono_reg (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (st : CSt M TM (JX M Regs) H (CRX M)) (r : Regs) (b : Bell) (scc : M Bell Unit) :
    compiledMono (armsI A0 env fold frozen) { st with jets := ⟨r, st.jets.cole, st.jets.flags⟩ } b scc =
      compiledMono (armsI A0 env fold frozen) st b scc := rfl

theorem compiledNary_reg (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (st : CSt M TM (JX M Regs) H (CRX M)) (r : Regs) (b : Bell) (scc : M Bell Unit) :
    compiledNary (armsI A0 env fold frozen) { st with jets := ⟨r, st.jets.cole, st.jets.flags⟩ } b scc =
      compiledNary (armsI A0 env fold frozen) st b scc := rfl

/-- **The compile step does not read `reg`.** -/
theorem compileStepF_reg (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) (st : CSt M TM (JX M Regs) H (CRX M)) (r : Regs) (b : Bell)
    (m : Bool) :
    compileStepF (armsI A0 env fold frozen) opt { st with jets := ⟨r, st.jets.cole, st.jets.flags⟩ } b m =
      (compileStepF (armsI A0 env fold frozen) opt st b m).map fun p =>
        (p.1, { p.2 with jets := ⟨r, st.jets.cole, st.jets.flags⟩ }) := by
  unfold compileStepF
  show Option.bind ((armsI A0 env fold frozen).sccOf b st.long st.cache.sccs) _ = _
  cases (armsI A0 env fold frozen).sccOf b st.long st.cache.sccs with
  | none => rfl
  | some q =>
    simp only [Option.bind_some]
    cases m with
    | true =>
      simp only [if_true]
      refine (congrArg (fun x => Option.bind x _)
        (compiledMono_reg A0 env fold frozen { st with cache := { st.cache with sccs := q.2 } } r b q.1)).trans ?_
      cases compiledMono (armsI A0 env fold frozen) { st with cache := { st.cache with sccs := q.2 } } b q.1 with
      | none => rfl
      | some p => simp only [Option.bind_some]; cases opt p.1 <;> rfl
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine (congrArg (fun x => Option.bind x _)
        (compiledNary_reg A0 env fold frozen { st with cache := { st.cache with sccs := q.2 } } r b q.1)).trans ?_
      cases compiledNary (armsI A0 env fold frozen) { st with cache := { st.cache with sccs := q.2 } } b q.1 with
      | none => rfl
      | some p => simp only [Option.bind_some]; cases opt p.1 <;> rfl

/-- **The needs a `%dire` answers with do not depend on `reg`.** -/
theorem needOf_reg (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) (st : CSt M TM (JX M Regs) H (CRX M)) (r : Regs) :
    SkaModel.needOf (pokeSF (armsI A0 env fold frozen) opt) { st with jets := ⟨r, st.jets.cole, st.jets.flags⟩ } =
      SkaModel.needOf (pokeSF (armsI A0 env fold frozen) opt) st := by
  funext b m
  have e : pokeSF (armsI A0 env fold frozen) opt { st with jets := ⟨r, st.jets.cole, st.jets.flags⟩ }
      (Ovum.dire b m) = (pokeSF (armsI A0 env fold frozen) opt st (Ovum.dire b m)).map fun p =>
        (p.1, { p.2 with jets := ⟨r, st.jets.cole, st.jets.flags⟩ }) := by
    show Option.map _ (compileStepF _ opt _ b m) = Option.map _ (Option.map _ (compileStepF _ opt st b m))
    rw [compileStepF_reg]
    cases compileStepF (armsI A0 env fold frozen) opt st b m <;> rfl
  unfold SkaModel.needOf
  rw [e]
  cases pokeSF (armsI A0 env fold frozen) opt st (Ovum.dire b m) with
  | none => rfl
  | some p => obtain ⟨o, s⟩ := p; cases o <;> rfl

theorem treap_eq_of_tap {κ ν : Type} [DecidableEq κ] [TKey κ] {a b : M κ ν} (h : Treap.tap a = Treap.tap b) :
    a = b :=
  Treap.ext a b fun k => Option.ext fun v => by rw [← Treap.mem_tap, ← Treap.mem_tap, h]

/-- **A `%fast` poke of the instance**: it empties the caches of straights (`dropCache`), or it keeps the cache
and the needs a `%dire` answers with. -/
theorem fast_needOf (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) {st st' : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    {out : Prod TM} (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) :
    st'.cache = dropCache st.cache ∨
      (st'.cache = st.cache ∧
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) opt) st' =
          SkaModel.needOf (pokeSF (armsI A0 env fold frozen) opt) st) := by
  have hp' : (fastPokeN st reset p).map (fun q => ((Prod.nil : Prod TM),
      ({ st with jets := q.1, cache := q.2 } : CSt M TM (JX M Regs) H (CRX M)))) = some (out, st') := hp
  simp only [Option.map_eq_some_iff] at hp'
  obtain ⟨q, hq, he⟩ := hp'
  have hst : st' = { st with jets := q.1, cache := q.2 } := (congrArg Prod.snd he).symm
  subst hst
  unfold fastPokeN at hq
  simp only [Option.bind_eq_some_iff] at hq
  obtain ⟨reg, -, hq⟩ := hq
  by_cases hr : reset = true
  · rw [if_pos hr] at hq
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨cole, -, rfl⟩ := hq
    by_cases ht : Treap.tap cole = Treap.tap st.jets.cole
    · right
      have hc : cole = st.jets.cole := treap_eq_of_tap ht
      subst hc
      refine ⟨if_pos rfl, ?_⟩
      simp only [if_pos]
      exact needOf_reg A0 env fold frozen opt st _
    · left
      exact if_neg ht
  · rw [if_neg hr] at hq
    cases hq
    exact Or.inr ⟨rfl, needOf_reg A0 env fold frozen opt st _⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.needOf_reg
#print axioms Formalization.SkaModel.Total.fast_needOf
