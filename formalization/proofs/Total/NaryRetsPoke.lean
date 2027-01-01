import proofs.Total.NaryRets
import proofs.Total.RetsRead

/-!
# (NARY-RETS) over the pokes, and `direK`

(NARY-RETS), `NaryRets st`: a bell with a straight in `nary.cache` has an entry in `rets.cache`.  `NaryRets.lean` has
the definition and the compile step; here are the empty state and the pokes that the top issues:

* `naryRets_empty`, `naryRets_emptyN`: the empty state;
* `direKeepsNR`, `fullKeepsNR`: a `%dire` and a `%full` poke (the scan of a `%full` writes no cache);
* `fastKeepsNR`: a `%fast` poke, which keeps the cache or empties both tables (`dropCache`);
* **`dire_retsSt`**: a `%dire` by arguments that answers leaves an entry of `rets.cache` at its bell (`direK` of
  `PokeSteps`): the bell has a straight in `nary.cache` behind the step, so it has an entry.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- A state whose `nary.cache` is empty has (NARY-RETS). -/
theorem naryRets_empty {st : CSt M TM (JX M R) H (CRX M)} (h : ∀ b, Treap.get st.cache.nary b = Option.none) :
    NaryRets st := fun b hb => by
  rw [h b] at hb
  cases hb

/-- **The empty state has (NARY-RETS).** -/
theorem naryRets_emptyN (hot : H) : NaryRets (emptyN (M := M) hot) := naryRets_empty fun b => Treap.get_empty b

/-- **A `%dire` poke keeps (NARY-RETS).** -/
theorem direKeepsNR {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXD (M := M) (H := H) lib st) (hN : NaryRets st) {b : Bell} {m : Bool} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) :
    NaryRets st' := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepNaryRets hA opt hI hN hp1

/-- **A `%full` poke keeps (NARY-RETS)**: the scan writes no cache. -/
theorem fullKeepsNR (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    (hA : StepArms (armsXC A0 env jet fold frozen X)) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXD (M := M) (H := H) lib st) (hN : NaryRets st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st')) : NaryRets st' := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXD lib ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    scanKeepsD A0 hI hk
  split at hp
  · cases hp
    exact hN
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepNaryRets hA opt hI1 hN hp1

/-- **A `%fast` poke keeps (NARY-RETS)**: the cache is kept, or both tables are emptied. -/
theorem fastKeepsNR (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool}
    {p : Noun} (hN : NaryRets st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : NaryRets st' := by
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  rcases fastPokeN_cache hq with e | e
  · intro b
    show (Treap.get q.2.nary b).isSome = true → (Treap.get q.2.rest.rets b).isSome = true
    rw [e]
    exact hN b
  · refine naryRets_empty fun b => ?_
    show Treap.get q.2.nary b = Option.none
    rw [e]
    exact Treap.get_empty b

/-- **A `%dire` by arguments that answers leaves an entry of `rets.cache` at its bell** (`direK` of `PokeSteps`). -/
theorem dire_retsSt {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)}
    (hI : InvXD (M := M) (H := H) lib st) (hN : NaryRets st) {b : Bell} {out : Prod TM}
    {st' : CSt M TM (JX M Regs) H (CRX M)} (hp : pokeSF A opt st (Ovum.dire b false) = some (out, st')) :
    ∃ x, retsSt st' b = some x := by
  have hN' := direKeepsNR hA opt hI hN hp
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact Option.isSome_iff_exists.mp (hN' b (stepNary_key hA opt hI hp1))

end Formalization.SkaModel.Total
