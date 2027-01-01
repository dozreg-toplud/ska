import proofs.Sound.Compile.FinQRetTab
import proofs.Total.RetsDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Every entry of `rets.cache` of a state is true, and the pokes keep that

An entry of `rets.cache` is true (`RetsSound`, P1) when the function of its bell returns a product that splits by
the shape, on every subject that fits the sock of the bell and at every scry gate.  The statement names the formula
of the bell and the library only: neither the code table nor the jets state.  So a poke can only break it by writing
an entry, and the only writer is `+rets-scc` behind a compile (`retsBack` of the two arms of the instance,
`Total.stepRets`), whose table is true by P1 (`drvRets_sound`) on the tables read off the state: the code table is
`CodeOKS` (`InvK`) and the nomm `+inlined` gives stands for the formula of its bell (`inlAnnot_tabX`, under the
clause of `inl.cache`).

* `retsBack_sound`: the write-back of `retsBack` keeps "every entry is true".
* `stepKeepsR`, `direKeepsR`, `fullKeepsR`, `fastKeepsR`: the compile step and the three pokes keep it.
* `retsSound_empty`: it holds of an empty `rets.cache`.

`Sound/Compile/FinCoreInv.lean` makes it the clause `r` of `InvM`.
-/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The write-back of `+rets-scc` keeps "every entry of `rets.cache` is true"**: the table `retsBack` gives is
true by P1 on the table read off the state, and an entry of the map behind is an entry of that table or an old
one. -/
theorem retsBack_sound {L : LongB M} (hK : InvK libT L) {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX sccFuelX L sccs scc))
    {new : List Bell} {rets : M Bell Rets} {rs : RTbl}
    (hs : RetsAllSound libT (Drv.get (Treap.tap rets)))
    (h : retsBack sccFuelX L j sccs scc inl new rets = some rs) :
    RetsAllSound libT (Drv.get (Treap.tap (writeBack rs rets))) := by
  have hrs : RetsAllSound libT (Drv.get rs) :=
    drvRets_sound (codeOKS_tabX hK sccFuelX j sccs scc inl).toCodeOK (inlAnnot_tabX hK hi hT)
      (fun b v hv => hs b v (by rw [← rget_eq_get]; exact hv)) h
  intro b v hv
  rw [tap_get_eq] at hv
  exact writeBack_p (P := fun b v => RetsSound libT b v) (fun k s hk => hs k s (by rw [tap_get_eq]; exact hk))
    hrs b v hv

/-- An empty `rets.cache` has only true entries. -/
theorem retsSound_empty (lib : Lib) {rets : M Bell Rets} (h : ∀ b, Treap.get rets b = Option.none) :
    RetsAllSound lib (Drv.get (Treap.tap rets)) := fun b v hv => by
  rw [tap_get_eq, h b] at hv
  cases hv

/-- **The compile step of a poke keeps "every entry of `rets.cache` is true".** -/
theorem stepKeepsR {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st) (hK : InvK libT st.long)
    (hr : RetsAllSound libT (Drv.get (cacheOf st.cache).rets)) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    RetsAllSound libT (Drv.get (cacheOf p.2.cache).rets) := by
  show RetsAllSound libT (Drv.get (Treap.tap p.2.cache.rest.rets))
  rcases stepRets hA opt hI h with e | ⟨q, new, rs, hT, hrs, e⟩
  · rw [e]
    exact hr
  · rw [e]
    exact retsBack_sound hK hI.inv.inv.inl hT hr hrs

/-- **A `%dire` poke keeps "every entry of `rets.cache` is true".** -/
theorem direKeepsR {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st) (hK : InvK libT st.long)
    (hr : RetsAllSound libT (Drv.get (cacheOf st.cache).rets)) {b : Bell} {m : Bool} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) :
    RetsAllSound libT (Drv.get (cacheOf st'.cache).rets) := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepKeepsR hA opt hI hK hr hp1

/-- **A `%full` poke keeps "every entry of `rets.cache` is true"**: the scan writes no cache, and the compile step
runs on the code table behind the scan, which is the code table behind the poke (`hK`). -/
theorem fullKeepsR (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    (hA : StepArms (armsXC A0 env jet fold frozen X)) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXD (M := M) (H := H) lib st)
    (hr : RetsAllSound libT (Drv.get (cacheOf st.cache).rets)) {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hK : InvK libT st'.long) : RetsAllSound libT (Drv.get (cacheOf st'.cache).rets) := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXD lib ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    scanKeepsD A0 hI hk
  split at hp
  · cases hp
    exact hr
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    have hK1 : InvK libT r.2.1 := by
      have e := step_long hp1
      rw [e] at hK
      exact hK
    exact stepKeepsR hA opt hI1 hK1 hr hp1

/-- **A `%fast` poke keeps "every entry of `rets.cache` is true"**: the cache is kept or dropped. -/
theorem fastKeepsR (Ar : Arms M TM (JX M Total.Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool}
    {p : Noun} (hr : RetsAllSound lib (Drv.get (cacheOf st.cache).rets)) {out : Prod TM}
    {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) :
    RetsAllSound lib (Drv.get (cacheOf st'.cache).rets) := by
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  show RetsAllSound lib (Drv.get (Treap.tap q.2.rest.rets))
  rcases fastPokeN_cache hq with e | e
  · rw [e]
    exact hr
  · rw [e]
    exact retsSound_empty lib (fun b => Treap.get_empty b)

end QRet
end SkaModel
end Formalization
