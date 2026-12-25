import proofs.Sound.Converse.BwdEnvRead
import proofs.Sound.Compile.FinPureStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PURE-T), (SURE-READ-T) and (SURE-T) at the tables of the pokes

The converse of the contract takes three TOTAL facts of the environment of a compile: (PURE-T) (`PureOKT`: a callee
flagged pure RETURNS a product), (SURE-READ-T) (`SureReadT`: a sure read of a cell on an atom makes the reference of
the bell RETURN the crash) and (SURE-T) (`SureAtT` at the bells whose `+need-soft` is false).  `BwdEnvRead.lean` has
them at every compile of a run of the driver over a table with `RdHyp2`.  Here they are at the table of the driver
read off a state of the pokes (`tabX`, `proofs/Total/InstanceX.lean`), with NO premise but the invariants of the pokes
and the statics of the run:

* **`pureTabT_tabX`**: (PURE-T) of the table, a corollary of `InvPS` (`proofs/Sound/Compile/FinPureStatic.lean`: every
  bell that the state flags `pure` runs statically, `pureBellN_tabX`) by `PureBellN.ev`.  The static run gives one
  fuel for every subject, every trace and every gate.
* **`rdHyp2_tabX`**: `RdHyp2` of the table, every field a theorem.
* **`envT_of_run_tabX`**, **`envT_of_unary_tabX`**: `Env2` ((ENV), (PURE-T), (SURE-READ-T)) at every compile of a run
  of the driver on the table, from a start cache, and of `+compile-unary` behind it.

All of it is at the gate `A 0` (the gate is a variable only after the port of the walk).  `InvPS` holds of the empty
state and every poke keeps it (`invPS_empty`, `invPS_full`, `invPS_dire`, `invPS_fast`), so nothing of the flags is
left as a premise.  The other premises are `InlInv`, `SccT`, the statics of the run (`hsame`, `ListStat`,
`CacheOK`) and the two invariants of the start cache (`ReadOK2`). -/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **(PURE-T) of the table of the driver read off a state of the pokes**: no premise of the flags. -/
theorem pureTabT_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    PureTabT (gul := gul) (tabX fS L j sccs scc inl) := by
  intro b nb hb hnb x hx t
  have hfb : FlagB (tabX fS L j sccs scc inl) b := by
    rcases hb with hb | hb
    · have hb' : ((tabX fS L j sccs scc inl).flag b).getD false = true := hb
      cases hfl : (tabX fS L j sccs scc inl).flag b with
      | none => rw [hfl] at hb'; cases hb'
      | some v => rw [hfl] at hb'; cases hb'; exact hfl
    · exact hb
  obtain ⟨v, ev⟩ := (pureBellN_tabX (gul := gul) hP fS sccs scc inl hfb).ev hnb hx gul t
  obtain ⟨m, hm⟩ := ev.exists
  exact ⟨m, v, hm⟩

/-- **`RdHyp2` of the table of the driver, every field a theorem**: `RdHyp` (`rdHyp_tabP`), (PURE-T) (`pureTabT_tabX`)
and the two (SURE-OF-T). -/
theorem rdHyp2_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : RdHyp2 (gul := gul) (tabX fS L j sccs scc inl) :=
  rdHyp2_of (hotOK_tabX fS L j sccs scc inl) (codeOKS_tabX hP.invP.invK fS j sccs scc inl).toCodeOK
    (sockNorm_tabX hP.invP.invK.invB fS j sccs scc inl) (pureTab_tabX hP.invP fS sccs scc inl)
    (pureTabT_tabX hP fS sccs scc inl) (inlAnnot_tabX hP.invP.invK hi hT)
    (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)

/-- **(ENV), (PURE-T) and (SURE-READ-T) at every compile of a run of the driver on the table read off a state of the
pokes, from a start cache.** -/
theorem envT_of_run_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat (tabX fS L j sccs scc inl) l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK2 (gul := gul) (tabX fS L j sccs scc inl) c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, Env2 (gul := gul) (tabX fS L j sccs scc inl) e :=
  env_of_run_start2 (gul := gul) (rdHyp2_tabX hP hi hT) (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)
    hsame hls hc0 hr0 h

/-- **The same at every compile of the run and of `+compile-unary` behind it.** -/
theorem envT_of_unary_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    {us uo : List Bell} {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Drv.Ev}
    (hsame : ∀ so ∈ l ++ [(us, uo)], ∀ b ∈ so.1, b ∈ so.2)
    (hls : ListStat (tabX fS L j sccs scc inl) (l ++ [(us, uo)]) c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK2 (gul := gul) (tabX fS L j sccs scc inl) c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log))
    (hu : compileUnary (tabX fS L j sccs scc inl) fuel us uo func c log = some (s, c', log')) :
    ∀ e ∈ log', Env2 (gul := gul) (tabX fS L j sccs scc inl) e :=
  env_of_unary_start2 (gul := gul) (rdHyp2_tabX hP hi hT) (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)
    hsame hls hc0 hr0 h hu

end QRet
end SkaModel
end Formalization
