import lemmas.Bwd.BwdEnvRead
import lemmas.Fin.FinPureStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PURE-T), (SURE-READ-T) and (SURE-T) at the tables of the pokes (track BWD, run three, 2026-12-22)

The converse of the contract takes three TOTAL facts of the environment of a compile: (PURE-T) (`PureOKT`: a
callee flagged pure RETURNS a product), (SURE-READ-T) (`SureReadT`: a sure read of a cell on an atom makes the
reference of the bell RETURN the crash) and (SURE-T) (`SureAtT` at the bells whose `+need-soft` is false).
`BwdEnvRead.lean` has them at every compile of a run of the driver over a table with `RdHyp2`.  Here they are at
the table of the driver read off a state of the pokes (`tabX`, `lemmas/Total/InstanceX.lean`), with NO premise
but the invariants of the pokes and the statics of the run, as track FIN's forward (ENV) is (`env_of_run_tabP`,
`lemmas/Fin/FinQRetPure.lean`):

* **`pureTabT_tabX`**: (PURE-T) of the table, a corollary of track FIN's `InvPS` (`lemmas/Fin/FinPureStatic.lean`:
  every bell that the state flags `pure` runs statically, `pureBellN_tabX`) by `PureBellN.ev`.  The total
  induction over `+eval-finalized` and the SCC loop that this track had of its own (`efGo_term`, `InvPT`) is
  deleted: FIN's static run gives more (one fuel for every subject, every trace and every gate).
* **`rdHyp2_tabX`**: `RdHyp2` of the table, every field a theorem.
* **`envT_of_run_tabX`**, **`envT_of_unary_tabX`**: `Env2` (FIN's (ENV), (PURE-T), (SURE-READ-T)) at every compile
  of a run of the driver on the table, from a start cache, and of `+compile-unary` behind it.
* **`EnvT.bwd`**, **`EnvT.bwd_ovr`**: the three hypotheses `hpT`, `hsT`, `hrT` of the end theorems of the converse
  (`finBwd_of_abs`, `finMonoBwd_of_abs`, `BwdAbs.lean`) from `EnvT`, also at the environment with the need of one
  bell overridden (`ovr`, the environment at which FIN's (PROG) reads a final compile).

All of it is at the gate `A 0` (the gate is a variable only after the port of the walk).  `InvPS` holds at every
state the pokes of the top statement reach (`invPS_reachI_armsI`), so nothing of the flags is left as a premise.
What is left as a premise is what FIN's forward twin takes: `InlInv`, `SccT` (the totality track's), the statics
of the run (`hsame`, `ListStat`, `CacheOK`) and the two invariants of the start cache (`ReadOK2`). -/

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

/-- **A bell that runs statically returns a product on every subject that fits it** ((PURE-T) of the bell, at
the gate `A 0`). -/
theorem PureBellN.toT {code : Bell → Option Nomm} {b : Bell} (h : PureBellN code b) : PureBellT (gul := gul) code b :=
  fun _ hnb _ hx t => h.ev hnb hx gul t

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

/-- **`RdHyp2` of the table of the driver, every field a theorem**: FIN's `RdHyp` (`rdHyp_tabP`), (PURE-T)
(`pureTabT_tabX`) and the two (SURE-OF-T). -/
theorem rdHyp2_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := (A 0)) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : RdHyp2 (gul := (A 0)) (tabX fS L j sccs scc inl) :=
  rdHyp2_of (hotOK_tabX fS L j sccs scc inl) (codeOKS_tabX hP.invP.invK fS j sccs scc inl).toCodeOK
    (sockNorm_tabX hP.invP.invK.invB fS j sccs scc inl) (pureTab_tabX hP.invP fS sccs scc inl)
    (pureTabT_tabX hP fS sccs scc inl) (inlAnnot_tabX hP.invP.invK hi hT)
    (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)

/-- **FIN's (ENV), (PURE-T) and (SURE-READ-T) at every compile of a run of the driver on the table read off a
state of the pokes, from a start cache**: the total twin of `env_of_run_tabP`. -/
theorem envT_of_run_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := (A 0)) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat (tabX fS L j sccs scc inl) l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK2 (gul := (A 0)) (tabX fS L j sccs scc inl) c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, Env2 (gul := (A 0)) (tabX fS L j sccs scc inl) e :=
  env_of_run_start2 (gul := A 0) (rdHyp2_tabX hP hi hT) (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)
    hsame hls hc0 hr0 h

/-- **The same at every compile of the run and of `+compile-unary` behind it.** -/
theorem envT_of_unary_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := (A 0)) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    {us uo : List Bell} {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Drv.Ev}
    (hsame : ∀ so ∈ l ++ [(us, uo)], ∀ b ∈ so.1, b ∈ so.2)
    (hls : ListStat (tabX fS L j sccs scc inl) (l ++ [(us, uo)]) c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK2 (gul := (A 0)) (tabX fS L j sccs scc inl) c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log))
    (hu : compileUnary (tabX fS L j sccs scc inl) fuel us uo func c log = some (s, c', log')) :
    ∀ e ∈ log', Env2 (gul := (A 0)) (tabX fS L j sccs scc inl) e :=
  env_of_unary_start2 (gul := A 0) (rdHyp2_tabX hP hi hT) (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)
    hsame hls hc0 hr0 h hu

/-- **The three total hypotheses of the converse from `EnvT`**: (PURE-T), (SURE-T) at the bells whose
`+need-soft` is false (from (SURE-READ-T) by `sureAtT_of_sureReadAtT`), (SURE-READ-T). -/
theorem EnvT.bwd {env : CallEnv} {code : Bell → Option Nomm} (h : EnvT (gul := gul) env code) :
    PureOKT (gul := gul) env code ∧
    (∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false → SureAtT (gul := gul) code b ned) ∧
    ∀ b, SureReadAtT (gul := gul) code b (env.sure b) :=
  ⟨h.2.1, fun b _ _ hn => sureAtT_of_sureReadAtT (gul := gul) (h.2.2 b) hn, h.2.2⟩

/-- **The same at the environment with the need of one bell overridden** (`ovr` changes the need only). -/
theorem EnvT.bwd_ovr {env : CallEnv} {code : Bell → Option Nomm} (h : EnvT (gul := gul) env code) (a : Bell)
    (nd : Option NeedOrd) :
    PureOKT (gul := gul) (ovr env a nd) code ∧
    (∀ b ned, (ovr env a nd).need b = some ned → needSoft ned ((ovr env a nd).sure b) b.less = some false →
      SureAtT (gul := gul) code b ned) ∧
    ∀ b, SureReadAtT (gul := gul) code b ((ovr env a nd).sure b) :=
  ⟨h.2.1, fun b _ _ hn => sureAtT_of_sureReadAtT (gul := gul) (h.2.2 b) hn, h.2.2⟩

end QRet
end SkaModel
end Formalization

open Formalization.SkaModel.QRet in
#print axioms pureTabT_tabX
open Formalization.SkaModel.QRet in
#print axioms rdHyp2_tabX
open Formalization.SkaModel.QRet in
#print axioms envT_of_run_tabX
open Formalization.SkaModel.QRet in
#print axioms envT_of_unary_tabX
open Formalization.SkaModel.QRet in
#print axioms EnvT.bwd_ovr
