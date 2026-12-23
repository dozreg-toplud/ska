import lemmas.Fin.FinClsSide
import lemmas.Fin.FinQRetPure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CAPE-NORM) at the compiles of the driver, and `NaryOK` of a run with no premise about the nomm

Track FIN, run eighteen (brief `BRIEF-FIN18-2026-12-22.md`, task 4).

(CAPE-NORM) at a compile is `capeNorm S.cape = true` for the states `S : MemberSteps ..` of the compile of a
bell `b`: the cape that `+collapse-shape` and `+coerce-lazy` take is the cape of the sock of the bell
(`MemberSteps.less : b.less = Sock.mk cape dat`).  The invariant of the analysis gives it: a bell of the code
table has a normal sock (`sockNorm_tabX`, from `InvB`), and the driver compiles members of the code table only
(`compileAll_drv`, `Total.Members`).

1. `capeNorm_of_less`: the cape of a compile is the cape of the bell's sock;
2. `capeNorm_of_run`: (CAPE-NORM) at every `done` event of a run of the driver, from the norm of the table;
3. `naryOK_of_run_pure_cls`: `naryOK_of_run_pure_start` (`FinShapeStart.lean`) with both premises about the
   nomm discharged: `hcl` by `cls_of_run` (`FinClsSide.lean`), `hrest` by `capeNorm_of_run`;
4. `QRet.naryOK_of_run_tabC`: the same at the table read off a state of the pokes (`naryOK_of_run_tabP` of
   `FinQRetPure.lean` without `hcl` and `hrest`): what is left is the statics of the list and of the start
   cache.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- **The cape of a compile is the cape of the bell's sock**: (CAPE-NORM) of the bell is (CAPE-NORM) of the
compile. -/
theorem capeNorm_of_less {b : Bell} (hn : sockNorm b.less = true) {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {nm : Nomm} {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    capeNorm S.cape = true := by
  have h := hn
  rw [S.less] at h
  exact h

/-- **(CAPE-NORM) at the driver's compiles**: at a `done` event of a run of the driver on a table whose bells
have normal socks, the cape of the compile is normal.  No premise about the nomm. -/
theorem capeNorm_of_run {T : Tab} (htb : Total.TabOK T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev}
    (hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T l c0)
    (h : compileAll T fuel l c0 [] = some (c, log)) {e : Ev} (he : e ∈ log) (hk : e.kind = Kind.done)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd e.b nm pes str) : capeNorm S.cape = true := by
  obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1⟩ :=
    compileAll_drv htb l _ _ c log hmem hls (fun _ h => by cases h) h e he hk
  obtain ⟨⟨m, hm⟩, -⟩ := hmb e.b hbo
  exact capeNorm_of_less (hn e.b m hm) S

/-- **`NaryOK` of every entry by arguments at the end of a run of the driver, no premise about the nomm**:
`naryOK_of_run_pure_start` with `hcl` (the class of the nomm, by `cls_of_run`) and `hrest` ((CAPE-NORM), by
`capeNorm_of_run`) discharged. -/
theorem naryOK_of_run_pure_cls {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) (hp : PureTab (gul := gul) T)
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0)
    (hold : ∀ b s nm, get c0.nary b = some s → T.inl b = some nm → NaryOK (gul := gul) (tabNeed c0) T.code b nm s)
    (h : compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hg : get c.nary b = some s) (hinl : T.inl b = some nm) :
    NaryOK (gul := gul) (tabNeed c) T.code b nm s := by
  have hT : HotOK T :=
    ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
  have hmem : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2 := fun so hso => (hcov so hso).mem
  refine naryOK_of_run_pure_start hhot hc hn hp hi htb hls hcov hpart hw hc0 hr0 hold h hg hinl ?_ ?_
  · intro e he hk hb
    subst hb
    have hnd : tabNeed c e.b = some s.need := by
      unfold tabNeed
      rw [hg]
      rfl
    exact cls_of_run (gul := gul) hT htb hn hmem hls hc0 h he hk hinl hnd
  · intro e he hk hb out pes S
    subst hb
    exact capeNorm_of_run htb hn hmem hls h he hk S

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`NaryOK` of every entry by arguments at the end of a run of the driver on the table read off a state of
the pokes, from a start cache, no premise about the nomm**: `naryOK_of_run_tabP` without `hcl` and `hrest`.
What is left is the statics of the list of SCCs and of the start cache. -/
theorem naryOK_of_run_tabC {L : LongB M} {j : JX M R} (hP : InvP (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    (hls : ListStat (tabX fS L j sccs scc inl) l c0)
    (hcov : ∀ so ∈ l, SccCov (tabX fS L j sccs scc inl) so) (hpart : ListPart l)
    (hw : ∀ so ∈ l, Whole c0 so.1) (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) (tabX fS L j sccs scc inl) c0)
    (hold : ∀ b s nm, get c0.nary b = some s → (tabX fS L j sccs scc inl).inl b = some nm →
      NaryOK (gul := gul) (tabNeed c0) (tabX fS L j sccs scc inl).code b nm s)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm}
    {s : Straight TM} (hg : get c.nary b = some s) (hinl : (tabX fS L j sccs scc inl).inl b = some nm) :
    NaryOK (gul := gul) (tabNeed c) (tabX fS L j sccs scc inl).code b nm s :=
  naryOK_of_run_pure_cls (gul := gul) (tabX_hot fS L j sccs scc inl) (codeOKS_tabX hP.invK fS j sccs scc inl).toCodeOK
    (sockNorm_tabX hP.invK.invB fS j sccs scc inl) (pureTab_tabX hP fS sccs scc inl) (inlAnnot_tabX hP.invK hi hT)
    (tabOK_tabX hP.invK.invB hP.flags fS sccs scc inl) hls hcov hpart hw hc0 hr0 hold h hg hinl

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.Drv.capeNorm_of_less
#print axioms Formalization.SkaModel.RunSpec.Drv.capeNorm_of_run
#print axioms Formalization.SkaModel.RunSpec.Drv.naryOK_of_run_pure_cls
#print axioms Formalization.SkaModel.QRet.naryOK_of_run_tabC
