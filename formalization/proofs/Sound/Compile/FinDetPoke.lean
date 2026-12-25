import proofs.Sound.Compile.FinPureStatic
import proofs.Sound.Compile.FinMeanKonst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The table of trees at the tables of the pokes

`FinDetDrv.lean` proves the entry of the table of trees (`TreeEnt`) at ONE run of the driver on a table `T`, and
under premises of `T`: the graph of `+inlined` (`InlGraph T`), no hot
jet, normal bells, `Total.TabOK T`.  Here these premises are discharged at the table of the driver read off a state
of the pokes (`tabX`), from the invariants of the pokes:

* `inlGraph_tabX`: under the invariant of `inl.cache` (`InlInv`) the inlined nomm of a bell is in the graph of
  `+inlined` from its code;
* `treeEnt_of_run_tabP`: an entry that a run of the driver made on `tabX` is an entry of the table of trees;
* `treeEnt_scan`: an entry of the ghost table goes over the scan of a `%full` poke (the code table keeps its
  entries; `PureS` goes up by `nommF_grow`);
* `needDet_real`, `needDetT_real`: **(NEED-DET) of the code table of a state of the pokes at a table of straights
  whose every entry is an entry of the table of trees, with NO premise of the pure bells** ((PURE-U) is
  `pureU_pureS`).

`TreeTab` at the ghost table of the pokes also needs that a run of the driver compiles no bell again at another need
(`NeedSame`, `proofs/Total/GhostRun.lean`).  `ghost_poke_run` (`proofs/Total/GhostKeepsI.lean`) proves that, and it
carries `TreeEnt .. (PureS ..)` over a poke with `treeEnt_of_run_tabP` (the run) and `treeEnt_scan` (the scan). -/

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

/-- **The graph of `+inlined` at the table of the driver read off the state** (`inl.cache` first), under the
invariant of `inl.cache`. -/
theorem inlGraph_tabX {L : LongB M} {fS : SccFuel M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX fS L sccs scc)) :
    InlGraph (tabX fS L j sccs scc inl) := by
  rw [tabX_eq hi hT]
  exact inlGraph_withInl _ _ _

/-- **The constants of `+mean-konst` at the table read off a state of the pokes** (the premise `KonT` of the
walk): no premise beside `InvPS` (the flags static). -/
theorem konT_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) : KonT (tabX fS L j sccs scc inl) :=
  konT_of_static (codeOKS_tabX hP.invP.invK fS j sccs scc inl).toCodeOK
    (fun c hc => pureBellN_tabX (gul := gul) hP fS sccs scc inl hc)
    (sockNorm_tabX hP.invP.invK.invB fS j sccs scc inl)

/-- **An entry that a run of the driver made on the table read off a state of the pokes is an entry of the table of
trees**, at the needs of the cache behind the run: `treeEnt_of_run_made` without `hI`, `hhot`, `hn`, `htb`.  It takes
`InvPS` (the flags static): the clause of the tree at `%mean` reads the constant of `+mean-konst` semantically
(`konT_tabX`). -/
theorem treeEnt_of_run_tabP {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    (hls : ListStat (tabX fS L j sccs scc inl) l c0)
    (hcov : ∀ so ∈ l, SccCov (tabX fS L j sccs scc inl) so) (hpart : ListPart l)
    (hw : ∀ so ∈ l, Whole c0 so.1) (hc0 : CacheOK c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log)) {b : Bell} {s : Straight TM}
    (hg : get c.nary b = some s) (hnew : get c0.nary b = Option.none) :
    TreeEnt (tabX fS L j sccs scc inl).code (tabNeed c) (FlagB (tabX fS L j sccs scc inl)) b s.need :=
  treeEnt_of_run_made (inlGraph_tabX hi hT) (tabX_hot fS L j sccs scc inl) (konT_tabX hP fS sccs scc inl)
    (sockNorm_tabX hP.invP.invK.invB fS j sccs scc inl)
    (tabOK_tabX hP.invP.invK.invB hP.invP.flags fS sccs scc inl)
    hls hcov hpart hw hc0 h hg hnew

/-- **An entry of the ghost table goes over a scan**: the code table keeps its entries and is closed under its
calls, so the code, the graph of `+inlined` and the semantic pure bells all go up. -/
theorem treeEnt_scan {L L' : LongB M} (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    {need : Bell → Option NeedOrd} {b : Bell} {nd : NeedOrd}
    (h : TreeEnt (realOf L.code) need (PureS (realOf L.code)) b nd) :
    TreeEnt (realOf L'.code) need (PureS (realOf L'.code)) b nd := by
  have hext : ∀ b nb, realOf L.code b = some nb → realOf L'.code b = some nb := by
    intro b nb hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
    show (Treap.get L'.code b).map (·.nomm) = some e.nomm
    rw [hold b e he]
    rfl
  exact h.mono hext (fun _ _ hn => hn) (fun _ ha => ha.grow hext (codeIn_real hcov hin))

/-- **(NEED-DET) of the code table of a state of the pokes**, at a table of straights whose every entry is an
entry of the table of trees: no premise of the pure bells, of `CodeOK` or of (FOL). -/
theorem needDet_real {L : LongB M} (hK : InvK libT L) {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt (realOf L.code) (gneed G) (PureS (realOf L.code)) b s.need) :
    NeedDet (gul := gul) (realOf L.code) (gneed G) :=
  needDet_of_ent hK.codeOKS.toCodeOK hK.codeOKS.folOK (pureU_pureS _) hG

/-- **The converse half at the same table** (the statement of `NeedDetT`, same fuel). -/
theorem needDetT_real {L : LongB M} (hK : InvK libT L) {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt (realOf L.code) (gneed G) (PureS (realOf L.code)) b s.need) :
    ∀ b nm nd x y t m, realOf L.code b = some nm → gneed G b = some nd → SkaModel.Fits b.less x →
      Reb nd b.less x y → (nommF libT gul (realOf L.code) m t y nm).isSome = true →
      ∃ m', (nommF libT gul (realOf L.code) m' t x nm).isSome = true :=
  needDetT_of_ent hK.codeOKS.toCodeOK hK.codeOKS.folOK (pureU_pureS _) hG

end QRet
end SkaModel
end Formalization

section Axioms
open Formalization.SkaModel.QRet
end Axioms
