import lemmas.Fin.FinQRetTab
import lemmas.Fin.FinShapeStart

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The consumers of (Q-RET) at the tables of the pokes (track FIN, run fifteen)

`CodeOK`, (INLINE) (`InlAnnot`), (CAPE-NORM) of the bells and "no hot jet" are no hypotheses at the table of the
driver read off a state of the pokes, `tabX fS L j sccs scc inl` (`lemmas/Total/InstanceX.lean`, read only):
they follow from `InvK libT L` (`FinQRetInv.lean`: a theorem at every state the pokes of the top statement reach,
`invK_reachI_armsI`) and, for the entries of `inl.cache`, from the totality track's `InlInv` and `SccT`.

ABOUT THE FIXED `+safe-fol-fol` (the Hoon round of 2026-12-22): `InvK` is false on the Hoon before it (witness in
the header of `FinQRetInv.lean`).

* `sockNorm_of_normSock`, `sockNorm_tabX`: (CAPE-NORM) of the bells, from the clause `bellNorm` of `InvB`.
* `hotOK_tabX`, `tabOK_tabX` (the totality track's statics of the table: `scan_a10`, `scan_closed`, `scan_less`,
  (T-FLAG) from `FlagsOK`).
* The fields of `RdHyp (tabX ..)`: `hot` = `hotOK_tabX`, `norm` = `sockNorm_tabX`, `sweep` =
  **`sureOfSweep_tabX`**, `done` = **`sureOfDone_tabX`** (with (T-FLAG)); `pure` is `pureTab_of_flags`, which still
  takes the flags as those of ONE SCC loop from the empty flag map (`hfl`, `hf`): **`rdHyp_tabX`** keeps these two.
* **`env_of_run_tabX`**, **`naryOK_of_run_tabX`**: `env_of_run_stat_start` and `naryOK_of_run_start` at `tabX`
  without `hhot`, `hc`, `hn`, `hi`, `htb`.
-/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## (CAPE-NORM), no hot jet, the statics -/

theorem capeNorm_of_normCape : ∀ {c : Cape}, NormCape c → capeNorm c = true
  | Cape.yes, _ => rfl
  | Cape.no, _ => rfl
  | Cape.cell h t, hn => by
    obtain ⟨h1, h2, h3⟩ := hn
    simp [capeNorm, h1, capeNorm_of_normCape h2, capeNorm_of_normCape h3]

theorem sockNorm_of_normSock : ∀ {s : Sock}, NormSock s → sockNorm s = true
  | Sock.void, _ => rfl
  | Sock.mk _ _, hn => capeNorm_of_normCape hn

/-- (CAPE-NORM) of the bells of the table of the driver, from `InvB`. -/
theorem sockNorm_tabX {lib : Lib} {L : LongB M} (hB : InvB lib L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    ∀ b nb, (tabX fS L j sccs scc inl).code b = some nb → sockNorm b.less = true :=
  fun b nb hb => sockNorm_of_normSock (hB.bellNorm b nb hb)

/-- The table of the driver has no hot jet. -/
theorem hotOK_tabX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit))
    (scc : M Bell Unit) (inl : M Bell Nomm) : HotOK (tabX fS L j sccs scc inl) :=
  { nolax := fun b nd hb => by rw [tabX_hot] at hb; cases hb
    bell := fun b nd hb => by rw [tabX_hot] at hb; cases hb }

/-- The totality track's statics of the table of the driver, from `InvB` and (T-FLAG) of the state. -/
theorem tabOK_tabX {lib : Lib} {L : LongB M} (hB : InvB lib L) {j : JX M R} (hfl : FlagsOK L.code j.flags)
    (fS : SccFuel M) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    Total.TabOK (tabX fS L j sccs scc inl) where
  a10 := scan_a10 hB
  closed := fun b m hb k hk => scan_closed hB b m hb k (infoB_sub_callB _ _ hk)
  flag := fun b m hb => by
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp (show realOf L.code b = some m from hb)
    obtain ⟨p, hp⟩ := hfl b e he
    exact ⟨p.1, by show (Treap.get j.flags b).map (·.1) = some p.1; rw [hp]; rfl⟩
  less := scan_less hB
  hot := fun b nd h => by rw [tabX_hot] at h; cases h

/-! ## The fields of `RdHyp` at the table of the driver -/

/-- **(SURE-OF) of a sweep compile at the table of the driver**: no hypothesis on the code table or on
`+inlined`. -/
theorem sureOfSweep_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : SureOfSweep (gul := gul) (tabX fS L j sccs scc inl) :=
  sureOfSweep_of (gul := gul) (codeOKS_tabX hK fS j sccs scc inl).toCodeOK (sockNorm_tabX hK.invB fS j sccs scc inl)
    (inlAnnot_tabX hK hi hT)

/-- **(SURE-OF) of a final compile at the table of the driver.** -/
theorem sureOfDone_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : SureOfDone (gul := gul) (tabX fS L j sccs scc inl) :=
  sureOfDone_of_stat (gul := gul) (hotOK_tabX fS L j sccs scc inl) (tabOK_tabX hK.invB hfl fS sccs scc inl)
    (sureOfSweep_tabX hK hi hT)

/-- **`RdHyp` of the table of the driver**: the fields `hot`, `norm`, `done`, `sweep` are theorems; `pure` takes
the flags as those of one SCC loop from the empty flag map (`hl`, `hf`). -/
theorem rdHyp_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) {ft : PokeF.FlagTab} {l : List (List Bell)}
    (hl : PokeF.sccLoop (realOf L.code) (fun _ => none) l = some ft)
    (hf : ∀ b, flagX j b = (ft b).map (·.1)) : RdHyp (gul := gul) (tabX fS L j sccs scc inl) :=
  rdHyp_of_shape (gul := gul) (hotOK_tabX fS L j sccs scc inl) (codeOKS_tabX hK fS j sccs scc inl).toCodeOK
    (sockNorm_tabX hK.invB fS j sccs scc inl) hl hf (inlAnnot_tabX hK hi hT) (sureOfDone_tabX hK hfl hi hT)

/-! ## The tops at the table of the driver -/

/-- **(ENV) at every compile of a run of the driver on the table read off a state of the pokes, from a start
cache**: `env_of_run_stat_start` without `HotOK`, `CodeOK`, (CAPE-NORM), (INLINE) and `Total.TabOK`. -/
theorem env_of_run_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) {ft : PokeF.FlagTab} {sl : List (List Bell)}
    (hl : PokeF.sccLoop (realOf L.code) (fun _ => none) sl = some ft)
    (hf : ∀ b, flagX j b = (ft b).map (·.1))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat (tabX fS L j sccs scc inl) l c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) (tabX fS L j sccs scc inl) c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env (tabX fS L j sccs scc inl)) (sndOf (tabX fS L j sccs scc inl).code)
        (tabX fS L j sccs scc inl).code ∧
      SureRead (gul := gul) (e.env (tabX fS L j sccs scc inl)) (tabX fS L j sccs scc inl).code :=
  env_of_run_stat_start (gul := gul) (hotOK_tabX fS L j sccs scc inl) (codeOKS_tabX hK fS j sccs scc inl).toCodeOK
    (sockNorm_tabX hK.invB fS j sccs scc inl) hl hf (inlAnnot_tabX hK hi hT)
    (tabOK_tabX hK.invB hfl fS sccs scc inl) hsame hls hc0 hr0 h

/-- **`NaryOK` of every entry by arguments at the end of a run of the driver on the table read off a state of the
pokes, from a start cache**: `naryOK_of_run_start` without `hhot`, `hc`, `hn`, `hi`, `htb`. -/
theorem naryOK_of_run_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) {ft : PokeF.FlagTab} {sl : List (List Bell)}
    (hl : PokeF.sccLoop (realOf L.code) (fun _ => none) sl = some ft)
    (hf : ∀ b, flagX j b = (ft b).map (·.1))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    (hls : ListStat (tabX fS L j sccs scc inl) l c0)
    (hcov : ∀ so ∈ l, SccCov (tabX fS L j sccs scc inl) so) (hpart : ListPart l)
    (hw : ∀ so ∈ l, Whole c0 so.1) (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) (tabX fS L j sccs scc inl) c0)
    (hold : ∀ b s nm, get c0.nary b = some s → (tabX fS L j sccs scc inl).inl b = some nm →
      NaryOK (gul := gul) (tabNeed c0) (tabX fS L j sccs scc inl).code b nm s)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm}
    {s : Straight TM} (hg : get c.nary b = some s) (hinl : (tabX fS L j sccs scc inl).inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env (tabX fS L j sccs scc inl)) b (tabNeed c b))
        (sndOf (tabX fS L j sccs scc inl).code) (tabX fS L j sccs scc inl).code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env (tabX fS L j sccs scc inl)) b (tabNeed c b))
        (sndOf (tabX fS L j sccs scc inl).code) b nm pes out.str),
      capeNorm S.cape = true) :
    NaryOK (gul := gul) (tabNeed c) (tabX fS L j sccs scc inl).code b nm s :=
  naryOK_of_run_start (gul := gul) (tabX_hot fS L j sccs scc inl) (codeOKS_tabX hK fS j sccs scc inl).toCodeOK
    (sockNorm_tabX hK.invB fS j sccs scc inl) hl hf (inlAnnot_tabX hK hi hT)
    (tabOK_tabX hK.invB hfl fS sccs scc inl) hls hcov hpart hw hc0 hr0 hold h hg hinl hcl hrest

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.tabOK_tabX
#print axioms Formalization.SkaModel.QRet.sureOfSweep_tabX
#print axioms Formalization.SkaModel.QRet.sureOfDone_tabX
#print axioms Formalization.SkaModel.QRet.rdHyp_tabX
#print axioms Formalization.SkaModel.QRet.env_of_run_tabX
#print axioms Formalization.SkaModel.QRet.naryOK_of_run_tabX
