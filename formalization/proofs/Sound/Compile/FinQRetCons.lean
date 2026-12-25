import proofs.Sound.Compile.FinQRetTab
import proofs.Sound.Compile.FinShapeStart

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The consumers of (Q-RET) at the tables of the pokes

`CodeOK`, (INLINE) (`InlAnnot`), (CAPE-NORM) of the bells and "no hot jet" are no hypotheses at the table of the
driver read off a state of the pokes, `tabX fS L j sccs scc inl` (`proofs/Total/InstanceX.lean`, read only): they
follow from `InvK libT L` (`FinQRetInv.lean`: a theorem at every state the pokes of the top statement reach) and, for the entries of `inl.cache`, from `InlInv` and `SccT`.

`InvK` needs that `+safe-fol-fol` refuses axis 0: it would be false without that test (witness in the header of
`FinQRetInv.lean`).

* `sockNorm_of_normSock`, `sockNorm_tabX`: (CAPE-NORM) of the bells, from the clause `bellNorm` of `InvB`.
* `hotOK_tabX`, `tabOK_tabX` (the statics of the table: `scan_a10`, `scan_closed`, `scan_less`, (T-FLAG) from
  `FlagsOK`).
* The fields of `RdHyp (tabX ..)`: `hot` = `hotOK_tabX`, `norm` = `sockNorm_tabX`, `sweep` =
  **`sureOfSweep_tabX`**, `done` = **`sureOfDone_tabX`** (with (T-FLAG)).  The field `pure`, and with it all five
  fields together, is in `FinQRetPure.lean` (`pureTab_tabX`, `rdHyp_tabP`).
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

end QRet
end SkaModel
end Formalization
