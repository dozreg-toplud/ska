import proofs.Sound.Compile.FinQRetCons
import proofs.Total.NommGrow

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (PURE) at the tables of the pokes

The field `pure` of `RdHyp T` says that a bell whose flag `pure` is `&` returns whenever its run ends.  A
table whose flags were those of ONE SCC loop from the empty flag map would not be enough, since the scan arm of
every `%full` poke runs the SCC loop over the NEW SCCs, from the flags of the code table, on the code table that the
poke has grown (`scanX`, `proofs/Total/ScanLoop.lean`, read only).

Here the soundness of the flags is an INVARIANT OF THE POKES, `InvP L`:

* `InvK libT L` ((Q-RET), `FinQRetInv.lean`), (CALLS-COVER), (CALLS-IN) of `proofs/Total`;
* `FlagSound`: every `&` of the flags `pure` in the entries of the code table is right (`PureBell`), on the code table
  of `L`.

It holds of the empty state (`invP_empty`); the scan arm keeps it (`invP_scanArmX`: the old flags stay right on the
grown table by `nommF_grow`, the loop keeps them right by `sccLoop_sound`, and the flags of the table behind the
scan are the flags the loop returned, `scanX_flags`); no other part of a poke writes `long`.

At the table of the driver: **`pureTab_tabX`**, **`rdHyp_tabP`** (all five fields of `RdHyp`), with no
premise on the code table, the bells, the flags or `+inlined` but `InvP L` and `InlInv`, `SccT`.

`InvK` needs that `+safe-fol-fol` refuses axis 0: it would be false without that test (witness in the header of
`FinQRetInv.lean`).  `proofs/Total` is imported read only.
-/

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

/-! ## A flag is at a bell with code -/

/-- Every `&` of the flags `pure` of a flag table is at a bell with code. -/
def FlagDom (code : Bell → Option Nomm) (ft : FlagTab) : Prop :=
  ∀ b tot, ft b = some (true, tot) → ∃ nb, code b = some nb

/-- The flags of a code table are at its bells: they are in the entries. -/
theorem flagDom_code (code : M Bell (VarEntry M)) : FlagDom (realOf code) (flagsOf code) := by
  intro b tot hb
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨e.nomm, by simp [realOf, he]⟩

/-! ## The flags stay right when the code table grows -/

/-- **A sound flag table stays sound on a code table that extends a closed one**: the run of a nomm of the old
table is the same on the new one (`nommF_grow`). -/
theorem flagSound_grow {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    (hcl : ∀ b nb, code b = some nb → CodeIn code nb) {ft : FlagTab} (hd : FlagDom code ft)
    (hs : FlagSound (gul := gul) code ft) : FlagSound (gul := gul) code' ft := by
  intro b tot hb nb' hnb' x hx m t r hr
  obtain ⟨nb, hnb⟩ := hd b tot hb
  have e : nb' = nb := by rw [hext b nb hnb] at hnb'; exact (Option.some.inj hnb').symm
  rw [e] at hr
  rw [nommF_grow libT _ hext hcl m nb (hcl b nb hnb) t x] at hr
  exact hs b tot hb nb hnb x hx m t r hr

/-- **(PURE) of a table whose flags are sound**. -/
theorem pureTab_of_sound {T : Drv.Tab} {ft : FlagTab} (hs : FlagSound (gul := gul) T.code ft)
    (hf : ∀ b, T.flag b = (ft b).map (·.1)) : PureTab (gul := gul) T := by
  intro b nb hb hnb x hx m t r hr
  have hfb : T.flag b = some true := by
    rcases hb with hb | hb
    · have hb' : (T.flag b).getD false = true := hb
      cases hfl : T.flag b with
      | none => rw [hfl] at hb'; cases hb'
      | some v => rw [hfl] at hb'; cases hb'; rfl
    · exact hb
  rw [hf b] at hfb
  obtain ⟨⟨pu, tot⟩, hft, e⟩ := Option.map_eq_some_iff.1 hfb
  have e' : pu = true := e
  subst e'
  exact hs b tot hft nb hnb x hx m t r hr

/-! ## The invariant -/

/-- **The invariant of the pokes with the flags sound**, on the code state. -/
structure InvP (L : LongB M) (gul : Noun := A 0) : Prop where
  invK : InvK libT L
  cover : CallsCover L.code
  callsIn : CallsIn L.code
  sound : FlagSound (gul := gul) (realOf L.code) (flagsOf L.code)

/-- **`InvP` holds of the empty code state.** -/
theorem invP_empty : InvP (gul := gul) (⟨Treap.empty, Treap.empty, Treap.empty⟩ : LongB M) :=
  ⟨invK_empty libT, callsCover_empty, callsIn_empty, fun b tot h => by simp [flagsOf, Treap.get_empty] at h⟩

/-- **The scan arm of `%full` keeps `InvP`**: the flags of the old entries stay right on the grown code table, and the
SCC loop over the new SCCs keeps them right. -/
theorem invP_scanArmX {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hP : InvP (gul := gul) L) (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    InvP (gul := gul) r.2.1 := by
  have hK' := invK_scanArmX hP.invK h
  obtain ⟨hB', hcov', hin', -, hold, -, -⟩ :=
    scanArmX_keeps hP.invK.invB hP.cover hP.callsIn h
  obtain ⟨L', reg', sccs, hk, hw, h1, hloop⟩ := scanX_flags (scanArmX_some h)
  have hext : ∀ b nb, realOf L.code b = some nb → realOf r.2.1.code b = some nb := by
    intro b nb hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
    show (Treap.get r.2.1.code b).map (·.nomm) = some e.nomm
    rw [hold b e he]
    rfl
  have hn : ∀ b nb, realOf r.2.1.code b = some nb → sockNorm b.less = true :=
    fun b nb hb => sockNorm_of_normSock (hB'.bellNorm b nb hb)
  rw [← flagsWritten_realOf hw] at hloop
  exact ⟨hK', hcov', hin', sccLoop_sound hK'.codeOKS.toCodeOK hn _ _ _
    (flagSound_grow hext (codeIn_real hP.cover hP.callsIn) (flagDom_code _) hP.sound) hloop⟩

/-! ## At the table of the driver -/

/-- **(PURE) of the table of the driver read off a state of the pokes.** -/
theorem pureTab_tabX {L : LongB M} {j : JX M R} (hP : InvP (gul := gul) L) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    PureTab (gul := gul) (tabX fS L j sccs scc inl) :=
  pureTab_of_sound (gul := gul) (T := tabX fS L j sccs scc inl) (ft := flagsOf L.code) hP.sound (fun _ => rfl)

/-- **`RdHyp` of the table of the driver, all five fields**: `hot` = `hotOK_tabX`, `norm` = `sockNorm_tabX`,
`pure` = `pureTab_tabX`, `done` = `sureOfDone_tabX`, `sweep` = `sureOfSweep_tabX`. -/
theorem rdHyp_tabP {L : LongB M} {j : JX M R} (hP : InvP (gul := gul) L) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : RdHyp (gul := gul) (tabX fS L j sccs scc inl) :=
  ⟨hotOK_tabX fS L j sccs scc inl, sockNorm_tabX hP.invK.invB fS j sccs scc inl, pureTab_tabX hP fS sccs scc inl,
    sureOfDone_tabX hP.invK hi hT, sureOfSweep_tabX hP.invK hi hT⟩

end QRet
end SkaModel
end Formalization
