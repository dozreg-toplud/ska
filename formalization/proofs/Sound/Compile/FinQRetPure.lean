import proofs.Sound.Compile.FinQRetCons
import proofs.Total.NommGrow

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (PURE) at the tables of the pokes

The field `pure` of `RdHyp T` says that a bell whose flag `pure` is `&` returns whenever its run ends.  A
table whose flags were those of ONE SCC loop from the empty flag map would not be enough, since the scan arm of
every `%full` poke runs the SCC loop over the NEW SCCs, from the flags of the state, on the code table that the
poke has grown (`scanX`, `proofs/Total/ScanLoop.lean`, read only).

Here the soundness of the flags is an INVARIANT OF THE POKES, `InvP L j`:

* `InvK libT L` ((Q-RET), `FinQRetInv.lean`), (CALLS-COVER), (CALLS-IN) and (T-FLAG) of `proofs/Total`;
* `FlagDom`: every `&` of `j.flags` is at a bell with code;
* `FlagSound`: every `&` of `j.flags` is right (`PureBell`), on the code table of `L`.

It holds of the empty state (`invP_empty`); the scan arm keeps it (`invP_scanArmX`: the old flags stay right on the
grown table by `nommF_grow`, the loop keeps them right by `sccLoop_sound`); the compile step writes neither `long` nor
`jets`; a `%fast` poke keeps the flags by its text.
(`fastPokeN_flags`).

At the table of the driver: **`pureTab_tabX`**, **`rdHyp_tabP`** (all five fields of `RdHyp`), with no
premise on the code table, the bells, the flags or `+inlined` but `InvP L j` and `InlInv`, `SccT`.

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

/-! ## A `&` of the loop is at a bell with code -/

/-- Every `&` of the flags `pure` of a flag table is at a bell with code. -/
def FlagDom (code : Bell → Option Nomm) (ft : FlagTab) : Prop :=
  ∀ b tot, ft b = some (true, tot) → ∃ nb, code b = some nb

theorem sccFold_dom (code : Bell → Option Nomm) :
    ∀ (l : List Bell) (f ft' : FlagTab), FlagDom code f → l.foldl (Drv.sccF code) (some f) = some ft' →
      FlagDom code ft'
  | [], f, ft', hf, h => by
    cases h
    exact hf
  | b :: l, f, ft', hf, h => by
    rw [List.foldl_cons] at h
    cases he : evalFin code f b with
    | none =>
      have e : Drv.sccF code (some f) b = none := by simp [Drv.sccF, he]
      rw [e, sccF_none] at h
      cases h
    | some pt =>
      have e : Drv.sccF code (some f) b = some (fun c => if c = b then some pt else f c) := by simp [Drv.sccF, he]
      rw [e] at h
      refine sccFold_dom code l _ ft' ?_ h
      intro c tot hct
      have hct : (if c = b then some pt else f c) = some (true, tot) := hct
      by_cases hcb : c = b
      · subst hcb
        unfold evalFin at he
        obtain ⟨n, hn, -⟩ := Option.bind_eq_some_iff.mp he
        exact ⟨n, hn⟩
      · rw [if_neg hcb] at hct
        exact hf c tot hct

theorem sccStep_dom {code : Bell → Option Nomm} {ft ft' : FlagTab} {scc : List Bell}
    (hf : FlagDom code ft) (h : sccStep code ft scc = some ft') : FlagDom code ft' := by
  refine sccFold_dom code scc (fun c => if c ∈ scc then some (false, false) else ft c) ft' ?_ h
  intro c tot hct
  have hct : (if c ∈ scc then some (false, false) else ft c) = some (true, tot) := hct
  by_cases hm : c ∈ scc
  · rw [if_pos hm] at hct
    cases hct
  · rw [if_neg hm] at hct
    exact hf c tot hct

/-- **The SCC loop writes a `&` at bells with code only**: `+eval-finalized` reads the nomm of the member. -/
theorem sccLoop_dom (code : Bell → Option Nomm) :
    ∀ (l : List (List Bell)) (ft ft' : FlagTab), FlagDom code ft → sccLoop code ft l = some ft' →
      FlagDom code ft'
  | [], ft, ft', hf, h => by
    cases h
    exact hf
  | s :: l, ft, ft', hf, h => by
    simp only [sccLoop, Option.bind_eq_some_iff] at h
    obtain ⟨ft1, h1, h2⟩ := h
    exact sccLoop_dom code l ft1 ft' (sccStep_dom hf h1) h2

/-! ## The flags stay right when the code table grows -/

theorem flagDom_grow {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    {ft : FlagTab} (hd : FlagDom code ft) : FlagDom code' ft :=
  fun b tot hb => let ⟨nb, h⟩ := hd b tot hb; ⟨nb, hext b nb h⟩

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

/-- **The invariant of the pokes with the flags sound**, on the code state and the jets state. -/
structure InvP (L : LongB M) (j : JX M R) (gul : Noun := A 0) : Prop where
  invK : InvK libT L
  cover : CallsCover L.code
  callsIn : CallsIn L.code
  flags : FlagsOK L.code j.flags
  dom : FlagDom (realOf L.code) (fun c => Treap.get j.flags c)
  sound : FlagSound (gul := gul) (realOf L.code) (fun c => Treap.get j.flags c)

/-- `InvP` reads the jets state at its flags only. -/
theorem InvP.of_flags {L : LongB M} {j j' : JX M R} (hP : InvP (gul := gul) L j) (h : j'.flags = j.flags) : InvP (gul := gul) L j' :=
  ⟨hP.invK, hP.cover, hP.callsIn, by rw [h]; exact hP.flags, by rw [h]; exact hP.dom, by rw [h]; exact hP.sound⟩

/-- **`InvP` holds of the empty code state with no flags.** -/
theorem invP_empty (reg : R) (cole : M Bell Noun) :
    InvP (gul := gul) (⟨Treap.empty, Treap.empty, Treap.empty⟩ : LongB M) (⟨reg, cole, Treap.empty⟩ : JX M R) :=
  ⟨invK_empty libT, callsCover_empty, callsIn_empty, flagsOK_empty _,
    fun b tot h => by simp [Treap.get_empty] at h, fun b tot h => by simp [Treap.get_empty] at h⟩

/-- **The scan arm of `%full` keeps `InvP`**: the flags of the state stay right on the grown code table, and the
SCC loop over the new SCCs keeps them right. -/
theorem invP_scanArmX {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hP : InvP (gul := gul) L j) (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    InvP (gul := gul) r.2.1 r.2.2.1 := by
  have hK' := invK_scanArmX hP.invK h
  obtain ⟨hB', hcov', hin', hfl', -, hold, -, -⟩ :=
    scanArmX_keeps hP.invK.invB hP.cover hP.callsIn hP.flags h
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  dsimp only at h2 hK' hB' hcov' hin' hfl' hold ⊢
  have hext : ∀ b nb, realOf L.code b = some nb → realOf L'.code b = some nb := by
    intro b nb hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
    show (Treap.get L'.code b).map (·.nomm) = some e.nomm
    rw [hold b e he]
    rfl
  have hloop : sccLoop (realOf L'.code) (fun c => Treap.get j.flags c) (sccs.map rapKeys) =
      some (fun c => Treap.get fl c) := by
    rw [← get_sccLoopT, h2]
    rfl
  have hn : ∀ b nb, realOf L'.code b = some nb → sockNorm b.less = true :=
    fun b nb hb => sockNorm_of_normSock (hB'.bellNorm b nb hb)
  exact ⟨hK', hcov', hin', hfl', sccLoop_dom _ _ _ _ (flagDom_grow hext hP.dom) hloop,
    sccLoop_sound hK'.codeOKS.toCodeOK hn _ _ _
      (flagSound_grow hext (codeIn_real hP.cover hP.callsIn) hP.dom hP.sound) hloop⟩

/-- The compile step does not write `jets`. -/
theorem step_jets {A : Arms M TM (JX M R) H (CRX M)} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M R) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : p.2.jets = st.jets := by
  unfold compileStepF at h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rfl

/-- The `%fast` branch of `+poke` keeps the flags. -/
theorem fastPokeN_flags {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool} {p : Noun}
    {q : JX M Total.Regs × PokeM.Cache M TM (CRX M)} (h : fastPokeN st reset p = some q) :
    q.1.flags = st.jets.flags := by
  unfold fastPokeN at h
  obtain ⟨reg, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases reset with
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
    subst h
    rfl
  | true =>
    simp only [if_true] at h
    obtain ⟨cole, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-! ## At the table of the driver -/

/-- **(PURE) of the table of the driver read off a state of the pokes.** -/
theorem pureTab_tabX {L : LongB M} {j : JX M R} (hP : InvP (gul := gul) L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    PureTab (gul := gul) (tabX fS L j sccs scc inl) :=
  pureTab_of_sound (gul := gul) (T := tabX fS L j sccs scc inl) (ft := fun c => Treap.get j.flags c) hP.sound (fun _ => rfl)

/-- **`RdHyp` of the table of the driver, all five fields**: `hot` = `hotOK_tabX`, `norm` = `sockNorm_tabX`,
`pure` = `pureTab_tabX`, `done` = `sureOfDone_tabX`, `sweep` = `sureOfSweep_tabX`. -/
theorem rdHyp_tabP {L : LongB M} {j : JX M R} (hP : InvP (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : RdHyp (gul := gul) (tabX fS L j sccs scc inl) :=
  ⟨hotOK_tabX fS L j sccs scc inl, sockNorm_tabX hP.invK.invB fS j sccs scc inl, pureTab_tabX hP fS sccs scc inl,
    sureOfDone_tabX hP.invK hP.flags hi hT, sureOfSweep_tabX hP.invK hi hT⟩

end QRet
end SkaModel
end Formalization
