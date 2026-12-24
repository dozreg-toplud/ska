import lemmas.Fin.FinMearCold
import lemmas.Bwd.BwdArgs
import lemmas.Bwd.BwdLawInB

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The node facts of `ToneRel` backward: `+mack` of the traps of a `%mean` (track BWD, run six)

`ToneRel` in the place of the coarse blur needs the law of the walk at the FINER instance of the class `BlurAt`
(`standT`: a frame of a trace register is read as the set of the frames of `+mink` it stands for), whose node
facts (`MeanFrames`) are facts about `+mack` of the traps.  Two of the three are theorems here, at every
environment below a table of needs with (NEED-DET) in its two directions at the gate `A 0` (`+mack` is `+mink`
with no scry gate):

* (C) `coldMack`: the trap that `+soft-cons` rebuilds has the `+mack` of the trap (FIN's `mackSame_reb`,
  `lemmas/Fin/FinMearCold.lean`, read as it is).
* (M) `hotMack`: two traps that fit the bell, have its formula as their head and the same split by its need have
  the same `+mack` (from `ArgsDet`, `BwdArgs.lean`, through `nomm_agree`).
* `standT_coldE`, `standT_hotE`: the fields `cold` and `hot` (with the premise of a cell formula, which RN1's
  follow-up adds to the field) of `MeanFrames` at `standT`, per environment.

NOT HERE: (K), `MackRel` of the constant of `+mean-konst` (the field `konst`): the conjunct `KonstL` of
`NaryOKBL` / `MonoOKBL` (`BwdLiftTop.lean`), from FIN's `mackRel_tabX` (`konstL_tabX`, `BwdGhostL.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- One direction of (M): where `+mack` of one trap returns (a product), so does `+mack` of the other. -/
theorem mack_of_argsDet (hc : CodeOK libT code) (hA : ArgsDet (gul := A 0) code need) {b : Bell} {nm : Nomm}
    {nd : NeedOrd} (hb : code b = some nm) (hn : need b = some nd) {t t' : Noun} {vals : List Noun}
    (hf : SkaModel.Fits b.less (C b.fol t)) (hf' : SkaModel.Fits b.less (C b.fol t'))
    (hs : split nd (C b.fol t) = some vals) (hs' : split nd (C b.fol t') = some vals) :
    (∀ n, Mink libT (A 0) [] (C b.fol t) b.fol (Tone.zero n) → Mink libT (A 0) [] (C b.fol t') b.fol (Tone.zero n)) ∧
    ((∃ r, Mink libT (A 0) [] (C b.fol t) b.fol r) → ∃ r, Mink libT (A 0) [] (C b.fol t') b.fol r) := by
  have ax := fun r => nomm_agree libT (A 0) code hc (hc b nm hb) hf [] r
  have ay := fun r => nomm_agree libT (A 0) code hc (hc b nm hb) hf' [] r
  have key : ∀ m r, nommF libT (A 0) code m [] (C b.fol t) nm = some r →
      ∃ m' r', nommF libT (A 0) code m' [] (C b.fol t') nm = some r' ∧ blur (some r') = blur (some r) :=
    fun m r hr => hA b nm _ _ vals [] m r hb hf hf' (by rw [hn]; exact hs) (by rw [hn]; exact hs') hr
  constructor
  · intro n hm
    obtain ⟨m, hm⟩ := (ax _).1 hm
    obtain ⟨m', r', hr', hbl⟩ := key m _ hm
    have e := blur_zero_inv hbl.symm
    cases e
    exact (ay _).2 ⟨m', hr'⟩
  · rintro ⟨r, hm⟩
    obtain ⟨m, hm⟩ := (ax _).1 hm
    obtain ⟨m', r', hr', -⟩ := key m _ hm
    exact ⟨r', (ay _).2 ⟨m', hr'⟩⟩

/-- **(M): two traps with the same split have the same `+mack`.** -/
theorem hotMack (hc : CodeOK libT code) (hA : ArgsDet (gul := A 0) code need) {b : Bell} {nm : Nomm}
    {nd : NeedOrd} (hb : code b = some nm) (hn : need b = some nd) {t t' : Noun} {vals : List Noun}
    (hf : SkaModel.Fits b.less (C b.fol t)) (hf' : SkaModel.Fits b.less (C b.fol t'))
    (hs : split nd (C b.fol t) = some vals) (hs' : split nd (C b.fol t') = some vals) :
    MackSame libT (C b.fol t) (C b.fol t') :=
  have h1 := mack_of_argsDet hc hA hb hn hf hf' hs hs'
  have h2 := mack_of_argsDet hc hA hb hn hf' hf hs' hs
  ⟨_, _, _, _, rfl, rfl, fun n => ⟨h1.1 n, h2.1 n⟩, ⟨h1.2, h2.2⟩⟩

/-- **(C): the rebuilt trap has the `+mack` of the trap** (FIN's `mackSame_reb`). -/
theorem coldMack (hc : CodeOK libT code) (hD : NeedDet (gul := A 0) code need)
    (hDT : NeedDetT (gul := A 0) code need) {b : Bell} {nm : Nomm} {nd : NeedOrd} (hb : code b = some nm)
    (hn : need b = some nd) {trap S : Noun} (hfit : SkaModel.Fits b.less trap) (ht : ∃ t, trap = C b.fol t)
    (hreb : Reb nd b.less trap S) (hh : ∃ t', S = C b.fol t') : MackSame libT S trap := by
  obtain ⟨t, rfl⟩ := ht
  exact QRet.mackSame_reb hc hD hDT hb hn hfit rfl hreb hh

/-- **The field `cold` of `MeanFrames` at `standT`**, at an environment below the table of needs. -/
theorem standT_coldE {N : Needs} {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hc : CodeOK libT code) (hD : NeedDet (gul := A 0) code need) (hDT : NeedDetT (gul := A 0) code need) :
    ∀ b nd trap S, env.need b = some nd → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
      (∃ t, trap = C b.fol t) → Reb nd b.less trap S → (∃ t', S = C b.fol t') →
      standT libT N (Tag.mean, S) = standT libT N (Tag.mean, trap) :=
  fun b nd _ _ hn ⟨_, hb⟩ hf ht hr hh => standT_cold (coldMack hc hD hDT hb (hle b nd hn) hf ht hr hh)

/-- **The field `hot` of `MeanFrames` at `standT`, with the premise of a cell formula**, at an environment below
the table of needs whose needs are in `N` and whose bells with a need have a sock that is not `%void`
(`EnvOK.bell`). -/
theorem standT_hotE {N : Needs} {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hN : ∀ a nd, env.need a = some nd → N a false = some nd)
    (hv : ∀ a nd, env.need a = some nd → a.less ≠ Sock.void)
    (hc : CodeOK libT code) (hD : NeedDet (gul := A 0) code need) (hDT : NeedDetT (gul := A 0) code need)
    (b : Bell) (nd : NeedOrd) (trap : Noun) (vals : List Noun) (hn : env.need b = some nd)
    (hcode : ∃ nb, code b = some nb) (hcell : ∃ a c, b.fol = C a c) (hf : SkaModel.Fits b.less trap)
    (ht : ∃ t, trap = C b.fol t) (hs : split nd trap = some vals) :
    standT libT N (Tag.meaf, C b.toNoun (listNoun id vals)) = standT libT N (Tag.mean, trap) := by
  obtain ⟨t, rfl⟩ := ht
  obtain ⟨nb, hb⟩ := hcode
  refine standT_hot (bell_valid (hv b nd hn) hcell) hf rfl (hN b nd hn) hs ?_
  intro h' t' vals' hf' hfol hs' hl
  subst hfol
  cases Formalization.Compiler.listNoun_id_inj hl
  exact hotMack hc (argsDet_of_needDet hD hDT) hb (hle b nd hn) hf hf' hs hs'

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.hotMack
#print axioms Formalization.SkaModel.RunSpec.coldMack
#print axioms Formalization.SkaModel.RunSpec.standT_coldE
#print axioms Formalization.SkaModel.RunSpec.standT_hotE
