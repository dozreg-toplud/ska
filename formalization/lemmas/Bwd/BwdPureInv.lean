import lemmas.Bwd.BwdPure
import lemmas.Fin.FinQRetPure

/-! # (BWD), part eighteen: (PURE-T) at the tables of the pokes (track BWD, run two, 2026-12-22)

`pureTabT_of_flags` (`BwdPure.lean`) is (PURE-T) of a table whose flags are those of ONE SCC loop from the empty
flag map, under the two premises `hl`, `hf` of the partial `pureTab_of_flags`.  Track FIN has since made the
soundness of the flags an invariant of the pokes (`InvP L j`, `Fin/FinQRetPure.lean`): the scan arm of every
`%full` poke runs the loop over the new SCCs from the flags of the state, on the grown code table.  `InvP` holds
the PARTIAL soundness (`FlagSound`: a bell flagged `&` returns a product whenever it returns), which does not
give the total one.  Here the total soundness rides on the same invariant, by the same walk:

* `InvPT L j`: `InvP L j` and `FlagSoundT` of the flags of the state on the code table of the state (every `&`
  RETURNS a product on every subject that fits its bell).
* `invPT_empty`, `invPT_scanArmX` (the old flags stay total on the grown table by `nommF_grow`, the loop keeps
  them total by `sccLoop_soundT`), `invPT_full`, `invPT_dire`, `invPT_fast`, `invPT_reachI`, and
  **`invPT_reachI_armsI`**: at every state the totality track's instance reaches from the empty state, with NO
  hypothesis.
* **`pureTabT_tabX`**: (PURE-T) of the table of the driver read off a state of the pokes, from `InvPT L j` alone:
  no premise of the flags is left. -/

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

/-- **A flag table whose every `&` returns stays so on a code table that extends a closed one** (the total twin
of `flagSound_grow`). -/
theorem flagSoundT_grow {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    (hcl : ∀ b nb, code b = some nb → CodeIn code nb) {ft : FlagTab} (hd : FlagDom code ft)
    (hs : FlagSoundT code ft) : FlagSoundT code' ft := by
  intro b tot hb nb' hnb' x hx t
  obtain ⟨nb, hnb⟩ := hd b tot hb
  have e : nb' = nb := by rw [hext b nb hnb] at hnb'; exact (Option.some.inj hnb').symm
  subst e
  obtain ⟨v, hv⟩ := hs b tot hb nb' hnb x hx t
  refine ⟨v, ?_⟩
  have e2 : (fun m => nommF libT (A 0) code' m t x nb') = fun m => nommF libT (A 0) code m t x nb' :=
    funext fun m => nommF_grow libT _ hext hcl m nb' (hcl b nb' hnb) t x
  rw [e2]
  exact hv

/-- **(PURE-T) of a table whose flags are total** (the end of `pureTabT_of_flags`). -/
theorem pureTabT_of_soundT {T : Drv.Tab} {ft : FlagTab} (hs : FlagSoundT T.code ft)
    (hf : ∀ b, T.flag b = (ft b).map (·.1)) : PureTabT T := by
  intro b nb hb hnb x hx t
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
  obtain ⟨v, ev⟩ := hs b tot hft nb hnb x hx t
  obtain ⟨m, hm⟩ := ev.exists
  exact ⟨m, v, hm⟩

/-- **The invariant of the pokes with the flags total**: `InvP`, and every `&` of the flags of the state RETURNS
a product on every subject that fits its bell. -/
structure InvPT (L : LongB M) (j : JX M R) : Prop where
  invP : InvP L j
  soundT : FlagSoundT (realOf L.code) (fun c => Treap.get j.flags c)

theorem InvPT.of_flags {L : LongB M} {j j' : JX M R} (hP : InvPT L j) (h : j'.flags = j.flags) : InvPT L j' :=
  ⟨hP.invP.of_flags h, by rw [h]; exact hP.soundT⟩

/-- **`InvPT` holds of the empty code state with no flags.** -/
theorem invPT_empty (reg : R) (cole : M Bell Noun) :
    InvPT (⟨Treap.empty, Treap.empty, Treap.empty⟩ : LongB M) (⟨reg, cole, Treap.empty⟩ : JX M R) :=
  ⟨invP_empty reg cole, fun b tot h => by simp [Treap.get_empty] at h⟩

/-- **The scan arm of `%full` keeps `InvPT`.** -/
theorem invPT_scanArmX {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hP : InvPT L j) (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    InvPT r.2.1 r.2.2.1 := by
  have hP' := invP_scanArmX hP.invP h
  refine ⟨hP', ?_⟩
  have hK' := invK_scanArmX hP.invP.invK h
  obtain ⟨hB', hcov', hin', hfl', -, hold, -, -⟩ :=
    scanArmX_keeps hP.invP.invK.invB hP.invP.cover hP.invP.callsIn hP.invP.flags h
  unfold scanArmX scanX at h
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
  exact sccLoop_soundT hK'.codeOKS.toCodeOK hn _ _ _
    (flagSoundT_grow hext (codeIn_real hP.invP.cover hP.invP.callsIn) hP.invP.dom hP.soundT) hloop

/-- **A `%full` poke keeps `InvPT`.** -/
theorem invPT_full {A : Arms M TM (JX M R) H (CRX M)} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hP : InvPT st.long st.jets)
    (hp : pokeSF A opt st (Ovum.full s f) = some (out, st')) : InvPT st'.long st'.jets := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  rw [hA] at hk
  have hP' := invPT_scanArmX hP hk
  split at hp
  · cases hp; exact hP'
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    rw [step_long hp1, step_jets hp1]; exact hP'

/-- **A `%dire` poke keeps `InvPT`**: the compile step writes neither `long` nor `jets`. -/
theorem invPT_dire {A : Arms M TM (JX M R) H (CRX M)} (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {b : Bell} {m : Bool} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hP : InvPT st.long st.jets)
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvPT st'.long st'.jets := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  rw [step_long hp1, step_jets hp1]; exact hP

/-- **A `%fast` poke keeps `InvPT`.** -/
theorem invPT_fast {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hF : A.fastPoke = fastPokeN)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool}
    {p : Noun} {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)} (hP : InvPT st.long st.jets)
    (hp : pokeSF A opt st (Ovum.fast reset p) = some (out, st')) : InvPT st'.long st'.jets := by
  simp only [pokeSF, hF] at hp
  obtain ⟨q, hq, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact hP.of_flags (fastPokeN_flags hq)

/-- **`InvPT` holds of every state of the model-level reach** from a state where it holds. -/
theorem invPT_reachI {A : Arms M TM (JX M Total.Regs) H (CRX M)} {env : Env Total.Regs}
    {jet : H → JX M Total.Regs → (Bell → Option Datum) → Total.Regs → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M Total.Regs → Nat} {bf : BEnv M → Nat} {X : RegsX Total.Regs}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (hF : A.fastPoke = fastPokeN)
    (opt : Straight TM → Option (Straight TM)) (lib0 : Lib) {st₀ st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h₀ : InvPT st₀.long st₀.jets) (h : ReachI lib0 (pokeSF A opt) st₀ st) : InvPT st.long st.jets :=
  reachI_keeps (Inv := fun st => InvPT st.long st.jets) lib0
    ⟨fun _ _ _ _ _ hI hp => invPT_dire opt hI hp, fun _ _ _ _ _ hI hp => invPT_full hA opt hI hp⟩
    (fun _ _ _ _ _ hI hp => invPT_fast hF opt hI hp) h₀ h

/-- **`InvPT` at every state the totality track's instance reaches from the empty state**: no hypothesis.  So
every bell that the state flags `pure` RETURNS a product on every subject that fits it. -/
theorem invPT_reachI_armsI (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (lib0 : Lib) (hot : H)
    {st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h : ReachI lib0 (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) st) : InvPT st.long st.jets :=
  invPT_reachI (A := armsI A0 env fold frozen) (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
    (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) rfl rfl opt lib0 (invPT_empty _ _) h

/-- **(PURE-T) of the table of the driver read off a state of the pokes**: no premise of the flags. -/
theorem pureTabT_tabX {L : LongB M} {j : JX M R} (hP : InvPT L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    PureTabT (tabX fS L j sccs scc inl) :=
  pureTabT_of_soundT (T := tabX fS L j sccs scc inl) (ft := fun c => Treap.get j.flags c) hP.soundT
    (fun _ => rfl)

end QRet
end SkaModel
end Formalization

open Formalization.SkaModel.QRet in
#print axioms invPT_reachI_armsI
open Formalization.SkaModel.QRet in
#print axioms pureTabT_tabX
