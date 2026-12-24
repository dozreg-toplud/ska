import lemmas.Link.State.FrBridge
import lemmas.Total.ScanGrow
import lemmas.Total.DirePoke
import lemmas.Link.State.ScanFresh
import lemmas.Total.CodeCellScan

/-!
# `OkX`: the states of the instance that the mold of the pill's state can hold (track ST, 2026-12-23)

The state of the model (`StX M H`) is wider than the pill's `state-0` in three places.  `OkX st` says that `st` is
in none of them; the frame bridge (`FrBridge (StX M H) OkX`) reads only such states, and puts only such states
back.  One line per clause on why the frame needs it:

* `new`: the stored registrations have `new = ~`.  The Hoon stores `root`, `core`, `batt`, `arms` (1915 to 1921,
  9992 to 9998) and hands `new.regs` to its caller: `jets.long-ska` has no slot for it.
* `flagsIn`, `flagsOn`: a bell has flags exactly when it has code.  The Hoon keeps `pure` and `total` INSIDE the
  entry of `code.long-ska` (`[nomm pure total]`); the model keeps them in a map of their own (`JX.flags`).
* `coleIn`: a bell with a ring has code.  `back.cole` is no part of the model's state; the frame writes it as the
  inverse jug of `call.cole`.  `+cole-put` (Hoon 1389 to 1392) ADDS the bell under its ring and never removes it
  from another, so `back` is the inverse jug only while no bell is given a ring twice: `+ska-cole-update` (1356)
  runs on the bells of the new code (each once), `+ska-cole-restore` (1395) empties `call` and `back` and runs it
  on the bells of `code`.  A bell with a ring and no code could get code and a second ring from a later `%full`.
* `codeCell`, `memoCell` (track CC, 2026-12-23): a bell with code has a formula that is a cell, and so has a
  formula with an entry in the memo.  The mold's types: `+$  bell  [less=sock fol=^]` (Hoon 642), `+$  memo  (map ^
  ..)` (746); the model's `Bell` and `Memo` hold any noun.  The two go together: the bake reads the memo under the
  formula of a bell (`Total.skaPokeB_codeCell`, `lemmas/Total/CodeCellScan.lean`).  With `Top.code_notVoid` the
  bells of the code table are bells that `+validate-bell` accepts.

**The pokes keep `OkX`** (`okKeptX`): the three issued pokes of the instance, from `OkX` itself; the half
`flagsOn` (`FlagsOK`) is read off the invariant after the poke.

* `scanX_keysIn`: the scan writes flags and rings at bells of the new code only (`sccLoop_frame`, `newSccs_ret`,
  `newGraph_vert`, `coleUpdate_frame`, `skaPokeB_old`: the argument of `scanArmX_grow`);
* `compileStepF_frame`: the compile step writes the cache only;
* `fastPokeN_keysIn`: `%fast` with reset rebuilds `call.cole` on the bells of `code`, without reset keeps it;
* `Total.scanArmX_codeCell`: the scan of `%full` (at a cell formula: F1) keeps `codeCell` and `memoCell`; `%dire`
  and `%fast` leave `long`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

namespace Formalization
namespace SkaModel
namespace Frame

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF Formalization.SkaModel.Total Formalization.SkaModel.TotOpt
open Formalization.SkaModel.QRet
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The states that the mold of the pill's state can hold** (see the head of the file for each clause). -/
structure OkX (st : StX M H) : Prop where
  /-- the stored registrations have `new = ~` -/
  new : st.jets.reg.new = A 0
  /-- a bell with flags has code -/
  flagsIn : ∀ b p, Treap.get st.jets.flags b = some p → ∃ e, Treap.get st.long.code b = some e
  /-- a bell with code has flags -/
  flagsOn : FlagsOK st.long.code st.jets.flags
  /-- a bell with a ring has code -/
  coleIn : ∀ b g, Treap.get st.jets.cole b = some g → ∃ e, Treap.get st.long.code b = some e
  /-- a bell with code has a formula that is a cell -/
  codeCell : CodeCell st.long.code
  /-- a formula with an entry in the memo is a cell -/
  memoCell : MemoCells st.long.memo

/-- **The empty state has `OkX`.** -/
theorem okX_emptyN (hot : H) : OkX (M := M) (emptyN hot) where
  new := rfl
  flagsIn := fun b p h => by simp [emptyN, Treap.get_empty] at h
  flagsOn := fun b e h => by simp [emptyN, Treap.get_empty] at h
  coleIn := fun b g h => by simp [emptyN, Treap.get_empty] at h
  codeCell := codeCell_empty
  memoCell := memoCells_empty

/-- **The scan writes flags and rings at bells of the new code only.** -/
theorem scanX_keysIn {R : Type} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {X : RegsX R} {root : Ident} {L : LongB M} {j : JX M R}
    {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (h : scanX env jet fold frozen n bf X root L j hot = some r)
    (hf : ∀ b p, Treap.get j.flags b = some p → ∃ e, Treap.get L.code b = some e)
    (hc : ∀ b g, Treap.get j.cole b = some g → ∃ e, Treap.get L.code b = some e) :
    (∀ b p, Treap.get r.2.2.1.flags b = some p → ∃ e, Treap.get r.2.1.code b = some e) ∧
      (∀ b g, Treap.get r.2.2.1.cole b = some g → ∃ e, Treap.get r.2.1.code b = some e) := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  dsimp only at h1 h2 h4 ⊢
  have hold := skaPokeB_old hk
  have hnc : ∀ b e, Treap.get (newCodeOf L.code L'.code) b = some e → Treap.get L'.code b = some e := by
    intro b e he
    rw [get_newCodeOf] at he
    split at he
    · cases he
    · exact he
  refine ⟨fun b p hb => ?_, fun b g hb => ?_⟩
  · by_cases hm : ∃ sl ∈ sccs.map rapKeys, b ∈ sl
    · obtain ⟨sl, hsl, hbs⟩ := hm
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hsl
      rcases newSccs_ret (newCodeOf L.code L'.code) with ⟨-, hs⟩ | ⟨Lt, hspec, hs⟩
      · rw [hs] at h1
        cases h1
        cases hS
      · rw [hs] at h1
        cases h1
        obtain ⟨S0, hS0, rfl⟩ := List.mem_map.mp hS
        have hb0 : b ∈ S0 := (mem_rap_silt S0 b).mp hbs
        have hflat : b ∈ Lt.flatten := List.mem_flatten.mpr ⟨S0, List.mem_reverse.mp hS0, hb0⟩
        have hcnt := hspec.2.1 b
        have hv : b ∈ tjVerts (newGraph (newCodeOf L.code L'.code)) := by
          refine Classical.byContradiction fun hn => ?_
          rw [if_neg hn] at hcnt
          exact (Nat.ne_of_gt (List.count_pos_iff.mpr hflat)) hcnt
        obtain ⟨e', he'⟩ := newGraph_vert hv
        exact ⟨e', hnc b e' he'⟩
    · have hloop : sccLoop (realOf L'.code) (fun c => Treap.get j.flags c) (sccs.map rapKeys) =
          some (fun c => Treap.get fl c) := by
        rw [← get_sccLoopT, h2]
        rfl
      have e : Treap.get fl b = Treap.get j.flags b :=
        sccLoop_frame _ b _ _ _ (fun s hs hbs => hm ⟨s, hs, hbs⟩) hloop
      rw [e] at hb
      obtain ⟨e0, he0⟩ := hf b p hb
      exact ⟨e0, hold b e0 he0⟩
  · by_cases hm : ∃ q ∈ newSeeks L.code L'.code, q.1 = b
    · obtain ⟨q, hq, rfl⟩ := hm
      unfold newSeeks at hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      have hg := (Treap.mem_rap (newCodeOf L.code L'.code) q'.1 q'.2).mp hq'
      exact ⟨q'.2, hnc _ _ hg⟩
    · have e := coleUpdate_frame _ _ _ b _ _ _ (fun q hq e' => hm ⟨q, hq, e'⟩) h4
      rw [e] at hb
      obtain ⟨e0, he0⟩ := hc b g hb
      exact ⟨e0, hold b e0 he0⟩

/-- **The compile step writes the cache only.** -/
theorem compileStepF_frame {Map : Type → Type} [HoonMap Map] {J CR : Type} (A : Arms M Map J H CR)
    (opt : Straight Map → Option (Straight Map)) (st : CSt M Map J H CR) (b : Bell) (mono : Bool)
    {p : Straight Map × CSt M Map J H CR} (h : compileStepF A opt st b mono = some p) :
    p.2.long = st.long ∧ p.2.jets = st.jets := by
  unfold compileStepF at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨rfl, rfl⟩

/-- **`%fast` keeps the three clauses of `OkX` on the jets state**: with reset `call.cole` is rebuilt on the bells
of `code`, without reset it is kept; the flags are kept; the stored registrations are fresh. -/
theorem fastPokeN_keysIn {st : StX M H} {reset : Bool} {p : Noun}
    {q : JX M Total.Regs × PokeM.Cache M TM (CRX M)} (h : fastPokeN st reset p = some q)
    (hc : ∀ b g, Treap.get st.jets.cole b = some g → ∃ e, Treap.get st.long.code b = some e) :
    q.1.reg.new = A 0 ∧ q.1.flags = st.jets.flags ∧
      (∀ b g, Treap.get q.1.cole b = some g → ∃ e, Treap.get st.long.code b = some e) := by
  unfold fastPokeN at h
  obtain ⟨reg, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases reset with
  | true =>
    simp only [if_true] at h
    obtain ⟨cole, hcu, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨rfl, rfl, fun b g hb => ?_⟩
    dsimp only at hb
    by_cases hm : ∃ x ∈ allSeeks st.long.code, x.1 = b
    · obtain ⟨x, hx, rfl⟩ := hm
      unfold allSeeks at hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      exact ⟨x'.2, (Treap.mem_rap st.long.code x'.1 x'.2).mp hx'⟩
    · have e := coleUpdate_frame _ _ _ b _ _ _ (fun x hx e' => hm ⟨x, hx, e'⟩) hcu
      rw [e, Treap.get_empty] at hb
      cases hb
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, hc⟩

/-- **The three issued pokes of the instance keep `OkX`**, at any `+optimize`, where the invariant gives
`FlagsOK` (a bell with code has flags). -/
theorem okKeptX (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) {Inv : StX M H → Prop}
    (hfl : ∀ st, Inv st → FlagsOK st.long.code st.jets.flags) :
    OkKept (pokeSF (armsI A0 env fold frozen) opt) Inv (OkX (M := M) (H := H)) where
  dire := fun st b m p st' hk hI hp => by
    simp only [pokeSF] at hp
    obtain ⟨p0, hp0, hp1⟩ := Option.map_eq_some_iff.mp hp
    cases hp1
    obtain ⟨e1, e2⟩ := compileStepF_frame _ _ _ _ _ hp0
    exact ⟨by rw [e2]; exact hk.new,
      fun b p hb => by rw [e2] at hb; rw [e1]; exact hk.flagsIn b p hb, hfl _ hI,
      fun b g hb => by rw [e2] at hb; rw [e1]; exact hk.coleIn b g hb,
      by rw [e1]; exact hk.codeCell, by rw [e1]; exact hk.memoCell⟩
  full := fun st s f p st' hk hI hp => by
    simp only [pokeSF] at hp
    obtain ⟨r, hsk, hp⟩ := Option.bind_eq_some_iff.mp hp
    have hsk' : scanX env (jetX XN) fold frozen (anaFuel env (regX XN) s f st.long st.jets) bakeFuel XN
        (Sock.mk Cape.yes s, f) st.long st.jets st.hot = some r :=
      scanArmX_some (show scanArmX env (jetX XN) fold frozen (anaFuel env (regX XN)) bakeFuel XN s f st.long st.jets
        st.hot = some r from hsk)
    obtain ⟨hf', hc'⟩ := scanX_keysIn hsk' hk.flagsIn hk.coleIn
    obtain ⟨hmc', hcc'⟩ := scanArmX_codeCell hk.memoCell hk.codeCell
      (show scanArmX env (jetX XN) fold frozen (anaFuel env (regX XN)) bakeFuel XN s f st.long st.jets
        st.hot = some r from hsk)
    have hn' := scanX_stored_new hsk'
    have hfl' := hfl _ hI
    split at hp
    · cases hp
      exact ⟨hn', hf', hfl', hc', hcc', hmc'⟩
    · obtain ⟨p0, hp0, hp1⟩ := Option.map_eq_some_iff.mp hp
      cases hp1
      obtain ⟨e1, e2⟩ := compileStepF_frame _ _ _ _ _ hp0
      dsimp only at e1 e2
      exact ⟨by rw [e2]; exact hn',
        fun b p hb => by rw [e2] at hb; rw [e1]; exact hf' b p hb, hfl',
        fun b g hb => by rw [e2] at hb; rw [e1]; exact hc' b g hb,
        by rw [e1]; exact hcc', by rw [e1]; exact hmc'⟩
  fast := fun st r q p st' hk hI hp => by
    simp only [pokeSF] at hp
    obtain ⟨x, hx, hp1⟩ := Option.map_eq_some_iff.mp hp
    cases hp1
    have hx' : fastPokeN st r q = some x := hx
    obtain ⟨hn', hf', hc'⟩ := fastPokeN_keysIn hx' hk.coleIn
    have hfl' := hfl _ hI
    refine ⟨hn', fun b p hb => ?_, hfl', hc', hk.codeCell, hk.memoCell⟩
    have hb' : Treap.get x.1.flags b = some p := hb
    rw [hf'] at hb'
    exact hk.flagsIn b p hb'

end Frame
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Frame.scanX_keysIn
#print axioms Formalization.SkaModel.Frame.fastPokeN_keysIn
#print axioms Formalization.SkaModel.Frame.okKeptX
#print axioms Formalization.SkaModel.Frame.okX_emptyN
