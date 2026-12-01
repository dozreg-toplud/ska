import lemmas.Compiler.PokeLinkTailEnd
import lemmas.Compiler.RegisterFastOK
import lemmas.Ska.RegsKeep

/-!
# `AnaRegsGood` reduced to one fact of the pill's `+register-fast` (track P, README Gaps 23)

`AnaRegsGood env` (`Compiler/PokeLinkTailEnd.lean`): the analysis of a poke keeps `RegsOK` and
`NewOK` of the registrations.  The analysis writes its registrations in one place, the `%fast`
hint of `+fol-loop` (track F's `allRG`, `Ska/RegsKeep.lean`), so it is a fact of
`+register-fast`:

* `juGasF_some`, `newOK_cons`: `new-cores` answers on a list of `[p s *]`;
* `registerTemplateP_newOK`: `+register-template` keeps `NewOK` (it pushes `[pax tem clue]`);
* **`regFast_keeps_new`**: so does every return of `+register-fast` (track F's abstract run
  `registerFast_out`, with this summary of `+register-template`);
* **`anaRegsGood_of_fast`**: `AnaRegsGood env` from `RegFastKeep RegsOK`, for every `env` whose
  `registerFast` is the pill's decoded run.

What is left is `RegFastKeep RegsOK`: every return of the pill's `+register-fast` from `RegsOK`
registrations has `RegsOK` registrations.  Track F proved it for `RegsGood` (`regFast_keeps`);
the difference is the path keys of `core` and the paths in `root` and `batt`, which the
abstract run does not see: the key is `[label i.past]` with `i.past` out of `tap:in` of
`uni:in` of two `get:ju` (lines 1178 to 1199).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana FrameCall FinMap

/-- `+gas:ju` answers on a jug of sets. -/
theorem juGasF_some : ∀ (ps : List (Noun × Noun)) {a : Noun}, JugSets a → ∃ out, juGasF mugF a ps = some out
  | [], a, _ => ⟨a, rfl⟩
  | (b, c) :: rest, a, h => by
    obtain ⟨a', ha'⟩ := juPutF_sets_some (b := b) (c := c) h
    obtain ⟨out, ho⟩ := juGasF_some rest (jugSets_put h ha')
    exact ⟨out, by simp only [juGasF, ha', ho]⟩

/-- `new` with one more `[p s clue]` keeps `NewOK`, whatever the four maps are. -/
theorem newOK_cons {ro co ba ar nw ro' co' ba' ar' p s cl : Noun} (h : NewOK (C ro (C co (C ba (C ar nw))))) :
    NewOK (C ro' (C co' (C ba' (C ar' (C (C p (C s cl)) nw))))) := by
  obtain ⟨_, _, _, _, nw', e, nco, hn⟩ := h
  simp only [Noun.cell.injEq] at e
  obtain ⟨-, -, -, -, rfl⟩ := e
  unfold newCoresO at hn
  obtain ⟨l, hl, hn⟩ := Option.bind_eq_some_iff.1 hn
  obtain ⟨ps, hps, -⟩ := Option.bind_eq_some_iff.1 hn
  obtain ⟨out, ho⟩ := juGasF_some ((p, s) :: ps) jugSets_nil
  refine ⟨_, _, _, _, _, rfl, out, ?_⟩
  simp only [newCoresO, nounList?, hl, Option.map_some, Option.bind_some, List.mapM_cons, turnPairO, hps]
  exact ho

/-- `NewOK` reads `new` only. -/
theorem newOK_maps {ro co ba ar nw ro' co' ba' ar' : Noun} (h : NewOK (C ro (C co (C ba (C ar nw))))) :
    NewOK (C ro' (C co' (C ba' (C ar' nw)))) := by
  obtain ⟨_, _, _, _, nw', e, nco, hn⟩ := h
  simp only [Noun.cell.injEq] at e
  obtain ⟨-, -, -, -, rfl⟩ := e
  exact ⟨_, _, _, _, _, rfl, nco, hn⟩

/-- **`+register-template` keeps `NewOK`**: it returns the registrations, or pushes
`[pax tem clue]` onto `new`. -/
theorem registerTemplateP_newOK {pax tem clue ro co ba ar nw out : Noun} (hS : JugSets co)
    (hn : NewOK (C ro (C co (C ba (C ar nw))))) (h : registerTemplateP pax tem clue (C ro (C co (C ba (C ar nw)))) = some out) :
    NewOK out := by
  rw [registerTemplateP_bat] at h
  rcases rtBat_out _ _ _ _ _ _ _ _ _ _ hS h with rfl | ⟨t, co', bt, ix, -, -, -, ht⟩
  · exact hn
  · rcases rtTail_out (r1 := ro) (co := co') (r3 := ba) (ar := ix) (nw := C (C pax (C t clue)) nw) _
      (by simp [nock_exec]) ht with ⟨r1', -, rfl, -⟩ | ⟨r3', -, rfl⟩
    · exact newOK_cons hn
    · exact newOK_cons hn

/-- The assumed entry of F's abstract run holds for `NewOK`. -/
theorem rfRt_holds_new {h f : Sock} {r : Noun} (hr : RegsGood r) (hn : NewOK r) :
    SummHolds (fun _ n => NewOK n) (C register_fast.battery (C (C h.toNoun (C f.toNoun r)) ana)) rfRtSumm := by
  intro s g x hs hg hev
  simp only [rfRtSumm, rfRtPre, rfReg, Frame.Ab.Gam, slotAtPath, Option.some.injEq] at hs hg
  obtain ⟨b0, t0, rfl, rfl, sm, an, rfl, ⟨pa, rest, rfl, -, tm, rest2, rfl, -, cl, rg, rfl, -, hrg⟩, han⟩ := hs
  subst hg hrg han
  refine ⟨.pr 0, List.mem_singleton_self _, ?_⟩
  have e := nock_eq_some_iff.2 hev
  rw [rfRtBat_eq, ← registerTemplateP_bat] at e
  obtain ⟨root, co, batt, ar, nw, rfl, -, hS, -⟩ := hr
  exact registerTemplateP_newOK hS hn e

/-- **Every return of `+register-fast` keeps `NewOK`**, from registrations in `RegsGood`. -/
theorem regFast_keeps_new {h f : Sock} {r r' : Noun} {b : Bool} (hr : RegsGood r) (hn : NewOK r)
    (e : regFastRun h f r = some (C (flag b) r')) : NewOK r' := by
  obtain ⟨b', hx⟩ := registerFast_out (rfRt_holds_new hr hn) e
  rcases hx with e' | ⟨y, e', hy⟩
  · simp only [Noun.cell.injEq] at e'
    rw [e'.2]; exact hn
  · simp only [Noun.cell.injEq] at e'
    rw [e'.2]; exact hy

/-- **`AnaRegsGood` from the one fact `RegFastKeep RegsOK` of the pill's `+register-fast`**,
for every `env` whose `registerFast` is the pill's decoded run: the analysis writes its
registrations at the `%fast` hint only (`allRG`). -/
theorem anaRegsGood_of_fast (env : Env Noun) (he : env.registerFast = registerFastP) (hK : RegFastKeep RegsOK) :
    AnaRegsGood env := by
  have hF : FastKeep env (fun r => RegsOK r ∧ NewOK r) := by
    intro h f r p hr e
    rw [he] at e
    have e' := registerFastP_some e
    exact ⟨hK h f r p.1 p.2 hr.1 e', regFast_keeps_new (regsGood_of_ok hr.1) hr.2 e'⟩
  intro n root memo reg r hok hnew hsp
  unfold Ana.skaPoke at hsp
  obtain ⟨gr, hgr, hsp⟩ := Option.bind_eq_some_iff.1 hsp
  obtain ⟨pruned, -, hsp⟩ := Option.bind_eq_some_iff.1 hsp
  obtain ⟨rd, -, rfl⟩ := Option.map_eq_some_iff.1 hsp
  unfold Ana.skaCallgraph at hgr
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hgr
  exact (allRG (M := FinMap) env memo hF n).2.2.1 root (SkaState.init reg) ⟨hok, hnew⟩ a ha

end Compiler
end Formalization
