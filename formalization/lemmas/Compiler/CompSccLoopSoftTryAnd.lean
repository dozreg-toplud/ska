import lemmas.Compiler.CompSccLoopSoftTryLat
import lemmas.Compiler.CompSccLoopSoftTryCons
import lemmas.Compiler.CompSccLoopSoftTryFree
import lemmas.Compiler.CompSccLoopSoftTryLast
import lemmas.Compiler.CompSccLoopSoftTryFlagLink
import lemmas.Compiler.CompSccLoopSoftTryMean

/-! # The try path of `+soft-emit`, composed (README Gaps 21.22)

The pushes of `seTryPath` (`tp0`, `CompSccLoopSoftTryCut.lean`) composed: `tl_lat`, `tl_flag`,
`tl_tom` (`CompSccLoopSoftTryLat.lean`), `tc_push` (`+soft-cons`), `tz_mean`, `tz_pes`, `tz_fail`
(`CompSccLoopSoftTryPes.lean`), `tf_def`, `tf_test` (`+soft-free`), `tw_last` (the tries last); at a
`%mean` (kind 2) the branch after `+soft-cons` is `tm_mean` (`CompSccLoopSoftTryMean.lean`).

* `taTail fuel`: the tail of `softEmit` after `?~ tries` (`softEmit` has `fuel g = softFuel g.blocks`,
  `ta_tail_eq`), the fuel of `+soft-free` a function of the state;
* `TaFlag`: the `|` side of `+soft-free` (`tpYNN0`, `+:(flag(gen gen) fail)`) is `softFlag`;
  **`ta_flag`** proves it (the battery of `flag` by `ty_flag`, `CompSccLoopSoftTryFlagLink.lean`);
* **`ta_and`**: the pill on `tp0` is `taTail fuel` (a `%tail` / `%call`, its ring any: `RinOk`, or a
  `%mean`, kind 2), for
  every fuel above the potential of the walk
  (`softPot`; `softFuel` is, `softPot_start`): where the model's `+soft-free` is `none` the pill's test
  crashes too (`tf_test`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- **The tail of `softEmit`** after `?~ tries` (line 5363), the fuel of `+soft-free` given by
`fuel` at the state where it runs. -/
def taTail (fuel : Gen (TreapMap mugF) → Nat) (o : Nat) (s : SoftCall) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (hed : Blob) (ht : Jmp) : CM (TreapMap mugF) Unit := do
  let tries := softTriesP tops
  let (_, lt) ← hopOf s.last
  let tom := (tops.map fun t => (t.1, t.2.1)).reverse
  let (kon, rub) ← softConsM tom s.ned 1 s.b.less
  if s.kin = 2 then softEmitMean s.aux s.out s.plain (fun fail => softFlag s ops tries ht lt fail) kon rub else do
  let pes ← softPesM s rub
  let fail ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
  let dfn := softDefs tries
  let g ← get
  match softFreeF g.blocks s.last dfn (fuel g) [o] [] with
  | none => crashM
  | some false => do
    let _ ← softFlag s ops tries ht lt fail
    pure ()
  | some true => do
    let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) lt.there
    emir s.head ⟨[], ops, hed.fin⟩
    emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩

/-- **`softEmit` through `taTail`** with the fuel `softFuel` of the blocks. -/
theorem ta_tail_eq (o : Nat) (s : SoftCall) :
    (softEmit o s : CM (TreapMap mugF) Unit) =
      (if s.req = [] then pure () else do
      let (opsC, topsC) ← softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], [])
      let ops := opsC ++ softMoves topsC
      let tries := softTriesP topsC
      let (hed, ht) ← hopOf s.head
      if tries = [] then emir s.head ⟨[], ops, hed.fin⟩ else
      taTail (fun g => softFuel g.blocks) o s ops topsC hed ht) := by
  rfl

/-- `hopOf` keeps the state, and its block ends in the jump. -/
theorem ta_hopOf {o : Nat} {g g' : Gen (TreapMap mugF)} {b : Blob} {t : Jmp}
    (h : hopOf o g = some ((b, t), g')) : g = g' ∧ b.fin = Termin.hop t := by
  unfold hopOf at h
  cases e : HoonMap.get g.blocks o with
  | none => simp [e] at h
  | some b0 =>
    simp only [e, Option.bind_some] at h
    by_cases h1 : b0.par = [] ∧ b0.body = []
    · simp only [h1, and_self, if_true] at h
      cases hf : b0.fin with
      | hop t0 =>
        rw [hf] at h
        by_cases h2 : t0.args = []
        · simp only [h2, if_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨rfl, hf⟩
        · simp [h2] at h
      | _ => rw [hf] at h; simp at h
    · simp [h1] at h

/-- **The `|` side of `+soft-free`** (`ta_flag` proves it): `+:(flag(gen gen) fail)` (`tpYNN0`) on
the subject after `def`, with the gate `flag` pushed on `[lat tpS0]` at any earlier `gen`, is
`softFlag`. -/
def TaFlag (ctx : Noun) (x : GenRest) (o : Nat) (s : SoftCall) (hed lat : Blob) (ht lt : Jmp)
    (ops : List Pole) (tries : List (Nat × Nat × Need)) (CUT AXS : Noun) : Prop :=
  hed.fin = Termin.hop ht → lat.fin = Termin.hop lt →
  ∀ (DEF : Noun) (FAIL PES : Nat) (kon : List Pole) (rub : Nat) (TOM : Noun) (g0 g : Gen (TreapMap mugF)),
    SawRel DEF (softDefs tries) →
    nock (twSub DEF FAIL PES kon rub TOM
        (tpFlagN (C lat.toNoun (tpS0 hed.toNoun (listNoun seTopN tries) (listNoun Pole.toNoun ops) CUT AXS
          o s g0 x ctx)))
        lat.toNoun hed.toNoun (listNoun seTopN tries) (listNoun Pole.toNoun ops) CUT AXS o s g x ctx) tpYNN0
      = (softFlag s ops tries ht lt FAIL g).map fun q => genNoun q.2 x

/-- **`ta_flag`**: the `|` side of `+soft-free` is `softFlag`: the edit of `gen` into the gate `flag`,
the slam on `fail` (the battery by `ty_flag`), then `+:`. -/
theorem ta_flag {ctx : Noun} (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) (x : GenRest) (o : Nat)
    (s : SoftCall) (hed lat : Blob) (ht lt : Jmp) (ops : List Pole) (tries : List (Nat × Nat × Need))
    (CUT AXS : Noun) : TaFlag ctx x o s hed lat ht lt ops tries CUT AXS := by
  intro hhf hlf DEF FAIL PES kon rub TOM g0 g hD
  have hF := ty_flag hc h7 x tpYH0Bat FAIL hed lat ht lt hhf hlf ops tries CUT AXS o s g
  rw [show tyF0 = tpYH0Bat from rfl] at hF
  conv => lhs; arg 2; unfold tpYNN0 tpYNNH0 tpYNN1
  simp only [twSub, tzS, tpKR, tpFlagN, tpS0, seS0, compCore, tyFS] at hF ⊢
  generalize comp.door = Dr at hF ⊢
  generalize tpYH0Bat = FB at hF ⊢
  cases e : softFlag (Map := TreapMap mugF) s ops tries ht lt FAIL g with
  | none => rw [e] at hF; simp [nock_exec, hF]
  | some q => rw [e] at hF; simp [nock_exec, hF]

/-- **The try path of `+soft-emit`** (`seTryPath`, `tp0`): on the subject `tpS0` with `hed` the head
block of the bond, `tries` the `softTriesP` of `tops`, `ops` and `cut`, the pill gives the `gen` of
`taTail fuel`, for a fuel above the potential of the walk of `+soft-free` (`hfu`; `softFuel` by
`softPot_start`). -/
theorem ta_and {ctx : Noun} (hc : CompIn ctx) (hl : slot? 255 ctx = some lib)
    (h15 : slot? 15 ctx = some compTypes) (h7 : slot? 7 ctx = some compK) (x : GenRest) (fuel : Gen (TreapMap mugF) → Nat) (o : Nat)
    (s : SoftCall) (hkr : ((s.kin = 0 ∨ s.kin = 1) ∧ RinOk s.rin) ∨ s.kin = 2) (hed : Blob) (ht : Jmp)
    (ops cops : List Pole) (tops : List (Nat × Nat × Need)) (AXS : Noun) (g : Gen (TreapMap mugF))
    (hfu : ∀ g : Gen (TreapMap mugF), softPot g.blocks [o] [] < fuel g)
    (hhf : hed.fin = Termin.hop ht) :
    nock (tpS0 hed.toNoun (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops))
        AXS o s g x ctx) tp0
      = (taTail fuel o s ops tops hed ht g).map fun p => genNoun p.2 x := by
  obtain ⟨TOM, hT, htom⟩ := tl_tom ctx hc g x o s hed.toNoun (listNoun seTopN (softTriesP tops))
    (listNoun Pole.toNoun ops) AXS cops tops
  rw [tl_lat ctx hc g x o s]
  cases hL : hopOf s.last g with
  | none => simp [taTail, hL, bind, StateT.bind]
  | some p =>
    obtain ⟨⟨lat, lt⟩, g0⟩ := p
    obtain ⟨rfl, hlf⟩ := ta_hopOf hL
    simp only [Option.bind_some]
    rw [tl_flag, htom, tc_push x hc hl hT]
    cases hS : softConsM ((tops.map fun t => (t.1, t.2.1)).reverse) s.ned 1 s.b.less g with
    | none => simp [taTail, hL, hS, bind, StateT.bind]
    | some q =>
      obtain ⟨⟨kon, rub⟩, g1⟩ := q
      simp only [Option.bind_some]
      rcases hkr with ⟨hk, hu⟩ | hk2
      rotate_left
      · have hm := tm_mean hc kon rub TOM (seCutN (cops, tops)) AXS o s x h7 hed lat ht lt hhf hlf ops
          (softTriesP tops) hk2 g g1
        simp only [tzS] at hm
        rw [hm]
        simp [taTail, hk2, hL, hS, bind, StateT.bind]
      have hk2 : ¬ s.kin = 2 := by rcases hk with h | h <;> rw [h] <;> decide
      have hm := tz_mean kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun (listNoun seTopN (softTriesP tops))
        (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g x ctx))) lat.toNoun hed.toNoun
        (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g1 x ctx hk
      simp only [tzS] at hm
      rw [hm]
      have hp := tz_pes hc kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun (listNoun seTopN (softTriesP tops))
        (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g x ctx))) lat.toNoun hed.toNoun
        (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s x hu hk g1
      simp only [tzS] at hp
      rw [hp]
      cases hP : (softPesM s rub g1 : Option (Nat × Gen (TreapMap mugF))) with
      | none => simp [taTail, hk2, hL, hS, hP, bind, StateT.bind]
      | some q2 =>
        obtain ⟨pes, g2⟩ := q2
        simp only [Option.bind_some]
        have hf := tz_fail hc kon rub pes TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun
          (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g x ctx)))
          lat.toNoun hed.toNoun (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops))
          AXS o s g2 x
        simp only [tzS] at hf
        rw [hf]
        cases hE : (emit ⟨[], kon, Termin.hop (jmp0 pes)⟩ g2 : Option (Nat × Gen (TreapMap mugF))) with
        | none => simp [taTail, hk2, hL, hS, hP, hE, bind, StateT.bind]
        | some q3 =>
          obtain ⟨fail, g3⟩ := q3
          simp only [Option.bind_some]
          obtain ⟨DEF, hD, hdef⟩ := tf_def hc fail pes kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun
            (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g x ctx)))
            lat.toNoun hed.toNoun (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g3 x (softTriesP tops)
          simp only [tfS, tzS] at hdef
          rw [hdef]
          have ht' := tf_test hc h15 fail pes kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun
            (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g x ctx)))
            lat.toNoun hed.toNoun (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops))
            AXS o s g3 x hD (fuel g3) (hfu g3)
          simp only [tfS, tzS] at ht'
          rw [ht']
          cases hF : softFreeF g3.blocks s.last (softDefs (softTriesP tops)) (fuel g3) [o] [] with
          | none =>
            simp [taTail, hk2, hL, hS, hP, hE, hF, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
              crashM]
          | some b =>
            simp only [Option.bind_some]
            cases b with
            | true =>
              have hw := tw_last hc x DEF fail pes kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun
                (listNoun seTopN (softTriesP tops)) (listNoun Pole.toNoun ops) (seCutN (cops, tops)) AXS o s g x ctx)))
                (seCutN (cops, tops)) AXS o s hed lat lt hlf ops (softTriesP tops) g3
              simp only [twSub, tzS] at hw
              simp only [if_true]
              rw [hw]
              simp [taTail, hk2, hL, hS, hP, hE, hF, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get]
            | false =>
              have hw := ta_flag hc h7 x o s hed lat ht lt ops (softTriesP tops) (seCutN (cops, tops)) AXS hhf hlf
                DEF fail pes kon rub TOM g g3 hD
              simp only [twSub, tzS] at hw
              simp only [Bool.false_eq_true, if_false]
              rw [hw]
              simp [taTail, hk2, hL, hS, hP, hE, hF, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
                pure, StateT.pure]
              cases (softFlag s ops (softTriesP tops) ht lt fail g3 : Option (Nat × Gen (TreapMap mugF))) <;> rfl

end Compiler
end Formalization
