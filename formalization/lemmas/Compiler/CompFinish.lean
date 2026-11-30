import lemmas.Compiler.CompBakeNeed

/-!
# The gate `finish` of `+compile-scc-in`

The gate `finish` (`%compile-scc-finish`, axis `0x2ab2dffd6fbffffffffe` of
`K`, inside `member` of `+compile-scc-in`, `fin_at`) is built on the subject
of `member` after its final pass, `[finBody [pessimized CTX]]`.  Its
`?:  done` branch (`done` at axis `2046`) edits `gen` (axis `254`) three times
and calls `+to-straight`:

1. `+coerce-lazy` of the door `comp` (axis `1022`) with `gen`, on
   `[ned-final o laz cape.less.b]` (axes `1014`, `4062`, `506`, `65520`);
2. `+soft-done` (door battery axis `54644`);
3. `+add-ops` at `o` of `(turn imm.bak |=([r v] [%imm v r]))` (`imm.bak` at
   `4061`);
4. `res = [%next [[ned.bak ~] ~ ~] ~ o]` (`ned.bak` at `4060`), then on
   `pessimized = ~` `+to-straight` of `res` (door arm `6892`), otherwise
   `+coerce-soft` first.

`CTX` is the subject of `member` at the definition of `finish`: here it is
`finCtx`, explicit on the path to `gen` and to the tuple `res` of the
final pass (`[need-new laz ned-final bak o sur]`, axis `30` of `CTX`), with
the rest `REST` (axis `63`) read only at `6` (the door `comp`), `14`
(`done`), `496` (`cape.less.b`) and `0x3ffffff` (`layer2`).

`fin_gate`: on `pessimized = ~`, `done`, a fork-free `laz`, `soft` empty,
`cond` empty, nothing baked (`bak = [ned-final ~]`) and the registers of
`ned-final` a run, the gate returns the noun of `finTail`, the part of the
model's final pass `finishLF` after `+need-ord-alloc-regs`
(`finishLF_tail`).  `fin_gate_finishLF` states it against `finishLF` itself,
given the run and the shape that the final pass computed before `finish`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The nouns -/

/-- The body of the gate `finish`. -/
def finBody : Noun :=
  (C (A 6) (C (C (A 0) (A 2046)) (C (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 5628) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2038)) (C (C (A 0) (A 8158)) (C (C (A 0) (A 1018)) (C (A 0) (A 0x1fff0)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 0x15574) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 0x2aee) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8158)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 0xbef7e) (C (A 0) (A 0x1ffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8157)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (C (A 1) (A 0x6d6d69)) (C (C (A 0) (A 13)) (C (A 0) (A 12))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (C (A 1) (A 0x7478656e)) (C (C (C (C (A 0) (A 4060)) (C (A 1) (A 0))) (C (A 1) (C (A 0) (A 0)))) (C (C (A 1) (A 0)) (C (A 0) (A 4062))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 0x2aec) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 766) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 4094)) (C (A 9) (C (A 0x2aec) (C (A 10) (C (C (A 6) (C (A 0) (A 2046))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2))))))))))))))))))))))))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 252)) (C (A 0) (A 13))))) (C (A 1) (C (A 0) (A 0)))))))

def finHint : Noun :=
  (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6873696e69662d6363732d656c69706d6f63) (C (C (A 0) (A 0x3fffffff)) (A 0))))) (C (A 0) (A 1))))

/-- The formula that builds `finish` in `member`. -/
def finArm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) finBody) (C (A 0) (A 1))))) finHint)

/-- The formula builds the gate on any subject. -/
theorem fin_arm (d : Noun) : nock d finArm = some (C finBody (C (A 0) d)) := by
  unfold finArm finHint; generalize finBody = B; simp [nock_exec]

/-- The subject of `member` at the definition of `finish`: explicit on the
path to `gen` (axis `62`) and to the tuple of the final pass (axis `30`). -/
def finCtx (c2 c6 c14 NEWN LAZ NEDF NEDB IMM : Noun) (o : Nat) (SUR G REST : Noun) : Noun :=
  C c2 (C c6 (C c14 (C (C NEWN (C LAZ (C NEDF (C (C NEDB IMM) (C (A o) SUR))))) (C G REST))))

/-! ## The model -/

/-- The part of `finishLF` after `+need-ord-alloc-regs`: the bake,
`+coerce-lazy`, the baked immediates at `o`, `+to-straight`. -/
noncomputable def finTail (nedF : Need) (less : Cape) (o : Nat) (laz : Lazy CSet)
    (bake : Need → Need × List (Nat × Noun)) (g2 : Gen (TreapMap mugF)) : Option (Straight (TreapMap mugF)) :=
  let bak := bake nedF
  (coerceLazyL nedF less o laz g2).bind fun (_, g3) =>
    (addOps o (bak.2.map fun (r, v) => Pole.imm v r) g3).bind fun (_, g4) =>
      toStraightF g4.cond g4.blocks bak.1 o

/-- `soft` empty leaves every block out of `soft`. -/
theorem fin_softOut (x : GenRest) (hs : x.soft = A 0) (o : Nat) : x.SoftOut o := by
  unfold GenRest.SoftOut; rw [hs]; rfl

/-! ## The gate -/

/-- `+turn` of `~` is `~`. -/
theorem fin_turn_nil (bp bs bc : Noun) :
    nock (C turn.battery (C (C (A 0) (C bp (C bs bc))) layer2)) turn.battery = some (A 0) := by
  have h := turn_gate layer2 homoIn_layer2 bp bs bc id [] (by intro x hx; cases hx)
  simpa [listN, appendN] using h

/-! ## Against `finishLF` -/
