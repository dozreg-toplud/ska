import lemmas.Glue.SoftContractPess
import lemmas.Ska.CompNaryTop
import lemmas.Ska.CompRingRunEq
import lemmas.Ska.CompDirect
import lemmas.Ska.SccLoopPessCheck

/-!
# PESSCOMP's witnesses: the fall of `+coerce-soft` is a call of the bell at the same fuel (track S4)

* **A model witness** (`[0 6]`, `envR` of `Ska/CompCall.lean`, nothing baked, the bell `bellS` that
  knows nothing of its subject): the plain n-ary finish at the need `[~ [this ~]]` meets the bell
  contract (`plainS_contract`, the class `CallTreeA`), and the pessimized finish at `[~ this]`
  (`finishLFCR .. (some (bellS, [~ this]))`) has the need and the blocks `0` and `2` of
  `not_bellContract_fall` (`#guard`), so it does NOT meet it: on `[0 5]`, which fits `[~ this]` and
  not `[~ [this ~]]`, `+mink` crashes with fuel `1` and the code calls `bellS` by subject on `[0 5]`.
  So the contract of a pessimized finish does not follow from the plain one's (PESSCOMP, as S2
  section 3 states it, is false), whatever the renamings.
* **The real code** (`r4-9` of `Ska/SccLoopPessData.lean`, the pessimized straight that
  `pesOk` checks block for block against the compiler): on a subject of the bell's sock that fits the
  pessimized need and whose part fails the first try (`subR`: every unknown leaf the atom `0`), which
  the plain straight cannot split, the run is exactly the oracle's answer to the bell by subject on
  that subject (`O1` answers that call alone, with a mark; `O0` answers nothing).  `+mink` does not
  return there within `3000` fuel (`r4-9` loops), so the forward half is not refuted on `r4-9`
  itself: it is wherever such a subject makes `+mink` return.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The bell of the witness: nothing known of the subject, the formula `[0 6]`. -/
def bellS : Bell := ⟨Sock.mk Cape.no (A 0), Nock.slot 6⟩

/-- The plain need of `[0 6]` and the pessimized one. -/
def ordS : NeedOrd := NeedOrd.pair NeedOrd.none (NeedOrd.pair NeedOrd.this NeedOrd.none)
def npS : NeedOrd := NeedOrd.pair NeedOrd.none NeedOrd.this

/-- The pessimized finish of `[0 6]` (`finPes` at `some (bellS, npS)`). -/
def pesS : Option (Straight FM) :=
  finishLFCR (S := LS) (Map := FM) envR (Nomm.n0 6) ordS Cape.no (fun ned => (ned, [])) (some (bellS, npS))

/-- The plain finish of `[0 6]` (`finPes` at `none`, no ring: `finishLFC`). -/
def plainS : Option (Straight FM) :=
  finishLFC (S := LS) (Map := FM) envR (Nomm.n0 6) ordS Cape.no (fun ned => (ned, []))

/-- **The plain finish meets the bell contract** (`CallTreeA.n0`). -/
theorem plainS_contract {lib : Lib} {N : Needs} {c : Straight FM} (h : plainS = some c) :
    BellContract lib N bellS false c :=
  finishLFC_bellContractCallTreeA (CallTreeA.n0 6) (cape := Cape.no) (data := A 0) rfl
    (show CapeNorm Cape.no from trivial) (fun _ => rfl) h N

/-- **The pessimized finish does not**, given its shape (the `#guard`s below). -/
theorem pesS_not_contract {lib : Lib} {N : Needs} {c : Straight FM} (hn : c.need = npS)
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h2 : HoonMap.get c.blocks 2 = some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp bellS 4⟩) :
    ¬ BellContract lib N bellS false c :=
  Glue.not_bellContract_fall rfl rfl hn h0 h2

-- the plain finish answers at the plain need; the pessimized one at `[~ this]`, with the fall
#guard plainS.map (·.need) == some ordS
#guard pesS.map (fun c => c.need == npS &&
  HoonMap.get c.blocks 0 == some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩ &&
  HoonMap.get c.blocks 2 == some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp bellS 4⟩) == some true
-- the subject `[0 5]`: the plain need cannot split it, `+mink` crashes with fuel `1`
#guard plainS.map (fun c => (SkaModel.split c.need (C (A 0) (A 5))).isNone) == some true
#guard minkF libRow (A 0) 1 [] (C (A 0) (A 5)) bellS.fol == some (Tone.two [])

#check @plainS_contract
#check @pesS_not_contract

end Comp

namespace SccLoop.PessCheck

open Nock Comp RealData RealCheck

/-- A noun of the need's shape, every leaf `fill`. -/
def fromNeed (fill : Noun) : NeedOrd → Noun
  | NeedOrd.pair p q => C (fromNeed fill p) (fromNeed fill q)
  | NeedOrd.both p q => C (fromNeed fill p) (fromNeed fill q)
  | _ => fill

def hedO : NeedOrd → NeedOrd
  | NeedOrd.pair p _ => p
  | NeedOrd.both p _ => p
  | _ => NeedOrd.none

def telO : NeedOrd → NeedOrd
  | NeedOrd.pair _ q => q
  | NeedOrd.both _ q => q
  | _ => NeedOrd.none

/-- A subject of the sock `[cape data]`: the data where the cape knows, else `fromNeed fill` of the
need there. -/
def mkSub (fill : Noun) : Cape → Noun → NeedOrd → Noun
  | Cape.yes, d, _ => d
  | Cape.cell h t, Noun.cell dh dt, np => C (mkSub fill h dh (hedO np)) (mkSub fill t dt (telO np))
  | Cape.cell _ _, d, _ => d
  | Cape.no, _, np => fromNeed fill np

/-- `FitsCape` as a test. -/
def fitsB : Cape → Noun → Noun → Bool
  | Cape.yes, d, n => n == d
  | Cape.no, _, _ => true
  | Cape.cell h t, d, n => (h.isNo && t.isNo) ||
      match d, n with
      | Noun.cell dh dt, Noun.cell nh nt => fitsB h dh nh && fitsB t dt nt
      | _, _ => false

/-- On the pessimized compile `p` (S4: `r4-9`; S6: `u4-8`, `u5-41` in `Glue/SoftContractFallsCheck.lean`),
the subject `mkSub fill` of the bell's sock along the pessimized need: it fits the sock, the plain
straight cannot split it, and the pessimized straight's run is the oracle's answer to the bell by
subject on it (a mark under `O1`, nothing under `O0`).  `opt` is applied to the pessimized
straight first (S6: the optimizer; default none). -/
def fallOf (p : PessData.PessRec) (fill : Noun)
    (opt : Straight (Compiler.TreapMap Hoon.mugF) → Option (Straight (Compiler.TreapMap Hoon.mugF)) := some) : Bool :=
  match decode p.d, bellOf (nounOfStr p.c.bell), ordOf (nounOfStr p.c.np) with
  | some d, some b, some np =>
    match (finT p.d d (some (b, np))).bind opt, finT p.d d none with
    | some c, some c0 =>
      let s := mkSub fill d.cape d.data np
      let O1 : Oracle Unit := ⟨fun st b' m vals _ _ =>
        if b' == b && m && vals == [s] then some (Tone.zero (A 4242), st) else none, fun _ _ _ _ => none⟩
      let O0 : Oracle Unit := ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none⟩
      fitsB d.cape d.data s && (SkaModel.split c0.need s).isNone &&
        match SkaModel.split c.need s with
        | some args =>
          (execEntry libRow O1 () c args [] (A 0)).map Prod.fst == some (Tone.zero (A 4242)) &&
            (execEntry libRow O0 () c args [] (A 0)).isNone
        | none => false
    | _, _ => false
  | _, _, _ => false

#guard fallOf PessData.p0 (A 0)

end SccLoop.PessCheck
end SkaModel
end Formalization
