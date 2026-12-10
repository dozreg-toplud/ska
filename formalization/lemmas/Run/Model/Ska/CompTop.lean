import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompTop.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A crash in the monad. -/
def crashM {α : Type} : CM Map α := fun _ => Option.none

def needOrdAllocRegs : NeedOrd → CM Map Need
  | NeedOrd.none => pure Need.none
  | NeedOrd.this => do let r ← re; pure (Need.this r)
  | NeedOrd.pair p q => do
      let h ← needOrdAllocRegs p
      let t ← needOrdAllocRegs q
      if h = Need.none ∧ t = Need.none then crashM else pure (Need.pair h t)
  | NeedOrd.both p q => do
      let r ← re
      let h ← needOrdAllocRegs p
      let t ← needOrdAllocRegs q
      if h = Need.none ∧ t = Need.none then crashM else pure (Need.both r h t)

/-- The case `%both` of the loop of `+kern-need`, with the recursive calls
for the head and the tail as `kh` and `kt`: the ops for the tail from a
fresh register, behind a `%tal` if there are any, then the same for the
head behind a `%hed`, then the `%cel` check, then the `%mov` into the
need's register. -/
def kernBoth (r d : Nat) (kh kt : Nat → List Pole → CM Map (List Pole)) (ops : List Pole) :
    CM Map (List Pole) := do
  let rt ← re
  let ops1 ← kt rt ops
  let ops := if ops1 ≠ ops then Pole.tal d rt :: ops1 else ops1
  let rh ← re
  let ops1 ← kh rh ops
  let ops := if ops1 ≠ ops then Pole.hed d rh :: ops1 else ops1
  let ops := Pole.cel d :: ops
  if r = d then crashM else pure (Pole.mov r d :: ops)

/-- The loop of `+kern-need`, with its accumulator `ops`; a pair is a
`%both` on a fresh register. -/
def kernLoop : Nat → Need → List Pole → CM Map (List Pole)
  | _, Need.none, ops => pure ops
  | r, Need.this d, ops => if r = d then crashM else pure (Pole.mov r d :: ops)
  | r, Need.pair p q, ops => do
      let rn ← re
      kernBoth r rn (fun x a => kernLoop x p a) (fun x a => kernLoop x q a) ops
  | r, Need.both d h t, ops => kernBoth r d (fun x a => kernLoop x h a) (fun x a => kernLoop x t a) ops

/-- `+kern-need`: ops that fill the registers of `ned` from the noun in `r`,
checking each cell the need takes apart. -/
def kernNeed (r : Nat) (ned : Need) : CM Map (List Pole) := kernLoop r ned []

/-- The keys of a map, in the order `~(rep by m)` visits them. -/
class HoonMapKeys (Map : Type → Type) [HoonMap Map] where
  keys : {ν : Type} → Map ν → List Nat
  mem_keys {ν : Type} (m : Map ν) (k : Nat) : k ∈ keys m ↔ (HoonMap.get m k).isSome

/-- `+map-regs` on one op. -/
def renPole (ren : Nat → Nat) : Pole → Pole
  | Pole.imm n d => Pole.imm n (ren d)
  | Pole.mov s d => Pole.mov (ren s) (ren d)
  | Pole.inc s d => Pole.inc (ren s) (ren d)
  | Pole.con h t d => Pole.con (ren h) (ren t) (ren d)
  | Pole.hed s d => Pole.hed (ren s) (ren d)
  | Pole.tal s d => Pole.tal (ren s) (ren d)
  | Pole.cel p => Pole.cel (ren p)
  | Pole.lob p => Pole.lob (ren p)
  | Pole.equ l r => Pole.equ (ren l) (ren r)
  | Pole.hsp n f => Pole.hsp n f
  | Pole.hse n f => Pole.hse n f
  | Pole.hdp n p f => Pole.hdp n (ren p) f
  | Pole.hde n p f => Pole.hde n (ren p) f
  | Pole.hmp a v f => Pole.hmp a (v.map ren) f
  | Pole.hme a v f => Pole.hme a (v.map ren) f
  | Pole.hcp n f => Pole.hcp n f
  | Pole.hce n f => Pole.hce n f
  | Pole.spy e p d => Pole.spy (ren e) (ren p) (ren d)
  | Pole.nok u f d => Pole.nok (ren u) (ren f) (ren d)
  | Pole.cal a v d => Pole.cal a (v.map ren) (ren d)
  | Pole.caf a v d n => Pole.caf a (v.map ren) (ren d) n
  | Pole.cam a v d k => Pole.cam a (v.map ren) (ren d) k
  | Pole.csl a s d => Pole.csl a (ren s) (ren d)
  | Pole.csf a s d n => Pole.csf a (ren s) (ren d) n
  | Pole.csm a s d k => Pole.csm a (ren s) (ren d) k

/-- The renaming of a jump's arguments. -/
def renJmp (ren : Nat → Nat) (j : Jmp) : Jmp := ⟨j.args.map (Option.map ren), j.there⟩

/-- `+rewrite-input` on the renaming path: the need without its registers. -/
def needToOrd : Need → NeedOrd
  | Need.none => NeedOrd.none
  | Need.this _ => NeedOrd.this
  | Need.pair p q => NeedOrd.pair (needToOrd p) (needToOrd q)
  | Need.both _ h t => NeedOrd.both (needToOrd h) (needToOrd t)

/-- The initial state of `+comp` in the final pass: `*line-short` with mode
`%run`. -/
def gen0 : Gen Map := ⟨0, 1, 0, false, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩

end Comp
end SkaModel
end Formalization
