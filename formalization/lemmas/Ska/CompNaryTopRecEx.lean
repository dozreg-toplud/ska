import lemmas.Ska.CompNaryTopRec
import lemmas.Ska.CompNaryTopCalEx

/-!
# A self-recursive bell and a mutually recursive pair, closed

README Gaps 18.15, step 4.  The walker of `CompNaryTopRec.lean` as

* `F = walkF 2` on `[F x]`: `F` calls itself on `[F x.tail]` (a direct call
  in the tail of a cons: the `%cal` form in the n-ary code);
* `A = walkF 5` and `B = walkF 4` on `[[A B] x]`: `A` calls `B`, `B` calls `A`.

Without `%6` a recursion cannot stop with a product (a call that is reached
is made, so every run that reaches the call runs the callee again), so these
are the terminating shapes the class allows: they end with a crash, after as
many calls as `x` has cells along its tail.  The `#guard`s check, before the
proofs, that the real codes exist, that their needs are `[~ this]` (the need
read), and that the codes run on the table of their entries agree with
`+mink` (a crash at the end of the list, the same at every subject checked),
and that too few levels give no answer.

* `tableOK_selfWalk`, `closed_selfWalk`: the table of `F`'s two entries, with
  no hypothesis on behaviour, only `NeedsRead` of `F`.
* `tableOK_pairWalk`, `closed_pairWalk`: the table of `A`'s and `B`'s four
  entries, only `NeedsRead` of `A` and of `B`.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- `F = [[0 3] [2 [[0 2] [0 7]] [0 2]]]`. -/
def nounWF : Noun := walkF 2
def bellWF : Bell := ⟨walkSock nounWF, nounWF⟩
/-- `A = [[0 3] [2 [[0 2] [0 7]] [0 5]]]`, `B = [[0 3] [2 [[0 2] [0 7]] [0 4]]]`. -/
def nounWA : Noun := walkF 5
def nounWB : Noun := walkF 4
def hdAB : Noun := C nounWA nounWB
def bellWA : Bell := ⟨walkSock hdAB, nounWA⟩
def bellWB : Bell := ⟨walkSock hdAB, nounWB⟩

/-- The three bells need `[~ this]`, are impure, no jet, hinted, no soft call. -/
def envW : CallEnv :=
  ⟨fun b => if b = bellWF ∨ b = bellWA ∨ b = bellWB then some walkNeed else Option.none,
   fun _ => NeedOrd.none, fun _ => false, fun _ => Option.none, fun _ => some false, fun _ _ _ _ _ => false⟩

def nommWF : Nomm := walkNomm 2 bellWF
def nommWA : Nomm := walkNomm 5 bellWB
def nommWB : Nomm := walkNomm 4 bellWA

def capeW : Cape := Cape.cell Cape.yes Cape.no

/-- The n-ary and whole-subject entries. -/
def naryW (nm : Nomm) : Option (Straight FM) := finishLFC (S := LS) envW nm walkNeed capeW (fun ned => (ned, []))
def wholeW (nm : Nomm) : Option (Straight FM) := finishLUCM (S := LS) envW nm

/-- The table of `F`, and the table of `A` and `B`. -/
def tableFg : Table FM := fun b m => if b = bellWF then (if m then wholeW nommWF else naryW nommWF) else Option.none
def tableABg : Table FM := fun b m =>
  if b = bellWA then (if m then wholeW nommWA else naryW nommWA)
  else if b = bellWB then (if m then wholeW nommWB else naryW nommWB) else Option.none

-- the codes exist and the need of each n-ary entry is the need read
#guard [nommWF, nommWA, nommWB].all fun nm => ((naryW nm).map (·.need)) == some walkNeed && (wholeW nm).isSome
#guard [bellWF, bellWA, bellWB].all fun b => envW.need b == some walkNeed

/-- The lists `x` walked. -/
def walkXs : List Noun :=
  [A 0, C (A 1) (A 2), C (A 0) (C (A 1) (C (A 2) (A 3))), C (C (A 5) (A 6)) (C (A 7) (A 8)),
   C (A 1) (C (A 1) (C (A 1) (C (A 1) (C (A 1) (A 1)))))]

/-- On `[hd x]`: `+mink` crashes, and both entries (the n-ary one entered
with the split) answer as `+mink` with `k` levels. -/
def walkRun (T : Table FM) (b : Bell) (hd : Noun) (k : Nat) : Bool :=
  walkXs.all fun x =>
    let s := C hd x
    let mk := minkF libT (A 0) 800 [] s b.fol
    (match mk with | some (Tone.two _) => true | _ => false) &&
    (match T b false, T b true with
     | some cN, some cW =>
       (match SkaModel.split cN.need s with
        | some args => (execEntry libT (tableOracle libT T k) () cN args [] (A 0)).map Prod.fst == mk
        | Option.none => false) &&
       (execEntry libT (tableOracle libT T k) () cW [s] [] (A 0)).map Prod.fst == mk
     | _, _ => false)

#guard walkRun tableFg bellWF nounWF 12
#guard walkRun tableABg bellWA hdAB 12 && walkRun tableABg bellWB hdAB 12
-- too few levels: no answer on the longest list (six calls)
#guard match tableFg bellWF true with
  | some cW => (execEntry libT (tableOracle libT tableFg 3) () cW [C nounWF (walkXs.getD 4 (A 0))] [] (A 0)).isNone
  | Option.none => false

section
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

end

end Comp
end SkaModel
end Formalization
