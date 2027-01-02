import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- **What the case `%2` reads of the rest of the compiler**, as functions
of the callee. -/
structure CallEnv where
  /-- `+callee-need` (a hot jet's need, `map-local` or `top` in the SCC, the
  n-ary cache or a compile of the callee's SCC outside it). -/
  need : Bell → Option NeedOrd
  /-- `+callee-sure`: `sure.cache`, `[%none ~]` when absent. -/
  sure : Bell → NeedOrd
  /-- `pure` of the callee's code entry. -/
  pure : Bell → Bool
  /-- The ring of the callee in `call.cole`, when it is a jet. -/
  ring : Bell → Option Ring
  /-- `+hinted` reads the code table through this. -/
  cod : Bell → Option Bool
  /-- `sof` of the case `%2` of `+run` (`=/  sof=?`), on `a.u.info.nomm` (the sock of the callee's subject at
  the call site), `p`, `q`, the callee and `b-ned`.  It is a field here; the model of the test from
  `+cell-sound`, `+need-soft` and `+hinted` is `sofTestS` of `proofs/Sound/Compile/FinEnvDef.lean`. -/
  sof : Sock → Nomm → Nomm → Bell → NeedOrd → Bool
  /-- `(mean-konst b)`: the constant pushed for a deferred `%mean` instead of its arm, a function of the
  bell and of `code.long-ska`: `+eval-finalized` of the bell says `pure` and gives a product sock that is known whole;
  its data.  `none`: no constant. -/
  konst : Bell → Option Noun
  /-- `+callee-rets` on a call without a memo key: the entry of the callee in `rets.cache.gen`, the shape it
  returns its product in.  `none` is the crash `%rets-missing-callee`.  (A memoized call takes the product whole:
  the shape is `~` whatever the entry says.) -/
  rets : Bell → Option Rets
  /-- `mine.gen`: the shape the function that is compiled returns its product in, set by `member` from
  `rets.cache`.  `+rets-mine` reads it as `~` for the function of the whole subject. -/
  mine : Rets

/-- `=.  mine.gen  r`: the environment with the shape of the function that is compiled set. -/
def CallEnv.withMine (env : CallEnv) (r : Rets) : CallEnv := { env with mine := r }

@[simp] theorem CallEnv.withMine_need (env : CallEnv) (r : Rets) : (env.withMine r).need = env.need := rfl
@[simp] theorem CallEnv.withMine_sure (env : CallEnv) (r : Rets) : (env.withMine r).sure = env.sure := rfl
@[simp] theorem CallEnv.withMine_pure (env : CallEnv) (r : Rets) : (env.withMine r).pure = env.pure := rfl
@[simp] theorem CallEnv.withMine_ring (env : CallEnv) (r : Rets) : (env.withMine r).ring = env.ring := rfl
@[simp] theorem CallEnv.withMine_cod (env : CallEnv) (r : Rets) : (env.withMine r).cod = env.cod := rfl
@[simp] theorem CallEnv.withMine_sof (env : CallEnv) (r : Rets) : (env.withMine r).sof = env.sof := rfl
@[simp] theorem CallEnv.withMine_konst (env : CallEnv) (r : Rets) : (env.withMine r).konst = env.konst := rfl
@[simp] theorem CallEnv.withMine_rets (env : CallEnv) (r : Rets) : (env.withMine r).rets = env.rets := rfl
@[simp] theorem CallEnv.withMine_mine (env : CallEnv) (r : Rets) : (env.withMine r).mine = r := rfl
@[simp] theorem CallEnv.withMine_withMine (env : CallEnv) (r r' : Rets) :
    (env.withMine r).withMine r' = env.withMine r' := rfl
/-- Setting `mine` to what it is changes nothing. -/
theorem CallEnv.withMine_self (env : CallEnv) : env.withMine env.mine = env := rfl

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`b-ned`** (lines 4672 to 4676): `this` on a cell memo key (persistent memoization: the
subject whole), else `+callee-need`. -/
def memoNeed (key : Option Noun) (need : Option NeedOrd) : Option NeedOrd :=
  match key with
  | some (Noun.cell _ _) => some NeedOrd.this
  | _ => need

/-- **`call-op`** of `[pes pro]` with no ring: with a memo key `k`, `%cam b sub-v pro k` on an
atom key, `%csm b -.sub-v pro k` on a cell key (whose `b-ned` is `this`: `sub-v` is one register;
the Hoon crashes on `-.~`, which no call reaches), `%csm b pes pro k` with `pes`; with none,
`%cal` / `%csl`.  The interpreter runs `%cam` as `%cal` and `%csm` as `%csl`. -/
def callOp (b : Bell) (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) : Pole :=
  match key, pes with
  | some (Noun.atom a), Option.none => Pole.cam b subV pro (Noun.atom a)
  | some (Noun.cell h t), Option.none => Pole.csm b (subV.headD 0) pro (Noun.cell h t)
  | some k, some s => Pole.csm b s pro k
  | Option.none, Option.none => Pole.cal b subV pro
  | Option.none, some s => Pole.csl b s pro

/-- **The call block of a direct call with `mono` `|`** (lines 4676 to 4688, no ring): a tail
`%jmp` under `%done` with no memo key, else `callOp` into the block of `+kerf` (a memo call is
never a tail call). -/
def callBlockL (b : Bell) (key : Option Noun) (subV : List Nat) (goal : CGoalL S) : CM Map Nat :=
  match key, goal with
  | Option.none, CGoalL.done => emit ⟨[], [], Termin.jmp b subV⟩
  | _, g => do
      let nex ← simpleNextL g
      let (out, pro) ← kerf nex
      emit ⟨[], [callOp b key Option.none subV pro], Termin.hop (jmp0 out)⟩

/-- **The direct call past `b-ned`** with `mono` `|`: the registers of `b-ned`, the call block,
then the formula, `+past`, the subject and `+copy` (lines 4647 to 4692). -/
def callPathL (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm) (b : Bell)
    (key : Option Noun) (bNed : NeedOrd) (goal : CGoalL S) (region : List Nat) : CM Map (NextL S) := do
  let subNed ← needOrdAllocRegs bNed
  let callBlock ← callBlockL b key (flattenNeed subNed) goal
  let nexArg : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
  let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
    else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
  let nexFol ← pastL env.cod nexFol p region
  let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
  copyL nexSub nexFol.laz

/-- **The case `%2` of `run`** for `mono` `|`, with the runs of the subject
`p` and of the formula `q` as parameters (`rp`, `rq`): the indirect call,
the dropped call, the direct call with no memo key, no ring and `sof`
false (a tail call under `%done`, else a `%cal` into the block of `+kerf`),
and the memo-keyed direct call (`b-ned` by `memoNeed`, no `sof`, never a tail
call, any ring: `call-op` reads the key first).  `none` on the other direct
calls (a ring with no key, `sof`, no need). -/
def callL (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK)) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  match info with
  | Option.none => do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      let rSub ← re
      let rFol ← re
      let o ← emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩
      let nexFol ← rq (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← pastL env.cod nexFol p region
      let nexSub ← rp (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      copyL nexSub nexFol.laz
  | some (b, key, a) =>
      let drop : Option Jmp := match goal with
        | CGoalL.next laz th => if env.pure b && noneEquivalentL laz then some th else Option.none
        | _ => Option.none
      match drop with
      | some th => do
          let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
            else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S))
          let nexFol ← pastL env.cod nexFol p region
          let nexSub ← rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
          copyL nexSub nexFol.laz
      | Option.none =>
          match key, env.ring b, env.need b with
          | Option.none, Option.none, some bNed =>
            if env.sof a p q b bNed then fun _ => Option.none else
            callPathL env rp rq p q b Option.none bNed goal region
          | some k, _, need =>
            match memoNeed (some k) need with
            | some bNed => callPathL env rp rq p q b (some k) bNed goal region
            | Option.none => fun _ => Option.none
          | _, _, _ => fun _ => Option.none

/-- A look set: the pill's canonical treap of its members (`Compiler.TSet`, the set counterpart of `TM`).  `toList` is
the pre-order of the treap (the order of `~(rep in s)`), `toNoun` is the pill's `+in` noun (`[n l r]`). -/
structure LS where
  t : Compiler.TSet

instance : HoonSet LS where
  empty := ⟨Compiler.TreapMap.empty⟩
  toList s := s.t.keys
  put s x := ⟨Compiler.TreapMap.put s.t x ()⟩
  uni a b := ⟨a.t.putAll b.t.keys⟩
  isEmpty s := s.t.keys.isEmpty
  small s := s.t.keys.all (· == 1)
  toNoun s := s.t.setNoun
  mem_empty x := by
    show x ∉ Compiler.TSet.keys Compiler.TreapMap.empty
    rw [Compiler.TSet.mem_keys]; simp [Compiler.TreapMap.get, Compiler.TreapMap.empty, Compiler.Tr.get]
  mem_put s x y := by
    show y ∈ Compiler.TSet.keys (Compiler.TreapMap.put s.t x ()) ↔ y = x ∨ y ∈ Compiler.TSet.keys s.t
    rw [Compiler.TSet.mem_keys, Compiler.TSet.mem_keys, Compiler.TreapMap.get_put]
    by_cases e : y = x <;> simp [e]
  mem_uni a b y := Compiler.TSet.mem_putAll _ _ _
  isEmpty_iff s := List.isEmpty_iff
  small_iff s := by simp
  toNoun_empty := rfl

end Comp
end SkaModel
end Formalization
