import lemmas.Ska.CompDirectM

/-!
# The direct call through a ring or with a memo key: `callLR`, `callDMR`, `callLMR` (track K, README Gaps 19 (h))

`callL` (`CompCall.lean`) and `callDM` (`CompDirectM.lean`) model the direct call `[2 p q [~ b
key]]` of `+run` only when the callee has no ring and the call no memo key (`| _, _, _ => fun _ =>
Option.none`).  A callee whose bell has an entry in `call.cole` (a core registered by `%fast`,
`+ska-cole-update` / `+ska-cole-settle`) is called through its ring, and a call with a memo key
(every `~+` whose hint is safe and known: `+fol-loop` makes `[11 [%memo h] f]` the call `[2 [0 1]
[1 f] [~ b [~ k]]]`, `k` the hint's value) is memoized: the Hoon
(`desk/lib/nock-compilation.hoon`, lines 3950 to 4031) computes `rin`, then

```
=^  b-ned=need-ordered  gen
  ?:  ?=([~ ^] key)  [this+~ gen]               :: a cell key: the subject whole
  (callee-need b-callee)
=/  sof=?  ?&  ?=(~ key)  ...  ==               :: never soft with a key
=/  call-op
  |=  [pes=(unit @uvre) pro=@uvre]
  ?^  key
    ?~  pes
      ?@  u.key  [%cam b-callee sub-v pro u.key]
      [%csm b-callee -.sub-v pro u.key]
    [%csm b-callee u.pes pro u.key]
  ?~  rin
    ?~  pes  [%cal b-callee sub-v pro]
    [%csl b-callee u.pes pro]
  ?~  pes  [%caf b-callee sub-v pro u.rin]
  [%csf b-callee u.pes pro u.rin]
=/  jump-op
  |=  pes=(unit @uvre)
  ?~  rin
    ?~  pes  [%jmp b-callee sub-v]
    [%jsp b-callee u.pes]
  ?~  pes  [%jmf b-callee sub-v u.rin]
  [%jsf b-callee u.pes u.rin]
```

and, with no memo key (`?:  &(?=(~ key) ?=(%done -.goal))`: a memoized call is never a tail
call), uses `(jump-op ~)` for the tail call with `mono` `|` and `(jump-op ~)` / `(jump-op `sub-pes)`
for the optimistic and the pessimistic tail blocks with `mono` `&`; under another goal, or with a
key, `(call-op ~ pro)` for the call with `mono` `|`, `(call-op ~ pro-opt)` / `(call-op `sub-pes
pro-pes)` for the two call blocks with `mono` `&`.  Nothing else of the case reads `rin` but
`b-sur` and `+callee-need` (lines 3971, 4608), and both read it only through `(biff rin ~(get by
jets-hot))`: with no hot driver for the ring they are what they are without a ring.  So the ring
changes the ops and nothing else: the registers, the labels, the blocks' order, the needs.  The
key changes `b-ned` (`memoNeed`), `sof` (false), the ops, and the tail call (none).

* `ringOfNoun`: the `Ring` of the noun `u.rin` (the ops of the model hold a `Ring`); on a noun
  that is a ring (`RingNoun`) its `toNoun` is the noun back.
* `callOpR`, `jumpOpR`: the gates `call-op` and `jump-op`.  `memoNeed`: `b-ned` of `+callee-need`.
* `callLR`: `callL` with `jumpOpR` / `callOpR` of `env.ring b` and the key in place of `%jmp` /
  `%cal`, `b-ned` by `memoNeed`, `sof` only with no key, no tail call with a key.  `monoBlocksR`,
  `callDMR`: the same for `monoBlocks`, `callDM`.  `callLMR`: `callLM` over them.
* The interpreter (`Interp.lean`, `execPole`, as `+eval-pass`: `%cam` is `$(pole [%cal a v d])`,
  `%csm` is `$(pole [%csl a s d])`) runs `%cam` as `%cal` and `%csm` as `%csl`: the key is not
  read, the memo is transparent there.
* `env.need` and `env.sure` are the model's `+callee-need` and `+callee-sure`; with a hot
  driver the Hoon gives the driver's need and `[%none ~]` (out of scope: the top statement admits
  no `%jets` poke that names a jet, `core/Statement.lean` `Hot`); with none they are read as
  without a ring, so an environment built from the state needs no change there
  (`CompRingRun.lean`, `EnvNoHot`).
* The agreement: where `env.ring b = none` and the call has no memo key (`InfoNoRing`),
  `callLR`, `callDMR`, `callLMR` are `callL`, `callDM`, `callLM` (`callLR_eq`, `callDMR_eq`,
  `callLMR_eq`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The ring of a noun -/

/-- The atoms of a list noun (a cell head that is not an atom reads `0`). -/
def ringAtoms : Noun → List Nat
  | Noun.cell (Noun.atom a) t => a :: ringAtoms t
  | Noun.cell (Noun.cell _ _) t => 0 :: ringAtoms t
  | Noun.atom _ => []

/-- **The `Ring` of the noun `u.rin`**: `[path axe]`. -/
def ringOfNoun : Noun → Ring
  | Noun.cell p (Noun.atom a) => ⟨ringAtoms p, a⟩
  | Noun.cell p (Noun.cell _ _) => ⟨ringAtoms p, 0⟩
  | Noun.atom _ => ⟨[], 0⟩

/-- **The noun is a ring**: `ringOfNoun` reads it back.  What the pill link needs of every value of
`call.cole` (a `(map bell ring)`: P, from `+cole-put`). -/
def RingNoun (u : Noun) : Prop := (ringOfNoun u).toNoun = u

theorem ringAtoms_listNoun : ∀ l : List Nat, ringAtoms (listNoun A l) = l
  | [] => rfl
  | a :: l => by simp [listNoun, ringAtoms, ringAtoms_listNoun l]

theorem ringOfNoun_toNoun (r : Ring) : ringOfNoun r.toNoun = r := by
  simp [Ring.toNoun, ringOfNoun, ringAtoms_listNoun]

/-- The noun of a `Ring` is a ring. -/
theorem ringNoun_toNoun (r : Ring) : RingNoun r.toNoun := by
  simp [RingNoun, ringOfNoun_toNoun]

/-! ## The gates `call-op` and `jump-op`, and `b-ned` -/

/-- **`call-op`** of `[pes pro]`: with a memo key `k`, `%cam b sub-v pro k` on an atom key,
`%csm b -.sub-v pro k` on a cell key (whose `b-ned` is `this`: `sub-v` is one register; the Hoon
crashes on `-.~`, which no call reaches), `%csm b pes pro k` with `pes`; with none, `%cal` /
`%csl` without a ring, `%caf` / `%csf` with one. -/
def callOpR (b : Bell) (rin key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) : Pole :=
  match key, pes with
  | some (Noun.atom a), Option.none => Pole.cam b subV pro (Noun.atom a)
  | some (Noun.cell h t), Option.none => Pole.csm b (subV.headD 0) pro (Noun.cell h t)
  | some k, some s => Pole.csm b s pro k
  | Option.none, _ =>
    match rin, pes with
    | Option.none, Option.none => Pole.cal b subV pro
    | Option.none, some s => Pole.csl b s pro
    | some u, Option.none => Pole.caf b subV pro (ringOfNoun u)
    | some u, some s => Pole.csf b s pro (ringOfNoun u)

/-- **`jump-op`** of `pes`: `%jmp` / `%jsp` without a ring, `%jmf` / `%jsf` with one. -/
def jumpOpR (b : Bell) (rin : Option Noun) (pes : Option Nat) (subV : List Nat) : Termin :=
  match rin, pes with
  | Option.none, Option.none => Termin.jmp b subV
  | Option.none, some s => Termin.jsp b s
  | some u, Option.none => Termin.jmf b subV (ringOfNoun u)
  | some u, some s => Termin.jsf b s (ringOfNoun u)

/-! ## The case `%2` with `mono` `|` -/

/-- **The case `%2` of `run` for `mono` `|`, rings and memo keys included**: `callL` whose direct
call (`b-ned` by `memoNeed`, `sof` false or a key) emits `jumpOpR b (env.ring b) ~ sub-v` under
`%done` with no key and `callOpR b (env.ring b) key ~ sub-v pro` otherwise. -/
def callLR (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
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
  | some (b, key) =>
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
          match memoNeed key (env.need b) with
          | some bNed =>
            if key.isNone && env.sof (made p sup) p q b bNed then fun _ => Option.none else do
            let subNed ← needOrdAllocRegs bNed
            let subV := flattenNeed subNed
            let callBlock ← (match key, goal with
              | Option.none, CGoalL.done => emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩
              | _, g => do
                  let nex ← simpleNextL g
                  let (out, pro) ← kerf nex
                  emit ⟨[], [callOpR b (env.ring b) key Option.none subV pro], Termin.hop (jmp0 out)⟩ : CM Map Nat)
            let nexArg : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
            let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
              else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
            let nexFol ← pastL env.cod nexFol p region
            let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
            copyL nexSub nexFol.laz
          | Option.none => fun _ => Option.none

/-! ## The case `%2` with `mono` `&` -/

/-- **The call blocks with `mono` `&`, rings and memo keys included**: `monoBlocks` with
`jumpOpR` / `callOpR` of `rin` and `key`, the tail blocks under `%done` with no key only. -/
def monoBlocksR (b : Bell) (rin key : Option Noun) (subNed : Need) (goal : CGoalL S) : CM Map (Nat × Nat) :=
  let subV := flattenNeed subNed
  match key, goal with
  | Option.none, CGoalL.done => do
      let subPes ← re
      let opt ← emit ⟨[], [], jumpOpR b rin Option.none subV⟩
      let pes ← emit ⟨[], [], jumpOpR b rin (some subPes) subV⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)
  | _, g => do
      let nex ← simpleNextL g
      let (out, pro) ← kerf nex
      let merged ← re
      let subPes ← re
      let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
      let proOpt ← re
      let proPes ← re
      let opt ← emit ⟨[], [callOpR b rin key Option.none subV proOpt], Termin.hop ⟨[some proOpt], merge⟩⟩
      let pes ← emit ⟨[], [callOpR b rin key (some subPes) subV proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o)

/-- **The direct call with `mono` `&`, rings and memo keys included**: `callDM` with
`monoBlocksR b (env.ring b) key` and `b-ned` by `memoNeed`. -/
def callDMR (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL S) (region : List Nat) : CM Map (NextL S) :=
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
      match memoNeed key (env.need b) with
      | some bNed => do
        let subNed ← needOrdAllocRegs bNed
        let (subPes, callBlock) ← monoBlocksR b (env.ring b) key subNed goal
        let nexArg : NextL S := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz
      | Option.none => fun _ => Option.none

/-- **The case `%2` of `run` with `mono`, rings and memo keys included.** -/
def callLMR (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  match mono, info with
  | true, some (b, key) => callDMR env rp rq p q b key goal region
  | _, _ => callLR env rp rq p q info sup goal region

/-! ## Agreement where the callee has no ring -/

/-- With no ring, `callOpR` is `callOp`. -/
theorem callOpR_none (b : Bell) (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    callOpR b Option.none key pes subV pro = callOp b key pes subV pro := by
  rcases key with _ | (a | ⟨h, t⟩) <;> rcases pes with _ | s <;> rfl

/-- With a memo key, `callOpR` is `callOp` whatever the ring. -/
theorem callOpR_some (b : Bell) (rin : Option Noun) (k : Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    callOpR b rin (some k) pes subV pro = callOp b (some k) pes subV pro := by
  rcases k with a | ⟨h, t⟩ <;> rcases pes with _ | s <;> rfl

/-- The callee of `info`, if any, has no ring: where `callLR` is `callL` (which models no ring;
a memo-keyed call reads no ring). -/
def InfoNoRing (env : CallEnv) (info : Option (Bell × Option Noun)) : Prop :=
  ∀ b k, info = some (b, k) → env.ring b = Option.none

/-- **Without a ring, `callLR` is `callL`.** -/
theorem callLR_eq (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    {info : Option (Bell × Option Noun)} (h : InfoNoRing env info) (sup : Option Nomm) (goal : CGoalL S)
    (region : List Nat) :
    (callLR env rp rq p q info sup goal region : CM Map (NextL S)) = callL env rp rq p q info sup goal region := by
  rcases info with _ | ⟨b, key⟩
  · rfl
  · have hr := h b key rfl
    rcases key with _ | k
    · simp only [callLR, callL, callPathL, callBlockL, hr, jumpOpR, callOpR_none, memoNeed_none,
        Option.isNone_none, Bool.true_and]
      cases env.need b <;> cases goal <;> rfl
    · simp only [callLR, callL, callPathL, callBlockL, callOpR_some, Option.isNone_some, Bool.false_and,
        Bool.false_eq_true, if_false]
      cases memoNeed (some k) (env.need b) <;> cases goal <;> rfl

/-- **Without a ring, `monoBlocksR` is `monoBlocks`.** -/
theorem monoBlocksR_none (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) :
    (monoBlocksR b Option.none key subNed goal : CM Map (Nat × Nat)) = monoBlocks b key subNed goal := by
  rcases key with _ | k <;> cases goal <;> simp only [monoBlocksR, monoBlocks, jumpOpR, callOpR_none] <;> rfl

/-- **Without a ring, `callDMR` is `callDM`.** -/
theorem callDMR_eq (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm) (b : Bell)
    (key : Option Noun) (hr : env.ring b = Option.none) (goal : CGoalL S) (region : List Nat) :
    (callDMR env rp rq p q b key goal region : CM Map (NextL S)) = callDM env rp rq p q b key goal region := by
  rcases key with _ | k
  · simp only [callDMR, callDM, callPathDM, hr, memoNeed_none, monoBlocksR_none]
    cases env.need b <;> rfl
  · cases hn : env.need b <;> rcases k with a | ⟨h1, t1⟩ <;>
      simp only [callDMR, callDM, callPathDM, monoBlocksR_none, memoNeed, hn] <;> cases goal <;> rfl

/-- **Without a ring, `callLMR` is `callLM`.** -/
theorem callLMR_eq (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    {info : Option (Bell × Option Noun)} (h : InfoNoRing env info) (sup : Option Nomm) (goal : CGoalL S)
    (region : List Nat) :
    (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) =
      callLM env mono rp rq p q info sup goal region := by
  rcases mono with _ | _ <;> rcases info with _ | ⟨b, key⟩
  · rfl
  · exact callLR_eq env rp rq p q h sup goal region
  · rfl
  · exact callDMR_eq env rp rq p q b key (h b key rfl) goal region

end Comp
end SkaModel
end Formalization
