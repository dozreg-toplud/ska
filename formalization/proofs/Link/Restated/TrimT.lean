import proofs.Link.Optimizer.OptOnce
import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptAliasLti
import proofs.Link.Restated.SoftCut
import proofs.Link.Hoon.TreapKey

/-!
# `+trim-trace-hints` at the data structures of the Hoon

The driver's pass is `Opt.trimGuard`, which is `Opt.trimTraceHints` (`proofs/Sound/Optimizer/OptTrim.lean`).  It keeps
the frames that stay as a test `Keep = Site → Bool` and the frame that a pop ends as a function
`Ends = Site → Option Site`.  The Hoon keeps `(set site)` and `(map site site)`, with `site` the cell `[o i]`.  The
restated function here is on those, and its cases are written as the Nock decides them, so that the induction of each
text hands the script of its bell one case for every way through the Nock.

* sets `KSet = FinMap (Nat × Nat) Unit`, maps `KEnds = FinMap (Nat × Nat) (Nat × Nat)` (the driver's treap at the
  key `pairKey`: the noun of a site is `[o i]`), `KStk = TreapMap mugF (List (Nat × Nat))`; their operations `kHas`,
  `kPut`, `kGas`, `eGet`, `ePut` and the model's values `keepOf`, `endsOf`.
* the tests on an op, each one Nock test: `isPush`, `pushStay`, `isPop` (and the model's `Opt.notCrashing`).
* `bodyC` (the trap over a body), `diffC` (the trap over two stacks; it crashes where the second is shorter),
  `jumpsC` (the trap over the jumps; at their end it goes on with the walk of the rest of `topo`, which it takes as a
  function), `walkC` (the trap over `topo`, which ends in the `+urn:by`), `opsC` and `blobC` (the gate of the
  `+urn:by` and its trap).
* **`trimGuardT`** and **`trimGuardT_eq : Opt.NoLti b → trimGuardT b topo rev = Opt.trimGuard b topo rev`**.

The one side condition is the existing `Opt.NoLti` (no block ends in `%lti`; the mold `termin` of the Hoon has no such
case), for the `+get-jmps` that stands inline in the walk (`getJmpsH`).

Nothing here is a link; the statements are about the model only.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana Compiler

/-- `(set site)`. -/
abbrev KSet := FinMap (Nat × Nat) Unit
/-- `ends=(map site site)`. -/
abbrev KEnds := FinMap (Nat × Nat) (Nat × Nat)
/-- `stk=(map @uwoo (list site))`. -/
abbrev KStk := TreapMap Hoon.mugF (List (Nat × Nat))

noncomputable section

/-! ## The sets and the map of sites -/

/-- `(~(has in keep) s)`. -/
def kHas (s : KSet) (k : Nat × Nat) : Bool :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.has s k

/-- `(~(put in keep) s)`. -/
def kPut (s : KSet) (k : Nat × Nat) : KSet :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.ins s k

/-- `(~(gas in keep) g)`. -/
def kGas (s : KSet) (l : List (Nat × Nat)) : KSet := l.foldl kPut s

/-- The empty set of sites. -/
def kEmpty : KSet := Treap.empty

/-- `(~(get by ends) s)`. -/
def eGet (e : KEnds) (k : Nat × Nat) : Option (Nat × Nat) :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.get e k

/-- `(~(put by ends) s v)`. -/
def ePut (e : KEnds) (k v : Nat × Nat) : KEnds :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.put e k v

/-- The empty map of ends. -/
def eEmpty : KEnds := Treap.empty

/-- The model's `keep` of a set. -/
def keepOf (s : KSet) : Opt.Keep := fun k => kHas s k

/-- The model's `ends` of a map. -/
def endsOf (e : KEnds) : Opt.Ends := fun k => eGet e k

theorem kHas_put (s : KSet) (k k' : Nat × Nat) : kHas (kPut s k) k' = (kHas s k' || decide (k' = k)) := by
  letI : TKey (Nat × Nat) := pairKey
  show (Treap.get (Treap.put s k ()) k').isSome = ((Treap.get s k').isSome || decide (k' = k))
  rw [Treap.get_put]
  by_cases h : k' = k
  · simp [h]
  · simp [h]

theorem kHas_gas (l : List (Nat × Nat)) : ∀ (s : KSet) (k' : Nat × Nat),
    kHas (kGas s l) k' = (kHas s k' || decide (k' ∈ l)) := by
  induction l with
  | nil => intro s k'; simp [kGas]
  | cons a l ih =>
    intro s k'
    show kHas (kGas (kPut s a) l) k' = _
    rw [ih, kHas_put]
    by_cases h : k' = a
    · simp [h]
    · simp [h]

theorem kHas_empty (k : Nat × Nat) : kHas kEmpty k = false := by
  letI : TKey (Nat × Nat) := pairKey
  show (Treap.get (Treap.empty : KSet) k).isSome = false
  rw [Treap.get_empty]; rfl

theorem eGet_put (e : KEnds) (k v k' : Nat × Nat) : eGet (ePut e k v) k' = if k' = k then some v else eGet e k' := by
  letI : TKey (Nat × Nat) := pairKey
  exact Treap.get_put e k v k'

theorem eGet_empty (k : Nat × Nat) : eGet eEmpty k = none := by
  letI : TKey (Nat × Nat) := pairKey
  exact Treap.get_empty k

theorem keepOf_put (s : KSet) (k : Nat × Nat) : keepOf (kPut s k) = (keepOf s).put k :=
  funext fun k' => kHas_put s k k'

theorem keepOf_gas (s : KSet) (l : List (Nat × Nat)) : keepOf (kGas s l) = (keepOf s).gas l :=
  funext fun k' => kHas_gas l s k'

theorem keepOf_empty : keepOf kEmpty = fun _ => false := funext kHas_empty

theorem endsOf_put (e : KEnds) (k v : Nat × Nat) : endsOf (ePut e k v) = (endsOf e).put k v :=
  funext fun k' => eGet_put e k v k'

theorem endsOf_empty : endsOf eEmpty = fun _ => none := funext eGet_empty

/-! ## The tests on an op -/

/-- `?=(?(%htp %hmp %hcp) -.op)`. -/
def isPush : Pole → Bool
  | Pole.htp _ _ _ | Pole.hmp _ _ _ | Pole.hcp _ _ => true
  | _ => false

/-- `&(?=(%htp -.op) !?=(?(%spot %mean) n.op))`. -/
def pushStay : Pole → Bool
  | Pole.htp n _ _ => !(decide (n = TraceTag.spot) || decide (n = TraceTag.mean))
  | _ => false

/-- `?=(%hte -.op)`. -/
def isPop : Pole → Bool
  | Pole.hte => true
  | _ => false

theorem trimKind_tests (op : Pole) :
    Opt.trimKind op = if isPush op = true then TOp.push (pushStay op) else if isPop op = true then TOp.pop
      else if Opt.notCrashing op = true then TOp.quiet else TOp.loud := by
  cases op <;> simp [Opt.trimKind, isPush, pushStay, isPop, Opt.notCrashing]

/-! ## The walk, in the order of the Nock's tests -/

/-- The trap over a body: the stack at its end, `keep` and `ends`; `none` where a pop finds no frame. -/
def bodyC (o : Nat) : Nat → List (Nat × Nat) → List Pole → KSet → KEnds →
    Option (List (Nat × Nat) × KSet × KEnds)
  | _, g, [], keep, ends => some (g, keep, ends)
  | i, g, op :: body, keep, ends =>
    if isPush op = true then
      if pushStay op = true then bodyC o (i + 1) ((o, i) :: g) body (kPut keep (o, i)) ends
      else bodyC o (i + 1) ((o, i) :: g) body keep ends
    else if isPop op = true then
      match g with
      | [] => none
      | s :: g' => bodyC o (i + 1) g' body keep (ePut ends (o, i) s)
    else if Opt.notCrashing op = true then bodyC o (i + 1) g body keep ends
    else bodyC o (i + 1) g body (kGas keep g) ends

theorem bodyC_rel (o : Nat) : ∀ (body : List Pole) (i : Nat) (g : List (Nat × Nat)) (keep : KSet) (ends : KEnds),
    (bodyC o i g body keep ends).map (fun r => (r.1, keepOf r.2.1, endsOf r.2.2))
      = Opt.trimBody o i body g (keepOf keep) (endsOf ends)
  | [], i, g, keep, ends => by simp [bodyC, Opt.trimBody]
  | op :: body, i, g, keep, ends => by
    have ih := bodyC_rel o body (i + 1)
    simp only [bodyC, Opt.trimBody]
    rw [trimKind_tests]
    by_cases h1 : isPush op = true
    · by_cases h2 : pushStay op = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        rw [ih, keepOf_put]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
    · by_cases h3 : isPop op = true
      · simp only [h1, h3, Bool.false_eq_true, ↓reduceIte]
        cases g with
        | nil => rfl
        | cons s g' =>
          simp only []
          rw [ih, endsOf_put]
      · by_cases h4 : Opt.notCrashing op = true
        · simp only [h1, h3, h4, Bool.false_eq_true, ↓reduceIte]
          rw [ih]
        · simp only [h1, h3, h4, Bool.false_eq_true, ↓reduceIte]
          rw [ih, keepOf_gas]

/-- The trap over two stacks: where they hold another site at one depth, both stay; `none` where the second stack
is the shorter (`?>  ?=(^ c)`). -/
def diffC : List (Nat × Nat) → List (Nat × Nat) → KSet → Option KSet
  | [], _, keep => some keep
  | _ :: _, [], _ => none
  | a :: as, c :: cs, keep => if a = c then diffC as cs keep else diffC as cs (kGas keep [a, c])

/-- The value of `diffC` on stacks of one length. -/
def diffT : List (Nat × Nat) → List (Nat × Nat) → KSet → KSet
  | a :: as, c :: cs, keep => diffT as cs (if a = c then keep else kGas keep [a, c])
  | _, _, keep => keep

theorem diffC_eq : ∀ (a c : List (Nat × Nat)) (keep : KSet), a.length = c.length →
    diffC a c keep = some (diffT a c keep)
  | [], [], keep, _ => rfl
  | [], _ :: _, keep, h => by simp at h
  | _ :: _, [], keep, h => by simp at h
  | a :: as, c :: cs, keep, h => by
    have hl : as.length = cs.length := by simpa using h
    rw [diffC, diffT]
    by_cases e : a = c
    · rw [if_pos e, if_pos e]; exact diffC_eq as cs keep hl
    · rw [if_neg e, if_neg e]; exact diffC_eq as cs _ hl

theorem diffT_rel : ∀ (a c : List (Nat × Nat)) (keep : KSet),
    keepOf (diffT a c keep) = Opt.keepDiff a c (keepOf keep)
  | [], _, keep => by simp [diffT, Opt.keepDiff]
  | _ :: _, [], keep => by simp [diffT, Opt.keepDiff]
  | a :: as, c :: cs, keep => by
    rw [diffT, Opt.keepDiff, diffT_rel as cs]
    by_cases e : a = c
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e]
      show Opt.keepDiff as cs (keepOf (kPut (kPut keep a) c)) = _
      rw [keepOf_put, keepOf_put]

/-- The trap over the jumps of a block: `some bl` where a target has a stack of another length (the pass gives
up); at the end of the jumps it goes on with the walk of the rest of `topo` (`walk`). -/
def jumpsC (bl : BlM) (walk : KStk → KSet → Option BlM) (g : List (Nat × Nat)) :
    List Jmp → KStk → KSet → Option BlM
  | [], stk, keep => walk stk keep
  | j :: js, stk, keep =>
    match HoonMap.get stk j.there with
    | none => jumpsC bl walk g js (HoonMap.put stk j.there g) keep
    | some had =>
      if had.length = g.length then
        match diffC had g keep with
        | none => none
        | some keep1 => jumpsC bl walk g js stk keep1
      else some bl

/-- The values of the trap over the jumps: `none` where the pass gives up. -/
def jumpsT (g : List (Nat × Nat)) : List Jmp → KStk → KSet → Option (KStk × KSet)
  | [], stk, keep => some (stk, keep)
  | j :: js, stk, keep =>
    match HoonMap.get stk j.there with
    | none => jumpsT g js (HoonMap.put stk j.there g) keep
    | some had => if had.length = g.length then jumpsT g js stk (diffT had g keep) else none

theorem jumpsC_eq (bl : BlM) (walk : KStk → KSet → Option BlM) (g : List (Nat × Nat)) :
    ∀ (js : List Jmp) (stk : KStk) (keep : KSet),
    jumpsC bl walk g js stk keep =
      match jumpsT g js stk keep with
      | none => some bl
      | some r => walk r.1 r.2
  | [], stk, keep => rfl
  | j :: js, stk, keep => by
    rw [jumpsC, jumpsT]
    cases HoonMap.get stk j.there with
    | none => exact jumpsC_eq bl walk g js _ keep
    | some had =>
      simp only []
      by_cases hl : had.length = g.length
      · rw [if_pos hl, if_pos hl, diffC_eq had g keep hl]
        exact jumpsC_eq bl walk g js stk _
      · rw [if_neg hl, if_neg hl]

theorem jumpsT_rel (g : List (Nat × Nat)) : ∀ (js : List Jmp) (stk : KStk) (keep : KSet),
    (jumpsT g js stk keep).map (fun r => (r.1, keepOf r.2)) = Opt.trimJumps g js stk (keepOf keep)
  | [], stk, keep => rfl
  | j :: js, stk, keep => by
    rw [jumpsT, Opt.trimJumps]
    cases HoonMap.get stk j.there with
    | none => exact jumpsT_rel g js _ keep
    | some had =>
      simp only []
      by_cases hl : had.length = g.length
      · rw [if_pos hl, if_pos hl, jumpsT_rel g js stk, diffT_rel]
      · rw [if_neg hl, if_neg hl]; rfl

/-- The walk's state as the model has it. -/
def tstOf (stk : KStk) (keep : KSet) (ends : KEnds) : Opt.TSt (TreapMap Hoon.mugF) := ⟨stk, keepOf keep, endsOf ends⟩

/-- What the pass returns at the end of the walk: its input where the walk gave up. -/
def trimOut (bl : BlM) : Option (Opt.TSt (TreapMap Hoon.mugF)) → BlM
  | none => bl
  | some s => Opt.trimRun bl s

/-- The trap over `topo`: `none` where the Hoon crashes (`+got:by` of a label that is no block); at the end of
`topo` the `+urn:by`.  The walk of the rest of `topo` is handed to the trap over the jumps as a function WRITTEN OUT:
the induction over `topo` then has a hypothesis for that walk at every `stk` and `keep`, which is what the link of
the trap over the jumps asks (`hrec`). -/
def walkC (bl : BlM) : List Nat → KStk → KSet → KEnds → Option BlM
  | [], stk, keep, ends => some (Opt.trimRun bl (tstOf stk keep ends))
  | o :: walk, stk, keep, ends =>
    match HoonMap.get stk o with
    | none => walkC bl walk stk keep ends
    | some top =>
      match HoonMap.get bl o with
      | none => none
      | some b =>
        match bodyC o 0 top b.body keep ends with
        | none => some bl
        | some (g, keep1, ends1) =>
          if Opt.finQuiet b.fin = true then
            jumpsC bl (fun stk1 keep2 => walkC bl walk stk1 keep2 ends1) g (getJmpsH b.fin) stk keep1
          else
            jumpsC bl (fun stk1 keep2 => walkC bl walk stk1 keep2 ends1) g (getJmpsH b.fin) stk (kGas keep1 g)

theorem walkC_rel (bl : BlM) (hl : Opt.NoLti bl) : ∀ (topo : List Nat) (stk : KStk) (keep : KSet) (ends : KEnds),
    walkC bl topo stk keep ends = (Opt.trimWalk bl topo (tstOf stk keep ends)).map (trimOut bl)
  | [], stk, keep, ends => rfl
  | o :: walk, stk, keep, ends => by
    have ih := walkC_rel bl hl walk
    rw [walkC, Opt.trimWalk, Opt.trimStep]
    simp only [tstOf]
    cases e1 : HoonMap.get stk o with
    | none => exact ih stk keep ends
    | some top =>
      simp only []
      cases e2 : HoonMap.get bl o with
      | none => rfl
      | some b =>
        simp only [Option.bind_some]
        have hb := bodyC_rel o b.body 0 top keep ends
        rw [← getJmpsH_eq _ (hl o b e2), ← hb]
        cases e3 : bodyC o 0 top b.body keep ends with
        | none => rfl
        | some r =>
          obtain ⟨g, keep1, ends1⟩ := r
          simp only [Option.map_some]
          by_cases hq : Opt.finQuiet b.fin = true
          · rw [if_pos hq, if_pos hq, jumpsC_eq, ← jumpsT_rel]
            cases jumpsT g (getJmpsH b.fin) stk keep1 with
            | none => rfl
            | some r => exact ih r.1 r.2 ends1
          · rw [if_neg hq, if_neg hq, ← keepOf_gas, jumpsC_eq, ← jumpsT_rel]
            cases jumpsT g (getJmpsH b.fin) stk (kGas keep1 g) with
            | none => rfl
            | some r => exact ih r.1 r.2 ends1

/-! ## The result -/

/-- The trap of the gate of the `+urn:by`: a body without the ops that go.  The Nock makes the rest of the body
first and tests the op after. -/
def opsC (keep : KSet) (ends : KEnds) (o : Nat) : Nat → List Pole → List Pole
  | _, [] => []
  | i, op :: ops =>
    if isPush op = true then
      if kHas keep (o, i) = true then op :: opsC keep ends o (i + 1) ops else opsC keep ends o (i + 1) ops
    else if isPop op = true then
      match eGet ends (o, i) with
      | none => op :: opsC keep ends o (i + 1) ops
      | some e => if kHas keep e = true then op :: opsC keep ends o (i + 1) ops else opsC keep ends o (i + 1) ops
    else op :: opsC keep ends o (i + 1) ops

theorem opsC_eq (keep : KSet) (ends : KEnds) (o : Nat) : ∀ (ops : List Pole) (i : Nat),
    opsC keep ends o i ops = Opt.trimOps (keepOf keep) (endsOf ends) o i ops
  | [], _ => rfl
  | op :: ops, i => by
    rw [opsC, Opt.trimOps, opsC_eq keep ends o ops (i + 1), Opt.trimDrops, trimKind_tests]
    by_cases h1 : isPush op = true
    · simp only [h1, if_true]
      show _ = if (!kHas keep (o, i)) = true then _ else _
      by_cases hk : kHas keep (o, i) = true <;> simp [hk]
    · by_cases h3 : isPop op = true
      · simp only [h1, h3, if_true, if_false]
        show _ = if (match eGet ends (o, i) with | none => false | some e => !kHas keep e) = true then _ else _
        cases eGet ends (o, i) with
        | none => simp
        | some e => by_cases hk : kHas keep e = true <;> simp [hk]
      · by_cases h4 : Opt.notCrashing op = true <;> simp [h1, h3, h4]

/-- The gate of the `+urn:by`: a block that the walk reached, without the ops that go. -/
def blobC (stk : KStk) (keep : KSet) (ends : KEnds) (o : Nat) (b : Blob) : Blob :=
  if (HoonMap.get stk o).isSome = true then { b with body := opsC keep ends o 0 b.body } else b

theorem blobC_eq (stk : KStk) (keep : KSet) (ends : KEnds) (o : Nat) (b : Blob) :
    blobC stk keep ends o b = Opt.trimBlob (tstOf stk keep ends) o b := by
  unfold blobC Opt.trimBlob
  rw [opsC_eq]
  rfl

/-- **The lookup law of the result** (what the link of `+urn:by` asks). -/
theorem trimRun_getC (bl : BlM) (stk : KStk) (keep : KSet) (ends : KEnds) (k : Nat) :
    HoonMap.get (Opt.trimRun bl (tstOf stk keep ends)) k = (HoonMap.get bl k).map (blobC stk keep ends k) := by
  have h := Opt.trimRun_fold bl (Opt.trimBlob (tstOf stk keep ends)) (MapKeys.keys bl) bl (fun o' ho' => by
    have : HoonMap.get bl o' = none := by
      cases e : HoonMap.get bl o' with
      | none => rfl
      | some b => exact absurd ((MapKeys.mem_keys bl o').mpr (by simp [e])) ho'
    rw [this]; rfl) (fun _ => Or.inl rfl) k
  have e : blobC stk keep ends k = Opt.trimBlob (tstOf stk keep ends) k := funext (blobC_eq stk keep ends k)
  rw [e]
  exact h

/-- **`+trim-trace-hints` at the data structures of the Hoon.**  The argument `rev` is not read (the type of the
driver's pass has it). -/
def trimGuardT (bl : BlM) (topo : List Nat) (_rev : RevM) : Option BlM :=
  walkC bl topo (HoonMap.put HoonMap.empty 0 []) kEmpty eEmpty

/-- The gate as the Nock has it, on its two arguments. -/
def trimGateT (blocks : BlM) (topo : List Nat) : Option BlM :=
  walkC blocks topo (HoonMap.put HoonMap.empty 0 []) kEmpty eEmpty

theorem trimGuardT_gate (bl : BlM) (topo : List Nat) (rev : RevM) : trimGuardT bl topo rev = trimGateT bl topo := rfl

/-- **`+trim-trace-hints` at the data structures of the Hoon IS the driver's pass**, on blocks of the mold. -/
theorem trimGuardT_eq (b : BlM) (topo : List Nat) (rev : RevM) (h : Opt.NoLti b) :
    trimGuardT b topo rev = Opt.trimGuard b topo rev := by
  unfold trimGuardT
  rw [walkC_rel b h]
  have e : tstOf (HoonMap.put HoonMap.empty 0 []) kEmpty eEmpty = (Opt.trimInit : Opt.TSt (TreapMap Hoon.mugF)) := by
    unfold tstOf Opt.trimInit
    rw [keepOf_empty, endsOf_empty]
  rw [e]
  show _ = (Opt.trimWalk b topo Opt.trimInit).map _
  refine congrArg (fun f => Option.map f (Opt.trimWalk b topo Opt.trimInit)) (funext fun r => ?_)
  cases r <;> rfl

end

end Link
end Formalization
