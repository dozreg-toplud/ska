import proofs.Sound.Optimizer.OptTopo

/-!
# `+trim-trace-hints`

The pass (`+trim-trace-hints` of `nock-compilation.hoon`) drops the ops of trace frames that nothing can observe.
A frame of the trace is named by the op that pushes it: its `site`, the label of the block and the place of the op
in the body.  Line by line:

1. The walk (`trimWalk`, one block: `trimStep`) goes over `topo` with three values: `stk`, the frames open at the
   start of each block that some walked block jumps to (innermost first; block `0` starts with none), `keep`, the
   frames that stay, and `ends`, for every pop the frame it ends.  A block with no entry in `stk` is passed over.
2. The body (`trimBody`): a push (`%htp`, `%hmp`, `%hcp`) puts its site on the stack, and an `%htp` of a tag other
   than `%spot` and `%mean` stays; a pop (`%hte`) takes the top off and records it in `ends`, and on an empty stack
   the pass gives up (the frame is not this function's); any other op that is not `pole-not-crashing` makes every
   open frame stay.  The four kinds of ops are `trimKind`.
3. A terminator that is not `%clq`, `%eqq`, `%brz`, `%hop` makes every frame open at the end stay.
4. The jumps (`trimJumps`): a target with no stack yet takes the stack at the end; one that has a stack of another
   length makes the pass give up; where the two stacks hold another site at one depth, both sites stay
   (`keepDiff`).
5. The result (`trimRun`, `trimOps`): in every block that the walk gave a stack, the pushes whose site does not
   stay and the pops whose recorded frame does not stay are dropped.  Every block keeps its parameters and end.

`trimTraceHints` returns `none` where the Hoon crashes (`got` of a label of `topo` that is not a block), and its
input where the pass gives up.  It has an argument `rev` that it does not read (`+optimize-once` no longer hands
it over; the type of the trim pass of `Passes` has it).  The driver's pass `trimGuard` is the same function.

## What preservation needs

No invariant of the blocks: `trim_keeps` (`OptTrimSim.lean`) takes a `topo` with `TopoOK` only.  The walk itself
follows the frames that the interpreter pushes and pops: at run time the frames this function pushed are the sites
of the walk's stack, up to sites that stay (`SameKept`: two ways into a block may bring another site at one depth,
and then both stay).  The facts of the walk at the values it returns are `TrimOK` (`OptTrimWalk.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- `site`: the op that pushes a frame, `[o i]`. -/
abbrev Site := Nat × Nat

/-- `keep`: the frames that stay, as a test. -/
abbrev Keep := Site → Bool

/-- `ends`: for a pop, the frame it ends. -/
abbrev Ends := Site → Option Site

/-- `(~(put in keep) s)`. -/
def Keep.put (k : Keep) (s : Site) : Keep := fun s' => k s' || decide (s' = s)

/-- `(~(gas in keep) g)`. -/
def Keep.gas (k : Keep) (g : List Site) : Keep := fun s' => k s' || decide (s' ∈ g)

/-- `(~(put by ends) s v)`. -/
def Ends.put (e : Ends) (s v : Site) : Ends := fun s' => if s' = s then some v else e s'

/-- `pole-not-crashing`. -/
def notCrashing : Pole → Bool
  | Pole.imm _ _ | Pole.mov _ _ | Pole.con _ _ _ | Pole.hed _ _ | Pole.tal _ _ | Pole.hsp _ _
  | Pole.hse _ _ | Pole.hdp _ _ _ | Pole.hde _ _ _ | Pole.htp _ _ _ | Pole.hmp _ _ _ | Pole.hcp _ _
  | Pole.hte | Pole.equ _ _ => true
  | _ => false

/-- The terminators after which open frames need not stay: `?(%clq %eqq %brz %hop)`. -/
def finQuiet : Termin → Bool
  | Termin.clq _ _ _ | Termin.eqq _ _ _ _ | Termin.brz _ _ _ | Termin.hop _ => true
  | _ => false

/-- What an op is to the walk: a push (with whether its frame stays whatever is open at it), a pop, an op that
cannot crash, an op that can. -/
inductive TOp
  | push (stay : Bool)
  | pop
  | quiet
  | loud
  deriving DecidableEq

/-- The kind of an op, in the order of the tests of the Hoon. -/
def trimKind : Pole → TOp
  | Pole.htp n _ _ => TOp.push (!(decide (n = TraceTag.spot) || decide (n = TraceTag.mean)))
  | Pole.hmp _ _ _ => TOp.push false
  | Pole.hcp _ _ => TOp.push false
  | Pole.hte => TOp.pop
  | op => if notCrashing op then TOp.quiet else TOp.loud

/-- The state of the walk. -/
structure TSt (Map : Type → Type) where
  stk : Map (List Site)
  keep : Keep
  ends : Ends

/-- The inner `|-` over a body: the stack at its end, `keep` and `ends`; `none` where a pop finds no frame. -/
def trimBody (o : Nat) : Nat → List Pole → List Site → Keep → Ends → Option (List Site × Keep × Ends)
  | _, [], g, keep, ends => some (g, keep, ends)
  | i, op :: body, g, keep, ends =>
    match trimKind op with
    | TOp.push stay => trimBody o (i + 1) body ((o, i) :: g) (if stay then keep.put (o, i) else keep) ends
    | TOp.pop =>
      match g with
      | [] => none
      | s :: g' => trimBody o (i + 1) body g' keep (ends.put (o, i) s)
    | TOp.quiet => trimBody o (i + 1) body g keep ends
    | TOp.loud => trimBody o (i + 1) body g (keep.gas g) ends

/-- The `|-` over two stacks of one length: where they hold another site at one depth, both stay. -/
def keepDiff : List Site → List Site → Keep → Keep
  | a :: as, c :: cs, keep => keepDiff as cs (if a = c then keep else (keep.put a).put c)
  | _, _, keep => keep

/-- The `|-` over the jumps of a terminator: `none` where a target has a stack of another length. -/
def trimJumps (g : List Site) : List Jmp → Map (List Site) → Keep → Option (Map (List Site) × Keep)
  | [], stk, keep => some (stk, keep)
  | j :: js, stk, keep =>
    match HoonMap.get stk j.there with
    | none => trimJumps g js (HoonMap.put stk j.there g) keep
    | some had => if had.length = g.length then trimJumps g js stk (keepDiff had g keep) else none

/-- One label of the walk: `none` where the Hoon crashes, `some none` where the pass gives up. -/
def trimStep (bl : Map Blob) (o : Nat) (s : TSt Map) : Option (Option (TSt Map)) :=
  match HoonMap.get s.stk o with
  | none => some (some s)
  | some top =>
    (HoonMap.get bl o).bind fun b =>
      match trimBody o 0 b.body top s.keep s.ends with
      | none => some none
      | some (g, keep, ends) =>
        match trimJumps g (getJmps b.fin) s.stk (if finQuiet b.fin then keep else keep.gas g) with
        | none => some none
        | some (stk, keep) => some (some ⟨stk, keep, ends⟩)

/-- What follows one label of the walk: a crash stays a crash, a walk that gave up stays given up. -/
def stepThen (r : Option (Option (TSt Map))) (k : TSt Map → Option (Option (TSt Map))) :
    Option (Option (TSt Map)) :=
  match r with
  | none => none
  | some none => some none
  | some (some s) => k s

theorem stepThen_eq_some {r : Option (Option (TSt Map))} {k : TSt Map → Option (Option (TSt Map))} {s : TSt Map} :
    stepThen r k = some (some s) ↔ ∃ s1, r = some (some s1) ∧ k s1 = some (some s) := by
  rcases r with _ | _ | s1
  · exact ⟨fun h => (by cases h), fun h => (by obtain ⟨_, h, _⟩ := h; cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by obtain ⟨_, h, _⟩ := h; cases h)⟩
  · exact ⟨fun h => ⟨s1, rfl, h⟩, fun h => by obtain ⟨_, h, hk⟩ := h; cases h; exact hk⟩

/-- The walk over `topo`. -/
def trimWalk (bl : Map Blob) : List Nat → TSt Map → Option (Option (TSt Map))
  | [], s => some (some s)
  | o :: walk, s => stepThen (trimStep bl o s) (trimWalk bl walk)

/-- The test of the last `|-`: the op at a site goes. -/
def trimDrops (keep : Keep) (ends : Ends) (s : Site) (op : Pole) : Bool :=
  match trimKind op with
  | TOp.push _ => !keep s
  | TOp.pop =>
    match ends s with
    | none => false
    | some e => !keep e
  | _ => false

/-- The last `|-`: a body without the ops that go. -/
def trimOps (keep : Keep) (ends : Ends) (o : Nat) : Nat → List Pole → List Pole
  | _, [] => []
  | i, op :: ops =>
    if trimDrops keep ends (o, i) op then trimOps keep ends o (i + 1) ops
    else op :: trimOps keep ends o (i + 1) ops

/-- The gate of the `+urn:by`: a block that the walk reached, without the ops that go. -/
def trimBlob (s : TSt Map) (o : Nat) (b : Blob) : Blob :=
  if (HoonMap.get s.stk o).isSome then { b with body := trimOps s.keep s.ends o 0 b.body } else b

theorem trimOps_mem (keep : Keep) (ends : Ends) (o : Nat) {p : Pole} : ∀ (ops : List Pole) (i : Nat),
    p ∈ trimOps keep ends o i ops → p ∈ ops
  | [], _, h => h
  | op :: ops, i, h => by
    unfold trimOps at h
    split at h
    · exact List.mem_cons_of_mem _ (trimOps_mem keep ends o ops (i + 1) h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (trimOps_mem keep ends o ops (i + 1) h)

theorem trimBlob_fin (s : TSt Map) (o : Nat) (b : Blob) : (trimBlob s o b).fin = b.fin := by
  unfold trimBlob; split <;> rfl

theorem trimBlob_mem (s : TSt Map) (o : Nat) (b : Blob) {p : Pole} (h : p ∈ (trimBlob s o b).body) : p ∈ b.body := by
  unfold trimBlob at h
  split at h
  · exact trimOps_mem _ _ _ _ _ h
  · exact h

/-- The start of the walk: block `0` with no open frame. -/
def trimInit : TSt Map := ⟨HoonMap.put HoonMap.empty 0 [], fun _ => false, fun _ => none⟩

section
variable [MapKeys Map]

/-- `+urn:by`: every block through `trimBlob`. -/
def trimRun (bl : Map Blob) (s : TSt Map) : Map Blob :=
  (MapKeys.keys bl).foldl (fun acc o =>
    match HoonMap.get bl o with
    | some b => HoonMap.put acc o (trimBlob s o b)
    | none => acc) bl

/-- `+trim-trace-hints`.  The argument `rev` is not read: the Hoon of `+optimize-once` no longer hands it over,
and the type of the trim pass of `Passes` has it. -/
def trimTraceHints (bl : Map Blob) (topo : List Nat) (_rev : Map (List Nat)) : Option (Map Blob) :=
  (trimWalk bl topo trimInit).map fun r =>
    match r with
    | none => bl
    | some s => trimRun bl s

/-- **The trim pass of the driver**: `+trim-trace-hints` (the name of the pass under its guard, which the new
algorithm has inside: it gives up where the frames do not pair). -/
def trimGuard (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) : Option (Map Blob) :=
  trimTraceHints bl topo rev

theorem trimGuard_eq : (trimGuard : Map Blob → List Nat → Map (List Nat) → Option (Map Blob)) = trimTraceHints := rfl

end

/-! ## The stack along a body -/

/-- An op on the stack of open frames. -/
def stkOp (s : Site) (g : List Site) : TOp → Option (List Site)
  | TOp.push _ => some (s :: g)
  | TOp.pop =>
    match g with
    | [] => none
    | _ :: g' => some g'
  | _ => some g

/-- The stack along a body from place `i`. -/
def stkBody (o : Nat) : Nat → List Pole → List Site → Option (List Site)
  | _, [], g => some g
  | i, op :: body, g => (stkOp (o, i) g (trimKind op)).bind fun g' => stkBody o (i + 1) body g'

theorem stkBody_append (o : Nat) : ∀ (l1 l2 : List Pole) (i : Nat) (g : List Site),
    stkBody o i (l1 ++ l2) g = (stkBody o i l1 g).bind fun g' => stkBody o (i + l1.length) l2 g'
  | [], l2, i, g => by simp [stkBody]
  | op :: l1, l2, i, g => by
    simp only [List.cons_append, stkBody, List.length_cons]
    cases stkOp (o, i) g (trimKind op) with
    | none => rfl
    | some g' =>
      simp only [Option.bind_some]
      rw [stkBody_append o l1 l2 (i + 1) g']
      have e : i + 1 + l1.length = i + (l1.length + 1) := by omega
      rw [e]

/-- Two stacks that agree up to sites that stay: at every depth the same site, or two sites that both stay. -/
def SameKept (keep : Keep) : List Site → List Site → Prop
  | [], [] => True
  | a :: as, c :: cs => (a = c ∨ (keep a = true ∧ keep c = true)) ∧ SameKept keep as cs
  | _, _ => False

theorem SameKept.refl (keep : Keep) : ∀ g : List Site, SameKept keep g g
  | [] => trivial
  | _ :: g => ⟨Or.inl rfl, SameKept.refl keep g⟩

theorem SameKept.mono {keep keep' : Keep} (hk : ∀ s, keep s = true → keep' s = true) :
    ∀ {a c : List Site}, SameKept keep a c → SameKept keep' a c
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.imp id fun h => ⟨hk _ h.1, hk _ h.2⟩, SameKept.mono hk h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- What the walk has made sure of at one op, at the stack in front of it. -/
def OpOK (keep : Keep) (ends : Ends) (s : Site) (gm : List Site) (op : Pole) : Prop :=
  match trimKind op with
  | TOp.push stay => stay = true → keep s = true
  | TOp.pop => ∃ e g', gm = e :: g' ∧ ends s = some e
  | TOp.quiet => True
  | TOp.loud => ∀ e ∈ gm, keep e = true

/-- **What the walk has made sure of at one block**: a stack at its start that the body takes to a stack at its
end; every op as `OpOK`; behind a terminator that may crash or leave, every open frame stays; every jump target has
a stack that agrees with the one at the end up to sites that stay. -/
def BlockOK (s : TSt Map) (o : Nat) (b : Blob) : Prop :=
  ∃ top g, HoonMap.get s.stk o = some top ∧ stkBody o 0 b.body top = some g ∧
    (∀ pre op rest gm, b.body = pre ++ op :: rest → stkBody o 0 pre top = some gm →
      OpOK s.keep s.ends (o, pre.length) gm op) ∧
    (finQuiet b.fin = false → ∀ e ∈ g, s.keep e = true) ∧
    ∀ j ∈ getJmps b.fin, ∃ had, HoonMap.get s.stk j.there = some had ∧ SameKept s.keep had g

/-- **The facts of the walk** at the state it returns. -/
def TrimOK (bl : Map Blob) (s : TSt Map) : Prop :=
  HoonMap.get s.stk 0 = some [] ∧ ∀ o b, Reach bl o → HoonMap.get bl o = some b → BlockOK s o b

end Opt
end SkaModel
end Formalization
