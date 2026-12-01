module

public import core.Nock
public import core.Cue
public import core.Pill

@[expose] public section

namespace Formalization
namespace Ska

open Nock

abbrev Slot : Noun -> Noun -> Noun -> Prop := Fas
abbrev Edit : Noun -> Noun -> Noun -> Noun -> Prop := Hax

def Pull (core : Noun) (axis : Nat) (arm : Noun) : Prop :=
  Nock core (T3 9 (A axis) (T2 0 (A 1))) arm

def Slam (gate sam out : Noun) : Prop :=
  ∃ battery bunt context,
    gate = C battery (C bunt context) ∧
    Pull (C battery (C sam context)) 2 out

/-- `out` is the product of slamming `gate` with sample `sam`, where `gate`
comes from `.*(core [%9 arm_axis %0 inner_axis])`
-/
def SlamAt (inner_axis arm_axis : Nat) (core sam out : Noun) : Prop :=
  ∃ gate,
    Nock core (T3 9 (A arm_axis) (T2 0 (A inner_axis))) gate ∧
    Slam gate sam out

def steel : Nat := 0x6c65657473     -- %steel
def full : Nat := 0x6c6c7566        -- %full
def fast : Nat := 0x74736166        -- %fast

def axPoke  : Nat := 23             -- poke             [9 23 0 1]
def axInner : Nat := 7              -- ..^poke          [0 7]
def axEval  : Nat := 3              -- ..eval-top
def axTop   : Nat := 22             -- eval-top         [9 22 0 3]
def axMook  : Nat := 191            -- eval-mook        [9 191 0 3]
def axQua   : Nat := 2097151        -- %qua, ..mock
def axMock  : Nat := 1406           -- mock             [9 1.406 0 2.097.151]
def axTwo   : Nat := 8388607        -- %two, ..cue
def axCue   : Nat := 48814          -- cue              [9 48.814 0 8.388.607]

def folLife : Noun := (T3 2 (T2 0 (A 3)) (T2 0 (A 2)))  -- [2 [0 3] 0 2]

/-! ## Pill, arms of the core -/

/-- `core` is what the pill builds. -/
def FromPill (core : Noun) : Prop :=
  ∃ log, cue pill = some (T2 steel log) ∧ Nock log folLife core

/-- `(poke ovo)` on `core` returns `[prod core']`. -/
def Poke (core ovo prod core' : Noun) : Prop :=
  SlamAt 1 axPoke core ovo (C prod core')

/-- `(eval-top [s f] gul)` in `core` returns the tone `ton` and leaves
`core'`: the arm returns the inner core, which goes back in at `axInner`. -/
def Top (core s f gul ton core' : Noun) : Prop :=
  ∃ inner,
    SlamAt axEval axTop core (C (C s f) gul) (C ton inner) ∧
    Edit (A axInner) inner core core'

/-- `(eval-mook ton)` in `core` returns the toon `toon` and leaves `core'`. -/
def Mook (core ton toon core' : Noun) : Prop :=
  ∃ inner,
    SlamAt axEval axMook core ton (C toon inner) ∧
    Edit (A axInner) inner core core'

/-- The interpreter, rendered: `+eval-top`, then `+eval-mook` of its tone. -/
def Run (core s f gul toon core'' : Noun) : Prop :=
  ∃ ton core', Top core s f gul ton core' ∧ Mook core' ton toon core''

/-- `(mock [s f] gul)` returns `toon`, by the hoon.hoon inside `core`. -/
def Mock (core s f gul toon : Noun) : Prop :=
  SlamAt axQua axMock core (C (C s f) gul) toon

/-- `(cue jammed)` returns `cued`, by the hoon.hoon inside `core`. -/
def CueHoon (core jammed cued : Noun) : Prop :=
  SlamAt axTwo axCue core jammed cued

/-! ## The history of a core -/

/-- The pokes issued from outside: `[%full s f]` and `[%fast reset p]`.
A `%dire` poke is issued only by the interpreter itself, on the bells of the
code it runs (inside `Top`), never out of thin air. -/
def Outer (ovo : Noun) : Prop :=
  (∃ s f, ovo = T3 full s f) ∨ (∃ reset p, ovo = T3 fast reset p)

/-- `Reach core₀ core`: `core₀` can become `core`.
For now we assume no %jets pokes, which should be OK if we assume that all jets
are correct, and we already assume that in practice.  (The interpreter runs a
jetted function by its own code, which is the same thing only while no call
site was compiled against a jet's arguments.)

XX Maybe admit %jets pokes under condition that the given subject needs are
sound? But what would "sound" mean?..

`+eval-mook` is run only on a tone that `+eval-top` has just returned, as in
`Run`: rendering a `%meaf` trace frame pokes `%dire` at the bell in the frame,
so an arbitrary tone would be a `%dire` poke out of thin air.
-/
inductive Reach (core₀ : Noun) : Noun → Prop where
  | id : Reach core₀ core₀
  | poke {core ovo prod core'} :
      Reach core₀ core → Poke core ovo prod core' → Outer ovo →
      Reach core₀ core'
  | top {core s f gul ton core'} :
      Reach core₀ core → Top core s f gul ton core' →
      Reach core₀ core'
  | mook {core s f gul ton core' toon core''} :
      Reach core₀ core → Top core s f gul ton core' → Mook core' ton toon core'' →
      Reach core₀ core''

/-! ## The statements -/

/-- The pill holds the core. -/
def Loads : Prop :=
  ∃ core, FromPill core ∧ ∀ core', FromPill core' -> core' = core

/-- +cue implementation that we used to deserialize the pill matches the
implementation in the core built from that pill
-/
def CueCorrect : Prop :=
  ∀ core jammed cued,
    FromPill core → (cue jammed = some cued ↔ CueHoon core (A jammed) cued)

/-- SKA interpreter computes a result without a crash iff Nock does the same.
From Nock to SKA interpreter: any scry gate, as Nock didn't scry
From SKA interpreter to Nock: only if scry gate is `~`, as Nock can't scry
-/
def NockEquivalence : Prop :=
  ∀ core₀ core s f p gul,
    FromPill core₀ → Reach core₀ core →
    (Nock s f p → ∃ core', Top core s f gul (C (A 0) p) core') ∧
    ((∃ core', Top core s f (A 0) (C (A 0) p) core') → Nock s f p)

/-- Interpreting with SKA is equivalent to interpreting with +mock -/
def MockEquivalence : Prop :=
  ∀ core₀ core s f gul toon,
    FromPill core₀ → Reach core₀ core →
    (Mock core₀ s f gul toon ↔ ∃ core', Run core s f gul toon core')

/-- %full pokes halt for all subjects and cell formulas -/
def Halts : Prop :=
  ∀ core₀ core s f₁ f₂,
    FromPill core₀ → Reach core₀ core →
    ∃ prod core', Poke core (T3 full s (C f₁ f₂)) prod core'

def Full : Prop :=
  Loads ∧ CueCorrect ∧ NockEquivalence ∧ MockEquivalence ∧ Halts

end Ska
end Formalization
