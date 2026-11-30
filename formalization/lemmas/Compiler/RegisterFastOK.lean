import lemmas.Compiler.RegisterFastShape
import lemmas.Ska.FolHalts

/-!
# `FastOK` as a fact about the pill's `+register-fast` (track F, Gaps 16)

`FastOK env RG` of `Ska/FolHalts.lean` is stated over `env.registerFast`.  For
registrations kept as nouns, with `env.registerFast` the pill's decoded run
(`registerFastP`), it follows from `RegFastOK RG`, a statement about the run
`regFastRun` of the gate alone (`fastOK_pill`, with `registerFastShape` for
the decoding).

`RegsGood` is the predicate `RG` meant for it, as the Hoon reads the
registrations `[root core batt arms new]`: the four jugs are `+by` maps of
`+in` sets, every path that `root` or `batt` lists is not empty, and every
sock that `core` lists is a tidy cell.  `tools/hoon/fastok.hoon` (2026-11-30,
`runhoon.sh`): from the empty registrations, 35 runs of the gate on tidy socks
(root, child and grandchild registrations, partly known products, hinted
parents, every rejected clue and product) all return, and every sock stored
in `core` (and in `new`) is tidy; each of the three ways out of `RegsGood`
crashes the gate: an atom for `root` or for `core`, the untidy sock
`[[& &] 5]` in `core` (`+huge:so`), and the empty path in `root` at a parent
axis `7` (the `?>` of `+register-template`).  The last one is reachable: a
`%fast` poke with the empty path (the mold keeps it) puts `~` in `batt`, and
the next `%full` that registers a child of that core at axis `7` crashes
the compiler (`tools/hoon/fastempty.hoon`), so `RegsGood` of the jets noun
is not an invariant of the reached states until the Hoon rejects or skips
empty paths.  `RegFastOK RegsGood` is not
proved: the gate reads maps (`+has:by`, `+get:ju`, `+put:ju`, `+tap:in`,
`+uni:in`), `+huge:so`, `+darn:so`, `+sane`, `+scot %ud` and the normalizing
loop of `+register-template`, none of which an abstract run of shapes
(`registerFastShape`) shows to return.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

/-- The paths of a jug's sets: every element of every set is a cell. -/
def JugCells (a : Noun) : Prop := ∀ k s x v, Get a k s → Get (toMap s) x v → ∃ y z, x = C y z

/-- **The jugs of registrations as `+register-fast` reads them**: four `+by`
maps of `+in` sets, the socks of `core` tidy cells.  An invariant of the
reached states for track P to prove (`RegCore` and the guard `RegsMaps` of
`jetsOfP` widened to it). -/
def RegsJugs (r : Noun) : Prop :=
  ∃ root core batt arms new, r = C root (C core (C batt (C arms new))) ∧
    (∀ a ∈ [root, core, batt, arms], IsMap mugF a ∧ ∀ k s, Get a k s → IsSet mugF s) ∧
    ∀ k s x v, Get core k s → Get (toMap s) x v → ∃ c d, x = C c.toNoun d ∧ TidyC c d

/-- **The paths of `root` and `batt` are not empty.**  NOT an invariant of
the reached states with the Hoon as it is: a `%fast` poke with the empty path
puts `~` in `batt` (`tools/hoon/fastempty.hoon`).  It becomes one when the
Hoon rejects or skips empty paths. -/
def RegsPaths (r : Noun) : Prop :=
  ∀ root core batt arms new, r = C root (C core (C batt (C arms new))) → JugCells root ∧ JugCells batt

/-- **Registrations as `+register-fast` needs them**: `RegsJugs` and `RegsPaths`. -/
def RegsGood (r : Noun) : Prop := RegsJugs r ∧ RegsPaths r

/-- **What the analysis asks of the pill's `+register-fast`**: every return
`[miss regs]` from registrations in `RG` has registrations in `RG`, and on
tidy socks at registrations in `RG` the gate returns. -/
def RegFastOK (RG : Noun → Prop) : Prop :=
  (∀ h f r b r', RG r → regFastRun h f r = some (C (flag b) r') → RG r') ∧
  ∀ h f r, RG r → Tidy h → Tidy f → ∃ x, regFastRun h f r = some x

theorem registerFastP_some {h f : Sock} {r : Noun} {p : Bool × Noun} (e : registerFastP h f r = some p) :
    regFastRun h f r = some (C (flag p.1) p.2) := by
  unfold registerFastP at e
  split at e
  · rename_i hx
    cases e
    exact Classical.choose_spec hx
  · cases e

/-- **`FastOK` from the pill's gate**: for every `Env Noun` whose
`registerFast` is the pill's decoded run. -/
theorem fastOK_pill {RG : Noun → Prop} (hR : RegFastOK RG) (env : Env Noun)
    (he : env.registerFast = registerFastP) : FastOK env RG := by
  refine ⟨fun h f r p hr e => ?_, fun h f r hr hh hf => ?_⟩
  · rw [he] at e
    exact hR.1 h f r p.1 p.2 hr (registerFastP_some e)
  · rw [he]
    obtain ⟨x, hx⟩ := hR.2 h f r hr hh hf
    obtain ⟨b, r', rfl⟩ := registerFastShape h f r x hx
    have hp : ∃ p : Bool × Noun, regFastRun h f r = some (C (flag p.1) p.2) := ⟨(b, r'), hx⟩
    simp [registerFastP, dif_pos hp]

end Compiler
end Formalization
