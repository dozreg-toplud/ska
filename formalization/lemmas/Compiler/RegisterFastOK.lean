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
is not an invariant of the reached states of this pill.  The user's fix
(2026-11-30, branch `dozreg/formalization-ska-hoon-lest`) types the path of
a `%fast` ovum as `(lest knot)`, so an empty path is a malformed ovum; track
P makes `RegsGood (regOfP st.jets)` an invariant of the reached states on
that pill (`HaltLeaves16.regs`).  `RegFastOK RegsGood` is not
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

/-- **Registrations as `+register-fast` needs them**: four jugs, the paths
of `root` and `batt` not empty, the socks of `core` tidy cells. -/
def RegsGood (r : Noun) : Prop :=
  ∃ root core batt arms new, r = C root (C core (C batt (C arms new))) ∧
    (∀ a ∈ [root, core, batt, arms], IsMap mugF a ∧ ∀ k s, Get a k s → IsSet mugF s) ∧
    JugCells root ∧ JugCells batt ∧
    ∀ k s x v, Get core k s → Get (toMap s) x v → ∃ c d, x = C c.toNoun d ∧ TidyC c d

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
