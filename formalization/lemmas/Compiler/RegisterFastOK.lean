import lemmas.Compiler.RegisterFastShape
import lemmas.Compiler.PokeLinkRegTem
import lemmas.Ska.FolHalts

/-!
# `FastOK` as a fact about the pill's `+register-fast` (track F, Gaps 16)

`FastOK env RG` of `Ska/FolHalts.lean` is stated over `env.registerFast`.  For
registrations kept as nouns, with `env.registerFast` the pill's decoded run
(`registerFastP`), it follows from `RegFastOK RG`, a statement about the run
`regFastRun` of the gate alone (`fastOK_pill`, with `registerFastShape` for
the decoding).  `RegFastOK RG` is two facts: `RegFastKeep RG` (every return
keeps `RG`) and `RegFastRet RG` (the gate returns on tidy socks).

`RegsGood` is the predicate `RG` meant for it, as the Hoon reads the
registrations `[root core batt arms new]`: the four maps are jugs of sets
(`JugSets`), every path that `root` or `batt` lists is a cell (`JugElems
CellN`: not empty), and every sock that `core` lists is a tidy cell
(`JugElems TidyCell`).  Track P's invariant `RegsOK` is `RegCore` (path keys
in `core`) and the same facts (`regsGood_of_ok`).  `tools/hoon/fastok.hoon`
(2026-11-30, `runhoon.sh`): from the empty registrations, 35 runs of the gate
on tidy socks (root, child and grandchild registrations, partly known
products, hinted parents, every rejected clue and product) all return, and
every sock stored in `core` (and in `new`) is tidy; each of the three ways
out of `RegsGood` crashes the gate: an atom for `root` or for `core`, the
untidy sock `[[& &] 5]` in `core` (`+huge:so`), and the empty path in `root`
at a parent axis `7` (the `?>` of `+register-template`).  The last one is
reachable: a `%fast` poke with the empty path (the mold keeps it) puts `~` in
`batt`, and the next `%full` that registers a child of that core at axis `7`
crashes the compiler (`tools/hoon/fastempty.hoon`), so `RegsGood` of the jets
noun is not an invariant of the reached states of this pill.  The user's fix
(2026-11-30, branch `dozreg/formalization-ska-hoon-lest`) types the path of a
`%fast` ovum as `(lest knot)`, so an empty path is a malformed ovum; track P
makes `RegsGood (regOfP st.jets)` an invariant of the reached states on that
pill (`HaltLeaves16.regs`).

* **`registerTemplateP_regsGood`**: `+register-template` at a path that is a
  cell keeps `RegsGood`, given P's two open facts on its parts (`NormTidy`,
  `IdxSets`).
* **`regFast_keeps`**: `RegFastKeep RegsGood` from `NormTidy` and `IdxSets`:
  by `registerFast_out` (`RegisterFastShape.lean`, the kernel's abstract run
  of the gate with the call of `+register-template` summarized by the
  assumed entry `rfRtSumm`), every return of the gate is `[miss reg]` or
  `[miss reg']` with `reg'` a return of `+register-template` on `reg` at a
  cell path.
* `RegFastRet RegsGood` is not proved: the gate reads maps (`+has:by`,
  `+get:ju`, `+put:ju`, `+tap:in`, `+uni:in`), `+huge:so`, `+darn:so`,
  `+sane`, `+scot %ud` and the normalizing loop of `+register-template`, none
  of which an abstract run of shapes shows to return.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana FrameCall

/-- **Registrations as `+register-fast` needs them**: four jugs of sets, the
paths of `root` and `batt` cells (not empty), the socks of `core` tidy
cells. -/
def RegsGood (r : Noun) : Prop :=
  ∃ root core batt arms new, r = C root (C core (C batt (C arms new))) ∧
    JugSets root ∧ JugSets core ∧ JugSets batt ∧ JugSets arms ∧
    JugElems CellN root ∧ JugElems CellN batt ∧ JugElems TidyCell core

/-- Track P's `RegsOK` is `RegCore` and `RegsGood`. -/
theorem regsGood_of_ok {r : Noun} (h : RegsOK r) : RegsGood r := by
  obtain ⟨hc, root, co, batt, ar, nw, rfl, hR, hB, hA, hRc, hBc, hT⟩ := h
  exact ⟨_, _, _, _, _, rfl, hR, regCore_co hc, hB, hA, hRc, hBc, hT⟩

/-- **`+register-template` keeps `RegsGood`** at a path that is a cell, given
the two open facts on its parts (P's `NormTidy`, `IdxSets`). -/
theorem registerTemplateP_regsGood (hN : NormTidy) (hI : IdxSets) {pax tem clue reg out : Noun}
    (hne : CellN pax) (hr : RegsGood reg) (h : registerTemplateP pax tem clue reg = some out) :
    RegsGood out := by
  obtain ⟨root, co, batt, ar, nw, rfl, hR, hS, hB, hA, hRc, hBc, hT⟩ := hr
  rw [registerTemplateP_bat] at h
  rcases rtBat_out _ _ _ _ _ _ _ _ _ _ hS h with rfl | ⟨t, co', bt, ix, hn, hc, hi, ht⟩
  · exact ⟨_, _, _, _, _, rfl, hR, hS, hB, hA, hRc, hBc, hT⟩
  · have hT' := jugElems_put hS hT (hN _ _ _ _ _ _ hn) hc
    have hS' := jugSets_put hS hc
    have hA' := hI _ _ _ _ _ _ _ _ _ _ _ hA hi
    obtain ⟨c, d, rfl, -⟩ := hN _ _ _ _ _ _ hn
    rcases rtTail_out (r1 := root) (co := co') (r3 := batt) (ar := ix)
      (nw := C (C pax (C (C c.toNoun d) clue)) nw) _ (by simp [nock_exec]) ht with
      ⟨r1', hr1, rfl, -⟩ | ⟨r3', hr3, rfl⟩
    · obtain ⟨root', e⟩ := juPutF_sets_some (b := d) (c := pax) hR
      rw [rtRoot_run e] at hr1
      cases hr1
      exact ⟨_, _, _, _, _, rfl, jugSets_put hR e, hS', hB, hA', jugElems_put hR hRc hne e, hBc, hT'⟩
    · obtain ⟨bc, bd, rfl, e⟩ := rtBatt_run hB hr3
      exact ⟨_, _, _, _, _, rfl, hR, hS', jugSets_put hB e, hA', hRc, jugElems_put hB hBc hne e, hT'⟩

/-- **Every return of `+register-fast` keeps `RG`.** -/
def RegFastKeep (RG : Noun → Prop) : Prop :=
  ∀ h f r b r', RG r → regFastRun h f r = some (C (flag b) r') → RG r'

/-- **`+register-fast` returns on tidy socks at registrations in `RG`.** -/
def RegFastRet (RG : Noun → Prop) : Prop :=
  ∀ h f r, RG r → Tidy h → Tidy f → ∃ x, regFastRun h f r = some x

/-- **What the analysis asks of the pill's `+register-fast`**: every return
`[miss regs]` from registrations in `RG` has registrations in `RG`, and on
tidy socks at registrations in `RG` the gate returns. -/
def RegFastOK (RG : Noun → Prop) : Prop := RegFastKeep RG ∧ RegFastRet RG

/-- The battery `rfRtBat` that the run summarizes is the battery of P's cut. -/
theorem rfRtBat_eq : rfRtBat = rtBat := by kernel_rfl

/-- **The assumed entry of the run holds for `RegsGood`**: a return of
`+register-template` on the registrations `reg` of the base at a cell path. -/
theorem rfRt_holds (hN : NormTidy) (hI : IdxSets) {h f : Sock} {r : Noun} (hr : RegsGood r) :
    SummHolds (fun _ n => RegsGood n) (C register_fast.battery (C (C h.toNoun (C f.toNoun r)) ana))
      rfRtSumm := by
  intro s g x hs hg hev
  simp only [rfRtSumm, rfRtPre, rfReg, Frame.Ab.Gam, slotAtPath, Option.some.injEq] at hs hg
  obtain ⟨b0, t0, rfl, rfl, sm, an, rfl, ⟨pa, rest, rfl, ⟨a, b, rfl, -, -⟩, tm, rest2, rfl, -, cl, rg, rfl, -, hrg⟩,
    han⟩ := hs
  subst hg hrg han
  refine ⟨.pr 0, List.mem_singleton_self _, ?_⟩
  have e := nock_eq_some_iff.2 hev
  rw [rfRtBat_eq, ← registerTemplateP_bat] at e
  exact registerTemplateP_regsGood hN hI ⟨a, b, rfl⟩ hr e

/-- **`+register-fast` keeps `RegsGood`**, given P's two open facts on the
parts of `+register-template`. -/
theorem regFast_keeps (hN : NormTidy) (hI : IdxSets) : RegFastKeep RegsGood := by
  intro h f r b r' hr e
  obtain ⟨b', hx⟩ := registerFast_out (rfRt_holds hN hI hr) e
  rcases hx with e' | ⟨y, e', hy⟩
  · simp only [Noun.cell.injEq] at e'
    rw [e'.2]; exact hr
  · simp only [Noun.cell.injEq] at e'
    rw [e'.2]; exact hy

/-- `RegFastOK RegsGood` from its open half `RegFastRet` and P's two facts. -/
theorem regFastOK_of (hN : NormTidy) (hI : IdxSets) (hR : RegFastRet RegsGood) : RegFastOK RegsGood :=
  ⟨regFast_keeps hN hI, hR⟩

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
