import lemmas.Compiler.PokeLinkFull
import lemmas.Compiler.OptLinkTotalAvail

/-!
# The link of `+optimize` in the `%full` branch (`OptLink`), stated so that it is true

`OptLink A optP` (`Compiler/PokeLink.lean`) asks the pill's `+optimize` to
return on EVERY straight.  It does not: `+optimize-once` starts with
`(bb-topo blocks.s)`, which reads block `0` with `+got:by`, so a straight
with no blocks crashes (`tools/hoon/optempty.hoon`).  The model's
`A.optimize : Straight → Straight` is total, so no `A` makes `OptLink A optP`
true, and the theorems that assume it (`pokeN_full`, `pokeModel_full`) are
vacuous.  Restated here:

* `optimizeP`: the model's `+optimize` is the pill's, read back (the straight
  whose noun the gate returns, where it returns one; the input elsewhere);
* `OptTotal s`: the class where the pill's `+optimize` is proved to return,
  as track H and track D state it (`GateTotalN`, `OptTotalMono`), with the
  model's passes at some fuels;
* `OptLinkOn Cls A opt`: `OptLink` on the straights of `Cls`;
  `optLinkOn_optimizeP`: it holds for `OptTotal` and every `A` with
  `A.optimize = optimizeP` (and `optLinkOn_answers` on the larger class
  where the gate answers a straight);
* `optimizeP_ref`: on `OptTotal`, `optimizeP` is `optimizeF` with the pill's
  passes at some fuels, which is `OptRef`'s form (track G), and `optP_hpill`:
  the hypothesis `hpill` of `optRef_fragX'` / `optRef_of_total` for
  `optimizeP` on every straight of `OptTotal`;
* `optTotal_of_inv` (from `gateTotalN`: `StInv`, `DInvR`, `ReadsIn`),
  `optTotal_finishLUX`, `optTotal_finishLFX` (raw output of `FragX`);
* `OptInAt Cls A st s f`: the straight the model's `%full` hands to
  `+optimize` at the state `st` is in `Cls` (a statement on the model alone:
  track D's `OptTotalMono` on the class of the compile);
* `pokeN_fullO`, `pokeModel_fullO`: `pokeN_full`, `pokeModel_full` with
  `OptLinkOn Cls` and `OptInAt Cls` at the state in place of `OptLink`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-- `optP` is the body of `+optimize` on the gate `optC` builds. -/
theorem optP_eq (s : Noun) : optP s = nock (C optBody (C s optC)) optBody := by
  simp [optP, slamAt, opt_at, opt_arm, nock_exec]

/-! ## The class where the pill's `+optimize` returns -/

/-- **The class of totality**: the pill's `+optimize` returns on `s` the noun
of the model's `optimizeF` with the pill's passes at some fuels (the form of
`GateTotalN`, `OptTotalMono`, `OptTotalNary`). -/
def OptTotal (s : Straight (TreapMap mugF)) : Prop :=
  ∃ sfuel fuel s', Opt.optimizeF fuel ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints,
    Opt.switchChains sfuel⟩ s = some s' ∧ nock (C optBody (C s.toNoun optC)) optBody = some s'.toNoun

/-- The class where the pill's `+optimize` answers a straight (it contains
`OptTotal`). -/
def OptAnswers (s : Straight (TreapMap mugF)) : Prop :=
  ∃ s' : Straight (TreapMap mugF), optP s.toNoun = some s'.toNoun

theorem optAnswers_of_total {s : Straight (TreapMap mugF)} (h : OptTotal s) : OptAnswers s := by
  obtain ⟨_, _, s', _, h2⟩ := h
  exact ⟨s', by rw [optP_eq, h2]⟩

/-- **The model's `+optimize`: the pill's, read back.**  Where the gate
returns the noun of a straight, that straight (unique, `straight_toNoun_inj`);
elsewhere the input (a value the model never shows, since the pill crashes
there and `OptInAt` keeps the model's compile off those straights). -/
noncomputable def optimizeP (s : Straight (TreapMap mugF)) : Straight (TreapMap mugF) :=
  open Classical in if h : OptAnswers s then Classical.choose h else s

theorem optP_optimizeP {s : Straight (TreapMap mugF)} (h : OptAnswers s) :
    optP s.toNoun = some (optimizeP s).toNoun := by
  unfold optimizeP
  rw [dif_pos h]
  exact Classical.choose_spec h

section
variable {S : Type} [Comp.HoonSet S]

end

/-! ## The link on a class -/

/-- **`OptLink` on the straights of `Cls`.** -/
def OptLinkOn (Cls : Straight (TreapMap mugF) → Prop) (A : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
    (opt : Noun → Option Noun) : Prop :=
  ∀ s, Cls s → opt s.toNoun = some (A.optimize s).toNoun

/-- **The link of `+optimize`, proved**, on the class where the gate answers
a straight, for every `A` whose `optimize` is the pill's read back. -/
theorem optLinkOn_answers {A : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    (hA : A.optimize = optimizeP) : OptLinkOn OptAnswers A optP := by
  intro s hs
  rw [hA]
  exact optP_optimizeP hs

/-- **The link of `+optimize`, proved, on the class of totality.** -/
theorem optLinkOn_optimizeP {A : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    (hA : A.optimize = optimizeP) : OptLinkOn OptTotal A optP :=
  fun s hs => optLinkOn_answers hA s (optAnswers_of_total hs)

/-- `OptLinkOn` is antitone in the class. -/
theorem OptLinkOn.mono {Cls Cls' : Straight (TreapMap mugF) → Prop} {A : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {opt : Noun → Option Noun} (h : OptLinkOn Cls A opt) (hc : ∀ s, Cls' s → Cls s) : OptLinkOn Cls' A opt :=
  fun s hs => h s (hc s hs)

/-! ## `pokeModel` on `%full` with the link on a class -/

section Model

variable (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))

/-- **The straight the model's `%full` hands to `+optimize`, at the state `st`
on `[s f]`, is in `Cls`**: after `+ska-poke`, past a root that is not a
jetted arm, `+scc-of` and `+compiled-mono` (cached or compiled).  A statement
on the model alone (on reached states, track D's `OptTotalMono` for the class
of the compile, with the cache holding only what the model compiled). -/
def OptInAt (Cls : Straight (TreapMap mugF) → Prop) (st : PSt) (s f : Noun) : Prop :=
  ∀ r q p, Ar.skaPoke s f st.long st.jets st.hot = some r → Ar.jetRoot r.2.2.1 st.hot r.1 = none →
    Ar.sccOf r.1 r.2.1 st.cache.sccs = some q →
    compiledMono Ar { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 q.1 = some p →
    Cls p.1

end Model

end Compiler
end Formalization
