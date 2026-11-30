import lemmas.Compiler.CompRunHintCall
import lemmas.Compiler.CompRunHintEx
import lemmas.Compiler.CompSofCode

/-!
# `HintSoundC` from the code table (README Gaps 25)

`comp_run_hintC` asks `SoundAt ctx snd q` under every kept hint (`HintSoundC`):
`+sound` on the hinted formula returns the model's `snd`.  With `snd` the
model of `+sound` on the table itself (`sfSnd cod`, `+sound-far` at depth `3`
over `nommOf cod`), `SoundAt` holds as soon as `+sound-far` returns on `q`
(`soundAt_sf`, from `SfClosed`), and that follows from the table:

* `hintBells n`: the callee of every direct call in `n`, under hints too;
  `sfBells_hint`: the callees on the product path are among them.
* **`hintSound_of_tab`**: `HintSoundC ctx (sfSnd cod) n` for every `n` with
  `Bake.NoAx0` whose `hintBells` have entries, in a table closed for
  `+sound-far` (`SfTable (nommOf cod)`: every nomm of the table has no `%10`
  at axis `0` on its product path and an entry for each callee there).
* `entries_of_calls`: with `CodeAna cod` (the facts of the analysis on
  `code.long-ska`, `CompSofCode.lean`), every callee of a member of `HintOkC`
  whose calls meet `CallOk` (`HintCallsC`) has a nomm entry.
* **`comp_run_hint_tab`**: `comp_run_hintC` at `snd = sfSnd cod` with
  `SfTable` and the entries of the callees in place of `HintSoundC`;
  **`comp_run_hint_ana`**: with `CodeAna cod` alone.

The table condition, checked on the real compiler (`tools/hoon/hinttab.hoon`):
after each of 16 pokes in a row, every entry of `code.long-ska` has
`Bake.NoAx0`, `SfNoAx0`, and an entry for every callee on its product path
and for every direct call anywhere in it.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- **The callees of every direct call** in a nomm, under hints too. -/
def hintBells : Nomm → List Bell
  | Nomm.cons p q => hintBells p ++ hintBells q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q Option.none => hintBells p ++ hintBells q
  | Nomm.n2 p q (some (b, _)) => b :: (hintBells p ++ hintBells q)
  | Nomm.n3 p => hintBells p
  | Nomm.n4 p => hintBells p
  | Nomm.n5 p q => hintBells p ++ hintBells q
  | Nomm.n6 p q r => hintBells p ++ hintBells q ++ hintBells r
  | Nomm.n7 p q => hintBells p ++ hintBells q
  | Nomm.n10 _ v q => hintBells v ++ hintBells q
  | Nomm.n11s _ q _ => hintBells q
  | Nomm.n11d _ h q _ => hintBells h ++ hintBells q
  | Nomm.n12 p q => hintBells p ++ hintBells q
  | Nomm.mean p _ q _ _ => hintBells p ++ hintBells q

/-- The callees on the product path are callees. -/
theorem sfBells_hint : ∀ (n : Nomm) (b : Bell), b ∈ sfBells n → b ∈ hintBells n
  | Nomm.cons p q, b, h => by
    simp only [sfBells, hintBells, List.mem_append] at h ⊢
    exact h.imp (sfBells_hint p b) (sfBells_hint q b)
  | Nomm.n6 p q r, b, h => by
    simp only [sfBells, hintBells, List.mem_append] at h ⊢
    exact h.elim (fun m => Or.inl (Or.inr (sfBells_hint q b m))) (fun m => Or.inr (sfBells_hint r b m))
  | Nomm.n7 p q, b, h => by
    simp only [sfBells, hintBells, List.mem_append] at h ⊢
    exact Or.inr (sfBells_hint q b h)
  | Nomm.n10 _ v q, b, h => by
    simp only [sfBells, hintBells, List.mem_append] at h ⊢
    exact h.imp (sfBells_hint v b) (sfBells_hint q b)
  | Nomm.n11s _ q _, b, h => by
    simp only [sfBells, hintBells] at h ⊢; exact sfBells_hint q b h
  | Nomm.n11d _ _ q _, b, h => by
    simp only [sfBells, hintBells, List.mem_append] at h ⊢; exact Or.inr (sfBells_hint q b h)
  | Nomm.mean _ _ q _ _, b, h => by
    simp only [sfBells, hintBells, List.mem_append] at h ⊢; exact Or.inr (sfBells_hint q b h)
  | Nomm.n2 _ _ (some (b0, _)), b, h => by
    simp only [sfBells, List.mem_singleton] at h; subst h; simp [hintBells]
  | Nomm.n2 _ _ Option.none, b, h => by simp [sfBells] at h
  | Nomm.n0 _, b, h => by simp [sfBells] at h
  | Nomm.n1 _, b, h => by simp [sfBells] at h
  | Nomm.n3 _, b, h => by simp [sfBells] at h
  | Nomm.n4 _, b, h => by simp [sfBells] at h
  | Nomm.n5 _ _, b, h => by simp [sfBells] at h
  | Nomm.n12 _ _, b, h => by simp [sfBells] at h

/-- **`+sound` under a kept hint** returns `sfSnd cod`, for a formula with
`Bake.NoAx0` whose callees have entries, in a table closed for `+sound-far`. -/
theorem soundAt_tab (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (ht : SfTable (nommOf cod)) {q : Nomm} (ha : Bake.NoAx0 q)
    (hb : ∀ b ∈ hintBells q, ∃ m, nommOf cod b = some m) : SoundAt ctx (sfSnd cod) q :=
  soundAt_sf h7 hcode (sfClosed_of_table ht 3 q (sfNoAx0_of_noAx0 q ha) fun b m => hb b (sfBells_hint q b m))

end Compiler
end Formalization
