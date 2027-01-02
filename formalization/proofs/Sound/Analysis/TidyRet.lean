import proofs.Sound.Analysis.PassTidyWrites

/-!
# What does not crash on tidy socks

`huge_tidyLoose`, `huge_tidy`: `+huge:so` returns on loosely tidy socks.  `FastOK`: the abstract `+register-fast`
returns on them.  Both serve the baking and the registrations; they stood in the files of the argument that
`+ska-callgraph` returns (`RunNest.lean`, `FolHalts.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

theorem tidyC_cell {c : Cape} {x y : Noun} (h : TidyC c (Noun.cell x y)) :
    TidyC (Ca.hed c) x ∧ TidyC (Ca.tel c) y ∧ c ≠ Cape.no := by
  cases c with
  | no => exact absurd h (fun e => by cases e)
  | yes => exact ⟨trivial, trivial, by simp⟩
  | cell l r => exact ⟨h.2.1, h.2.2, by simp⟩

theorem tidyLooseC_cell {c : Cape} {x y : Noun} (h : TidyLooseC c (Noun.cell x y)) :
    TidyLooseC (Ca.hed c) x ∧ TidyLooseC (Ca.tel c) y ∧ c ≠ Cape.no := by
  cases c with
  | no => exact absurd h (fun e => by cases e)
  | yes => exact ⟨trivial, trivial, by simp⟩
  | cell l r => exact ⟨h.1, h.2, by simp⟩

/-- **`+huge:so` does not crash on loosely tidy socks.**  Its crashes are a
cell cape over an atom and the cape `|` over a cell of data, and a loosely
tidy sock has neither; a cell `[| |]` over a cell of data is read part by
part like any other cell cape. -/
theorem hugeMk_tidyLoose : ∀ (d1 : Noun) (c1 c2 : Cape) (d2 : Noun), TidyLooseC c1 d1 → TidyLooseC c2 d2 →
    ∃ b, So.hugeMk c1 d1 c2 d2 = some b := by
  intro d1
  induction d1 with
  | atom a =>
    intro c1 c2 d2 h1 _
    unfold So.hugeMk
    by_cases e : c1 = c2 ∧ Noun.atom a = d2
    · rw [ite_eq_left e]; exact ⟨_, rfl⟩
    · rw [ite_eq_right e]
      cases c1 with
      | cell _ _ => exact absurd h1 id
      | no => exact ⟨_, rfl⟩
      | yes => exact ⟨_, rfl⟩
  | cell x y ihx ihy =>
    intro c1 c2 d2 h1 h2
    obtain ⟨hx, hy, hn1⟩ := tidyLooseC_cell h1
    unfold So.hugeMk
    by_cases e : c1 = c2 ∧ Noun.cell x y = d2
    · rw [ite_eq_left e]; exact ⟨_, rfl⟩
    · rw [ite_eq_right e]
      cases d2 with
      | atom b =>
        cases c2 with
        | cell _ _ => exact absurd h2 id
        | no => exact ⟨false, by simp only [hn1, ite_false]⟩
        | yes => exact ⟨false, by simp only [hn1, ite_false]⟩
      | cell u v =>
        obtain ⟨hu, hv, _⟩ := tidyLooseC_cell h2
        obtain ⟨l, hl⟩ := ihx _ _ _ hx hu
        dsimp only
        rw [hl, Option.bind_some]
        cases l
        · exact ⟨_, rfl⟩
        · exact ihy _ _ _ hy hv

/-- **`+huge:so` does not crash on tidy socks.** -/
theorem hugeMk_tidy (d1 : Noun) (c1 c2 : Cape) (d2 : Noun) (h1 : TidyC c1 d1) (h2 : TidyC c2 d2) :
    ∃ b, So.hugeMk c1 d1 c2 d2 = some b :=
  hugeMk_tidyLoose d1 c1 c2 d2 ((tidyC_iff c1 d1).mp h1).1 ((tidyC_iff c2 d2).mp h2).1

theorem huge_tidyLoose {a b : Sock} (ha : TidyLoose a) (hb : TidyLoose b) : ∃ x, So.huge a b = some x := by
  cases a with
  | void => cases b <;> exact ⟨_, rfl⟩
  | mk c1 d1 =>
    cases b with
    | void => exact ⟨_, rfl⟩
    | mk c2 d2 => exact hugeMk_tidyLoose d1 c1 c2 d2 ha hb

theorem huge_tidy {a b : Sock} (ha : Tidy a) (hb : Tidy b) : ∃ x, So.huge a b = some x :=
  huge_tidyLoose (tidy_loose ha) (tidy_loose hb)

/-- **`+register-fast` returns** on a loosely tidy hint product and a loosely
tidy formula product, at every value of the registrations.  Both socks are products of `fol-loop`, so they may hold cells `[| |]`. -/
def FastOK (env : Env R) : Prop :=
  ∀ h f r, TidyLoose h → TidyLoose f → env.registerFast h f r ≠ none

end Ana
end SkaModel
end Formalization
