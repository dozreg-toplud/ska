import lemmas.Ska.CompGenClassQ
import lemmas.Ska.CompSixNxTag

/-!
# The class at entry-free goals, `NextGC0`, and the fragment `Frag0` beyond `FragX`

README Gaps 12.39, item 12 (g).  Under a goal with no entry nothing is
re-pointed (`RepointG` is asked at the goal's entry labels only), the fronts
are vacuous and `x` is never needed (the `%3`/`%4`/`%5` failures of
`NextGCS` and the re-pointings of `%6` are all at goal entries).  So a run at
an entry-free goal is `NextGCS`'s clauses without `FrontsSG`: `NextGC0`.
`+comp`'s top goal `[don re]` has no entry, and so have the halves of a cons
under it (`ConsGAt.labH`, `labT`) and `q` of a `[7 p q]` under it; `p` runs
at `q`'s result, which may have entries (`%6`'s fork labels), so `p` needs
`NextGCS`.

`Frag0` (ONE class since C13: no `PickFrag`, no `GenFrag` test): `[0 a]`,
`[1 k]`, the cons, `[6 c a b]`, `[4 p]`, `[3 p]`, `[5 p q]` of its nomms, and
`[7 p q]` with `p` of `ConsFrag` or `q` without `%6`.  It is NOT in `FragX`:
`[[7 [1 0] [6 [1 0] [1 1] [1 2]]] [1 0]]` is in `Frag0`, and `FragX` has a
`%6` under the `q` of a `%7` only when `p` is `[0 axe]` (`FragX.sevenFrom`).
The closures of the cons, `%7` and `%6` are exact `Prop`s here
(`Closed0Cons`, `Closed0N7`, `Closed0N6`); the induction is `frag0_all`
(`CompGenFour0.lean`), and `doneGS_of_nextGC0` (a cons or `[0 a]` under `%done`); the contract is
`contract_frag0_of6` (`CompGenFour0.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The class at entry-free goals**: `NextGCS`'s clauses, the fronts
vacuous, and the tag clause of `TagCA` (the run sets only tags and adds only
`cond` keys with its region as a suffix, and its result's entries' blocks
have such tags): what `+sect` of a `%6` needs of its branches
(`sect_specS`). -/
abbrev NextGC0 (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S},
    PremG (Map := Map) L th g0 → entries L = [] →
    runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowU g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1

theorem NextGCS.to0 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : NextGCS (S := S) (Map := Map) lib N env P f nm) (ht : TagCA (S := S) (Map := Map) env nm) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm :=
  fun H hL hr =>
    let ⟨Q, R, g, _, r, _⟩ := h H hr
    let T := ht H.drop (fun e he => absurd he (by simp [hL])) hr
    ⟨Q, R, g, r, T.1, T.2⟩

theorem NextGC0.to7 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : NextGC0 (S := S) (Map := Map) lib N env P f nm) :
    NextG7 (S := S) (Map := Map) (fun L => entries L = []) lib N env P f nm :=
  fun H hL _ hr =>
    let ⟨Q, R, g, r, T, E⟩ := h H hL hr
    ⟨Q, R, g, fun a ha => absurd ha (by simp [hL]), r, T, E⟩

theorem genFrag_noSix {f : Noun} {nm : Nomm} (h : GenFrag f nm) : noSix nm = true := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | n3 _ ih => simp only [noSix, ih]
  | n4 _ ih => simp only [noSix, ih]
  | n5 _ _ ihp ihq => simp only [noSix, ihp, ihq, Bool.and_self]
  | cons _ _ ihp ihq => simp only [noSix, ihp, ihq, Bool.and_self]
  | n7 _ _ ihp ihq => simp only [noSix, ihp, ihq, Bool.and_self]

/-- **The fragment beyond `FragX`, ONE class** (since C13; `ConsFrag` and
`GenFrag` are in it: `ConsFrag.to0`, `GenFrag.to0`): a LEAF is any
hint-free, call-free nomm without `%6` (`pure`, `noSix`: `[0 a]` with
`[0 0]`, `[1 k]`, `%3`, `%4`, `%5`, the cons, `%7`, `%10` of such), with a
formula that is a cell and annotated by it; over the leaves the cons,
`[6 c a b]`, `[4 p]`, `[3 p]`, `[5 p q]` of any of its nomms, and `[7 p q]`
of two of them when `p` is of `ConsFrag` (it runs at `q`'s result, which may
have entries: `NextGCS`) or `q` holds no `%6` (its result has no entry, `p`
runs in `NextGC0`). -/
inductive Frag0 : Noun → Nomm → Prop
  | leaf {f : Noun} {nm : Nomm} : nm.pure = true → noSix nm = true → (∃ a b, f = C a b) →
      (∀ (lib : Lib) (code : Bell → Option Nomm) (P : Noun → Prop), Annot lib code P f nm) → Frag0 f nm
  | cons {fp fq : Noun} {p q : Nomm} : Frag0 fp p → Frag0 fq q → Frag0 (C fp fq) (Nomm.cons p q)
  | n7 {fb fc : Noun} {p q : Nomm} : Frag0 fb p → Frag0 fc q → (ConsFrag fb p ∨ noSix q = true) →
      Frag0 (n3 (A 7) fb fc) (Nomm.n7 p q)
  | n6 {fc fa fb : Noun} {c a b : Nomm} : Frag0 fc c → Frag0 fa a → Frag0 fb b →
      Frag0 (n4 (A 6) fc fa fb) (Nomm.n6 c a b)
  | n4 {f : Noun} {p : Nomm} : Frag0 f p → Frag0 (C (A 4) f) (Nomm.n4 p)
  | n3 {f : Noun} {p : Nomm} : Frag0 f p → Frag0 (C (A 3) f) (Nomm.n3 p)
  | n5 {fp fq : Noun} {p q : Nomm} : Frag0 fp p → Frag0 fq q → Frag0 (n3 (A 5) fp fq) (Nomm.n5 p q)

theorem Frag0.pure {f : Noun} {nm : Nomm} (h : Frag0 f nm) : nm.pure = true := by
  induction h with
  | leaf hp _ _ _ => exact hp
  | cons _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]
  | n7 _ _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]
  | n6 _ _ _ ihc iha ihb => simp [Nomm.pure, ihc, iha, ihb]
  | n4 _ ih => simp [Nomm.pure, ih]
  | n3 _ ih => simp [Nomm.pure, ih]
  | n5 _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]

theorem Frag0.cell {f : Noun} {nm : Nomm} (h : Frag0 f nm) : ∃ a b, f = C a b := by
  cases h <;> first | assumption | exact ⟨_, _, rfl⟩

/-- **`[0 a]`, any axis** (`[0 0]`, the crash, included): a leaf. -/
theorem Frag0.n0 (a : Nat) : Frag0 (slot a) (Nomm.n0 a) :=
  Frag0.leaf rfl rfl ⟨_, _, rfl⟩ fun _ _ _ => Annot.n0

theorem Frag0.n1 (k : Noun) : Frag0 (quote k) (Nomm.n1 k) :=
  Frag0.leaf rfl rfl ⟨_, _, rfl⟩ fun _ _ _ => Annot.n1

theorem ConsFrag.to0 {f : Noun} {nm : Nomm} (h : ConsFrag f nm) : Frag0 f nm := by
  induction h with
  | n0 ha => exact Frag0.n0 _
  | n1 k => exact Frag0.n1 k
  | cons _ _ ihp ihq => exact Frag0.cons ihp ihq
  | n7 hp _ ihp ihq => exact Frag0.n7 ihp ihq (Or.inl hp)

/-- **`GenFrag` is in `Frag0`**: the `q` of its `[7 p q]` holds no `%6`. -/
theorem GenFrag.to0 {f : Noun} {nm : Nomm} (h : GenFrag f nm) : Frag0 f nm := by
  induction h with
  | n0 ha => exact Frag0.n0 _
  | n1 k => exact Frag0.n1 k
  | n3 _ ih => exact Frag0.n3 ih
  | n4 _ ih => exact Frag0.n4 ih
  | n5 _ _ ihp ihq => exact Frag0.n5 ihp ihq
  | cons _ _ ihp ihq => exact Frag0.cons ihp ihq
  | n7 _ hq ihp ihq => exact Frag0.n7 ihp ihq (Or.inr (genFrag_noSix hq))

section Ifaces
variable (S Map)

def Closed0Cons (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fp fq : Noun} {p q : Nomm}, Frag0 fp p → Frag0 fq q →
    (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fp p) → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fq q) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (C fp fq) (Nomm.cons p q)

/-- **`[7 p q]` at an entry-free goal**: `q` in `NextGC0`, `p` in `NextG7`
at `q`'s results (`E`). -/
def Closed0N7 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fb fc : Noun} {p q : Nomm} {E : Lazy S → Prop}, (∀ P, NextG7 (S := S) (Map := Map) E lib N env P fb p) →
    (∀ {sup : Option Nomm} {goal : CGoal S} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
      runLC env sup q goal.toL region g0 = some (nex, g1) → E nex.laz) →
    (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fc q) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (n3 (A 7) fb fc) (Nomm.n7 p q)

/-- **`%6` under `%next` at an entry-free goal**: the test pure and in the
class at `%pick`, the branches in the class. -/
def Closed0N6 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fc fa fb : Noun} {c a b : Nomm}, c.pure = true → (∀ P, DoneGS S Map lib N env P fc c true) →
    Frag0 fa a → Frag0 fb b →
    (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fa a) → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fb b) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (n4 (A 6) fc fa fb) (Nomm.n6 c a b)

/-- **`[4 p]` under `%next` at an entry-free goal**, the operand in the
class (`closed0_n4`, `CompGenFour0.lean`). -/
def Closed0N4 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {f : Noun} {p : Nomm}, Frag0 f p → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P f p) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (C (A 4) f) (Nomm.n4 p)

/-- **`[3 p]` under `%next` at an entry-free goal**, the operand in the
class (`closed0_n3`, `CompGenFour0.lean`). -/
def Closed0N3 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {f : Noun} {p : Nomm}, Frag0 f p → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P f p) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (C (A 3) f) (Nomm.n3 p)

/-- **`[5 p q]` under `%next` at an entry-free goal**, the parts in the
class (`closed0_n5`, `CompGenFour0.lean`). -/
def Closed0N5 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fp fq : Noun} {p q : Nomm}, Frag0 fp p → Frag0 fq q →
    (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fp p) → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fq q) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (n3 (A 5) fp fq) (Nomm.n5 p q)

end Ifaces

/-- **A cons or `[0 a]` under `%done`** from `NextGC0` at `[don re]`. -/
theorem doneGS_of_nextGC0 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hs : (∃ p q, nm = Nomm.cons p q) ∨ (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax))
    (H : NextGC0 (S := S) (Map := Map) lib N env P f nm) : DoneGS S Map lib N env P f nm false := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain rfl := hg.done
  simp only [CGoal.toL] at hr
  rw [runLC_done_next env sup hs region g0] at hr
  obtain ⟨Q, R, gu, Res, T1, E1⟩ := H (cm2_premDon (S := S) b0 d0 hu hcl hcb) (entries_ofSure _) hr
  exact ⟨runOKGD_done_of_gen hu hcb d0 R gu, Res.lu, Res.cl, Res.ecl, Res.sa, TagCS.trans (by exact TagCS.of_eqs rfl rfl rfl) T1,
    E1⟩

end Comp
end SkaModel
end Formalization
