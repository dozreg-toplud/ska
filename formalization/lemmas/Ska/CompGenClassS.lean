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

`Frag0`: `[0 a]`, `[1 k]`, the cons, `[7 p q]` with `p` of `ConsFrag`,
`[6 c a b]` with the test of `PickFrag` (`GenFrag` leaves and `%6`s of them), `[4 p]`, `[3 p]`, `[5 p q]`.  It is NOT in `FragX`:
`[[7 [1 0] [6 [1 0] [1 1] [1 2]]] [1 0]]` is in `Frag0`, and `FragX` has a
`%6` under the `q` of a `%7` only when `p` is `[0 axe]` (`FragX.sevenFrom`).
The closures of the cons, `%7` and `%6` are exact `Prop`s here
(`Closed0Cons`, `Closed0N7`, `Closed0N6`); `nextGC0_all_of`, the induction,
and `doneGS_of_nextGC0` (a cons or `[0 a]` under `%done`); the contract is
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

/-- **`ConsFrag` is in `CallTreeA`**, so it meets `TagCA`
(`tagCA_callTreeA`). -/
theorem ConsFrag.callTree {f : Noun} {nm : Nomm} (h : ConsFrag f nm) : CallTreeA true f nm := by
  induction h with
  | n0 _ => exact CallTreeA.n0 _
  | n1 k => exact CallTreeA.n1 k
  | cons hp hq ihp ihq =>
    obtain ⟨a1, a2, rfl⟩ := genFrag_cell hp.toGen
    have := CallTreeA.cons ihp ihq
    simpa using this
  | n7 _ _ ihp ihq => exact CallTreeA.seven ihp ihq

/-- **The tests of `%6` that `%pick` takes** (`doneGS_pickFrag`): a `GenFrag`
test, a `%6` of such tests (whose branches run under the same `%pick`), or a
`[7 p q]` with `p` of `ConsFrag` and `q` such a test (`q` under the same
`%pick`, `p` under `%next` at `q`'s result). -/
inductive PickFrag : Noun → Nomm → Prop
  | gen {f : Noun} {nm : Nomm} : GenFrag f nm → PickFrag f nm
  | n6 {fc fa fb : Noun} {c a b : Nomm} : PickFrag fc c → PickFrag fa a → PickFrag fb b →
      PickFrag (n4 (A 6) fc fa fb) (Nomm.n6 c a b)
  | n7 {fb fc : Noun} {p q : Nomm} : ConsFrag fb p → PickFrag fc q → PickFrag (n3 (A 7) fb fc) (Nomm.n7 p q)

/-- **The fragment beyond `FragX`.** -/
inductive Frag0 : Noun → Nomm → Prop
  | n0 {a : Nat} : 1 ≤ a → Frag0 (slot a) (Nomm.n0 a)
  | n1 (k : Noun) : Frag0 (quote k) (Nomm.n1 k)
  | cons {fp fq : Noun} {p q : Nomm} : Frag0 fp p → Frag0 fq q → Frag0 (C fp fq) (Nomm.cons p q)
  | n7 {fb fc : Noun} {p q : Nomm} : ConsFrag fb p → Frag0 fc q → Frag0 (n3 (A 7) fb fc) (Nomm.n7 p q)
  | n6 {fc fa fb : Noun} {c a b : Nomm} : PickFrag fc c → Frag0 fa a → Frag0 fb b →
      Frag0 (n4 (A 6) fc fa fb) (Nomm.n6 c a b)
  | n4 {f : Noun} {p : Nomm} : Frag0 f p → Frag0 (C (A 4) f) (Nomm.n4 p)
  | n3 {f : Noun} {p : Nomm} : Frag0 f p → Frag0 (C (A 3) f) (Nomm.n3 p)
  | n5 {fp fq : Noun} {p q : Nomm} : Frag0 fp p → Frag0 fq q → Frag0 (n3 (A 5) fp fq) (Nomm.n5 p q)

theorem PickFrag.pure {f : Noun} {nm : Nomm} (h : PickFrag f nm) : nm.pure = true := by
  induction h with
  | gen hc => exact genFrag_pure hc
  | n6 _ _ _ ihc iha ihb => simp [Nomm.pure, ihc, iha, ihb]
  | n7 hp _ ihq => simp [Nomm.pure, genFrag_pure hp.toGen, ihq]

theorem Frag0.pure {f : Noun} {nm : Nomm} (h : Frag0 f nm) : nm.pure = true := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | cons _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]
  | n7 hp _ ihq => simp [Nomm.pure, genFrag_pure hp.toGen, ihq]
  | n6 hc _ _ iha ihb => simp [Nomm.pure, hc.pure, iha, ihb]
  | n4 _ ih => simp [Nomm.pure, ih]
  | n3 _ ih => simp [Nomm.pure, ih]
  | n5 _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]

theorem Frag0.cell {f : Noun} {nm : Nomm} (h : Frag0 f nm) : ∃ a b, f = C a b := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem ConsFrag.to0 {f : Noun} {nm : Nomm} (h : ConsFrag f nm) : Frag0 f nm := by
  induction h with
  | n0 ha => exact Frag0.n0 (by omega)
  | n1 k => exact Frag0.n1 k
  | cons _ _ ihp ihq => exact Frag0.cons ihp ihq
  | n7 hp _ _ ihq => exact Frag0.n7 hp ihq

section Ifaces
variable (S Map)

def Closed0Cons (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fp fq : Noun} {p q : Nomm}, Frag0 fp p → Frag0 fq q →
    (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fp p) → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fq q) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (C fp fq) (Nomm.cons p q)

def Closed0N7 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fb fc : Noun} {p q : Nomm}, ConsFrag fb p → Frag0 fc q →
    (∀ P, NextGCS (S := S) (Map := Map) lib N env P fb p) → (∀ P, NextGC0 (S := S) (Map := Map) lib N env P fc q) →
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (n3 (A 7) fb fc) (Nomm.n7 p q)

/-- **`%6` under `%next` at an entry-free goal**: the test of `PickFrag`,
the branches in the class. -/
def Closed0N6 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {fc fa fb : Noun} {c a b : Nomm}, PickFrag fc c → Frag0 fa a → Frag0 fb b →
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

/-- **The one induction at entry-free goals, from the closures.** -/
theorem nextGC0_all_of {lib : Lib} {N : Needs} {env : CallEnv}
    (hc : Closed0Cons S Map lib N env) (h7 : Closed0N7 S Map lib N env) (h6 : Closed0N6 S Map lib N env)
    (h4 : Closed0N4 S Map lib N env) (h3 : Closed0N3 S Map lib N env) (h5 : Closed0N5 S Map lib N env)
    {f : Noun} {nm : Nomm} (hf : Frag0 f nm) :
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  induction hf with
  | n0 ha => exact fun P => NextGCS.to0 (closedS_n0 lib N env ha P) (tagCA_callTreeA env (CallTreeA.n0 _))
  | n1 k => exact fun P => NextGCS.to0 (closedS_n1 lib N env k P) (tagCA_callTreeA env (CallTreeA.n1 k))
  | cons hp hq ihp ihq => exact hc hp hq ihp ihq
  | n7 hp hq ihq => exact h7 hp hq (nextGCS_consFrag lib N env hp) ihq
  | n6 hc' ha hb iha ihb => exact h6 hc' ha hb iha ihb
  | n4 hp ihp => exact h4 hp ihp
  | n3 hp ihp => exact h3 hp ihp
  | n5 hp hq ihp ihq => exact h5 hp hq ihp ihq

/-- **A cons or `[0 a]` under `%done`** from `NextGC0` at `[don re]`. -/
theorem doneGS_of_nextGC0 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hs : (∃ p q, nm = Nomm.cons p q) ∨ (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax))
    (H : NextGC0 (S := S) (Map := Map) lib N env P f nm) : DoneGS S Map lib N env P f nm false := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain rfl := hg.done
  simp only [CGoal.toL] at hr
  rw [runLC_done_next env sup hs region g0] at hr
  obtain ⟨Q, R, gu, Res, -, -⟩ := H (cm2_premDon (S := S) b0 d0 hu hcl hcb) (entries_ofSure _) hr
  exact ⟨runOKGD_done_of_gen hu hcb d0 R gu, Res.lu, Res.cl, Res.ecl, Res.sa⟩

end Comp
end SkaModel
end Formalization
