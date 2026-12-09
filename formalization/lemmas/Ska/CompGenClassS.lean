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

`Frag0 lib P f nm` (ONE class; since C14 on the subjects of `P` and for any
formula that `+mink` runs as the nomm's parts: `MinkCC`, `MinkC7`, `MinkC6`,
`MinkC4`, `MinkC3`, `MinkC5`): `[0 a]`, `[1 k]`, a `%10` without `%6`, the
cons, `[6 c a b]`, `[4 p]`, `[3 p]`, `[5 p q]` of its nomms, and `[7 p q]`
with `p` of `consShape` or `q` without `%6`.  The closures of the cons, `%7`
and `%6` are exact `Prop`s here (`Closed0Cons`, `Closed0N7`, `Closed0N6`);
the induction is `frag0_all` (`CompGenFour0.lean`), and
`doneGS_of_nextGC0` (a cons, `[0 a]` or a `%10` under `%done`); the contract is
`contract_frag0_of6` (`CompGenFour0.lean`), and every hint-free, call-free
nomm of the shape `shapeOK` is in the class with the formula that annotates
it (`frag0_of_annot`, `CompGenAnnot0.lean`).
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
    ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowR g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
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
    ⟨Q, R, g.toFrom, fun a ha => absurd ha (by simp [hL]), r, T, E⟩

/-- `NextG7` at fewer goals (track B14). -/
theorem NextG7.mono {E E' : Lazy S → Prop} {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (h : NextG7 (S := S) (Map := Map) E lib N env P f nm) (hE : ∀ L, E' L → E L) :
    NextG7 (S := S) (Map := Map) E' lib N env P f nm :=
  fun H hL hT hr => h H (hE _ hL) hT hr

/-- **`NextG7` at the entry-free goals is `NextGC0`** (the converse of `NextGC0.to7`; track B14). -/
theorem NextG7.to0 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : NextG7 (S := S) (Map := Map) (fun L => entries L = []) lib N env P f nm) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm :=
  fun H hL hr =>
    let ⟨Q, R, g, _, r, T, E⟩ := h H hL (fun e he => absurd he (by simp [hL])) hr
    ⟨Q, R, g.toR fun _ _ h => h, r, T, E⟩

/-- An entry-free goal is flat. -/
theorem flat_of_entries {L : Lazy S} (hL : entries L = []) : Flat L := by
  rw [eq_ofSure_of_entries hL]; exact flat_ofSure _

theorem genFrag_noSix {f : Noun} {nm : Nomm} (h : GenFrag f nm) : noSix nm = true := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | n3 _ ih => simp only [noSix, ih]
  | n4 _ ih => simp only [noSix, ih]
  | n5 _ _ ihp ihq => simp only [noSix, ihp, ihq, Bool.and_self]
  | cons _ _ ihp ihq => simp only [noSix, ihp, ihq, Bool.and_self]
  | n7 _ _ ihp ihq => simp only [noSix, ihp, ihq, Bool.and_self]

/-- **The shape of a nomm that runs in `NextGCS`** (at a goal with
entries, with no re-pointing): `[0 a]` (`[0 0]`, the bomb, included),
`[1 k]`, the cons and `[7 p q]` of such. -/
def consShape : Nomm → Bool
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.cons p q => consShape p && consShape q
  | Nomm.n7 p q => consShape p && consShape q
  | _ => false

theorem noSix_consShape : ∀ {nm : Nomm}, consShape nm = true → noSix nm = true
  | Nomm.n0 _, _ | Nomm.n1 _, _ => rfl
  | Nomm.cons p q, h | Nomm.n7 p q, h => by
    simp only [consShape, Bool.and_eq_true] at h
    simp only [noSix, noSix_consShape h.1, noSix_consShape h.2, Bool.and_self]
  | Nomm.n2 _ _ _, h | Nomm.n3 _, h | Nomm.n4 _, h | Nomm.n5 _ _, h | Nomm.n6 _ _ _, h | Nomm.n10 _ _ _, h
  | Nomm.n11s _ _ _, h | Nomm.n11d _ _ _ _, h | Nomm.n12 _ _, h | Nomm.mean _ _ _ _ _, h => by
    simp [consShape] at h

/-- **The class of the contract at `%done`, ONE class, on the subjects of
`P`** (since C14: it reads the formula only through how `+mink` runs it, so
a nomm is in it with ANY formula that annotates it, `frag0_of_annot`,
`CompGenAnnot0.lean`).  `Frag0 lib P f nm`: `+mink` on `f` is the pure value
of `nm` on `P` (`MinkEq`, every constructor), and `f` runs as the nomm's
parts with no more fuel: the cons (`MinkCC`), `[7 p q]` (`MinkC7`, `q` on
the products of `p`; `p` of `consShape`, since it runs at `q`'s result,
which may have entries (`NextGCS`), or `q` without `%6`, whose result has
no entry), `[6 c a b]` (`MinkC6`), `[4 p]`, `[3 p]`, `[5 p q]` (`MinkC4`,
`MinkC3`, `MinkC5`; the first formula of `%5` a cell: its pair is compiled
as a cons), `[10 [a v] q]` (C15: `MinkCC` at the edit `editK a`, the edited
noun first, any parts of the class); the leaves `[0 a]` (any axis) and
`[1 k]` ask `MinkEq` only (the old tower's unary relation). -/
inductive Frag0 (lib : Lib) : (Noun → Prop) → Noun → Nomm → Prop
  | n0 {P : Noun → Prop} {f : Noun} {a : Nat} : MinkEq lib P f (Nomm.n0 a) → Frag0 lib P f (Nomm.n0 a)
  | n1 {P : Noun → Prop} {f k : Noun} : MinkEq lib P f (Nomm.n1 k) → Frag0 lib P f (Nomm.n1 k)
  | n10 {P : Noun → Prop} {f fv fq : Noun} {a : Nat} {v q : Nomm} : MinkEq lib P f (Nomm.n10 a v q) →
      a ≠ 0 → MinkCC lib P (editK a) f fq fv → Frag0 lib P fv v → Frag0 lib P fq q →
      Frag0 lib P f (Nomm.n10 a v q)
  | cons {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm} : MinkEq lib P f (Nomm.cons p q) →
      MinkCC lib P consK f fp fq → Frag0 lib P fp p → Frag0 lib P fq q → Frag0 lib P f (Nomm.cons p q)
  | n7 {P : Noun → Prop} {f fb fc : Noun} {p q : Nomm} : MinkEq lib P f (Nomm.n7 p q) →
      MinkC7 lib P f fb fc → Frag0 lib P fb p → Frag0 lib (Img lib P fb) fc q →
      (consShape p = true ∨ noSix q = true) → Frag0 lib P f (Nomm.n7 p q)
  | n6 {P : Noun → Prop} {f fc fa fb : Noun} {c a b : Nomm} : MinkEq lib P f (Nomm.n6 c a b) →
      MinkC6 lib P f fc fa fb → Frag0 lib P fc c → Frag0 lib P fa a → Frag0 lib P fb b →
      Frag0 lib P f (Nomm.n6 c a b)
  | n4 {P : Noun → Prop} {f fb : Noun} {p : Nomm} : MinkEq lib P f (Nomm.n4 p) → MinkC4 lib P f fb →
      Frag0 lib P fb p → Frag0 lib P f (Nomm.n4 p)
  | n3 {P : Noun → Prop} {f fb : Noun} {p : Nomm} : MinkEq lib P f (Nomm.n3 p) → MinkC3 lib P f fb →
      Frag0 lib P fb p → Frag0 lib P f (Nomm.n3 p)
  | n5 {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm} : MinkEq lib P f (Nomm.n5 p q) →
      MinkC5 lib P f fp fq → (∃ a b, fp = C a b) → Frag0 lib P fp p → Frag0 lib P fq q →
      Frag0 lib P f (Nomm.n5 p q)

theorem Frag0.pure {lib : Lib} {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : Frag0 lib P f nm) :
    nm.pure = true := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | n10 _ _ _ _ _ ihv ihq => simp [Nomm.pure, ihv, ihq]
  | cons _ _ _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]
  | n7 _ _ _ _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]
  | n6 _ _ _ _ _ ihc iha ihb => simp [Nomm.pure, ihc, iha, ihb]
  | n4 _ _ _ ih => simp [Nomm.pure, ih]
  | n3 _ _ _ ih => simp [Nomm.pure, ih]
  | n5 _ _ _ _ _ ihp ihq => simp [Nomm.pure, ihp, ihq]

/-- **`+mink` on a `Frag0` formula is its nomm's pure value** on `P`. -/
theorem Frag0.minkEq {lib : Lib} {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : Frag0 lib P f nm) :
    MinkEq lib P f nm := by
  cases h <;> assumption

/-- **`GenFrag` is in `Frag0`** at every `P`, with its own formula: the `q`
of its `[7 p q]` holds no `%6`. -/
theorem GenFrag.to0 {f : Noun} {nm : Nomm} (h : GenFrag f nm) (lib : Lib) :
    ∀ P, Frag0 lib P f nm := by
  induction h with
  | n0 ha => exact fun P => Frag0.n0 (minkEq_n0 lib P _)
  | n1 k => exact fun P => Frag0.n1 (minkEq_n1 lib P k)
  | n3 hp ih => exact fun P => Frag0.n3 (genFrag_minkEq (GenFrag.n3 hp) lib P) (minkC3_three lib P _) (ih P)
  | n4 hp ih => exact fun P => Frag0.n4 (genFrag_minkEq (GenFrag.n4 hp) lib P) (minkC4_four lib P _) (ih P)
  | n5 hp hq ihp ihq =>
    exact fun P => Frag0.n5 (genFrag_minkEq (GenFrag.n5 hp hq) lib P) (minkC5_five lib P _ _) (genFrag_cell hp)
      (ihp P) (ihq P)
  | cons hp hq ihp ihq =>
    exact fun P => Frag0.cons (genFrag_minkEq (GenFrag.cons hp hq) lib P) (minkCC_cons lib P (genFrag_cell hp) _)
      (ihp P) (ihq P)
  | n7 hp hq ihp ihq =>
    exact fun P => Frag0.n7 (genFrag_minkEq (GenFrag.n7 hp hq) lib P) (minkC7_seven lib P _ _) (ihp P) (ihq _)
      (Or.inr (genFrag_noSix hq))

section Ifaces
variable (S Map)

/-- **The cons at an entry-free goal**: the parts pure, in `NextGC0`, and
the formula a cons of theirs for `+mink` (`MinkCC`). -/
def Closed0Cons (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm}, MinkCC lib P consK f fp fq → p.pure = true → q.pure = true →
    MinkEq lib P fp p → MinkEq lib P fq q →
    NextGC0 (S := S) (Map := Map) lib N env P fp p → NextGC0 (S := S) (Map := Map) lib N env P fq q →
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.cons p q)

/-- **`[7 p q]` at an entry-free goal**: `q` in `NextGC0` on the products
of `p`, `p` in `NextG7` at `q`'s results (`E`). -/
def Closed0N7 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {P : Noun → Prop} {f fb fc : Noun} {p q : Nomm} {E : Lazy S → Prop}, MinkC7 lib P f fb fc →
    NextG7 (S := S) (Map := Map) E lib N env P fb p →
    (∀ {sup : Option Nomm} {goal : CGoal S} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
      runLC env sup q goal.toL region g0 = some (nex, g1) → E nex.laz) →
    NextGC0 (S := S) (Map := Map) lib N env (Img lib P fb) fc q →
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n7 p q)

/-- **`%6` under `%next` at an entry-free goal**: the test in the class at
`%pick` (pure or hinted: track B29, `+past-fork`'s wrapped sides), the
branches in the class. -/
def Closed0N6 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {P : Noun → Prop} {f fc fa fb : Noun} {c a b : Nomm}, MinkC6 lib P f fc fa fb →
    DoneGS S Map lib N env P fc c true →
    NextGC0 (S := S) (Map := Map) lib N env P fa a → NextGC0 (S := S) (Map := Map) lib N env P fb b →
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n6 c a b)

/-- **`[4 p]` under `%next` at an entry-free goal**, the operand in the
class (`closed0_n4`, `CompGenFour0.lean`). -/
def Closed0N4 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {P : Noun → Prop} {f fb : Noun} {p : Nomm}, MinkC4 lib P f fb →
    NextGC0 (S := S) (Map := Map) lib N env P fb p → NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n4 p)

/-- **`[3 p]` under `%next` at an entry-free goal**, the operand in the
class (`closed0_n3`, `CompGenFour0.lean`). -/
def Closed0N3 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {P : Noun → Prop} {f fb : Noun} {p : Nomm}, MinkC3 lib P f fb →
    NextGC0 (S := S) (Map := Map) lib N env P fb p → NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n3 p)

/-- **`[5 p q]` under `%next` at an entry-free goal**, the parts in the
class (`closed0_n5`, `CompGenFour0.lean`). -/
def Closed0N5 (lib : Lib) (N : Needs) (env : CallEnv) : Prop :=
  ∀ {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm}, MinkC5 lib P f fp fq → (∃ a b, fp = C a b) →
    p.pure = true → q.pure = true → MinkEq lib P fp p → MinkEq lib P fq q →
    NextGC0 (S := S) (Map := Map) lib N env P fp p → NextGC0 (S := S) (Map := Map) lib N env P fq q →
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n5 p q)

end Ifaces

/-- The jumps of `+simple-next`'s block are the goal's. -/
theorem simpleFin_below {pk : Bool} {bo r : Nat} {goal : CGoal S} (hg : SixGoal pk bo goal) :
    JumpsBelow (simpleFin r goal) bo := by
  cases goal with
  | next _ _ => exact hg.elim
  | done => intro j hj; simp [simpleFin, finJumps] at hj
  | pick z o =>
    obtain ⟨-, -, -, hj⟩ := hg
    intro j hj'
    simp only [simpleFin, finJumps, List.mem_cons, List.mem_nil_iff, or_false] at hj'
    rcases hj' with h | h
    · rw [h]; exact hj.1
    · rw [h]; exact hj.2

/-- **Under `%done` or `%pick` through `+simple-next`** (`pk`): a nomm whose
run under the goal is its run under `%next (lazy-from-reg re)` into the
block of `+simple-next` (`hs`: the cons, `[0 a]`, the indirect call under
`%done`; `[10 [a v] q]` under both) is in the class there, from `NextGC0`
at that goal (`runOKGD_done_of_gen`). -/
theorem doneGS_of_simple {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} {pk : Bool}
    (hs : ∀ (sup : Option Nomm) (region : List Nat) (g0 : Gen Map) (goal : CGoal S), SixGoal pk g0.bo goal →
      (runLC env sup nm goal.toL region g0 : Option (NextL S × Gen Map)) =
        runLC env sup nm (CGoalL.next (ofSure (lazyReg g0.re)) (jmp0 g0.bo)) region
          ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], simpleFin g0.re goal⟩))
    (H : NextGC0 (S := S) (Map := Map) lib N env P f nm) : DoneGS S Map lib N env P f nm pk := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  rw [hs sup region g0 goal hg] at hr
  obtain ⟨Q, R, gu, Res, T1, E1⟩ :=
    H (cm2_premDon (S := S) b0 d0 hu hcl hcb (simpleFin_below hg)) (entries_ofSure _) hr
  exact ⟨runOKGD_done_of_gen hg hu hcb d0 (Nat.le_refl _) (Nat.le_succ _) (Or.inl (Nat.lt_succ_self _)) R gu, Res.lu, Res.cl, Res.ecl, Res.sa,
    TagCS.trans (by exact TagCS.of_eqs rfl rfl rfl) T1, E1⟩

/-- **`[10 [a v] q]` under `%done` or `%pick` is its run under `%next
(lazy-from-reg re)`** into the block of `+simple-next`. -/
theorem runLC_n10_simple (env : CallEnv) (sup : Option Nomm) (a : Nat) (v q : Nomm) (region : List Nat)
    (g0 : Gen Map) {pk : Bool} (goal : CGoal S) (hg : SixGoal pk g0.bo goal) :
    (runLC env sup (Nomm.n10 a v q) goal.toL region g0 : Option (NextL S × Gen Map)) =
      runLC env sup (Nomm.n10 a v q) (CGoalL.next (ofSure (lazyReg g0.re)) (jmp0 g0.bo)) region
        ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], simpleFin g0.re goal⟩) := by
  cases goal with
  | next _ _ => exact hg.elim
  | done =>
    simp only [CGoal.toL, runLC, runLCG, runLCX, bind_apply]
    rw [simpleNextL_done]
    simp only [Option.bind_some, simpleNextL, pure_apply, simpleFin]
  | pick z o =>
    simp only [CGoal.toL, runLC, runLCG, runLCX, bind_apply]
    rw [simpleNextL_pick]
    simp only [Option.bind_some, simpleNextL, pure_apply, simpleFin]

/-- **A cons, the indirect call, `[0 a]` or (track B24) `[10 [a v] q]` under `%done`** from `NextGC0`
at `[don re]` (`runLC_done_next`, `runLC_n10_simple`: the run under `%done` is the run under `%next
(lazy-from-reg re)` into the block of `+simple-next`). -/
theorem doneGS_of_nextGC0 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hs : (∃ p q, nm = Nomm.cons p q) ∨ (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax) ∨
      ∃ a v q, nm = Nomm.n10 a v q)
    (H : NextGC0 (S := S) (Map := Map) lib N env P f nm) : DoneGS S Map lib N env P f nm false :=
  doneGS_of_simple (fun sup region g0 goal hg => by
    rcases hs with hs | hs | hs | ⟨a, v, q, rfl⟩
    · obtain rfl := hg.done; exact runLC_done_next env sup (Or.inl hs) region g0
    · obtain rfl := hg.done; exact runLC_done_next env sup (Or.inr (Or.inl hs)) region g0
    · obtain rfl := hg.done; exact runLC_done_next env sup (Or.inr (Or.inr hs)) region g0
    · exact runLC_n10_simple env sup a v q region g0 goal hg) H

end Comp
end SkaModel
end Formalization
