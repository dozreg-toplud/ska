import lemmas.Glue.OneStatTab
import lemmas.Glue.SccNestCallee
import lemmas.Compiler.InlNoAx0

/-!
# `OneStat` at a MEMBER of a swept SCC, from static facts (track K53, K52's M3: `oneStat_mem`)

`Glue.oneStat_tab` proves `Compiler.OneStat` at a one-bell callee from the table.  `MemDoneStat`
(the premise of `memDoneCallS2_nest`, inside the leaf `own` of `NestLoopLeaves`) asks the same class
at a MEMBER `b` of the loop on `S`, at the model's environment of the final pass
`envDoneS2 r (sfSnd CODE) order kids s`, and had no such theorem.  This file is it.

`envDoneS2` is `envView r.env r.scc ..`: it reads the code flags, the rings and the test `sof` of
`r.env`, the need and the sure need of `r.env` at a bell outside the SCC, and the two views of the
loop state at a member.  So, at the nomm `nm` of the member:

* the shape is `Bake.NoAx0 nm` (`oneStat_of_noAx0`; at the nomm of `+inlined`: `inlSt_noAx0`);
* `OneCallOk` at every direct callee and trap is DERIVED: the code entry from `EnvFrom` and a code
  entry of the bell (`codePure_of`), the ring from `ring` / `hot` of the leaves, and the case from
  `CalleeLow` (the field `low` of `NestLoopLeaves`): a member reads the views (`envDoneS2_mem`), a
  bell below reads `r.env`;
* a need at a MEMBER callee or trap is DERIVED (the view is always `some`).

What is LEFT, the hypothesis `hall`, one `HintAll` over the nomm:
* (K52's M1) at each direct call whose callee is NOT a member, a need of the callers' environment
  where the call reads one (`memoNeed k (env.need c)`), and at each `%mean` with no constant whose
  trap is not a member, a need of the callers' environment at the trap;
* (NOT in K52's M1 / M2; its 4.3 names it as an input) `SofIsTest` at each keyless direct call:
  the model's `sof` (the ONE function of the callers' environment, picked once per gate by whoever
  proves the leaves) is `sofTest` at the sure need the member run reads.  At a callee BELOW the
  SCC that sure need is `env.sure c` (`sofIsTest_done` at `envDoneS2_sure_below`: the fact is about the callers'
  environment alone, and holds by `rfl` for the choice `sof := sofTest (sfSnd CODE) env.cod
  env.sure`); at a MEMBER callee it is the loop state's entry of `sure.cache` or `[%none ~]`, so it
  says that the test at the state's view is the test at the table's final sure need.

`shapeOKQT_hintAll`: the recursion `ShapeOKQT` of the sweep class is `HintAll` (the two were
written apart, with the arguments in another order), so the field `low` is read as a `HintAll`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **Two `HintAll` facts give a third** (the `HintAll` twin of `Compiler.shapeOKQT_and`). -/
theorem hintAll_and {Q1 Q2 Q3 : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    {M1 M2 M3 : Bell → Option Noun → Prop}
    (hQ : ∀ ms p q c k, Q1 ms p q c k → Q2 ms p q c k → Q3 ms p q c k)
    (hM : ∀ c k, M1 c k → M2 c k → M3 c k) :
    ∀ (n : Nomm) (ms : Option Nomm), HintAll Q1 M1 ms n → HintAll Q2 M2 ms n → HintAll Q3 M3 ms n := by
  intro n
  induction n with
  | n0 _ => intro ms _ _; simp [HintAll]
  | n1 _ => intro ms _ _; simp [HintAll]
  | n3 p ihp => intro ms a b; simp only [HintAll] at a b ⊢; exact ihp ms a b
  | n4 p ihp => intro ms a b; simp only [HintAll] at a b ⊢; exact ihp ms a b
  | n11s _ q _ ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ihq ms a b
  | cons p q ihp ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq ms a.2 b.2⟩
  | n5 p q ihp ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq ms a.2 b.2⟩
  | n7 p q ihp ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq (some p) a.2 b.2⟩
  | n10 _ p q ihp ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq ms a.2 b.2⟩
  | n11d _ p q _ ihp ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq ms a.2 b.2⟩
  | n12 p q ihp ihq => intro ms a b; simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq ms a.2 b.2⟩
  | mean p t q _ k ihp ihq =>
    intro ms a b; simp only [HintAll] at a b ⊢
    exact ⟨hM t k a.1 b.1, ihp ms a.2.1 b.2.1, ihq ms a.2.2 b.2.2⟩
  | n6 p q r ihp ihq ihr =>
    intro ms a b; simp only [HintAll] at a b ⊢
    exact ⟨ihp ms a.1 b.1, ihq ms a.2.1 b.2.1, ihr ms a.2.2 b.2.2⟩
  | n2 p q info ihp ihq =>
    intro ms a b
    rcases info with _ | ⟨c, k⟩
    · simp only [HintAll] at a b ⊢; exact ⟨ihp ms a.1 b.1, ihq ms a.2 b.2⟩
    · simp only [HintAll] at a b ⊢; exact ⟨hQ ms p q c k a.1 b.1, ihp ms a.2.1 b.2.1, ihq ms a.2.2 b.2.2⟩

/-- **`ShapeOKQT` is `HintAll`**: the per-call recursion of the sweep class
(`Compiler/CompRunShapeSweepT.lean`) and the one of the hinted and soft classes
(`Compiler/CompUnaryHint.lean`) visit the same nodes with the same `sup`; only the order of the
arguments of the per-call predicate differs. -/
theorem shapeOKQT_hintAll (Q : Nomm → Nomm → Bell → Option Noun → Option Nomm → Prop) (Qm : Bell → Option Noun → Prop) :
    ∀ (n : Nomm) (sup : Option Nomm),
      ShapeOKQT Q Qm sup n ↔ HintAll (fun ms p q c k => Q p q c k ms) Qm sup n := by
  intro n
  induction n with
  | n0 _ => intro sup; simp [ShapeOKQT, HintAll]
  | n1 _ => intro sup; simp [ShapeOKQT, HintAll]
  | n3 p ihp => intro sup; simp only [ShapeOKQT, HintAll, ihp]
  | n4 p ihp => intro sup; simp only [ShapeOKQT, HintAll, ihp]
  | n11s _ q _ ihq => intro sup; simp only [ShapeOKQT, HintAll, ihq]
  | cons p q ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | n5 p q ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | n7 p q ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | n10 _ p q ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | n11d _ p q _ ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | n12 p q ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | mean p t q _ k ihp ihq => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq]
  | n6 p q r ihp ihq ihr => intro sup; simp only [ShapeOKQT, HintAll, ihp, ihq, ihr]
  | n2 p q info ihp ihq =>
    intro sup
    rcases info with _ | ⟨c, k⟩ <;> simp only [ShapeOKQT, HintAll, ihp, ihq]

/-- **`SofIsTest` of a member run is `SofIsTest` of the callers' environment wherever the run reads
the callers' sure need at the callee** (`sofTest` reads the sure need of the callee only; track K54:
generalized in place from "at a callee below the SCC", `sofIsTest_done_below`).  The premise holds
at a callee below the SCC (`envDoneS2_sure_below`) and at a MEMBER callee whose `sure.cache` entry
in the loop state is the callers' sure need (`envDoneS2_sure_mem`): F.2. -/
theorem sofIsTest_done {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} {s : St Noun NeedOrd} {CODE : Noun} {ms : Option Nomm} {p q : Nomm} {c : Bell}
    {nb : NeedOrd} (hs : (envDoneS2 r snd order kids s).sure c = r.env.sure c)
    (h : SofIsTest r.env CODE ms p q c nb) :
    SofIsTest (envDoneS2 r snd order kids s) CODE ms p q c nb := by
  unfold SofIsTest at h ⊢
  show r.env.sof _ p q c nb = sofTest (sfSnd CODE) r.env.cod (envDoneS2 r snd order kids s).sure _ p q c nb
  rw [h]
  simp only [sofTest, hs]

/-- Below the SCC a member run reads the callers' sure need. -/
theorem envDoneS2_sure_below {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} {s : St Noun NeedOrd} {c : Bell} (hc : c.toNoun ∉ r.scc) :
    (envDoneS2 r snd order kids s).sure c = r.env.sure c := by simp [envDoneS2, envView, hc]

/-- At a member whose entry of `sure.cache` in the loop state is the callers' sure need, a member
run reads the callers' sure need (F.2: in the final pass the entry is the one the sweeps left, which
the pass does not change, `member_done_sure`; the callers' environment holds the final one, the
field `henv` of the leaves). -/
theorem envDoneS2_sure_mem {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} {s : St Noun NeedOrd} {c : Bell} (hc : c.toNoun ∈ r.scc)
    (hs : s.sure c.toNoun = some (r.env.sure c)) :
    (envDoneS2 r snd order kids s).sure c = r.env.sure c := by
  rw [(envDoneS2_mem hc).2, hs]; rfl

/-! The model facts of F.2 (`member_done_sure`, `final_prefix_sure`, `sweepStep_sure`, `loop_sure`,
`final_pass_sure`, track K54) live in `Glue/FinalPassSure.lean` since track K55: the loop gate
(`loopGate_out`, `sccLoopOut_of_soft2T`) uses them to discharge the premise of the leaf `doneCall`. -/

open Comp in
/-- **`OneStat` AT A MEMBER OF THE LOOP, FROM STATIC FACTS** (track K53, K52's M3; the member twin
of `oneStat_tab`): at the model's environment of the final pass `envDoneS2 r (sfSnd CODE) order kids
s` and the callers' environment `env = r.env`, for a nomm `nm` with no `%10` at axis `0`.  DERIVED:
the shape, the code entry of every constant trap, `OneCallOk` at every direct callee and every
trap (code entry, ring, and the case: a member reads the views of the loop state, a bell below
reads `env`), and a need at every member callee.  LEFT (`hall`): a need of `env` at the callees and
computed traps that are not members (K52's M1), and `SofIsTest` at the keyless direct calls (the
head of this file).  `hcode`: the direct callees and traps have code entries (at the table:
`calleeOf_inl`, `codeOf_key`); `hlow`: the field `low` of `NestLoopLeaves`.  The `r` of
`MemDoneStat` is `{ r with laze := lazeReal xs }`: the same `scc` and `env`. -/
theorem oneStat_mem {env : CallEnv} {CODE JH COLE : Noun} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {S : Noun}
    {r : RealCfg} {order : List Noun} {kids : Noun → List Noun} {s : St Noun NeedOrd} {nm : Nomm}
    (hrs : r.scc = tapList S) (hre : r.env = env) (hef : EnvFrom env CODE COLE)
    (hring : env.ring = ringOf COLE)
    (hhot : ∀ (b : Bell) (u : Noun), ringOf COLE b = some u → getF mugF u JH = some (A 0))
    (hn : Bake.NoAx0 nm)
    (hcode : ∀ c, c ∈ callBells nm ∨ c ∈ trapBells nm → ∃ v, Compiler.codeOf CODE c = some v)
    (hlow : ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c)
      Option.none nm)
    (hall : HintAll
      (fun ms p q c k => (c.toNoun ∈ r.scc ∨ ∃ nb, memoNeed k (env.need c) = some nb) ∧
        (k = Option.none → ∀ nb, (envDoneS2 r (sfSnd CODE) order kids s).need c = some nb →
          SofIsTest (envDoneS2 r (sfSnd CODE) order kids s) CODE ms p q c nb))
      (fun c k => (meanKonst (envDoneS2 r (sfSnd CODE) order kids s) c k).isSome = true ∨
        c.toNoun ∈ r.scc ∨ ∃ nb, env.need c = some nb) Option.none nm) :
    OneStat env (envDoneS2 r (sfSnd CODE) order kids s) CODE JH ht D h S s nm := by
  subst hre
  have hmemN : ∀ c : Bell, c.toNoun ∈ r.scc → ∃ nb, (envDoneS2 r (sfSnd CODE) order kids s).need c = some nb :=
    fun c hc => ⟨_, (envDoneS2_mem hc).1⟩
  have hbelN : ∀ c : Bell, c.toNoun ∉ r.scc → (envDoneS2 r (sfSnd CODE) order kids s).need c = r.env.need c ∧
      (envDoneS2 r (sfSnd CODE) order kids s).sure c = r.env.sure c := fun c hc => by
    simp [envDoneS2, envView, hc]
  have hok : ∀ c : Bell, (c ∈ callBells nm ∨ c ∈ trapBells nm) → CalleeLow r.scc ht D h c →
      OneCallOk r.env (envDoneS2 r (sfSnd CODE) order kids s) CODE JH ht D h S s c := by
    intro c hc hl
    obtain ⟨v, hv⟩ := hcode c hc
    obtain ⟨h1, h2⟩ := codePure_of hef hv
    refine ⟨h1, h2, fun u hu => hhot c u (by rw [← hring]; exact hu), ?_⟩
    by_cases hm : c.toNoun ∈ r.scc
    · exact Or.inr ⟨by rw [← hrs]; exact hm, envDoneS2_mem hm⟩
    · rcases hl with hl | ⟨hD, hlt⟩
      · exact absurd hl hm
      · exact Or.inl ⟨hD, hlt, (hbelN c hm).1, (hbelN c hm).2⟩
  refine oneStat_of_noAx0 hn (fun c hc => ?_) ?_
  · obtain ⟨v, hv⟩ := hcode c (Or.inr (meanBells_sub nm c hc))
    exact (codePure_of hef hv).1
  have h1 := hintAll_and (Q3 := fun ms p q c k => ((c.toNoun ∈ r.scc ∨ ∃ nb, memoNeed k (r.env.need c) = some nb) ∧
        (k = Option.none → ∀ nb, (envDoneS2 r (sfSnd CODE) order kids s).need c = some nb →
          SofIsTest (envDoneS2 r (sfSnd CODE) order kids s) CODE ms p q c nb)) ∧ CalleeLow r.scc ht D h c)
    (M3 := fun c k => ((meanKonst (envDoneS2 r (sfSnd CODE) order kids s) c k).isSome = true ∨
        c.toNoun ∈ r.scc ∨ ∃ nb, r.env.need c = some nb) ∧ CalleeLow r.scc ht D h c)
    (fun ms p q c k a b => And.intro a b) (fun c k a b => And.intro a b) nm Option.none hall
    ((shapeOKQT_hintAll _ _ nm Option.none).1 hlow)
  have h2 := hintAll_bells (R := fun x => x ∈ callBells nm)
    (Q' := SoftCallStat r.env (envDoneS2 r (sfSnd CODE) order kids s) CODE JH ht D h S s)
    (fun ms p q c k _ _ _ hc hq => ⟨hok c (Or.inl hc) hq.2, by
      by_cases hc' : c.toNoun ∈ r.scc
      · rw [(envDoneS2_mem hc').1]
        rcases k with _ | (a | ⟨a, d⟩) <;> exact ⟨_, rfl⟩
      · rcases hq.1.1 with hm | ⟨nb, hnb⟩
        · exact absurd hm hc'
        · exact ⟨nb, by rw [(hbelN c hc').1]; exact hnb⟩, hq.1.2⟩)
    nm Option.none (fun s e => by cases e) (fun x hx => hx) h1
  refine hintAll_meanBells (R := fun _ => True) (T := fun c => c ∈ trapBells nm)
    (fun c k hm _ ht => ?_) nm Option.none (fun _ _ => trivial) (fun c hc => hc) h2
  rcases hm.1 with h0 | hmem | ⟨nb, hnb⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hok c (Or.inr ht) hm.2, hmemN c hmem⟩
  · by_cases hc : c.toNoun ∈ r.scc
    · exact Or.inr ⟨hok c (Or.inr ht) hm.2, hmemN c hc⟩
    · exact Or.inr ⟨hok c (Or.inr ht) hm.2, nb, (hbelN c hc).1.trans hnb⟩

/-- Membership in the bells of a part (`callBells`, `trapBells`). -/
local macro "cb_sub " hr:ident : term =>
  `(fun c hc => $hr c (by simp [Comp.callBells, Comp.trapBells, hc]))

/-- **`HintAll` from facts of the bells**: `R` at the callee of every direct call (`callBells`),
`T` at the trap bell of every `%mean` (`trapBells`). -/
theorem hintAll_of_bells {R T : Bell → Prop} :
    ∀ (n : Nomm) (ms : Option Nomm), (∀ c ∈ Comp.callBells n, R c) → (∀ c ∈ Comp.trapBells n, T c) →
      HintAll (fun _ _ _ c _ => R c) (fun c _ => T c) ms n := by
  intro n
  induction n with
  | n0 _ => intro ms _ _; simp [HintAll]
  | n1 _ => intro ms _ _; simp [HintAll]
  | n3 p ihp => intro ms hr ht; simp only [HintAll]; exact ihp ms (cb_sub hr) (cb_sub ht)
  | n4 p ihp => intro ms hr ht; simp only [HintAll]; exact ihp ms (cb_sub hr) (cb_sub ht)
  | n11s _ q _ ihq => intro ms hr ht; simp only [HintAll]; exact ihq ms (cb_sub hr) (cb_sub ht)
  | cons p q ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
  | n5 p q ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
  | n7 p q ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq (some p) (cb_sub hr) (cb_sub ht)⟩
  | n10 _ p q ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
  | n11d _ p q _ ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
  | n12 p q ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
  | mean p t q _ k ihp ihq =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ht t (by simp [Comp.trapBells]), ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
  | n6 p q r ihp ihq ihr =>
    intro ms hr ht; simp only [HintAll]
    exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht), ihr ms (cb_sub hr) (cb_sub ht)⟩
  | n2 p q info ihp ihq =>
    intro ms hr ht
    rcases info with _ | ⟨c, k⟩
    · simp only [HintAll]; exact ⟨ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩
    · simp only [HintAll]
      exact ⟨hr c (by simp [Comp.callBells]), ihp ms (cb_sub hr) (cb_sub ht), ihq ms (cb_sub hr) (cb_sub ht)⟩

#check @hintAll_of_bells
#check @hintAll_and
#check @shapeOKQT_hintAll
#check @sofIsTest_done
#check @envDoneS2_sure_below
#check @envDoneS2_sure_mem
#check @member_done_sure
#print axioms member_done_sure
#check @final_prefix_sure
#check @final_pass_sure
#print axioms final_pass_sure
#print axioms final_prefix_sure
#print axioms sofIsTest_done
#print axioms envDoneS2_sure_mem
#check @oneStat_mem
#print axioms oneStat_mem

end Glue
end SkaModel
end Formalization
