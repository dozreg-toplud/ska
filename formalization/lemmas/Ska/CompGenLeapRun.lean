import lemmas.Ska.CompGenLeapFill
import lemmas.Ska.CompSixFuel
import lemmas.Ska.SixForkRunTail

/-!
# The `%6` head that leaps at the parked goal: the rest's run in the class (track B32)

`Glue.ParkSix` asked, of the parked `%6` head (`Glue.SixHead`), the cons's run where the head's first step
at the parked goal `[bunt ~ [o ofSure u]]` is `+leap` (neither `+kerf`, phase S, nor `+fork`).  That step
(`sixNextLC_leapStep`) is: `+leap` finds the rest and the `by`s, the rest runs at fuel `2`, then
`copyAll` copies the `by`s.  Here the rest's run is PROVED in the class, so that what is left is the copy
step alone (`LeapCopyG`, asked by `Glue.SixLeapCopy`):

* the rest is parked again at `o` or entry-free (`leap_parkAt`), its need at `o` inside `u`
  (`SubSure`, `CompGenLeapPark.lean`), so its goal is in `PremG` (**`premG_parkRest`**, through BF3's
  `premG_kid`);
* `+leap` of the rest finds nothing (`LeapTwice`, from the head's `NoAx0`: `passN_posL`, `leap_twice`), so
  its run at fuel `2` is the run at fuel `3` (`sixNextLC_leap_none`), `runLC`'s, and its first step is
  `+kerf` (`nextG7_sixKerf`), phase S (`nextG7_sixNone`), or `+fork` (the premise `SixForkPark`'s
  statement, taken here as `HF`); the entry-free rest is phase S at an entry-free goal (`closed0_n6_ent`);
* **`runG7_sixLeap`**: the head in `RunG7` at the parked goals whose first step is `+leap`, from the
  rest's run and the copy step `LeapCopyG`.

No fuel parameter is needed: after one `+leap` the rest leaps no more (`LeapTwice`), so fuel `2` and `3`
agree (B31's notes 7.2 asked for an induction on fuel; the induction has one step).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The rest's goal is in `PremG`** (track B32): a `PremG` at `[bunt ~ [o ofSure u]]` gives it at
`[bunt ~ [o ofSure w]]` when `w`'s need is inside `u`'s (the rest of a `+leap` there, `leap_parkAt`). -/
theorem premG_parkRest {o : Nat} {u w : Sure S} {th : Jmp} {g : Gen Map}
    (G : PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) th g) (Sb : SubSure u w) :
    PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure w)]) th g := by
  have he : (o, ofSure u) ∈ entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) := by
    rw [entries_park]; exact List.mem_singleton_self _
  obtain ⟨hk, hk', hb⟩ := G.goal.lab _ he
  obtain ⟨du, ru⟩ := G.goal.eregs _ he
  have hj := G.goal.jmp
  have ta := G.ta
  obtain ⟨args, j⟩ := th
  simp only at ta hj
  subst ta
  exact (premG_kid (u := w) (n := w.ned) G.bo hj.1 hj.2 hk hk' hb (Sb.2.1 du)
    (fun r hr => ⟨ru r (Sb.1 r hr), G.ec _ he r (Sb.1 r hr)⟩) (Sb.2.2 (G.ecl _ he)) G.drop G.up G.clr G.cb).1

/-- **The copy step of a `+leap` at the parked goal** (track B32; B31's notes 7.1; what `Glue.SixLeapCopy`
asks, NOT PROVED): `+leap` at `[bunt ~ [o ofSure u]]` gives the rest and the `by`s; the rest's run at fuel
`2` in the class at its goal (`RunOKGen`, growth from below `o`, `ResG`, tags: what `runG7_sixLeap` proves
of it); then `copyAll` of the `by`s (each `[bunt ~ [o ofSure d]]`, a need on the subject, filled from it:
`leap_parkFill`) gives the class's clauses at the parked goal: the frame (the `by`s' registers kept
through the rest's run, `copyL`'s blocks, `CopyOKL`, `copyL_apart`), the front at `o` joined from the
rest's and the copies' (`leap_parkFill` at `SureOn`), `sem`, `semB`, `ResG`, tags. -/
def LeapCopyG (lib : Lib) (N : Needs) (P : Noun → Prop) (f : Noun) (env : CallEnv) (sup : Option Nomm)
    (c a b : Nomm) : Prop :=
  ∀ {region : List Nat} {g0 g' g1 : Gen Map} {o : Nat} {u : Sure S} {th : Jmp} {rest : Lazy S}
    {bys : List (Lazy S)} {nex' nex : NextL S} {Q' : Wit},
    PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) th g0 → TagOK region g0 o →
    leap (mk Sure.bunt [] [(o, ofSure u)]) a b = some (some (rest, bys)) →
    sixNextLC env.cod (runLC env sup c) (runLC env sup a) (runLC env sup b) c a b 2 rest th region g0 =
      some (nex', g') →
    RunOKGen lib N P f rest th Q' false g0 g' nex' → GrowFrom (fun _ => True) ((entries rest).map Prod.fst) g0 g' →
    ResG (Map := Map) rest g0 g' nex'.laz → TagCS region g0 g' → (∀ e ∈ entries nex'.laz, TagOK region g' e.1) →
    copyAll nex' bys g' = some (nex, g1) →
    ∃ Q : Wit, RunOKGen lib N P f (mk Sure.bunt [] [(o, ofSure u)]) th Q false g0 g1 nex ∧
      GrowFrom (fun _ => True) ((entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S)).map Prod.fst) g0 g1 ∧
      ResG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) g0 g1 nex.laz ∧ TagCS region g0 g1 ∧
      ∀ e ∈ entries nex.laz, TagOK region g1 e.1

/-- **The `%6` head that leaps at the parked goal is in the class there** (track B32; B31's notes 7.2,
7.3): at `[bunt ~ [o ofSure u]]` where the first step is `+leap` (not `KerfStep`, `SimpleStep`,
`ForkStep`), the head is in `RunG7` with the parked label re-pointable (`fun _ => True`; the rest may
fork it), from the test in the class at `%pick`, the branches in `NextGC0`, the head's `NoAx0`, the
fork's statement `HF` (`Glue.SixForkPark`'s) and the copy step `HC`.  The rest's run is proved
(`premG_parkRest`, `LeapTwice`, `sixNextLC_leap_none`, the kerf / phase S / fork lemmas). -/
theorem runG7_sixLeap (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fc fa fb : Noun}
    {c a b : Nomm} (M : MinkC6 lib P f fc fa fb) (Hc : DoneGS S Map lib N env P fc c true)
    (Ha : NextGC0 (S := S) (Map := Map) lib N env P fa a) (Hb : NextGC0 (S := S) (Map := Map) lib N env P fb b)
    (h0 : Bake.NoAx0 (Nomm.n6 c a b))
    (HF : ∀ {sup : Option Nomm}, RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = mk Sure.bunt [] [(o, ofSure u)]) ∧ ForkStep L a b)
      lib N P f (runLC env sup (Nomm.n6 c a b)))
    (HC : ∀ {sup : Option Nomm}, LeapCopyG (S := S) (Map := Map) lib N P f env sup c a b) :
    ∀ {sup : Option Nomm}, RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = mk Sure.bunt [] [(o, ofSure u)]) ∧
        ¬ KerfStep L a b ∧ ¬ SimpleStep L a b ∧ ¬ ForkStep L a b)
      lib N P f (runLC env sup (Nomm.n6 c a b)) := by
  intro sup region g0 g1 L th nex G hE hT hr
  obtain ⟨⟨u, o, rfl⟩, hK, hS, hF⟩ := hE
  have hr3 : sixNextLC env.cod (runLC env sup c) (runLC env sup a) (runLC env sup b) c a b (2 + 1)
      (mk Sure.bunt [] [(o, ofSure u)]) th region g0 = some (nex, g1) := hr
  obtain ⟨rest, bys, nex', g', hl, hr2, hc⟩ := sixNextLC_leapStep hr3 hK hS hF
  obtain ⟨Pr, -, Sb, -⟩ := leap_parkAt hl (fun _ _ => True) (A 0) (A 0)
  have LT : leap rest a b = some Option.none := by
    obtain ⟨pas0, hp0, hpos⟩ := passN_posL _ h0
    exact leap_twice (laz := mk Sure.bunt [] [(o, ofSure u)]) (fun pas hp e he => by
      have : pas = pas0 := Option.some.inj (hp.symm.trans hp0)
      subst this; exact (hpos e he).1) rest bys hl
  have hTo : TagOK region g0 o := hT (o, ofSure u) (by rw [entries_park]; exact List.mem_singleton_self _)
  have Hr : ∃ Q' : Wit, RunOKGen lib N P f rest th Q' false g0 g' nex' ∧
      GrowFrom (fun _ => True) ((entries rest).map Prod.fst) g0 g' ∧ ResG (Map := Map) rest g0 g' nex'.laz ∧
      TagCS region g0 g' ∧ ∀ e ∈ entries nex'.laz, TagOK region g' e.1 := by
    rcases Pr with rfl | ⟨w, rfl⟩
    · have he0 : entries (mk Sure.bunt [] [] : Lazy S) = [] := entries_ofSure _
      have hr4 : runLC env sup (Nomm.n6 c a b) (CGoalL.next (mk Sure.bunt [] []) th) region g0 = some (nex', g') := by
        rw [runLC_six_nextE env sup c a b he0 th region,
          ← sixNextLC_fork_free env.cod (runLC env sup c) (runLC env sup a) (runLC env sup b) c a b 1 Sure.bunt th
            region]
        exact hr2
      obtain ⟨Q', R', GR, Rs, T, E⟩ := closed0_n6_ent lib N env M Hc Ha Hb G.toSure he0 hr4
      exact ⟨Q', R', GR.toFrom, Rs, T, E⟩
    · have Gw : PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure w)]) th g0 := premG_parkRest G Sb
      have hr4 : runLC env sup (Nomm.n6 c a b) (CGoalL.next (mk Sure.bunt [] [(o, ofSure w)]) th) region g0 =
          some (nex', g') :=
        (congrFun (sixNextLC_leap_none env.cod (runLC env sup c) (runLC env sup a) (runLC env sup b) c a b 0 1 _ th
          region LT) g0).symm.trans hr2
      have hTw : ∀ e ∈ entries (mk Sure.bunt [] [(o, ofSure w)] : Lazy S), TagOK region g0 e.1 := fun e he => by
        rw [entries_park] at he; rw [List.mem_singleton.mp he]; exact hTo
      by_cases hK2 : KerfStep (mk Sure.bunt [] [(o, ofSure w)] : Lazy S) a b
      · obtain ⟨Q', R', g, -, Rs, T, E⟩ :=
          nextG7_sixKerf lib N env M Hc Ha Hb Gw ⟨(flatFree_park w o).1, hK2⟩ hTw hr4
        exact ⟨Q', R', fun gb hb _ => g gb hb fun _ _ h => False.elim h, Rs, T, E⟩
      by_cases hS2 : SimpleStep (mk Sure.bunt [] [(o, ofSure w)] : Lazy S) a b
      · obtain ⟨Q', R', g, -, Rs, T, E⟩ := nextG7_sixNone lib N env M Hc Ha Hb Gw hS2 hTw hr4
        exact ⟨Q', R', fun gb hb _ => g gb hb fun _ _ h => False.elim h, Rs, T, E⟩
      have hne := Bool.eq_false_iff.mpr fun h => hS2 ⟨LT, h⟩
      obtain ⟨Q', R', g, -, Rs, T, E⟩ :=
        HF Gw ⟨⟨w, o, rfl⟩, LT, hne, Bool.eq_false_iff.mpr fun h => hK2 ⟨LT, hne, h⟩⟩ hTw hr4
      exact ⟨Q', R', g, Rs, T, E⟩
  obtain ⟨Q', R', Gr', Rs', T', E'⟩ := Hr
  obtain ⟨Q, R, Gr, Rs, T, E⟩ := HC G hTo hl hr2 R' Gr' Rs' T' E' hc
  exact ⟨Q, R, Gr, fun _ _ _ => trivial, Rs, T, E⟩

#check @premG_parkRest
#check @LeapCopyG
#check @runG7_sixLeap
#print axioms premG_parkRest
#print axioms runG7_sixLeap

end Comp
end SkaModel
end Formalization
