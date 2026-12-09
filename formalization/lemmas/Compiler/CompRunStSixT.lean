import lemmas.Compiler.CompRunStSixAll
import lemmas.Compiler.CompRunDirectMonoP

/-! # `%6` of `+run` stated once at the models in `CM` (track M19)

The case `%6` of `+run` was proved once per model: `runLC` (`CompRunSix*.lean`, the original), then
its copies in the towers `R`, `RN`, `T`, `TN`, `TNG`, `TNGR`, `Hint` and `TG` (made by the generators
`runr.py`, `runn.py`, `runt.py`, `runhintr.py`, `ringchaint.py`, `ringchaintn.py`).  Tracks K37 and K42
had stated it on any run state (`linkM_six`, `res_sixM` under `%done` and `%pick`, `linkM_sixNext`
under `%next`), the parts that read `soft.gen` as parameters; here those parameters are given at
`MT` (no soft key) and the case becomes one lemma on every goal against ANY model in `CM` whose case
`%6` is the text of the models (`hR`, the model equation):

* the parts at `MT`: `sixTailT_at`, `sixTailT_res` (the tail `sixTail`: `cr6s_tail`, `six_tail_res`),
  `kerfTestT_at` (the test `kerfTest`: `cr6tk_eq`), `kerfT_at`, `kerfT_res` (`+kerf`: `comp_kerf_all`,
  `kerf_inv`), `lazyShutT_at`, `lazyShutT_res` (`+lazy-shut`: `comp_lazy_shut`, `lazyShut_inv`);
* `sixNextSimpleC_eqT`, `sixNextForkC_eqT`, **`sixNextLC_eqT`**: the text `sixNextLC` of the models is
  `sixNextM` at `MT`;
* `sixT`: the case of the models (`sixNextLC` under `%next`, `sixM` at `MT` under `%done` and `%pick`);
* **`linkT_six`**: the link of the case on every goal with the invariant;
* **`resT_six`**: what the case returns (`res_sixM`, `res_sixNextM`).

Every copy of the case (`comp_run_n6_all*`, `res_n6_all*`) is one of these two lemmas at its model. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The parts that read `soft.gen`, at `MT` -/

/-- **The tail of `%6` at a rest with no soft key is `sixTail`** (`cr6s_tail`). -/
theorem sixTailT_at (h7 : slot? 7 ctx = some compK) : SixTailAt MT sixTail ctx :=
  fun x g nexCond lazy Yn V6 V5 V4 V3 V2 V1 V0 B1 B2 SAM hx hf hs ap hl =>
    cr6s_tail h7 x hx g nexCond lazy Yn V6 V5 V4 V3 V2 V1 V0 B1 B2 SAM hf hs ap hl

/-- **What `sixTail` returns** (`six_tail_res`). -/
theorem sixTailT_res : SixTailRes MT sixTail :=
  fun _ _ _ _ _ hc hl ap hd h => six_tail_res hc hl ap hd h

/-- **The test of `+kerf` at a rest with no soft key is `kerfTest`** (`cr6tk_eq`). -/
theorem kerfTestT_at (h7 : slot? 7 ctx = some compK) (p q r : Nomm) :
    KerfTestAt MT (fun laz _ => kerfTest q r laz) ctx p q r :=
  fun x g laz th region mono sup LEP hx => cr6tk_eq h7 p q r laz th region x hx g mono sup LEP

/-- **`+kerf` at a rest with no soft key is `kerf`** (`comp_kerf_all`). -/
theorem kerfT_at (h7 : slot? 7 ctx = some compK) : KerfAt MT kerf ctx := by
  intro x g n hx hl
  obtain ⟨hc, hl', hm⟩ := comp_ctx_pill ctx h7
  exact comp_kerf_all hc hl' hm x g n (walk_mdP hx g.bo hl)

/-- **What `kerf` returns** (`kerf_inv`). -/
theorem kerfT_res : KerfRes MT kerf := by
  intro g g' n out pro h
  obtain ⟨laz, th⟩ := n
  exact kerf_inv h

/-- **`+lazy-shut` at a rest with no soft key is `lazyShut`** (`comp_lazy_shut`). -/
theorem lazyShutT_at (h7 : slot? 7 ctx = some compK) : LazyShutAt MT lazyShut ctx :=
  fun x g o laz hx hl => comp_lazy_shut h7 x hx g o laz (walk_mdP hx o hl)

/-- **What `lazyShut` returns** (`lazyShut_inv`). -/
theorem lazyShutT_res : LazyShutRes MT lazyShut :=
  fun _ _ _ _ _ hl h => lazyShut_inv hl h

/-! ## The text of the models is the case on `MT` -/

/-- The simple branch of the models is `sixNextSimpleM` at `MT` with the tail `sixTail`. -/
theorem sixNextSimpleC_eqT (cod : Bell → Option Bool)
    (rp rq rr : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) :
    sixNextSimpleC cod rp rq rr p laz th region = sixNextSimpleM MT cod rp rq rr sixTail p laz th region := by
  simp only [sixNextSimpleC, sixNextSimpleM, sixRunsM, sixSectM, sixCondM, sixTail, lift_T, bind_assoc]

/-- The fork branch of the models is `sixNextForkM` at `MT` with `lazyShut`. -/
theorem sixNextForkC_eqT (cod : Bell → Option Bool)
    (rp rq rr : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) :
    sixNextForkC cod rp rq rr p laz th region = sixNextForkM MT cod rp rq rr lazyShut p laz th region := by
  simp only [sixNextForkC, sixNextForkM, sixRunsM, sixForkSectM, sixForkCondM, lift_T, bind_assoc]

/-- **The case `%6` under `%next` of the models is `sixNextM` at `MT`**, with the tail `sixTail`,
the test `kerfTest`, `kerf` and `lazyShut`. -/
theorem sixNextLC_eqT (cod : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy CSet) (th : Jmp) (region : List Nat),
      sixNextLC cod rp rq rr p q r fuel laz th region
        = sixNextM MT cod rp rq rr sixTail (fun laz _ => kerfTest q r laz) kerf lazyShut p q r fuel laz th region := by
  intro fuel
  induction fuel with
  | zero => intro laz th region; rfl
  | succ n ih =>
    intro laz th region
    simp only [sixNextLC, sixNextM, ih, sixNextSimpleC_eqT, sixNextForkC_eqT, lift_T]
    cases leap laz q r with
    | none => rfl
    | some l =>
      cases l with
      | some v => rfl
      | none =>
        dsimp only
        split
        · funext g
          simp only [kerfTest]
          split <;> rename_i hk <;> simp [hk]
        · rfl

/-! ## The case on every goal -/

/-- **The case `%6` of the models in `CM`** (`runLC`, `runLCM`, `runLCMR`, `runLCHR`): `sixNextLC`
at the fuel `3` under `%next`, `sixM` at `MT` with the tail `sixTail` under `%done` and `%pick`. -/
noncomputable def sixT (cd : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (p q r : Nomm) : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)
  | CGoalL.next laz th, region => sixNextLC cd rp rq rr p q r 3 laz th region
  | CGoalL.done, region => sixM MT cd rp rq rr sixTail p CGoalL.done region
  | CGoalL.pick z o, region => sixM MT cd rp rq rr sixTail p (CGoalL.pick z o) region

/-- **The case `%6` of `+run` on every goal with the invariant, against a model in `CM`**: any `R`
whose case `%6` is `sixT cd` of its runs of `p`, `q`, `r` (`hR`, the model equation), from the
links and results of the three parts (the branches in the case's region and in every region
`rid :: region`), `+past-fork` over the test and no `%10` at axis `0` in the branches (`+leap`).
Every copy of `comp_run_n6_all` is this lemma at its model. -/
theorem linkT_six (hYk : YOkM MT X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p q r : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n6 p q r) goal region = sixT cd (R p) (R q) (R r) p q r goal region)
    (hpn : PastForkAt ctx cd p) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (hP : ∀ goal g, GInv g goal → LinkM MT R ctx X Y p goal region g) (hPr : ResForR R p region)
    (hQ0 : ∀ goal g, GInv g goal → LinkM MT R ctx X Y q goal region g) (hQ0r : ResForR R q region)
    (hR0 : ∀ goal g, GInv g goal → LinkM MT R ctx X Y r goal region g) (hR0r : ResForR R r region)
    (hQ : ∀ rid goal g, GInv g goal → LinkM MT R ctx X Y q goal (rid :: region) g)
    (hQr : ∀ rid, ResForR R q (rid :: region))
    (hRl : ∀ rid goal g, GInv g goal → LinkM MT R ctx X Y r goal (rid :: region) g)
    (hRr : ∀ rid, ResForR R r (rid :: region))
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    LinkM MT R ctx X Y (Nomm.n6 p q r) goal region g := by
  cases goal with
  | next laz th =>
    intro x mono sup hx hX
    rw [hR, sixT, sixNextLC_eqT]
    exact (linkM_sixNext (M := MT) ⟨hYk, h7, sixTailT_at h7, sixTailT_res, kerfTestT_at h7 p q r, kerfT_at h7,
      kerfT_res, lazyShutT_at h7, lazyShutT_res, hpn, hq, hr, hP, fun goal s nex s' hi h => hPr goal s s' nex hi h,
      hQ, fun rid goal s nex s' hi h => hQr rid goal s s' nex hi h, hRl,
      fun rid goal s nex s' hi h => hRr rid goal s s' nex hi h⟩ 0 laz th g hinv).1 x mono sup hx hX
  | done =>
    refine linkM_congr (by rw [hR, sixT]) (linkM_six MT hYk h7 cd (R p) (R q) (R r) sixTail (sixTailT_at h7) p q r
      region hpn CGoalL.done (fun _ _ h => by cases h) (fun yes nuh g' hd => hP _ g' ⟨hd, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)
      (fun yes nuh s nex s' hi h => hPr _ s s' nex hi h) (hQ0 _) (fun s nex s' hi h => hQ0r _ s s' nex hi h)
      (hR0 _) (fun s nex s' hi h => hR0r _ s s' nex hi h) g hinv)
  | pick z o =>
    refine linkM_congr (by rw [hR, sixT]) (linkM_six MT hYk h7 cd (R p) (R q) (R r) sixTail (sixTailT_at h7) p q r
      region hpn (CGoalL.pick z o) (fun _ _ h => by cases h)
      (fun yes nuh g' hd => hP _ g' ⟨hd, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)
      (fun yes nuh s nex s' hi h => hPr _ s s' nex hi h) (hQ0 _) (fun s nex s' hi h => hQ0r _ s s' nex hi h)
      (hR0 _) (fun s nex s' hi h => hR0r _ s s' nex hi h) g hinv)

/-- **What the case `%6` of `+run` returns, against a model in `CM`**: any `R` whose case `%6` is
`sixT cd` of its runs (`hR`), from the results of the three parts and no `%10` at axis `0` in the
branches.  Every copy of `res_n6_all` is this lemma at its model. -/
theorem resT_six (cd : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (p q r : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n6 p q r) goal region = sixT cd (R p) (R q) (R r) p q r goal region)
    (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r) (hPr : ResForR R p region) (hQ0r : ResForR R q region)
    (hR0r : ResForR R r region) (hQr : ∀ rid, ResForR R q (rid :: region))
    (hRr : ∀ rid, ResForR R r (rid :: region)) : ResForR R (Nomm.n6 p q r) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  cases goal with
  | next laz th =>
    rw [sixT, sixNextLC_eqT] at h
    exact res_sixNextM (M := MT) sixTailT_res kerfT_res lazyShutT_res hq hr
      (fun goal s nex s' hi h => hPr goal s s' nex hi h) (fun rid goal s nex s' hi h => hQr rid goal s s' nex hi h)
      (fun rid goal s nex s' hi h => hRr rid goal s s' nex hi h) 0 laz th g hi nex g' h
  | done =>
    exact res_sixM (M := MT) (fun yes nuh s nex s' hi h => hPr _ s s' nex hi h) sixTailT_res CGoalL.done
      (fun s nex s' hi h => hQ0r _ s s' nex hi h) (fun s nex s' hi h => hR0r _ s s' nex hi h)
      (fun _ _ h => by cases h) g g' nex hi h
  | pick z o =>
    exact res_sixM (M := MT) (fun yes nuh s nex s' hi h => hPr _ s s' nex hi h) sixTailT_res (CGoalL.pick z o)
      (fun s nex s' hi h => hQ0r _ s s' nex hi h) (fun s nex s' hi h => hR0r _ s s' nex hi h)
      (fun _ _ h => by cases h) g g' nex hi h

end Compiler
end Formalization

#print axioms Formalization.Compiler.linkT_six
#print axioms Formalization.Compiler.resT_six
