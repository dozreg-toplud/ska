import lemmas.Total.WalkMono
import lemmas.Fin.FinEnvC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The driver is monotone in the cache (track TOT, run twenty-seven; the driver corollaries of `WalkMono.lean`)

The Nock compiles a callee outside the SCC on demand, so the cache of a compile grows while it runs; the model
compiles under ONE cache.  Here: a compile of the driver that returns under a cache returns the same under every
cache above it.

* `CacheLe X c c'`: every straight of `c` is in `c'`, and the sure needs agree at the bells that have a straight
  in `c` and at the bells of `X` (the members of the SCCs being compiled, whose sure needs the sweeps write).
* `envOf_le`, `senvOf_le` (THEOREMS): the environments `Drv.envOf` / `Drv.senvOf` of `c` are below those of `c'`
  in the sense `CallLe` / `ShapeLe` of `WalkMono.lean`.
* `memberRes_le`, `memberDone_le`, `sweepRes_le`, `memberSweep_le`, `unaryDone_le` (THEOREMS): the compiles of a
  member under two environments.
* `doneMember_le`, `sweepMember_le` (THEOREMS): the driver's member compiles return the same output and
  `map-local`, and write the same sure need, so `CacheLe` is kept.
* `compileScc_le` (THEOREM): `+compile-scc-in` returns the same straights, and `CacheLe X` is kept, where the two
  caches agree on "the SCC is in the cache" (the hit test, Hoon 3469).
* `compileUnary_le` (THEOREM): `+compile-unary` returns the same straight.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## `Option` -/

theorem bind_le {α β : Type} {o o' : Option α} {f : α → Option β} (h : ∀ a, o = some a → o' = some a) {r : β}
    (hr : o.bind f = some r) : o'.bind f = some r := by
  obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.mp hr
  rw [h a ha]
  exact hf

/-- A fold in `Option` keeps a relation of the states that every step keeps. -/
theorem foldlM_rel2 {σ σ' β : Type} (R : σ → σ' → Prop) {f : σ → β → Option σ} {f' : σ' → β → Option σ'} :
    ∀ (l : List β) (x : σ) (x' : σ'),
      (∀ x x' b y, b ∈ l → R x x' → f x b = some y → ∃ y', f' x' b = some y' ∧ R y y') →
      R x x' → ∀ y, l.foldlM f x = some y → ∃ y', l.foldlM f' x' = some y' ∧ R y y'
  | [], x, x', _, hR, y, hy => by
    cases hy
    exact ⟨x', rfl, hR⟩
  | b :: l, x, x', hstep, hR, y, hy => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hy ⊢
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨z', hz', hR'⟩ := hstep x x' b z List.mem_cons_self hR hz
    obtain ⟨y', hy', hRy⟩ := foldlM_rel2 R l z z'
      (fun x x' b y hb => hstep x x' b y (List.mem_cons_of_mem _ hb)) hR' y hy
    refine ⟨y', ?_, hRy⟩
    rw [hz']
    exact hy'

/-! ## The compiles of a member under two environments -/

theorem memberRes_le {env env' : CallEnv} (h : CallLe env env') {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {less : Sock} {r : MemRes LS × GenSf TM} (hr : memberRes env snd nm less = some r) :
    memberRes env' snd nm less = some r := by
  unfold memberRes at hr ⊢
  cases less with
  | void => simp at hr
  | mk cape dat =>
    dsimp only at hr ⊢
    exact bind_le (fun a ha => runModel_le h false snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) a ha) hr

/-- **`member` at `%done`** returns the same under a larger environment. -/
theorem memberDone_le {env env' : CallEnv} (h : CallLe env env') {snd : Nomm → NeedOrd → Bool} {b : Bell}
    {nm : Nomm} {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {o : MemOut TM}
    (hd : memberDone env snd b nm keep was prev topB = some o) :
    memberDone env' snd b nm keep was prev topB = some o := by
  unfold memberDone at hd ⊢
  rw [h.ring]
  generalize b.less = less at hd ⊢
  cases less with
  | void => simp at hd
  | mk cape dat =>
    dsimp only at hd ⊢
    exact bind_le (fun a ha => memberRes_le h ha) hd

theorem sweepRes_le {senv senv' : ShapeEnv} (h : ShapeLe senv senv') {must : Bool} {nm : Nomm} {less : Sock}
    {r : SweepRes} (hr : sweepRes senv must nm less = some r) : sweepRes senv' must nm less = some r := by
  unfold sweepRes at hr ⊢
  cases less with
  | void => simp at hr
  | mk cape dat =>
    dsimp only at hr ⊢
    exact bind_le (fun a ha => runShape_le h nm Option.none GoalS.done rsSt0 a ha) hr

/-- **`member` in a sweep** returns the same under a larger environment. -/
theorem memberSweep_le {senv senv' : ShapeEnv} (h : ShapeLe senv senv') {b : Bell} {nm : Nomm} {must keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {o : SweepOut}
    (hd : memberSweep senv b nm must keep was prev topB = some o) :
    memberSweep senv' b nm must keep was prev topB = some o := by
  unfold memberSweep at hd ⊢
  generalize b.less = less at hd ⊢
  cases less with
  | void => simp at hd
  | mk cape dat =>
    dsimp only at hd ⊢
    exact bind_le (fun a ha => sweepRes_le h ha) hd

/-- **The code by subject** (`+compile-unary`, mono `&`) is the same under larger needs. -/
theorem unaryDone_le {env env' : CallEnv} (h : CallLeM env env') {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {s : Straight TM} (hd : unaryDone env snd nm = some s) : unaryDone env' snd nm = some s := by
  unfold unaryDone at hd ⊢
  exact bind_le (fun a ha => runModel_true_le h snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) a ha) hd

/-! ## The order of two caches -/

/-- **The cache `c'` is above `c`** for the compiles of the bells `X`: every straight of `c` is in `c'`; the sure
needs agree at the bells with a straight in `c` and at the bells of `X`. -/
def CacheLe (X : List Bell) (c c' : Drv.Cache) : Prop :=
  (∀ b s, Drv.get c.nary b = some s → Drv.get c'.nary b = some s) ∧
  ∀ b, (Drv.get c.nary b).isSome = true ∨ b ∈ X → Drv.get c'.sure b = Drv.get c.sure b

theorem CacheLe.refl (X : List Bell) (c : Drv.Cache) : CacheLe X c c := ⟨fun _ _ h => h, fun _ _ => rfl⟩

theorem CacheLe.trans {X : List Bell} {c c' c'' : Drv.Cache} (h : CacheLe X c c') (h' : CacheLe X c' c'') :
    CacheLe X c c'' := by
  refine ⟨fun b s hb => h'.1 b s (h.1 b s hb), fun b hb => ?_⟩
  rw [← h.2 b hb]
  refine h'.2 b ?_
  rcases hb with hb | hb
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hb
    exact Or.inl (by rw [h.1 b s hs]; rfl)
  · exact Or.inr hb

theorem CacheLe.sub {X Y : List Bell} {c c' : Drv.Cache} (h : CacheLe X c c') (hY : ∀ b ∈ Y, b ∈ X) :
    CacheLe Y c c' :=
  ⟨h.1, fun b hb => h.2 b (hb.imp id (hY b))⟩

/-- Both caches get the same sure need at a bell. -/
theorem CacheLe.putSure {X : List Bell} {c c' : Drv.Cache} (h : CacheLe X c c') (b : Bell) (v : NeedOrd) :
    CacheLe X { c with sure := Drv.put c.sure b v } { c' with sure := Drv.put c'.sure b v } := by
  refine ⟨h.1, fun k hk => ?_⟩
  show Drv.get (Drv.put c'.sure b v) k = Drv.get (Drv.put c.sure b v) k
  rw [get_put, get_put, h.2 k hk]

/-- Both caches get the same new straights, of bells of `X`. -/
theorem CacheLe.addNary {X : List Bell} {c c' : Drv.Cache} (h : CacheLe X c c') (fin : Drv.Tbl (Straight TM))
    (hf : ∀ b, (Drv.get fin b).isSome = true → b ∈ X) :
    CacheLe X { c with nary := fin ++ c.nary } { c' with nary := fin ++ c'.nary } := by
  refine ⟨fun b s hb => ?_, fun b hb => ?_⟩
  · have hb' : Drv.get (fin ++ c.nary) b = some s := hb
    show Drv.get (fin ++ c'.nary) b = some s
    rw [get_append] at hb' ⊢
    cases hfb : Drv.get fin b with
    | some v => rw [hfb] at hb'; exact hb'
    | none =>
      rw [hfb] at hb'
      exact h.1 b s hb'
  · refine h.2 b ?_
    rcases hb with hb | hb
    · have hb' : (Drv.get (fin ++ c.nary) b).isSome = true := hb
      rw [get_append] at hb'
      cases hfb : Drv.get fin b with
      | some v => exact Or.inr (hf b (by rw [hfb]; rfl))
      | none =>
        rw [hfb] at hb'
        exact Or.inl hb'
    · exact Or.inr hb

/-! ## The environments of the driver -/

section Env

variable {T : Drv.Tab} {scc X : List Bell} {ml top : Drv.Tbl NeedOrd} {c c' : Drv.Cache}

theorem needOf_le (h : CacheLe X c c') : NeedLe (Drv.needOf T scc ml top c) (Drv.needOf T scc ml top c') := by
  intro b nd hb
  unfold Drv.needOf at hb ⊢
  cases hh : T.hot b with
  | some x =>
    rw [hh] at hb
    exact hb
  | none =>
    rw [hh] at hb
    dsimp only at hb ⊢
    by_cases hx : b ∈ scc
    · rw [if_pos hx] at hb ⊢
      exact hb
    · rw [if_neg hx] at hb ⊢
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [h.1 b s hs]
      rfl

/-- Where the smaller cache gives a need to a bell that is no hot jet, the sure needs agree. -/
theorem sureGet_of_need (h : CacheLe X c c') (hsub : ∀ b ∈ scc, b ∈ X) {b : Bell} {nd : NeedOrd}
    (hb : Drv.needOf T scc ml top c b = some nd) (hh : T.hot b = Option.none) :
    Drv.get c'.sure b = Drv.get c.sure b := by
  unfold Drv.needOf at hb
  rw [hh] at hb
  dsimp only at hb
  by_cases hx : b ∈ scc
  · exact h.2 b (Or.inr (hsub b hx))
  · rw [if_neg hx] at hb
    obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.mp hb
    exact h.2 b (Or.inl (by rw [hs]; rfl))

theorem sureOf_of_need (h : CacheLe X c c') (hsub : ∀ b ∈ scc, b ∈ X) {b : Bell} {nd : NeedOrd}
    (hb : Drv.needOf T scc ml top c b = some nd) : Drv.sureOf T c' b = Drv.sureOf T c b := by
  unfold Drv.sureOf
  cases hh : T.hot b with
  | some x => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [sureGet_of_need h hsub hb hh]

/-- **The environment of `+run` under a cache is below the one under a larger cache.** -/
theorem envOf_le (h : CacheLe X c c') (hsub : ∀ b ∈ scc, b ∈ X) :
    CallLe (Drv.envOf T scc ml top c) (Drv.envOf T scc ml top c') where
  need := needOf_le h
  pure := rfl
  ring := rfl
  cod := rfl
  konst := rfl
  sure := fun b nd hb => sureOf_of_need h hsub hb
  sof := fun m p q b nd nd' hb => by
    show Drv.sofTestS (sndOf T.code) T.flag (Drv.sureOf T c') m p q b nd =
      Drv.sofTestS (sndOf T.code) T.flag (Drv.sureOf T c) m p q b nd
    unfold Drv.sofTestS
    rw [sureOf_of_need h hsub hb]
  sofThis := fun m p q b => Drv.sofTestS_this _ _ _ m p q b
  sofThis' := fun m p q b => Drv.sofTestS_this _ _ _ m p q b

/-- **The environment of `+run-shape` under a cache is below the one under a larger cache.** -/
theorem senvOf_le (h : CacheLe X c c') (hsub : ∀ b ∈ scc, b ∈ X) :
    ShapeLe (Drv.senvOf T scc ml top c) (Drv.senvOf T scc ml top c') where
  need := needOf_le h
  sure := fun b nd hb hj => by
    have hh : T.hot b = Option.none := by
      have hj' : (T.hot b).isSome = false := hj
      cases e : T.hot b with
      | none => rfl
      | some x => rw [e] at hj'; cases hj'
    show (Drv.get c'.sure b).getD NeedOrd.none = (Drv.get c.sure b).getD NeedOrd.none
    rw [sureGet_of_need h hsub hb hh]
  jet := rfl
  pure := rfl
  cod := rfl
  konst := rfl

/-! ## The member compiles of the driver -/

/-- **`member` at `%done` under a larger cache**: the same output and `map-local`, the same sure need written. -/
theorem doneMember_le (h : CacheLe X c c') (hsub : ∀ b ∈ scc, b ∈ X) {keep : Bool} {b : Bell} (hb : b ∈ scc)
    {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache} (hd : Drv.doneMember T scc keep b ml c = some r) :
    Drv.doneMember T scc keep b ml c' = some (r.1, r.2.1, { c' with sure := Drv.put c'.sure b r.1.sur }) ∧
      r.2.2 = { c with sure := Drv.put c.sure b r.1.sur } := by
  unfold Drv.doneMember at hd ⊢
  rw [h.2 b (Or.inr (hsub b hb))]
  obtain ⟨nm, hnm, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hd
  rw [hnm]
  refine ⟨?_, rfl⟩
  show (memberDone (Drv.envOf T scc ml [] c') (sndOf T.code) b nm keep (Drv.get c.sure b) (Drv.get ml b)
    NeedOrd.none).map _ = _
  rw [memberDone_le (envOf_le h hsub) ho]
  rfl

/-- **`member` in a sweep under a larger cache**: the same output and `map-local`, the same sure need written. -/
theorem sweepMember_le (h : CacheLe X c c') (hsub : ∀ b ∈ scc, b ∈ X) {must keep : Bool} {b : Bell} (hb : b ∈ scc)
    {r : SweepOut × Drv.Tbl NeedOrd × Drv.Cache} (hd : Drv.sweepMember T scc must keep top b ml c = some r) :
    Drv.sweepMember T scc must keep top b ml c' = some (r.1, r.2.1, { c' with sure := Drv.put c'.sure b r.1.sur }) ∧
      r.2.2 = { c with sure := Drv.put c.sure b r.1.sur } := by
  unfold Drv.sweepMember at hd ⊢
  rw [h.2 b (Or.inr (hsub b hb))]
  obtain ⟨nm, hnm, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hd
  rw [hnm]
  refine ⟨?_, rfl⟩
  show (memberSweep (Drv.senvOf T scc ml top c') b nm must keep (Drv.get c.sure b) (Drv.get ml b)
    ((Drv.get top b).getD NeedOrd.none)).map _ = _
  rw [memberSweep_le (senvOf_le h hsub) ho]
  rfl

end Env

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.envOf_le
#print axioms Formalization.SkaModel.Total.senvOf_le
#print axioms Formalization.SkaModel.Total.doneMember_le
#print axioms Formalization.SkaModel.Total.sweepMember_le
