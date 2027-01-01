import proofs.Total.DrvMono
import proofs.Sound.Compile.FinSccCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The driver under a cache that is above at the ASKED bells only

`DrvMono.lean`: a compile of the driver that returns under a cache returns the same under every cache above it
(`CacheLe`).  The bridge needs more: the cache behind the compiles on demand of a class is NOT below the cache
under which the plan compiled the class (it holds classes that the plan compiles later), only the straights of the
bells that the class ASKS are in both.  Here:

* `CacheLeA A X c c'`: `CacheLe X c c'` at the bells of `A` only.  `CacheLe.toA`.
* `AskCov T scc A`: `A` holds every bell that the inlined nomm of a member asks (`needB`), hot jets and members
  left out.
* `doneMember_leA`, `sweepMember_leA` (THEOREMS): the member compiles return the same under a cache above at `A`.
  Proof: under the environment that reads as the larger cache at the asked bells and as the smaller elsewhere the
  compile returns the same by the monotony (`memberDone_le`, `memberSweep_le`), and that environment gives the compile
  of the larger cache by the equations `Drv.memberDone_congA`, `Drv.memberSweep_congA` (a member compile reads the
  environment at the asked bells only).
* (MONO-SCC-A) `compileScc_leA` (THEOREM): `+compile-scc-in` of a class that neither cache holds.
* (FUEL) `compileScc_fuelA` (THEOREM): a compile that returns under `c` at one fuel, and under a cache above at
  `A` at another fuel, returns under `c` at that other fuel too (the two runs make the same sweeps).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **The cache `c'` is above `c` at the bells `A`**, for the compiles of the bells `X`: a straight of `c` at a
bell of `A` is in `c'`; the sure needs agree at the bells of `A` with a straight in `c` and at the bells of `X`;
the table of shapes `rets` is the same, as in `CacheLe` (the driver does not write it, and `member` reads its own
entry and those of the callees by direct call). -/
def CacheLeA (A X : List Bell) (c c' : Drv.Cache) : Prop :=
  (∀ b ∈ A, ∀ s, Drv.get c.nary b = some s → Drv.get c'.nary b = some s) ∧
  (∀ b, ((Drv.get c.nary b).isSome = true ∧ b ∈ A) ∨ b ∈ X → Drv.get c'.sure b = Drv.get c.sure b) ∧
  c'.rets = c.rets

theorem CacheLe.toA {X : List Bell} {c c' : Drv.Cache} (h : CacheLe X c c') (A : List Bell) : CacheLeA A X c c' :=
  ⟨fun b _ s hs => h.1 b s hs, fun b hb => h.2.1 b (hb.imp (fun x => x.1) id), h.2.2⟩

theorem CacheLeA.putSure {A X : List Bell} {c c' : Drv.Cache} (h : CacheLeA A X c c') (b : Bell) (v : NeedOrd) :
    CacheLeA A X { c with sure := Drv.put c.sure b v } { c' with sure := Drv.put c'.sure b v } := by
  refine ⟨h.1, fun k hk => ?_, h.2.2⟩
  show Drv.get (Drv.put c'.sure b v) k = Drv.get (Drv.put c.sure b v) k
  rw [get_put, get_put, h.2.1 k hk]

theorem CacheLeA.addNary {A X : List Bell} {c c' : Drv.Cache} (h : CacheLeA A X c c') (fin : Drv.Tbl (Straight TM))
    (hf : ∀ b, (Drv.get fin b).isSome = true → b ∈ X) :
    CacheLeA A X { c with nary := fin ++ c.nary } { c' with nary := fin ++ c'.nary } := by
  refine ⟨fun b hbA s hb => ?_, fun b hb => ?_, h.2.2⟩
  · have hb' : Drv.get (fin ++ c.nary) b = some s := hb
    show Drv.get (fin ++ c'.nary) b = some s
    rw [get_append] at hb' ⊢
    cases hfb : Drv.get fin b with
    | some v => rw [hfb] at hb'; exact hb'
    | none =>
      rw [hfb] at hb'
      exact h.1 b hbA s hb'
  · refine h.2.1 b ?_
    rcases hb with ⟨hb, hbA⟩ | hb
    · have hb' : (Drv.get (fin ++ c.nary) b).isSome = true := hb
      rw [get_append] at hb'
      cases hfb : Drv.get fin b with
      | some v => exact Or.inr (hf b (by rw [hfb]; rfl))
      | none =>
        rw [hfb] at hb'
        exact Or.inl ⟨hb', hbA⟩
    · exact Or.inr hb

/-- **`A` holds the asks of the class**: every bell that the inlined nomm of a member asks, hot jets and members
left out. -/
def AskCov (T : Drv.Tab) (scc A : List Bell) : Prop :=
  ∀ m ∈ scc, ∀ nm, T.inl m = some nm → ∀ b ∈ needB (Drv.konS T) nm, T.hot b = Option.none → b ∉ scc → b ∈ A

theorem tabAgree_refl (bs : List Bell) (T : Drv.Tab) : Drv.TabAgree bs T T :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-! ## The environments -/

section EnvA

variable {T : Drv.Tab} {scc A X : List Bell} {ml top : Drv.Tbl NeedOrd} {c c' : Drv.Cache}

/-- At a bell that is a hot jet, a member, or a bell of `A`: the need of the smaller cache is the need of the
larger, and the sure needs agree. -/
theorem need_sure_A (h : CacheLeA A X c c') (hsub : ∀ b ∈ scc, b ∈ X) {x : Bell} {nd : NeedOrd}
    (hx : T.hot x = Option.none → x ∉ scc → x ∈ A) (hn : Drv.needOf T scc ml top c x = some nd) :
    Drv.needOf T scc ml top c' x = some nd ∧ Drv.get c'.sure x = Drv.get c.sure x ∨
      (Drv.needOf T scc ml top c' x = some nd ∧ (T.hot x).isSome = true) := by
  unfold Drv.needOf at hn ⊢
  cases hh : T.hot x with
  | some v =>
    rw [hh] at hn
    exact Or.inr ⟨hn, rfl⟩
  | none =>
    rw [hh] at hn
    dsimp only at hn ⊢
    by_cases hs : x ∈ scc
    · rw [ite_eq_left hs] at hn ⊢
      exact Or.inl ⟨hn, h.2.1 x (Or.inr (hsub x hs))⟩
    · rw [ite_eq_right hs] at hn ⊢
      obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.mp hn
      have hA := hx hh hs
      rw [h.1 x hA s hs']
      exact Or.inl ⟨rfl, h.2.1 x (Or.inl ⟨by rw [hs']; rfl, hA⟩)⟩

theorem sureOf_A (h : CacheLeA A X c c') (hsub : ∀ b ∈ scc, b ∈ X) {x : Bell} {nd : NeedOrd}
    (hx : T.hot x = Option.none → x ∉ scc → x ∈ A) (hn : Drv.needOf T scc ml top c x = some nd) :
    Drv.sureOf T c' x = Drv.sureOf T c x := by
  unfold Drv.sureOf
  rcases need_sure_A h hsub hx hn with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e]
  · rw [ite_eq_left e, ite_eq_left e]

/-- The environment of `+run` that reads as `env'` at the bells `N` and as `env` elsewhere. -/
def envA (env env' : CallEnv) (N : List Bell) : CallEnv :=
  Drv.withNSF env' (fun x => if x ∈ N then env'.need x else env.need x)
    (fun x => if x ∈ N then env'.sure x else env.sure x)
    (fun m p q x nd => if x ∈ N then env'.sof m p q x nd else env.sof m p q x nd)

/-- **`member` at `%done` under a cache above at the asked bells.** -/
theorem memberDone_envA (h : CacheLeA A X c c') (hsub : ∀ b ∈ scc, b ∈ X) {nm : Nomm}
    (hrd : ∀ x ∈ needB (Drv.konS T) nm, T.hot x = Option.none → x ∉ scc → x ∈ A) {b : Bell} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {o : MemOut TM} {hel fre : Cape} (rt : Rets)
    (ho : memberDone ((Drv.envOf T scc ml top c).withMine rt) (sndOf T.code) b nm hel fre keep was prev topB = some o) :
    memberDone ((Drv.envOf T scc ml top c').withMine rt) (sndOf T.code) b nm hel fre keep was prev topB = some o := by
  have eN : needB (Drv.konR ((Drv.envOf T scc ml top c').withMine rt)) nm = needB (Drv.konS T) nm :=
    Drv.needB_konR (bs := callB nm) (tabAgree_refl _ T) (fun _ hx => hx) scc ml top c'
  have hc := Drv.memberDone_congA (hel := hel) (fre := fre) ((Drv.envOf T scc ml top c').withMine rt)
    (fun x => if x ∈ needB (Drv.konS T) nm then (Drv.envOf T scc ml top c').need x else (Drv.envOf T scc ml top c).need x)
    (fun x => if x ∈ needB (Drv.konS T) nm then (Drv.envOf T scc ml top c').sure x else (Drv.envOf T scc ml top c).sure x)
    (fun m p q x nd => if x ∈ needB (Drv.konS T) nm then (Drv.envOf T scc ml top c').sof m p q x nd
      else (Drv.envOf T scc ml top c).sof m p q x nd)
    (sndOf T.code) b nm keep was prev topB
    (fun x hx => by
      rw [eN] at hx
      exact ⟨ite_eq_left hx, ite_eq_left hx, fun m p q nd => ite_eq_left hx⟩)
  rw [← hc]
  refine memberDone_le (env' := envA ((Drv.envOf T scc ml top c).withMine rt)
    ((Drv.envOf T scc ml top c').withMine rt) (needB (Drv.konS T) nm)) ?_ ho
  exact
    { need := fun x nd hx => by
        show (if x ∈ needB (Drv.konS T) nm then Drv.needOf T scc ml top c' x else Drv.needOf T scc ml top c x) = some nd
        by_cases hN : x ∈ needB (Drv.konS T) nm
        · rw [ite_eq_left hN]
          rcases need_sure_A h hsub (hrd x hN) hx with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
        · rw [ite_eq_right hN]
          exact hx
      pure := rfl
      ring := rfl
      cod := rfl
      konst := rfl
      rets := by show Drv.get c'.rets = Drv.get c.rets; rw [h.2.2]
      mine := rfl
      sure := fun x nd hx => by
        show (if x ∈ needB (Drv.konS T) nm then Drv.sureOf T c' x else Drv.sureOf T c x) = Drv.sureOf T c x
        by_cases hN : x ∈ needB (Drv.konS T) nm
        · rw [ite_eq_left hN]
          exact sureOf_A h hsub (hrd x hN) hx
        · rw [ite_eq_right hN]
      sof := fun m p q x nd nd' hx => by
        show (if x ∈ needB (Drv.konS T) nm then Drv.sofTestS T.flag (Drv.sureOf T c') m p q x nd
          else Drv.sofTestS T.flag (Drv.sureOf T c) m p q x nd) =
          Drv.sofTestS T.flag (Drv.sureOf T c) m p q x nd
        by_cases hN : x ∈ needB (Drv.konS T) nm
        · rw [ite_eq_left hN]
          unfold Drv.sofTestS
          rw [sureOf_A h hsub (hrd x hN) hx]
        · rw [ite_eq_right hN]
      sofThis := fun m p q x => Drv.sofTestS_this T.flag (Drv.sureOf T c) m p q x
      sofThis' := fun m p q x => by
        show (if x ∈ needB (Drv.konS T) nm then Drv.sofTestS T.flag (Drv.sureOf T c') m p q x NeedOrd.this
          else Drv.sofTestS T.flag (Drv.sureOf T c) m p q x NeedOrd.this) = false
        by_cases hN : x ∈ needB (Drv.konS T) nm
        · rw [ite_eq_left hN]
          exact Drv.sofTestS_this T.flag (Drv.sureOf T c') m p q x
        · rw [ite_eq_right hN]
          exact Drv.sofTestS_this T.flag (Drv.sureOf T c) m p q x }

/-- **`member` in a sweep under a cache above at the asked bells.** -/
theorem memberSweep_envA (h : CacheLeA A X c c') (hsub : ∀ b ∈ scc, b ∈ X) {nm : Nomm}
    (hrd : ∀ x ∈ needB (Drv.konS T) nm, T.hot x = Option.none → x ∉ scc → x ∈ A) {b : Bell} {must keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {o : SweepOut} {hel fre : Cape} (rt : Rets)
    (ho : memberSweep ((Drv.senvOf T scc ml top c).withMine rt) b nm hel fre must keep was prev topB = some o) :
    memberSweep ((Drv.senvOf T scc ml top c').withMine rt) b nm hel fre must keep was prev topB = some o := by
  have hc := Drv.memberSweep_congA (hel := hel) (fre := fre)
    (n := fun x => if x ∈ needB (Drv.konS T) nm then Drv.needOf T scc ml top c' x else Drv.needOf T scc ml top c x)
    (n' := Drv.needOf T scc ml top c')
    (s := fun x => if x ∈ needB (Drv.konS T) nm then (Drv.get c'.sure x).getD NeedOrd.none
      else (Drv.get c.sure x).getD NeedOrd.none)
    (s' := fun x => (Drv.get c'.sure x).getD NeedOrd.none)
    (j := fun x => (T.hot x).isSome) (j' := fun x => (T.hot x).isSome) (pu := T.flag) (cd := T.code)
    (kn := Drv.konS T) (rt := Drv.get c'.rets) (mi := rt) (nm := nm)
    (fun x hx => ⟨ite_eq_left hx, ite_eq_left hx, rfl⟩) b must keep was prev topB
  have e : memberSweep ((Drv.senvOf T scc ml top c').withMine rt) b nm hel fre must keep was prev topB =
      memberSweep ⟨Drv.needOf T scc ml top c', fun x => (Drv.get c'.sure x).getD NeedOrd.none,
        fun x => (T.hot x).isSome, T.flag, T.code, Drv.konS T, Drv.get c'.rets, rt⟩ b nm hel fre must keep was prev
        topB := rfl
  rw [e, ← hc]
  refine memberSweep_le ?_ ho
  exact
    { need := fun x nd hx => by
        show (if x ∈ needB (Drv.konS T) nm then Drv.needOf T scc ml top c' x else Drv.needOf T scc ml top c x) = some nd
        by_cases hN : x ∈ needB (Drv.konS T) nm
        · rw [ite_eq_left hN]
          rcases need_sure_A h hsub (hrd x hN) hx with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
        · rw [ite_eq_right hN]
          exact hx
      sure := fun x nd hx hj => by
        show (if x ∈ needB (Drv.konS T) nm then (Drv.get c'.sure x).getD NeedOrd.none
          else (Drv.get c.sure x).getD NeedOrd.none) = (Drv.get c.sure x).getD NeedOrd.none
        by_cases hN : x ∈ needB (Drv.konS T) nm
        · rw [ite_eq_left hN]
          rcases need_sure_A h hsub (hrd x hN) hx with ⟨-, e⟩ | ⟨-, e⟩
          · rw [e]
          · have hj' : (T.hot x).isSome = false := hj
            rw [e] at hj'
            cases hj'
        · rw [ite_eq_right hN]
      jet := rfl
      pure := rfl
      cod := rfl
      konst := rfl
      rets := by show Drv.get c'.rets = Drv.get c.rets; rw [h.2.2]
      mine := rfl }

/-- **`member` at `%done` of the driver under a cache above at the asked bells.** -/
theorem doneMember_leA (h : CacheLeA A X c c') (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {keep : Bool}
    {b : Bell} (hb : b ∈ scc) {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache}
    (hd : Drv.doneMember T scc keep b ml c = some r) :
    Drv.doneMember T scc keep b ml c' = some (r.1, r.2.1, { c' with sure := Drv.put c'.sure b r.1.sur }) ∧
      r.2.2 = { c with sure := Drv.put c.sure b r.1.sur } := by
  unfold Drv.doneMember at hd ⊢
  rw [h.2.1 b (Or.inr (hsub b hb))]
  obtain ⟨nm, hnm, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨rt, hrt, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hrt' : Drv.mineOf c' b = some rt := by unfold Drv.mineOf at hrt ⊢; rw [h.2.2]; exact hrt
  rw [hnm, Option.bind_some, hrt']
  refine ⟨?_, rfl⟩
  show (memberDone ((Drv.envOf T scc ml [] c').withMine rt) (sndOf T.code) b nm (T.held b).1 (T.held b).2 keep
    (Drv.get c.sure b) (Drv.get ml b) NeedOrd.none).map _ = _
  rw [memberDone_envA h hsub (hA b hb nm hnm) rt ho]
  rfl

/-- **`member` in a sweep of the driver under a cache above at the asked bells.** -/
theorem sweepMember_leA (h : CacheLeA A X c c') (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {must keep : Bool}
    {b : Bell} (hb : b ∈ scc) {r : SweepOut × Drv.Tbl NeedOrd × Drv.Cache}
    (hd : Drv.sweepMember T scc must keep top b ml c = some r) :
    Drv.sweepMember T scc must keep top b ml c' = some (r.1, r.2.1, { c' with sure := Drv.put c'.sure b r.1.sur }) ∧
      r.2.2 = { c with sure := Drv.put c.sure b r.1.sur } := by
  unfold Drv.sweepMember at hd ⊢
  rw [h.2.1 b (Or.inr (hsub b hb))]
  obtain ⟨nm, hnm, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨rt, hrt, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hrt' : Drv.mineOf c' b = some rt := by unfold Drv.mineOf at hrt ⊢; rw [h.2.2]; exact hrt
  rw [hnm, Option.bind_some, hrt']
  refine ⟨?_, rfl⟩
  show (memberSweep ((Drv.senvOf T scc ml top c').withMine rt) b nm (T.held b).1 (T.held b).2 must keep
    (Drv.get c.sure b) (Drv.get ml b) ((Drv.get top b).getD NeedOrd.none)).map _ = _
  rw [memberSweep_envA h hsub (hA b hb nm hnm) rt ho]
  rfl

end EnvA

/-! ## The passes of `+compile-scc-in` -/

section Scc

variable {T : Drv.Tab} {scc A X : List Bell}

/-- Two states of the final pass: the same `map-local` and straights, the caches in order; the straights made
are of bells of `X`. -/
def FinLeA (A X : List Bell) (x x' : Drv.FinSt) : Prop :=
  x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧ CacheLeA A X x.2.2.1 x'.2.2.1 ∧ ∀ b, (Drv.get x.2.1 b).isSome = true → b ∈ X

theorem finalOne_leA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {keep : Bool} {x x' y : Drv.FinSt} {b : Bell} (hb : b ∈ scc)
    (hR : FinLeA A X x x') (hy : Drv.finalOne T scc keep x b = some y) :
    ∃ y', Drv.finalOne T scc keep x' b = some y' ∧ FinLeA A X y y' := by
  obtain ⟨ml, fin, c, log⟩ := x
  obtain ⟨ml', fin', c', log'⟩ := x'
  obtain ⟨h1, h2, hc, hk⟩ := hR
  dsimp only at h1 h2 hc hk
  subst h1
  subst h2
  unfold Drv.finalOne at hy ⊢
  dsimp only at hy ⊢
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨o, mlr, cr⟩ := r
  obtain ⟨hr', hcr⟩ := doneMember_leA hc hsub hA hb hr
  dsimp only at hr' hcr
  subst hcr
  rw [hr']
  refine ⟨_, rfl, rfl, rfl, hc.putSure b o.sur, fun k hk' => ?_⟩
  have hk'' : (Drv.get (Drv.put fin' b o.str) k).isSome = true := hk'
  rw [get_put] at hk''
  by_cases e : b = k
  · subst e
    exact hsub b hb
  · rw [ite_eq_right e] at hk''
    exact hk k hk''

/-- **The final pass under a larger cache**: the same straights, the caches in order. -/
theorem final_leA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {keep : Bool} {ml : Drv.Tbl NeedOrd} {c c' : Drv.Cache}
    {log log' : List Drv.Ev} (h : CacheLeA A X c c') {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (hr : Drv.final T scc keep ml c log = some r) :
    ∃ cO lO, Drv.final T scc keep ml c' log' = some (r.1, cO, lO) ∧ CacheLeA A X r.2.1 cO := by
  unfold Drv.final at hr ⊢
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨y', hy', hR⟩ := foldlM_rel2 (FinLeA A X) scc (ml, [], c, log) (ml, [], c', log')
    (fun x x' b y hb hR hy => finalOne_leA hsub hA hb hR hy) ⟨rfl, rfl, h, fun b hb => by cases hb⟩ y hy
  obtain ⟨mly, finy, cy, logy⟩ := y
  obtain ⟨mly', finy', cy', logy'⟩ := y'
  obtain ⟨h1, h2, hc, hk⟩ := hR
  dsimp only at h1 h2 hc hk
  subst h1
  subst h2
  rw [hy']
  exact ⟨_, _, rfl, hc.addNary finy' hk⟩

/-- Two states of a sweep: the same `map-local`, the caches in order. -/
def SwLeA (A X : List Bell) (x x' : Drv.SwSt) : Prop := x'.1 = x.1 ∧ CacheLeA A X x.2.1 x'.2.1

theorem mayOne_leA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {x x' y : Drv.SwSt} {b : Bell} (hb : b ∈ scc)
    (hR : SwLeA A X x x') (hy : Drv.mayOne T scc x b = some y) :
    ∃ y', Drv.mayOne T scc x' b = some y' ∧ SwLeA A X y y' := by
  obtain ⟨ml, c, log⟩ := x
  obtain ⟨ml', c', log'⟩ := x'
  obtain ⟨h1, hc⟩ := hR
  dsimp only at h1 hc
  subst h1
  unfold Drv.mayOne at hy ⊢
  dsimp only at hy ⊢
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨o, mlr, cr⟩ := r
  obtain ⟨hr', hcr⟩ := sweepMember_leA hc hsub hA hb hr
  dsimp only at hr' hcr
  subst hcr
  rw [hr']
  exact ⟨_, rfl, rfl, hc.putSure b o.sur⟩

/-- Two states of a `%must` sweep: the same counters and `map-local`, the caches in order. -/
def TkLeA (A X : List Bell) (x x' : Drv.Tick × Drv.SwSt) : Prop := x'.1 = x.1 ∧ SwLeA A X x.2 x'.2

theorem sweepOne_leA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {top : Drv.Tbl NeedOrd} {x x' y : Drv.Tick × Drv.SwSt} {b : Bell}
    (hb : b ∈ scc) (hR : TkLeA A X x x') (hy : Drv.sweepOne T scc top x b = some y) :
    ∃ y', Drv.sweepOne T scc top x' b = some y' ∧ TkLeA A X y y' := by
  obtain ⟨st, ml, c, log⟩ := x
  obtain ⟨st', ml', c', log'⟩ := x'
  obtain ⟨h0, h1, hc⟩ := hR
  dsimp only at h0 h1 hc
  subst h0
  subst h1
  unfold Drv.sweepOne at hy ⊢
  dsimp only at hy ⊢
  refine ite_rel (R := TkLeA A X) (a := (st', ml', c, log)) (a' := (st', ml', c', log')) ⟨rfl, rfl, hc⟩
    (fun y hy => ?_) hy
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨o, mlr, cr⟩ := r
  obtain ⟨hr', hcr⟩ := sweepMember_leA hc hsub hA hb hr
  dsimp only at hr' hcr
  subst hcr
  rw [hr']
  exact ⟨_, rfl, rfl, rfl, hc.putSure b o.sur⟩

/-- **The sweep loop under a larger cache.** -/
theorem sweepLoop_leA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {order : List Bell} (hord : ∀ b ∈ order, b ∈ scc)
    {top : Drv.Tbl NeedOrd} : ∀ (k : Nat) (st : Drv.Tick) (x x' y : Drv.SwSt), SwLeA A X x x' →
      Drv.sweepLoop T scc order top k st x = some y →
      ∃ y', Drv.sweepLoop T scc order top k st x' = some y' ∧ SwLeA A X y y'
  | 0, _, _, _, _, _, hy => by cases hy
  | k + 1, st, x, x', y, hR, hy => by
    rw [Drv.sweepLoop] at hy ⊢
    obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨r', hr', hRr⟩ := foldlM_rel2 (TkLeA A X) order (st, x) (st, x')
      (fun x x' b y hb hR hy => sweepOne_leA hsub hA (hord b hb) hR hy) ⟨rfl, hR⟩ r hr
    rw [hr']
    show ∃ y', (if (!r'.1.any) = true then some x' else
      Drv.sweepLoop T scc order top k { r'.1 with any := false } r'.2) = some y' ∧ SwLeA A X y y'
    rw [hRr.1]
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha] at hy ⊢
      cases hy
      exact ⟨x', rfl, hR⟩
    · rw [ite_eq_right ha] at hy ⊢
      exact sweepLoop_leA hsub hA hord k _ r.2 r'.2 y hRr.2 hy

/-- **(MONO-SCC-A): `+compile-scc-in` of a class that neither cache holds, under a cache above at the asked
bells**: the same straights, and the caches it leaves are in order at the asked bells. -/
theorem compileScc_leA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {order : List Bell}
    (hord : ∀ b ∈ order, b ∈ scc) {fuel : Nat} {c c' : Drv.Cache} {log log' : List Drv.Ev} (h : CacheLeA A X c c')
    (hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false)
    (hnot' : (scc.all fun b => (Drv.get c'.nary b).isSome) = false)
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (hr : Drv.compileScc T fuel scc order c log = some r) :
    ∃ cO lO, Drv.compileScc T fuel scc order c' log' = some (r.1, cO, lO) ∧ CacheLeA A X r.2.1 cO := by
  unfold Drv.compileScc at hr ⊢
  rw [hnot'] 
  rw [hnot] at hr
  simp only [Bool.false_eq_true, ite_false] at hr ⊢
  by_cases ha : Drv.alone T scc = true
  · rw [ite_eq_left ha] at hr ⊢
    exact final_leA hsub hA h hr
  · rw [ite_eq_right ha] at hr ⊢
    obtain ⟨m, hm, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨m', hm', hRm⟩ := foldlM_rel2 (SwLeA A X) (order ++ order) (([] : Drv.Tbl NeedOrd), c, log)
      ([], c', log')
      (fun x x' b y hb hR hy => mayOne_leA hsub hA (hord b ((List.mem_append.mp hb).elim id id)) hR hy)
      ⟨rfl, h⟩ m hm
    obtain ⟨x', hx', hRx⟩ := sweepLoop_leA hsub hA hord fuel ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2)
      ([], m'.2.1, m'.2.2) x ⟨rfl, hRm.2⟩ hx
    obtain ⟨cO, lO, hf, hcO⟩ := final_leA (log' := x'.2.2) hsub hA hRx.2 hr
    refine ⟨cO, lO, ?_, hcO⟩
    rw [hm']
    show (Drv.sweepLoop T scc order m'.1 fuel ⟨false, 0, 0, [], []⟩ ([], m'.2.1, m'.2.2)).bind _ = _
    rw [hRm.1, hx']
    show Drv.final T scc true x'.1 x'.2.1 x'.2.2 = _
    rw [hRx.1]
    exact hf

/-! ## The fuel -/

/-- The sweep loop that returns under the smaller cache at one fuel, and under the larger at another, returns
under the smaller at the other. -/
theorem sweepLoop_fuelA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {order : List Bell}
    (hord : ∀ b ∈ order, b ∈ scc) {top : Drv.Tbl NeedOrd} : ∀ (k' k : Nat) (st : Drv.Tick) (x x' y y' : Drv.SwSt),
      SwLeA A X x x' → Drv.sweepLoop T scc order top k st x = some y →
      Drv.sweepLoop T scc order top k' st x' = some y' → ∃ y'', Drv.sweepLoop T scc order top k' st x = some y''
  | 0, _, _, _, _, _, _, _, _, hy' => by cases hy'
  | _ + 1, 0, _, _, _, _, _, _, hy, _ => by cases hy
  | k' + 1, k + 1, st, x, x', y, y', hR, hy, hy' => by
    rw [Drv.sweepLoop] at hy hy' ⊢
    obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨r', hr', hRr⟩ := foldlM_rel2 (TkLeA A X) order (st, x) (st, x')
      (fun x x' b y hb hR hy => sweepOne_leA hsub hA (hord b hb) hR hy) ⟨rfl, hR⟩ r hr
    rw [hr'] at hy'
    rw [hr]
    have hy'' : (if (!r'.1.any) = true then some x' else
        Drv.sweepLoop T scc order top k' { r'.1 with any := false } r'.2) = some y' := hy'
    show ∃ y'', (if (!r.1.any) = true then some x else
      Drv.sweepLoop T scc order top k' { r.1 with any := false } r.2) = some y''
    rw [hRr.1] at hy''
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha]
      exact ⟨x, rfl⟩
    · rw [ite_eq_right ha] at hy hy'' ⊢
      exact sweepLoop_fuelA hsub hA hord k' k _ r.2 r'.2 y y' hRr.2 hy hy''

/-- **(FUEL): a compile that returns under `c` at the fuel `F`, and under a cache above at the asked bells at the
fuel `F'`, returns under `c` at `F'`**, with the same result. -/
theorem compileScc_fuelA (hsub : ∀ b ∈ scc, b ∈ X) (hA : AskCov T scc A) {order : List Bell}
    (hord : ∀ b ∈ order, b ∈ scc) {F F' : Nat} {c c' : Drv.Cache} {log log' : List Drv.Ev} (h : CacheLeA A X c c')
    (hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false)
    (hnot' : (scc.all fun b => (Drv.get c'.nary b).isSome) = false)
    {r r' : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (hr : Drv.compileScc T F scc order c log = some r) (hr' : Drv.compileScc T F' scc order c' log' = some r') :
    Drv.compileScc T F' scc order c log = some r := by
  unfold Drv.compileScc at hr hr' ⊢
  rw [hnot'] at hr'
  rw [hnot] at hr ⊢
  simp only [Bool.false_eq_true, ite_false] at hr hr' ⊢
  by_cases ha : Drv.alone T scc = true
  · rw [ite_eq_left ha] at hr ⊢
    exact hr
  · rw [ite_eq_right ha] at hr hr' ⊢
    obtain ⟨m, hm, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨m', hm', hr'⟩ := Option.bind_eq_some_iff.mp hr'
    obtain ⟨x', hx', hr'⟩ := Option.bind_eq_some_iff.mp hr'
    obtain ⟨m'', hm'', hRm⟩ := foldlM_rel2 (SwLeA A X) (order ++ order) (([] : Drv.Tbl NeedOrd), c, log)
      ([], c', log')
      (fun x x' b y hb hR hy => mayOne_leA hsub hA (hord b ((List.mem_append.mp hb).elim id id)) hR hy)
      ⟨rfl, h⟩ m hm
    rw [hm'] at hm''
    cases hm''
    have hx'2 : Drv.sweepLoop T scc order m.1 F' ⟨false, 0, 0, [], []⟩ ([], m'.2.1, m'.2.2) = some x' := by
      rw [← hRm.1]
      exact hx'
    obtain ⟨y, hy⟩ := sweepLoop_fuelA hsub hA hord F' F ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2)
      ([], m'.2.1, m'.2.2) x x' ⟨rfl, hRm.2⟩ hx hx'2
    have e1 := sweepLoop_mono' T scc order m.1 F _ _ x hx F'
    have e2 := sweepLoop_mono' T scc order m.1 F' _ _ y hy F
    rw [Nat.add_comm] at e2
    rw [e1] at e2
    cases e2
    rw [hm]
    show (Drv.sweepLoop T scc order m.1 F' ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2)).bind _ = _
    rw [hy]
    exact hr

end Scc

end Formalization.SkaModel.Total
