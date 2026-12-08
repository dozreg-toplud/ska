import lemmas.Glue.SplitDefRun
import lemmas.Glue.PlainX
import lemmas.Ska.RawInvCLKdmSpec
import lemmas.Ska.RawInvCLCallDM

/-!
# Glue: the frame of `SDW` (track G, fourteenth pass; toward `SDWEndC`)

`SDW` (`Glue/NskProxy.lean`) reads the generator's `cond` and `re`, so the frame `KS` of
`SplitDefBase.lean` (a step maps an `SDS` state to an `SDS` state) does not carry over: a step
must also not give a key to a register that a split reads without defining it.  The frame here
is a RELATION between the state before and after a step, `GrowSD g g'`:

* every block of `g'` is a block of `g` (same key, same blob) or has `SDBody`;
* every `cond` key of `g'` that is not one of `g` is at least `g.re` (`+proxy` allocates its key
  at the old `re`: `proxy_fresh`);
* `re` does not go down.

`GrowSD` is reflexive and transitive, and `SDW` is kept along it (`sdw_grow`).  `KSW P m`
says that `m` relates its states by `GrowSD` and its product meets `P`; it has the
combinators of `KS` (`pure'`, `bind'`, `mono`, `fail`, `crash`, `ite'`), so the port of
`SplitDefRun.lean` is the port of its primitive steps (`putBlock`, the register allocations,
`+proxy`) to `GrowSD`, then the same proof text.

Track H3 (2026-12-08) closed `SDWEndC` on `PlainD` with a STATE invariant instead (the relation
`GrowSD` has no hypothesis on the state before a step, so `+add-ops` in front of a body that is not
`SDBody` is out of it): `SDWK g` = `SDW g` and every key of `cond` below `re` (`CondBelow`), an
invariant of the generalized frame `KS I` (`sdInv_sdwk`; `SplitDefBase.lean`), so every lemma of
`SplitDefRun.lean` holds at it as written.

* **`sdwk_monoTryLoop`**: the loop of `+mono-try-call` keeps `SDWK` and `cond` when the register it
  splits is no key and below `re` (its split block meets `BodyW` by the second disjunct);
* **`ks_monoBlocks`**: `DirKS` at `SDWK` (the split register `subPes` comes from `+re` after the
  call's `+kerf`, so `CondBelow` makes it no key);
* **`sdwEndC_lch`** (track H4): `SDWEndC` at the hinted run `runLCH env snd true ~` on EVERY nomm, any
  environment (`ks_runLCH`: `SDWK` is kept by the `%6` arms, `+sect` gives new values only at keys);
  **`sdwEndC_plainD`**: its instance on `PlainD` at `runLCM env true ~`;
* **`guardMonoC_plainDM`** (moved here from `Glue/MonoLeavesGuard.lean`, now with no hypothesis):
  `nskEndC_plainD` by `nskEndC_of` of `keyUndefC_plainD` and `sdwEndC_plainD`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Raw

variable {Map : Type → Type} [HoonMap Map]

/-- **What a step may do to the state and keep `SDW`.** -/
def GrowSD (g g' : Comp.Gen Map) : Prop :=
  (∀ o b, HoonMap.get g'.blocks o = some b → HoonMap.get g.blocks o = some b ∨ SDBody b.body) ∧
    (∀ s, HoonMap.get g.cond s = Option.none → HoonMap.get g'.cond s ≠ Option.none → g.re ≤ s) ∧
    g.re ≤ g'.re

theorem GrowSD.refl (g : Comp.Gen Map) : GrowSD g g :=
  ⟨fun _ _ h => Or.inl h, fun _ h h' => absurd h h', Nat.le_refl _⟩

theorem GrowSD.trans {g g1 g2 : Comp.Gen Map} (h1 : GrowSD g g1) (h2 : GrowSD g1 g2) : GrowSD g g2 := by
  refine ⟨fun o b hb => ?_, fun s hs hs2 => ?_, Nat.le_trans h1.2.2 h2.2.2⟩
  · rcases h2.1 o b hb with h | h
    · exact h1.1 o b h
    · exact Or.inr h
  · cases e : HoonMap.get g1.cond s with
    | none => exact Nat.le_trans h1.2.2 (h2.2.1 s e hs2)
    | some v => exact h1.2.1 s hs (by rw [e]; simp)

/-- **`SDW` is kept along `GrowSD`.** -/
theorem sdw_grow {g g' : Comp.Gen Map} (hW : SDW g) (hG : GrowSD g g') : SDW g' := by
  intro o b hb i p s hp hs
  rcases hG.1 o b hb with hold | hsd
  · rcases hW o b hold i p s hp hs with h | ⟨hc, hlt⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, Nat.lt_of_lt_of_le hlt hG.2.2⟩
      cases e : HoonMap.get g'.cond s with
      | none => rfl
      | some v => exact absurd (hG.2.1 s hc (by rw [e]; simp)) (by omega)
  · exact Or.inl (hsd i p s hp hs)

/-- **`SDS` states are related to their `SDS` successors**: a step whose result has `SDS` and
that keeps `cond` and `re` in the `GrowSD` sense (no old block needed). -/
theorem growSD_of_sds {g g' : Comp.Gen Map} (h : SDS g')
    (hc : ∀ s, HoonMap.get g.cond s = Option.none → HoonMap.get g'.cond s ≠ Option.none → g.re ≤ s)
    (hr : g.re ≤ g'.re) : GrowSD g g' :=
  ⟨fun o b hb => Or.inr (h o b hb), hc, hr⟩

/-- **The frame of `SDW`**: the step relates its states by `GrowSD`, its product meets `P`. -/
structure KSW {α : Type} (P : α → Prop) (m : CM Map α) : Prop where
  k : ∀ g x g', m g = some (x, g') → GrowSD g g' ∧ P x

namespace KSW

theorem pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : KSW P (pure a : CM Map α) := by
  constructor; intro g x g' e; cases e; exact ⟨GrowSD.refl g, h⟩

theorem bind' {α β : Type} {P : α → Prop} {Q : β → Prop} {m : CM Map α} {f : α → CM Map β}
    (hm : KSW P m) (hf : ∀ a, P a → KSW Q (f a)) : KSW Q (m >>= f) := by
  constructor
  intro g x g' e
  obtain ⟨a, g1, h1, h2⟩ := bind_some e
  obtain ⟨b1, pa⟩ := hm.k g a g1 h1
  obtain ⟨b2, qx⟩ := (hf a pa).k g1 x g' h2
  exact ⟨b1.trans b2, qx⟩

theorem mono {α : Type} {P Q : α → Prop} {m : CM Map α} (h : KSW P m) (hpq : ∀ a, P a → Q a) : KSW Q m := by
  constructor
  intro g x g' e
  obtain ⟨b1, p⟩ := h.k g x g' e
  exact ⟨b1, hpq x p⟩

theorem fail {α : Type} {P : α → Prop} : KSW P (fun _ => Option.none : CM Map α) := by
  constructor; intro g x g' h; cases h

theorem crash {α : Type} {P : α → Prop} : KSW P (crashM : CM Map α) := fail

theorem ite' {α : Type} {P : α → Prop} (c : Prop) [Decidable c] {a b : CM Map α} (ha : KSW P a) (hb : KSW P b) :
    KSW P (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- **A run in the frame keeps `SDW`.** -/
theorem sdw {α : Type} {P : α → Prop} {m : CM Map α} (h : KSW P m) {g g' : Comp.Gen Map} {x : α}
    (hW : SDW g) (e : m g = some (x, g')) : SDW g' ∧ P x :=
  let ⟨hG, hp⟩ := h.k g x g' e
  ⟨sdw_grow hW hG, hp⟩

end KSW

/-! ## The invariant `SDWK` (track H3) -/

/-- **`SDW` of one body at a state**: every split register is defined by an earlier op of the body, or is
no key and lies below `re`. -/
def BodyW (g : Comp.Gen Map) (body : List Pole) : Prop :=
  ∀ i p s, body[i]? = some p → splitReg p = some s →
    (∃ j : Nat, j < i ∧ ∃ q, body[j]? = some q ∧ aliasDst q = some s) ∨
      (HoonMap.get g.cond s = Option.none ∧ s < g.re)

theorem bodyW_append {g : Comp.Gen Map} {A B : List Pole} (hA : SDBody A) (hB : BodyW g B) : BodyW g (A ++ B) := by
  intro i p s hp hs
  rcases Nat.lt_or_ge i A.length with hi | hi
  · rw [List.getElem?_append_left hi] at hp
    obtain ⟨j, hj, q, hq, hd⟩ := hA i p s hp hs
    exact Or.inl ⟨j, hj, q, by rw [List.getElem?_append_left (by omega)]; exact hq, hd⟩
  · rw [List.getElem?_append_right hi] at hp
    rcases hB (i - A.length) p s hp hs with ⟨j, hj, q, hq, hd⟩ | h
    · exact Or.inl ⟨j + A.length, by omega, q, by rw [List.getElem?_append_right (by omega)]; simpa using hq, hd⟩
    · exact Or.inr h

/-- A body whose only split register is `r`, no key and below `re` (the split block of `+mono-try-call`). -/
theorem bodyW_one {g : Comp.Gen Map} {body : List Pole} {r : Nat}
    (h : ∀ p ∈ body, ∀ s, splitReg p = some s → s = r)
    (hr : HoonMap.get g.cond r = Option.none ∧ r < g.re) : BodyW g body := by
  intro i p s hp hs
  rw [h p (List.mem_of_getElem? hp) s hs]
  exact Or.inr hr

variable [Opt.MapKeys Map] [HoonMapKeys Map]

/-- **The invariant of the runs with direct calls**: `SDW`, and every key of `cond` lies below `re`. -/
def SDWK (g : Comp.Gen Map) : Prop := SDW g ∧ CondBelow g

theorem sdwk_put {g : Comp.Gen Map} {o : Nat} {b : Blob} (h : SDWK g) (hb : BodyW g b.body) :
    SDWK { g with blocks := HoonMap.put g.blocks o b } := by
  refine ⟨fun k x hx i p s hp hs => ?_, h.2⟩
  rw [HoonMap.get_put] at hx
  split at hx
  · cases hx; exact hb i p s hp hs
  · exact h.1 k x hx i p s hp hs

/-- **`SDWK` is an invariant of the frame.** -/
instance sdInv_sdwk : SDInv (SDWK (Map := Map)) where
  frame g g' hb hc hr h := by
    refine ⟨fun o b hb' i p s hp hs => ?_, fun k hk => ?_⟩
    · rw [hb] at hb'
      rcases h.1 o b hb' i p s hp hs with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by rw [hc]; exact h2, by rw [hr]; exact h3⟩
    · rw [hc] at hk; rw [hr]; exact h.2 k hk
  re g h := ⟨fun o b hb i p s hp hs => (h.1 o b hb i p s hp hs).imp id fun h' => ⟨h'.1, Nat.lt_succ_of_lt h'.2⟩,
    fun k hk => Nat.lt_succ_of_lt (h.2 k hk)⟩
  put g o b h hb := sdwk_put h fun i p s hp hs => Or.inl (hb i p s hp hs)
  front g o o' b b' ops h hg hops hb' := sdwk_put h (by rw [hb']; exact bodyW_append hops (h.1 o' b hg))
  proxy g g' r o p e h := by
    obtain ⟨hp, hre, -, hc⟩ := proxy_fresh e
    refine ⟨sdw_proxy h.1 e, fun k hk => ?_⟩
    rw [hre]
    rcases hc k (by intro e'; rw [e'] at hk; cases hk) with h' | h'
    · exact Nat.lt_succ_of_lt (h.2 k (by cases e' : HoonMap.get g.cond k <;> simp_all))
    · omega
  recond g k v h hk := by
    refine ⟨fun o b hb i p s hp hs => (h.1 o b hb i p s hp hs).imp id fun h' => ⟨?_, h'.2⟩, fun j hj => ?_⟩
    · show HoonMap.get (HoonMap.put g.cond k v) s = Option.none
      rw [HoonMap.get_put]
      split
      · subst s; rw [h'.1] at hk; cases hk
      · exact h'.1
    · change (HoonMap.get (HoonMap.put g.cond k v) j).isSome = true at hj
      rw [HoonMap.get_put] at hj
      split at hj
      · subst j; exact h.2 k hk
      · exact h.2 j hj

theorem sdwk_emit {g : Comp.Gen Map} {b : Blob} (h : SDWK g) (hb : BodyW g b.body) : SDWK (g.emitted b) := by
  have h1 : SDWK { g with bo := g.bo + 1 } := SDInv.frame g _ rfl rfl rfl h
  simp only [Gen.emitted]
  split
  · exact h1
  · exact sdwk_put h1 hb

theorem bodyW_of_sd {g : Comp.Gen Map} {body : List Pole} (h : SDBody body) : BodyW g body :=
  fun i p s hp hs => Or.inl (h i p s hp hs)

/-- **The loop of `+mono-try-call`** keeps `SDWK` and `cond`, and does not lower `re`, when the register it
splits, `r`, is no key and lies below `re`. -/
theorem sdwk_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g g' : Comp.Gen Map) (x : Nat),
    SDWK g → HoonMap.get g.cond r = Option.none → r < g.re → monoTryLoop fail ned r o g = some (x, g') →
    SDWK g' ∧ g'.cond = g.cond ∧ g.re ≤ g'.re := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' x h hc hr e
    rw [monoTryLoop] at e; cases e; exact ⟨h, rfl, Nat.le_refl _⟩
  | this rn =>
    intro r o g g' x h hc hr e
    rw [monoTryLoop] at e
    split at e
    · cases e
    · rw [emit_apply] at e; cases e
      exact ⟨sdwk_emit h (bodyW_of_sd (by ksblk)), rfl, Nat.le_refl _⟩
  | pair hn tn ihh iht =>
    intro r o g g' x h hc hr e
    rw [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    rw [re_apply] at e1; cases e1
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    rw [re_apply] at e2; cases e2
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨w3, c3, r3⟩ := iht _ _ _ _ _ (SDInv.re _ (SDInv.re _ h)) (condBelow_none h.2 (Nat.le_refl _))
      (by simp only; omega) e3
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    obtain ⟨w4, c4, r4⟩ := ihh _ _ _ _ _ w3 (by rw [c3]; exact condBelow_none h.2 (by simp only; omega))
      (by simp only at r3 ⊢; omega) e4
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    rw [emit_apply] at e5; cases e5
    rw [emit_apply] at e; cases e
    refine ⟨sdwk_emit (sdwk_emit w4 (bodyW_one (r := r) (by simp [splitReg])
      ⟨by rw [c4, c3]; exact hc, by simp only at r3 r4 ⊢; omega⟩)) (bodyW_of_sd (by ksblk)), ?_, ?_⟩
    · simp only [Gen.emitted]; rw [c4, c3]
    · simp only [Gen.emitted] at r3 r4 ⊢; omega
  | both rn hn tn ihh iht =>
    intro r o g g' x h hc hr e
    rw [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    rw [re_apply] at e1; cases e1
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    rw [re_apply] at e2; cases e2
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨w3, c3, r3⟩ := iht _ _ _ _ _ (SDInv.re _ (SDInv.re _ h)) (condBelow_none h.2 (Nat.le_refl _))
      (by simp only; omega) e3
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    obtain ⟨w4, c4, r4⟩ := ihh _ _ _ _ _ w3 (by rw [c3]; exact condBelow_none h.2 (by simp only; omega))
      (by simp only at r3 ⊢; omega) e4
    split at e
    · cases e
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    rw [emit_apply] at e5; cases e5
    rw [emit_apply] at e; cases e
    refine ⟨sdwk_emit (sdwk_emit w4 (bodyW_one (r := r) (by simp [splitReg])
      ⟨by rw [c4, c3]; exact hc, by simp only at r3 r4 ⊢; omega⟩)) (bodyW_of_sd (by ksblk)), ?_, ?_⟩
    · simp only [Gen.emitted]; rw [c4, c3]
    · simp only [Gen.emitted] at r3 r4 ⊢; omega

theorem noSplit_callOp (b : Bell) (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    splitReg (callOp b key pes subV pro) = Option.none := by
  unfold callOp; split <;> rfl

variable {S : Type} [HoonSet S]

/-- **The blocks of a direct call keep `SDWK`** (`+mono-try-call` splits `subPes`, which `+re` gave just
before and no `+proxy` has made a key). -/
theorem ks_monoBlocks : DirKS S (SDWK (Map := Map)) := by
  intro b key subNed goal
  constructor
  intro g x g' h e
  refine ⟨?_, trivial⟩
  unfold monoBlocks at e
  split at e
  · obtain ⟨sp, g1, e1, e⟩ := bind_some e
    rw [re_apply] at e1; cases e1
    obtain ⟨opt, g2, e2, e⟩ := bind_some e
    rw [emit_apply] at e2; cases e2
    obtain ⟨pes, g3, e3, e⟩ := bind_some e
    rw [emit_apply] at e3; cases e3
    obtain ⟨o, g4, e4, e⟩ := bind_some e
    cases e
    refine (sdwk_monoTryLoop _ _ _ _ _ _ _ ?_ ?_ ?_ e4).1
    · exact sdwk_emit (sdwk_emit (SDInv.re _ h) (bodyW_of_sd (by ksblk))) (bodyW_of_sd (by ksblk))
    · simp only [Gen.emitted]; exact condBelow_none h.2 (Nat.le_refl _)
    · simp only [Gen.emitted]; omega
  · obtain ⟨nex, g1, e1, e⟩ := bind_some e
    have w1 := ((ks_simpleNextL (I := SDWK) _).k _ _ _ h e1).1
    obtain ⟨⟨out, pro⟩, g2, e2, e⟩ := bind_some e
    have w2 := ((ks_kerf (I := SDWK) _).k _ _ _ w1 e2).1
    obtain ⟨merged, g3, e3, e⟩ := bind_some e
    rw [re_apply] at e3; cases e3
    obtain ⟨sp, g4, e4, e⟩ := bind_some e
    rw [re_apply] at e4; cases e4
    obtain ⟨mg, g5, e5, e⟩ := bind_some e
    rw [emit_apply] at e5; cases e5
    obtain ⟨po, g6, e6, e⟩ := bind_some e
    rw [re_apply] at e6; cases e6
    obtain ⟨pp, g7, e7, e⟩ := bind_some e
    rw [re_apply] at e7; cases e7
    obtain ⟨opt, g8, e8, e⟩ := bind_some e
    rw [emit_apply] at e8; cases e8
    obtain ⟨pes, g9, e9, e⟩ := bind_some e
    rw [emit_apply] at e9; cases e9
    obtain ⟨o, g10, e10, e⟩ := bind_some e
    cases e
    refine (sdwk_monoTryLoop _ _ _ _ _ _ _ ?_ ?_ ?_ e10).1
    · exact sdwk_emit (sdwk_emit (SDInv.re _ (SDInv.re _ (sdwk_emit (SDInv.re _ (SDInv.re _ w2))
        (bodyW_of_sd (by ksblk))))) (bodyW_of_sd (sdBody_of_noSplit fun p hp => by
          simp at hp; subst hp; exact noSplit_callOp _ _ _ _ _)))
        (bodyW_of_sd (sdBody_of_noSplit fun p hp => by simp at hp; subst hp; exact noSplit_callOp _ _ _ _ _))
    · simp only [Gen.emitted]; exact condBelow_none w2.2 (by omega)
    · simp only [Gen.emitted]; omega

/-- **`SDWEndC` at the hinted run `runLCH env snd true ~` on EVERY nomm** (any environment, any `snd`; track
H4): `ks_runLCH` at `SDWK` with the direct calls by `ks_monoBlocks`, then `+kerf`. -/
theorem sdwEndC_lch (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (C : Nomm → Prop) :
    SDWEndC S Map (runLCH env snd true Option.none) C := by
  intro nm _ nex g1 g2 o sub h1 h2
  have s1 := ((ks_runLCH (S := S) (Map := Map) env snd nm SDWK (Or.inr ks_monoBlocks) Option.none
    CGoalL.done []).k _ _ _ ⟨sdw_of_sds sds_gen0, condBelow_gen0⟩ h1).1
  exact ((ks_kerf (I := SDWK) nex).k _ _ _ s1 h2).1.1

/-- **`SDWEndC` on `PlainD` at `runLCM env true ~`** (any environment): the instance of `sdwEndC_lch`
(`runLCH_eq`). -/
theorem sdwEndC_plainD (env : CallEnv) : SDWEndC S Map (runLCM env true Option.none) PlainD :=
  fun nm hp nex g1 g2 o sub h1 h2 => sdwEndC_lch env (fun _ _ => true) (fun _ => True) nm trivial nex g1 g2 o sub
    (by rw [runLCH_eq env _ true nm (plainD_noHint nm hp)]; exact h1) h2

/-! ## The guard of the class with direct calls (moved here from `Glue/MonoLeavesGuard.lean`) -/

/-- **`KeyUndefC` on `PlainD` at `runLCM env true ~`** (any environment): `IL.cond` of the state the top
`+kerf` leaves (D's `kdm_topU`, a theorem by `kdmMonoSpec`). -/
theorem keyUndefC_plainD (env : CallEnv) : KeyUndefC S Map (runLCM env true Option.none) PlainD := by
  intro nm hp nex g1 g2 o sub h1 h2 x hx
  have T := kdm_topU (S := S) (Map := Map) kdmMonoSpec env hp h1 h2
  cases e : HoonMap.get g2.cond x with
  | none => rfl
  | some v => exact absurd hx (T.il.cond x v e).2.1

/-- **`NskEndC` on `PlainD` at `runLCM env true ~`** (any environment; a THEOREM since track H3):
`nskEndC_of` of `keyUndefC_plainD` and the frame target `sdwEndC_plainD` (`Glue/SplitDefW.lean`). -/
theorem nskEndC_plainD (env : CallEnv) : NskEndC S Map (runLCM env true Option.none) PlainD :=
  nskEndC_of (keyUndefC_plainD env) (sdwEndC_plainD env)

/-- **The guard on `PlainDM`** (a THEOREM since track H3): `TopKerfA` (`topKerfA_lcm`, `PlainD` has no
`%6`), `KeyUndefC` (`keyUndefC_plainD`), `NskEndC` (`nskEndC_plainD`). -/
theorem guardMonoC_plainDM : GuardMonoC S Map PlainDM :=
  fun env _ _ _ _ hp hs => (guard_finishLUR (nn := true) ((topKerfA_lcm env).sub noSix_of_plainD)
    (straightA_keys (keyUndefC_plainD env) (nskEndC_plainD env)) hp hs).imp_left (· rfl)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.SDInv
open Formalization SkaModel Glue in
#check @Glue.SDWK
open Formalization SkaModel Glue in
#check @Glue.sdwk_monoTryLoop
open Formalization SkaModel Glue in
#check @Glue.ks_monoBlocks
open Formalization SkaModel Glue in
#check @Glue.ks_runLCM
open Formalization SkaModel Glue in
#check @Glue.sdwEndC_lch
open Formalization SkaModel Glue in
#check @Glue.sdwEndC_plainD
open Formalization SkaModel Glue in
#print axioms Glue.sdwEndC_plainD
open Formalization SkaModel Glue in
#print axioms Glue.sdwEndC_lch
