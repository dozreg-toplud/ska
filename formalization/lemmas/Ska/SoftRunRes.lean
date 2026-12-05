import lemmas.Ska.CollapseRun
import lemmas.Compiler.CompRunHintKR
import lemmas.Compiler.CompRunDirectP
import lemmas.Compiler.CompRunResAll

/-! # What the soft run returns: the direct call with `sof` (track S1)

Facts of the MODEL alone (`callLS`, `softNew`, `softBond` of `Ska/SccLoopSoft.lean`, `runLCS2` of
`Ska/SccLoopSoft2.lean`): no pill noun is in them.  The invariant and the result (`GInv`, `GRes`,
`LInv`) are those of `Compiler/CompRunGoalL.lean`, so this file is stated in the namespace
`Compiler` and imports the result lemmas of the plain run (`CompRunRes.lean`,
`CompRunResAll.lean`); it imports nothing of the soft-run links (`CompRunSoft*`, `CompRunSt*`),
so `CompRunSoftChain2.lean` can import it.

* `softBond_res`: `+soft-bond` moves the counters up, keeps `drop`, and the need it returns (one
  bond around the sure need) meets `LInv` with the same registers.
* `res_callTailS`: the tail of a direct call (the formula unless `+safe-fol-fol`, `+past`, the
  subject under the need of the call, `+copy`) from a need with `LInv`.
* `softCallBlock_keep`: the block of the call (`%done`: the jump; else `+simple-next`, `+kerf`,
  the call) with `+soft-new`.
* **`res_callLS`**: the direct call in `callLS` (track K49: at any memo key), on EVERY goal with `GInv` (`%done`,
  `%pick`, `%next`, dropped or not, `sof` or not, soft block or not), returns `GRes`, from the
  results of the two parts (`q` only when it is run).
* **`res_softTail2`**: the clause of the class `SoftChainOk2` at the soft tail call
  `[%2 [%0 1] [%1 f]]` with no key under `%done`, text for text (the older `SoftCallRes` asked the
  `GInv` part of it on `runLCS`).
* **`medeKeepS_all`**: the clause of the class at a `%1` (`MedeKeepS k`), text for text; it is
  `medeLS_keep` of `Ska/CollapseRun.lean`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `+soft-new` leaves the `Gen` part alone. -/
theorem softNew_g {o kin : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd} {pro out : Nat}
    {aux : Option (Nat × Noun)} {s s' : GenSf (TreapMap mugF)} {u : Unit}
    (h : softNew o kin b rin ned sur pro out aux s = some (u, s')) : s'.g = s.g := by
  cases h; rfl

/-- **`+soft-bond`**: three labels more, the register counter not lower, `drop` kept; the need it
returns is one bond around the sure need of `nex`, with `LInv` and the same registers. -/
theorem softBond_res {nex nex' : NextL CSet} {region : List Nat} {s s' : GenSf (TreapMap mugF)}
    (hp : LInv s.g.re s.g.bo (Lazy.ofSure nex.laz.sure)) (h : softBond nex region s = some (nex', s')) :
    s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop ∧ JmpIn (· < s'.g.re) nex'.th ∧
      LInv s'.g.re s'.g.bo nex'.laz ∧ lregs nex'.laz = lregs (Lazy.ofSure nex.laz.sure) := by
  unfold softBond at h
  obtain ⟨l, s1, e1, h⟩ := st_bind h
  obtain ⟨o, s2, e2, h⟩ := st_bind h
  obtain ⟨hh, s3, e3, h⟩ := st_bind h
  obtain ⟨u, s4, e4, h⟩ := st_bind h
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨g2, f2, rfl⟩ := liftS_some e2
  obtain ⟨g3, f3, rfl⟩ := liftS_some e3
  obtain ⟨g4, f4, rfl⟩ := liftS_some e4
  obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 h
  have b1 : g1.bo = s.g.bo + 1 := (emit_bo f1).2
  have ho2 : o = g1.bo := (emit_bo f2).1
  have b2 : g2.bo = g1.bo + 1 := (emit_bo f2).2
  have b3 : g3.bo = g2.bo + 1 := (emit_bo f3).2
  have b4 : g4.bo = g3.bo := setTag_bo f4
  obtain ⟨r1, d1⟩ := (boUp_emit _).keep _ _ _ f1
  obtain ⟨r2, d2⟩ := (boUp_emit _).keep _ _ _ f2
  obtain ⟨r3, d3⟩ := (boUp_emit _).keep _ _ _ f3
  obtain ⟨r4, d4⟩ := (boUp_setTag _ _).keep _ _ _ f4
  have hre : s.g.re ≤ g4.re := Nat.le_trans r1 (Nat.le_trans r2 (Nat.le_trans r3 r4))
  have hbo : s.g.bo ≤ g4.bo := by omega
  have hb := linv_bound (linv_mono hp hre (show s.g.bo ≤ o by omega))
  have hi := linv_mono hb.1 (Nat.le_refl _) (show o + 1 ≤ g4.bo by omega)
  cases e
  exact ⟨hre, hbo, d4.trans (d3.trans (d2.trans d1)), jmpIn_jmp0 _ _, hi, hb.2⟩

/-- **The tail of a direct call in `CMS`** (the last four steps of every branch of `callLS`): from
a goal `[%next ~ th]` with `GInv` and a need of the call with `LInv`, the counters do not go
down, the goal returned meets `GInv`, and its registers are those of the need or new. -/
theorem res_callTailS {cod : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {p q : Nomm} {region : List Nat}
    (ihp : ∀ goal (gs gs1 : GenSf (TreapMap mugF)) nex, GInv gs.g goal → rp goal region gs = some (nex, gs1) →
      GRes gs.g goal gs1.g nex)
    (ihq : safeFolFol q = false → ∀ goal (gs gs1 : GenSf (TreapMap mugF)) nex, GInv gs.g goal →
      rq goal region gs = some (nex, gs1) → GRes gs.g goal gs1.g nex)
    {nexArg : NextL CSet} {gs gs1 : GenSf (TreapMap mugF)} {nex : NextL CSet}
    (hq : GInv gs.g (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th)) (hp : LInv gs.g.re gs.g.bo nexArg.laz)
    (h : (do
      let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS (TreapMap mugF) (NextL CSet))
      let nexFol ← liftS (pastL cod nexFol p region)
      let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
      liftS (copyL nexSub nexFol.laz)) gs = some (nex, gs1)) :
    gs.g.re ≤ gs1.g.re ∧ gs.g.bo ≤ gs1.g.bo ∧ GInv gs1.g nex.goal ∧
      ∀ x ∈ lregs nex.laz, x ∈ lregs nexArg.laz ∨ gs.g.re ≤ x := by
  obtain ⟨n2, s2, e1, h⟩ := st_bind h
  obtain ⟨n2', s3, e2, h⟩ := st_bind h
  obtain ⟨n1, s4, e3, e4⟩ := st_bind h
  obtain ⟨g3, f2, rfl⟩ := liftS_some e2
  obtain ⟨g5, f4, rfl⟩ := liftS_some e4
  have R2 : GRes gs.g (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) s2.g n2 := by
    by_cases hs : safeFolFol q = true
    · rw [if_pos hs] at e1
      cases st_pure e1
      refine ⟨Nat.le_refl _, Nat.le_refl _, hq, fun r hr => ?_⟩
      have hr' : r ∈ lregs (Lazy.ofSure (Sure.bunt : Sure CSet)) := hr
      rw [lregs_bunt] at hr'
      cases hr'
    · rw [if_neg hs] at e1
      exact ihq (by simpa using hs) _ _ _ _ hq e1
  have P3 := tail_pgoal hq hp R2 f2
  have ap : (lregs nexArg.laz ++ lregs (Lazy.ofSure (Sure.bunt : Sure CSet))).Nodup := by
    rw [lregs_bunt, List.append_nil]; exact hp.2.1
  obtain ⟨l, bb, i, s⟩ := tail_res hq hp ap R2 f2 (ihp _ _ _ _ P3.1 e3) f4
  refine ⟨l, bb, i, fun x hx => ?_⟩
  rcases s x hx with e' | e'
  · rw [lregs_bunt, List.append_nil] at e'; exact Or.inl e'
  · exact Or.inr e'

/-- A block and then `+soft-new` at it: the counters and `drop` as the block's `emit` leaves them. -/
theorem softBlock_keep {bl : Blob} {sof : Bool} {mk : Nat → CMS (TreapMap mugF) Unit}
    (hmk : ∀ o s u s', mk o s = some (u, s') → s'.g = s.g) {s s' : GenSf (TreapMap mugF)} {cb : Nat}
    (h : (do
      let o ← liftS (emit bl)
      if sof then mk o
      pure o : CMS (TreapMap mugF) Nat) s = some (cb, s')) :
    s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop := by
  obtain ⟨o, s1, a1, h⟩ := st_bind h
  obtain ⟨g1, f1, rfl⟩ := liftS_some a1
  have hg : s'.g = g1 := by
    split at h
    · obtain ⟨u, s2, a2, a3⟩ := st_bind h
      have hs : s' = s2 := (Prod.mk.inj (st_pure a3)).2
      rw [hs]
      exact hmk _ _ _ _ a2
    · exact congrArg GenSf.g (Prod.mk.inj (st_pure h)).2
  obtain ⟨r, d⟩ := (boUp_emit _).keep _ _ _ f1
  have bb := (boUp_emit _).le _ _ _ f1
  rw [hg]
  exact ⟨r, bb, d⟩

/-- **The block of a direct call with `+soft-new`** (the `callBlock` of `callLS`), on every goal:
the counters do not go down and `drop` is kept. -/
theorem softCallBlock_keep {b : Bell} {rin : Option Noun} {subNed : Need} {sur : NeedOrd} {sof : Bool}
    {goal : CGoalL CSet} {s s' : GenSf (TreapMap mugF)} {cb : Nat}
    (h : (match goal with
      | CGoalL.done => do
          let o ← liftS (emit ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩)
          if sof then softNew o 1 b rin subNed sur 0 0
          pure o
      | g => do
          let nex ← liftS (simpleNextL g)
          let (out, pro) ← kerfS nex
          let o ← liftS (emit ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro],
            Termin.hop (jmp0 out)⟩)
          if sof then softNew o 0 b rin subNed sur pro out
          pure o : CMS (TreapMap mugF) Nat) s = some (cb, s')) :
    s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop := by
  have next : ∀ g : CGoalL CSet, (do
      let nex ← liftS (simpleNextL g)
      let (out, pro) ← kerfS nex
      let o ← liftS (emit ⟨[], [callOpR b rin Option.none Option.none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩)
      if sof then softNew o 0 b rin subNed sur pro out
      pure o : CMS (TreapMap mugF) Nat) s = some (cb, s') →
      s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop := by
    intro g h
    obtain ⟨nex0, sa, a1, h⟩ := st_bind h
    obtain ⟨ga, f1, rfl⟩ := liftS_some a1
    obtain ⟨⟨out, pro⟩, sb, a2, h⟩ := st_bind h
    have k1 := (boUp_simpleNextL _).keep _ _ _ f1
    have k1b := (boUp_simpleNextL _).le _ _ _ f1
    have k2 := (boUpS_kerfS _).keep _ _ _ a2
    have k2b := ((boUpS_kerfS _).le _ _ _ a2).bo
    have k3 := softBlock_keep (fun _ _ _ _ h => softNew_g h) h
    exact ⟨Nat.le_trans k1.1 (Nat.le_trans k2.1 k3.1), Nat.le_trans k1b (Nat.le_trans k2b k3.2.1),
      k3.2.2.trans (k2.2.trans k1.2)⟩
  cases goal with
  | done => exact softBlock_keep (fun _ _ _ _ h => softNew_g h) h
  | pick z o => exact next _ h
  | next laz th => exact next _ h

/-- **The block of a memo-keyed call** (`keyBlockS`: `+simple-next`, `+kerf` at the soft map, one
`+emit`), on every goal: the counters do not go down and `drop` is kept (track K49). -/
theorem keyBlockS_keep {b : Bell} {k : Noun} {subV : List Nat} {goal : CGoalL CSet} {s s' : GenSf (TreapMap mugF)}
    {cb : Nat} (h : keyBlockS b k subV goal s = some (cb, s')) :
    s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop := by
  unfold keyBlockS at h
  obtain ⟨nex0, sa, a1, h⟩ := st_bind h
  obtain ⟨ga, f1, rfl⟩ := liftS_some a1
  obtain ⟨⟨out, pro⟩, sb, a2, h⟩ := st_bind h
  have h' : liftS (emit ⟨[], [callOp b (some k) Option.none subV pro], Termin.hop (jmp0 out)⟩) sb = some (cb, s') := h
  obtain ⟨g3, f3, rfl⟩ := liftS_some h'
  have k1 := (boUp_simpleNextL _).keep _ _ _ f1
  have k1b := (boUp_simpleNextL _).le _ _ _ f1
  have k2 := (boUpS_kerfS _).keep _ _ _ a2
  have k2b := ((boUpS_kerfS _).le _ _ _ a2).bo
  obtain ⟨r3, d3⟩ := (boUp_emit _).keep _ _ _ f3
  have b3 := (boUp_emit _).le _ _ _ f3
  exact ⟨Nat.le_trans k1.1 (Nat.le_trans k2.1 r3), Nat.le_trans k1b (Nat.le_trans k2b b3), d3.trans (k2.2.trans k1.2)⟩

/-- **The need of the callee after the block** (`nex-arg`: `+soft-bond` when the block is soft,
the need of the registers as it is otherwise), from a state where those registers are below the
counter: the counters do not go down, `drop` stays off, the `then` is a block, the need meets
`LInv` and holds the registers of `sub-ned` (track K49: the step of `res_callArgS`, a lemma of its
own, for the goals of the two parts of the call). -/
theorem softArg_inv {subNed : Need} {cb : Nat} {region : List Nat} {s s1 : GenSf (TreapMap mugF)} {nexArg : NextL CSet}
    (hp : LInv s.g.re s.g.bo (Lazy.ofSure (⟨subNed, HoonSet.empty⟩ : Sure CSet))) (hds : s.g.drop = false)
    (ea : (withSoft fun sf => if sf cb then softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
        else pure ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : CMS (TreapMap mugF) (NextL CSet)) s
      = some (nexArg, s1)) :
    s.g.re ≤ s1.g.re ∧ s.g.bo ≤ s1.g.bo ∧ s1.g.drop = false ∧ JmpIn (· < s1.g.re) nexArg.th ∧
      LInv s1.g.re s1.g.bo nexArg.laz ∧ lregs nexArg.laz = flattenNeed subNed := by
  simp only [withSoft] at ea
  split at ea
  · obtain ⟨r, b', d, j, i, l⟩ :=
      softBond_res (nex := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩) hp ea
    refine ⟨r, b', d.trans hds, j, i, ?_⟩
    rw [l]
    exact lregs_ofSure _
  · cases st_pure ea
    exact ⟨Nat.le_refl _, Nat.le_refl _, hds, jmpIn_jmp0 _ _, hp, lregs_ofSure _⟩

/-- **The call that is not dropped, from the registers of its need on**: `+soft-bond` when the
block is soft, then the tail. -/
theorem res_callArgS {cod : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {p q : Nomm} {region : List Nat}
    (ihp : ∀ goal (gs gs1 : GenSf (TreapMap mugF)) nex, GInv gs.g goal → rp goal region gs = some (nex, gs1) →
      GRes gs.g goal gs1.g nex)
    (ihq : safeFolFol q = false → ∀ goal (gs gs1 : GenSf (TreapMap mugF)) nex, GInv gs.g goal →
      rq goal region gs = some (nex, gs1) → GRes gs.g goal gs1.g nex)
    {bNed : NeedOrd} {subNed : Need} {cb : Nat} {g0 g1 : Gen (TreapMap mugF)} {s gs1 : GenSf (TreapMap mugF)}
    {nex : NextL CSet} (hd : g0.drop = false) (e1 : needOrdAllocRegs bNed g0 = some (subNed, g1))
    (K : g1.re ≤ s.g.re ∧ g1.bo ≤ s.g.bo ∧ s.g.drop = g1.drop)
    (h : (do
      let nexArg ← withSoft fun sf => if sf cb then softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
        else pure ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩
      let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS (TreapMap mugF) (NextL CSet))
      let nexFol ← liftS (pastL cod nexFol p region)
      let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
      liftS (copyL nexSub nexFol.laz)) s = some (nex, gs1)) :
    g0.re ≤ gs1.g.re ∧ g0.bo ≤ gs1.g.bo ∧ GInv gs1.g nex.goal ∧ ∀ x ∈ lregs nex.laz, g0.re ≤ x := by
  obtain ⟨⟨k, hk⟩, hre, hdist, hmem⟩ := needOrdAllocRegs_spec _ _ _ _ e1
  have hb1 : g1.bo = g0.bo := by rw [hk]
  have hd1 : g1.drop = g0.drop := by rw [hk]
  have hds : s.g.drop = false := K.2.2.trans (hd1.trans hd)
  have hp : LInv s.g.re s.g.bo (Lazy.ofSure (⟨subNed, HoonSet.empty⟩ : Sure CSet)) :=
    linv_need (fun r hr => Nat.lt_of_lt_of_le (hmem r hr).2 K.1) hdist
  obtain ⟨nexArg, s1, ea, h⟩ := st_bind h
  have A := softArg_inv hp hds ea
  obtain ⟨r1, b1, d1, j1, i1, l1⟩ := A
  obtain ⟨l, bb, i, sx⟩ := res_callTailS ihp ihq ⟨linv_bunt _ _, d1, j1⟩ i1 h
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sx x hx with e | e
  · rw [l1] at e
    exact (hmem x ((mem_flat _ _).1 e)).1
  · omega

set_option hygiene false in
/-- The steps shared by the three goals of `res_callLS` once the call is known not to be dropped;
`kp` is what the block step keeps (`softCallBlock_keep` with no key, `keyBlockS_keep` at a key). -/
local macro "soft_call_nd" kp:term : tactic => `(tactic| (
  obtain ⟨subNed, s1, e1, h⟩ := st_bind h
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨cb, s2, e2, h⟩ := st_bind h
  obtain ⟨l, bb, i, sx⟩ := res_callArgS ihp ihq hd f1 $kp h
  exact ⟨l, bb, i, fun x hx => Or.inl (sx x hx)⟩))

set_option hygiene false in
/-- A call that is not dropped under the goal `g` (`d`: the fact that it is not, for `simp`), at
either key: with no key the block of `callLS` (`softCallBlock_keep`), at a key `keyBlockS`. -/
local macro "soft_call_leaf" g:term:max d:term:max : tactic => `(tactic| (
  rcases key with _ | k
  · cases hn : env.need b with
    | none => simp [callLS, $d:term, hn] at h
    | some bNed =>
      simp only [callLS, $d:term, hn, Bool.false_eq_true, if_false] at h
      soft_call_nd (softCallBlock_keep (goal := $g) e2)
  · cases hm : memoNeed (some k) (env.need b) with
    | none => simp [callLS, $d:term, hm] at h
    | some bNed =>
      simp only [callLS, $d:term, hm, Bool.false_eq_true, if_false] at h
      soft_call_nd (keyBlockS_keep e2)))

/-- **What a direct call returns in `callLS`** (`GRes`), on every goal with `GInv`: `%done`,
`%pick` and `%next`, dropped or not, with `sof` or not, at a soft block (`+soft-bond`) or not.
`rp`, `rq` are the runs of the two parts with their results; the formula's is asked only when it is
run (not `+safe-fol-fol`).  Track K49: at ANY memo key (it was none): the keyed call differs in its
block only (`keyBlockS`, `keyBlockS_keep`). -/
theorem res_callLS {env : CallEnv} {rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)} {p q : Nomm}
    {b : Bell} {key : Option Noun} {msup : Option Nomm} {region : List Nat}
    (ihp : ∀ goal (gs gs1 : GenSf (TreapMap mugF)) nex, GInv gs.g goal → rp goal region gs = some (nex, gs1) →
      GRes gs.g goal gs1.g nex)
    (ihq : safeFolFol q = false → ∀ goal (gs gs1 : GenSf (TreapMap mugF)) nex, GInv gs.g goal →
      rq goal region gs = some (nex, gs1) → GRes gs.g goal gs1.g nex)
    {goal : CGoalL CSet} {gs gs1 : GenSf (TreapMap mugF)} {nex : NextL CSet} (hi : GInv gs.g goal)
    (h : callLS env rp rq p q (some (b, key)) msup goal region gs = some (nex, gs1)) :
    GRes gs.g goal gs1.g nex := by
  have hd := ginv_drop hi
  cases goal with
  | next laz th =>
    cases hdr : (env.pure b && Lazy.noneEquivalentL laz) with
    | true =>
      simp only [callLS, hdr, if_true] at h
      obtain ⟨l, bb, i, sx⟩ := res_callTailS (nexArg := ⟨Lazy.ofSure Sure.bunt, th⟩) ihp ihq
        ⟨linv_bunt _ _, hi.2.1, hi.2.2⟩ (linv_bunt _ _) h
      refine ⟨l, bb, i, fun x hx => ?_⟩
      rcases sx x hx with e | e
      · have e' : x ∈ lregs (Lazy.ofSure (Sure.bunt : Sure CSet)) := e
        rw [lregs_bunt] at e'
        cases e'
      · exact Or.inl e
    | false => soft_call_leaf (CGoalL.next laz th) hdr
  | pick z o => soft_call_leaf (CGoalL.pick z o) callLS
  | done => soft_call_leaf CGoalL.done callLS

/-- **The result of the soft call of the class `SoftChainOk2`** (track K27: on every goal; it was
the clause under `%done`, text for text): the model's run of `[%2 [%0 1] [%1 f]]` with the bell `b`
and no key, from a state with `GInv` of the goal, returns `GRes`.  The subject `[%0 1]` is the lifted leaf (`res_n0`); the formula `[%1 f]` is
`+safe-fol-fol`, never run. -/
theorem res_softTail2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (region : List Nat) (msup : Option Nomm)
    (f : Noun) (b : Bell) (goal : CGoalL CSet) :
    ∀ (gs : GenSf (TreapMap mugF)) nex gs1, GInv gs.g goal →
      runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, Option.none)))
        goal region gs = some (nex, gs1) → GRes gs.g goal gs1.g nex := by
  intro gs nex gs1 hi h
  refine res_callLS (rp := runLCS2 env snd msup (Nomm.n0 1)) (rq := runLCS2 env snd msup (Nomm.n1 f))
    (fun goal gs gs1 nex hi h => ?_) (fun hf => ?_) hi (by simpa only [runLCS2] using h)
  · simp only [runLCS2] at h
    obtain ⟨g', e, rfl⟩ := liftS_some h
    exact res_n0 env msup 1 region goal gs.g g' nex hi e
  · cases (rfl : safeFolFol (Nomm.n1 f) = true).symm.trans hf

/-- **The clause of `SoftChainOk2` at a `%1`** (`MedeKeepS k`, text for text), for every `k`. -/
theorem medeKeepS_all (k : Noun) :
    ∀ (th : Jmp) (laz : Lazy CSet) (gs gs' : GenSf (TreapMap mugF)) (o : Nat), gs.g.drop = false →
      medeLS th k laz gs = some (o, gs') → gs.g.re ≤ gs'.g.re ∧ gs.g.bo ≤ gs'.g.bo ∧ gs'.g.drop = false :=
  medeLS_keep k

end Compiler
end Formalization
