import lemmas.Ska.SixForkRun
import lemmas.Ska.CompSixNxS
import lemmas.Ska.CompGenConsC
import lemmas.Ska.CompGenConsE
import lemmas.Ska.CompGenTop
import lemmas.Ska.CompNestRun
import lemmas.Ska.RawStEnt
import lemmas.Ska.RawInvCLLab
import lemmas.Ska.CompSixNextCond

/-!
# The fork's layout from the run (track BF2)

`ForkLay` (`Ska/SixForkRun.lean`) is the layout of the fork blocks in the final state of a `%6` head
that forks at the parked goal `[bunt ~ [o ofSure u]]`.  Here it is read off the run:

* **`forkL_park`**: `+fork` at the parked goal, exactly: the two top kids `bo`, `bo + 1` and their
  join `bo + 2` (the sure part `bunt` asks nothing), the kids `k0 = bo + 3`, `k1 = bo + 4` of the bond,
  `o`'s old body at `o2 = bo + 5`, the join `barg = bo + 6` (parameters `u`), the `brz` block
  `o1 = bo + 7` on the proxy `p` of the test's register, and `o` re-pointed to `[hop o1]`.
* **`sixNextForkC_apart`**: the forking arm of `%6` as its steps.
* **`TailKeep`**, **`forkLay_of_tail`**: the tail of the run after `+fork` keeps the four fork blocks
  `o`, `o2`, `barg`, `o1`, `cond` below its start, and no entry of its result is at one of them; then
  `ForkLay` holds in the final state.
* **`sect_frame`** (track BF3): `+sect` with no tag premise (it may thread a branch's proxy).
* **`tailKeep_of`**: `TailKeep` from the tail's steps: the branches' `FrameG` and `LabUniq` (what
  `KidG7` gives at the kids' goals), `+sect` (`sect_frame`), `+past-fork`, `+lazy-shut`, the test's
  `FrameG` and `LabUniq` at `%next [this rc]`, `+copy`.
* The NAMED PREMISE **`SixForkRest`** (moved here from `Ska/SixForkRun.lean`; `TailKeep` in place of BF1's
  `ForkLay`) and **`runG7_sixFork`**: `Glue.SixForkPark`'s body from it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+fork` at the parked goal -/

/-- **`+fork` at the parked goal `[bunt ~ [o ofSure u]]`**, exactly (track BF2): from a state that
does not drop, with `o` below `bo`, the kids' lazies, the fresh registers of the kids' halves, the
proxy `p` of `rc` (the last register taken), the tags of the kids (`o`'s), and the nine blocks. -/
theorem forkL_park {u : Sure S} {o rc : Nat} {th : Jmp} {g gF : Gen Map} {x0 x1 : NextL S}
    (h : forkL ⟨mk Sure.bunt [] [(o, ofSure u)], th⟩ rc g = some ((x0, x1), gF)) (hd : g.drop = false)
    (ho : o < g.bo) :
    ∃ (n0 n1 : Need) (b : Blob) (tag : List Nat) (p : Nat),
      th.args = [] ∧
      x0 = ⟨mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g.bo + 3, ofSure ⟨n0, u.lok⟩)], jmp0 g.bo⟩ ∧
      x1 = ⟨mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g.bo + 4, ofSure ⟨n1, u.lok⟩)], jmp0 (g.bo + 1)⟩ ∧
      NCopy u.ned n0 ∧ NCopy u.ned n1 ∧ Distinct n0 ∧ Distinct n1 ∧ (∀ y, NMem n0 y → ¬ NMem n1 y) ∧
      (∀ y, NMem n0 y ∨ NMem n1 y → g.re ≤ y ∧ y < p) ∧ g.re ≤ p ∧ gF.re = p + 1 ∧
      gF.bo = g.bo + 8 ∧ gF.drop = g.drop ∧ gF.id = g.id ∧
      HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ (∃ j, b.fin = Termin.hop j) ∧
      HoonMap.get g.tags o = some tag ∧
      gF.cond = HoonMap.put g.cond p (rc, tag) ∧
      gF.tags = HoonMap.put (HoonMap.put g.tags (g.bo + 3) tag) (g.bo + 4) tag ∧
      HoonMap.get gF.blocks g.bo = some ⟨[], [], Termin.hop (jmp0 (g.bo + 2))⟩ ∧
      HoonMap.get gF.blocks (g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 (g.bo + 2))⟩ ∧
      HoonMap.get gF.blocks (g.bo + 2) = some ⟨[], [], Termin.hop (jmp0 th.there)⟩ ∧
      HoonMap.get gF.blocks (g.bo + 3) = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo + 6⟩⟩ ∧
      HoonMap.get gF.blocks (g.bo + 4) = some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo + 6⟩⟩ ∧
      HoonMap.get gF.blocks (g.bo + 5) = some ⟨[], b.body, b.fin⟩ ∧
      HoonMap.get gF.blocks (g.bo + 6) = some ⟨flattenNeed u.ned, [], Termin.hop (jmp0 (g.bo + 5))⟩ ∧
      HoonMap.get gF.blocks (g.bo + 7) = some ⟨[], [], Termin.brz p (jmp0 (g.bo + 3)) (jmp0 (g.bo + 4))⟩ ∧
      HoonMap.get gF.blocks o = some ⟨[], [], Termin.hop (jmp0 (g.bo + 7))⟩ ∧
      ∀ k, (k < g.bo ∨ g.bo + 8 ≤ k) → k ≠ o → HoonMap.get gF.blocks k = HoonMap.get g.blocks k := by
  unfold forkL at h
  obtain ⟨o0, gA, hA, h⟩ := bind_some h
  obtain ⟨o1, gB, hB, h⟩ := bind_some h
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at hA hB
  obtain ⟨rfl, rfl⟩ := hA
  obtain ⟨rfl, rfl⟩ := hB
  have hth : th.args = [] := by
    cases e : th.args with
    | nil => rfl
    | cons a as => simp [e] at h
  simp only [hth, ne_eq, not_true_eq_false, if_false] at h
  obtain ⟨⟨l0, l1⟩, gL, hL, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  -- the root: `+fork-sure` of `bunt`
  rw [forkLoop] at hL
  obtain ⟨⟨s0, s1⟩, gS, hS, hL⟩ := bind_some hL
  simp only [forkSure, forkNeed, forkNeedGo, Sure.bunt, bind_apply, pure_apply, Option.bind_some,
    emit_apply, emir, Gen.emitted, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at hS
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hS
  obtain ⟨⟨f0, f1⟩, gK, hK, hL⟩ := bind_some hL
  simp only [forkForks, pure_apply, Option.some.injEq, Prod.mk.injEq] at hK
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hK
  obtain ⟨⟨b0, b1⟩, gD, hD, hL⟩ := bind_some hL
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hL
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hL
  -- the bond
  rw [forkBonds] at hD
  obtain ⟨o0k, g1, h1, hD⟩ := bind_some hD
  obtain ⟨o1k, g2, h2, hD⟩ := bind_some hD
  obtain ⟨oi2, g3, h3, hD⟩ := bind_some hD
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at h1 h2 h3
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨u4, g4, h4, hD⟩ := bind_some hD
  simp only [copyTag, hd, Bool.false_eq_true, if_false] at h4
  obtain ⟨tag, htag, h4⟩ := Option.map_eq_some_iff.mp h4
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨-, rfl⟩ := h4
  obtain ⟨⟨l0', l1'⟩, g5, h5, hD⟩ := bind_some hD
  rw [ofSure, forkLoop] at h5
  obtain ⟨⟨t0, t1⟩, g6, h6, h5⟩ := bind_some h5
  obtain ⟨⟨f0, f1⟩, gK, hK, h5⟩ := bind_some h5
  simp only [forkForks, pure_apply, Option.some.injEq, Prod.mk.injEq] at hK
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hK
  obtain ⟨⟨c0, c1⟩, gK, hK, h5⟩ := bind_some h5
  simp only [forkBonds, pure_apply, Option.some.injEq, Prod.mk.injEq] at hK h5
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hK
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
  unfold forkSure forkNeed at h6
  obtain ⟨⟨q0, q1⟩, g7, h7, h6⟩ := bind_some h6
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h6
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
  obtain ⟨⟨m0, m1⟩, g8, h8, h7⟩ := bind_some h7
  obtain ⟨⟨k, eN⟩, cp0, cp1, d0, d1, j01, r01⟩ := forkNeedGo_spec _ _ _ _ _ h8
  subst eN
  simp only [bind_apply, emit_apply, Option.bind_some, pure_apply, emir, Gen.emitted, hd, Bool.false_eq_true,
    if_false, Option.some.injEq, Prod.mk.injEq] at h7
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h7
  obtain ⟨p, g9, h9, hD⟩ := bind_some hD
  have n3 : o ≠ g.bo + 1 + 1 + 1 := by omega
  have n4 : o ≠ g.bo + 1 + 1 + 1 + 1 := by omega
  simp only [proxy, hd, Bool.false_eq_true, if_false, List.foldl_cons, List.foldl_nil, HoonMap.get_put, n3, n4,
    htag, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h9
  obtain ⟨rfl, rfl⟩ := h9
  obtain ⟨oi1, g10, h10, hD⟩ := bind_some hD
  rw [emit_apply] at h10
  simp only [Option.some.injEq, Prod.mk.injEq] at h10
  obtain ⟨rfl, rfl⟩ := h10
  obtain ⟨u11, g11, h11, hD⟩ := bind_some hD
  simp only [forkBonds, pure_apply, bind_apply, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hD
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hD
  have e0 : o ≠ g.bo := by omega
  have e1 : o ≠ g.bo + 1 := by omega
  have e2 : o ≠ g.bo + 1 + 1 := by omega
  have e5 : o ≠ g.bo + 1 + 1 + 1 + 1 + 1 := by omega
  have e6 : o ≠ g.bo + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  have e7 : o ≠ g.bo + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  unfold insertHop at h11
  simp only [Gen.emitted, Bool.false_eq_true, ↓reduceIte, HoonMap.get_put, e0, e1, e2, n3, n4, e5, e6, e7] at h11
  obtain ⟨b, hb, h11⟩ := Option.bind_eq_some_iff.mp h11
  have f3 : o ≠ g.bo + 3 := by omega
  have f4 : o ≠ g.bo + 4 := by omega
  have f5 : o ≠ g.bo + 5 := by omega
  have f6 : o ≠ g.bo + 6 := by omega
  have f7 : o ≠ g.bo + 7 := by omega
  have f2 : o ≠ g.bo + 2 := by omega
  replace hb : HoonMap.get g.blocks o = some b := by
    simpa [Gen.emitted, HoonMap.get_put, e0, e1, f2, f3, f4, f5, f6, f7] using hb
  split at h11
  case h_2 => cases h11
  rename_i j hj
  by_cases hp : b.par = []
  case neg => simp [hp] at h11
  simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h11
  obtain ⟨-, rfl⟩ := h11
  have r0 : g.bo ≠ o := by omega
  have r1 : g.bo + 1 ≠ o := by omega
  have r2 : g.bo + 2 ≠ o := by omega
  have r3 : g.bo + 3 ≠ o := by omega
  have r4 : g.bo + 4 ≠ o := by omega
  have r5 : g.bo + 5 ≠ o := by omega
  have r6 : g.bo + 6 ≠ o := by omega
  have r7 : g.bo + 7 ≠ o := by omega
  refine ⟨m0, m1, b, tag, g.re + k, hth, rfl, rfl, cp0, cp1, d0, d1, j01, fun y hy => ?_, Nat.le_add_right _ _,
    rfl, rfl, hd.symm, rfl, hb, hp, ⟨j, hj⟩, htag, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k' hk' hko => ?_⟩
  · simpa using r01 y hy
  rotate_right
  · have q0 : k' ≠ g.bo := by omega
    have q1 : k' ≠ g.bo + 1 := by omega
    have q2 : k' ≠ g.bo + 2 := by omega
    have q3 : k' ≠ g.bo + 3 := by omega
    have q4 : k' ≠ g.bo + 4 := by omega
    have q5 : k' ≠ g.bo + 5 := by omega
    have q6 : k' ≠ g.bo + 6 := by omega
    have q7 : k' ≠ g.bo + 7 := by omega
    simp only [Gen.emitted, HoonMap.get_put, Nat.add_assoc, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte]
    simp [q0, q1, q2, q3, q4, q5, q6, q7, Ne.symm q0, Ne.symm q1, Ne.symm q2, Ne.symm q3, Ne.symm q4,
      Ne.symm q5, Ne.symm q6, Ne.symm q7, hko]
  all_goals simp only [Gen.emitted, HoonMap.get_put, Nat.add_assoc, Nat.reduceAdd, Bool.false_eq_true,
    ↓reduceIte]
  all_goals simp [jmp0, flattenNeed, r0, r1, r2, r3, r4, r5, r6, r7, hp]

/-! ## The forking arm as its steps -/

/-- **`sixNextForkC` as its steps** (track BF2): `+re` (the test's register `g0.re`), `+fork`, `+id`, the
run of the no branch at `x1`, of the yes branch at `x0`, `+sect`, `+past-fork`, the `%brn` block at the
`bo` of `+sect`'s state, `+lazy-shut` there, the run of the test at `%next [this rc]` into that block, and
`+copy`. -/
theorem sixNextForkC_apart {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    {p : Nomm} {laz : Lazy S} {th : Jmp} {region : List Nat} {g0 g9 : Gen Map} {nex : NextL S}
    (h : sixNextForkC cod rp rq rr p laz th region g0 = some (nex, g9)) :
    ∃ (x0 x1 nex1 nex0 nexC : NextL S) (lz lw lz3 : Lazy S) (yes nuh : Nat) (gF gR gQ gS gK gC : Gen Map),
      forkL ⟨laz, th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF) ∧
      rr (CGoalL.next x1.laz x1.th) (gF.id :: region) { gF with id := gF.id + 1 } = some (nex1, gR) ∧
      rq (CGoalL.next x0.laz x0.th) (gF.id :: region) gR = some (nex0, gQ) ∧
      sect nex0 nex1 x0.th.there x1.th.there (gF.id :: region) gF.cond gR.cond gQ = some ((lz, yes, nuh), gS) ∧
      pastFork cod lz p = some lw ∧
      lazyShut gS.bo lw (gS.emitted ⟨[], [], Termin.brn g0.re (jmp0 yes) (jmp0 nuh)⟩) = some (lz3, gK) ∧
      rp (CGoalL.next (ofSure ⟨Need.this g0.re, HoonSet.empty⟩) (jmp0 gS.bo)) region gK = some (nexC, gC) ∧
      copyL nexC lz3 gC = some (nex, g9) := by
  unfold sixNextForkC at h
  obtain ⟨rc, ga, e0, h⟩ := bind_some h
  rw [re_apply] at e0
  simp only [Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨⟨x0, x1⟩, gF, e1, h⟩ := bind_some h
  obtain ⟨rid, gI, e2, h⟩ := bind_some h
  simp only [idM, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨cb, gc1, ec1, h⟩ := bind_some h
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at ec1
  obtain ⟨rfl, rfl⟩ := ec1
  obtain ⟨nex1, gR, e5, h⟩ := bind_some h
  obtain ⟨cw, gc2, ec2, h⟩ := bind_some h
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at ec2
  obtain ⟨rfl, rfl⟩ := ec2
  obtain ⟨nex0, gQ, e6, h⟩ := bind_some h
  obtain ⟨⟨lz, yes, nuh⟩, gS, e7, h⟩ := bind_some h
  obtain ⟨lw, g8, e8, h⟩ := bind_some h
  unfold liftO at e8
  obtain ⟨lw0, hpf, e8⟩ := Option.map_eq_some_iff.mp e8
  simp only [Prod.mk.injEq] at e8
  obtain ⟨rfl, rfl⟩ := e8
  obtain ⟨o, gE, e9, h⟩ := bind_some h
  rw [emit_apply] at e9
  simp only [Option.some.injEq, Prod.mk.injEq] at e9
  obtain ⟨rfl, rfl⟩ := e9
  obtain ⟨lz3, gK, e10, h⟩ := bind_some h
  obtain ⟨nexC, gC, e11, h⟩ := bind_some h
  exact ⟨x0, x1, nex1, nex0, nexC, lz, _, lz3, yes, nuh, gF, gR, gQ, gS, gK, gC, e1, e5, e6, e7, hpf, e10, e11, h⟩

/-! ## `+sect` without tags: its frame (track BF3)

`sect_specS` reads `+sect` when the branches added no `cond` key off their region (then the threading
puts nothing).  At a fork run a branch may add such a key (a call's `+kern` proxies the kid's block, which
carries the parked block's tag): `+sect` then threads it.  The frame below holds either way. -/

/-- One step of a `rep` of `+sect` writes only `cond`, at a key of `made`, and `re`, up. -/
theorem sectStep_frame {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} {acc acc' : SectAcc Map} {k : Nat}
    {g g' : Gen Map} (e : sectStep rid yes made acc k g = some (acc', g')) :
    g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧
      ∀ y, HoonMap.get g'.cond y = HoonMap.get g.cond y ∨ (HoonMap.get made y).isSome = true := by
  unfold sectStep at e
  dsimp only at e
  cases hm : HoonMap.get made k with
  | none => rw [hm] at e; cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ => Or.inl rfl⟩
  | some p =>
    obtain ⟨df, tag⟩ := p
    rw [hm] at e
    dsimp only at e
    have hk : ∀ (c : Map (Nat × List Nat)) v y,
        HoonMap.get (HoonMap.put c k v) y = HoonMap.get c y ∨ (HoonMap.get made y).isSome = true := fun c v y => by
      rw [HoonMap.get_put]
      by_cases hyk : y = k
      · subst hyk; right; rw [hm]; rfl
      · rw [if_neg hyk]; exact Or.inl rfl
    split at e
    · cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ => Or.inl rfl⟩
    · split at e
      · cases e; exact ⟨rfl, rfl, rfl, Nat.le_refl _, hk _ _⟩
      · cases e; exact ⟨rfl, rfl, rfl, Nat.le_succ _, hk _ _⟩

theorem foldlM_sectStep_frame (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) :
    ∀ (ks : List Nat) (acc : SectAcc Map) {g g' : Gen Map} {acc' : SectAcc Map},
      (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') →
      g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧
        ∀ y, HoonMap.get g'.cond y = HoonMap.get g.cond y ∨ (HoonMap.get made y).isSome = true
  | [], acc, g, g', acc', e => by
    simp only [List.foldlM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ => Or.inl rfl⟩
  | k :: ks, acc, g, g', acc', e => by
    simp only [List.foldlM] at e
    obtain ⟨a1, g1, e1, e2⟩ := bind_some e
    obtain ⟨b1, o1, d1, r1, c1⟩ := sectStep_frame e1
    obtain ⟨b2, o2, d2, r2, c2⟩ := foldlM_sectStep_frame rid yes made ks a1 e2
    refine ⟨b2.trans b1, o2.trans o1, d2.trans d1, Nat.le_trans r1 r2, fun y => ?_⟩
    rcases c2 y with h | h
    · rw [h]; exact c1 y
    · exact Or.inr h

/-- **The blocks keep their labels, their hops' targets, and off `T` their parameters** (track BF4): a
block of `bl'` stands where a block of `bl` stood and conversely, with the same parameters unless at a label
of `T`, and a hop of it goes where the old block hopped (`+sect`'s threading: the join's parameters, the
ends' `lens-hop`). -/
def HopKeep (T : Nat → Prop) (bl bl' : Map Blob) : Prop :=
  ∀ k, (HoonMap.get bl' k).isSome = (HoonMap.get bl k).isSome ∧ ∀ b', HoonMap.get bl' k = some b' →
    ∃ b, HoonMap.get bl k = some b ∧ (¬ T k → b'.par = b.par) ∧
      ∀ j', b'.fin = Termin.hop j' → ∃ j, b.fin = Termin.hop j ∧ j.there = j'.there

theorem HopKeep.refl (T : Nat → Prop) (bl : Map Blob) : HopKeep T bl bl :=
  fun _ => ⟨rfl, fun b' h => ⟨b', h, fun _ => rfl, fun j' e => ⟨j', e, rfl⟩⟩⟩

theorem HopKeep.trans {T : Nat → Prop} {a b c : Map Blob} (x : HopKeep T a b) (y : HopKeep T b c) :
    HopKeep T a c := fun k => ⟨(y k).1.trans (x k).1, fun b2 h2 => by
  obtain ⟨b1, h1, p1, f1⟩ := (y k).2 b2 h2
  obtain ⟨b0, h0, p0, f0⟩ := (x k).2 b1 h1
  refine ⟨b0, h0, fun hT => (p1 hT).trans (p0 hT), fun j2 e2 => ?_⟩
  obtain ⟨j1, e1, t1⟩ := f1 j2 e2
  obtain ⟨j0, e0, t0⟩ := f0 j1 e1
  exact ⟨j0, e0, t0.trans t1⟩⟩

theorem HopKeep.mono {T T' : Nat → Prop} {bl bl' : Map Blob} (h : HopKeep T bl bl') (hT : ∀ k, T k → T' k) :
    HopKeep T' bl bl' := fun k => ⟨(h k).1, fun b' hb => by
  obtain ⟨b, e, p, f⟩ := (h k).2 b' hb
  exact ⟨b, e, fun hn => p fun t => hn (hT k t), f⟩⟩

theorem HopKeep.put {T : Nat → Prop} {bl : Map Blob} {o : Nat} {b b' : Blob} (hb : HoonMap.get bl o = some b)
    (hp : ¬ T o → b'.par = b.par)
    (hf : ∀ j', b'.fin = Termin.hop j' → ∃ j, b.fin = Termin.hop j ∧ j.there = j'.there) :
    HopKeep T bl (HoonMap.put bl o b') := fun k => by
  rw [HoonMap.get_put]
  by_cases hk : k = o
  · subst hk; rw [if_pos rfl, hb]; exact ⟨rfl, fun b2 h2 => by cases h2; exact ⟨b, rfl, hp, hf⟩⟩
  · rw [if_neg hk]; exact (HopKeep.refl T bl) k

/-- **`HopKeep` keeps `UpBelow`** (the hops up go where they went). -/
theorem HopKeep.up {T : Nat → Prop} {g g' : Gen Map} (h : HopKeep T g.blocks g'.blocks) (hb : g.bo ≤ g'.bo)
    (hu : UpBelow g) : UpBelow g' := by
  rintro u t ⟨b', j', hb', hf', ht', hlt⟩
  obtain ⟨b, e, -, f⟩ := (h u).2 b' hb'
  obtain ⟨j, ej, tj⟩ := f j' hf'
  have := hu u t ⟨b, j, e, ej, tj.trans ht', hlt⟩
  omega

/-- **`HopKeep` keeps `Clear`.** -/
theorem HopKeep.clear {T : Nat → Prop} {g g' : Gen Map} (h : HopKeep T g.blocks g'.blocks) (hb : g'.bo = g.bo)
    (hc : Clear g) : Clear g' := fun k hk => by
  have e := (h k).1
  rw [hc k (by omega)] at e
  cases h' : HoonMap.get g'.blocks k with
  | none => rfl
  | some _ => rw [h'] at e; cases e

theorem lensHop_keep {args : List (Option Nat)} {b b' : Blob} (h : lensHop args b = some b') :
    b'.par = b.par ∧ ∀ j', b'.fin = Termin.hop j' → ∃ j, b.fin = Termin.hop j ∧ j.there = j'.there := by
  unfold lensHop at h
  split at h
  · rename_i t ht
    cases h
    refine ⟨rfl, fun j' e => ?_⟩
    simp only [Termin.hop.injEq] at e
    exact ⟨t, ht, by rw [← e]⟩
  · cases h

/-- **The threading of `+sect`** writes the blocks only at the two ends and the block they hop to, and
`cond` only at the keys the branches made (`made0`, `made1`); `re` up, `bo` and `drop` kept.  Track BF4: every
block keeps its label and its hop's target, and its parameters but at the block the first end hops to. -/
theorem sectThread_frame {rid o0 o1 : Nat} {cb cw : Map (Nat × List Nat)} {g g' : Gen Map} {u : Unit}
    (e : sectThread rid o0 o1 cb cw g = some (u, g')) :
    g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re ∧
      (∀ k, k ≠ o0 → k ≠ o1 → (∀ b t, HoonMap.get g.blocks o0 = some b → b.fin = Termin.hop t → k ≠ t.there) →
        HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧
      (∀ y, HoonMap.get g'.cond y = HoonMap.get g.cond y ∨ (HoonMap.get (difM g.cond cw) y).isSome = true ∨
        (HoonMap.get (difM cw cb) y).isSome = true) ∧
      HopKeep (fun k => ∃ b t, HoonMap.get g.blocks o0 = some b ∧ b.fin = Termin.hop t ∧ k = t.there)
        g.blocks g'.blocks := by
  unfold sectThread at e
  obtain ⟨b0, h0, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, h1, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i t0 t1 f0 f1
    split at e
    · cases e
    · obtain ⟨bt, ht, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨acc, gA, eA, e⟩ := bind_some e
      obtain ⟨acc', gB, eB, e⟩ := bind_some e
      obtain ⟨_, gC, eC, e⟩ := bind_some e
      obtain ⟨_, gD, eD, eE⟩ := bind_some e
      obtain ⟨bA, oA, dA, rA, cA⟩ := foldlM_sectStep_frame _ _ _ _ _ eA
      obtain ⟨bB, oB, dB, rB, cB⟩ := foldlM_sectStep_frame _ _ _ _ _ eB
      have jab : ∀ {o : Nat} {f : Blob → Option Blob} {g g' : Gen Map} {u : Unit}, jabBlock o f g = some (u, g') →
          ∃ b b', HoonMap.get g.blocks o = some b ∧ f b = some b' ∧
            g' = { g with blocks := HoonMap.put g.blocks o b' } := fun {o f g g' u} e => by
        unfold jabBlock at e
        obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.mp e
        cases e; exact ⟨b, b', hb, hb', rfl⟩
      obtain ⟨xt, _, et, ft, rfl⟩ := jab eC
      obtain ⟨x0, _, e0, f0', rfl⟩ := jab eD
      obtain ⟨x1, _, e1, f1', rfl⟩ := jab eE
      refine ⟨oB.trans oA, dB.trans dA, Nat.le_trans rA rB, fun k k0 k1 kt => ?_, fun y => ?_, ?_⟩
      · have kt' := kt b0 t0 h0 f0
        simp only [HoonMap.get_put, if_neg k0, if_neg k1, if_neg kt', bB, bA]
      · rcases cB y with h | h
        · rcases cA y with h' | h'
          · exact Or.inl (h.trans h')
          · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h)
      · simp only [Option.some.injEq] at ft e0 e1 ⊢
        simp only [bB, bA] at et e0 e1 ⊢
        have l0 := lensHop_keep f0'
        have l1 := lensHop_keep f1'
        refine ((HopKeep.put et (fun hn => absurd ⟨b0, t0, h0, f0, rfl⟩ hn) (fun j' e => ?_)).trans
          (HopKeep.put e0 (fun _ => l0.1) l0.2)).trans (HopKeep.put e1 (fun _ => l1.1) l1.2)
        rw [← ft] at e; exact ⟨j', e, rfl⟩
  · cases e

/-- **`+sect`'s frame** (track BF3; with no tag premise, unlike `sect_specS`): the two hops at `bo`,
`bo + 1`, the fork of the branches there, every block below `bo` kept but the two ends and the block the
first hops to, `cond` written only at the keys the branches made.  Track BF4: from the state with the two
hops put, every block keeps its label and its hop's target, and its parameters but at the block the first end
hops to (`HopKeep`). -/
theorem sect_frame {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {g g' : Gen Map} {lz : Lazy S} {yes nuh : Nat} (hd : g.drop = false) (ho : o0 < g.bo)
    (h : sect nex0 nex1 o0 o1 rb cb cw g = some ((lz, yes, nuh), g')) :
    yes = g.bo ∧ nuh = g.bo + 1 ∧ lz = mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [] ∧
      g'.bo = g.bo + 2 ∧ g'.drop = false ∧ g.re ≤ g'.re ∧
      (∀ k, k < g.bo → k ≠ o0 → k ≠ o1 →
        (∀ b t, HoonMap.get g.blocks o0 = some b → b.fin = Termin.hop t → k ≠ t.there) →
        HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧
      (∀ y, HoonMap.get g'.cond y = HoonMap.get g.cond y ∨ (HoonMap.get (difM g.cond cw) y).isSome = true ∨
        (HoonMap.get (difM cw cb) y).isSome = true) ∧
      HopKeep (fun k => ∃ b t, HoonMap.get g.blocks o0 = some b ∧ b.fin = Termin.hop t ∧ k = t.there)
        (HoonMap.put (HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop nex0.th⟩) (g.bo + 1)
          ⟨[], [], Termin.hop nex1.th⟩) g'.blocks := by
  unfold sect at h
  split at h
  · cases h
  · rename_i rid rest
    obtain ⟨o0b, g1, h1, h⟩ := bind_some h
    obtain ⟨o1b, g2, h2, h⟩ := bind_some h
    obtain ⟨_, g3, h3, h⟩ := bind_some h
    obtain ⟨_, g4, h4, h⟩ := bind_some h
    obtain ⟨g5, g5', h5, h⟩ := bind_some h
    simp only [get, Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    rw [emit_apply] at h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    rw [setTag_apply] at h3 h4
    simp only [Option.some.injEq, Prod.mk.injEq] at h3 h4
    obtain ⟨_, rfl⟩ := h3
    obtain ⟨_, rfl⟩ := h4
    dsimp only at h
    simp only [Gen.tagged, Gen.emitted, hd, Bool.false_eq_true, if_false] at h
    obtain ⟨_, g6, h6, h⟩ := bind_some h
    obtain ⟨oT, dT, rT, kT, cT, hT⟩ := sectThread_frame h6
    simp only at oT dT rT kT cT hT
    split at h
    · cases h
    split at h
    · cases h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    have n0 : o0 ≠ g.bo := by omega
    have n1 : o0 ≠ g.bo + 1 := by omega
    refine ⟨rfl, rfl, rfl, by rw [oT], by simp [dT, hd], rT, fun k hk k0 k1 kt => ?_, cT,
      hT.mono fun k ⟨b, t, hb, hf, hk⟩ => ⟨b, t, by simpa [HoonMap.get_put, n0, n1] using hb, hf, hk⟩⟩
    have m0 : k ≠ g.bo := by omega
    have m1 : k ≠ g.bo + 1 := by omega
    rw [kT k k0 k1 (fun b t hb hf => kt b t (by simpa [HoonMap.get_put, n0, n1] using hb) hf)]
    simp [HoonMap.get_put, m0, m1]

/-! ## The tail keeps the fork's blocks -/

/-- **The tail of a fork run keeps the labels `X`** (track BF2): from the state `gF` after `+fork` to
the final state `g1`, the blocks at `X` are kept, `bo` grows, `cond` grows by fresh keys only
(`CondFresh`), and no entry of the result `laz` is at a label of `X`. -/
structure TailKeep (gF g1 : Gen Map) (laz : Lazy S) (X : Nat → Prop) : Prop where
  blk : ∀ k, X k → HoonMap.get g1.blocks k = HoonMap.get gF.blocks k
  bo : gF.bo ≤ g1.bo
  cnd : CondFresh gF g1
  ent : ∀ e ∈ entries laz, ¬ X e.1

/-- The four fork blocks of `forkL_park` from `bo`: `o`, its old body `o2`, the join `barg`, the `brz`
block `o1`. -/
def ForkLabs (o bo : Nat) (k : Nat) : Prop := k = o ∨ k = bo + 5 ∨ k = bo + 6 ∨ k = bo + 7

/-- **`ForkLay` from the run** (track BF2): `+fork` at the parked goal from `g0` with the test's register
`g0.re` taken (`forkL_park`), then a tail that keeps the fork's four blocks (`TailKeep`), give the
fork's layout in the final state at the labels `forkL_park` names, and the kids' lazies. -/
theorem forkLay_of_tail {u : Sure S} {o : Nat} {th : Jmp} {g0 gF g1 : Gen Map} {x0 x1 : NextL S}
    {laz : Lazy S} (G : PremG (Map := Map) (mk Sure.bunt [] [(o, ofSure u)]) th g0)
    (h : forkL ⟨mk Sure.bunt [] [(o, ofSure u)], th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF))
    (T : TailKeep gF g1 laz (ForkLabs o g0.bo)) :
    ∃ (n0 n1 : Need) (p : Nat) (B : List Pole) (fin : Termin),
      ForkLay g0 g1 laz o u g0.re (g0.bo + 7) (g0.bo + 3) (g0.bo + 4) (g0.bo + 6) (g0.bo + 5) p n0 n1 B fin ∧
      x0 = ⟨mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g0.bo + 3, ofSure ⟨n0, u.lok⟩)], jmp0 g0.bo⟩ ∧
      x1 = ⟨mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g0.bo + 4, ofSure ⟨n1, u.lok⟩)], jmp0 (g0.bo + 1)⟩ := by
  have he : (o, ofSure u) ∈ entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) := by
    rw [entries_park]; exact List.mem_singleton_self _
  have ho : o < g0.bo := (G.goal.lab _ he).2.1
  obtain ⟨n0, n1, b, tag, p, -, ex0, ex1, cp0, cp1, -, -, -, kr, hp, eF, boF, -, -, hb, hbp, -, -, cF, -, -, -, -,
    -, -, b5, b6, b7, bo, -⟩ := forkL_park h G.drop (by exact ho)
  simp only at kr hp boF hb b5 b6 b7 bo
  refine ⟨n0, n1, p, b.body, b.fin, ?_, ex0, ex1⟩
  have hb' : HoonMap.get g0.blocks o = some ⟨[], b.body, b.fin⟩ := by
    rw [hb]; rcases b with ⟨par, body, fin⟩; simp only at hbp; subst hbp; rfl
  have lab : ∀ k, ForkLabs o g0.bo k → HoonMap.get g1.blocks k = HoonMap.get gF.blocks k := T.blk
  have eregs := (G.goal.eregs _ he)
  simp only [ofSure] at eregs
  have cnd1 : ∀ k, k < gF.re → HoonMap.get g1.cond k = HoonMap.get gF.cond k := fun k hk => by
    rcases T.cnd.2 k with e | e
    · exact e
    · omega
  refine { old := hb', blk := ?_, brz := ?_, join := ?_, body := ?_, fresh := ?_, nent := ?_, prx := ?_,
           ureg := ?_, udist := eregs.1, cp0 := cp0, cp1 := cp1, kreg := ?_ }
  · rw [lab o (Or.inl rfl), bo]
  · rw [lab _ (Or.inr (Or.inr (Or.inr rfl))), b7]
  · rw [lab _ (Or.inr (Or.inr (Or.inl rfl))), b6]
  · rw [lab _ (Or.inr (Or.inl rfl)), b5]
  · intro y hy
    refine ⟨by omega, by have := T.bo; omega, fun hm => ?_⟩
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hm
    exact T.ent e he' (by unfold ForkLabs; omega)
  · intro hm
    obtain ⟨e, he', he1⟩ := List.mem_map.mp hm
    exact T.ent e he' (by unfold ForkLabs; omega)
  · refine ⟨by have := T.cnd.1; omega, tag, ?_⟩
    rw [cnd1 p (by omega), cF, HoonMap.get_put, if_pos rfl]
  · intro y hy
    have hy0 := eregs.2 y hy
    refine ⟨hy0, ?_⟩
    rw [cnd1 y (by omega), cF, HoonMap.get_put, if_neg (by omega)]
    exact G.ec _ he y hy
  · intro y hy
    have := kr y hy
    exact ⟨by omega, by have := T.cnd.1; omega⟩

/-! ## The tail's frame from its steps -/

/-- **`LabUniq` of the fork of the two branches after `+past-fork`** (wrapped or not). -/
theorem labUniq_pastSix {cod : Bell → Option Bool} {p : Nomm} {y n : Nat} {l0 l1 lw : Lazy S}
    (h : pastFork cod (mk Sure.bunt [((y, l0), (n, l1))] []) p = some lw) (h0 : Raw.LabUniq l0)
    (h1 : Raw.LabUniq l1) : Raw.LabUniq lw := by
  have k0 : ∀ e ∈ entries l0, (e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup :=
    fun e he => h0 e (List.mem_cons_of_mem _ he)
  have k1 : ∀ e ∈ entries l1, (e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup :=
    fun e he => h1 e (List.mem_cons_of_mem _ he)
  have r0 := h0 (0, l0) List.mem_cons_self
  have r1 := h1 (0, l1) List.mem_cons_self
  unfold pastFork at h
  split at h
  · cases h
  · cases h
    intro e he
    simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_cons,
      List.mem_append] at he
    rcases he with rfl | (rfl | he) | (rfl | he)
    · simp
    · exact r0
    · exact k0 e he
    · exact r1
    · exact k1 e he
  · cases h
    intro e he
    simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_cons,
      List.mem_append, List.map_cons, List.map_nil, fork_mk, bond_mk] at he
    rcases he with rfl | (rfl | rfl | he) | (rfl | rfl | he)
    · simp
    · simp
    · exact r0
    · exact k0 e he
    · simp
    · exact r1
    · exact k1 e he

/-- **The tail keeps the fork's blocks, from its steps' frames** (track BF2; track BF3: no tag premise):
after `+fork` (state `gF`, labels `X` below its `bo`, no entry of the kids' lazies at `X`), the no branch's
and the yes branch's runs (their `FrameG`), `+sect` (`sect_frame`: it writes below `bo` only the two ends
and the block the first hops to, which `X` avoids, and `cond` only at keys the branches made), `+past-fork`,
the `%brn` block, `+lazy-shut` (a `+kern` writes only at its block and the lazy's entries), the test's run
at `%next [this rc]` (its `FrameG`; the goal has no entry), and `+copy` (`LabUniq` of both lazies: it writes
only at its block and their entries) keep the blocks at `X`.  Track BF2 asked the branches' `TagCS` (then
`+sect` threads nothing, `sect_specS`); at a fork run a branch that is a call adds a `cond` key off the
branches' region (its `+kern` proxies the kid's block), and `+sect` threads it
(`checks/Glue/SixForkTest.lean`: 1,032 of 5,160 fork runs).  Track BF4: the test's `FrameG` and `LabUniq` are
asked under its `PremG` (`Hc`), which this lemma gives: the state at the test's start is clear above `bo`, hops
up only below it (the branches grow as `GrowR`, `+sect` keeps the hops' targets, `HopKeep`, the `+kern` of
`+lazy-shut` puts ops in front of lazy blocks `[[] B fin]`), its `cond` below `re`, and the test's register
`rc` allocated with no `cond` entry. -/
theorem tailKeep_of {cod : Bell → Option Bool} {p : Nomm} {region : List Nat} {X : Nat → Prop}
    {x0 x1 nex1 nex0 nexC nex : NextL S} {lz lw lz3 : Lazy S} {yes nuh rc : Nat}
    {gF gR gQ gS gK gC g1 : Gen Map} {Qb Qa : Wit}
    (hX : ∀ k, X k → k < gF.bo) (hX0 : ∀ e ∈ entries x0.laz, ¬ X e.1) (hX1 : ∀ e ∈ entries x1.laz, ¬ X e.1)
    (hO : x0.th.there < gF.bo) (hO0 : x0.th.there ∉ (entries x0.laz).map Prod.fst)
    (hO1 : x0.th.there ∉ (entries x1.laz).map Prod.fst)
    (hXt : ∀ k, X k → k ≠ x0.th.there ∧ k ≠ x1.th.there ∧
      ∀ b t, HoonMap.get gF.blocks x0.th.there = some b → b.fin = Termin.hop t → k ≠ t.there)
    (hl0 : ∀ e ∈ entries x0.laz, e.1 < gF.bo) (hl1 : ∀ e ∈ entries x1.laz, e.1 < gF.bo)
    (h01 : ∀ e ∈ entries x1.laz, e.1 ∉ (entries x0.laz).map Prod.fst)
    (hEt : ∀ b t, HoonMap.get gF.blocks x0.th.there = some b → b.fin = Termin.hop t →
      ∀ e ∈ entries x0.laz ++ entries x1.laz, e.1 ≠ t.there)
    (dF : gF.drop = false) (cbF : CondBelow gF) (uF : UpBelow gF) (clF : Clear gF)
    (hrc : rc < gF.re) (hrc0 : HoonMap.get gF.cond rc = Option.none)
    (Rb : FrameG (Map := Map) x1.laz x1.th Qb { gF with id := gF.id + 1 } gR nex1)
    (GRb : GrowR { gF with id := gF.id + 1 } gR)
    (Ra : FrameG (Map := Map) x0.laz x0.th Qa gR gQ nex0) (GRa : GrowR gR gQ)
    (lu0 : Raw.LabUniq nex0.laz) (lu1 : Raw.LabUniq nex1.laz)
    (hS : sect nex0 nex1 x0.th.there x1.th.there (gF.id :: region) gF.cond gR.cond gQ = some ((lz, yes, nuh), gS))
    (hw : pastFork cod lz p = some lw)
    (hK : lazyShut gS.bo lw (gS.emitted ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) = some (lz3, gK))
    (Hc : PremG (Map := Map) (ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (jmp0 gS.bo) gK →
      ∃ Qc : Wit, FrameG (Map := Map) (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 gS.bo) Qc gK gC nexC ∧
        Raw.LabUniq nexC.laz)
    (hc : copyL nexC lz3 gC = some (nex, g1)) :
    TailKeep gF g1 nex.laz X := by
  have dR : gR.drop = false := Rb.drop.trans dF
  have dQ : gQ.drop = false := Ra.drop.trans dR
  have bFR : gF.bo ≤ gR.bo := Rb.bo
  have bRQ : gR.bo ≤ gQ.bo := Ra.bo
  have kO : HoonMap.get gQ.blocks x0.th.there = HoonMap.get gF.blocks x0.th.there := by
    rw [Ra.keep _ (by omega) hO0, Rb.keep _ (by simp only; omega) hO1]
  obtain ⟨rfl, rfl, rfl, boS, dS, rS, kSect, cSect, hkS⟩ := sect_frame dQ (by omega) hS
  -- the state at `+sect`'s end: up below `bo`, clear above (track BF4)
  have uQ : UpBelow gQ := GRa.up (GRb.up uF)
  have clQ : Clear gQ := (Clear.growR (by exact clF) GRb).growR GRa
  have G1 : GrowU gQ (gQ.emitted ⟨[], [], Termin.hop nex0.th⟩) := growU_emit (fun j hj => by
    simp only [finJumps, List.mem_singleton] at hj; subst hj; exact ⟨Ra.lo, Ra.hi⟩) uQ
  have G2 : GrowU gQ ((gQ.emitted ⟨[], [], Termin.hop nex0.th⟩).emitted ⟨[], [], Termin.hop nex1.th⟩) :=
    G1.trans (growU_emit (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj
      exact ⟨Rb.lo, by have := Rb.hi; simp only [Gen.emitted]; omega⟩) (G1.up uQ))
  have e2 : ((gQ.emitted ⟨[], [], Termin.hop nex0.th⟩).emitted ⟨[], [], Termin.hop nex1.th⟩).blocks =
      HoonMap.put (HoonMap.put gQ.blocks gQ.bo ⟨[], [], Termin.hop nex0.th⟩) (gQ.bo + 1)
        ⟨[], [], Termin.hop nex1.th⟩ := by simp [Gen.emitted, dQ]
  have hkS' := hkS
  rw [← e2] at hkS'
  have uS : UpBelow gS := hkS'.up (by simp only [Gen.emitted]; omega) (G2.up uQ)
  have clS : Clear gS := hkS'.clear (by simp only [Gen.emitted]; omega) (clQ.growU G2)
  -- the threading's join is below `gF.bo`, so off the lazy blocks of the branches' results
  have tgtF : ∀ b t, HoonMap.get gF.blocks x0.th.there = some b → b.fin = Termin.hop t → t.there < gF.bo :=
    fun b t hb hf => by
      by_cases h : x0.th.there < t.there
      · exact uF _ _ ⟨b, t, hb, hf, rfl, h⟩
      · omega
  have par0 : ∀ k B fin, HoonMap.get gQ.blocks k = some ⟨[], B, fin⟩ → k < gQ.bo →
      (∀ b t, HoonMap.get gF.blocks x0.th.there = some b → b.fin = Termin.hop t → k ≠ t.there) →
      ∃ B' fin', HoonMap.get gS.blocks k = some ⟨[], B', fin'⟩ := fun k B fin hb hk kt => by
    have hb2 : HoonMap.get (HoonMap.put (HoonMap.put gQ.blocks gQ.bo ⟨[], [], Termin.hop nex0.th⟩) (gQ.bo + 1)
        ⟨[], [], Termin.hop nex1.th⟩) k = some ⟨[], B, fin⟩ := by
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), hb]
    have ex := (hkS k).1
    rw [hb2] at ex
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ex
    obtain ⟨b, e, pp, -⟩ := (hkS k).2 b' hb'
    rw [hb2] at e; cases e
    refine ⟨b'.body, b'.fin, ?_⟩
    rw [hb']
    have : b'.par = [] := pp (fun ⟨b, t, hb, hf, hk⟩ => kt b t (by rw [← kO]; exact hb) hf hk)
    rcases b' with ⟨par, body, fin⟩
    simp only at this; subst this; rfl
  have emS : ∀ (k : Nat) (B : Blob), (k = gQ.bo ∧ B = ⟨[], [], Termin.hop nex0.th⟩) ∨
      (k = gQ.bo + 1 ∧ B = ⟨[], [], Termin.hop nex1.th⟩) →
      ∃ B' fin', HoonMap.get gS.blocks k = some ⟨[], B', fin'⟩ := fun k B hk => by
    have hb2 : HoonMap.get (HoonMap.put (HoonMap.put gQ.blocks gQ.bo ⟨[], [], Termin.hop nex0.th⟩) (gQ.bo + 1)
        ⟨[], [], Termin.hop nex1.th⟩) k = some B := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
      · rw [HoonMap.get_put, if_pos rfl]
    have ex := (hkS k).1
    rw [hb2] at ex
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ex
    obtain ⟨b, e, pp, -⟩ := (hkS k).2 b' hb'
    rw [hb2] at e; cases e
    refine ⟨b'.body, b'.fin, ?_⟩
    rw [hb']
    have : b'.par = B.par := pp (fun ⟨b, t, hb, hf, hk'⟩ => by
      have := tgtF b t (by rw [← kO]; exact hb) hf
      rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
    have hB : B.par = [] := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    rcases b' with ⟨par, body, fin⟩
    simp only at this; rw [hB] at this; subst this; rfl
  -- `cond` from `gF` to `+sect`'s state: the threaded keys are keys the branches made
  have cFR : CondFresh gF gR := (condFresh_of_eq (by simp) rfl).trans Rb.cfr
  have cFQ : CondFresh gF gQ := cFR.trans Ra.cfr
  have dif : ∀ {a b : Map (Nat × List Nat)} {k : Nat}, (HoonMap.get (difM a b) k).isSome = true →
      (HoonMap.get a k).isSome = true ∧ HoonMap.get b k = Option.none := fun {a b k} h => by
    rw [difM, get_foldl_del] at h
    split at h
    · simp at h
    · rename_i hk
      refine ⟨h, ?_⟩
      cases e : HoonMap.get b k with
      | none => rfl
      | some v => exact absurd ((HoonMapKeys.mem_keys b k).mpr (by rw [e]; rfl)) hk
  have cFS : CondFresh gF gS := ⟨Nat.le_trans cFQ.1 rS, fun k => by
    rcases cSect k with h | h | h
    · rcases cFQ.2 k with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨h'.1, by omega⟩
    · obtain ⟨hq, hr⟩ := dif h
      rcases Ra.cfr.2 k with h' | h'
      · rw [h', hr] at hq; cases hq
      · have := cFR.1; exact Or.inr ⟨by omega, by omega⟩
    · obtain ⟨hq, hr⟩ := dif h
      rcases cFR.2 k with h' | h'
      · rw [h', hr] at hq; cases hq
      · have := Ra.cfr.1; exact Or.inr ⟨h'.1, by omega⟩⟩
  -- the entries of the branches' results are off `X`
  have e1 : ∀ e ∈ entries nex1.laz, ¬ X e.1 := fun e he hx => by
    rcases (Rb.labs e he).1 with h | h
    · obtain ⟨e', he', hl⟩ := List.mem_map.mp h
      exact hX1 e' he' (hl ▸ hx)
    · have := hX _ hx; simp only at h; omega
  have e0 : ∀ e ∈ entries nex0.laz, ¬ X e.1 := fun e he hx => by
    rcases (Ra.labs e he).1 with h | h
    · obtain ⟨e', he', hl⟩ := List.mem_map.mp h
      exact hX0 e' he' (hl ▸ hx)
    · have := hX _ hx; omega
  have eS : ∀ e ∈ entries (mk (Sure.bunt : Sure S) [((gQ.bo, nex0.laz), (gQ.bo + 1, nex1.laz))] []), ¬ X e.1 :=
    fun e he hx => by
      have := hX _ hx
      simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_cons,
        List.mem_append] at he
      rcases he with (rfl | he) | (rfl | he)
      · simp only at this; omega
      · exact e0 e he hx
      · simp only at this; omega
      · exact e1 e he hx
  have eW : ∀ e ∈ entries lw, ¬ X e.1 := Raw.pastFork_lab (Q := fun l => ¬ X l) hw eS
  -- the blocks at `X` up to `+sect`'s state
  have kQ : ∀ k, X k → HoonMap.get gQ.blocks k = HoonMap.get gF.blocks k := fun k hk => by
    have := hX k hk
    rw [Ra.keep k (by omega) (fun hm => by
      obtain ⟨e', he', hl⟩ := List.mem_map.mp hm; exact hX0 e' he' (hl ▸ hk)),
      Rb.keep k (by simp only; omega) (fun hm => by
      obtain ⟨e', he', hl⟩ := List.mem_map.mp hm; exact hX1 e' he' (hl ▸ hk))]
  have kS : ∀ k, X k → HoonMap.get gS.blocks k = HoonMap.get gF.blocks k := fun k hk => by
    have := hX k hk
    obtain ⟨k0, k1, kt⟩ := hXt k hk
    rw [kSect k (by omega) k0 k1 (fun b t hb hf => kt b t (by rw [← kO]; exact hb) hf), kQ k hk]
  -- the lazy blocks of `+past-fork`'s result are below `gS.bo`, `[[] B fin]` at `gS`
  have shS : ∀ e ∈ entries (mk (Sure.bunt : Sure S) [((gQ.bo, nex0.laz), (gQ.bo + 1, nex1.laz))] []),
      e.1 < gS.bo ∧ ∃ B fin, HoonMap.get gS.blocks e.1 = some ⟨[], B, fin⟩ := fun e he => by
    simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_cons,
      List.mem_append] at he
    rcases he with (rfl | he) | (rfl | he)
    · exact ⟨by simp only; omega, emS _ _ (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨hl, B, th', hb⟩ := Ra.labs e he
      have hk : e.1 < gQ.bo := by
        rcases hl with h | h
        · obtain ⟨e', he', h'⟩ := List.mem_map.mp h; have := hl0 e' he'; omega
        · omega
      refine ⟨by omega, par0 e.1 B _ hb hk (fun b t hb' hf => ?_)⟩
      rcases hl with h | h
      · obtain ⟨e', he', h'⟩ := List.mem_map.mp h
        rw [← h']; exact hEt b t hb' hf e' (List.mem_append_left _ he')
      · have := tgtF b t hb' hf; omega
    · exact ⟨by simp only; omega, emS _ _ (Or.inr ⟨rfl, rfl⟩)⟩
    · obtain ⟨hl, B, th', hb⟩ := Rb.labs e he
      have hk : e.1 < gR.bo ∧ e.1 ∉ (entries x0.laz).map Prod.fst := by
        rcases hl with h | h
        · obtain ⟨e', he', h'⟩ := List.mem_map.mp h
          have := hl1 e' he'
          exact ⟨by omega, h' ▸ h01 e' he'⟩
        · refine ⟨h.2, fun hm => ?_⟩
          obtain ⟨e', he', h'⟩ := List.mem_map.mp hm
          have := hl0 e' he'; simp only at h; omega
      rw [← Ra.keep _ hk.1 hk.2] at hb
      refine ⟨by omega, par0 e.1 B _ hb (by omega) (fun b t hb' hf => ?_)⟩
      rcases hl with h | h
      · obtain ⟨e', he', h'⟩ := List.mem_map.mp h
        rw [← h']; exact hEt b t hb' hf e' (List.mem_append_right _ he')
      · have := tgtF b t hb' hf; simp only at h; omega
  have shW := Raw.pastFork_lab (Q := fun l => l < gS.bo ∧ ∃ B fin, HoonMap.get gS.blocks l = some ⟨[], B, fin⟩)
    hw shS
  -- `+lazy-shut`
  have cbS : CondBelow gS := cFS.below cbF
  have dE : (gS.emitted ⟨[], [], Termin.brn rc (jmp0 gQ.bo) (jmp0 (gQ.bo + 1))⟩).drop = false := by
    simp [Gen.emitted, dS]
  have GE : GrowU gS (gS.emitted ⟨[], [], Termin.brn rc (jmp0 gQ.bo) (jmp0 (gQ.bo + 1))⟩) :=
    growU_emit (fun j hj => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp only [jmp0] <;> omega) uS
  have uE := GE.up uS
  have clE := clS.growU GE
  obtain ⟨kK, boK, cfK, e3, dK, lu3, uK, clK⟩ : (∀ k, X k → HoonMap.get gK.blocks k = HoonMap.get gF.blocks k) ∧
      gK.bo = gS.bo + 1 ∧ CondFresh gS gK ∧ (∀ e ∈ entries lz3, ¬ X e.1) ∧ gK.drop = false ∧
      Raw.LabUniq lz3 ∧ UpBelow gK ∧ Clear gK := by
    unfold lazyShut at hK
    split at hK
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hK
      obtain ⟨rfl, rfl⟩ := hK
      refine ⟨fun k hk => ?_, by simp [Gen.emitted, dS], condFresh_of_eq (by simp [Gen.emitted, dS])
        (by simp [Gen.emitted, dS]), eW, dE, labUniq_pastSix hw lu0 lu1, uE, clE⟩
      have := hX k hk
      rw [get_emitted_ne (by omega), kS k hk]
    · obtain ⟨r, gK', hk2, hK⟩ := bind_some hK
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hK
      obtain ⟨rfl, rfl⟩ := hK
      obtain ⟨-, W⟩ := kern_specL hk2 dE (fun k hk => by
        simp only [Gen.emitted, dS, Bool.false_eq_true, if_false] at hk ⊢; exact cbS k hk)
      have GK := W.growU (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨[], _, emitted_get gS _ dS⟩
        · obtain ⟨hl, B, fin, hb⟩ := shW e he
          exact ⟨B, fin, by rw [get_emitted_ne (by omega)]; exact hb⟩)
      refine ⟨fun k hk => ?_, by rw [W.bo]; simp [Gen.emitted, dS], ?_, (fun e he => by
        rw [entries_ofSure] at he; cases he), (by rw [W.drop]; simp [Gen.emitted, dS]), Raw.labUniq_ofSure _,
        GK.up uE, Clear.growU (by exact clE) GK⟩
      · have := hX k hk
        rw [W.other k (fun hm => by
          obtain ⟨e', he', hl⟩ := List.mem_map.mp hm
          rcases List.mem_cons.mp he' with rfl | he'
          · simp only at hl; omega
          · exact eW e' he' (hl ▸ hk)), get_emitted_ne (by omega), kS k hk]
      · exact (condFresh_of_eq (by simp [Gen.emitted, dS]) (by simp [Gen.emitted, dS])).trans
          ((condFresh_of_eq (by simp) rfl).trans W.cnd.1)
  -- the test, at its `PremG`
  have cFK : CondFresh gF gK := cFS.trans cfK
  obtain ⟨Qc, Rc, luc⟩ := Hc (premG_ofSure (by omega) (by omega) (by omega) trivial
    (fun r hr => by
      simp only [NMem] at hr; subst hr
      exact ⟨by have := cFK.1; omega, by rw [cFK.get_lt hrc]; exact hrc0⟩) trivial dK uK clK (cFK.below cbF))
  have bKC : gK.bo ≤ gC.bo := Rc.bo
  have kC : ∀ k, X k → HoonMap.get gC.blocks k = HoonMap.get gF.blocks k := fun k hk => by
    have := hX k hk
    rw [Rc.keep k (by omega) (by simp [entries_ofSure]), kK k hk]
  have eC : ∀ e ∈ entries nexC.laz, ¬ X e.1 := fun e he hx => by
    have := hX _ hx
    rcases (Rc.labs e he).1 with h | h
    · simp [entries_ofSure] at h
    · omega
  have dC : gC.drop = false := Rc.drop.trans dK
  -- `+copy`
  obtain ⟨hth, hcp⟩ := copyL_apart hc
  obtain ⟨P, PP, hP, -⟩ := copyLazyL_okL _ _ _ _ _ _ hcp (by simp [Gen.emitted, dC]) luc lu3
  refine ⟨fun k hk => ?_, ?_, ?_, copyLazyL_lab (Q := fun l => ¬ X l) _ _ _ _ _ _ hcp eC e3⟩
  · have := hX k hk
    rw [PP.same (hP k (fun hm => by
      obtain ⟨e', he', hl⟩ := List.mem_map.mp hm
      simp only [List.mem_append, List.mem_cons] at he'
      rcases he' with (rfl | he') | (rfl | he')
      · simp only at hl; omega
      · exact eC e' he' (hl ▸ hk)
      · simp only at hl; omega
      · exact e3 e' he' (hl ▸ hk))), get_emitted_ne (by omega), kC k hk]
  · rw [PP.bo]; simp [Gen.emitted, dC]; omega
  · exact cFS.trans (cfK.trans (Rc.cfr.trans ((condFresh_of_eq (by simp [Gen.emitted, dC]) (by simp [Gen.emitted, dC])).trans
      (condFresh_of_eq PP.re PP.cond))))

/-! ## The `%6` head at the parked goal where it forks -/

/-- At a goal whose first step is `+fork` (`ForkStep`), the `%6` under `%next` is its forking arm. -/
theorem runLC_six_fork (env : CallEnv) (sup : Option Nomm) (c a b : Nomm) {L : Lazy S} {th : Jmp}
    {region : List Nat} (hF : ForkStep L a b) :
    (runLC env sup (Nomm.n6 c a b) (CGoalL.next L th) region : CM Map (NextL S)) =
      sixNextForkC env.cod (runLC env sup c) (runLC env sup a) (runLC env sup b) c L th region := by
  obtain ⟨hl, hne, hk⟩ := hF
  simp only [runLC, sixNextLC, hl, hne, hk, Bool.not_false, ↓reduceIte, Bool.false_eq_true]

/-- **The `%6` head forking at the parked goal, but its entry's front and the fork's layout** (NAMED
PREMISE, kind C, NOT PROVED; tracks BF1, BF2): `[6 c a b]` at the parked goal `[bunt ~ [o ofSure u]]`
whose first step is `+fork` (`ForkStep`) meets `RunOKGen`'s frame, `nec`, `sem` and `semB`, grows as
`GrowFrom` from a base below `o`, meets `ResG` and the tag clauses; and, at the run's own `+fork` (from
`g0` with the test's register `g0.re` taken, `forkL_park`), the tail keeps the fork's four blocks
(`TailKeep` at `ForkLabs`), and at the kids' halves `n0`, `n1` the witness's registers are apart from
them and the kids' fronts hold (`KidFronts` at the labels `forkL_park` names).  The fork's layout
(`ForkLay`) is the theorem `forkLay_of_tail`, the front at `o` `frontRG_fork`: `runG7_sixFork` gives
`RunG7`.  Track BF2: `ForkLay` (BF1's clause, EXECUTED) replaced by `TailKeep`.  Track BF3: `TailKeep` EXECUTED at all
5,160 fork runs of B26's sites per env (`checks/Glue/SixForkTest.lean`); a proof from the run (`tailKeep_of`) needs
the branches in `Comp.KidG7` at the kids (SixHead's `Ha` / `Hb` do not apply there: the kids carry the parked
block's tag) and the test in `NextGC0` at `%next [this rc]`. -/
def SixForkRest (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (c a b : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S}
    {u : Sure S} {o : Nat}, PremG (Map := Map) L th g0 → L = mk Sure.bunt [] [(o, ofSure u)] → ForkStep L a b →
    (∀ e ∈ entries L, TagOK region g0 e.1) →
    runLC env sup (Nomm.n6 c a b) (CGoalL.next L th) region g0 = some (nex, g1) →
    ∃ Q : Wit,
      FrameG (Map := Map) L th Q g0 g1 nex ∧
      (∀ s, P s → ¬ FitsS nex.laz.sure s → NecC lib f (CGoal.next L.sure th) s) ∧
      SemG lib N P f L th Q g0 g1 nex ∧ SemGW lib N P f L th Q g0 g1 nex ∧
      GrowFrom (fun _ => True) ((entries L).map Prod.fst) g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      TagCS region g0 g1 ∧ (∀ e ∈ entries nex.laz, TagOK region g1 e.1) ∧
      ∀ (x0 x1 : NextL S) (gF : Gen Map),
        forkL ⟨L, th⟩ g0.re { g0 with re := g0.re + 1 } = some ((x0, x1), gF) →
        TailKeep gF g1 nex.laz (ForkLabs o g0.bo) ∧
        ∀ n0 n1 : Need,
          x0.laz = mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g0.bo + 3, ofSure ⟨n0, u.lok⟩)] →
          x1.laz = mk ⟨Need.none, (Sure.bunt : Sure S).lok⟩ [] [(g0.bo + 4, ofSure ⟨n1, u.lok⟩)] →
          (∀ s v d w y, Q s v d w → NMem d y → ¬ NMem n0 y ∧ ¬ NMem n1 y) ∧
          KidFronts Q Need.none (GoalReg L) g0 g1 nex u g0.re (g0.bo + 3) (g0.bo + 4) (g0.bo + 6) n0 n1

/-- **`Glue.SixForkPark`'s body from `SixForkRest`**: the `%6` head at the parked goal where it forks
is in `RunG7 (fun _ => True)`; its front at the parked label is `RepointG` (`ForkLay.repoint`) with
`FrontRG` (`frontRG_fork`), the layout read off the run (`forkLay_of_tail`). -/
theorem runG7_sixFork {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {c a b : Nomm}
    (H : SixForkRest (S := S) (Map := Map) lib N env P f c a b) {sup : Option Nomm} :
    RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure u)]) ∧ ForkStep L a b)
      lib N P f (runLC env sup (Nomm.n6 c a b)) := by
  intro _ _ _ _ _ _ G hE hT hr
  obtain ⟨⟨u, o, hL⟩, hF⟩ := hE
  subst hL
  obtain ⟨Q, Fr, nec, sem, semB, Gf, Res, T, Et, K⟩ := H G rfl hF hT hr
  rw [runLC_six_fork env sup c a b hF] at hr
  obtain ⟨x0, x1, -, -, -, -, -, -, -, -, gF, -, -, -, -, -, e1, -⟩ := sixNextForkC_apart hr
  obtain ⟨TK, KF⟩ := K x0 x1 gF e1
  obtain ⟨n0, n1, p, B, fin, Ly, ex0, ex1⟩ := forkLay_of_tail G e1 TK
  obtain ⟨hQd, KF⟩ := KF n0 n1 (by rw [ex0]) (by rw [ex1])
  refine ⟨Q, { toFrameG := Fr, nec := nec, front := ?_, sem := sem, semB := semB }, Gf,
    fun _ _ _ => trivial, Res, T, Et⟩
  intro a' ha'
  rw [entries_park] at ha'
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha'
  subst ha'
  right
  refine ⟨Ly.repoint, ?_⟩
  rw [suresAt_park]
  exact frontRG_fork Ly Fr.re (fun s v d w y hq hy => ⟨(Fr.dreg s v d w y hq hy).2, hQd s v d w y hq hy⟩)
    (fun y hy => by simp [gsE, NMem] at hy) KF

#check @forkL_park
#check @sixNextForkC_apart
#check @TailKeep
#check @ForkLabs
#check @forkLay_of_tail
#check @labUniq_pastSix
#check @sectStep_frame
#check @foldlM_sectStep_frame
#check @sectThread_frame
#check @sect_frame
#check @tailKeep_of
#check @runLC_six_fork
#check @SixForkRest
#check @runG7_sixFork

end Comp
end SkaModel
end Formalization
