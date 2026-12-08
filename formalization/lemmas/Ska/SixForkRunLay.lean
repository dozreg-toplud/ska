import lemmas.Ska.SixForkRun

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
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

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
      ∀ k, k < g.bo → k ≠ o → HoonMap.get gF.blocks k = HoonMap.get g.blocks k := by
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
    have q : ∀ j, k' ≠ g.bo + j := fun j => by omega
    simp only [Gen.emitted, HoonMap.get_put, Nat.add_assoc, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte]
    simp [q0, q, hko]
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
`RunG7`.  Track BF2: `ForkLay` (BF1's clause, EXECUTED) replaced by `TailKeep`. -/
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
#check @runLC_six_fork
#check @SixForkRest
#check @runG7_sixFork

end Comp
end SkaModel
end Formalization
