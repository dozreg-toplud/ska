import proofs.Sound.Run.SoftKeeps
import proofs.Total.SoftStepCases
import proofs.Sound.Optimizer.CelEmit
import proofs.Total.ConvReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# One `+soft-emit` of an open call with tries keeps the cell guard ((CEL))

The steps of `proofs/Sound/Optimizer/CelEmit.lean` put together along the text of `+soft-emit` behind `+soft-cons`
(`softEmitRest` of `RunSoftEmitStatic.lean`), for the three kinds and both paths (the flag and the fold of
`+mono-try-call`).

* `softFlag_cel`: `flag`: the tries, the rewrite of the head (its body grows by the ops of the cuts
  and the immediate of the flag) and of `last`.
* `softEmitMean_cel`: the `%mean` branch.
* `softCons_nosplit`: the ops of `+soft-cons` are `%imm` and `%con`.
* **`softEmitRest_cel`**: the rest of `+soft-emit` keeps the state invariant `CSt`.
* **`softStep_tries_cel`**: one `softEmit` of an open call with tries keeps `CelLocal` of the view through `unproxy`,
  at an entry below `bo-gen`.  The hypothesis on the entry is needed: without it the statement fails at the label of a
  new block that takes a register apart.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

variable {mine : Formalization.SkaModel.Rets}

/-- **`flag`**: the tries in front of the head, the flag tested at `last`. -/
theorem softFlag_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) {s : SoftCall} {ops X : List Pole}
    {tries : List (Nat × Nat × Need)} {ht lt : Jmp} {fail : Nat} {g g' : Comp.Gen TM} {f : Nat} {bH bL : Blob}
    (h : softFlag s ops tries ht lt fail g = some (f, g')) (C : CSt u ent g) (hR : R ≤ g.re)
    (hH : HoonMap.get g.blocks s.head = some bH) (hops : ops = bH.body ++ X)
    (hX : SplitsIn (celAfter (fun _ => False) (bH.body.map (renPole u))) (X.map (renPole u)))
    (hL : HoonMap.get g.blocks s.last = some bL)
    (hht : Exposed u g ht.there) (hlt : Exposed u g lt.there) (hf : Exposed u g fail)
    (htr : ∀ t ∈ tries, u t.2.1 < g.re) :
    CSt u ent g' ∧ ∀ t, Exposed u g t → Exposed u g' t := by
  unfold Comp.softFlag at h
  obtain ⟨f0, g1, e1, h⟩ := bindC_some h
  obtain ⟨C1, M1, -, -⟩ := re_cel e1 C
  obtain ⟨fla, g2, e2, h⟩ := bindC_some h
  obtain ⟨C2, M2⟩ := quiet_cel (Quiet.reN _) e2 C1
  have M02 := M1.trans M2
  obtain ⟨x, g3, e3, h⟩ := bindC_some h
  obtain ⟨first, f1⟩ := x
  obtain ⟨C3, M3, E3⟩ := softFlagLoop_cel hu f0 _ _ _ _ _ _ e3 C2 (Nat.le_trans hR M02.re)
    (fun t ht' => Nat.lt_of_lt_of_le (htr t (List.mem_reverse.1 ht')) M02.re) (M02.exp hht)
  have M03 := M02.trans M3
  obtain ⟨u1, g4, e4, h⟩ := bindC_some h
  obtain ⟨C4, X4, -, N4, S4⟩ := emir_cel (pre := bH.body) (drop := []) (ops := X ++ [Pole.imm (A 0) f0]) C3 e4
    (M03.stay _ _ hH) (List.append_nil _).symm
    (by show ops ++ [Pole.imm (A 0) f0] = _; rw [hops, List.append_assoc])
    (fun y hy => absurd hy List.not_mem_nil)
    (by
      rw [List.map_append, splitsIn_append]
      exact ⟨hX, splitsIn_nosplit (fun p hp => by
        have hp' : p ∈ [Pole.imm (A 0) (u f0)] := hp
        rw [List.mem_singleton.1 hp']; rfl)⟩)
    (Or.inr (hopJ E3))
  obtain ⟨u2, g5, e5, h⟩ := bindC_some h
  have h' : some (f1, g5) = some (f, g') := h
  cases h'
  obtain ⟨bL4, hL4⟩ : ∃ bL4, HoonMap.get g4.blocks s.last = some bL4 := by
    by_cases el : s.last = s.head
    · rw [el]; exact ⟨_, S4⟩
    · rw [N4 _ el]; exact ⟨bL, M03.stay _ _ hL⟩
  obtain ⟨C5, X5, -, -, -⟩ := emir_cel (pre := []) (drop := bL4.body) (ops := []) C4 e5 hL4 rfl rfl
    (fun y hy => absurd hy List.not_mem_nil) trivial
    (Or.inr (fun j hj => by
      have hj' : j ∈ [lt, jmp0 fail] := hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact X4 _ (M03.exp hlt)
      · exact X4 _ (M03.exp hf)))
  exact ⟨C5, fun t ht' => X5 t (X4 t (M03.exp ht'))⟩

theorem dropLast_getLast {α : Type} : ∀ (l : List α) (q : α), l.getLast? = some q → l = l.dropLast ++ [q]
  | [], q, h => by cases h
  | [a], q, h => by
    have h' : some a = some q := h
    cases h'; rfl
  | a :: b :: l, q, h => by
    have h' : (b :: l).getLast? = some q := by rw [List.getLast?_cons_cons] at h; exact h
    have ih := dropLast_getLast (b :: l) q h'
    show a :: b :: l = a :: ((b :: l).dropLast ++ [q])
    rw [← ih]

/-- The op in front of the `%hte` test is the `%hte`. -/
theorem isHme_nosplit {u : Nat → Nat} {p : Pole} (h : Pole.isHme p = true) : Glue.splitReg (renPole u p) = none := by
  cases p <;> first | rfl | (simp [Pole.isHme] at h)

/-- **The `%mean` branch of `+soft-emit`** with the flag path of the tries. -/
theorem softEmitMean_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) {s : SoftCall}
    {ops X : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Jmp} {aux : Option Noun}
    {out : Nat} {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g g' : Comp.Gen TM} {bH bL : Blob}
    (h : softEmitMean aux out (fun fail => softFlag s ops tries ht lt fail) wal kon rub g = some ((), g'))
    (C : CSt u ent g) (hR : R ≤ g.re)
    (hH : HoonMap.get g.blocks s.head = some bH) (hops : ops = bH.body ++ X)
    (hX : SplitsIn (celAfter (fun _ => False) (bH.body.map (renPole u))) (X.map (renPole u)))
    (hL : HoonMap.get g.blocks s.last = some bL)
    (hht : Exposed u g ht.there) (hlt : Exposed u g lt.there) (hout : Exposed u g out)
    (htr : ∀ t ∈ tries, u t.2.1 < g.re) (hwal : ∀ j ∈ wal, u j.1 < g.re)
    (hkon : ∀ p ∈ kon, Glue.splitReg (renPole u p) = none) :
    CSt u ent g' := by
  cases aux with
  | none => unfold Comp.softEmitMean at h; cases h
  | some body =>
    unfold Comp.softEmitMean at h
    obtain ⟨fail0, g3, e3, h⟩ := bindC_some h
    obtain ⟨C3, M3, E3, -, -⟩ := emit_cel C e3
      (guardIn_nosplit (fun p hp => by
        have hp' : p ∈ (kon ++ [Pole.htp TraceTag.mean rub body]).map (renPole u) := hp
        rw [List.map_append] at hp'
        rcases List.mem_append.1 hp' with hp' | hp'
        · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp'
          exact hkon p0 hp0
        · rw [List.mem_singleton.1 hp']; rfl))
      (hopJ hout)
    obtain ⟨fail, g4, e4, h⟩ := bindC_some h
    obtain ⟨C4, M4, E4⟩ := softWalksM_cel hu _ _ _ _ _ e4 C3 (Nat.le_trans hR M3.re)
      (fun j hj => Nat.lt_of_lt_of_le (hwal j hj) M3.re) E3
    have M04 := M3.trans M4
    obtain ⟨f, g7, e7, h⟩ := bindC_some h
    have m04 := M04.re
    obtain ⟨C7, X7⟩ := softFlag_cel hu e7 C4 (by omega)
      (M04.stay _ _ hH) hops hX (M04.stay _ _ hL)
      (M04.exp hht) (M04.exp hlt) E4
      (fun t ht' => by have := htr t ht'; omega)
    cases h
    exact C7

/-- **The ops of `+soft-cons` are `%imm` and `%con`**: none takes a register apart. -/
theorem softCons_nosplit (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat),
      softConsM tom ned axe k g = some ((wal, kon, rub), g') →
      ∀ p ∈ kon, ∀ u : Nat → Nat, Glue.splitReg (renPole u p) = none
  | ned, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      cases hnn : needHasNone ned with
      | false =>
        simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hk
        have hk' : some ((([] : List SoftWalk), ([] : List Pole), r'), g) = some ((wal, kon, rub), g') := hk
        cases hk'
        exact fun p hp => absurd hp List.not_mem_nil
      | true =>
        simp only [hnn, ↓reduceIte] at hk
        obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
        have hk' := Option.some.inj hk
        cases hk'
        exact fun p hp => absurd hp List.not_mem_nil
    | none =>
      cases ned with
      | this r =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact fun p hp => absurd hp List.not_mem_nil
      | both r h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact fun p hp => absurd hp List.not_mem_nil
      | lax a b c d =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        simp [crashM] at hk
      | none =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
        cases k with
        | void => simp [crashM] at hk
        | mk c d =>
          have hk' := Option.some.inj hk
          cases hk'
          intro p hp u
          rw [List.mem_singleton.1 hp]; rfl
      | pair h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
        obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
        obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
        have hk' := Option.some.inj hk
        cases hk'
        intro p hp u
        rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_append.1 hp with hp | hp
          · exact softCons_nosplit tom h _ _ g g1 wh oh rh e1 p hp u
          · exact softCons_nosplit tom t _ _ g1 g2 wt ot rt e2 p hp u
        · rw [List.mem_singleton.1 hp]; rfl

theorem callOpR_nosplit (u : Nat → Nat) (b : Bell) (rin : Option Ring) (key : Option Noun) (pes : Option Nat) (v : List Nat)
    (d : Nat) : Glue.splitReg (renPole u (callOpR b rin key pes v d)) = none := by
  unfold callOpR
  cases key with
  | none => cases rin <;> cases pes <;> rfl
  | some k => cases k <;> cases pes <;> rfl

/-- New registers change nothing of the state invariant. -/
theorem CSt.reTo {u : Nat → Nat} {ent : Nat} {g : Comp.Gen TM} (C : CSt u ent g) (n : Nat) :
    CSt u ent { g with re := n } := ⟨C.loc, C.lab, C.tgt, C.drop, C.ent⟩

theorem Mono.reTo {g : Comp.Gen TM} {n : Nat} (h : g.re ≤ n) : Mono g { g with re := n } := ⟨h, fun _ _ hb => hb⟩

/-- **The ops of `+conv` pass the checker** from any set: each `%hed` and `%tal` stands right behind the `%cel` of its
register, and the registers that `%hed` writes are new. -/
theorem conv_splits {u : Nat → Nat} {R : Nat} (hu : ∀ v, R ≤ v → u v = v) :
    ∀ (ret : Rets) (r : Nat) (v : List Nat) (g g' : Comp.Gen TM) (ops : List Pole),
      conv r ret v g = some (ops, g') → R ≤ r → r < g.re → ∀ C : Nat → Prop, SplitsIn C (ops.map (renPole u))
  | Rets.one, r, [], g, g', ops, h, _, _ => by
    have h' : (none : Option (List Pole × Comp.Gen TM)) = some (ops, g') := by rw [← h, Comp.conv]
    cases h'
  | Rets.one, r, x :: v, g, g', ops, h, _, _ => by
    have h' : some ([Pole.mov r x], g) = some (ops, g') := by rw [← h, Comp.conv]; rfl
    cases h'
    exact fun C => ⟨fun s hs => (by cases hs), trivial⟩
  | Rets.pair p q, r, v, g, g', ops, h, hR, hlt => by
    rw [Comp.conv] at h
    obtain ⟨hh, g1, h1, ha⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (hh, g1) := h1
    cases e1
    obtain ⟨tt, g2, h2, hb⟩ := bindC_some ha
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (tt, g2) := h2
    cases e2
    obtain ⟨op, g3, h3, hc⟩ := bindC_some hb
    obtain ⟨oq, g4, h4, hd⟩ := bindC_some hc
    have e : some (Pole.cel r :: Pole.hed r g.re :: Pole.tal r (g.re + 1) :: (op ++ oq), g4) = some (ops, g') := hd
    cases e
    have a2 : g.re + 1 + 1 ≤ g3.re := (conv_regs p _ _ _ _ _ h3).2.1
    intro C
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_append]
    refine ⟨fun s hs => (by cases hs), fun s hs => ?_, fun s hs => ?_,
      splitsIn_append.2 ⟨conv_splits hu p _ _ _ _ _ h3 (by omega) (show g.re < g.re + 1 + 1 by omega) _,
        conv_splits hu q _ _ _ _ _ h4 (by omega) (by omega) _⟩⟩
    · have hs : some (u r) = some s := hs
      cases hs
      exact Or.inl rfl
    · have hs : some (u r) = some s := hs
      cases hs
      refine Or.inr ⟨Or.inl rfl, fun h => ?_⟩
      have h : some (u g.re) = some (u r) := h
      have h := Option.some.inj h
      rw [hu _ (by omega), hu _ hR] at h
      omega

/-- An op that takes no register apart, and `+conv` behind it. -/
theorem guardIn_conv {u : Nat → Nat} {R : Nat} (hu : ∀ v, R ≤ v → u v = v) {op : Pole} {ret : Rets} {r : Nat}
    {v : List Nat} {g g' : Comp.Gen TM} {ops : List Pole} (h : conv r ret v g = some (ops, g')) (hR : R ≤ r)
    (hlt : r < g.re) (hop : Glue.splitReg (renPole u op) = none) : GuardIn ((op :: ops).map (renPole u)) :=
  guardIn_of_splitsIn ⟨fun s hs => (by rw [hop] at hs; cases hs), conv_splits hu ret r v g g' ops h hR hlt _⟩

theorem callAt_nosplit (u : Nat → Nat) (c : SoftCall) (v l : List Nat) :
    ∀ p ∈ (softCallAt c v l).map (renPole u), Glue.splitReg p = none := by
  intro p hp
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
  rcases List.mem_cons.1 hp0 with rfl | hp0
  · unfold softCallP
    cases c.key with
    | none => exact callOpR_nosplit _ _ _ _ _ _ _
    | some k => rfl
  · obtain ⟨_, _, _, rfl⟩ := mem_rtlsFrom _ _ hp0
    rfl

theorem movs_nosplit (u : Nat → Nat) : ∀ (as bs : List Nat) (l : List Pole), movsOf as bs = some l →
    ∀ p ∈ l.map (renPole u), Glue.splitReg p = none
  | [], bs, l, h => by
    rw [movsOf] at h
    cases h
    exact fun p hp => absurd hp List.not_mem_nil
  | a :: as, [], l, h => by rw [movsOf] at h; cases h
  | a :: as, b :: bs, l, h => by
    rw [movsOf] at h
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact movs_nosplit u as bs l' h1 p hp

/-- **`+soft-back` of a tail call keeps the state invariant**, and its block is exposed. -/
theorem softBack_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) {b : Bell} {rin : Option Ring}
    {rub : Nat} {g gp : Comp.Gen TM} {pes : Nat} (h : softBack mine [] b rin rub g = some (pes, gp))
    (C : CSt u ent g) (hR : R ≤ g.re) : CSt u ent gp ∧ Mono g gp ∧ Exposed u gp pes := by
  unfold softBack at h
  cases mine with
  | one =>
    obtain ⟨Cp, Mp, Ep, -, -⟩ := emit_cel C h guardIn_nil (fun j hj => by
      have hj' : j ∈ ([] : List Jmp) := by cases rin <;> exact hj
      cases hj')
    exact ⟨Cp, Mp, Ep⟩
  | pair p q =>
    obtain ⟨w, ga, h1, k1⟩ := bindC_some h
    obtain ⟨Ca, Ma, ew, ea⟩ := re_cel h1 C
    obtain ⟨v, gb, h2, k2⟩ := bindC_some k1
    obtain ⟨e2, ev⟩ := regsN_spec _ _ _ _ h2
    obtain ⟨y0, gc, h3, k3⟩ := bindC_some k2
    have e3 : gb = gc := by
      cases v with
      | nil => cases h3
      | cons x xs => cases h3; rfl
    obtain ⟨ops, gd, h4, h5⟩ := bindC_some k3
    obtain ⟨c1, c2, -⟩ := conv_regs _ _ _ _ _ _ h4
    have hle : ga.re ≤ gc.re := by rw [← e3, e2]; exact Nat.le_add_right _ _
    have e7 : gd = { ga with re := gd.re } := c1.trans (by rw [← e3, e2])
    have hle' : ga.re ≤ gd.re := Nat.le_trans hle c2
    have Md : Mono ga gd := by rw [e7]; exact Mono.reTo hle'
    have Cd : CSt u ent gd := by rw [e7]; exact Ca.reTo _
    obtain ⟨Cp, Mp, Ep, -, -⟩ := emit_cel Cd h5
      (guardIn_conv hu h4 (by omega) (by omega) (by cases rin <;> rfl)) (fun j hj => absurd hj List.not_mem_nil)
    exact ⟨Cp, (Ma.trans Md).trans Mp, Ep⟩

set_option maxHeartbeats 1600000 in
/-- **The rest of `+soft-emit` behind `+soft-cons` keeps the state invariant**: the three kinds, the flag path
and the path of the fold of `+mono-try-call`. -/
theorem softEmitRest_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) {o : Nat} {e : SoftCall}
    {ops X : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Jmp} {hfin : Termin} {wal : List SoftWalk}
    {kon : List Pole} {rub : Nat} {g g' : Comp.Gen TM} {bH bL bP : Blob}
    (hrest : softEmitRest mine o e ops tries ht lt hfin wal kon rub g = some ((), g'))
    (C : CSt u ent g) (hR : R ≤ g.re)
    (hH : HoonMap.get g.blocks e.head = some bH) (hops : ops = bH.body ++ X)
    (hX : SplitsIn (celAfter (fun _ => False) (bH.body.map (renPole u))) (X.map (renPole u)))
    (hfe : hfin = bH.fin)
    (hL : HoonMap.get g.blocks e.last = some bL) (hP : HoonMap.get g.blocks e.plain = some bP)
    (hph : e.plain ≠ e.head)
    (hht : Exposed u g ht.there) (hlt : Exposed u g lt.there) (hout : e.kin ≠ 1 → Exposed u g e.out)
    (htr : ∀ t ∈ tries, u t.2.1 < g.re) (hwal : ∀ j ∈ wal, u j.1 < g.re)
    (hkon : ∀ p ∈ kon, Glue.splitReg (renPole u p) = none) :
    CSt u ent g' := by
  unfold softEmitRest at hrest
  split at hrest
  · rename_i hk2
    exact softEmitMean_cel hu hrest C hR hH hops hX hL hht hlt (hout (by omega)) htr hwal hkon
  · rename_i hk2
    obtain ⟨pes, gp, hp1, hrest⟩ := bindC_some hrest
    -- the block `pes`, and at a call the merge block and the rewrite of `plain`
    obtain ⟨Cp, Ep, Xp, hHp, hLp, rp⟩ : CSt u ent gp ∧ Exposed u gp pes ∧ (∀ t, Exposed u g t → Exposed u gp t) ∧
        HoonMap.get gp.blocks e.head = some bH ∧ (∃ bL', HoonMap.get gp.blocks e.last = some bL') ∧
        g.re ≤ gp.re := by
      split at hp1
      · obtain ⟨Cp, Mp, Ep⟩ := softBack_cel hu hp1 C hR
        exact ⟨Cp, Ep, fun t ht' => Mp.exp ht', Mp.stay _ _ hH, ⟨bL, Mp.stay _ _ hL⟩, Mp.re⟩
      · split at hp1
        · rename_i hk1 hk0
          obtain ⟨opt, ga, ha, hp1⟩ := bindC_some hp1
          obtain ⟨e1, -⟩ := regsN_spec _ _ _ _ ha
          obtain ⟨mer, gb, hb, hp1⟩ := bindC_some hp1
          obtain ⟨e2, -⟩ := regsN_spec _ _ _ _ hb
          obtain ⟨⟨o0, orest⟩, gl, hl, hp1⟩ := bindC_some hp1
          have eol : opt = o0 :: orest ∧ gb = gl := by
            cases opt with
            | nil => cases hl
            | cons a l => cases hl; exact ⟨rfl, rfl⟩
          obtain ⟨movs, gc, hmv, hp1⟩ := bindC_some hp1
          obtain ⟨mv, hmv1, hmv2⟩ := Option.map_eq_some_iff.1
            (show (movsOf mer e.pros).map _ = some (movs, gc) from hmv)
          cases hmv2
          have egl : gl = { g with re := gl.re } := by rw [← eol.2, e2, e1]
          have hgl : g.re ≤ gl.re := by
            rw [← eol.2, e2, e1]
            show g.re ≤ g.re + _ + _
            omega
          have M0c : Mono g gl := by rw [egl]; exact Mono.reTo hgl
          have Cc : CSt u ent gl := by rw [egl]; exact C.reTo _
          obtain ⟨merge, gd, hm, hp1⟩ := bindC_some hp1
          obtain ⟨Cd, Md, Ed, -, -⟩ := emit_cel Cc hm (guardIn_nosplit (movs_nosplit u _ _ _ hmv1))
            (hopJ (M0c.exp (hout hk1)))
          have M0d := M0c.trans Md
          obtain ⟨uu, ge, hem, hp1⟩ := bindC_some hp1
          obtain ⟨Ce, Xe, re', Ne', Se⟩ := emir_cel (pre := []) (drop := bP.body)
            (ops := softCallAt e (flattenNeed e.ned) opt) Cd hem
            (M0d.stay _ _ hP) rfl (by rw [eol.1]; rfl) (fun y hy => absurd hy List.not_mem_nil)
            (splitsIn_nosplit (callAt_nosplit u _ _ _)) (Or.inr (hopJ (t := ⟨_, merge⟩) Ed))
          obtain ⟨proPes, gf1, hr1, hp1⟩ := bindC_some hp1
          obtain ⟨Cf1, Mf1, epp, erf⟩ := re_cel hr1 Ce
          obtain ⟨pv, gf2, hr2, hp1⟩ := bindC_some hp1
          obtain ⟨e3, -⟩ := regsN_spec _ _ _ _ hr2
          obtain ⟨konP, gf3, hcv, hp1⟩ := bindC_some hp1
          obtain ⟨c1, c2, -⟩ := conv_regs _ _ _ _ _ _ hcv
          have h12 : gf1.re ≤ gf2.re := by rw [e3]; exact Nat.le_add_right _ _
          have h13 : gf3 = { gf1 with re := gf3.re } := c1.trans (by rw [e3])
          have M13 : Mono gf1 gf3 := by rw [h13]; exact Mono.reTo (Nat.le_trans h12 c2)
          have C3 : CSt u ent gf3 := by rw [h13]; exact Cf1.reTo _
          have m0d := M0d.re
          obtain ⟨Cp, Mp0, Ep, -, -⟩ := emit_cel C3 hp1
            (guardIn_conv hu hcv (by omega) (by omega) (by
              cases e.key with
              | none => exact callOpR_nosplit _ _ _ _ _ _ _
              | some k => rfl))
            (hopJ (t := ⟨_, merge⟩) (M13.exp (Mf1.exp (Xe _ Ed))))
          have Mp := (Mf1.trans M13).trans Mp0
          refine ⟨Cp, Ep, fun t ht' => Mp.exp (Xe t (M0d.exp ht')), ?_, ?_, ?_⟩
          · exact Mp.stay _ _ (by rw [Ne' _ (Ne.symm hph)]; exact M0d.stay _ _ hH)
          · by_cases el : e.last = e.plain
            · exact ⟨_, Mp.stay _ _ (by rw [el]; exact Se)⟩
            · exact ⟨bL, Mp.stay _ _ (by rw [Ne' _ el]; exact M0d.stay _ _ hL)⟩
          · have := M0d.re; have := Mp.re; omega
        · cases hp1
    obtain ⟨bLp, hLp⟩ := hLp
    obtain ⟨fail0, gf, hf1, hrest⟩ := bindC_some hrest
    obtain ⟨Cf, Mf, Ef, -, rf⟩ := emit_cel Cp hf1 (guardIn_nosplit (fun p hp => by
      have hp' : p ∈ kon.map (renPole u) := hp
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp'
      exact hkon p0 hp0)) (hopJ Ep)
    obtain ⟨fail, gW, hw1, hrest⟩ := bindC_some hrest
    obtain ⟨CW, MW, EW⟩ := softWalksM_cel hu _ _ _ _ _ hw1 Cf (by omega)
      (fun j hj => by have := hwal j hj; omega) Ef
    have MfW := Mf.trans MW
    have mfW := MfW.re
    dsimp only at hrest
    obtain ⟨gg, gg', hget, hrest⟩ := bindC_some hrest
    have eget : some (gW, gW) = some (gg, gg') := hget
    cases eget
    have XW : ∀ t, Exposed u g t → Exposed u gW t := fun t ht' => MfW.exp (Xp t ht')
    have htrW : ∀ t ∈ tries, u t.2.1 < gW.re := fun t ht' => by have := htr t ht'; omega
    cases hF : softFreeF gW.blocks e.last ((tries.map fun (_, _, n) => flattenNeed n).flatten)
        (softFuel gW.blocks) [o] [] with
    | none => rw [hF] at hrest; cases hrest
    | some bb =>
    rw [hF] at hrest
    cases bb with
    | false =>
      obtain ⟨f, g6, hfl, hrest⟩ := bindC_some hrest
      have h' : some ((), g6) = some ((), g') := hrest
      cases h'
      exact (softFlag_cel hu hfl CW (by omega) (MfW.stay _ _ hHp) hops hX (MfW.stay _ _ hLp)
        (XW _ hht) (XW _ hlt) EW htrW).1
    | true =>
      obtain ⟨first, g6, hfold, hrest⟩ := bindC_some hrest
      obtain ⟨C6, M6, E6⟩ := triesFold_cel hu fail _ (fun nxt x => rfl) _ _ _ _ _ hfold CW (by omega) htrW EW
        (XW _ hlt)
      obtain ⟨u1, g7, h1, h2⟩ := bindC_some hrest
      have M6' := MfW.trans M6
      obtain ⟨C7, X7, -, N7, S7⟩ := emir_cel (pre := bH.body) (drop := []) (ops := X) C6 h1
        (M6'.stay _ _ hHp) (List.append_nil _).symm hops (fun y hy => absurd hy List.not_mem_nil) hX
        (Or.inl hfe)
      obtain ⟨bL7, hL7⟩ : ∃ bL7, HoonMap.get g7.blocks e.last = some bL7 := by
        by_cases el : e.last = e.head
        · rw [el]; exact ⟨_, S7⟩
        · rw [N7 _ el]; exact ⟨bLp, M6'.stay _ _ hLp⟩
      obtain ⟨C8, -, -, -, -⟩ := emir_cel (pre := []) (drop := bL7.body) (ops := []) C7 h2 hL7 rfl rfl
        (fun y hy => absurd hy List.not_mem_nil) trivial (Or.inr (hopJ (t := jmp0 first) (X7 _ E6)))
      exact C8

set_option maxHeartbeats 1600000 in
/-- **One `softEmit` of an open call with tries keeps the cell guard** (local form, on the view through
`unproxy`), at an entry below `bo-gen`. -/
theorem softStep_tries_cel {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hA : AllOK mine need s) (he : HoonMap.get s.soft o = some e)
    (ht : HasTries s e) (hterm : TermL s.g.blocks s.g.bo) (hM : MidN s.g ent giv (reqOps s.soft))
    (hE : softEmit mine o e s.g = some ((), g')) {entC : Nat} (hent : entC < s.g.bo)
    (hL : CelLocal (renView s.g.blocks (unproxy s.g.cond)) entC) :
    CelLocal (renView g'.blocks (unproxy g'.cond)) entC := by
  obtain ⟨axs, opsC, topsC, g1, hax, hc, hnt⟩ := ht
  have hok := hA.ok
  have hC := hA.call o e he
  have hR := hC.req
  have sh := hok.dom.shape o e he
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  obtain ⟨bH, wal, kon, rub, g2, hbH, hpH, hfH, hbL, hcons, hrest⟩ := softEmit_tries hok he hR hE hax hc hnt
  obtain ⟨hpos1, hpos2, hpos3⟩ := sh.pos
  obtain ⟨⟨gotF, CS⟩, hle, hg1⟩ := softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
    e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
    (by simpa using hR.nodup)
    (fun x hx => by
      rw [List.nil_append] at hx
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
    (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
      hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc
  have hle : s.g.re ≤ g1.re := hle
  have hg1 : g1 = { s.g with re := g1.re } := hg1
  have hbl : g1.blocks = s.g.blocks := by have := congrArg Comp.Gen.blocks hg1; exact this
  have hdr : g1.drop = false := by have := congrArg Comp.Gen.drop hg1; exact this.trans hM.live
  have hbo1 : g1.bo = s.g.bo := by have := congrArg Comp.Gen.bo hg1; exact this
  have hNmem : ∀ {x : Nat}, x ∈ ([] : List Nat) ++ (e.req.reverse.flatMap fun q => flattenNeed q.2.1) ↔
      ∃ q ∈ e.req, x ∈ flattenNeed q.2.1 := by
    intro x
    rw [List.nil_append, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.1 hq, hx⟩
    · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.2 hq, hx⟩
  have hu : ∀ v, s.g.re ≤ v → unproxy s.g.cond v = v := fun v hv => unproxy_ge hok hv
  -- a register of the tops is, seen through `unproxy`, below `re-gen` behind the cuts
  have htsrc : ∀ t ∈ topsC, unproxy s.g.cond t.2.1 < g1.re := by
    intro t ht
    rcases CS.tsrc t ht with ⟨q, hq, e'⟩ | ⟨c, hcB⟩
    · rw [e']
      have := RunSpec.unproxy_lt hok (hsreq q hq).1
      omega
    · rw [hu _ hcB]
      rcases CS.dst _ c with c' | c'
      · obtain ⟨q, hq, hx⟩ := hNmem.1 c'
        have := (hsreq q hq).2 _ hx
        omega
      · exact c'.2
  have htsrc' : ∀ t ∈ topsC, t.2.1 < g1.re := by
    intro t ht
    rcases CS.tsrc t ht with ⟨q, hq, e'⟩ | ⟨c, _⟩
    · rw [e']
      have := (hsreq q hq).1
      omega
    · rcases CS.dst _ c with c' | c'
      · obtain ⟨q, hq, hx⟩ := hNmem.1 c'
        have := (hsreq q hq).2 _ hx
        omega
      · exact c'.2
  have hcons' : softConsM ((topsC.map fun t => (t.1, t.2.1)).reverse) e.ned 1 (softKno e) g1 =
      some ((wal, kon, rub), g2) := hcons
  have htomS : ∀ p ∈ (topsC.map fun t => (t.1, t.2.1)).reverse, ∃ t ∈ topsC, p.2 = t.2.1 := by
    intro p hp
    obtain ⟨t, ht, e1⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact ⟨t, ht, by rw [← e1]⟩
  have htomlt : ∀ p ∈ (topsC.map fun t => (t.1, t.2.1)).reverse, p.2 < g1.re := by
    intro p hp
    obtain ⟨t, ht, e1⟩ := htomS p hp
    rw [e1]
    exact htsrc' t ht
  have hnedlt : ∀ r ∈ flattenNeed e.ned, r < g1.re := fun r hr =>
    Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hle
  obtain ⟨⟨h2bo, h2bl, h2cd, h2dr⟩, h2re, hwalS, -⟩ :=
    softCons_cold _ e.ned 1 (softKno e) g1 g2 wal kon rub hcons' hnedlt htomlt
  have hb2 : g2.blocks = s.g.blocks := by rw [h2bl, hbl]
  -- the state invariant behind `+soft-cons`
  have hjt : ∀ k b j, HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin →
      ∃ c, HoonMap.get s.g.blocks j.there = some c := by
    intro k b j hb hj
    exact Option.isSome_iff_exists.mp ((hterm.fin k b hb).tgt j.there
      (by rw [finTargets_getJmps]; exact List.mem_map.2 ⟨j, hj, rfl⟩))
  have C2 : CSt (unproxy s.g.cond) entC g2 :=
    ⟨by rw [hb2]; exact hL, fun k b hb => by rw [hb2] at hb; rw [h2bo, hbo1]; exact (hterm.lab k b hb).2,
      fun k b j hb hj => by rw [hb2] at hb ⊢; exact hjt k b j hb hj, by rw [h2dr]; exact hdr,
      by rw [h2bo, hbo1]; exact hent⟩
  have hH2 : HoonMap.get g2.blocks e.head = some bH := by rw [hb2]; exact hbH
  have hL2 : HoonMap.get g2.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ := by rw [hb2]; exact hbL
  obtain ⟨bP, hbP⟩ := hjt _ _ (jmp0 e.plain) hbL (List.mem_singleton.2 rfl)
  have hP2 : HoonMap.get g2.blocks e.plain = some bP := by rw [hb2]; exact hbP
  have Eo : Exposed (unproxy s.g.cond) g2 (jmp0 o).there :=
    C2.exposed_of_jump hH2 (by rw [hfH]; exact List.mem_singleton.2 rfl) (fun s' z w e' => by rw [hfH] at e'; cases e')
  have Ep : Exposed (unproxy s.g.cond) g2 (jmp0 e.plain).there :=
    C2.exposed_of_jump hL2 (List.mem_singleton.2 rfl) (fun s' z w e' => by cases e')
  have hreq : e.req ≠ [] := by
    intro h0
    rw [h0] at hc
    have e0 : some ((([] : List Pole), ([] : List (Nat × Nat × Need))), s.g) = some ((opsC, topsC), g1) := hc
    cases e0
    exact hnt rfl
  have Eout : e.kin ≠ 1 → Exposed (unproxy s.g.cond) g2 e.out := by
    intro hk1
    have hk2 := hC.kin
    by_cases hk0 : e.kin = 0
    · have hpl := sh.plain0 hk0
      exact C2.exposed_of_jump (j := jmp0 e.out) (by rw [hb2]; exact hpl) (List.mem_singleton.2 rfl)
        (fun s' z w e' => by cases e')
    · obtain ⟨body, K2⟩ := hC.k2 (by omega) hreq
      obtain ⟨pla, hpla, hpf⟩ := K2.plain
      exact C2.exposed_of_jump (j := jmp0 e.out) (by rw [hb2]; exact hpla) (by rw [hpf]; exact List.mem_singleton.2 rfl)
        (fun s' z w e' => by rw [hpf] at e'; cases e')
  -- the ops of the cuts pass the checker behind the body of the head
  have hX := softCut_step_splits hA he hc hbH hM
  have Cg' : CSt (unproxy s.g.cond) entC g' :=
    softEmitRest_cel (R := s.g.re) hu hrest C2 (by omega) hH2 rfl hX rfl hL2 hP2 (by omega) Eo Ep Eout
      (fun t ht => by
        obtain ⟨t0, ht0, e1, _⟩ := tries_mem ht
        rw [e1]
        have := htsrc t0 ht0
        omega)
      (fun j hj => by
        obtain ⟨⟨p, hp, e1⟩, _⟩ := hwalS j hj
        obtain ⟨t0, ht0, e2⟩ := htomS p hp
        rw [e1, e2]
        have := htsrc t0 ht0
        omega)
      (fun p hp => softCons_nosplit _ _ _ _ _ _ _ _ _ hcons' p hp _)
  have hcd : g'.cond = s.g.cond := (softEmit_keeps mine o e s.g () g' hE).1
  rw [hcd]
  exact Cg'.loc

end Opt
end SkaModel
end Formalization
