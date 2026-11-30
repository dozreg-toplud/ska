import lemmas.Ska.RawInvCLRun
import lemmas.Ska.RawInvCLLabAll
import lemmas.Ska.RawInvCLCopyIL
import lemmas.Ska.RawInvCLFrameRun

/-!
# The run-level liveness with calls: the arm `%5`

README Gaps 14 (b), track D.  The field `n5` of `ArmsL`.  After `re` (`rp`),
`re` (`rq`) and the block `o` that compares them, `q` runs for "`rq` at
`o`", `+past`, `p` runs for "`rp` at the continuation" with the outer kills
of `+past`'s result `second` added, and `+copy` merges `p`'s result with
`second`.

* `liveC_emitX`: `liveC_emitG` for a block emitted at the current state,
  with registers `X` excluded (the block reads `rp`, which `p` defines).
* `il_re_up`, `IL.monoK`, `il_addKills` (a goal's own tree as outer kills),
  `IL.greg_lt`, `df_keep` (a register outside a step's footprint stays
  undefined and no key).
* `OPh`: what the block `o` leaves; `oph_eqq` (the `%eqq` block for a
  `%pick` goal, with old registers), `oph_equ` (the `[equ rp rq]` hop for a
  none-equivalent `%next` goal).
* `il_glue`: `IL` of `second` kept across `p`'s run (frame, `KP`, `rp` not a
  register of `second`).
* **`five_tail`**: `q`, `+past`, `p`, `+copy` from the goal "`rq` at `o`":
  `JL` of the result, and a register live at its entry is not `rp` and is
  live for that goal (`copyL_spec`, `labRun_plain`, `frameRun_plain`,
  `pastL_spec`).
* **`liveRun_n5`**: `LR` of `%5` from `LR` of its parts.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Helpers -/

/-- `liveC_emitG` for a block emitted at the current state, the registers
`X` excluded. -/
theorem liveC_emitX {K : Nat → Nat → Prop} {goal : CGoalL S} {g0 : Comp.Gen Map} (hI : IL K goal g0)
    (b : Blob) (s : Sure S) (X : Nat → Prop)
    (hb : ∀ r, BlockRF (renBlob (unproxy g0.cond) b) r → ¬ NMem s.ned r → ¬ X r → GLiveKL (unpM g0) K goal r)
    (hj : ∀ j ∈ getJmps (renBlob (unproxy g0.cond) b).fin, j.there < g0.bo ∧
      ∀ r, LiveK (unpM g0) K j.there r → r ∉ blockDefs (renBlob (unproxy g0.cond) b) → ¬ NMem s.ned r →
        ¬ X r → GLiveKL (unpM g0) K goal r) (y : Nat) (hy : ¬ X y)
    (hl : LiveK (unpM (g0.emitted b)) (fun x y => K x y ∨ lazK g0.bo (ofSure s) x y) g0.bo y) :
    GLiveKL (unpM g0) K goal y := by
  have hd : g0.drop = false := hI.ats.1
  have hget := unpM_emitted_self (g := g0) hd b
  cases hl with
  | here hb' hr hk' =>
    have hb2 := hget.symm.trans hb'
    cases hb2
    exact hb y hr (fun hm => hk' (Or.inr (lazK_ofSure.mpr ⟨rfl, hm⟩))) hy
  | next hb' hjj hl hdf hk' =>
    have hb2 := hget.symm.trans hb'
    cases hb2
    obtain ⟨hlt, hJ⟩ := hj _ hjj
    refine hJ y ?_ hdf (fun hm => hk' (Or.inr (lazK_ofSure.mpr ⟨rfl, hm⟩))) hy
    exact (liveK_frameP hI.downU (fun x hx => (unpM_emitted_ne (g := g0) hd _
      (Nat.ne_of_lt hx)).trans rfl) hlt).mp (hl.mono fun _ _ hk => Or.inl hk)

/-- `IL` at a state with a larger `re` and the same blocks, `cond`, `bo`
and `drop`. -/
theorem il_re_up {K : Nat → Nat → Prop} {goal : CGoalL S} {g g' : Comp.Gen Map} (hI : IL K goal g)
    (hR : g.re ≤ g'.re) (hb : g'.blocks = g.blocks) (hc : g'.cond = g.cond) (hbo : g'.bo = g.bo)
    (hd : g'.drop = g.drop) : IL K goal g' := by
  have A : ATS g' := by
    obtain ⟨a1, a2, a3⟩ := hI.ats
    refine ⟨hd.trans a1, hbo ▸ a2, fun k b h => ?_⟩
    rw [hb] at h
    obtain ⟨b1, b2, b3, b4⟩ := a3 k b h
    exact ⟨hbo ▸ b1, hb ▸ b2, b3, b4⟩
  refine ⟨A, fun k b h => ?_, fun k v h => ?_, hbo ▸ hI.kvan, ?_⟩
  · rw [hb] at h; exact (hI.regs k b h).mono fun x hx => Nat.lt_of_lt_of_le hx hR
  · rw [hc] at h
    obtain ⟨k1, k2, k3, k4, k5⟩ := hI.cond k v h
    exact ⟨Nat.lt_of_lt_of_le k1 hR, hb ▸ k2, k3, Nat.lt_of_lt_of_le k4 hR, hc ▸ k5⟩
  · have G := hI.goal
    cases goal with
    | next laz th =>
      obtain ⟨⟨b, h1, h2, h3⟩, h4, h5⟩ := G
      refine ⟨⟨b, hb ▸ h1, h2, h3⟩, h4, fun e he => ?_⟩
      obtain ⟨⟨b', e1, e2⟩, e3, e4⟩ := h5 e he
      exact ⟨⟨b', hb ▸ e1, e2⟩, e3, fun r hr => ⟨Nat.lt_of_lt_of_le (e4 r hr).1 hR, hb ▸ (e4 r hr).2⟩⟩
    | pick z o =>
      obtain ⟨⟨b, h1, h2, h3⟩, ⟨b', h1', h2', h3'⟩⟩ := G
      exact ⟨⟨b, hb ▸ h1, h2, h3⟩, ⟨b', hb ▸ h1', h2', h3'⟩⟩
    | done => trivial

/-- Fewer outer kills. -/
theorem IL.monoK {K K' : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map} (h : IL K' goal g)
    (hK : ∀ x y, K x y → K' x y) : IL K goal g :=
  ⟨h.ats, h.regs, h.cond, ⟨fun k r hk hh => h.kvan.van k r hk (hK _ _ hh)⟩, h.goal⟩

/-- **A goal's own tree as outer kills**: its labels lie below `bo`. -/
theorem il_addKills {K : Nat → Nat → Prop} {laz : Lazy S} {th : Jmp} {g : Comp.Gen Map}
    (hI : IL K (CGoalL.next laz th) g) :
    IL (fun x y => K x y ∨ lazK th.there laz x y) (CGoalL.next laz th) g := by
  refine ⟨hI.ats, hI.regs, hI.cond, ⟨fun k r hk hh => ?_⟩, hI.goal⟩
  rcases hh with hh | ⟨e, he, ex, -⟩
  · exact hI.kvan.van k r hk hh
  · obtain ⟨⟨b, hb, -⟩, -, -⟩ := (hI.goal : GoalL g (CGoalL.next laz th)).2.2 e he
    have := hI.lab hb
    omega

/-- A register of an `IL` goal lies below `re` and is not defined. -/
theorem IL.greg_lt {K : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map} (hI : IL K goal g) {r : Nat}
    (hr : GRegL goal r) : r < g.re ∧ ¬ Defd g.blocks r := by
  cases goal with
  | next laz th =>
    obtain ⟨e, he, hm⟩ := hr
    exact ((hI.goal : GoalL g (CGoalL.next laz th)).2.2 e he).2.2 r hm
  | pick _ _ => exact hr.elim
  | done => exact hr.elim

/-- A register outside a step's footprint stays undefined and no key. -/
theorem df_keep {Q : Nat → Prop} {g g' : Comp.Gen Map} (d : DF Q g g') {r : Nat} (hr : r < g.re) (hq : ¬ Q r)
    (hd : ¬ Defd g.blocks r) (hk : HoonMap.get g.cond r = Option.none) :
    r < g'.re ∧ ¬ Defd g'.blocks r ∧ HoonMap.get g'.cond r = Option.none := by
  obtain ⟨d1, d2, d3⟩ := d
  refine ⟨Nat.lt_of_lt_of_le hr d1, fun h => (d3 r h).elim hd hq, ?_⟩
  cases e : HoonMap.get g'.cond r with
  | none => rfl
  | some v =>
    rcases d2 r v e with h | h
    · rw [hk] at h; cases h
    · omega

/-- An emitted block that defines nothing. -/
theorem defd_emitted_nil {g : Comp.Gen Map} {b : Blob} (A : ATS g) (hb : blockDefs b = []) {r : Nat} :
    Defd (g.emitted b).blocks r ↔ Defd g.blocks r := by
  have hd : g.drop = false := A.1
  show Defd (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b) r ↔ _
  simp only [hd, Bool.false_eq_true, if_false]
  rw [defd_put A.free, hb]
  simp

/-! ## The block `o` -/

/-- **What the block `o` of `%5` leaves**: the goal "`rq` at `o`" with
`IL`, a register other than `rp` live for it is one the outer goal may leave
live, and `rp` still below `re`, undefined and no key. -/
def OPh (K : Nat → Nat → Prop) (goal : CGoalL S) (g0 g3 : Comp.Gen Map) (rp rq o : Nat) : Prop :=
  IL K (CGoalL.next (ofSure (lazyReg (S := S) rq)) (jmp0 o)) g3 ∧
  (∀ r, r ≠ rp → GLiveKL (unpM g3) K (CGoalL.next (ofSure (lazyReg (S := S) rq)) (jmp0 o)) r →
    GLiveKL (unpM g0) K goal r) ∧
  rp < g3.re ∧ ¬ Defd g3.blocks rp ∧ HoonMap.get g3.cond rp = Option.none

/-- The goal "`rq` at the block just emitted", `rq` old, undefined, no key. -/
theorem il_old_at {K : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map} (hI : IL K goal g) {b : Blob}
    (hp : b.par = []) (hbat : BATC g.blocks b) (hin : BlobIn (· < g.re) b) (hdefs : blockDefs b = [])
    {rq : Nat} (hq : rq < g.re) (hdq : ¬ Defd g.blocks rq) (hkq : HoonMap.get g.cond rq = Option.none) :
    IL K (CGoalL.next (ofSure (lazyReg (S := S) rq)) (jmp0 g.bo)) (g.emitted b) := by
  have I0 : IL K (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 g.bo)) (g.emitted b) :=
    il_emitGoal' (R := g.re) hI (Nat.le_refl _) hp hbat hin (fun r hr => by rw [hdefs] at hr; cases hr)
      (fun r hr => hr.elim) trivial
  exact il_lazyReg_after (goal := CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 g.bo)) I0
    (frL_iff.mpr (DF.refl _ _)) hq (fun h => hdq ((defd_emitted_nil hI.ats hdefs).mp h)) hkq
    (fun h => (gregL_ofSure.mp h).elim) I0.goal.1

/-- **The `%eqq` block for a `%pick` goal**, with old registers. -/
theorem oph_eqq {K : Nat → Nat → Prop} {z o : Jmp} {g g' : Comp.Gen Map} {rp rq o' : Nat}
    (hI : IL K (CGoalL.pick z o : CGoalL S) g) (hp : rp < g.re) (hq : rq < g.re) (hne : rp ≠ rq)
    (hdp : ¬ Defd g.blocks rp) (hdq : ¬ Defd g.blocks rq) (hkp : HoonMap.get g.cond rp = Option.none)
    (hkq : HoonMap.get g.cond rq = Option.none)
    (h : (emit ⟨[], [], Termin.eqq rp rq z o⟩ : CM Map Nat) g = some (o', g')) :
    OPh K (CGoalL.pick z o : CGoalL S) g g' rp rq o' := by
  rw [emit_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hz, ho⟩ := (hI.goal : GoalL g (CGoalL.pick z o))
  obtain ⟨bz, hbz, -, az⟩ := hz
  obtain ⟨bo', hbo, -, ao⟩ := ho
  have hdefs : blockDefs (⟨[], [], Termin.eqq rp rq z o⟩ : Blob) = [] := by simp [blockDefs]
  have up : unproxy g.cond rp = rp := Raw.unproxy_none hkp
  have uq : unproxy g.cond rq = rq := Raw.unproxy_none hkq
  have hin : BlobIn (· < g.re) (⟨[], [], Termin.eqq rp rq z o⟩ : Blob) :=
    ⟨fun x hx => by simp at hx, RegsIn.nil _, ⟨hp, hq, jmpIn_nil az, jmpIn_nil ao⟩⟩
  refine ⟨il_old_at hI rfl (batc_fresh fun j hj => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hI.goal.1
      · exact hI.goal.2)
    hin hdefs hq hdq hkq,
    fun r hr hl => ?_, hp, fun h => hdp ((defd_emitted_nil hI.ats hdefs).mp h), hkp⟩
  refine liveC_emitX hI _ _ (· = rp) (fun y hy hn hx => ?_) (fun j hj => ?_) r hr hl
  · obtain ⟨-, hy | ⟨-, hy⟩⟩ := hy
    · simp [renBlob, OpsRF] at hy
    · have e : y = rp ∨ y = rq := by
        simpa [renBlob, renFin, finRegs, jmpRegs, renJmp_nil _ az, renJmp_nil _ ao, up, uq, az, ao] using hy
      rcases e with e | e
      · exact (hx e).elim
      · exact (hn e).elim
  · simp only [renBlob, renFin, getJmps, renJmp_nil _ az, renJmp_nil _ ao, List.mem_cons, List.not_mem_nil,
      or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨hI.lab hbz, fun r hl _ _ _ => Or.inl hl⟩
    · exact ⟨hI.lab hbo, fun r hl _ _ _ => Or.inr hl⟩

/-- **The `[equ rp rq]` hop for a none-equivalent `%next` goal.** -/
theorem oph_equ {K : Nat → Nat → Prop} {laz : Lazy S} {th : Jmp} {g g' : Comp.Gen Map} {rp rq o' : Nat}
    (hI : IL K (CGoalL.next laz th) g) (hn : noneEquivalentL laz = true) (ha : th.args = [])
    (hp : rp < g.re) (hq : rq < g.re)
    (hdp : ¬ Defd g.blocks rp) (hdq : ¬ Defd g.blocks rq) (hkp : HoonMap.get g.cond rp = Option.none)
    (hkq : HoonMap.get g.cond rq = Option.none)
    (h : (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩ : CM Map Nat) g = some (o', g')) :
    OPh K (CGoalL.next laz th) g g' rp rq o' := by
  rw [emit_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hF, -, -⟩ := (hI.goal : GoalL g (CGoalL.next laz th))
  obtain ⟨bt, hbt, -, -⟩ := hF
  have hdefs : blockDefs (⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩ : Blob) = [] := by
    simp [blockDefs, aliasDst]
  have up : unproxy g.cond rp = rp := Raw.unproxy_none hkp
  have uq : unproxy g.cond rq = rq := Raw.unproxy_none hkq
  have hin : BlobIn (· < g.re) (⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩ : Blob) := by
    refine ⟨fun x hx => by simp at hx, ?_, fun x hx => by simp [jmp0] at hx⟩
    intro q hq' x hx
    simp only [List.mem_singleton] at hq'
    subst hq'
    simp only [Comp.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  refine ⟨il_old_at hI rfl (batc_fresh fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj
      subst hj; exact fresh_jmp0 hI.goal.1) hin hdefs hq hdq hkq,
    fun r hr hl => ?_, hp, fun h => hdp ((defd_emitted_nil hI.ats hdefs).mp h), hkp⟩
  refine liveC_emitX hI _ _ (· = rp) (fun y hy hn' hx => ?_) (fun j hj => ?_) r hr hl
  · obtain ⟨-, hy | ⟨-, hy⟩⟩ := hy
    · have e : y = rp ∨ y = rq := by
        simpa [renBlob, renPole, OpsRF, aliasReads, aliasDst, Opt.poleRegs, up, uq] using hy
      rcases e with e | e
      · exact (hx e).elim
      · exact (hn' e).elim
    · simp [renBlob, renFin, finRegs, jmpRegs, jmp0, renJmp] at hy
  · simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj
    subst hj
    refine ⟨hI.lab hbt, fun r hl _ _ _ => ?_⟩
    exact hl.mono fun x z hk => hk.elim id fun hz => (lazK_none hn hz).elim

/-! ## `IL` of `second` across `p`'s run -/

/-- **The glue**: the goal `second` keeps `IL` across a run from it for
"`rp` at the same jump", when `rp` is not a register of `second`. -/
theorem il_glue {K K' : Nat → Nat → Prop} {second : Lazy S} {th : Jmp} {rp : Nat} {g5 g6 : Comp.Gen Map}
    {np : NextL S} (hI : IL K (CGoalL.next second th) g5) (hJ : IL K' np.goal g6) (hK : ∀ x y, K x y → K' x y)
    (hF : FrX (CGoalL.next (ofSure (lazyReg (S := S) rp)) th) g5 g6 np) (hKP : KP g5 g6)
    (hrs : ∀ y, LReg second y → y ≠ rp) : IL K (CGoalL.next second th) g6 := by
  obtain ⟨hD, -⟩ := hF
  obtain ⟨hre, hc, hdf⟩ := frL_iff.mp hD
  obtain ⟨hfr, hna, hent⟩ := (hI.goal : GoalL g5 (CGoalL.next second th))
  refine ⟨hJ.ats, hJ.regs, fun k v hk => ?_, ⟨fun k r hk h => hJ.kvan.van k r hk (hK _ _ h)⟩,
    fresh_kp hfr hKP, hna, fun e he => ?_⟩
  · obtain ⟨k1, k2, -, k4, k5⟩ := hJ.cond k v hk
    refine ⟨k1, k2, fun hg => ?_, k4, k5⟩
    rcases hc k v hk with h | h
    · exact (hI.cond k v h).2.2.1 hg
    · have := (hI.greg_lt hg).1; omega
  · obtain ⟨⟨b, hb, hp⟩, hds, hr⟩ := hent e he
    obtain ⟨b', hb', hp', -⟩ := hKP.2.2 _ b hb
    refine ⟨⟨b', hb', hp'.trans hp⟩, hds, fun r hm => ⟨Nat.lt_of_lt_of_le (hr r hm).1 hre, fun hd => ?_⟩⟩
    rcases hdf r hd with h | h | h
    · exact (hr r hm).2 h
    · have := (hr r hm).1; omega
    · exact hrs r (gregL_next.mp ⟨e, he, hm⟩) (gregL_ofSure.mp h)

/-! ## `q`, `+past`, `p`, `+copy` -/

/-! ## The arm -/

/-- The state after `re`: the same but `re`. -/
theorem re_state {g g' : Comp.Gen Map} {r : Nat} (h : (re : CM Map Nat) g = some (r, g')) :
    r = g.re ∧ g'.re = g.re + 1 ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.bo = g.bo ∧ g'.drop = g.drop := by
  rw [re_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Raw
end SkaModel
end Formalization
