import lemmas.Ska.RawInvGenP

/-!
# Raw `+comp` output: the arms that emit blocks

README Gaps 14.  For each arm of `+comp` that the first fragment runs and
that changes blocks: it keeps `SI`, which blocks it touches, the registers
it defines (each once, none defined before) and what is live at the blocks
it makes.  `+simple-next` (`raw_simpleNext`), `+bomb` (`raw_bomb`), the
blocks of `%done` (`raw_doneBlocks`), `+forl` (`raw_forl`), `+must`,
`+split-need` and `+split` (`raw_splitNeed`, `raw_split`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]
variable {X : Map Blob → Prop} [XOK X] {ρ : Nat → Nat} {lo : Nat}
variable {K : Nat → Nat → Prop} [KVan K lo]

theorem get_put_put {bl : Map Blob} {o x : Nat} {b b' : Blob} :
    HoonMap.get (HoonMap.put (HoonMap.put bl o b) o b') x = HoonMap.get (HoonMap.put bl o b') x := by
  by_cases e : x = o
  · subst e; simp [HoonMap.get_put]
  · simp [HoonMap.get_put, e]

theorem pre_nil (b : Blob) : pre [] b = b := by cases b; rfl

/-- A block with no parameter and no body is live where its end reads or
where its targets are live. -/
theorem blockRF_fin {f : Termin} {r : Nat} : BlockRF ⟨[], [], f⟩ r ↔ r ∈ finRegs f := by
  simp [BlockRF, OpsRF, defsOf]

theorem not_liveK_bom {bl : Map Blob} {k : Nat} {m : Option Nat} (hk : HoonMap.get bl k = some ⟨[], [], Termin.bom m⟩)
    {r : Nat} : ¬ LiveK bl K k r := by
  intro h
  obtain ⟨b, hb, hr⟩ := liveK_cases h
  rw [hk] at hb; cases hb
  rcases hr with hr | ⟨j, hj, _⟩
  · simp [blockRF_fin, finRegs] at hr
  · simp [getJmps] at hj

theorem not_live_bom {bl : Map Blob} {k : Nat} {m : Option Nat} (hk : HoonMap.get bl k = some ⟨[], [], Termin.bom m⟩)
    {r : Nat} : ¬ Live bl k r := fun h => not_liveK_bom (K := fun _ _ => False) hk (liveK_of_live h)

theorem jmpRegs_nil {j : Jmp} (h : j.args = []) : jmpRegs j = [] := by simp [jmpRegs, h]

theorem finIn_hop {P : Nat → Prop} {j : Jmp} (h : j.args = []) : FinIn P (Termin.hop j) := by
  simp [FinIn, JmpIn, h]

/-! ## `+bomb` and the blocks of `%done` -/

theorem emitOK_bom {g : Comp.Gen Map} (m : Option Nat) : EmitOK g ⟨[], [], Termin.bom m⟩ :=
  emitOK_of rfl (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj) (RegsIn.nil _)
    (by cases m <;> trivial) (by simp [defsOf]) (fun r hr => by simp [defsOf] at hr) (fun _ h => absurd h List.not_mem_nil)

theorem raw_bomb {miss : Option Nat} {g g' : Comp.Gen Map} {nex : Next S} (h : SIP X ρ lo g)
    (hb : (bomb miss : CM Map (Next S)) g = some (nex, g')) :
    SIP X ρ lo g' ∧ nex.laz.ned = Need.none ∧ (∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) ∧
      (∀ r, ¬ LiveK g'.blocks K nex.th.there r) ∧ (∀ r, Defd g'.blocks r ↔ Defd g.blocks r) := by
  simp only [bomb] at hb
  obtain ⟨o, g1, h1, hb⟩ := bind_some hb
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨S1, rfl, e1, -, -⟩ := sip_emit h (emitOK_bom miss) h1
  refine ⟨S1, rfl, fun x hx => by rw [e1, get_put_ne (Nat.ne_of_lt hx)], fun r => ?_, fun r => ?_⟩
  · exact not_liveK_bom (by rw [e1]; exact get_put_self)
  · rw [e1, defd_put (h.none (Nat.le_refl _))]; simp [blockDefs]

theorem emitOK_don {g : Comp.Gen Map} {r : Nat} (hr : r < g.re) : EmitOK g ⟨[], [], Termin.don r⟩ :=
  emitOK_of rfl (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj) (RegsIn.nil _)
    hr (by simp [defsOf]) (fun r hr => by simp [defsOf] at hr) (fun _ h => absurd h List.not_mem_nil)

/-- A block `imm n r, don r` for a fresh `r`. -/
theorem emitOK_immDon {g : Comp.Gen Map} {r : Nat} {n : Noun} (h : SIP X ρ lo g) (hr : r < g.re)
    (hn : ¬ Defd g.blocks r) : EmitOK g ⟨[], [Pole.imm n r], Termin.don r⟩ :=
  emitOK_of rfl (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj)
    (regsIn_one (fun x hx => by simp [Comp.poleRegs] at hx; omega)) hr (by simp [defsOf, aliasDst])
    (fun r' hr' => by simp [defsOf, aliasDst] at hr'; subst hr'; exact hn) (fun op hop => by simp at hop; subst hop; rfl)

theorem liveK_immDon {bl : Map Blob} {k : Nat} {r : Nat} {n : Noun}
    (hk : HoonMap.get bl k = some ⟨[], [Pole.imm n r], Termin.don r⟩) {x : Nat} : ¬ LiveK bl K k x := by
  intro h
  obtain ⟨b, hb, hr⟩ := liveK_cases h
  rw [hk] at hb; cases hb
  rcases hr with ⟨_, hr⟩ | ⟨j, hj, _⟩
  · simp only [OpsRF, reads_imm, false_or, defsOf, List.filterMap_cons, aliasDst, List.filterMap_nil,
      List.mem_singleton, finRegs] at hr
    rcases hr with ⟨_, hr⟩ | ⟨hn, hr⟩
    · exact hr
    · exact hn hr
  · simp [getJmps] at hj

theorem live_immDon {bl : Map Blob} {k : Nat} {r : Nat} {n : Noun}
    (hk : HoonMap.get bl k = some ⟨[], [Pole.imm n r], Termin.don r⟩) {x : Nat} : ¬ Live bl k x :=
  fun h => liveK_immDon (K := fun _ _ => False) hk (liveK_of_live h)

theorem raw_doneBlocks {g g' : Comp.Gen Map} {o0 o1 : Nat} (h : SIP X ρ lo g)
    (hd : (doneBlocks : CM Map (Nat × Nat)) g = some ((o0, o1), g')) :
    SIP X ρ lo g' ∧ g.re ≤ g'.re ∧ o0 = g.bo ∧ o1 = g.bo + 1 ∧ g'.bo = g.bo + 2 ∧
      (∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) ∧
      (∀ r, ¬ LiveK g'.blocks K o0 r) ∧ (∀ r, ¬ LiveK g'.blocks K o1 r) ∧
      (∀ r, Defd g'.blocks r → Defd g.blocks r ∨ (g.re ≤ r ∧ r < g'.re)) := by
  simp only [doneBlocks] at hd
  obtain ⟨r0, g1, h1, hd⟩ := bind_some hd
  obtain ⟨S1, rfl, q1, b1, o1'⟩ := sip_re h h1
  obtain ⟨r1, g2, h2, hd⟩ := bind_some hd
  obtain ⟨S2, rfl, q2, b2, o2'⟩ := sip_re S1 h2
  have nd1 : ¬ Defd g2.blocks g.re := fun d => by have := S2.defd_lt d; rw [b2, b1] at d; have := h.defd_lt d; omega
  obtain ⟨o0', g3, h3, hd⟩ := bind_some hd
  obtain ⟨S3, rfl, e3, q3, bo3⟩ := sip_emit S2 (emitOK_immDon S2 (by omega) nd1) h3
  have nd2 : ¬ Defd g3.blocks g1.re := fun d => by
    rw [e3, defd_put (S2.none (Nat.le_refl _))] at d
    rcases d with d | d
    · rw [b2, b1] at d; have := h.defd_lt d; omega
    · simp [blockDefs, defsOf, aliasDst] at d; omega
  obtain ⟨o1'', g4, h4, hd⟩ := bind_some hd
  obtain ⟨S4, rfl, e4, q4, bo4⟩ := sip_emit S3 (emitOK_immDon S3 (by omega) nd2) h4
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd
  have l3 : g3.bo = g.bo + 1 := by omega
  refine ⟨S4, by omega, by omega, by omega, by omega, fun x hx => ?_, fun r => liveK_immDon (n := A 0) (r := g.re) ?_,
    fun r => liveK_immDon (n := A 1) (r := g1.re) ?_, fun r d => ?_⟩
  · rw [e4, get_put_ne (by omega), e3, get_put_ne (by omega), b2, b1]
  · rw [e4, get_put_ne (by omega), e3, o2', o1']; exact get_put_self
  · rw [e4, l3]; exact get_put_self
  · rw [e4, defd_put (S3.none (Nat.le_refl _)), e3, defd_put (S2.none (Nat.le_refl _)), b2, b1] at d
    rcases d with (d | d) | d
    · exact Or.inl d
    · simp [blockDefs, defsOf, aliasDst] at d; exact Or.inr (by omega)
    · simp [blockDefs, defsOf, aliasDst] at d; exact Or.inr (by omega)

/-! ## `+simple-next` -/

theorem raw_simpleNext {goal : CGoal S} {g g' : Comp.Gen Map} {nex : Next S} (h : SIP X ρ lo g) (hj : GJ g.bo goal)
    (ha : GArgs goal) (hg : GoalIn g.re goal)
    (hs : (simpleNext goal : CM Map (Next S)) g = some (nex, g')) :
    SIP X ρ lo g' ∧ g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ nex.th.args = [] ∧ nex.th.there < g'.bo ∧
      (∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) ∧
      (∀ r, Defd g'.blocks r ↔ Defd g.blocks r) ∧
      (∀ r, LiveK g'.blocks K nex.th.there r → NMem nex.laz.ned r ∨ GLiveK g.blocks K goal r) ∧
      (∀ r, NMem nex.laz.ned r → GMem goal r ∨ (g.re ≤ r ∧ r < g'.re)) ∧
      (∀ r, GMem goal r → NMem nex.laz.ned r) := by
  cases goal with
  | next laz th =>
    simp only [simpleNext, pure_apply, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨h, Nat.le_refl _, Nat.le_refl _, ha, hj.2, fun _ _ => rfl, fun _ => Iff.rfl, fun r hr => ?_,
      fun r hr => Or.inl hr, fun r hr => hr⟩
    by_cases e : NMem laz.ned r
    · exact Or.inl e
    · exact Or.inr ⟨hr, e⟩
  | done =>
    simp only [simpleNext] at hs
    obtain ⟨r, g1, h1, hs⟩ := bind_some hs
    obtain ⟨S1, rfl, q1, b1, o1⟩ := sip_re h h1
    obtain ⟨o, g2, h2, hs⟩ := bind_some hs
    obtain ⟨S2, rfl, e2, q2, bo2⟩ := sip_emit S1 (emitOK_don (by omega)) h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨S2, by omega, by omega, rfl, by simp [jmp0]; omega, fun x hx => ?_, fun r => ?_, fun r hr => ?_,
      fun r hr => ?_, fun r hr => hr.elim⟩
    · rw [e2, get_put_ne (by omega), b1]
    · rw [e2, defd_put (S1.none (Nat.le_refl _)), b1]; simp [blockDefs]
    · have hk : HoonMap.get g2.blocks g1.bo = some ⟨[], [], Termin.don g.re⟩ := by rw [e2]; exact get_put_self
      obtain ⟨b, hb, hr'⟩ := liveK_cases hr
      simp only [jmp0] at hb
      rw [hk] at hb; cases hb
      rcases hr' with hr' | ⟨j, hj', _⟩
      · rw [blockRF_fin] at hr'; simp [finRegs] at hr'; exact Or.inl hr'
      · simp [getJmps] at hj'
    · simp [NMem] at hr; exact Or.inr (by omega)
  | pick z o =>
    simp only [GJ] at hj
    obtain ⟨⟨_, hz⟩, ⟨_, hoo⟩⟩ := hj
    simp only [simpleNext] at hs
    obtain ⟨r, g1, h1, hs⟩ := bind_some hs
    obtain ⟨S1, rfl, q1, b1, o1⟩ := sip_re h h1
    obtain ⟨o', g2, h2, hs⟩ := bind_some hs
    have E : EmitOK g1 ⟨[], [], Termin.brn g.re z o⟩ :=
      emitOK_of rfl (fun j hj' => by simp [getJmps] at hj'; rcases hj' with rfl | rfl; exact ha.1; exact ha.2)
        (fun j hj' => by simp [getJmps] at hj'; rcases hj' with rfl | rfl <;> omega) (RegsIn.nil _)
        (by simp [FinIn, JmpIn, ha.1, ha.2]; omega) (by simp [defsOf]) (fun r hr => by simp [defsOf] at hr)
        (fun _ h => absurd h List.not_mem_nil)
    obtain ⟨S2, rfl, e2, q2, bo2⟩ := sip_emit S1 E h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨S2, by omega, by omega, rfl, by simp [jmp0]; omega, fun x hx => ?_, fun r => ?_, fun r hr => ?_,
      fun r hr => ?_, fun r hr => hr.elim⟩
    · rw [e2, get_put_ne (by omega), b1]
    · rw [e2, defd_put (S1.none (Nat.le_refl _)), b1]; simp [blockDefs]
    · have he : ∀ x, x < g1.bo → HoonMap.get g2.blocks x = HoonMap.get g1.blocks x := fun x hx => by
        rw [e2, get_put_ne (by omega)]
      rcases liveK_unfoldP (by rw [e2]; exact get_put_self) (S1.below g1.bo) he
        (fun j hj' => by simp [getJmps] at hj'; rcases hj' with rfl | rfl <;> omega) hr with hr' | ⟨j, hj', hl, _⟩
      · simp [BlockRF, OpsRF, defsOf, finRegs, jmpRegs, ha.1, ha.2] at hr'; exact Or.inl hr'
      · rw [b1] at hl
        simp [getJmps] at hj'
        rcases hj' with rfl | rfl
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr hl)
    · simp [NMem] at hr; exact Or.inr (by omega)

/-! ## `+forl` -/

/-- **`+forl`**: the join `barg` with the parameter `r` hops to `o`, the two
branches put `0` and `1` into fresh registers and pass them. -/
theorem raw_forl {r o : Nat} {g g' : Comp.Gen Map} {z o' : Nat} (h : SIP X ρ lo g) (hr : r < g.re) (hn : ¬ Defd g.blocks r)
    (ho : o < g.bo) (hf : forl r o g = some ((z, o'), g')) :
    SIP X ρ lo g' ∧ g'.re = g.re + 2 ∧ g'.bo = g.bo + 3 ∧ z = g.bo + 1 ∧ o' = g.bo + 2 ∧
      (∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) ∧
      (∀ x, LiveK g'.blocks K z x → x ≠ r ∧ LiveK g.blocks K o x) ∧ (∀ x, LiveK g'.blocks K o' x → x ≠ r ∧ LiveK g.blocks K o x) ∧
      (∀ x, Defd g'.blocks x → Defd g.blocks x ∨ x = r ∨ (g.re ≤ x ∧ x < g.re + 2)) := by
  obtain ⟨hx, rfl⟩ := forl_eq hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  obtain ⟨g3, g4, h3, h4, h5⟩ := forl_steps r o g
  have S2 := sip_reg h (Nat.le_add_right g.re 2)
  have E3 : EmitOK { g with re := g.re + 2 } (forlJoin r o) :=
    { jd := fun j hj => by simp [forlJoin, getJmps] at hj; subst hj; simp [jmp0]; omega
      regs := ⟨fun x hx => by simp [forlJoin] at hx; show x < g.re + 2; omega, RegsIn.nil _, finIn_hop rfl⟩
      nd := by simp [forlJoin, blockDefs, defsOf]
      fresh := fun x hx => by simp [forlJoin, blockDefs, defsOf] at hx; subst hx; exact hn
      tr := fun _ h => absurd h List.not_mem_nil
      p1 := by simp [forlJoin]
      args := fun j hj x hx => by simp [forlJoin, getJmps] at hj; subst hj; simp [jmp0] at hx
      nup := fun j hj x hx => by simp [forlJoin, getJmps] at hj; subst hj; simp [jmp0] at hx }
  obtain ⟨S3, -, e3, q3, bo3⟩ := sip_emit S2 E3 h3
  dsimp only at q3 bo3 e3
  -- `if-0` and `if-1`: one register `x` in `[re, re + 2)` passed to `barg`
  have side : ∀ (v x : Nat) (gA : Comp.Gen Map), gA.re = g.re + 2 → g.bo < gA.bo → g.re ≤ x → x < g.re + 2 →
      ¬ Defd gA.blocks x → HoonMap.get gA.blocks g.bo = some (forlJoin r o) →
      (∀ z bz, HoonMap.get gA.blocks z = some bz → z < g.bo → HoonMap.get g.blocks z = some bz) →
      EmitOK gA (forlSide v x g.bo) := fun v x gA hre hbo h0 h1 hfr hj hold =>
    { jd := fun j hj => by simp [forlSide, getJmps] at hj; subst hj; exact hbo
      regs := ⟨fun y hy => by simp [forlSide] at hy,
        regsIn_one (fun y hy => by simp [forlSide, Comp.poleRegs] at hy; omega), by simp [forlSide, FinIn, JmpIn]; omega⟩
      nd := by simp [forlSide, blockDefs, defsOf, aliasDst]
      fresh := fun y hy => by simp [forlSide, blockDefs, defsOf, aliasDst] at hy; subst hy; exact hfr
      tr := fun op hop => by simp [forlSide] at hop; subst hop; rfl
      p1 := by simp [forlSide]
      args := fun j hj y hy z bz hz hzj w hw => by
        simp [forlSide, getJmps] at hj; subst hj; simp at hy hzj; subst hy
        rw [get_put_ne (by omega)] at hz
        rcases Nat.lt_or_eq_of_le hzj with hzj | rfl
        · have := (h.regs z bz (hold z bz hz hzj)).1 w hw; omega
        · rw [hj] at hz; cases hz; simp [forlJoin] at hw; omega
      nup := fun j hj y hy => by
        simp [forlSide, getJmps] at hj; subst hj
        rintro ⟨bb, j', hz, hf, hlt⟩
        rw [hj] at hz; cases hz; injection hf with hf; subst hf; simp [jmp0] at hlt; omega }
  have hb3 : HoonMap.get g3.blocks g.bo = some (forlJoin r o) := by rw [e3]; exact get_put_self
  obtain ⟨S4, -, e4, q4, bo4⟩ := sip_emit S3 (side 0 g.re g3 q3 (by omega) (Nat.le_refl _) (by omega)
    (fun d => by
      rw [e3, defd_put (S2.none (Nat.le_refl _))] at d
      rcases d with d | d
      · have := h.defd_lt d; omega
      · simp [forlJoin, blockDefs, defsOf] at d; omega) hb3
    (fun z bz hz hlt => by rwa [e3, get_put_ne (by omega)] at hz)) h4
  obtain ⟨S5, -, e5, -, -⟩ := sip_emit S4 (side 1 (g.re + 1) g4 (q4.trans q3) (by omega) (by omega) (by omega)
    (fun d => by
      rw [e4, defd_put (S3.none (by omega)), e3, defd_put (S2.none (Nat.le_refl _))] at d
      rcases d with (d | d) | d
      · have := h.defd_lt d; omega
      · simp [forlJoin, blockDefs, defsOf] at d; omega
      · simp [forlSide, blockDefs, defsOf, aliasDst] at d)
    (by rw [e4, get_put_ne (by omega)]; exact hb3)
    (fun z bz hz hlt => by rwa [e4, get_put_ne (by omega), e3, get_put_ne (by omega)] at hz)) h5
  -- what is live at `if-0` / `if-1` is live at `o` through `barg`, `r` killed
  have eb : (forlEnd r o g).blocks = forlBlocks r o g := forlEnd_blocks h.drop
  have below : ∀ x, x < g.bo → HoonMap.get (forlEnd r o g).blocks x = HoonMap.get g.blocks x := fun x hx => forlEnd_lt hx
  have liveBarg : ∀ x, LiveK (forlEnd r o g).blocks K g.bo x → x ≠ r ∧ LiveK g.blocks K o x := fun x hl => by
    rcases liveK_unfoldP (by rw [eb]; exact forlBlocks_join r o g) (h.below g.bo) below
      (fun j hj => by simp [forlJoin, getJmps] at hj; subst hj; simp [jmp0]; omega) hl with hr' | ⟨j, hj, hl', hn'⟩
    · simp [forlJoin, BlockRF, OpsRF, defsOf, finRegs, jmpRegs, jmp0] at hr'
    · simp [forlJoin, getJmps] at hj; subst hj
      exact ⟨fun e => hn' (by simp [forlJoin, blockDefs, e]), hl'⟩
  have liveIf : ∀ (k v x : Nat), HoonMap.get (forlEnd r o g).blocks k = some (forlSide v x g.bo) →
      ∀ y, LiveK (forlEnd r o g).blocks K k y → y ≠ r ∧ LiveK g.blocks K o y := fun k v x hk y hl => by
    obtain ⟨b, hb, hr'⟩ := liveK_cases hl
    rw [hk] at hb; cases hb
    rcases hr' with hr' | ⟨j, hj, hl', _⟩
    · simp [forlSide, BlockRF, OpsRF, reads_imm, defsOf, aliasDst, finRegs, jmpRegs] at hr'
    · simp [forlSide, getJmps] at hj; subst hj; exact liveBarg y hl'
  refine ⟨S5, rfl, rfl, rfl, rfl, below, liveIf _ 0 g.re (by rw [eb]; exact forlBlocks_side0 r o g),
    liveIf _ 1 (g.re + 1) (by rw [eb]; exact forlBlocks_side1 r o g), fun x d => ?_⟩
  rw [e5, defd_put (S4.none (by omega)), e4, defd_put (S3.none (by omega)), e3, defd_put (S2.none (Nat.le_refl _))] at d
  rcases d with ((d | d) | d) | d
  · exact Or.inl d
  · simp [forlJoin, blockDefs, defsOf] at d; exact Or.inr (Or.inl d)
  · simp [forlSide, blockDefs, defsOf, aliasDst] at d; exact Or.inr (Or.inr (by omega))
  · simp [forlSide, blockDefs, defsOf, aliasDst] at d; exact Or.inr (Or.inr (by omega))

end Raw
end SkaModel
end Formalization
