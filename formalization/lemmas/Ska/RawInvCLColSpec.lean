import lemmas.Ska.RawInvCLForl

/-!
# The run-level liveness with calls: the spec of `+collapse-lazy-atom`

README Gaps 14 (b), track D.

* `CW r B C0 g`: the state invariant of the walk of `+collapse-lazy-atom`
  from a state with `re = B` and `cond = C0`: every block's registers below
  `re`, no key of `cond` defined, `r` neither defined nor a key, every key
  of `cond` below `re` and either a key of `C0` or a new one from `B` on
  standing for `r`.
* `cw_src`, `cw_addOps`: the source step (`r` or a fresh proxy of `r`) and
  `+add-ops` keep it (the walk of `+kern` uses them); **`colWalk_cw`**: the
  walk of `+collapse-lazy-atom`, from its records (`CollapseSpec.lean`),
  keeps it when every call's need is old and names no key, and only a call
  at `there` asks `r`.
* **`collapseSpecL`**: the spec `CollapseSpecL`, from `collapse_spec` (the
  head's four cases, then `IL` of "`r` at `there`" by `colWalk_cw`, the
  liveness by `colWalk_kill`, `colOpsAt_reads` and `liveK_walkR`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The state invariant of the walk of `+collapse-lazy-atom`.** -/
structure CW (r B : Nat) (C0 : Map (Nat × List Nat)) (g : Comp.Gen Map) : Prop where
  drop : g.drop = false
  le : B ≤ g.re
  rlt : r < B
  clt : CondLt g
  regs : ∀ k b, HoonMap.get g.blocks k = some b → BlobIn (· < g.re) b
  nokey : ∀ y, Defd g.blocks y → HoonMap.get g.cond y = Option.none
  rdef : ¬ Defd g.blocks r
  rkey : HoonMap.get g.cond r = Option.none
  keys : ∀ k v, HoonMap.get g.cond k = some v → HoonMap.get C0 k = some v ∨ (v.1 = r ∧ B ≤ k)

theorem CW.old {r B : Nat} {C0 : Map (Nat × List Nat)} {g : Comp.Gen Map} (h : CW r B C0 g) {y : Nat}
    (hy : y < B) (h0 : HoonMap.get C0 y = Option.none) : HoonMap.get g.cond y = Option.none := by
  cases e : HoonMap.get g.cond y with
  | none => rfl
  | some v =>
    rcases h.keys y v e with h1 | h1
    · rw [h0] at h1; cases h1
    · omega

theorem cw_re {r B : Nat} {C0 : Map (Nat × List Nat)} {g : Comp.Gen Map} (h : CW r B C0 g) {k : Nat}
    (hk : g.re ≤ k) : CW r B C0 ({ g with re := k } : Comp.Gen Map) :=
  ⟨h.drop, Nat.le_trans h.le hk, h.rlt, fun k' v e => Nat.lt_of_lt_of_le (h.clt k' v e) hk,
    fun k' b hb => (h.regs k' b hb).mono fun _ hx => Nat.lt_of_lt_of_le hx hk, h.nokey, h.rdef, h.rkey, h.keys⟩

/-- **The source step keeps `CW`**: `r` itself, or a fresh proxy of `r`. -/
theorem cw_src {r B o oLaz src : Nat} {C0 : Map (Nat × List Nat)} {g g' : Comp.Gen Map} (hW : CW r B C0 g)
    (h : (if oLaz = o then pure r else proxy r oLaz : CM Map Nat) g = some (src, g')) :
    CW r B C0 g' ∧ g'.blocks = g.blocks ∧ src < g'.re ∧ g.re ≤ g'.re ∧
      (∀ y, y < g.re → HoonMap.get g'.cond y = HoonMap.get g.cond y) ∧ (oLaz = o → src = r) := by
  have hd : g.drop = false := hW.drop
  split at h
  · rename_i e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hW, rfl, by have := hW.rlt; have := hW.le; omega, Nat.le_refl _, fun _ _ => rfl, fun _ => rfl⟩
  · rename_i e
    unfold proxy at h
    dsimp only at h
    simp only [hd, Bool.false_eq_true, if_false] at h
    obtain ⟨tag, -, e'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    have hput : ∀ y, HoonMap.get (HoonMap.put g.cond g.re (r, tag)) y =
        if y = g.re then some (r, tag) else HoonMap.get g.cond y := fun y => HoonMap.get_put ..
    have hrl : r < g.re := Nat.lt_of_lt_of_le hW.rlt hW.le
    refine ⟨⟨rfl, Nat.le_succ_of_le hW.le, hW.rlt, fun k v hk => ?_, fun k b hb => ?_, fun y hy => ?_,
      hW.rdef, ?_, fun k v hk => ?_⟩, rfl, Nat.lt_succ_self _, Nat.le_succ _, fun y hy => ?_,
      fun h => absurd h e⟩
    · change HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = some v at hk
      show k < g.re + 1
      rw [hput] at hk
      split at hk
      · omega
      · exact Nat.lt_succ_of_lt (hW.clt k v hk)
    · exact (hW.regs k b hb).mono fun _ hx => Nat.lt_succ_of_lt hx
    · show HoonMap.get (HoonMap.put g.cond g.re (r, tag)) y = Option.none
      have := defd_lt hW.regs hy
      rw [hput, if_neg (by omega)]
      exact hW.nokey y hy
    · show HoonMap.get (HoonMap.put g.cond g.re (r, tag)) r = Option.none
      rw [hput, if_neg (by omega)]
      exact hW.rkey
    · change HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = some v at hk
      rw [hput] at hk
      split at hk
      · rename_i ek
        cases hk
        exact Or.inr ⟨rfl, by have := hW.le; omega⟩
      · exact hW.keys k v hk
    · show HoonMap.get (HoonMap.put g.cond g.re (r, tag)) y = _
      rw [hput, if_neg (by omega)]

/-- **`+add-ops` keeps `CW`** when its ops mention registers below `re` and
define no key and not `r`. -/
theorem cw_addOps {r B x : Nat} {C0 : Map (Nat × List Nat)} {A : List Pole} {g g' : Comp.Gen Map}
    (hW : CW r B C0 g) (hA : ∀ p ∈ A, ∀ y ∈ Comp.poleRegs p, y < g.re)
    (hD : ∀ y ∈ defsOf A, HoonMap.get g.cond y = Option.none ∧ y ≠ r)
    (h : addOps x A g = some ((), g')) : CW r B C0 g' := by
  obtain ⟨⟨-, hdr, -, hre, -, -⟩, hc, hP⟩ := addOps_step hW.drop h
  have hdef : ∀ y, Defd g'.blocks y → Defd g.blocks y ∨ y ∈ defsOf A := by
    intro y hy
    obtain ⟨k, b, hb, hm⟩ := (defd_prep hP).mp hy
    rcases hm with hm | hm
    · exact Or.inl (defd_iff.mpr ⟨k, b, hb, hm⟩)
    · split at hm
      · exact Or.inr hm
      · simp [defsOf] at hm
  refine ⟨hdr.trans hW.drop, Nat.le_trans hW.le hre, hW.rlt, fun k v hk => ?_, fun k b hb => ?_, fun y hy => ?_,
    fun hy => ?_, by rw [hc]; exact hW.rkey, fun k v hk => by rw [hc] at hk; exact hW.keys k v hk⟩
  · rw [hc] at hk; exact Nat.lt_of_lt_of_le (hW.clt k v hk) hre
  · rw [hP k] at hb
    obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp hb
    have B0 := (hW.regs k b0 h0).mono fun x hx => Nat.lt_of_lt_of_le hx hre
    refine ⟨B0.1, ?_, B0.2.2⟩
    show RegsIn _ ((if k = x then A else []) ++ b0.body)
    refine RegsIn.append ?_ B0.2.1
    split
    · exact fun p hp y hy => Nat.lt_of_lt_of_le (hA p hp y hy) hre
    · exact RegsIn.nil _
  · rw [hc]
    rcases hdef y hy with h | h
    · exact hW.nokey y h
    · exact (hD y h).1
  · rcases hdef r hy with h | h
    · exact hW.rdef h
    · exact (hD r h).2 rfl

/-- **The walk of `+collapse-lazy-atom` keeps `CW`**, from its records (`CollapseSpec.lean`), when
every call's need is old and names no key of `C0`, and only a call at `there` asks `r`. -/
theorem colWalk_cw {r there B : Nat} {C0 : Map (Nat × List Nat)} {g g' : Comp.Gen Map} {vs : List (ColV S)}
    (W : ColWalk r there g g' vs) (hW : CW r B C0 g)
    (hs : ∀ v ∈ vs, ∀ y, NMem v.s.ned y → y < B ∧ HoonMap.get C0 y = Option.none)
    (hr : ∀ v ∈ vs, NMem v.s.ned r → v.o = there) : CW r B C0 g' := by
  have R := W.rng
  have := hW.le
  have := hW.rlt
  have hdef : ∀ y, Defd g'.blocks y → Defd g.blocks y ∨ (HoonMap.get g'.cond y = Option.none ∧ y ≠ r) := by
    intro y hy
    obtain ⟨k, b, hb, hm | hm⟩ := (defd_prep (P := fun k => colOpsAt r k vs) W.blocks).mp hy
    · exact Or.inl (defd_iff.mpr ⟨k, b, hb, hm⟩)
    obtain ⟨op, hop, ed⟩ := mem_defsOf.mp hm
    obtain ⟨v, hv, -, hpv⟩ := colOpsAt_mem hop
    obtain ⟨hp, hn, hsrc⟩ := defsOf_colOps.mp (mem_defsOf.mpr ⟨op, hpv, ed⟩)
    have := R.2 v hv
    right
    rcases ((W.vis v hv).sureOK ({ g with re := v.lo } : Comp.Gen Map) rfl).mem y hn with h | ⟨h1, h2⟩
    · obtain ⟨hyB, hC⟩ := hs v hv y h
      refine ⟨by rw [W.cond_lt (by omega)]; exact hW.old hyB hC, ?_⟩
      rintro rfl
      rcases (W.vis v hv).src with ⟨e, -, -⟩ | ⟨h3, -⟩
      · rw [hsrc e.symm] at hp; simp [colPut] at hp
      · exact h3 (hr v hv h)
    · simp only at h1 h2
      refine ⟨?_, by omega⟩
      rw [W.cond_look hv h1 h2]
      cases e : HoonMap.get g.cond y with
      | none => rfl
      | some u => have := hW.clt y u e; omega
  refine ⟨W.drop.trans hW.drop, by omega, hW.rlt, fun k u hk => ?_, fun k b hb => ?_, fun y hy => ?_,
    fun hy => ?_, by rw [W.cond_lt (by omega)]; exact hW.rkey, fun k u hk => ?_⟩
  · rcases W.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · rw [e] at hk; exact Nat.lt_of_lt_of_le (hW.clt k u hk) W.le
    · have := ((W.vis v hv).proxied h1 h2).2.1; have := R.2 v hv; omega
  · obtain ⟨b0, h0, rfl⟩ := W.back hb
    have B0 := (hW.regs k b0 h0).mono fun _ hx => Nat.lt_of_lt_of_le hx W.le
    exact ⟨B0.1, (W.regsP (P := (· < g'.re)) (by omega) (fun v hv y hy => by have := (hs v hv y hy).1; omega)
      (fun _ _ h => h) k).append B0.2.1, B0.2.2⟩
  · rcases hdef y hy with h | h
    · rw [W.cond_lt (defd_lt hW.regs h)]; exact hW.nokey y h
    · exact h.1
  · rcases hdef r hy with h | h
    · exact hW.rdef h
    · exact h.2 rfl
  · rcases W.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · rw [e] at hk; exact hW.keys k u hk
    · obtain ⟨-, -, tag, -, h6⟩ := (W.vis v hv).proxied h1 h2
      rw [h6] at hk; cases hk
      exact Or.inr ⟨rfl, by have := R.2 v hv; omega⟩

/-- `entries` read only the forks and the bonds. -/
theorem entries_mkSure (s : Sure S) (laz : Lazy S) : entries (mk s laz.fork laz.bond) = entries laz := by
  cases laz; rfl

/-- **The spec of `+collapse-lazy-atom`**, from `collapse_spec`: the head's four cases, then the
walk's records keep `CW` (`colWalk_cw`), and the liveness through the walk by `liveK_walkR`. -/
theorem collapseSpecL : CollapseSpecL S Map := by
  intro K laz th g0 g1 r there hI h
  have hd : g0.drop = false := hI.ats.1
  obtain ⟨hth, hap, hent⟩ := (hI.goal : GoalL g0 (CGoalL.next laz th))
  obtain ⟨bt, hbt, hpt, targs⟩ := hth
  obtain ⟨A1, KP1, hfr⟩ := (ht_collapse (⟨laz, th⟩ : NextL S)).run g0 _ g1 hI.ats ⟨bt, hbt, hpt, targs⟩ h
  have hroot : ∀ y, NMem laz.sure.ned y → y < g0.re ∧ ¬ Defd g0.blocks y := (hent _ (List.mem_cons_self ..)).2.2
  have hents : ∀ e ∈ entries laz, ∀ y, NMem e.2.sure.ned y → y < g0.re :=
    fun e he y hy => ((hent e (List.mem_cons_of_mem _ he)).2.2 y hy).1
  have hER := hI.entry_regs (o := th.there)
  obtain ⟨-, ⟨-, he, -⟩ | ⟨-, ned, k, r', there', gb, ha, hga, HH, -, hW⟩⟩ := collapse_spec h
  · cases he
  cases ha
  have L := sureRequireLook_spec hga
  have hk : g0.re ≤ k := L.le
  have hr0 : ∀ y, NMem ned y → y < k ∧ (NMem laz.sure.ned y ∨ g0.re ≤ y) := fun y hm => by
    rcases L.mem y hm with h | h
    · exact ⟨Nat.lt_of_lt_of_le (hroot y h).1 hk, Or.inl h⟩
    · exact ⟨h.2, Or.inr h.1⟩
  -- the head: `r`, and `there` the goal's or a new block `[%bom ~]`
  obtain ⟨R, hR, Pr, Pold, HB⟩ : ∃ R, k ≤ R ∧ r < R ∧ (NMem laz.sure.ned r ∨ g0.re ≤ r) ∧
      ((gb = { g0 with re := R } ∧ there = th.there ∧ ∀ y, NMem laz.sure.ned y → y = r) ∨
        (gb = ({ g0 with re := R } : Comp.Gen Map).emitted ⟨[], [], Termin.bom Option.none⟩ ∧ there = g0.bo)) := by
    cases ned with
    | this r0 =>
      obtain ⟨rfl, rfl, rfl⟩ := HH
      exact ⟨k, Nat.le_refl _, (hr0 _ rfl).1, (hr0 _ rfl).2, Or.inl ⟨rfl, rfl, fun y hy => sureRequireLook_keeps hga hy⟩⟩
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := HH
      exact ⟨_, Nat.le_succ _, Nat.lt_succ_self _, Or.inr hk,
        Or.inl ⟨rfl, rfl, fun y hy => (sureRequireLook_keeps hga hy).elim⟩⟩
    | pair p q =>
      obtain ⟨rfl, rfl, rfl⟩ := HH
      exact ⟨_, Nat.le_succ _, Nat.lt_succ_self _, Or.inr hk, Or.inr ⟨rfl, rfl⟩⟩
    | both r0 p q =>
      obtain ⟨rfl, rfl, rfl⟩ := HH
      exact ⟨k, Nat.le_refl _, (hr0 _ (Or.inl rfl)).1, (hr0 _ (Or.inl rfl)).2, Or.inr ⟨rfl, rfl⟩⟩
  have P : gb.drop = false ∧ gb.cond = g0.cond ∧ gb.re = R ∧
      (∀ k b, HoonMap.get gb.blocks k = some b → BlobIn (· < gb.re) b) ∧ (∀ y, Defd gb.blocks y → Defd g0.blocks y) ∧
      (∀ x, x < g0.bo → HoonMap.get (unpM gb) x = HoonMap.get (unpM g0) x) ∧
      ((there = th.there ∧ ∀ y, NMem laz.sure.ned y → y = r) ∨
        (∃ b, HoonMap.get (unpM gb) there = some b ∧ (∀ y, ¬ BlockRF b y) ∧ getJmps b.fin = [])) := by
    have hreg : ∀ k b, HoonMap.get g0.blocks k = some b → BlobIn (· < R) b :=
      fun k b hb => (hI.regs k b hb).mono fun _ hx => Nat.lt_of_lt_of_le hx (Nat.le_trans hk hR)
    rcases HB with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl⟩
    · exact ⟨hd, rfl, rfl, hreg, fun y hy => hy, fun _ _ => rfl, Or.inl ⟨rfl, hs⟩⟩
    have hdR : ({ g0 with re := R } : Comp.Gen Map).drop = false := hd
    refine ⟨hd, rfl, rfl, fun k b hb => ?_, fun y hy => ?_, fun x hx => (unpM_emitted_lt hdR _ hx).trans rfl,
      Or.inr ⟨_, unpM_emitted_self hdR _, fun y hy => ?_, rfl⟩⟩
    · rw [em_get hdR] at hb
      split at hb
      · cases hb; exact blobIn_nil_fin trivial
      · exact hreg k b hb
    · rcases (defd_put (b := (⟨[], [], Termin.bom Option.none⟩ : Blob)) hI.ats.free (r := y)).mp
        (by simpa [Gen.emitted, hd] using hy) with e | e
      · exact e
      · simp [blockDefs] at e
    · obtain ⟨-, hy | ⟨-, hy⟩⟩ := hy
      · simp [renBlob, OpsRF] at hy
      · simp [renBlob, renFin, finRegs] at hy
  obtain ⟨Pd, Pc, rfl, Preg, Pdef, Pun, Plive⟩ := P
  have Pre : g0.re ≤ gb.re := Nat.le_trans hk hR
  have hkey0 : HoonMap.get gb.cond r = Option.none := by
    rw [Pc]
    rcases Pold with h | h
    · exact (hER _ (List.mem_cons_self ..) r h).2
    · exact hI.cond_ge h
  -- the walk keeps `CW`
  obtain ⟨vs, hvs, W⟩ := hW Pd
  obtain ⟨v0, vs, rfl, ho, hs0, -, hall, hback⟩ := colRecs hvs
  have W0 : CW r gb.re gb.cond gb := by
    refine ⟨Pd, Nat.le_refl _, Pr, fun k v hk => ?_, Preg, fun y hy => ?_, fun hy => ?_, hkey0,
      fun k v hk => Or.inl hk⟩
    · rw [Pc] at hk; exact Nat.lt_of_lt_of_le (hI.cond_lt k v hk) Pre
    · rw [Pc]
      cases e : HoonMap.get g0.cond y with
      | none => rfl
      | some v => exact absurd (Pdef y hy) (hI.cond y v e).2.1
    · rcases Pold with h | h
      · exact (hroot r h).2 (Pdef r hy)
      · have := defd_lt hI.regs (Pdef r hy); omega
  have W1 : CW r gb.re gb.cond g1 := by
    refine colWalk_cw W W0 (fun v hv y hy => ?_) (fun v hv hm => ?_)
    · rcases List.mem_cons.mp hv with rfl | hv
      · rw [hs0] at hy
        have e : y = r := hy
        subst e; exact ⟨Pr, hkey0⟩
      · obtain ⟨e, he, -, es⟩ := hback v hv
        rw [es] at hy
        exact ⟨Nat.lt_of_lt_of_le (hents e he y hy) Pre, by rw [Pc]; exact (hER e (List.mem_cons_of_mem _ he) y hy).2⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ho
      · obtain ⟨e, he, -, es⟩ := hback v hv
        rw [es] at hm
        rcases Pold with h | h
        · exact ((List.pairwise_cons.mp hap).1 e he r h hm).elim
        · have := hents e he r hm; omega
  have hre1 : gb.re ≤ g1.re := W.le
  have hfr' : Fresh g1 (jmp0 there) := hfr r there rfl
  refine ⟨⟨A1, W1.regs, fun k v hk => ?_, hI.kvan.mono KP1.2.1, hfr', ?_, fun e he => ?_⟩, ?_⟩
  · refine ⟨W1.clt k v hk, fun hdk => ?_, fun hg => ?_, ?_, ?_⟩
    · rw [W1.nokey k hdk] at hk; cases hk
    · have e : k = r := gregL_ofSure.mp hg
      subst e; rw [W1.rkey] at hk; cases hk
    · rcases W1.keys k v hk with h | ⟨h, -⟩
      · rw [Pc] at h; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hI.cond k v h).2.2.2.1 Pre) hre1
      · rw [h]; exact Nat.lt_of_lt_of_le Pr hre1
    · rcases W1.keys k v hk with h | ⟨h, -⟩
      · rw [Pc] at h
        obtain ⟨-, -, -, k4, k5⟩ := hI.cond k v h
        exact W1.old (Nat.lt_of_lt_of_le k4 Pre) (by rw [Pc]; exact k5)
      · rw [h]; exact W1.rkey
  · rw [entries_ofSure]; exact List.pairwise_singleton _ _
  · rw [entries_ofSure, List.mem_singleton] at he
    subst he
    obtain ⟨b, hb, hp, -⟩ := hfr'
    refine ⟨⟨b, hb, hp⟩, trivial, fun y hy => ?_⟩
    have e : y = r := hy
    subst e
    exact ⟨Nat.lt_of_lt_of_le Pr hre1, W1.rdef⟩
  -- the liveness
  intro y hl
  have hyr : y ≠ r := by
    intro e; subst e
    cases hl with
    | here _ _ hk => exact hk (Or.inr (lazK_ofSure.mpr ⟨rfl, rfl⟩))
    | next _ _ _ _ hk => exact hk (Or.inr (lazK_ofSure.mpr ⟨rfl, rfl⟩))
  have hl2 := liveK_walkR (R0 := r) (P := fun k => colOpsAt r k (v0 :: vs)) W.blocks (fun x hx => W.cond_lt hx)
    Preg (fun k x hx => by
      obtain ⟨v, hv, -, hp, rfl⟩ := colOpsAt_reads hx
      rcases W.src hv hp with e | ⟨-, -, e⟩
      · rw [e]; exact unproxy_none W1.rkey
      · exact e) hyr hl
  rcases Plive with ⟨rfl, hroot'⟩ | ⟨b, hb, hrf, hj⟩
  · refine ((liveK_frameP hI.downU Pun (hI.lab hbt)).mp hl2).mono_r fun x hx => ?_
    rcases hx with hk | ⟨e, he, ex, hm⟩
    · exact Or.inl (Or.inl hk)
    rcases List.mem_cons.mp he with rfl | he
    · exact (hyr (hroot' y hm)).elim
    obtain ⟨w, hw, wo, ws⟩ := hall e he
    rcases colWalk_kill W (List.mem_cons_of_mem _ hw) (ws ▸ hm) with (h | h) | h
    · exact (hyr h).elim
    · have := hents e he y hm; omega
    · refine Or.inr ?_
      rw [defsOf_ren]
      refine List.mem_map.mpr ⟨y, ex ▸ wo ▸ h, unproxy_none ?_⟩
      exact W1.old (Nat.lt_of_lt_of_le (hents e he y hm) Pre)
        (by rw [Pc]; exact (hER e (List.mem_cons_of_mem _ he) y hm).2)
  · exact (liveK_dead hb hrf hj y hl2).elim

end Raw
end SkaModel
end Formalization
