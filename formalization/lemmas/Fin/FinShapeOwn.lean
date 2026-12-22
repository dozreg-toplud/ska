import lemmas.Fin.FinShapeDesc

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Ownership of the soft labels through the arms (track FIN, run thirteen, tasks 1 and 2)

A soft label is the label of ONE entry among the needs alive at once: the gates of `+into`, `+split`, `+from`
retire the label of a soft entry they run over (`+soft-end`), and `+copy` crashes at a soft label that both needs
hold.  The step laws ask it (`hnd` of `into_rel`, `split_rel`, `from_rel`); this file hands it back.

* `Own sofp L`: no soft label is the label of two entries of `L` (counted, so the order of `L` does not matter);
  `own_pairwise`: the form the step laws ask.
* `own_step`: THE FRAME OF OWNERSHIP.  An arm that ran over the entries `z` with the frame `Frm`, whose entries
  made are each at a new label or at a label that is no soft label, with no new label twice, keeps the ownership
  together with any other entries `K` alive (below `bo-gen`), and the labels of `K` name what they named.
* `spin_lab`: the two facts on the entries made, for a spin whose gate makes them (`GateLab`); `gateLab_into`,
  `gateLab_split`: the gates of `+into` and `+split` do (the pieces of one `+soft-into` / `+soft-split` are at
  labels made one after another, `Mk.st`).
* **`into_own`, `split_own`, `from_own`, `copy_own`**: the four arms keep ownership, with the frame over `K`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- **Ownership**: a soft label is the label of at most one entry of the list. -/
def Own (sofp : TM SoftPart) (L : List (LazyEnt LS)) : Prop :=
  ∀ lb p, HoonMap.get sofp lb = some p → (L.map (·.o)).count lb ≤ 1

theorem Own.sub {sofp : TM SoftPart} {L L' : List (LazyEnt LS)} (h : Own sofp L)
    (hc : ∀ lb, (L'.map (·.o)).count lb ≤ (L.map (·.o)).count lb) : Own sofp L' :=
  fun lb p hp => Nat.le_trans (hc lb) (h lb p hp)

theorem Own.right {sofp : TM SoftPart} {A B : List (LazyEnt LS)} (h : Own sofp (A ++ B)) : Own sofp B :=
  h.sub fun lb => by rw [List.map_append, List.count_append]; omega

theorem Own.left {sofp : TM SoftPart} {A B : List (LazyEnt LS)} (h : Own sofp (A ++ B)) : Own sofp A :=
  h.sub fun lb => by rw [List.map_append, List.count_append]; omega

/-- The form the step laws ask: two entries at one label are at no soft label. -/
theorem own_pairwise {sofp : TM SoftPart} : ∀ (L : List (LazyEnt LS)), Own sofp L →
    L.Pairwise (fun x y => x.o = y.o → HoonMap.get sofp x.o = Option.none)
  | [], _ => List.Pairwise.nil
  | x :: L, h => by
    refine List.pairwise_cons.2 ⟨fun y hy e => ?_, own_pairwise L (Own.right (A := [x]) h)⟩
    cases hs : HoonMap.get sofp x.o with
    | none => rfl
    | some p =>
      have h1 := h x.o p hs
      simp only [List.map_cons, List.count_cons_self] at h1
      have h2 : 0 < (L.map (·.o)).count x.o := List.count_pos_iff.2 (List.mem_map.2 ⟨y, hy, e.symm⟩)
      omega

/-- **The frame of ownership.** -/
theorem own_step {z res K : List (LazyEnt LS)} {st st' : GenSf TM} (hF : Frm z st st')
    (hO : Own st.sofp (z ++ K)) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (P1 : ∀ y ∈ res, st.g.bo ≤ y.o ∨ HoonMap.get st'.sofp y.o = Option.none)
    (P2 : ∀ lb, st.g.bo ≤ lb → (res.map (·.o)).count lb ≤ 1) :
    Own st'.sofp (res ++ K) ∧ ∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o := by
  constructor
  · intro lb p hp
    rw [List.map_append, List.count_append]
    by_cases hl : st.g.bo ≤ lb
    · have hk0 : (K.map (·.o)).count lb = 0 := List.count_eq_zero_of_not_mem (fun hm => by
        obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
        have e' : k.o = lb := e
        have := hK k hk
        omega)
      have := P2 lb hl
      omega
    · have hl' : lb < st.g.bo := Nat.lt_of_not_le hl
      have hr0 : (res.map (·.o)).count lb = 0 := List.count_eq_zero_of_not_mem (fun hm => by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        have e' : y.o = lb := e
        rcases P1 y hy with h | h
        · omega
        · rw [e', hp] at h; cases h)
      have hk1 : (K.map (·.o)).count lb ≤ 1 := by
        cases hs : HoonMap.get st.sofp lb with
        | none => rw [hF.non lb hl' hs] at hp; cases hp
        | some q =>
          have := hO lb q hs
          rw [List.map_append, List.count_append] at this
          omega
      omega
  · intro k hk
    by_cases hz : ∃ x ∈ z, x.o = k.o
    · obtain ⟨x, hx, e⟩ := hz
      cases hs : HoonMap.get st.sofp k.o with
      | none => exact hF.non k.o (hK k hk) hs
      | some q =>
        exfalso
        have := hO k.o q hs
        rw [List.map_append, List.count_append] at this
        have h1 : 0 < (z.map (·.o)).count k.o := List.count_pos_iff.2 (List.mem_map.2 ⟨x, hx, e⟩)
        have h2 : 0 < (K.map (·.o)).count k.o := List.count_pos_iff.2 (List.mem_map.2 ⟨k, hk, rfl⟩)
        omega
    · exact hF.old k.o (hK k hk) (fun x hx h => hz ⟨x, hx, h⟩)

/-! ## The spin of a gate that makes entries -/

/-- **What a gate does to the labels**: `bo-gen` does not go down, the soft labels stay below it, an old block
that was no soft label is none, and the entries made are at the label of the entry (which is no soft label) or at
new labels, none twice. -/
def GateLab (f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) : Prop :=
  ∀ (x : LazyEnt LS) (st st1 : GenSf TM) (b c : List (LazyEnt LS)), LabOK st → x.o < st.g.bo →
    (∀ p, HoonMap.get st.sofp x.o = some p → Pc (ndO x)) → f x st = some ((b, c), st1) →
    st.g.bo ≤ st1.g.bo ∧ LabOK st1 ∧
    (∀ lb, lb < st.g.bo → HoonMap.get st.sofp lb = Option.none → HoonMap.get st1.sofp lb = Option.none) ∧
    ((HoonMap.get st.sofp x.o = Option.none ∧ ∀ y ∈ b ++ c, y.o = x.o) ∨
      ((∀ lb, ((b ++ c).map (·.o)).count lb ≤ 1) ∧ ∀ y ∈ b ++ c, st.g.bo ≤ y.o ∧ y.o < st1.g.bo)) ∧
    ∀ y ∈ b ++ c, sureEmpty y.sure = false

theorem mem_entIf_o {o : Nat} {w : LazyWay} {t : Sure LS} {y : LazyEnt LS} (h : y ∈ entIf o w t) : y.o = o := by
  unfold entIf at h
  split at h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_singleton.1 h]

theorem mem_entIf_ne {o : Nat} {w : LazyWay} {t : Sure LS} {y : LazyEnt LS} (h : y ∈ entIf o w t) :
    sureEmpty y.sure = false := by
  unfold entIf at h
  split at h
  · exact absurd h List.not_mem_nil
  · rename_i hs
    rw [List.mem_singleton.1 h]
    simpa using hs

theorem gateLab_into (axe : Nat) : GateLab (intoEntS axe) := by
  intro x st st1 b c hlab hx hpc h
  cases hs : HoonMap.get st.sofp x.o with
  | none =>
    obtain ⟨sd, sr, g1, es, rfl, rfl, rfl⟩ := intoEntS_none hs h
    obtain ⟨_, hbo, _⟩ := intoSure_ord es
    refine ⟨Nat.le_of_eq hbo.symm, fun l q hq => by show l < g1.bo; rw [hbo]; exact hlab l q hq,
      fun lb _ hn => hn, Or.inl ⟨rfl, fun y hy => ?_⟩, fun y hy => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact mem_entIf_o hy
      · exact mem_entIf_o hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact mem_entIf_ne hy
      · exact mem_entIf_ne hy
  | some p =>
    have SO := softInto_blk hs hlab (hpc p hs) (intoEntS_some hs h)
    refine ⟨SO.bo, SO.lab, fun lb hl hn => ?_,
      Or.inr ⟨SO.nod, fun y hy => ⟨(SO.new y hy).2.1, (SO.new y hy).2.2.1⟩⟩, SO.nemp⟩
    rw [SO.old lb hl (fun e => by rw [e, hs] at hn; cases hn)]
    exact hn

theorem gateLab_split : GateLab splitEntS := by
  intro x st st1 b c hlab hx hpc h
  cases hs : HoonMap.get st.sofp x.o with
  | none =>
    obtain ⟨sd, sr, g1, es, rfl, rfl, rfl⟩ := splitEntS_none hs h
    obtain ⟨_, hbo, _⟩ := splitSure_ord es
    refine ⟨Nat.le_of_eq hbo.symm, fun l q hq => by show l < g1.bo; rw [hbo]; exact hlab l q hq,
      fun lb _ hn => hn, Or.inl ⟨rfl, fun y hy => ?_⟩, fun y hy => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact mem_entIf_o hy
      · exact mem_entIf_o hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact mem_entIf_ne hy
      · exact mem_entIf_ne hy
  | some p =>
    have SO := softSplit_blk hs hlab (hpc p hs) (splitEntS_some hs h)
    refine ⟨SO.bo, SO.lab, fun lb hl hn => ?_,
      Or.inr ⟨SO.nod, fun y hy => ⟨(SO.new y hy).2.1, (SO.new y hy).2.2.1⟩⟩, SO.nemp⟩
    rw [SO.old lb hl (fun e => by rw [e, hs] at hn; cases hn)]
    exact hn

/-- **The entries a spin makes**: each is at a new label or at the label of an entry of the list which is no soft
label behind, and no new label is the label of two. -/
theorem spin_lab {f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))} (hf : GateLab f) :
    ∀ (ze : List (LazyEnt LS)) (st st' : GenSf TM) (don rec : List (List (LazyEnt LS))),
      LabOK st → (∀ x ∈ ze, x.o < st.g.bo) →
      (∀ x ∈ ze, ∀ p, HoonMap.get st.sofp x.o = some p → Pc (ndO x)) →
      spinSplit f ze st = some ((don, rec), st') →
      st.g.bo ≤ st'.g.bo ∧ LabOK st' ∧
      (∀ lb, lb < st.g.bo → HoonMap.get st.sofp lb = Option.none → HoonMap.get st'.sofp lb = Option.none) ∧
      (∀ y ∈ don.flatten ++ rec.flatten, st.g.bo ≤ y.o ∨
        ((∃ x ∈ ze, y.o = x.o) ∧ HoonMap.get st'.sofp y.o = Option.none)) ∧
      (∀ lb, st.g.bo ≤ lb → ((don.flatten ++ rec.flatten).map (·.o)).count lb ≤ 1) ∧
      ∀ y ∈ don.flatten ++ rec.flatten, sureEmpty y.sure = false
  | [], st, st', don, rec, hlab, _, _, hrun => by
    have hrun' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), st) =
        some ((don, rec), st') := hrun
    cases hrun'
    exact ⟨Nat.le_refl _, hlab, fun _ _ h => h, fun y hy => absurd hy List.not_mem_nil, fun lb _ => Nat.zero_le _,
      fun y hy => absurd hy List.not_mem_nil⟩
  | x :: rest, st, st', don, rec, hlab, hfr, hpc, hrun => by
    obtain ⟨b, c, st1, bs, cs, e1, e2, rfl, rfl⟩ := spin_cons hrun
    have hxlt := hfr x List.mem_cons_self
    obtain ⟨g1, g2, g3, g4, g5⟩ := hf x st st1 b c hlab hxlt (hpc x List.mem_cons_self) e1
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := spin_lab hf rest st1 st' bs cs g2
      (fun y hy => Nat.lt_of_lt_of_le (hfr y (List.mem_cons_of_mem _ hy)) g1)
      (fun y hy p hp => by
        cases hs : HoonMap.get st.sofp y.o with
        | none => rw [g3 y.o (hfr y (List.mem_cons_of_mem _ hy)) hs] at hp; cases hp
        | some q => exact hpc y (List.mem_cons_of_mem _ hy) q hs) e2
    have hrest : ∀ y ∈ bs.flatten ++ cs.flatten, st1.g.bo ≤ y.o ∨ y.o < st.g.bo := fun y hy => by
      rcases i4 y hy with h | ⟨⟨x', hx', e⟩, _⟩
      · exact Or.inl h
      · exact Or.inr (by rw [e]; exact hfr x' (List.mem_cons_of_mem _ hx'))
    have hmem : ∀ y, y ∈ (b :: bs).flatten ++ (c :: cs).flatten → y ∈ b ++ c ∨ y ∈ bs.flatten ++ cs.flatten := by
      intro y hy
      rw [List.flatten_cons, List.flatten_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact Or.inl (List.mem_append_left _ hy)
        · exact Or.inr (List.mem_append_left _ hy)
      · rcases List.mem_append.1 hy with hy | hy
        · exact Or.inl (List.mem_append_right _ hy)
        · exact Or.inr (List.mem_append_right _ hy)
    refine ⟨Nat.le_trans g1 i1, i2, fun lb hl hn => i3 lb (Nat.lt_of_lt_of_le hl g1) (g3 lb hl hn), ?_, ?_,
      fun y hy => (hmem y hy).elim (g5 y) (i6 y)⟩
    · intro y hy
      rcases hmem y hy with hy | hy
      · rcases g4 with ⟨hn, hall⟩ | ⟨_, hall⟩
        · refine Or.inr ⟨⟨x, List.mem_cons_self, hall y hy⟩, ?_⟩
          rw [hall y hy]
          exact i3 x.o (Nat.lt_of_lt_of_le hxlt g1) (g3 x.o hxlt hn)
        · exact Or.inl (hall y hy).1
      · rcases i4 y hy with h | ⟨⟨x', hx', e⟩, hn⟩
        · exact Or.inl (Nat.le_trans g1 h)
        · exact Or.inr ⟨⟨x', List.mem_cons_of_mem _ hx', e⟩, hn⟩
    · intro lb hl
      rw [List.flatten_cons, List.flatten_cons]
      have ec : (((b ++ bs.flatten) ++ (c ++ cs.flatten)).map (·.o)).count lb =
          ((b ++ c).map (·.o)).count lb + ((bs.flatten ++ cs.flatten).map (·.o)).count lb := by
        simp only [List.map_append, List.count_append]; omega
      rw [ec]
      by_cases hl1 : st1.g.bo ≤ lb
      · have h0 : ((b ++ c).map (·.o)).count lb = 0 := List.count_eq_zero_of_not_mem (fun hm => by
          obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
          have e' : y.o = lb := e
          rcases g4 with ⟨_, hall⟩ | ⟨_, hall⟩
          · have := hall y hy; omega
          · have := (hall y hy).2; omega)
        have := i5 lb hl1
        omega
      · have h0 : ((bs.flatten ++ cs.flatten).map (·.o)).count lb = 0 :=
          List.count_eq_zero_of_not_mem (fun hm => by
            obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
            have e' : y.o = lb := e
            rcases hrest y hy with h | h
            · omega
            · omega)
        have h1 : ((b ++ c).map (·.o)).count lb ≤ 1 := by
          rcases g4 with ⟨_, hall⟩ | ⟨hn, _⟩
          · refine Nat.le_trans (Nat.le_of_eq (List.count_eq_zero_of_not_mem (fun hm => ?_))) (Nat.zero_le 1)
            obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
            have e' : y.o = lb := e
            have := hall y hy
            omega
          · exact hn lb
        omega

/-- A soft entry of a need related by blocks is a piece. -/
theorem blkE_pc {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkE sofs sofp ρ A B) : ∀ x ∈ B, ∀ p, HoonMap.get sofp x.o = some p → Pc (ndO x) := by
  induction h with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    intro y hy p hp
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [h2] at hp; cases hp
    · exact ih y hy p hp
  | soft e blk c h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    intro y hy p hp
    rcases List.mem_append.1 hy with hy | hy
    · exact h5.1 (ndO y) (List.mem_map_of_mem hy)
    · exact ih y hy p hp

/-! ## `+into` and `+split` -/

/-- **`+into` keeps ownership**, with the frame over the other entries alive. -/
theorem into_own {axe o : Nat} {z zd zr : Lazy LS} {st st' : GenSf TM} {K : List (LazyEnt LS)}
    (hlab : LabOK st) (hfr : ∀ x ∈ z.ents, x.o < st.g.bo)
    (hpc : ∀ x ∈ z.ents, ∀ p, HoonMap.get st.sofp x.o = some p → Pc (ndO x)) (hF : Frm z.ents st st')
    (hO : Own st.sofp (z.ents ++ K)) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (hrun : intoLoopLS axe z o st = some ((zd, zr), st')) :
    Own st'.sofp ((zd.ents ++ zr.ents) ++ K) ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      ∀ y ∈ zd.ents ++ zr.ents, sureEmpty y.sure = false := by
  unfold intoLoopLS at hrun
  obtain ⟨⟨sd, sr⟩, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, es, rfl⟩ := liftS_inv e1
  obtain ⟨_, hbo, _⟩ := intoSure_ord es
  have spin : ∃ don rec, spinSplit (intoEntS axe) z.ents ({ st with g := g1 }) = some ((don, rec), st') ∧
      zd = ⟨sd, don.flatten⟩ ∧ zr = ⟨sr, rec.flatten⟩ := by
    dsimp only at hrun
    by_cases he : z.ents.isEmpty = true
    · rw [if_pos he] at hrun
      have hrun' : some (((⟨sd, []⟩ : Lazy LS), (⟨sr, []⟩ : Lazy LS)), ({ st with g := g1 } : GenSf TM)) =
          some ((zd, zr), st') := hrun
      cases hrun'
      have e0 : z.ents = [] := List.isEmpty_iff.1 he
      exact ⟨[], [], by rw [e0]; rfl, rfl, rfl⟩
    · rw [if_neg he] at hrun
      obtain ⟨⟨don, rec⟩, s2, e2, hrun⟩ := bind_some hrun
      have hrun' : some (((⟨sd, don.flatten⟩ : Lazy LS), (⟨sr, rec.flatten⟩ : Lazy LS)), s2) =
          some ((zd, zr), st') := hrun
      cases hrun'
      exact ⟨don, rec, e2, rfl, rfl⟩
  obtain ⟨don, rec, e2, rfl, rfl⟩ := spin
  obtain ⟨_, _, _, i4, i5, i6⟩ := spin_lab (gateLab_into axe) z.ents ({ st with g := g1 }) st' don rec
    (fun lb q hq => by show lb < g1.bo; rw [hbo]; exact hlab lb q hq)
    (fun y hy => by show y.o < g1.bo; rw [hbo]; exact hfr y hy) hpc e2
  have i4' : ∀ y ∈ don.flatten ++ rec.flatten, st.g.bo ≤ y.o ∨ HoonMap.get st'.sofp y.o = Option.none :=
    fun y hy => by
      rcases i4 y hy with h | ⟨_, h⟩
      · exact Or.inl (by have h' : g1.bo ≤ y.o := h; rw [hbo] at h'; exact h')
      · exact Or.inr h
  obtain ⟨o1, o2⟩ := own_step hF hO hK i4' (fun lb hl => i5 lb (by show g1.bo ≤ lb; rw [hbo]; exact hl))
  exact ⟨o1, o2, i6⟩

/-- **`+split` keeps ownership**, with the frame over the other entries alive. -/
theorem split_own {o : Nat} {z zd zr : Lazy LS} {st st' : GenSf TM} {K : List (LazyEnt LS)}
    (hlab : LabOK st) (hfr : ∀ x ∈ z.ents, x.o < st.g.bo)
    (hpc : ∀ x ∈ z.ents, ∀ p, HoonMap.get st.sofp x.o = some p → Pc (ndO x)) (hF : Frm z.ents st st')
    (hO : Own st.sofp (z.ents ++ K)) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (hrun : splitLoopS z o st = some ((zd, zr), st')) :
    Own st'.sofp ((zd.ents ++ zr.ents) ++ K) ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      ∀ y ∈ zd.ents ++ zr.ents, sureEmpty y.sure = false := by
  unfold splitLoopS at hrun
  obtain ⟨⟨sd, sr⟩, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, es, rfl⟩ := liftS_inv e1
  obtain ⟨_, hbo, _⟩ := splitSure_ord es
  have spin : ∃ don rec, spinSplit splitEntS z.ents ({ st with g := g1 }) = some ((don, rec), st') ∧
      zd = ⟨sd, don.flatten⟩ ∧ zr = ⟨sr, rec.flatten⟩ := by
    dsimp only at hrun
    by_cases he : z.ents.isEmpty = true
    · rw [if_pos he] at hrun
      have hrun' : some (((⟨sd, []⟩ : Lazy LS), (⟨sr, []⟩ : Lazy LS)), ({ st with g := g1 } : GenSf TM)) =
          some ((zd, zr), st') := hrun
      cases hrun'
      have e0 : z.ents = [] := List.isEmpty_iff.1 he
      exact ⟨[], [], by rw [e0]; rfl, rfl, rfl⟩
    · rw [if_neg he] at hrun
      obtain ⟨⟨don, rec⟩, s2, e2, hrun⟩ := bind_some hrun
      have hrun' : some (((⟨sd, don.flatten⟩ : Lazy LS), (⟨sr, rec.flatten⟩ : Lazy LS)), s2) =
          some ((zd, zr), st') := hrun
      cases hrun'
      exact ⟨don, rec, e2, rfl, rfl⟩
  obtain ⟨don, rec, e2, rfl, rfl⟩ := spin
  obtain ⟨_, _, _, i4, i5, i6⟩ := spin_lab gateLab_split z.ents ({ st with g := g1 }) st' don rec
    (fun lb q hq => by show lb < g1.bo; rw [hbo]; exact hlab lb q hq)
    (fun y hy => by show y.o < g1.bo; rw [hbo]; exact hfr y hy) hpc e2
  have i4' : ∀ y ∈ don.flatten ++ rec.flatten, st.g.bo ≤ y.o ∨ HoonMap.get st'.sofp y.o = Option.none :=
    fun y hy => by
      rcases i4 y hy with h | ⟨_, h⟩
      · exact Or.inl (by have h' : g1.bo ≤ y.o := h; rw [hbo] at h'; exact h')
      · exact Or.inr h
  obtain ⟨o1, o2⟩ := own_step hF hO hK i4' (fun lb hl => i5 lb (by show g1.bo ≤ lb; rw [hbo]; exact hl))
  exact ⟨o1, o2, i6⟩

/-! ## `+from` -/

/-- The entries `+soft-from` hands back: each at a new label or at the label of an entry of the list, which is no
soft label behind; no new label twice. -/
theorem sfr_lab {axe : Nat} {es es' : List (LazyEnt LS)} {st st' : GenSf TM} (h : SFR axe es st es' st') :
    LabOK st → (∀ x ∈ es, x.o < st.g.bo) →
    st.g.bo ≤ st'.g.bo ∧
    (∀ lb, lb < st.g.bo → HoonMap.get st.sofp lb = Option.none → HoonMap.get st'.sofp lb = Option.none) ∧
    (∀ y ∈ es', st.g.bo ≤ y.o ∨ ((∃ x ∈ es, y.o = x.o) ∧ HoonMap.get st'.sofp y.o = Option.none)) ∧
    ∀ lb, st.g.bo ≤ lb → (es'.map (·.o)).count lb ≤ 1 := by
  induction h with
  | nil st =>
    intro _ _
    exact ⟨Nat.le_refl _, fun _ _ h => h, fun y hy => absurd hy List.not_mem_nil, fun lb _ => Nat.zero_le _⟩
  | @keep e rest r st st' hn _ ih =>
    intro hlab hfr
    obtain ⟨i1, i2, i3, i4⟩ := ih hlab (fun x hx => hfr x (List.mem_cons_of_mem _ hx))
    have helt := hfr e List.mem_cons_self
    refine ⟨i1, i2, fun y hy => ?_, fun lb hl => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inr ⟨⟨_, List.mem_cons_self, rfl⟩, i2 _ helt hn⟩
      · rcases i3 y hy with h | ⟨⟨x', hx', e'⟩, hn'⟩
        · exact Or.inl h
        · exact Or.inr ⟨⟨x', List.mem_cons_of_mem _ hx', e'⟩, hn'⟩
    · have hne : e.o ≠ lb := by omega
      rw [List.map_cons, List.count_cons_of_ne hne]
      exact i4 lb hl
  | @soft e p rest r st st' hp _ ih =>
    intro hlab hfr
    have helt := hfr e List.mem_cons_self
    obtain ⟨i1, i2, i3, i4⟩ := ih
      (fun l q hq => by
        show l < st.g.bo + 1
        have hq' : HoonMap.get (HoonMap.put (HoonMap.del st.sofp e.o) st.g.bo (fromPart axe p)) l = some q := hq
        rw [HoonMap.get_put] at hq'
        split at hq'
        · omega
        · rw [HoonMap.get_del] at hq'
          split at hq'
          · cases hq'
          · have := hlab l q hq'; omega)
      (fun x hx => by
        show x.o < st.g.bo + 1
        have := hfr x (List.mem_cons_of_mem _ hx); omega)
    have i1' : st.g.bo + 1 ≤ st'.g.bo := i1
    have hrest : ∀ y ∈ r, st.g.bo + 1 ≤ y.o ∨ y.o < st.g.bo := fun y hy => by
      rcases i3 y hy with h | ⟨⟨x', hx', e'⟩, _⟩
      · exact Or.inl h
      · exact Or.inr (by rw [e']; exact hfr x' (List.mem_cons_of_mem _ hx'))
    refine ⟨by omega, fun lb hl hn => ?_, fun y hy => ?_, fun lb hl => ?_⟩
    · refine i2 lb (by show lb < st.g.bo + 1; omega) ?_
      show HoonMap.get (HoonMap.put (HoonMap.del st.sofp e.o) st.g.bo (fromPart axe p)) lb = Option.none
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_del]
      split
      · rfl
      · exact hn
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inl (Nat.le_refl _)
      · rcases i3 y hy with h | ⟨⟨x', hx', e'⟩, hn'⟩
        · have h' : st.g.bo + 1 ≤ y.o := h
          exact Or.inl (by omega)
        · exact Or.inr ⟨⟨x', List.mem_cons_of_mem _ hx', e'⟩, hn'⟩
    · show ((st.g.bo :: r.map (·.o)).count lb ≤ 1)
      by_cases hb : st.g.bo = lb
      · subst hb
        have h0 : (r.map (·.o)).count st.g.bo = 0 := List.count_eq_zero_of_not_mem (fun hm => by
          obtain ⟨y, hy, e'⟩ := List.mem_map.1 hm
          have e'' : y.o = st.g.bo := e'
          rcases hrest y hy with h | h
          · omega
          · omega)
        rw [List.count_cons_self, h0]
        omega
      · rw [List.count_cons_of_ne hb]
        exact i4 lb (by show st.g.bo + 1 ≤ lb; omega)

theorem fe_lab {axe : Nat} {a b : List (LazyEnt LS)} (h : FE axe a b) : b.map (·.o) = a.map (·.o) := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons, ih]

/-- **`+from` keeps ownership**, with the frame over the other entries alive. -/
theorem from_own {axe : Nat} {z z1 z2 : Lazy LS} {st st' : GenSf TM} {K : List (LazyEnt LS)}
    (hlab : LabOK st) (hfr : ∀ x ∈ z.ents, x.o < st.g.bo) (hF : Frm z.ents st st')
    (hO : Own st.sofp (z.ents ++ K)) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (h1 : softFrom axe z st = some (z1, st')) (h2 : fromL axe z1 = some z2) :
    Own st'.sofp (z2.ents ++ K) ∧ ∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o := by
  obtain ⟨_, hS⟩ := sfr_of_softFrom h1
  unfold fromL at h2
  obtain ⟨t', f1, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨es, f2, h2⟩ := Option.map_eq_some_iff.1 h2
  subst h2
  have el := fe_lab (fe_of_ents axe _ _ f2)
  obtain ⟨_, _, i3, i4⟩ := sfr_lab hS hlab hfr
  refine own_step hF hO hK (fun y hy => ?_) (fun lb hl => ?_)
  · have hy' : y ∈ es := hy
    have hm : y.o ∈ z1.ents.map (·.o) := by rw [← el]; exact List.mem_map_of_mem hy'
    obtain ⟨y1, hy1, e⟩ := List.mem_map.1 hm
    have e' : y1.o = y.o := e
    rcases i3 y1 hy1 with h | ⟨_, h⟩
    · exact Or.inl (by rw [← e']; exact h)
    · exact Or.inr (by rw [← e']; exact h)
  · show (es.map (·.o)).count lb ≤ 1
    rw [el]; exact i4 lb hl

/-! ## `+copy` -/

/-- The spin of `+copy-lazy` keeps the labels. -/
theorem mergeEntsS_lab {idx : TM (LazyEnt LS)} : ∀ (L M : List (LazyEnt LS)) (st st' : GenSf TM),
    mergeEntsS idx L st = some (M, st') → M.map (·.o) = L.map (·.o)
  | [], M, st, st', h => by
    have h' : some (([] : List (LazyEnt LS)), st) = some (M, st') := h
    cases h'; rfl
  | x :: L, M, st, st', h => by
    unfold mergeEntsS at h
    obtain ⟨x', s1, e1, h⟩ := bind_some h
    obtain ⟨r', s2, e2, h⟩ := bind_some h
    have h'' : some (x' :: r', s2) = some (M, st') := h
    cases h''
    have ih := mergeEntsS_lab L r' _ _ e2
    have ex : x'.o = x.o := by
      rcases mergeEntS_inv e1 with ⟨_, rfl, _⟩ | ⟨m, g1, hg, _, em, _⟩
      · rfl
      · obtain ⟨_, ned, ops, gC, _, _, _, rfl⟩ := mergeEnt_inv hg em
        rfl
    simp only [List.map_cons, ih, ex]

/-- **`+copy-lazy` does not multiply a label.** -/
theorem copy_lab {o : Nat} {z1 z2 z : Lazy LS} {st st' : GenSf TM}
    (hrun : copyLazyLS o z1 z2 st = some (z, st')) (lb : Nat) :
    (z.ents.map (·.o)).count lb ≤ (z1.ents.map (·.o)).count lb + (z2.ents.map (·.o)).count lb := by
  unfold copyLazyLS at hrun
  obtain ⟨⟨ned, ops⟩, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨gC, eC, rfl⟩ := liftS_inv e1
  obtain ⟨u, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨g2, eA, rfl⟩ := liftS_inv e2
  by_cases c2 : z2.ents.isEmpty = true
  · rw [if_pos c2] at hrun
    have hrun' : some ((⟨⟨ned, HoonSet.uni z1.sure.lok z2.sure.lok⟩, z1.ents⟩ : Lazy LS),
        (⟨g2, st.soft, st.sofp⟩ : GenSf TM)) = some (z, st') := hrun
    cases hrun'
    exact Nat.le_add_right _ _
  · rw [if_neg c2] at hrun
    by_cases c1 : z1.ents.isEmpty = true
    · rw [if_pos c1] at hrun
      have hrun' : some ((⟨⟨ned, HoonSet.uni z1.sure.lok z2.sure.lok⟩, z2.ents⟩ : Lazy LS),
          (⟨g2, st.soft, st.sofp⟩ : GenSf TM)) = some (z, st') := hrun
      cases hrun'
      exact Nat.le_add_left _ _
    · rw [if_neg c1] at hrun
      by_cases ct : (!(tagsOnce (z2.ents.map fun e => e.o))) = true
      · rw [if_pos ct] at hrun
        have hrun' : (Option.none : Option (Lazy LS × GenSf TM)) = some (z, st') := hrun
        cases hrun'
      · rw [if_neg ct] at hrun
        obtain ⟨merged, s3, eM, hrun⟩ := bind_some hrun
        have hrun' : some ((⟨⟨ned, HoonSet.uni z1.sure.lok z2.sure.lok⟩, merged ++ z2.ents.filter fun e =>
            !(seen (S := LS) (fun e : LazyEnt LS => e.o) z1.ents e.o)⟩ : Lazy LS), s3) = some (z, st') := hrun
        cases hrun'
        have hsub : (z2.ents.filter fun e => !(seen (S := LS) (fun e : LazyEnt LS => e.o) z1.ents e.o)).Sublist
            z2.ents := List.filter_sublist
        have hc := (hsub.map (fun e : LazyEnt LS => e.o)).count_le lb
        show ((merged ++ z2.ents.filter fun e =>
          !(seen (S := LS) (fun e : LazyEnt LS => e.o) z1.ents e.o)).map (·.o)).count lb ≤ _
        rw [List.map_append, List.count_append, mergeEntsS_lab _ _ _ _ eM]
        omega

/-- **`+copy` keeps ownership**: `sofp.gen` is as it was, and no label is multiplied. -/
theorem copy_own {o : Nat} {z1 z2 z : Lazy LS} {st st' : GenSf TM} {K : List (LazyEnt LS)}
    (hsof : st'.sofp = st.sofp) (hO : Own st.sofp ((z1.ents ++ z2.ents) ++ K))
    (hrun : copyLazyLS o z1 z2 st = some (z, st')) : Own st'.sofp (z.ents ++ K) := by
  rw [hsof]
  refine hO.sub fun lb => ?_
  have := copy_lab hrun lb
  simp only [List.map_append, List.count_append]
  omega

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms own_step
open Formalization.SkaModel.RunSpec.Drv in
#print axioms into_own
open Formalization.SkaModel.RunSpec.Drv in
#print axioms split_own
open Formalization.SkaModel.RunSpec.Drv in
#print axioms from_own
open Formalization.SkaModel.RunSpec.Drv in
#print axioms copy_own
