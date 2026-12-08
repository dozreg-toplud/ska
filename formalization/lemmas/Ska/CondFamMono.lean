import lemmas.Ska.CondFamWalk
import lemmas.Ska.DFEndKern
import lemmas.Ska.UnaryRunMono
import lemmas.Ska.RawInvSoftEmit
import lemmas.Ska.CompHintSixRegS2
import lemmas.Ska.CompGenTop

/-!
# `MonoKeep` at `CondFam`: the call blocks of `mono` `&` keep the cond family (track CU7, 2026-12-09)

`MonoKeep` (`UnaryRunSteps.lean`) is the one step of the whole-subject run with no soft counterpart: the call blocks
`monoBlocks` of a direct call with `mono` `&`.  At the family `CondFam` it was the open field `CondStepOpen.mono`
(`Ska/CondFamRun.lean`); here it is a theorem, at the floor `keyDK` (`MonoKeep`'s parameter `Ml`: the run's measure
counts the keys of `cond`, so every key is below `re`, which `+kern` needs).

* `condLt_of_gxd`: the potential at `keyDK` puts every key of `cond` below `re`.
* `monoTryLoop_blk`, `monoTail_run`: the frame of the two call blocks and `+mono-try-call`: `RG`, the answer's `jmp0`
  fits at a new label that has a block, `cond` and every old block are kept.
* **`condFam_freshTop`**: `CondFam` across new blocks that keep `cond` and every old block, at a top whose tree is
  one register at a new label `o`: a rider's root moves to `o` (a reason at a new label), a register of the old
  goal's tree is defined at a new label (`hG`), an orphan stays one or is defined at a new label.
* **`condFam_kerfU`**: `+kerf` at the empty soft map (the unary run): `condFam_hop`, then `+kern`'s walk
  (`kern_walkR`, which asks nothing of an empty soft map) through `condFam_walk`; an entry of `cond` the walk writes
  is a proxy of the fresh register `r` (`kern_specL`), the new top's tree at the new label.
* `condFam_monoDone`, `condFam_monoMerge`, **`monoKeep_condFam`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-- **The potential at `keyDK` puts every key of `cond` below `re`.** -/
theorem condLt_of_gxd {K : Nat → Bool} {g : Comp.Gen Map} {l : List Nat} (h : GXD (keyDK K) g l) : CondLt g :=
  fun k v hv => Nat.lt_of_not_le fun hk => by
    have := h k
    have hi : keyI K g k = 1 := by unfold keyI; rw [hv]; simp
    unfold keyDK at this
    rw [hi, if_pos hk] at this
    omega

/-- The block `+emit` puts. -/
theorem emit_blk {b : Blob} {g g' : Comp.Gen Map} {n : Nat} (hd : g.drop = false)
    (e : (emit b : CM Map Nat) g = some (n, g')) : HoonMap.get g'.blocks n = some b := by
  obtain ⟨rfl, rfl⟩ := emit_eq e hd
  show HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo = some b
  rw [HoonMap.get_put, if_pos rfl]

/-- **The label `+mono-try-call`'s loop answers has a block**: the label it was handed, or the last block it
emitted. -/
theorem monoTryLoop_blk (fail : Nat) (ned : Need) (r o : Nat) {g g' : Comp.Gen Map} {x : Nat} (hd : g.drop = false)
    (hb : ∃ b, HoonMap.get g.blocks o = some b) (e : (monoTryLoop fail ned r o : CM Map Nat) g = some (x, g')) :
    ∃ b, HoonMap.get g'.blocks x = some b := by
  cases ned with
  | none =>
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hb
  | this rn =>
    simp only [monoTryLoop] at e
    split at e
    · cases e
    · exact ⟨_, emit_blk hd e⟩
  | pair h t =>
    unfold monoTryLoop at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    have d5 : g5.drop = false := by
      rw [(KD.emit' _).keep _ _ _ e5, (kd_monoTryLoopH _ _ _ _).keep _ _ _ e4,
        (kd_monoTryLoopH _ _ _ _).keep _ _ _ e3, KD.re'.keep _ _ _ e2, KD.re'.keep _ _ _ e1]
      exact hd
    exact ⟨_, emit_blk d5 e⟩
  | both rn h t =>
    unfold monoTryLoop at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    split at e
    · cases e
    · obtain ⟨os, g5, e5, e⟩ := bind_some e
      have d5 : g5.drop = false := by
        rw [(KD.emit' _).keep _ _ _ e5, (kd_monoTryLoopH _ _ _ _).keep _ _ _ e4,
          (kd_monoTryLoopH _ _ _ _).keep _ _ _ e3, KD.re'.keep _ _ _ e2, KD.re'.keep _ _ _ e1]
        exact hd
      exact ⟨_, emit_blk d5 e⟩

/-- **The two call blocks and `+mono-try-call`** (the common end of `monoBlocks`' two cases): two blocks with no
parameter whose jumps fit, then the loop: `RG`, the answer's `jmp0` fits, the answer is a new label that has a block,
`cond` and every old block are kept. -/
theorem monoTail_run {bO bP : Blob} {ned : Need} {sp : Nat} {g g' : Comp.Gen Map} {x : Nat × Nat} (Rg : RG g)
    (hpO : bO.par = []) (hpP : bP.par = []) (hjO : ∀ j ∈ finJumps bO.fin, JFit g j)
    (hjP : ∀ j ∈ finJumps bP.fin, JFit g j) (hnO : Compiler.twoWay bO.fin = false)
    (hnP : Compiler.twoWay bP.fin = false)
    (e : (do
      let opt ← emit bO
      let pes ← emit bP
      let o ← monoTryCall ned opt sp pes
      pure (sp, o) : CM Map (Nat × Nat)) g = some (x, g')) :
    RG g' ∧ JFit g' (jmp0 x.2) ∧ g.bo ≤ x.2 ∧ (∃ b, HoonMap.get g'.blocks x.2 = some b) ∧ g'.cond = g.cond ∧
      g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  obtain ⟨opt, g1, e1, e⟩ := bind_some e
  obtain ⟨pes, g2, e2, e⟩ := bind_some e
  obtain ⟨o, g3, e3, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((emit_apply bO g).symm.trans e1))
  obtain ⟨R1, F1, bl1, bo1, d1⟩ := rg_emitS (T := fun _ => True) (b := bO) Rg hjO (fun _ _ => trivial)
    (fun h => by rw [hnO] at h; cases h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((emit_apply bP (g.emitted bO)).symm.trans e2))
  obtain ⟨R2, F2, bl2, bo2, d2⟩ := rg_emitS (T := fun _ => True) (b := bP) R1 (fun j hj => (hjP j hj).fr F1)
    (fun _ _ => trivial) (fun h => by rw [hnP] at h; cases h)
  have hbo2 : g.bo + 1 + 1 = ((g.emitted bO).emitted bP).bo := by rw [bo2, bo1]
  have hgetO : ∀ k, k < g.bo + 1 → HoonMap.get ((g.emitted bO).emitted bP).blocks k =
      HoonMap.get (HoonMap.put g.blocks g.bo bO) k := fun k hk => by
    rw [bl2, bl1, HoonMap.get_put, if_neg (by rw [bo1]; omega)]
  have pre : MJ g.bo (g.emitted bO).bo g.bo ((g.emitted bO).emitted bP) :=
    ⟨(jfit_emitted Rg hpO).fr F2, jfit_emitted R1 hpP, by omega⟩
  unfold monoTryCall at e3
  obtain ⟨R3, ⟨F3, K3⟩, ⟨hfit, -, -⟩, ho⟩ :=
    (hr_monoTryLoop (A := fun _ => False) _ ned _ _ g.bo).run _ o g3 R2 pre e3
  have hre : ((g.emitted bO).emitted bP).re ≤ g3.re := (kum_monoTryLoop _ _ _ _ _ o g3 e3).1
  have hcd : g3.cond = ((g.emitted bO).emitted bP).cond := (kc_monoTryLoopH _ _ _ _).keep _ _ _ e3
  have hwo := ((wo_monoTryLoop (W := fun _ => False) _ _ _ _).wo _ _ _ e3).2
  have hb3 : g.bo ≤ g3.bo := Nat.le_trans (show g.bo ≤ ((g.emitted bO).emitted bP).bo by omega) F3.bo
  refine ⟨R3, hfit, ?_, ?_, hcd, hre, hb3, fun k hk => ?_⟩
  · rcases ho with h | h
    · rw [h]; exact Nat.le_refl _
    · exact h
  · exact monoTryLoop_blk _ ned _ _ R2.drop
      ⟨bO, by rw [hgetO g.bo (Nat.lt_succ_self _), HoonMap.get_put, if_pos rfl]⟩ e3
  · rw [hwo k (by omega) id, hgetO k (by omega), HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]

section Fam
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **`CondFam` across fresh blocks** (track CU7; `di_freshTop`'s shape): from `CondFam` at a top `(G, R, γ)` and
the state `g`, a state `g'` with `RG` that keeps `cond` and every old block has `CondFam` at the top
`(next (ofSure (lazyReg sp)) (jmp0 o), R, γ)`, `o` a new label with a block whose `jmp0` fits.  A register of the old
goal's tree is defined at a new label (`hG`); a rider's root is at `o` now, its entries stay; an orphan that a new
block defines, or that is the new top's at `o`, has a reason at a new label, else it stays an orphan. -/
theorem condFam_freshTop {G : CGoalL S} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {g g' : Comp.Gen Map} {sp o : Nat} (hc : CondFam g0 rid laz0 ((G, R, γ) :: Gs) (GenSf.ofGen g)) (hrg : RG g')
    (hre : g.re ≤ g'.re) (hcd : g'.cond = g.cond) (hbo : g.bo ≤ g'.bo)
    (hget : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) (hfit : JFit g' (jmp0 o))
    (ho : g.bo ≤ o) (hob : ∃ b, HoonMap.get g'.blocks o = some b)
    (hG : ∀ z q, TW (gTree G) z q → ∃ o', g.bo ≤ o' ∧ ∃ i, DefSite g'.blocks q (o', i)) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) :: Gs) (GenSf.ofGen g') := by
  have hs : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks := fun k hk =>
    ⟨fun b hb => ⟨b, (hget k hk).trans hb, rfl, rfl⟩, fun hn => (hget k hk).trans hn⟩
  refine ⟨hrg, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo, Nat.le_trans hc.re hre, hc.lz,
    hc.pkS hs (fun e he t ht => Or.inl (pickTs_top (by pick_top) e he t ht)), fun _ k df tag h1 h2 h3 => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · have hj : j = jmp0 o := by simpa [goalJmps] using hjx
      rw [hj]; exact hfit
    · exact jfit_sameAt (hc.jf x (List.mem_cons_of_mem _ hx) j hjx) hbo hs
  have h1' : HoonMap.get g.cond k = some (df, tag) := by rw [← hcd]; exact h1
  refine (hc.why hc.rg.drop k df tag h1' h2 h3).step (s' := GenSf.ofGen g') hc.lz hc.bo hc.rg.lab hc.rg.jb hs
    (fun o' ho' h => ?_) (fun o' ho' _ h => ?_) (fun _ ⟨a, b', c⟩ => ?_)
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, defSite_of_get (hget o' ho') hi⟩
  · rcases mem_elsV_cons.mp h with hw | h
    · obtain ⟨p, hp, hpo, hq⟩ := hw
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨o2, h2', i, hi⟩ := hG o' df ⟨p, hp, hpo, hq⟩
        obtain ⟨bk, hbk, -⟩ := defSite_mem hi
        exact Or.inr (Or.inr ⟨o2, h2', ⟨bk, hbk⟩, Or.inl ⟨i, hi⟩⟩)
      · obtain ⟨l', hl, hp⟩ := List.mem_flatMap.mp hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
          exact Or.inr (Or.inr ⟨o, ho, hob, Or.inr (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr
            ⟨l', List.mem_cons_of_mem _ hl, ⟨_, List.mem_cons_self .., rfl, hq⟩⟩)))⟩)
        · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr
            ⟨l', List.mem_cons_of_mem _ hl, ⟨p, List.mem_cons_of_mem _ hp, hpo, hq⟩⟩))))
    · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr h)))
  · by_cases hD : Defd g'.blocks df
    · obtain ⟨⟨o2, i⟩, hsite⟩ := hD
      obtain ⟨bk, hbk, -⟩ := defSite_mem hsite
      by_cases hk : o2 < g.bo
      · exact absurd ⟨(o2, i), defSite_of_get (hget o2 hk).symm hsite⟩ b'
      · exact Or.inr ⟨o2, Nat.le_of_not_lt hk, ⟨bk, hbk⟩, Or.inl ⟨i, hsite⟩⟩
    by_cases hnw : df ∈ elsV ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) :: Gs) o
    · exact Or.inr ⟨o, ho, hob, Or.inr hnw⟩
    refine Or.inl ⟨Nat.lt_of_lt_of_le a hre, hD, fun x => ⟨fun hm => ?_, (c x).2⟩⟩
    rcases mem_elsV_cons.mp hm with hw | hm'
    · rcases tw_freshTop G R γ sp o x df hw with ⟨hxo, -⟩ | hw'
      · exact hnw (hxo ▸ hm)
      · exact (c x).1 (mem_elsV_cons.mpr (Or.inl hw'))
    · exact (c x).1 (mem_elsV_cons.mpr (Or.inr hm'))

/-- **`+kerf` at the empty soft map keeps `CondFam`** (track CU7; the unary run's `+kerf`, `dfGS_kerf`'s shape):
`condFam_hop` to the fresh `o`, then `+kern` at `o` (`kern_walkR`; the soft map is empty, so the walk asks nothing:
`ReqGrow.key`) through `condFam_walk`.  An entry of `cond` the walk writes is a proxy of the fresh register `r`
(`kern_specL`), which is the new top's tree at the new label `o`: a reason there.  Needs the keys of `cond` and the
registers of the goal's tree below `re` (the potential at `keyDK`). -/
theorem condFam_kerfU (nex : NextL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hn : NoA nex.th) {g g' : Comp.Gen Map} {x : Nat × Nat} (e : (kerf nex : CM Map (Nat × Nat)) g = some (x, g'))
    (hc : CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs) (GenSf.ofGen g)) (hcl : CondLt g)
    (hlt : ∀ y ∈ sarR nex.laz, y < g.re) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)
      (GenSf.ofGen g') := by
  unfold kerf at e
  obtain ⟨o1, g1, e1, e⟩ := bind_some e
  obtain ⟨r1, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hd : g.drop = false := hc.rg.drop
  have C1 := condFam_hop (g0 := g0) (rid := rid) (laz0 := laz0) ⟨[], [], Termin.hop nex.th⟩ nex.laz nex.th R γ Gs rfl
    (fun j hj => by simp [getJmps] at hj; subst hj; exact hn) rfl (GenSf.ofGen g) o1 (GenSf.ofGen g1) trivial
    (by rw [liftS_ofGen, e1]; rfl) hc (gxd_of_gxl (gxl_nil _))
  obtain ⟨ho1, hg1⟩ := emit_eq e1 hd
  have R1 : RG g1 := C1.rg
  have hcl1 : CondLt g1 := by rw [hg1]; exact hcl
  have e2' : kernS o1 nex.laz (GenSf.ofGen g1) = some (r1, GenSf.ofGen g2) := by
    have h := kernS_sim (Map := Map) o1 nex.laz g1
    rw [h, e2]; rfl
  obtain ⟨-, P, X, M, A, -⟩ := kern_walkR e2' R1.drop hcl1
    (fun e he y hy => by
      have hm : y ∈ sarR nex.laz := (tw_sarR (t := o1)).mp ⟨e.1, e, he, rfl, (mem_flatten _ _).mpr hy⟩
      have := hlt y hm
      show y < g1.re
      rw [hg1]; exact this)
    (by simp [GenSf.ofGen, HoonMap.get_empty])
  have hX : X = noAsk := funext fun k => List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    have := A.key k p hp
    simp [GenSf.ofGen, HoonMap.get_empty] at this
  subst hX
  have R2 : RG g2 := (rg_qm (T := fun _ => True) (qm_kern o1 nex.laz) R1 e2).1
  have hI : CondBelow g1 := fun k hk => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    exact hcl1 k v hv
  have hpx := (kern_specL e2 R1.drop hI).2.cnd.2
  have hb1 : HoonMap.get g1.blocks o1 = some ⟨[], [], Termin.hop nex.th⟩ := emit_blk hd e1
  have hp2 : ∀ k, HoonMap.get g2.blocks k = (HoonMap.get g1.blocks k).map (pre (P k)) := M.prep
  have hb2 : ∃ b, HoonMap.get g2.blocks o1 = some b := ⟨_, by rw [hp2, hb1]; rfl⟩
  have hs : ∀ k, k < g.bo → SameAt k g.blocks g2.blocks := fun k hk => by
    have h1 : HoonMap.get g1.blocks k = HoonMap.get g.blocks k := by
      rw [hg1]
      show HoonMap.get (HoonMap.put g.blocks g.bo _) k = _
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
    exact ⟨fun b hb => ⟨pre (P k) b, by rw [hp2, h1, hb]; rfl, rfl, rfl⟩, fun hn => by rw [hp2, h1, hn]; rfl⟩
  have t1 : ∀ z q, TW (elEs ((CGoalL.next nex.laz (jmp0 o1), R, γ) : GEl S (List Nat))) z q ↔
      TW ((o1, nex.laz) :: entries nex.laz) z q ∨ TW (fEs R o1) z q := fun z q => by
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
    simp only [treeEs]
    exact Iff.rfl
  have t' : ∀ z q, TW (elEs ((CGoalL.next (ofSure ⟨Need.this r1, HoonSet.empty⟩) (jmp0 o1), R, γ) :
      GEl S (List Nat))) z q ↔ TW [(o1, (ofSure ⟨Need.this r1, HoonSet.empty⟩ : Lazy S))] z q ∨ TW (fEs R o1) z q :=
    fun z q => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
      simp only [treeEs, entries_ofSure]
      exact Iff.rfl
  exact condFam_walk (E1 := (CGoalL.next nex.laz (jmp0 o1), R, γ))
    (E' := (CGoalL.next (ofSure ⟨Need.this r1, HoonSet.empty⟩) (jmp0 o1), R, γ)) (s := GenSf.ofGen g1) (g' := g2)
    (Rest := fEs R o1) C1 M R2 t1 t' (fun j hj => hj) fun y df tag h1 h2 h3 => by
      have hne : HoonMap.get g2.cond y ≠ HoonMap.get ({ g1 with re := g1.re + 1 } : Comp.Gen Map).cond y :=
        fun heq => h2 (heq.symm.trans h1)
      obtain ⟨tag', ht⟩ := hpx y hne
      rw [h1] at ht
      obtain ⟨hdf, -⟩ := Prod.mk.inj (Option.some.inj ht)
      exact NewWhy.why (g := g) (s' := ⟨g2, (GenSf.ofGen g1 : GenSf Map).soft⟩) ⟨o1, Nat.le_of_eq ho1.symm, hb2,
        Or.inr (mem_elsV_cons.mpr (Or.inl ((t' o1 df).mpr (Or.inl ⟨_, List.mem_singleton_self _, rfl, by
          rw [hdf]; simp [ofSure, flattenNeed]⟩))))⟩ hc.lz hc.bo hc.rg.jb hs fun _ => by
        have hr1 := (kern_specL e2 R1.drop hI).1
        have hg1r : g1.re = g.re := by rw [hg1]
        have hcr : g0.re ≤ g.re := hc.re
        omega

/-- **`+lazy-shut` at the empty soft map keeps `CondFam`** (track CU8; `dfGS_lazyShut`'s shape): a small rider
stays; a big one is `+kern` at the goal's target `o` (`kern_walkR`; the soft map is empty) through `condFam_walk`.
An entry of `cond` the walk writes is a proxy of the fresh register `r`, the new rider's tree at `o`; that `o` is a
label of the run that no entry of `laz0` reaches is the HISTORY (`h1`, `e1`): the family held at the state whose
`+emit` made `o` (as quantified without it the step is FALSE where `bo` is the run's start, CU3's finding). -/
theorem condFam_lazyShutU (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) {g g' : Comp.Gen Map} {x : Lazy S}
    (e : (lazyShut o laz : CM Map (Lazy S)) g = some (x, g'))
    (hc : CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) (GenSf.ofGen g)) (hcl : CondLt g)
    (hlt : ∀ y ∈ sarR laz, y < g.re) {g1 : Comp.Gen Map} {G1 : CGoalL S} {γ1 : List Nat} {b : Blob}
    (h1 : CondFam g0 rid laz0 ((G1, laz :: R, γ1) :: Gs) (GenSf.ofGen g1))
    (e1 : (emit b : CM Map Nat) g1 = some (o, g)) :
    CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) (GenSf.ofGen g') := by
  unfold lazyShut at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact hc
  obtain ⟨r1, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hd1 : g1.drop = false := h1.rg.drop
  obtain ⟨ho, hg⟩ := emit_eq e1 hd1
  have Rg : RG g := hc.rg
  have e2' : kernS o laz (GenSf.ofGen g) = some (r1, GenSf.ofGen g2) := by
    have h := kernS_sim (Map := Map) o laz g
    rw [h, e2]; rfl
  obtain ⟨-, P, X, M, A, -⟩ := kern_walkR e2' Rg.drop hcl
    (fun e he y hy => hlt y ((tw_sarR (t := o)).mp ⟨e.1, e, he, rfl, (mem_flatten _ _).mpr hy⟩))
    (by simp [GenSf.ofGen, HoonMap.get_empty])
  have hX : X = noAsk := funext fun k => List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    have := A.key k p hp
    simp [GenSf.ofGen, HoonMap.get_empty] at this
  subst hX
  have R2 : RG g2 := (rg_qm (T := fun _ => True) (qm_kern o laz) Rg e2).1
  have hI : CondBelow g := fun k hk => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    exact hcl k v hv
  have hpx := (kern_specL e2 Rg.drop hI).2.cnd.2
  have hb : HoonMap.get g.blocks o = some b := emit_blk hd1 e1
  have hp2 : ∀ k, HoonMap.get g2.blocks k = (HoonMap.get g.blocks k).map (pre (P k)) := M.prep
  have hb2 : ∃ b, HoonMap.get g2.blocks o = some b := ⟨_, by rw [hp2, hb]; rfl⟩
  have hs : ∀ k, k < g1.bo → SameAt k g1.blocks g2.blocks := fun k hk => by
    have h1' : HoonMap.get g.blocks k = HoonMap.get g1.blocks k := by
      rw [hg]
      show HoonMap.get (HoonMap.put g1.blocks g1.bo _) k = _
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
    exact ⟨fun b hb => ⟨pre (P k) b, by rw [hp2, h1', hb]; rfl, rfl, rfl⟩, fun hn => by rw [hp2, h1', hn]; rfl⟩
  have t1 : ∀ z q, TW (elEs ((CGoalL.next l0 (jmp0 o), laz :: R, γ) : GEl S (List Nat))) z q ↔
      TW ((o, laz) :: entries laz) z q ∨ TW (treeEs l0 o ++ fEs R o) z q := fun z q => by
    simp only [elEs_nextF, fEs, List.flatMap_cons, tw_append, treeEs]
    exact or_left_comm
  have t' : ∀ z q, TW (elEs ((CGoalL.next l0 (jmp0 o), ofSure ⟨Need.this r1, HoonSet.empty⟩ :: R, γ) :
      GEl S (List Nat))) z q ↔ TW [(o, (ofSure ⟨Need.this r1, HoonSet.empty⟩ : Lazy S))] z q ∨
        TW (treeEs l0 o ++ fEs R o) z q :=
    fun z q => by
      simp only [elEs_nextF, fEs, List.flatMap_cons, tw_append, treeEs, entries_ofSure]
      exact or_left_comm
  exact condFam_walk (E1 := (CGoalL.next l0 (jmp0 o), laz :: R, γ))
    (E' := (CGoalL.next l0 (jmp0 o), ofSure ⟨Need.this r1, HoonSet.empty⟩ :: R, γ)) (s := GenSf.ofGen g) (g' := g2)
    (Rest := treeEs l0 o ++ fEs R o) hc M R2 t1 t' (fun j hj => hj) fun y df tag h1' h2 h3 => by
      have hne : HoonMap.get g2.cond y ≠ HoonMap.get ({ g with re := g.re + 1 } : Comp.Gen Map).cond y :=
        fun heq => h2 (heq.symm.trans h1')
      obtain ⟨tag', ht⟩ := hpx y hne
      rw [h1'] at ht
      obtain ⟨hdf, -⟩ := Prod.mk.inj (Option.some.inj ht)
      exact NewWhy.why (g := g1) (s' := ⟨g2, (GenSf.ofGen g : GenSf Map).soft⟩) ⟨o, Nat.le_of_eq ho.symm, hb2,
        Or.inr (mem_elsV_cons.mpr (Or.inl ((t' o df).mpr (Or.inl ⟨_, List.mem_singleton_self _, rfl, by
          rw [hdf]; simp [ofSure, flattenNeed]⟩))))⟩ h1.lz h1.bo h1.rg.jb hs fun _ => by
        have hr1 := (kern_specL e2 Rg.drop hI).1
        have hgr : g.re = g1.re := by rw [hg]
        have hcr : g0.re ≤ g1.re := h1.re
        omega

/-- **The field `kerf` of the family's bundle where the soft map is empty** (track CU8): `condFam_kerfU` read on the
soft run (`kerfS_sim`), at every measure above the floor `keyDK` (the keys of `cond` and the tree's registers are
below `re`). -/
theorem condFam_kerfE {D : Comp.Gen Map → Nat → Nat} (hD : ∀ g y, keyDK (fun _ => false) g y ≤ D g y) (nex : NextL S)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) (hn : NoA nex.th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((nex.goal, R, γ) :: Gs)) (fun s => ¬ SoftNE s) (sarR nex.laz)
      (kerfS (Map := Map) nex) D (softX fun _ => [])
      (fun x => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)) := by
  intro s x s' hs e i gx
  obtain ⟨g, sf⟩ := s
  have hsf : sf = HoonMap.empty := Classical.not_not.mp hs
  subst hsf
  have e' := (kerfS_sim (Map := Map) (le := false) nex g).symm.trans e
  obtain ⟨⟨x', g'⟩, ek, hx⟩ := Option.map_eq_some_iff.mp e'
  cases hx
  exact condFam_kerfU nex R γ Gs hn ek i (condLt_of_gxd (gxd_floor hD gx fun _ => Nat.le_refl _))
    fun y hy => (gxl_of_gxd gx).2 y (List.mem_append_right _ hy)

/-- **The field `lazyShut` of the family's bundle where the soft map is empty** (track CU8): `condFam_lazyShutU`
likewise, with the history of the label (the calculus' `MsHist`). -/
theorem condFam_lazyShutE {D : Comp.Gen Map → Nat → Nat} (hD : ∀ g y, keyDK (fun _ => false) g y ≤ D g y) (o : Nat)
    (laz l0 : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs))
      (fun s => ¬ SoftNE s ∧ ∃ (s1 : GenSf Map) (G1 : CGoalL S) (γ1 : List Nat) (b : Blob),
        CondFam g0 rid laz0 ((G1, laz :: R, γ1) :: Gs) s1 ∧ liftS (emit b : CM Map Nat) s1 = some (o, s)) (sarR laz)
      (lazyShutS (Map := Map) o laz) D (softX fun _ => [])
      (fun l => CondFam g0 rid laz0 ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs)) := by
  intro s x s' hp e i gx
  obtain ⟨hs, s1, G1, γ1, b, i1, e1⟩ := hp
  obtain ⟨g, sf⟩ := s
  have hsf : sf = HoonMap.empty := Classical.not_not.mp hs
  subst hsf
  obtain ⟨e1', hsf1⟩ := liftS_run e1
  obtain ⟨g1, sf1⟩ := s1
  have hsf1' : sf1 = HoonMap.empty := hsf1.symm
  subst hsf1'
  have e' := (lazyShutS_sim (Map := Map) (le := false) o laz g).symm.trans e
  obtain ⟨⟨x', g'⟩, ek, hx⟩ := Option.map_eq_some_iff.mp e'
  cases hx
  exact condFam_lazyShutU o laz l0 R γ Gs ek i (condLt_of_gxd (gxd_floor hD gx fun _ => Nat.le_refl _))
    (fun y hy => (gxl_of_gxd gx).2 y (List.mem_append_right _ hy)) i1 e1'

/-- **`+mede` at the empty soft map keeps `CondFam`** (track CU8; `dfGS_mede`'s shape): `condFam_hop` to the fresh
`o`, then the walk of the goal's tree (`wk_walkLazy` at `nodeW1_mede`; the soft map is empty, so it asks nothing)
through `condFam_walk`: every register of the tree gets a constant (or a crash fill) in front of its node's block, the
new tree is `Sure.bunt`; `+mede` writes no entry of `cond` (`kc_medeL`). -/
theorem condFam_medeU (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hn : NoA th) {g : Comp.Gen Map} {o : Nat} {s' : GenSf Map}
    (e : medeLS th som laz (GenSf.ofGen g) = some (o, s'))
    (hc : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) (GenSf.ofGen g)) (hcl : CondLt g) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' := by
  have hd : g.drop = false := hc.rg.drop
  have hL := medeLS_lifts (HoonMap.empty : Map SoftCall) th som laz
    (fun o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g
  have hL' := hL.symm.trans e
  obtain ⟨⟨o', g'⟩, ek, hx⟩ := Option.map_eq_some_iff.mp hL'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  have hcd : g'.cond = g.cond := (kc_medeL th som laz).keep g _ g' ek
  obtain ⟨R2, -, -⟩ := (hr_medeL (T := fun _ => True) (A := fun _ => False) th som laz).run g _ g' hc.rg
    ⟨hc.jf _ (List.mem_cons_self ..) th (List.mem_singleton_self _), trivial⟩ ek
  unfold medeLS at e
  obtain ⟨o1, s1, e1', e0⟩ := cms_bind_some e
  obtain ⟨g1, e1, rfl⟩ := liftS_some e1'
  obtain ⟨ss, s2, hg, e0⟩ := cms_bind_some e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  have e1 : (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) g = some (o1, g1) := e1
  have hg1 := (emit_eq e1 hd).2
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  simp only [hd1, Bool.false_eq_true, if_false] at e0
  obtain ⟨u, s3, e2, e0⟩ := cms_bind_some e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e0)
  have C1 := condFam_hop (g0 := g0) (rid := rid) (laz0 := laz0) ⟨[], [], Termin.hop th⟩ laz th R γ Gs rfl
    (fun j hj => by simp [getJmps] at hj; subst hj; exact hn) rfl (GenSf.ofGen g) o1 (GenSf.ofGen g1) trivial
    (by rw [liftS_ofGen, e1]; rfl) hc (gxd_of_gxl (gxl_nil _))
  have hcl1 : CondLt g1 := by rw [hg1]; exact hcl
  obtain ⟨P, X, M, A⟩ := wk_walkLazy (nodeW1_mede som (fun e => e ∈ (o1, laz) :: entries laz) 0)
    (fun _ _ _ _ _ h => h) o1 laz ⟨g1, (GenSf.ofGen g : GenSf Map).soft⟩ _ e2 hd1 (fun e he => he) (Nat.zero_le _) hcl1
  have hX : X = noAsk := funext fun k => List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    have := A.key k p hp
    simp [GenSf.ofGen, HoonMap.get_empty] at this
  subst hX
  have hb : ∀ z q, ¬ TW (treeEs (ofSure (Sure.bunt : Sure S)) o1) z q := fun z q h => by
    obtain ⟨e, he, -, hq⟩ := h
    simp only [treeEs, entries_ofSure, List.mem_singleton] at he
    subst he
    simp [ofSure, Sure.bunt, flattenNeed] at hq
  have t1 : ∀ z q, TW (elEs ((CGoalL.next laz (jmp0 o1), R, γ) : GEl S (List Nat))) z q ↔
      TW ((o1, laz) :: entries laz) z q ∨ TW (fEs R o1) z q := fun z q => by
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
    simp only [treeEs]
    exact Iff.rfl
  have t' : ∀ z q, TW (elEs ((CGoalL.next (ofSure Sure.bunt) (jmp0 o1), R, γ) : GEl S (List Nat))) z q ↔
      TW ([] : List (Nat × Lazy S)) z q ∨ TW (fEs R o1) z q := fun z q => by
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs]
    exact ⟨fun h => h.imp (fun h => absurd h (hb z q)) id, fun h => h.imp (fun h => absurd h tw_nil) id⟩
  have hc1 : g1.cond = g.cond := by rw [hg1]
  exact condFam_walk (E1 := (CGoalL.next laz (jmp0 o1), R, γ))
    (E' := (CGoalL.next (ofSure Sure.bunt) (jmp0 o1), R, γ)) (s := GenSf.ofGen g1) (g' := g')
    (Rest := fEs R o1) C1 M R2 t1 t' (fun j hj => hj) fun y df tag h1 h2 h3 =>
      absurd (by rw [hcd, ← hc1] at h1; exact h1) h2

/-- **The field `mede` of the family's bundle where the soft map is empty** (track CU8), at every measure above the
floor `keyDK`. -/
theorem condFam_medeE {D : Comp.Gen Map → Nat → Nat} (hD : ∀ g y, keyDK (fun _ => false) g y ≤ D g y) (th : Jmp)
    (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat))) (hn : NoA th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun s => ¬ SoftNE s) (sarR laz)
      (medeLS (Map := Map) th som laz) D (softX fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs)) := by
  intro s x s' hs e i gx
  obtain ⟨g, sf⟩ := s
  have hsf : sf = HoonMap.empty := Classical.not_not.mp hs
  subst hsf
  exact condFam_medeU th som laz R γ Gs hn e i (condLt_of_gxd (gxd_floor hD gx fun _ => Nat.le_refl _))

/-- **A part of a goal's tree dropped** (track CU8, `%0 0`: the whole tree, `CondFam.dropTree`; track CU9: any part,
`+collapse-lazy-atom` drops the root's registers): at a measure under the stack tie above the floor `keyDK`, with the
tree's registers in the potential and in no req need, the goal's tree becomes a tree `laz'` with no new register
(`hsub`), and every register of the old tree that is not kept at its label is no register of `laz'` (`hdrop`).  Such
a register is an ORPHAN after: below `re`, defined in no block and a register of no other tree of the stack (the
potential counts each once), so a `cond` entry it defines keeps a reason (`CondFam.subO`; the tree reason carries
`g0.re ≤ df`). -/
theorem CondFam.dropSub {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : List Nat}
    {Gs : List (GEl S (List Nat))} {s : GenSf Map} {D : Comp.Gen Map → Nat → Nat}
    (h : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hT : TieD (some (keyDK fun _ => false)) true R Gs D) (gx : GXD D s.g (sarR laz))
    (hq : ∀ y ∈ sarR laz, y ∉ reqPot s.soft)
    (hsub : ∀ z r, TW (treeEs laz' th.there) z r → TW (treeEs laz th.there) z r)
    (hdrop : ∀ z r, TW (treeEs laz th.there) z r → TW (treeEs laz' th.there) z r ∨ r ∉ sarR laz') :
    CondFam g0 rid laz0 ((CGoalL.next laz' th, R, γ) :: Gs) s := by
  have G := gxd_tieF hT gx
  refine h.subO (fun z r hr => ?_) (fun e he j hj => ?_) (fun z r hr => ?_) (pickTs_top (by pick_top))
  · rcases mem_elsV_cons.mp hr with hw | hr'
    · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · rcases hdrop z r hw' with hk | hn
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨laz', List.mem_cons_self .., hk⟩)))
        have hm : r ∈ sarR l := tw_sarR.mp ⟨z, hw'⟩
        have c := G r
        have c1 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at c
        have hlt : r < s.g.re := Nat.lt_of_not_le fun hge => by rw [if_pos hge] at c; omega
        rw [if_neg (Nat.not_le.mpr hlt)] at c
        have c2 : defD s.g r = 0 := by unfold keyDK at c; omega
        refine Or.inr ⟨hlt, defD_zero.mp c2, fun x => ⟨fun hm' => ?_, hq r hm⟩⟩
        have hs : r ∈ stackRegs R Gs := by
          unfold stackRegs
          rcases mem_elsV_cons.mp hm' with hw2 | hm2
          · obtain ⟨l2, hl2, hw3⟩ := tw_elEs_next.mp hw2
            rcases List.mem_cons.mp hl2 with rfl | hl2
            · exact absurd (tw_sarR.mp ⟨x, hw3⟩) hn
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l2, hl2, tw_sarR.mp ⟨x, hw3⟩⟩)
          · obtain ⟨e, he, hw3⟩ := mem_elsV.mp hm2
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, tw_elEs_sar hw3⟩)
        have c3 := List.count_pos_iff.mpr hs
        omega
      · exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw'⟩)))
    · exact Or.inl (mem_elsV_cons.mpr (Or.inr hr'))
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_self .., hj⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, hj⟩
  · rcases mem_elsV_cons.mp hr with hw | hr'
    · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨z, mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨laz, List.mem_cons_self .., hsub z r hw'⟩))⟩
      · exact ⟨z, mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw'⟩))⟩
    · exact ⟨z, mem_elsV_cons.mpr (Or.inr hr')⟩

/-- **A goal's tree dropped whole** (track CU8; `%0 0`): `CondFam.dropSub` at the tree with no register. -/
theorem CondFam.dropTree {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {s : GenSf Map} {D : Comp.Gen Map → Nat → Nat}
    (h : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hT : TieD (some (keyDK fun _ => false)) true R Gs D) (gx : GXD D s.g (sarR laz))
    (hq : ∀ y ∈ sarR laz, y ∉ reqPot s.soft) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  h.dropSub hT gx hq (fun z r hw => absurd hw tw_bunt_nil) fun z r _ =>
    Or.inr (by rw [sarR_ofSure]; simp [Sure.bunt, flattenNeed])

/-- **The pure answer at a `%pick` goal keeps `CondFam`** (track CU9; `%1 0` / `%1 1`): the goal becomes a `%next`
goal with no register at one of the two targets, the state is kept.  A rider's root, which sat at both targets, is
kept at that one: a label the run made, with a block, that no entry of the run's goal tree reaches (the pick clause
`CondFam.pk`), so a tree reason at the other target is one there. -/
theorem CondFam.pickAns {z o th : Jmp} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {s : GenSf Map} (h : CondFam g0 rid laz0 ((CGoalL.pick z o, R, γ) :: Gs) s) (hth : th = z ∨ th = o) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s := by
  have hj : th ∈ goalJmps (CGoalL.pick (S := S) z o) := by
    rcases hth with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have ht : th.there ∈ pickTs (CGoalL.pick (S := S) z o) := by
    rcases hth with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hL := h.pk _ (List.mem_cons_self ..) th.there ht
  have back : ∀ x r, TW (elEs ((CGoalL.next (ofSure Sure.bunt) th, R, γ) : GEl S (List Nat))) x r →
      ∃ x', TW (elEs ((CGoalL.pick z o, R, γ) : GEl S (List Nat))) x' r := fun x r hw => by
    obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
    rcases List.mem_cons.mp hl with rfl | hl
    · exact absurd hw' tw_bunt_nil
    · rcases tw_treeEs.mp hw' with ⟨-, hq⟩ | hent
      · exact ⟨th.there, (th.there, l), (show (th.there, l) ∈ gTree (CGoalL.pick z o) ++
          R.flatMap (riderEs (CGoalL.pick z o)) from List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl,
            List.mem_append_left _ (List.mem_map.mpr ⟨th.there, ht, rfl⟩)⟩)), rfl, hq⟩
      · exact ⟨x, TW.mono (fun e he => (show e ∈ gTree (CGoalL.pick z o) ++
          R.flatMap (riderEs (CGoalL.pick z o)) from List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl,
            List.mem_append_right _ he⟩))) hent⟩
  refine ⟨h.rg, fun e he j hje => ?_, h.bo, h.re, h.lz, fun e he t hte => ?_, fun hd k df tag h1 h2 h3 => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · have hjt : j = th := by simpa [goalJmps] using hje
      rw [hjt]; exact h.jf _ (List.mem_cons_self ..) th hj
    · exact h.jf e (List.mem_cons_of_mem _ he) j hje
  · rcases List.mem_cons.mp he with rfl | he
    · cases hte
    · exact h.pk e (List.mem_cons_of_mem _ he) t hte
  · rcases h.why hd k df tag h1 h2 h3 with ⟨o', a, b, c, d | ⟨r, d⟩⟩ | ⟨a, b, c, d⟩
    · exact Or.inl ⟨o', a, b, c, Or.inl d⟩
    · rcases mem_elsV_cons.mp d with hw | d'
      · rcases tw_elEs_noTree (l := ofSure Sure.bunt) (th := th) (γ' := γ) rfl hw with hw' | hw'
        · exact Or.inl ⟨o', a, b, c, Or.inr ⟨r, mem_elsV_cons.mpr (Or.inl hw')⟩⟩
        · exact Or.inl ⟨th.there, hL.1, hL.2.1, hL.2.2, Or.inr ⟨r, mem_elsV_cons.mpr (Or.inl hw')⟩⟩
      · exact Or.inl ⟨o', a, b, c, Or.inr ⟨r, mem_elsV_cons.mpr (Or.inr d')⟩⟩
    · refine Or.inr ⟨a, b, c, fun x => ⟨fun hm => ?_, (d x).2⟩⟩
      rcases mem_elsV_cons.mp hm with hw | hm'
      · obtain ⟨x', hw'⟩ := back x df hw
        exact (d x').1 (mem_elsV_cons.mpr (Or.inl hw'))
      · exact (d x).1 (mem_elsV_cons.mpr (Or.inr hm'))

/-- **The leaves keep `CondFam`** (track CU8): the field `leaf` of the family's bundle at every measure under the
stack tie above the floor `keyDK`, where the goal's tree is in no req need of the soft map (`%0 0` drops it whole:
`CondFam.dropTree`).  Track CU9: also at the PURE answers of `%1 0` / `%1 1` at a goal `%pick` (`CondFam.pickAns`,
by the pick clause of the family).  `%0 0`: the `bom` block (`condFam_emitNext` after the drop, `condFam_emitNoTree`); `%0 ax`:
`condFam_simpleNext`, then `+from` keeps the registers per label (`tw_fromL`, `tw_fromL_back`); `%1 k` at `%done`:
`re` and the block; at `%pick` with `k` not a loobean: the `bom` block. -/
theorem condFam_leaf (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hn : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th)
    (hg : GoalJ NoA goal) {D : Comp.Gen Map → Nat → Nat} (hT : TieD (some (keyDK fun _ => false)) true R Gs D) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((goal, R, γ) :: Gs))
      (fun s => LG goal s.g ∧ ∀ y ∈ sarG goal, y ∉ reqPot s.soft)
      (sarG goal) (liftS (runLC env sup nm goal region)) D (fun _ => [])
      (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' p e hc gx
  obtain ⟨hlg, hq⟩ := p
  obtain ⟨g', e1, rfl⟩ := liftS_some e
  have L : ∀ {α : Type} (m : CM Map α) (g1 g2 : Comp.Gen Map) (a : α), m g1 = some (a, g2) →
      liftS m (⟨g1, s.soft⟩ : GenSf Map) = some (a, ⟨g2, s.soft⟩) := fun m g1 g2 a h => by
    unfold liftS; simp only [h]; rfl
  have bomb : ∀ (miss : Option Nat) (g1 g2 : Comp.Gen Map) (y : NextL S),
      (bombL miss : CM Map (NextL S)) g1 = some (y, g2) →
      ∃ o, (emit ⟨[], [], Termin.bom miss⟩ : CM Map Nat) g1 = some (o, g2) ∧ y = ⟨ofSure Sure.bunt, jmp0 o⟩ :=
    fun miss g1 g2 y h => by
      unfold bombL at h
      obtain ⟨o, g3, ee, e3⟩ := bind_some h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3)
      exact ⟨o, ee, rfl⟩
  rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hng⟩
  · unfold runLC at e1
    by_cases h0 : ax = 0
    · rw [if_pos h0] at e1
      obtain ⟨o, ee, rfl⟩ := bomb _ _ _ _ e1
      cases goal with
      | next laz th =>
        have hc' := hc.dropTree hT (gxd_right gx) hq
        exact condFam_emitNext ⟨[], [], Termin.bom (some th.there)⟩ (ofSure Sure.bunt) th R γ Gs rfl
          (fun j hj => by simp [getJmps] at hj)
          (fun j hj => by simp [getJmps] at hj) s o ⟨g', s.soft⟩ trivial (L _ _ _ _ ee) hc'
          (gxd_of_gxl (gxl_nil _))
      | pick z t =>
        exact condFam_emitNoTree (G := CGoalL.pick z t) rfl _ Sure.bunt R γ Gs rfl
          (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj) s o ⟨g', s.soft⟩ trivial
          (L _ _ _ _ ee) hc (gxd_of_gxl (gxl_nil _))
      | done =>
        exact condFam_emitNoTree (G := CGoalL.done) rfl _ Sure.bunt R γ Gs rfl
          (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj) s o ⟨g', s.soft⟩ trivial
          (L _ _ _ _ ee) hc (gxd_of_gxl (gxl_nil _))
    · rw [if_neg h0] at e1
      obtain ⟨nex, g1, esn, er⟩ := bind_some e1
      have hc1 := condFam_simpleNext goal R γ Gs hg s nex ⟨g1, s.soft⟩ hlg (L _ _ _ _ esn) hc
        (gxd_of_gxl (gxl_of_gxd gx))
      by_cases h1 : ax = 1
      · rw [if_pos h1] at er
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj er)
        exact hc1
      · rw [if_neg h1] at er
        cases hf : Lazy.fromL ax nex.laz with
        | none => rw [hf] at er; cases er
        | some laz' =>
          rw [hf] at er
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj er)
          refine hc1.top (fun z r hw => ?_) (fun j hj => hj) (fun z r hw => ?_)
          · obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
            rcases List.mem_cons.mp hl with rfl | hl
            · exact tw_elEs_next.mpr ⟨laz', List.mem_cons_self .., tw_fromL_back ax _ _ _ hf z r hw⟩
            · exact tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw⟩
          · obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
            rcases List.mem_cons.mp hl with rfl | hl
            · exact ⟨z, tw_elEs_next.mpr ⟨nex.laz, List.mem_cons_self .., tw_fromL ax _ _ _ hf z r hw⟩⟩
            · exact ⟨z, tw_elEs_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hw⟩⟩
  · cases goal with
    | next laz th => exact absurd rfl (hng laz th)
    | done =>
      have e2 : (do
          let r ← re
          let o ← emit ⟨[], [Pole.imm k r], Termin.don r⟩
          pure (⟨ofSure Sure.bunt, jmp0 o⟩ : NextL S) : CM Map (NextL S)) s.g = some (x, g') := by
        unfold runLC at e1; exact e1
      obtain ⟨r, g1, er, e3⟩ := bind_some e2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((re_apply s.g).symm.trans er))
      obtain ⟨o, g2, ee, e4⟩ := bind_some e3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e4)
      exact condFam_emitNoTree (G := CGoalL.done) rfl _ Sure.bunt R γ Gs rfl
        (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj)
        (⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ : GenSf Map) o ⟨g2, s.soft⟩ trivial (L _ _ _ _ ee) hc.reS
        (gxd_of_gxl (gxl_nil _))
    | pick z t =>
      have e2 : (if k = A 0 then pure ⟨ofSure Sure.bunt, z⟩ else if k = A 1 then pure ⟨ofSure Sure.bunt, t⟩
          else bombL Option.none : CM Map (NextL S)) s.g = some (x, g') := by
        unfold runLC at e1; exact e1
      by_cases h0 : k = A 0
      · rw [if_pos h0] at e2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
        exact hc.pickAns (Or.inl rfl)
      by_cases h1 : k = A 1
      · rw [if_neg h0, if_pos h1] at e2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
        exact hc.pickAns (Or.inr rfl)
      rw [if_neg h0, if_neg h1] at e2
      obtain ⟨o, ee, rfl⟩ := bomb _ _ _ _ e2
      exact condFam_emitNoTree (G := CGoalL.pick z t) rfl _ Sure.bunt R γ Gs rfl
        (fun j hj => by simp [getJmps] at hj) (fun j hj => by simp [getJmps] at hj) s o ⟨g', s.soft⟩ trivial
        (L _ _ _ _ ee) hc (gxd_of_gxl (gxl_nil _))

/-- **`%done` with no memo key** (track CU7; `di_monoDone`'s case): the register `sub-pes`, two blocks that end in a
call, and `+mono-try-call`: `condFam_freshTop` (the goal `%done` has no tree). -/
theorem condFam_monoDone {b : Bell} {subNed : Need} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {g g' : Comp.Gen Map} {x : Nat × Nat} (hc : CondFam g0 rid laz0 ((CGoalL.done, R, γ) :: Gs) (GenSf.ofGen g))
    (e : (monoBlocks b Option.none subNed (CGoalL.done : CGoalL S) : CM Map (Nat × Nat)) g = some (x, g')) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs) (GenSf.ofGen g') := by
  unfold monoBlocks at e
  dsimp only at e
  obtain ⟨sp, g1, e1, e⟩ := bind_some e
  obtain ⟨R1, -, -, -⟩ := rg_qm (T := fun _ => True) QM.re' hc.rg e1
  obtain ⟨R8, hfit, ho, hob, hcd, hre, hbo, hget⟩ := monoTail_run R1 rfl rfl
    (fun j hj => by simp [finJumps] at hj) (fun j hj => by simp [finJumps] at hj) rfl rfl e
  obtain ⟨rfl, rfl⟩ := re_eq e1
  exact condFam_freshTop hc R8 (Nat.le_trans (Nat.le_succ _) hre) hcd hbo hget hfit ho hob
    fun z q hw => absurd hw tw_nil

/-- **After `+simple-next` and `+kerf`** (track CU7; `di_monoMerge`'s case): the merge block
`[merged] [mov merged pro] hop out`, the two call blocks hopping into it, and `+mono-try-call`: `condFam_freshTop`;
the old top's tree is `pro` at `out`, which the merge block defines. -/
theorem condFam_monoMerge {b : Bell} {key : Option Noun} {subNed : Need} {out pro : Nat} {R : List (Lazy S)}
    {γ : List Nat} {Gs : List (GEl S (List Nat))} {g g' : Comp.Gen Map} {x : Nat × Nat}
    (hc : CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out), R, γ) :: Gs)
      (GenSf.ofGen g))
    (e : (do
      let merged ← re
      let subPes ← re
      let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
      let proOpt ← re
      let proPes ← re
      let opt ← emit ⟨[], [callOp b key Option.none (flattenNeed subNed) proOpt], Termin.hop ⟨[some proOpt], merge⟩⟩
      let pes ← emit ⟨[], [callOp b key (some subPes) (flattenNeed subNed) proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o) : CM Map (Nat × Nat)) g = some (x, g')) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs) (GenSf.ofGen g') := by
  have Rg : RG g := hc.rg
  obtain ⟨merged, g1, e1, e⟩ := bind_some e
  obtain ⟨sp, g2, e2, e⟩ := bind_some e
  obtain ⟨merge, g3, e3, e⟩ := bind_some e
  obtain ⟨pO, g4, e4, e⟩ := bind_some e
  obtain ⟨pP, g5, e5, e⟩ := bind_some e
  obtain ⟨R1, F1, b1, s1⟩ := rg_qm (T := fun _ => True) QM.re' Rg e1
  obtain ⟨R2, F2, b2, s2⟩ := rg_qm (T := fun _ => True) QM.re' R1 e2
  obtain ⟨R3, F3, s3, m3, -, hm, b3, r3⟩ :=
    emitHop_run rfl R2 (((hc.jf _ (List.mem_cons_self ..) _ (List.mem_singleton_self _)).fr F1).fr F2) e3
  obtain ⟨R4, F4, b4, s4⟩ := rg_qm (T := fun _ => True) QM.re' R3 e4
  obtain ⟨R5, F5, b5, s5⟩ := rg_qm (T := fun _ => True) QM.re' R4 e5
  have hM5 : HasPar merge [merged] g5 := hasPar_stab _ _ _ _ F5 (hasPar_stab _ _ _ _ F4 ⟨_, m3, rfl⟩)
  obtain ⟨R8, hfit, ho, hob, hcd, hre, hbo, hget⟩ := monoTail_run R5 rfl rfl
    (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; exact jfit_hasPar R5 hM5 rfl)
    (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; exact jfit_hasPar R5 hM5 rfl) rfl rfl e
  have E1 := re_eq e1
  have E2 := re_eq e2
  have E3 := emit_eq e3 R2.drop
  have E4 := re_eq e4
  have E5 := re_eq e5
  have hr1 : g1.re = g.re + 1 := by rw [E1.2]
  have hr2 : g2.re = g1.re + 1 := by rw [E2.2]
  have hr4 : g4.re = g3.re + 1 := by rw [E4.2]
  have hr5 : g5.re = g4.re + 1 := by rw [E5.2]
  have hbo5 : g5.bo = g.bo + 1 := by rw [b5, b4, b3, b2, b1]
  have hc5 : g5.cond = g.cond := by rw [E5.2, E4.2, E3.2, E2.2, E1.2]
  have hbl2 : g2.blocks = g.blocks := by rw [E2.2, E1.2]
  have hbl5 : g5.blocks = HoonMap.put g.blocks g.bo ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩ := by
    rw [E5.2, E4.2, E3.2]
    show HoonMap.put g2.blocks g2.bo _ = _
    rw [hbl2, b2, b1]
  have hg5 : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [hget k (by omega), hbl5, HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have hmb : HoonMap.get g'.blocks g.bo = some ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩ := by
    rw [hget g.bo (by omega), hbl5, HoonMap.get_put, if_pos rfl]
  exact condFam_freshTop hc R8 (by omega) (hcd.trans hc5) (by omega) hg5 hfit (by omega) hob fun z q hw => by
    rw [gTree_next] at hw
    obtain ⟨-, rfl⟩ := tw_lazyReg (r := pro) hw
    exact ⟨g.bo, Nat.le_refl _, some 0, _, _, hmb, rfl, rfl⟩

/-- **`MonoKeep` at `CondFam`** (track CU7; was the open field `CondStepOpen.mono`), at the floor `keyDK`: the
`%done` goal with no memo key (`condFam_monoDone`), else `+simple-next` (`condFam_simpleNext`), `+kerf`
(`condFam_kerfU`; the keys of `cond` and the goal tree's registers below `re` from the potential above the floor,
carried over `+simple-next` by its count at `keyDK`) and the merge (`condFam_monoMerge`). -/
theorem monoKeep_condFam : MonoKeep (S := S)
    (fun Gs (g : Comp.Gen Map) => CondFam g0 rid laz0 Gs (GenSf.ofGen g)) (some (keyDK fun _ => false)) := by
  intro b key subNed goal R γ Gs hgj D hfl g x g' hP e hc gx
  rcases key with _ | k <;> cases goal
  rotate_left
  · exact condFam_monoDone hc e
  all_goals
    unfold monoBlocks at e
    dsimp only at e
    obtain ⟨nex, g1, e1, e⟩ := bind_some e
    obtain ⟨⟨out, pro⟩, g2, e2, e⟩ := bind_some e
    have T1 := kur_simpleNextL (dAx_keyDK (Map := Map) fun _ => false) _ g nex g1 hP.1 e1
    have gk1 : GXD (keyDK fun _ => false) g1 ([] ++ sarR nex.laz) :=
      gxd_of_countX (Xs := []) (Xs' := [])
        (gxd_floor hfl gx fun y => by simp only [List.nil_append, List.count_append]; omega) T1.1 T1.2.2.1
    have hth : NoA nex.th := simpleNextL_ends (goalJ_noA_iff.mp hgj) _ _ _ e1
    have C1 := condFam_simpleNext (g0 := g0) (rid := rid) (laz0 := laz0) _ R γ Gs hgj (GenSf.ofGen g) nex
      (GenSf.ofGen g1) hP.1 (by rw [liftS_ofGen, e1]; rfl) hc
      (gxd_floor (f := noD) (fun _ _ => Nat.zero_le _) gx fun y => by
        simp only [List.nil_append, List.count_append]; omega)
    exact condFam_monoMerge (condFam_kerfU nex R γ Gs hth e2 C1 (condLt_of_gxd gk1)
      fun y hy => (gxl_of_gxd (gxd_right gk1)).2 y hy) e

end Fam

#check @condLt_of_gxd
#check @emit_blk
#check @monoTryLoop_blk
#check @monoTail_run
#check @condFam_freshTop
#check @condFam_kerfU
#check @condFam_lazyShutU
#check @condFam_kerfE
#check @condFam_lazyShutE
#check @condFam_medeU
#check @condFam_medeE
#check @CondFam.dropTree
#check @CondFam.dropSub
#check @CondFam.pickAns
#check @condFam_leaf
#check @condFam_monoDone
#check @condFam_monoMerge
#check @monoKeep_condFam
#print axioms monoKeep_condFam

end Raw
end SkaModel
end Formalization
