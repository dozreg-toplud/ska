import lemmas.Total.SoftChainReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The blocks of the free path of `+soft-emit` as one run (track TOT, run twenty-four, task 1)

`cold_reg`: the blocks that the free path of `+soft-emit` emits behind `+soft-cons` are one `Reg` (`Reg.lean`)
from the label `N`:

* the block `pes` (label `N`, a `Reg` handed in: the subject-version call of the kind), which reads `rub`;
* `fail0` (label `N + 1`): the ops `kon` of `+soft-cons`, then a hop to `pes`;
* the blocks of the walks (`softWalksM`), entered at `fail`;
* the chain of the tries (`+mono-try-call` of each), from `first` down to `plain`, with the side exit `fail`.

The registers read from outside are in `Sx`, those passed from outside in `Sa` (or what the block `pes` passes);
the registers defined are those of the needs of the tries or new.  The facts about the chain that the step
needs are given with it: a new block that jumps to `plain` is the lowest block of the chain, above which (in its
scope) every register of the needs of the tries is defined; the block `first` has no parameter.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

set_option maxHeartbeats 3200000 in
/-- **The blocks of the free path behind `+soft-cons`** (see the head of the file). -/
theorem cold_reg {B N K M : Nat} {g2 gp gf gW g6 : Comp.Gen TM} {lo1 : Nat → Nat} {T1 A1 D1 : Nat → Prop}
    {Sx Sa : Nat → Prop} {wal : List SoftWalk} {kon : List Pole} {rub fail0 fail first plain : Nat}
    {req : List (Nat × Need)}
    (R1 : Reg B N g2 gp lo1 T1 (fun _ r => r = rub) A1 D1)
    (hN : g2.bo = N) (hbp : gp.bo = N + 1) (hdp : gp.drop = false)
    (hpp : ∀ b2, HoonMap.get gp.blocks N = some b2 → b2.par = [])
    (hT1 : ∀ t, T1 t → t ≠ plain) (hD1 : ∀ r, D1 r → M ≤ r ∧ r < gp.re) (hBM : B ≤ M) (hMle : M ≤ g2.re)
    (hBK : K ≤ B) (hB2 : B ≤ g2.re) (hpl : plain < N)
    (hppl : ∀ b2, HoonMap.get g2.blocks plain = some b2 → b2.par = [])
    (hf0 : (emit ⟨[], kon, Termin.hop (jmp0 N)⟩ : CM TM Nat) gp = some (fail0, gf))
    (hw : (softWalksM wal fail0 : CM TM Nat) gf = some (fail, gW))
    (hfold : (req.foldlM (fun nxt (rm : Nat × Need) => monoTryLoop fail rm.2 rm.1 nxt) plain : CM TM Nat) gW =
      some (first, g6))
    (hwal : ∀ w ∈ wal, w.1 < g2.re ∧ w.2.2.2 < M ∧ B ≤ w.2.2.2 ∧ needHasNone w.2.1 = true ∧ Sx w.1 ∧ Sa w.1)
    (hwnd : (wal.map (·.2.2.2)).Nodup)
    (hknd : (kon.filterMap aliasDst).Nodup)
    (hkd : ∀ d ∈ kon.filterMap aliasDst, B ≤ d ∧ d < M)
    (hkw : ∀ w ∈ wal, w.2.2.2 ∉ kon.filterMap aliasDst)
    (hkr : ∀ p ∈ kon, ∀ x ∈ poleRegs p, x < g2.re)
    (hK : KonOK (fun r => Sx r ∨ ∃ w ∈ wal, r = w.2.2.2) kon)
    (hrub : Sx rub ∨ (∃ w ∈ wal, rub = w.2.2.2) ∨ rub ∈ kon.filterMap aliasDst)
    (hrnd : (reqFlat req).Nodup) (hrK : ∀ x ∈ reqFlat req, x < K)
    (hrs : ∀ rm ∈ req, rm.1 < g2.re ∧ Sx rm.1) (hrne : ∃ rm ∈ req, rm.2 ≠ Need.none) :
    first + 1 = g6.bo ∧ N ≤ first ∧
    ∃ lo, Reg B N g2 g6 lo (fun t => T1 t ∨ N ≤ t ∨ t = plain) (fun _ r => Sx r) (fun r => A1 r ∨ Sa r)
        (fun r => r ∈ reqFlat req ∨ D1 r ∨ (B ≤ r ∧ r < M) ∨ (gp.re ≤ r ∧ r < g6.re)) ∧
      (∀ x b j, N ≤ x → HoonMap.get g6.blocks x = some b → j ∈ getJmps b.fin → j.there = plain →
        ∀ r ∈ reqFlat req, ∃ y b', x ≤ y ∧ lo y ≤ x ∧ HoonMap.get g6.blocks y = some b' ∧ r ∈ blockDefs b') ∧
      (∀ r ∈ reqFlat req, ∃ y b', N ≤ y ∧ HoonMap.get g6.blocks y = some b' ∧ r ∈ blockDefs b') ∧
      (∀ b, HoonMap.get g6.blocks first = some b → b.par = []) := by
  have hre1 := R1.re
  -- the block `fail0`
  obtain ⟨ef, ebf, erf, ecf, edf, hgf, R2⟩ := reg_emit (B := B) (lo0 := N) (fun _ => N) (T := fun t => t = N)
    (Src := fun _ r => Sx r ∨ ∃ w ∈ wal, r = w.2.2.2) (ASrc := fun _ => False)
    (Dfs := fun r => r ∈ kon.filterMap aliasDst) hf0 hdp R1.lab
    (fun j hj => by
      have := hop_jmp hj
      subst this
      exact ⟨by show N < gp.bo; omega, rfl⟩)
    (Nat.le_refl _)
    (fun i r hr => by
      rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨_, hf⟩
      · rcases hK.read hop hrr with c | c
        · exact Or.inr (Or.inr c)
        · exact Or.inr (Or.inl c)
      · simp [finRegs, jmp0, jmpRegs] at hf)
    (fun r hr => by simpa [blockDefs] using hr)
    (by simpa [blockDefs] using hknd)
    (fun r hr => by cases hr)
    (fun j hj r hr => by
      have := hop_jmp hj
      subst this
      simp [jmp0] at hr)
    (fun j hj b2 hb2 => by
      have := hop_jmp hj
      subst this
      rw [hpp b2 hb2]
      rfl)
    (fun h => by simp [twoWay] at h)
    (fun r hr => by
      rcases List.mem_append.1 hr with c | c
      · cases c
      · rcases List.mem_append.1 c with c | c
        · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 c
          have := hkr p hp r hx
          omega
        · simp [finRegs, jmp0, jmpRegs] at c)
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
  have hbf : gf.bo = N + 2 := by rw [ebf, hbp]
  have hdf : gf.drop = false := by rw [edf]; exact hdp
  have hef : fail0 = N + 1 := by rw [ef, hbp]
  subst hef
  -- the walks
  obtain ⟨e3, p3, lo3, R3, d3⟩ := softWalks_reg B N wal (N + 1) gf fail gW hw hdf R2.lab (by omega) (by omega)
    (fun w hw' => by
      obtain ⟨a, b, c, _⟩ := hwal w hw'
      rw [erf]
      exact ⟨by omega, by omega, c⟩) hwnd
    (fun b2 hb2 => by
      rw [← hbp, hgf] at hb2
      cases hb2
      rfl)
  have h3re := R3.re
  have h3bo := R3.bo
  have hbW : gW.bo = fail + 1 := e3.symm
  have hdW : gW.drop = false := by rw [R3.drop]; exact hdf
  -- the chain of the tries
  obtain ⟨SG, hfirst, hdefs, hne⟩ := pesFold_seg (L0 := fail) (e := plain) (K := K)
    (f := fun nxt (rm : Nat × Need) => monoTryLoop fail rm.2 rm.1 nxt) (fun _ _ => rfl) req plain gW first g6
    hfold hdW R3.lab (by omega) (by unfold prevL; rw [if_pos hbW]) hrnd hrK (by omega)
    (fun rm hrm => by have := (hrs rm hrm).1; omega)
  have h4re := SG.re
  have hlt := hne hrne
  have R4 := seg_reg (B := B) (lo0 := N) SG hbW.symm (by omega : plain < gW.bo) (by omega : N ≤ gW.bo) p3
    (fun b2 hb2 => hppl b2 (by
      rw [R3.keep plain (by omega), R2.keep plain (by omega), R1.keep plain (by omega)] at hb2
      exact hb2))
  -- `pes` and `fail0`
  have RA := Reg.app (T := fun t => T1 t ∨ N ≤ t) (S := fun _ r => Sx r ∨ ∃ w ∈ wal, r = w.2.2.2)
    (A := fun r => A1 r ∨ Sa r) (D := fun r => D1 r ∨ r ∈ kon.filterMap aliasDst) R1 R2
    (fun t ht => Or.inl ht) (fun t ht => Or.inr (by have ht : t = N := ht; omega))
    (fun x b j hx hb hj y hy hy' hlt' => by
      have h1 : j.there = N := (R2.jmp x b j hx hb hj).2.1
      omega)
    (fun x r hx hx' hs => by
      have hs : r = rub := hs
      rw [hs]
      rcases hrub with c | c | c
      · exact Or.inl (Or.inl c)
      · exact Or.inl (Or.inr c)
      · exact Or.inr ⟨gp.bo, _, Nat.le_refl _, by show N ≤ x; omega, hgf, by simpa [blockDefs] using c⟩)
    (fun x r hx hs => hs)
    (fun r hr => Or.inl (Or.inl hr)) (fun r hr => hr.elim)
    (fun r hr => Or.inl hr) (fun r hr => Or.inr hr)
    (fun r h1 h2 => by
      have := hD1 r h1
      have := hkd r h2
      omega)
  -- the walks behind them
  have RB := Reg.app (T := fun t => T1 t ∨ N ≤ t) (S := fun _ r => Sx r) (A := fun r => A1 r ∨ Sa r)
    (D := fun r => D1 r ∨ (B ≤ r ∧ r < M) ∨ (gp.re ≤ r ∧ r < gW.re)) RA R3
    (fun t ht => ht) (fun t ht => Or.inr (by have ht : N + 1 ≤ t := ht; omega))
    (fun x b j hx hb hj y hy hy' hlt' => by
      have h1 : N + 1 ≤ j.there := (R3.jmp x b j hx hb hj).2.1
      omega)
    (fun x r hx hx' hs => by
      rcases hs with c | ⟨w, hw', c⟩
      · exact Or.inl c
      · obtain ⟨y, b', hy, hb', hd, hlo⟩ := d3 w hw' (hwal w hw').2.2.2.1
        exact Or.inr ⟨y, b', hy, by rw [hlo]; omega, hb', by rw [c]; exact hd⟩)
    (fun x r hx hs => by
      obtain ⟨w, hw', c⟩ := hs
      rw [c]
      exact (hwal w hw').2.2.2.2.1)
    (fun r hr => Or.inl hr)
    (fun r hr => by
      obtain ⟨w, hw', c⟩ := hr
      rw [c]
      exact Or.inr (hwal w hw').2.2.2.2.2)
    (fun r hr => by
      rcases hr with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hkd r h1)))
    (fun r hr => by
      rcases hr with ⟨w, hw', c⟩ | h2
      · have := hwal w hw'
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    (fun r h1 h2 => by
      rcases h1 with h1 | h1
      · have := hD1 r h1
        rcases h2 with ⟨w, hw', c⟩ | h2
        · have := (hwal w hw').2.1
          omega
        · omega
      · have := hkd r h1
        rcases h2 with ⟨w, hw', c⟩ | h2
        · exact hkw w hw' (by rw [← c]; exact h1)
        · omega)
  -- the chain behind them
  have RC := Reg.app (T := fun t => T1 t ∨ N ≤ t ∨ t = plain) (S := fun _ r => Sx r) (A := fun r => A1 r ∨ Sa r)
    (D := fun r => r ∈ reqFlat req ∨ D1 r ∨ (B ≤ r ∧ r < M) ∨ (gp.re ≤ r ∧ r < g6.re)) RB R4
    (fun t ht => ht.elim Or.inl (fun c => Or.inr (Or.inl c)))
    (fun t ht => by
      rcases ht with c | c | c
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr c)
      · exact Or.inr (Or.inl (by omega)))
    (fun x b j hx hb hj y hy hy' hlt' => by
      have hT := (R4.jmp x b j hx hb hj).2.1
      have hl := RB.lob y hy hy'
      rcases hT with c | c | c
      · omega
      · rw [c]
        exact Nat.lt_of_lt_of_le hpl hl
      · omega)
    (fun x r hx hx' hs => Or.inl hs)
    (fun x r hx hs => by
      obtain ⟨rm, hrm, c⟩ := hs
      rw [c]
      exact (hrs rm hrm).2)
    (fun r hr => Or.inl hr) (fun r hr => hr.elim)
    (fun r hr => by
      rcases hr with c | c | c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr ⟨c.1, by omega⟩)))
    (fun r hr => by
      rcases hr with c | c
      · exact Or.inl c
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, c.2⟩)))
    (fun r h1 h2 => by
      have hd1 : D1 r → M ≤ r ∧ r < gp.re := hD1 r
      rcases h2 with c | c
      · have := hrK r c
        rcases h1 with h1 | h1 | h1
        · have := hd1 h1
          omega
        · omega
        · omega
      · rcases h1 with h1 | h1 | h1
        · have := hd1 h1
          omega
        · omega
        · omega)
  have hfi : first + 1 = g6.bo := by
    rw [hfirst]
    unfold prevL
    rw [if_neg (by omega)]
    omega
  refine ⟨hfi, by omega, _, RC, fun x b j hx hb hj hjp r hr => ?_, fun r hr => ?_,
    fun b hb => (SG.shape first b (by omega) hb).1⟩
  · -- a new block that jumps to `plain` is the lowest block of the chain
    have hxW : gW.bo ≤ x := by
      refine Nat.le_of_not_lt fun hlt' => ?_
      have hb' : HoonMap.get gW.blocks x = some b := by rw [← R4.keep x hlt']; exact hb
      rcases (RB.jmp x b j (by omega) hb' hj).2.1 with c | c
      · exact hT1 _ c hjp
      · omega
    have hx' : x = gW.bo := by
      rcases ((SG.shape x b hxW hb).2.1 j hj).2 with c | c
      · omega
      · unfold prevL at c
        by_cases cx : x = fail + 1
        · omega
        · rw [if_neg cx] at c
          omega
    obtain ⟨y, b', hy, hb', hd⟩ := hdefs r hr
    refine ⟨y, b', by omega, ?_, hb', hd⟩
    show (if y < gW.bo then _ else gW.bo) ≤ x
    rw [if_neg (by omega)]
    omega
  · obtain ⟨y, b', hy, hb', hd⟩ := hdefs r hr
    exact ⟨y, b', by omega, hb', hd⟩

#print axioms cold_reg

end Formalization.SkaModel.Total
