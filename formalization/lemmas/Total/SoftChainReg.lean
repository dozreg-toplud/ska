import lemmas.Total.SoftWalkReg
import lemmas.Total.PesWalk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The walks of a soft call and the chain of its tries as regions (track TOT, run twenty-four, task 1)

* `softWalks_reg`: the blocks of `+soft-walks` (`softWalksM`, Hoon line 5862) are a `Reg` (`Reg.lean`): the walks
  one after the other (`Reg.app` over `softWalk_reg`), the result register of each defined in a block whose scope
  goes down to the bound given.
* `seg_reg`: a chain of blocks in the form of `PesReg.lean` (`Seg`: the blocks of `+mono-try-call`) is a `Reg`
  whose blocks have the whole chain below them as their scope.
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

/-! ## The walks -/

set_option maxHeartbeats 1600000 in
/-- **The blocks of `+soft-walks`.** -/
theorem softWalks_reg (B lo0 : Nat) : ∀ (wal : List SoftWalk) (nxt : Nat) (g : Comp.Gen TM) (ent : Nat)
    (g' : Comp.Gen TM),
    (softWalksM wal nxt : CM TM Nat) g = some (ent, g') → g.drop = false → Lab g → nxt + 1 = g.bo → lo0 ≤ nxt →
    (∀ w ∈ wal, w.1 < g.re ∧ w.2.2.2 < g.re ∧ B ≤ w.2.2.2) → (wal.map (·.2.2.2)).Nodup →
    (∀ b2, HoonMap.get g.blocks nxt = some b2 → b2.par = []) →
    ent + 1 = g'.bo ∧ (∀ b2, HoonMap.get g'.blocks ent = some b2 → b2.par = []) ∧
    ∃ lo, Reg B lo0 g g' lo (fun u => nxt ≤ u) (fun _ r => ∃ w ∈ wal, r = w.1) (fun r => ∃ w ∈ wal, r = w.1)
        (fun r => (∃ w ∈ wal, r = w.2.2.2) ∨ (g.re ≤ r ∧ r < g'.re)) ∧
      (∀ w ∈ wal, needHasNone w.2.1 = true →
        ∃ x b, g.bo ≤ x ∧ HoonMap.get g'.blocks x = some b ∧ w.2.2.2 ∈ blockDefs b ∧ lo x = lo0)
  | [], nxt, g, ent, g', hrun, hd, hl, hnx, hlo, hw, hnd, hp => by
    have e : some (nxt, g) = some (ent, g') := hrun
    cases e
    exact ⟨hnx, hp, fun _ => 0, Reg.refl hl _ _ _ _ _, fun w hw => absurd hw List.not_mem_nil⟩
  | w :: rest, nxt, g, ent, g', hrun, hd, hl, hnx, hlo, hw, hnd, hp => by
    rw [softWalksM_cons] at hrun
    obtain ⟨n1, g1, h1, h2⟩ := bindO_some hrun
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨e1, p1, lo1, R1, d1⟩ := softWalks_reg B lo0 rest nxt g n1 g1 h1 hd hl hnx hlo
      (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) hnd'.2 hp
    have hw0 := hw w List.mem_cons_self
    have hre1 := R1.re
    have hbo1 := R1.bo
    obtain ⟨e2, p2, lo2, R2, d2⟩ := softWalk_reg B w.2.1 w.1 w.2.2.1 w.2.2.2 n1 lo0 g1 ent g' h2
      (R1.drop.trans hd) R1.lab e1 (by omega) (by omega) (by omega) hw0.2.2 p1
    have hre2 := R2.re
    have hbo2 := R2.bo
    have hres : ∀ w' ∈ rest, w'.2.2.2 ≠ w.2.2.2 := fun w' hw' e =>
      hnd'.1 (List.mem_map.2 ⟨w', hw', e⟩)
    have RA := R1.app R2 (T := fun u => nxt ≤ u) (S := fun _ r => ∃ w' ∈ w :: rest, r = w'.1)
      (A := fun r => ∃ w' ∈ w :: rest, r = w'.1)
      (D := fun r => (∃ w' ∈ w :: rest, r = w'.2.2.2) ∨ (g.re ≤ r ∧ r < g'.re))
      (fun u hu => hu) (fun u hu => by have hu : n1 ≤ u := hu; show nxt ≤ u; omega)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : n1 ≤ j.there := (R2.jmp x b j hx hb hj).2.1
          omega)
      (fun x r _ _ hh => Or.inl (by
        obtain ⟨w', hw', e⟩ := hh
        exact ⟨w', List.mem_cons_of_mem _ hw', e⟩))
      (fun x r _ hh => ⟨w, List.mem_cons_self, hh.2⟩)
      (fun r hh => Or.inl (by
        obtain ⟨w', hw', e⟩ := hh
        exact ⟨w', List.mem_cons_of_mem _ hw', e⟩))
      (fun r hh => ⟨w, List.mem_cons_self, hh.2⟩)
      (by intro r hh
          rcases hh with ⟨w', hw', e⟩ | hh
          · exact Or.inl ⟨w', List.mem_cons_of_mem _ hw', e⟩
          · exact Or.inr ⟨hh.1, by omega⟩)
      (by intro r hh
          rcases hh with ⟨_, e⟩ | hh
          · exact Or.inl ⟨w, List.mem_cons_self, e⟩
          · exact Or.inr ⟨by omega, hh.2⟩)
      (by intro r h1 h2
          have h1 : (∃ w' ∈ rest, r = w'.2.2.2) ∨ (g.re ≤ r ∧ r < g1.re) := h1
          have h2 : (needHasNone w.2.1 = true ∧ r = w.2.2.2) ∨ (g1.re ≤ r ∧ r < g'.re) := h2
          rcases h1 with ⟨w', hw', e⟩ | h1
          · rcases h2 with ⟨_, e'⟩ | h2
            · exact hres w' hw' (by rw [← e, e'])
            · have := (hw w' (List.mem_cons_of_mem _ hw')).2.1; omega
          · rcases h2 with ⟨_, e'⟩ | h2
            · omega
            · omega)
    refine ⟨e2, p2, _, RA, fun w' hw' hn => ?_⟩
    rcases List.mem_cons.1 hw' with e | hw'
    · subst e
      obtain ⟨x, b, hx, hb, hdf, hlx⟩ := d2 hn
      refine ⟨x, b, by omega, hb, hdf, ?_⟩
      show (if x < g1.bo then lo1 x else lo2 x) = lo0
      rw [if_neg (by omega)]
      exact hlx
    · obtain ⟨x, b, hx, hb, hdf, hlx⟩ := d1 w' hw' hn
      have hx1 : x < g1.bo := R1.lab x b hb
      refine ⟨x, b, hx, by rw [R2.keep x hx1]; exact hb, hdf, ?_⟩
      show (if x < g1.bo then lo1 x else lo2 x) = lo0
      rw [if_pos hx1]
      exact hlx

/-! ## The chain of the tries -/

/-- The ops of a list define distinct registers when no two of them define the same one. -/
theorem nodup_of_uniq : ∀ (l : List Pole),
    (∀ (i i' : Nat) (op op' : Pole) (r : Nat), l[i]? = some op → l[i']? = some op' → aliasDst op = some r →
      aliasDst op' = some r → i = i') → (l.filterMap aliasDst).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have ih := nodup_of_uniq l (fun i i' op op' r h1 h2 h3 h4 => by
      have := h (i + 1) (i' + 1) op op' r (by simpa using h1) (by simpa using h2) h3 h4
      omega)
    cases hd : aliasDst a with
    | none => rw [List.filterMap_cons_none hd]; exact ih
    | some d =>
      rw [List.filterMap_cons_some hd]
      refine List.nodup_cons.2 ⟨fun hm => ?_, ih⟩
      obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 hm
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
      have := h 0 (i + 1) a op d (by simp) (by simpa using hi) hd hod
      omega

/-- **A chain of blocks is a region**: every block of the chain has the whole chain below it as its scope. -/
theorem seg_reg {L0 e B lo0 : Nat} {g g' : Comp.Gen TM} {src dfs : Nat → Prop} (h : Seg L0 e g g' src dfs)
    (hL : L0 + 1 = g.bo) (he : e < g.bo) (hlo : lo0 ≤ g.bo)
    (hpL : ∀ b2, HoonMap.get g.blocks L0 = some b2 → b2.par = [])
    (hpe : ∀ b2, HoonMap.get g.blocks e = some b2 → b2.par = []) :
    Reg B lo0 g g' (fun _ => g.bo) (fun u => u = L0 ∨ u = e ∨ g.bo ≤ u) (fun _ r => src r) (fun _ => False) dfs := by
  have hprev : ∀ x, g.bo ≤ x → prevL L0 e x < x ∧ (prevL L0 e x = e ∨ g.bo ≤ prevL L0 e x) := by
    intro x hx
    unfold prevL
    by_cases c : x = L0 + 1
    · rw [if_pos c]; exact ⟨by omega, Or.inl rfl⟩
    · rw [if_neg c]; exact ⟨by omega, Or.inr (by omega)⟩
  have hbd : ∀ x b, g.bo ≤ x → HoonMap.get g'.blocks x = some b → blockDefs b = b.body.filterMap aliasDst := by
    intro x b hx hb
    show b.par ++ b.body.filterMap aliasDst = _
    rw [(h.shape x b hx hb).1, List.nil_append]
  refine ⟨h.keep, h.bo, h.re, h.cond, h.drop, h.lab, ?_, fun y _ _ => hlo, ?_, h.defs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x b j hx hb hj
    rcases ((h.shape x b hx hb).2.1 j hj).2 with c | c
    · rw [c]; exact ⟨by omega, Or.inl rfl, fun y hy hlt _ => by omega⟩
    · rw [c]
      obtain ⟨p1, p2⟩ := hprev x hx
      refine ⟨p1, p2.imp_left (fun e' => by omega) |>.elim (fun e' => Or.inr (Or.inl ?_)) (fun e' => Or.inr (Or.inr e')), ?_⟩
      · rcases p2 with p2 | p2
        · exact p2
        · omega
      · intro y hy hlt hyx
        rcases p2 with p2 | p2
        · omega
        · unfold prevL at hlt p2 ⊢
          by_cases c' : x = L0 + 1
          · rw [if_pos c'] at p2; omega
          · rw [if_neg c'] at hlt; omega
  · intro x b i r hx hb hr
    rcases h.reads x b i r hx hb hr with c | ⟨y, b', hy, hb', hd⟩
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr ⟨y, b', hy, hx, hb', hd⟩))
  · intro x b hx hb
    rw [hbd x b hx hb]
    exact nodup_of_uniq b.body fun i i' op op' r h1 h2 h3 h4 =>
      (h.uniq x b x b i i' op op' r hx hx hb hb h1 h2 h3 h4).2
  · intro x b x' b' r hx hx' hb hb' hr hr'
    rw [hbd x b hx hb] at hr
    rw [hbd x' b' hx' hb'] at hr'
    obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 hr
    obtain ⟨op', hop', hod'⟩ := List.mem_filterMap.1 hr'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hop'
    exact (h.uniq x b x' b' i i' op op' r hx hx' hb hb' hi hi' hod hod').1
  · intro x b r hx hb hr
    rw [(h.shape x b hx hb).1] at hr
    cases hr
  · intro x b j r hx hb hj hr
    rw [((h.shape x b hx hb).2.1 j hj).1] at hr
    cases hr
  · intro x b j b2 hx hb hj hb2
    rw [((h.shape x b hx hb).2.1 j hj).1]
    have hpar : b2.par = [] := by
      rcases ((h.shape x b hx hb).2.1 j hj).2 with c | c
      · rw [c, h.keep L0 (by omega)] at hb2; exact hpL b2 hb2
      · rw [c] at hb2
        rcases (hprev x hx).2 with p2 | p2
        · rw [p2, h.keep e he] at hb2; exact hpe b2 hb2
        · exact (h.shape _ b2 p2 hb2).1
    rw [hpar]
    rfl
  · intro x b j hx hb _ hj
    exact ((h.shape x b hx hb).2.1 j hj).1
  · intro x b hx hb r hr
    rw [(h.shape x b hx hb).1, List.nil_append] at hr
    exact (h.shape x b hx hb).2.2 r hr
  · intro x b j hx hb hj hn
    rw [((h.shape x b hx hb).2.1 j hj).1] at hn
    cases hn

#print axioms softWalks_reg
#print axioms seg_reg

end Formalization.SkaModel.Total
