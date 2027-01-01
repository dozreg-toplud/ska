import proofs.Total.PesWalk
import proofs.Sound.Run.RunConv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The registers of the ops of `+conv`

`conv_static`: the ops of `+conv` read the register of the noun and what ops before them define (`KonOK`), define no
register twice, and define all registers of the parts.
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
open Formalization.SkaModel.Opt (ReadAt)

/-! ## `+conv` -/

theorem two_reads {op : Pole} {s d x : Nat} (hd : aliasDst op = some d) (hr : poleRegs op = [s, d])
    (h : x ∈ aliasReads op) : x = s := by
  unfold aliasReads at h
  rw [hd, hr] at h
  have h : x ∈ [s, d].erase d := h
  by_cases hsd : s = d
  · subst hsd; simpa using h
  · have e : [s, d].erase d = [s] := by simp [List.erase_cons, hsd]
    rw [e] at h
    simpa using h

/-- **The ops of `+conv`, by registers**: they read the noun's register and what ops before them define, define no
register twice, each one of the parts or new, and define all registers of the parts. -/
theorem conv_static : ∀ (ret : Rets) (r : Nat) (v : List Nat) (g g' : Comp.Gen TM) (ops : List Pole),
    conv r ret v g = some (ops, g') → v.length = ret.size → v.Nodup → (∀ x ∈ v, x < g.re) →
    KonOK (fun x => x = r) ops ∧ (ops.filterMap aliasDst).Nodup ∧
      (∀ d ∈ ops.filterMap aliasDst, d ∈ v ∨ (g.re ≤ d ∧ d < g'.re)) ∧ ∀ x ∈ v, x ∈ ops.filterMap aliasDst
  | Rets.one, r, [], g, g', ops, h, _, _, _ => by
    have h' : (none : Option (List Pole × Comp.Gen TM)) = some (ops, g') := by rw [← h, Comp.conv]
    cases h'
  | Rets.one, r, x :: v, g, g', ops, h, hl, _, _ => by
    have h' : some ([Pole.mov r x], g) = some (ops, g') := by rw [← h, Comp.conv]; rfl
    cases h'
    have hv : v = [] := by
      have : v.length + 1 = 1 := hl
      exact List.length_eq_zero_iff.1 (by omega)
    subst hv
    refine ⟨⟨fun y hy => two_reads rfl rfl hy, trivial⟩, ?_, fun d hd => Or.inl hd, fun y hy => hy⟩
    exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  | Rets.pair p q, r, v, g, g', ops, h, hl, hn, hlt => by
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
    have hl' : v.length = p.size + q.size := hl
    have a2 : g.re + 1 + 1 ≤ g3.re := (conv_regs p _ _ _ _ _ h3).2.1
    have b2 := (conv_regs q _ _ _ _ _ h4).2.1
    have hnt := (List.take_append_drop p.size v).symm ▸ hn
    rw [List.nodup_append] at hnt
    obtain ⟨n1, n2, n3⟩ := hnt
    obtain ⟨p1, p2, p3, p4⟩ := conv_static p _ _ _ _ _ h3 (by rw [List.length_take]; omega) n1
      (fun x hx => Nat.lt_of_lt_of_le (hlt x (List.mem_of_mem_take hx)) (show g.re ≤ g.re + 1 + 1 by omega))
    obtain ⟨q1, q2, q3, q4⟩ := conv_static q _ _ _ _ _ h4 (by rw [List.length_drop]; omega) n2
      (fun x hx => by have := hlt x (List.mem_of_mem_drop hx); omega)
    have p3' : ∀ d ∈ op.filterMap aliasDst, d ∈ v.take p.size ∨ (g.re + 2 ≤ d ∧ d < g3.re) := p3
    have ed : (Pole.cel r :: Pole.hed r g.re :: Pole.tal r (g.re + 1) :: (op ++ oq)).filterMap aliasDst =
        g.re :: (g.re + 1) :: (op.filterMap aliasDst ++ oq.filterMap aliasDst) := by
      rw [← List.filterMap_append]
      rfl
    refine ⟨⟨fun x hx => ?_, fun x hx => Or.inl (two_reads rfl rfl hx),
      fun x hx => Or.inl (Or.inl (two_reads rfl rfl hx)), KonOK.append (KonOK.mono (fun x hx => ?_) p1)
        (KonOK.mono (fun x hx => ?_) q1)⟩, ?_, ?_, ?_⟩
    · have hx : x ∈ [r] := hx
      exact List.mem_singleton.1 hx
    · exact Or.inl (Or.inr (by rw [hx]; rfl))
    · exact Or.inl (Or.inr (by rw [hx]; rfl))
    · rw [ed]
      have hge : ∀ d ∈ op.filterMap aliasDst ++ oq.filterMap aliasDst, d < g.re ∨ g.re + 2 ≤ d := by
        intro d hd
        rcases List.mem_append.1 hd with c | c
        · rcases p3' d c with c | c
          · exact Or.inl (hlt d (List.mem_of_mem_take c))
          · exact Or.inr c.1
        · rcases q3 d c with c | c
          · exact Or.inl (hlt d (List.mem_of_mem_drop c))
          · right; omega
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨p2, q2, ?_⟩⟩⟩
      · rcases List.mem_cons.1 hm with c | c
        · omega
        · have := hge _ c; omega
      · have := hge _ hm; omega
      · intro x hx y hy hxy
        subst hxy
        rcases p3' x hx with c | c <;> rcases q3 x hy with c' | c'
        · exact n3 x c x c' rfl
        · have := hlt x (List.mem_of_mem_take c); omega
        · have := hlt x (List.mem_of_mem_drop c'); omega
        · omega
    · intro d hd
      rw [ed] at hd
      rcases List.mem_cons.1 hd with c | hd
      · right; omega
      · rcases List.mem_cons.1 hd with c | hd
        · right; omega
        · rcases List.mem_append.1 hd with c | c
          · rcases p3' d c with c | c
            · exact Or.inl (List.mem_of_mem_take c)
            · right; omega
          · rcases q3 d c with c | c
            · exact Or.inl (List.mem_of_mem_drop c)
            · right; omega
    · intro x hx
      rw [ed]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.2 ?_))
      rw [← List.take_append_drop p.size v] at hx
      rcases List.mem_append.1 hx with c | c
      · exact Or.inl (p4 x c)
      · exact Or.inr (q4 x c)

end Formalization.SkaModel.Total
