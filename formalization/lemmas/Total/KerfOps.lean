import lemmas.RunS.RunLook
import lemmas.Total.PreStraight

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The ops of `+kern-need` and `+sure-require-look`: which op defines, which reads (track TOT, run twenty-one)

`+kerf` (Hoon 5088) puts, in front of the block of each part of the need, the ops of `+sure-require-look` and of
`+kern-need`.  For the step of `+kerf` in (OPT-INV) (`KerfMid`, `PreWire.lean`) the single-assignment clauses need
of these ops:

* what they DEFINE: the registers of the need, each once, and new registers (`List.Perm` with the need's
  registers and a list of new ones);
* what they READ: op `i` reads the source register or a destination of an earlier op (`RdP`).

`kernLoop_sh`, `lookPath_sh`, `lookFold_sh`, `sureRequireLook_sh` are these two facts for the loops.  The laws of
track RN1 (`kernLoop_dfs`, `kernLoop_regs`, `lookPath_sem`, `lookPath_dst`) give the registers but not the order
of definition and use inside the list.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)

/-! ## Destinations and reads of a list of ops -/

/-- The destinations of a list of ops. -/
def dsts (l : List Pole) : List Nat := l.filterMap aliasDst

theorem dsts_nil : dsts [] = [] := rfl

theorem dsts_append (a b : List Pole) : dsts (a ++ b) = dsts a ++ dsts b := List.filterMap_append ..

theorem dsts_cons_some {op : Pole} {d : Nat} (h : aliasDst op = some d) (l : List Pole) :
    dsts (op :: l) = d :: dsts l := by
  simp [dsts, List.filterMap_cons, h]

theorem dsts_cons_none {op : Pole} (h : aliasDst op = none) (l : List Pole) : dsts (op :: l) = dsts l := by
  simp [dsts, List.filterMap_cons, h]

/-- **Op `i` reads a register of `S` or a destination of an earlier op.** -/
def RdP : (Nat → Prop) → List Pole → Prop
  | _, [] => True
  | S, op :: rest => (∀ x ∈ aliasReads op, S x) ∧ RdP (fun x => aliasDst op = some x ∨ S x) rest

theorem RdP.mono : ∀ {l : List Pole} {S S' : Nat → Prop}, (∀ x, S x → S' x) → RdP S l → RdP S' l
  | [], _, _, _, _ => trivial
  | _ :: rest, _, _, hs, h =>
    ⟨fun x hx => hs x (h.1 x hx), RdP.mono (l := rest) (fun x hx => hx.imp id (hs x)) h.2⟩

theorem RdP.append : ∀ {a b : List Pole} {S : Nat → Prop}, RdP S a → RdP (fun x => x ∈ dsts a ∨ S x) b →
    RdP S (a ++ b)
  | [], b, S, _, hb => RdP.mono (l := b) (fun x hx => hx.elim (fun h => nomatch h) id) hb
  | op :: a, b, S, ha, hb => by
    show (∀ x ∈ aliasReads op, S x) ∧ RdP (fun x => aliasDst op = some x ∨ S x) (a ++ b)
    refine ⟨ha.1, RdP.append (a := a) ha.2 (RdP.mono (l := b) (fun x hx => ?_) hb)⟩
    rcases hx with hx | hx
    · cases hd : aliasDst op with
      | none => rw [dsts_cons_none hd] at hx; exact Or.inl hx
      | some d =>
        rw [dsts_cons_some hd] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
    · exact Or.inr (Or.inr hx)

/-- Ops that read nothing. -/
theorem RdP.of_noreads : ∀ {l : List Pole} {S : Nat → Prop}, (∀ op ∈ l, aliasReads op = []) → RdP S l
  | [], _, _ => trivial
  | op :: rest, _, h =>
    ⟨fun x hx => (by rw [h op List.mem_cons_self] at hx; cases hx),
      RdP.of_noreads (l := rest) fun op' h' => h op' (List.mem_cons_of_mem _ h')⟩

/-- The indexed reading of `RdP`. -/
theorem RdP.get : ∀ {l : List Pole} {S : Nat → Prop}, RdP S l → ∀ (i : Nat) (op : Pole), l[i]? = some op →
    ∀ x ∈ aliasReads op, S x ∨ x ∈ dsts (l.take i)
  | [], _, _, i, op, h, _, _ => by simp at h
  | op0 :: rest, S, h, 0, op, hi, x, hx => by
    simp at hi; subst hi
    exact Or.inl (h.1 x hx)
  | op0 :: rest, S, h, i + 1, op, hi, x, hx => by
    have hi' : rest[i]? = some op := by simpa using hi
    rcases RdP.get (l := rest) h.2 i op hi' x hx with h1 | h1
    · rcases h1 with h1 | h1
      · refine Or.inr ?_
        rw [List.take_succ_cons, dsts_cons_some h1]
        exact List.mem_cons_self
      · exact Or.inl h1
    · refine Or.inr ?_
      rw [List.take_succ_cons]
      cases hd : aliasDst op0 with
      | none => rw [dsts_cons_none hd]; exact h1
      | some d => rw [dsts_cons_some hd]; exact List.mem_cons_of_mem _ h1

/-- The destination of an op is one of its registers. -/
theorem aliasDst_mem {op : Pole} {d : Nat} (h : aliasDst op = some d) : d ∈ poleRegs op := by
  cases op <;> simp [aliasDst] at h <;> subst h <;> simp [poleRegs]

/-- **The reads of a renamed op** are the renamed reads, for ANY renaming (as lists, up to the order). -/
theorem aliasReads_ren_perm (ρ : Nat → Nat) (op : Pole) :
    (aliasReads (renPole ρ op)).Perm ((aliasReads op).map ρ) := by
  unfold aliasReads
  rw [aliasDst_ren, poleRegs_ren]
  cases hd : aliasDst op with
  | none => exact List.Perm.refl _
  | some d =>
    show (((poleRegs op).map ρ).erase (ρ d)).Perm (((poleRegs op).erase d).map ρ)
    have h1 : ((poleRegs op).map ρ).Perm (ρ d :: ((poleRegs op).erase d).map ρ) :=
      (List.perm_cons_erase (aliasDst_mem hd)).map ρ
    have h2 := h1.erase (ρ d)
    rwa [List.erase_cons_head] at h2

/-- `RdP` under a renaming that takes the sources into the sources. -/
theorem RdP.ren (ρ : Nat → Nat) : ∀ {l : List Pole} {S S' : Nat → Prop}, (∀ x, S x → S' (ρ x)) → RdP S l →
    RdP S' (l.map (renPole ρ))
  | [], _, _, _, _ => trivial
  | op :: rest, S, S', hs, h => by
    refine ⟨fun x hx => ?_, RdP.ren ρ (l := rest) (fun x hx => ?_) h.2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((aliasReads_ren_perm ρ op).subset hx)
      exact hs y (h.1 y hy)
    · rcases hx with hx | hx
      · exact Or.inl (by rw [aliasDst_ren, hx]; rfl)
      · exact Or.inr (hs x hx)

theorem dsts_ren (ρ : Nat → Nat) (l : List Pole) : dsts (l.map (renPole ρ)) = (dsts l).map ρ := defs_ren ρ l

/-- Two ops of a list with distinct destinations that define the same register are the same op. -/
theorem dsts_index : ∀ {l : List Pole}, (dsts l).Nodup → ∀ {i j : Nat} {a b : Pole} {r : Nat}, l[i]? = some a →
    l[j]? = some b → aliasDst a = some r → aliasDst b = some r → i = j
  | [], _, i, _, a, _, _, h, _, _, _ => by simp at h
  | op :: rest, hn, i, j, a, b, r, hi, hj, ha, hb => by
    have mem : ∀ {k : Nat} {c : Pole}, rest[k]? = some c → aliasDst c = some r → r ∈ dsts rest := fun hk hc =>
      List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk, hc⟩
    have tail : (dsts rest).Nodup := by
      cases hd : aliasDst op with
      | none => rw [dsts_cons_none hd] at hn; exact hn
      | some d => rw [dsts_cons_some hd] at hn; exact (List.nodup_cons.1 hn).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp at hi; subst hi
        have hj' : rest[j]? = some b := by simpa using hj
        rw [dsts_cons_some ha] at hn
        exact absurd (mem hj' hb) (List.nodup_cons.1 hn).1
    | succ i =>
      have hi' : rest[i]? = some a := by simpa using hi
      cases j with
      | zero =>
        simp at hj; subst hj
        rw [dsts_cons_some hb] at hn
        exact absurd (mem hi' ha) (List.nodup_cons.1 hn).1
      | succ j =>
        have hj' : rest[j]? = some b := by simpa using hj
        rw [dsts_index (l := rest) tail hi' hj' ha hb]

/-! ## Lists of new registers -/

/-- Two lists without repeats in ranges one below the other. -/
theorem nodup_ranges {l1 l2 : List Nat} {b : Nat} (h1 : l1.Nodup) (h2 : l2.Nodup) (hlt : ∀ x ∈ l1, x < b)
    (hge : ∀ y ∈ l2, b ≤ y) : (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  exact ⟨h1, h2, fun x hx y hy e => by have := hlt x hx; have := hge y hy; omega⟩

/-- The count of one element, kept folded for `omega`. -/
def cnt1 (a d : Nat) : Nat := List.count a [d]

theorem count_cons' (a d : Nat) (l : List Nat) : List.count a (d :: l) = cnt1 a d + List.count a l := by
  rw [show d :: l = [d] ++ l from rfl, List.count_append]; rfl

/-! ## `+kern-need` -/

/-- **What the loop of `+kern-need` does**: only `re-gen` grows; the ops it puts in front define the registers of
the need, each once, and new registers; each reads the source or a destination of an earlier one. -/
@[reducible] def KSh (regs : List Nat) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (acc : List Pole) (g g' : Comp.Gen TM) (ops : List Pole), k r acc g = some (ops, g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∃ (new : List Pole) (F : List Nat), ops = new ++ acc ∧
      (dsts new).Perm (regs ++ F) ∧ F.Nodup ∧ (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧ RdP (· = r) new

theorem reads_mov {s d x : Nat} (h : x ∈ aliasReads (Pole.mov s d)) : x = s := by
  simp only [aliasReads, aliasDst, poleRegs] at h
  by_cases e : s = d
  · subst e; simpa using h
  · have : ([s, d] : List Nat).erase d = [s] := by simp [e]
    rw [this] at h; simpa using h

theorem reads_hed {s d x : Nat} (h : x ∈ aliasReads (Pole.hed s d)) : x = s := by
  simp only [aliasReads, aliasDst, poleRegs] at h
  by_cases e : s = d
  · subst e; simpa using h
  · have : ([s, d] : List Nat).erase d = [s] := by simp [e]
    rw [this] at h; simpa using h

theorem reads_tal {s d x : Nat} (h : x ∈ aliasReads (Pole.tal s d)) : x = s := by
  simp only [aliasReads, aliasDst, poleRegs] at h
  by_cases e : s = d
  · subst e; simpa using h
  · have : ([s, d] : List Nat).erase d = [s] := by simp [e]
    rw [this] at h; simpa using h

theorem reads_cel {p x : Nat} (h : x ∈ aliasReads (Pole.cel p)) : x = p := by
  simpa [aliasReads, aliasDst, poleRegs] using h

theorem reads_imm (n : Noun) (d : Nat) : aliasReads (Pole.imm n d) = [] := by
  simp [aliasReads, aliasDst, poleRegs]

theorem dsts_imms (l : List Nat) : dsts (l.map fun x => Pole.imm (A 0) x) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, dsts_cons_some (d := a) rfl, ih]

theorem dsts_laxWhole (src g r : Nat) (h t : Need) :
    dsts (laxWholeOps src g r h t) = r :: g :: (flattenNeed h ++ flattenNeed t) := by
  unfold laxWholeOps
  rw [dsts_cons_some (d := r) rfl, dsts_cons_some (d := g) rfl, dsts_imms]

theorem rdP_laxWhole {S : Nat → Prop} (src g r : Nat) (h t : Need) (hs : S src) :
    RdP S (laxWholeOps src g r h t) := by
  refine ⟨fun x hx => by rw [reads_mov hx]; exact hs, RdP.of_noreads fun op hop => ?_⟩
  rcases List.mem_cons.1 hop with rfl | hop
  · exact reads_imm _ _
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hop
    exact reads_imm _ _

theorem kernBoth_sh {rh rt : List Nat} {kh kt : Nat → List Pole → CM TM (List Pole)} (hh : KSh rh kh)
    (ht : KSh rt kt) (d : Nat) : KSh (d :: (rh ++ rt)) (fun r acc => kernBoth r d kh kt acc) := by
  intro r acc g g' ops h
  unfold kernBoth at h
  obtain ⟨xt, g1, e1, h⟩ := bindC_some h
  cases e1
  obtain ⟨ops1, g2, e2, h⟩ := bindC_some h
  obtain ⟨hg2, hre2, T, FT, rfl, pT, ndT, frT, rdT⟩ := ht g.re acc _ g2 ops1 e2
  obtain ⟨xh, g3, e3, h⟩ := bindC_some h
  cases e3
  obtain ⟨ops2, g4, e4, h⟩ := bindC_some h
  obtain ⟨hg4, hre4, H, FH, rfl, pH, ndH, frH, rdH⟩ := hh g2.re _ _ g4 ops2 e4
  have hre2' : g.re + 1 ≤ g2.re := hre2
  have hre4' : g2.re + 1 ≤ g4.re := hre4
  replace frT : ∀ x ∈ FT, g.re + 1 ≤ x ∧ x < g2.re := frT
  replace frH : ∀ x ∈ FH, g2.re + 1 ≤ x ∧ x < g4.re := frH
  by_cases hrd : r = d
  · simp [hrd, crashM] at h
  · simp only [hrd, if_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by rw [hg4, hg2], by omega, ?_⟩
    -- the two tests `ops1 ≠ ops`
    have tT : (T ++ acc ≠ acc) ↔ T ≠ [] := by simp
    by_cases hT : T = []
    · subst hT
      have rtE : rt = [] ∧ FT = [] := by simpa using pT.symm.eq_nil
      obtain ⟨rfl, rfl⟩ := rtE
      by_cases hH : H = []
      · subst hH
        have rhE : rh = [] ∧ FH = [] := by simpa using pH.symm.eq_nil
        obtain ⟨rfl, rfl⟩ := rhE
        refine ⟨[Pole.mov r d, Pole.cel d], [], by simp, ?_, List.nodup_nil, fun x hx => (nomatch hx), ?_⟩
        · rw [dsts_cons_some (d := d) rfl, dsts_cons_none rfl]; simp [dsts_nil]
        · exact ⟨fun x hx => reads_mov hx, fun x hx => Or.inl (by rw [reads_cel hx]; rfl), trivial⟩
      · refine ⟨Pole.mov r d :: Pole.cel d :: Pole.hed d g2.re :: H, g2.re :: FH, by simp [hH], ?_, ?_, ?_, ?_⟩
        · rw [dsts_cons_some (d := d) rfl, dsts_cons_none rfl, dsts_cons_some (d := g2.re) rfl]
          rw [List.perm_iff_count] at pH ⊢
          intro a
          have := pH a
          simp only [List.count_append, count_cons' a d, count_cons' a g2.re, List.append_nil] at this ⊢
          omega
        · exact List.nodup_cons.2 ⟨fun hx => (by have := (frH _ hx).1; omega), ndH⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · have := frH x hx; omega
        · refine ⟨fun x hx => reads_mov hx, fun x hx => Or.inl (by rw [reads_cel hx]; rfl),
            fun x hx => Or.inr (Or.inl (by rw [reads_hed hx]; rfl)), RdP.mono (fun x hx => Or.inl (by rw [hx]; rfl)) rdH⟩
    · by_cases hH : H = []
      · subst hH
        have rhE : rh = [] ∧ FH = [] := by simpa using pH.symm.eq_nil
        obtain ⟨rfl, rfl⟩ := rhE
        refine ⟨Pole.mov r d :: Pole.cel d :: Pole.tal d g.re :: T, g.re :: FT, by simp [hT], ?_, ?_, ?_, ?_⟩
        · rw [dsts_cons_some (d := d) rfl, dsts_cons_none rfl, dsts_cons_some (d := g.re) rfl]
          rw [List.perm_iff_count] at pT ⊢
          intro a
          have := pT a
          simp only [List.count_append, count_cons' a d, count_cons' a g.re, List.nil_append] at this ⊢
          omega
        · exact List.nodup_cons.2 ⟨fun hx => (by have := (frT _ hx).1; omega), ndT⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · have := frT x hx
            have h1 : g.re + 1 ≤ x := this.1
            omega
        · refine ⟨fun x hx => reads_mov hx, fun x hx => Or.inl (by rw [reads_cel hx]; rfl),
            fun x hx => Or.inr (Or.inl (by rw [reads_tal hx]; rfl)), RdP.mono (fun x hx => Or.inl (by rw [hx]; rfl)) rdT⟩
      · refine ⟨Pole.mov r d :: Pole.cel d :: (Pole.hed d g2.re :: H ++ Pole.tal d g.re :: T),
          (g.re :: FT) ++ (g2.re :: FH), by simp [hT, hH], ?_, ?_, ?_, ?_⟩
        · rw [dsts_cons_some (d := d) rfl, dsts_cons_none rfl, dsts_append, dsts_cons_some (d := g2.re) rfl,
            dsts_cons_some (d := g.re) rfl]
          rw [List.perm_iff_count] at pT pH ⊢
          intro a
          have := pT a
          have := pH a
          simp only [List.count_append, count_cons' a d, count_cons' a g.re, count_cons' a g2.re] at *
          omega
        · refine nodup_ranges (b := g2.re) (List.nodup_cons.2 ⟨fun hx => (by have := (frT _ hx).1; omega), ndT⟩)
            (List.nodup_cons.2 ⟨fun hx => (by have := (frH _ hx).1; omega), ndH⟩) (fun x hx => ?_) (fun y hy => ?_)
          · rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · exact (frT x hx).2
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact Nat.le_refl _
            · have := (frH y hy).1; omega
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · have := frT x hx
              have h1 : g.re + 1 ≤ x := this.1
              omega
          · rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · have := frH x hx; omega
        · refine ⟨fun x hx => reads_mov hx, fun x hx => Or.inl (by rw [reads_cel hx]; rfl), ?_⟩
          refine RdP.append (a := Pole.hed d g2.re :: H) ⟨fun x hx => Or.inr (Or.inl (by rw [reads_hed hx]; rfl)),
            RdP.mono (fun x hx => Or.inl (by rw [hx]; rfl)) rdH⟩ ?_
          exact ⟨fun x hx => Or.inr (Or.inr (Or.inl (by rw [reads_tal hx]; rfl))),
            RdP.mono (fun x hx => Or.inl (by rw [hx]; rfl)) rdT⟩

/-- **The loop of `+kern-need`**: `KSh` at the registers of the need. -/
theorem kernLoop_sh : ∀ (ned : Need), KSh (flattenNeed ned) (fun r acc => kernLoop r ned acc)
  | Need.none => by
    intro r acc g g' ops h
    simp only [kernLoop, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, [], [], rfl, List.Perm.refl _, List.nodup_nil, fun x hx => (nomatch hx), trivial⟩
  | Need.this d => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · simp [hrd, crashM] at h
    · simp only [hrd, if_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Nat.le_refl _, [Pole.mov r d], [], rfl, List.Perm.refl _, List.nodup_nil,
        fun x hx => (nomatch hx), fun x hx => reads_mov hx, trivial⟩
  | Need.pair p q => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    obtain ⟨rn, g1, e1, h⟩ := bindC_some h
    cases e1
    obtain ⟨hg, hre, new, F, e, pm, nd, fr, rd⟩ := kernBoth_sh (kernLoop_sh p) (kernLoop_sh q) g.re r acc _ g' ops h
    have hre' : g.re + 1 ≤ g'.re := hre
    refine ⟨hg, by omega, new, g.re :: F, e, ?_, ?_, ?_, rd⟩
    · rw [List.perm_iff_count] at pm ⊢
      intro a
      have := pm a
      simp only [flattenNeed, List.count_append, count_cons' a g.re] at this ⊢
      omega
    · exact List.nodup_cons.2 ⟨fun hx => (by have h1 : g.re + 1 ≤ g.re := (fr _ hx).1; omega), nd⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := fr x hx
        have h1 : g.re + 1 ≤ x := this.1
        omega
  | Need.both d hh t => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    exact kernBoth_sh (kernLoop_sh hh) (kernLoop_sh t) d r acc g g' ops h
  | Need.lax gg d hh t => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · simp [hrd, crashM] at h
    · simp only [hrd, if_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, Nat.le_refl _, laxWholeOps r gg d hh t, [], rfl, ?_, List.nodup_nil, fun x hx => (nomatch hx),
        rdP_laxWhole r gg d hh t rfl⟩
      rw [dsts_laxWhole, List.append_nil]
      exact List.Perm.swap _ _ _

/-- **`+kern-need`**: its ops define the registers of the need, each once, and new registers; each reads the
source or a destination of an earlier one. -/
theorem kernNeed_sh {r : Nat} {ned : Need} {g g' : Comp.Gen TM} {ops : List Pole} (h : kernNeed r ned g = some (ops, g')) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∃ F : List Nat, (dsts ops).Perm (flattenNeed ned ++ F) ∧ F.Nodup ∧
      (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧ RdP (· = r) ops := by
  obtain ⟨hg, hre, new, F, e, pm, nd, fr, rd⟩ := kernLoop_sh ned r [] g g' ops h
  rw [List.append_nil] at e
  subst e
  exact ⟨hg, hre, F, pm, nd, fr, rd⟩

/-! ## `+sure-require-look` -/

/-- **One looked-at axis**: only `re-gen` grows; the registers of the need returned and the destinations of the
ops put in front are those of the need and new ones; an op reads a register of the need returned or a destination
of an earlier op. -/
theorem lookPath_sh : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ n' ≠ Need.none ∧ ∃ (K : List Pole) (F : List Nat),
      lop' = K ++ lop ∧ (flattenNeed n' ++ dsts K).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧
      (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧ RdP (· ∈ flattenNeed n') K
  | axe, hax, n, lop, g, g', n', lop', h => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      have same : ∀ m : Need, m ≠ Need.none → some ((m, lop), g) = some ((n', lop'), g') → flattenNeed n = flattenNeed m →
          g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ n' ≠ Need.none ∧ ∃ (K : List Pole) (F : List Nat),
            lop' = K ++ lop ∧ (flattenNeed n' ++ dsts K).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧
            (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧ RdP (· ∈ flattenNeed n') K := by
        intro m hm e ef
        cases e
        exact ⟨rfl, Nat.le_refl _, hm, [], [], rfl, by rw [ef]; exact List.Perm.refl _, List.nodup_nil,
          fun x hx => (nomatch hx), trivial⟩
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨rfl, Nat.le_succ _, by simp, [], [g.re], rfl, by simp [flattenNeed, dsts_nil], by simp,
          fun x hx => by simp at hx; subst hx; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, trivial⟩
      | this r => exact same _ (by simp) h rfl
      | pair p q => exact same _ (by simp) h rfl
      | both r p q => exact same _ (by simp) h rfl
      | lax g0 r p q => exact same _ (by simp) h rfl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        obtain ⟨hg, hre, hne, K1, F1, hK1, pm, nd, fr, rd⟩ := lookPath_sh axe hax (Need.this g.re) _ _ g' n' lop' h'
        have hre' : g.re + 1 ≤ g'.re := hre
        have hw : g.re ∈ flattenNeed n' ∨ g.re ∈ dsts K1 :=
          List.mem_append.1 (pm.symm.subset (by simp [flattenNeed]))
        refine ⟨hg, by omega, hne, K1 ++ laxWholeOps g.re g0 r hh t, g.re :: F1,
          by rw [hK1, List.append_assoc], ?_, ?_, ?_, ?_⟩
        · rw [dsts_append, dsts_laxWhole]
          rw [List.perm_iff_count] at pm ⊢
          intro a
          have := pm a
          simp only [flattenNeed, List.count_append, count_cons' a g.re, count_cons' a r, count_cons' a g0,
            List.count_nil] at this ⊢
          omega
        · exact List.nodup_cons.2 ⟨fun hx => (by have h1 : g.re + 1 ≤ g.re := (fr _ hx).1; omega), nd⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · have := fr x hx
            have h1 : g.re + 1 ≤ x := this.1
            omega
        · exact RdP.append rd (rdP_laxWhole _ _ _ _ _ (hw.elim Or.inr Or.inl))
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨hg, hre, hne, K1, F1, hK1, pm, nd, fr, rd⟩ := lookPath_sh (mas axe) hm _ lop g g1 x lop1 hx
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons]
          refine ⟨hg, hre, wrapN_ne _ _ _, K1, F1, hK1, ?_, nd, fr, RdP.mono (fun y hy => ?_) rd⟩
          · rw [wrapN_flat, split3_flat n hnl]
            have := permH (q := flattenNeed (split3 n).2.2) (o := optL (split3 n).1) pm
            simpa [List.append_assoc] using this
          · rw [wrapN_flat]
            exact List.mem_append_right _ (List.mem_append_left _ hy)
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨hg, hre, hne, K1, F1, hK1, pm, nd, fr, rd⟩ := lookPath_sh (mas axe) hm _ lop g g1 x lop1 hx
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons]
          refine ⟨hg, hre, wrapN_ne _ _ _, K1, F1, hK1, ?_, nd, fr, RdP.mono (fun y hy => ?_) rd⟩
          · rw [wrapN_flat, split3_flat n hnl]
            have := permT (p := flattenNeed (split3 n).2.1) (o := optL (split3 n).1) pm
            simpa [List.append_assoc] using this
          · rw [wrapN_flat]
            exact List.mem_append_right _ (List.mem_append_right _ hy)
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

/-- **The fold over the looked-at axes**: as `lookPath_sh`; and a need `%none` at the end means that nothing was
done to a need `%none`. -/
theorem lookFold_sh : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∃ (K : List Pole) (F : List Nat),
      lop' = K ++ lop ∧ (flattenNeed n' ++ dsts K).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧
      (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧ RdP (· ∈ flattenNeed n') K ∧ (n' = Need.none → K = [] ∧ n = Need.none)
  | [], n, lop, g, g', n', lop', h => by
    cases h
    exact ⟨rfl, Nat.le_refl _, [], [], rfl, List.Perm.refl _, List.nodup_nil, fun x hx => (nomatch hx), trivial,
      fun e => ⟨rfl, e⟩⟩
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re ∧ ∃ (K : List Pole) (F : List Nat),
        lop1 = K ++ lop ∧ (flattenNeed n1 ++ dsts K).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧
        (∀ x ∈ F, g.re ≤ x ∧ x < g1.re) ∧ RdP (· ∈ flattenNeed n1) K ∧ (n1 = Need.none → K = [] ∧ n = Need.none) := by
      unfold RunSpec.lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨rfl, Nat.le_refl _, [], [], rfl, List.Perm.refl _, List.nodup_nil, fun x hx => (nomatch hx), trivial,
          fun e => ⟨rfl, e⟩⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          obtain ⟨hg, hre, hne, K, F, e, pm, nd, fr, rd⟩ := lookPath_sh a (by omega) n lop g g1 n1 lop1 hs
          exact ⟨hg, hre, K, F, e, pm, nd, fr, rd, fun e => absurd e hne⟩
    obtain ⟨hg1, hre1, K1, F1, e1, pm1, nd1, fr1, rd1, no1⟩ := step
    obtain ⟨hg2, hre2, K2, F2, e2, pm2, nd2, fr2, rd2, no2⟩ := lookFold_sh l n1 lop1 g1 g' n' lop' h
    refine ⟨by rw [hg2, hg1], by omega, K2 ++ K1, F1 ++ F2, by rw [e2, e1, List.append_assoc], ?_, ?_, ?_, ?_, ?_⟩
    · rw [dsts_append]
      rw [List.perm_iff_count] at pm1 pm2 ⊢
      intro x
      have := pm1 x
      have := pm2 x
      simp only [List.count_append] at *
      omega
    · exact nodup_ranges (b := g1.re) nd1 nd2 (fun x hx => (fr1 x hx).2) (fun y hy => (fr2 y hy).1)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have := fr1 x hx; omega
      · have := fr2 x hx; omega
    · refine RdP.append rd2 (RdP.mono (fun x hx => ?_) rd1)
      exact (List.mem_append.1 (pm2.symm.subset (List.mem_append_left _ hx))).symm
    · intro e
      obtain ⟨rfl, rfl⟩ := no2 e
      obtain ⟨rfl, rfl⟩ := no1 rfl
      exact ⟨rfl, rfl⟩

/-- **`+sure-require-look`**: the registers of the need returned and the destinations of its ops are those of the
sure need and new ones; an op reads a register of the need returned or a destination of an earlier op; a need
`%none` comes back only for a need `%none`, with no op. -/
theorem sureRequireLook_sh (sur : Sure LS) (g g' : Comp.Gen TM) (ned' : Need) (lop : List Pole)
    (h : sureRequireLook sur g = some ((ned', lop), g')) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∃ F : List Nat,
      (flattenNeed ned' ++ dsts lop).Perm (flattenNeed sur.ned ++ F) ∧ F.Nodup ∧
      (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧ RdP (· ∈ flattenNeed ned') lop ∧
      (ned' = Need.none → lop = [] ∧ sur.ned = Need.none) := by
  rw [sureRequireLook_eq] at h
  obtain ⟨hg, hre, K, F, e, pm, nd, fr, rd, no⟩ := lookFold_sh _ _ _ g g' ned' lop h
  rw [List.append_nil] at e
  subst e
  exact ⟨hg, hre, F, pm, nd, fr, rd, no⟩

end Formalization.SkaModel.Total
