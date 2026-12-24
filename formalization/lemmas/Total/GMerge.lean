import lemmas.Total.GFree
import lemmas.Total.PesMidProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# A merge block behind a block that ends a path (track TOT, run twenty-four, task 1)

The graph lemma for the first thing that `+soft-emit` does to a call of kind 0 (`%call`) with tries: the block
`plain` of the call, `[] [op -> pro] hop out`, becomes `[] [op' -> a] hop [a] m`, and a new block
`m = [mm] [mov mm pro] hop out` is put behind it.  `op'` reads what `op` reads and defines the new register `a`
in the place of `pro`; `mm` is new too; `pro` is now defined by the move of the merge block.

`gInv_merge`: the four path clauses `GInv` are kept.  The paths of the new graph are those of the old one with `m`
put in behind `p` (`MergeExt.path`), reach between old blocks is reach in the old graph (`MergeExt.reach`).

The pessimized call block of `+soft-emit` jumps to `m` too; that jump is part of the free path
(`GFree.lean`, with `m` in `Xo`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

theorem single_get {α : Type} {x op : α} {i : Nat} (h : [x][i]? = some op) : i = 0 ∧ op = x := by
  cases i with
  | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
  | succ n => simp at h

theorem defs_single {par : List Nat} {o1 : Pole} {fin : Termin} {d : Nat} (h : aliasDst o1 = some d) :
    blockDefs ⟨par, [o1], fin⟩ = par ++ [d] := by
  show par ++ List.filterMap aliasDst [o1] = par ++ [d]
  simp [List.filterMap_cons, h]

theorem filt_ne {m x : Nat} (l : List Nat) (h : x ≠ m) :
    (x :: l).filter (fun y => decide (y ≠ m)) = x :: l.filter (fun y => decide (y ≠ m)) :=
  List.filter_cons_of_pos (by simpa using h)

theorem filt_m (m : Nat) (l : List Nat) :
    (m :: l).filter (fun y => decide (y ≠ m)) = l.filter (fun y => decide (y ≠ m)) :=
  List.filter_cons_of_neg (by simp)

theorem filt_mem {m x : Nat} {l : List Nat} (h : x ∈ l.filter (fun y => decide (y ≠ m))) : x ∈ l ∧ x ≠ m := by
  have := List.mem_filter.1 h
  exact ⟨this.1, by simpa using this.2⟩

/-- **The local facts of the merge** (see the head of the file). -/
structure MergeExt (G G' : BG) (e p m out a mm pro : Nat) (op op' : Pole) : Prop where
  hp : G p = some ⟨[], [op], Termin.hop ⟨[], out⟩⟩
  hd : aliasDst op = some pro
  hd' : aliasDst op' = some a
  hrd : ∀ r, r ∈ aliasReads op' → r ∈ aliasReads op
  /-- `m` is a new label, no block jumps to it, and it is not the entry -/
  hm : G m = none
  hmj : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there ≠ m
  hme : m ≠ e
  /-- the two registers are new -/
  ha : ¬ GDefd G a ∧ ¬ GRead G a
  hmm : ¬ GDefd G mm ∧ ¬ GRead G mm
  hne : a ≠ mm
  /-- behind the step -/
  hp' : G' p = some ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩
  hm' : G' m = some ⟨[mm], [Pole.mov mm pro], Termin.hop ⟨[], out⟩⟩
  hoth : ∀ x, x ≠ p → x ≠ m → G' x = G x

section merge

variable {In : Nat → Prop} {G G' : BG} {e p m out a mm pro : Nat} {op op' : Pole}

theorem MergeExt.pm (M : MergeExt G G' e p m out a mm pro op op') : p ≠ m := fun h => by
  have := M.hp
  rw [h, M.hm] at this
  cases this

theorem MergeExt.outm (M : MergeExt G G' e p m out a mm pro op op') : out ≠ m :=
  M.hmj p _ ⟨[], out⟩ M.hp (hop_mem_jmps _)

theorem MergeExt.blk (M : MergeExt G G' e p m out a mm pro op op') {x : Nat} {b : Blob} (hb : G' x = some b) :
    (x = p ∧ b = ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩) ∨
    (x = m ∧ b = ⟨[mm], [Pole.mov mm pro], Termin.hop ⟨[], out⟩⟩) ∨
    (x ≠ p ∧ x ≠ m ∧ G x = some b) := by
  by_cases hxp : x = p
  · left
    rw [hxp, M.hp'] at hb
    exact ⟨hxp, (Option.some.inj hb).symm⟩
  · by_cases hxm : x = m
    · right; left
      rw [hxm, M.hm'] at hb
      exact ⟨hxm, (Option.some.inj hb).symm⟩
    · right; right
      rw [M.hoth x hxp hxm] at hb
      exact ⟨hxp, hxm, hb⟩

theorem MergeExt.proD (M : MergeExt G G' e p m out a mm pro op op') : GDefd G pro :=
  ⟨p, _, M.hp, List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_cons_self, M.hd⟩)⟩

theorem MergeExt.defdOld (M : MergeExt G G' e p m out a mm pro op op') {r : Nat} (h : GDefd G' r) :
    GDefd G r ∨ r = a ∨ r = mm := by
  obtain ⟨x, b, hb, hr⟩ := h
  rcases M.blk hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
  · rw [defs_single M.hd'] at hr
    exact Or.inr (Or.inl (by simpa using hr))
  · rw [defs_single (show aliasDst (Pole.mov mm pro) = some pro from rfl)] at hr
    have hr : r = mm ∨ r = pro := by simpa using hr
    rcases hr with c | c
    · exact Or.inr (Or.inr c)
    · rw [c]
      exact Or.inl M.proD
  · exact Or.inl ⟨x, b, hb0, hr⟩

theorem MergeExt.defdNew (M : MergeExt G G' e p m out a mm pro op op') {r : Nat} (h : GDefd G r) :
    GDefd G' r := by
  obtain ⟨x, b, hb, hr⟩ := h
  by_cases hxp : x = p
  · rw [hxp, M.hp] at hb
    cases hb
    rw [defs_single M.hd] at hr
    have hrp : r = pro := by simpa using hr
    refine ⟨m, _, M.hm', ?_⟩
    rw [defs_single (show aliasDst (Pole.mov mm pro) = some pro from rfl), hrp]
    simp
  · have hxm : x ≠ m := fun h => by
      rw [h, M.hm] at hb
      cases hb
    exact ⟨x, b, by rw [M.hoth x hxp hxm]; exact hb, hr⟩

theorem MergeExt.readNe (M : MergeExt G G' e p m out a mm pro op op') {x : Nat} {b : Blob} {i r : Nat}
    (hb : G x = some b) (hr : ReadAt b i r) : r ≠ a ∧ r ≠ mm :=
  ⟨fun h => M.ha.2 ⟨x, b, i, hb, by rw [← h]; exact hr⟩, fun h => M.hmm.2 ⟨x, b, i, hb, by rw [← h]; exact hr⟩⟩

/-- **Reach behind the merge, read before it.** -/
theorem MergeExt.reach (M : MergeExt G G' e p m out a mm pro op op') {x z : Nat} (hf : GFrom G' x z)
    (hz : z ≠ m) : (x ≠ m → GFrom G x z) ∧ (x = m → GFrom G out z) := by
  induction hf with
  | refl x => exact ⟨fun _ => GFrom.refl x, fun h => absurd h hz⟩
  | @step x z b j hb hj _ ih =>
    obtain ⟨ih1, ih2⟩ := ih hz
    rcases M.blk hb with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hxp, hxm, hb0⟩
    · have := hop_jmp hj
      subst this
      exact ⟨fun _ => by rw [hx]; exact GFrom.step M.hp (hop_mem_jmps _) (ih2 rfl),
        fun h => absurd (hx.symm.trans h) M.pm⟩
    · have := hop_jmp hj
      subst this
      exact ⟨fun h => absurd hx h, fun _ => ih1 M.outm⟩
    · exact ⟨fun _ => GFrom.step hb0 hj (ih1 (M.hmj x b j hb0 hj)), fun h => absurd h hxm⟩

/-- The merge block is reached through `p`. -/
theorem MergeExt.reachM (M : MergeExt G G' e p m out a mm pro op op') {x : Nat} (hf : GFrom G' x m)
    (hx : x ≠ m) : GFrom G' x p := by
  rcases gFrom_last hf with c | ⟨y, b, j, hy, hb, hj, hjt⟩
  · exact absurd c hx
  · rcases M.blk hb with ⟨hyp, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · rw [← hyp]
      exact hy
    · have := hop_jmp hj
      subst this
      exact absurd hjt M.outm
    · exact absurd hjt (M.hmj y b j hb0 hj)

/-- **A path behind the merge**: without `m` it is a path before; `m` stands right behind `p`; a block behind `p`
on the path is behind `m`. -/
theorem MergeExt.path (M : MergeExt G G' e p m out a mm pro op op') {l : List Nat} (h : GPath G' e l) :
    GPath G e (l.filter fun y => decide (y ≠ m)) ∧ (∀ q, l = m :: q → ∃ q', q = p :: q') ∧
      (∀ o q, l = o :: q → p ∈ q → m ∈ q ∨ o = m) := by
  induction h with
  | start =>
    refine ⟨?_, fun q hq => ?_, fun o q hq hp => ?_⟩
    · rw [filt_ne _ M.hme.symm]
      exact GPath.start
    · have h1 : e = m := (List.cons.inj hq).1
      exact absurd h1.symm M.hme
    · have h1 : [] = q := (List.cons.inj hq).2
      rw [← h1] at hp
      cases hp
  | @step q o b j hq hb hj ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rcases M.blk hb with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hxp, hxm, hb0⟩
    · -- the jump of `p` to `m`
      have := hop_jmp hj
      subst this
      refine ⟨?_, fun q' hq' => ?_, fun o' q' hq' hp' => ?_⟩
      · show GPath G e (List.filter (fun y => decide (y ≠ m)) (m :: o :: q))
        rw [filt_m]
        exact ih1
      · have h1 : o :: q = q' := (List.cons.inj hq').2
        exact ⟨q, by rw [← h1, hx]⟩
      · have h1 : m = o' := (List.cons.inj hq').1
        exact Or.inr h1.symm
    · -- the jump of `m` to `out`
      have := hop_jmp hj
      subst this
      obtain ⟨q0, hq0⟩ := ih2 q (by rw [hx])
      refine ⟨?_, fun q' hq' => ?_, fun o' q' hq' hp' => ?_⟩
      · show GPath G e (List.filter (fun y => decide (y ≠ m)) (out :: o :: q))
        rw [hq0, hx, filt_m, filt_ne _ M.pm] at ih1
        rw [filt_ne _ M.outm, hq0, hx, filt_m, filt_ne _ M.pm]
        exact GPath.step ih1 M.hp (hop_mem_jmps _)
      · have h1 : out = m := (List.cons.inj hq').1
        exact absurd h1 M.outm
      · have h1 : o :: q = q' := (List.cons.inj hq').2
        refine Or.inl ?_
        rw [← h1, hx]
        exact List.mem_cons_self
    · refine ⟨?_, fun q' hq' => ?_, fun o' q' hq' hp' => ?_⟩
      · rw [filt_ne _ hxm] at ih1
        rw [filt_ne _ (M.hmj o b j hb0 hj), filt_ne _ hxm]
        exact GPath.step ih1 hb0 hj
      · have h1 : j.there = m := (List.cons.inj hq').1
        exact absurd h1 (M.hmj o b j hb0 hj)
      · have h1 : o :: q = q' := (List.cons.inj hq').2
        rw [← h1] at hp' ⊢
        rcases List.mem_cons.1 hp' with c | c
        · exact absurd c.symm hxp
        · rcases ih3 o q rfl c with c' | c'
          · exact Or.inl (List.mem_cons_of_mem _ c')
          · exact absurd c' hxm

set_option maxHeartbeats 1600000 in
/-- **The merge block keeps the path clauses.** -/
theorem gInv_merge (M : MergeExt G G' e p m out a mm pro op op') (hG : GInv In G e) : GInv In G' e := by
  have hap : a ≠ pro := fun h => M.ha.1 (by rw [h]; exact M.proD)
  have hmp : mm ≠ pro := fun h => M.hmm.1 (by rw [h]; exact M.proD)
  have hdP : blockDefs ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩ = [a] := (defs_single M.hd').trans rfl
  have hdM : blockDefs ⟨[mm], [Pole.mov mm pro], Termin.hop ⟨[], out⟩⟩ = [mm, pro] :=
    (defs_single (show aliasDst (Pole.mov mm pro) = some pro from rfl)).trans rfl
  have hdG : blockDefs ⟨[], [op], Termin.hop ⟨[], out⟩⟩ = [pro] := (defs_single M.hd).trans rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- down
    intro y b j hb hj r hr z bz hz hbz hpar
    rcases M.blk hb with ⟨hy, rfl⟩ | ⟨hy, rfl⟩ | ⟨hyp, hym, hb0⟩
    · have := hop_jmp hj
      subst this
      have hr : some r ∈ [some a] := hr
      have hra : r = a := Option.some.inj (List.mem_singleton.1 hr)
      rcases M.blk hbz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hbz0⟩
      · exact absurd hpar List.not_mem_nil
      · have hpar : r ∈ [mm] := hpar
        exact M.hne (hra.symm.trans (List.mem_singleton.1 hpar))
      · exact M.ha.1 ⟨z, bz, hbz0, List.mem_append_left _ (by rw [← hra]; exact hpar)⟩
    · have := hop_jmp hj
      subst this
      exact absurd hr List.not_mem_nil
    · have hrd : GRead G r := ⟨y, b, b.body.length, hb0, Or.inr ⟨rfl, finRegs_of_arg hj hr⟩⟩
      rcases M.blk hbz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hzm, hbz0⟩
      · exact absurd hpar List.not_mem_nil
      · have hpar : r ∈ [mm] := hpar
        exact M.hmm.2 (by rw [← List.mem_singleton.1 hpar]; exact hrd)
      · exact hG.down y b j hb0 hj r hr z bz ((M.reach hz hzm).1 (M.hmj y b j hb0 hj)) hbz0 hpar
  · -- first
    intro o q b hpath hb i r hr hdef
    obtain ⟨hpG, _, hP3⟩ := M.path hpath
    have keyDef : o ≠ m → ∀ o' ∈ q.filter (fun y => decide (y ≠ m)), ∀ b', G o' = some b' → r ∈ blockDefs b' →
        ∃ o'' ∈ q, ∃ b'', G' o'' = some b'' ∧ r ∈ blockDefs b'' := by
      intro hom o' ho' b' hb' hd'
      obtain ⟨hoq, hom'⟩ := filt_mem ho'
      by_cases hop : o' = p
      · rw [hop, M.hp] at hb'
        cases hb'
        rw [hdG] at hd'
        have hrp : r = pro := List.mem_singleton.1 hd'
        rcases hP3 o q rfl (by rw [← hop]; exact hoq) with c | c
        · exact ⟨m, c, _, M.hm', by rw [hdM, hrp]; simp⟩
        · exact absurd c hom
      · exact ⟨o', hoq, b', by rw [M.hoth o' hop hom']; exact hb', hd'⟩
    have oldDef : ∀ {x : Nat} {b0 : Blob} {i0 : Nat}, G x = some b0 → ReadAt b0 i0 r → GDefd G r := by
      intro x b0 i0 hb0 hr0
      have hne := M.readNe hb0 hr0
      rcases M.defdOld hdef with c | c | c
      · exact c
      · exact absurd c hne.1
      · exact absurd c hne.2
    rcases M.blk hb with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hxp, hxm, hb0⟩
    · -- the block `p`
      rcases readAt_inv hr with ⟨o1, ho1, hr1⟩ | ⟨hi, hf⟩
      · obtain ⟨hi0, ho1e⟩ := single_get ho1
        rw [ho1e] at hr1
        replace hr1 := M.hrd _ hr1
        have hrG : ReadAt ⟨[], [op], Termin.hop ⟨[], out⟩⟩ 0 r :=
          readAt_body (b := ⟨[], [op], Termin.hop ⟨[], out⟩⟩) (i := 0) rfl hr1
        rw [hx, filt_ne _ M.pm] at hpG
        rcases hG.first p _ _ hpG M.hp 0 r hrG (oldDef M.hp hrG) with c | c | ⟨o', ho', b', hb', hd'⟩
        · exact absurd c List.not_mem_nil
        · exact absurd c List.not_mem_nil
        · exact Or.inr (Or.inr (keyDef (by rw [hx]; exact M.pm) o' ho' b' hb' hd'))
      · have hra : r = a := by simpa [finRegs, jmpRegs] using hf
        refine Or.inr (Or.inl ?_)
        rw [hi, hra]
        exact List.mem_filterMap.2 ⟨op', by simp, M.hd'⟩
    · -- the merge block
      rcases readAt_inv hr with ⟨o1, ho1, hr1⟩ | ⟨hi, hf⟩
      · obtain ⟨hi0, ho1e⟩ := single_get ho1
        rw [ho1e] at hr1
        exact Or.inl (by rw [reads_mov hr1]; exact List.mem_singleton.2 rfl)
      · exact absurd hf List.not_mem_nil
    · -- an old block
      rw [filt_ne _ hxm] at hpG
      rcases hG.first o _ b hpG hb0 i r hr (oldDef hb0 hr) with c | c | ⟨o', ho', b', hb', hd'⟩
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (keyDef hxm o' ho' b' hb' hd'))
  · -- once
    intro r s s' hs hd hs' hd'
    have cls : ∀ s : Nat × Option Nat, GFrom G' e s.1 → GDefSite G' r s →
        (s = (p, some 0) ∧ r = a) ∨ (s = (m, none) ∧ r = mm) ∨ (s = (m, some 0) ∧ r = pro) ∨
        (s.1 ≠ p ∧ s.1 ≠ m ∧ GDefSite G r s ∧ GFrom G e s.1) := by
      rintro ⟨x, k⟩ hx hdx
      cases k with
      | none =>
        obtain ⟨b, hb, hr⟩ := hdx
        rcases M.blk hb with ⟨_, rfl⟩ | ⟨hxm, rfl⟩ | ⟨hxp, hxm, hb0⟩
        · exact absurd hr List.not_mem_nil
        · have hr : r ∈ [mm] := hr
          exact Or.inr (Or.inl ⟨by rw [hxm], List.mem_singleton.1 hr⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hxp, hxm, ⟨b, hb0, hr⟩, (M.reach hx hxm).1 M.hme.symm⟩))
      | some i =>
        obtain ⟨b, o1, hb, ho1, hdo⟩ := hdx
        rcases M.blk hb with ⟨hxp, rfl⟩ | ⟨hxm, rfl⟩ | ⟨hxp, hxm, hb0⟩
        · obtain ⟨hi0, ho1e⟩ := single_get ho1
          rw [ho1e, M.hd'] at hdo
          exact Or.inl ⟨by rw [hxp, hi0], (Option.some.inj hdo).symm⟩
        · obtain ⟨hi0, ho1e⟩ := single_get ho1
          rw [ho1e] at hdo
          have hdo : some pro = some r := hdo
          exact Or.inr (Or.inr (Or.inl ⟨by rw [hxm, hi0], (Option.some.inj hdo).symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hxp, hxm, ⟨b, o1, hb0, ho1, hdo⟩, (M.reach hx hxm).1 M.hme.symm⟩))
    have dOf : ∀ s : Nat × Option Nat, GDefSite G r s → GDefd G r := by
      rintro ⟨x, k⟩ hdx
      cases k with
      | none =>
        obtain ⟨b, hb, hr⟩ := hdx
        exact ⟨x, b, hb, List.mem_append_left _ hr⟩
      | some i =>
        obtain ⟨b, o1, hb, ho1, hdo⟩ := hdx
        exact ⟨x, b, hb, List.mem_append_right _ (List.mem_filterMap.2 ⟨o1, List.mem_of_getElem? ho1, hdo⟩)⟩
    have hreachP : GFrom G' e m → GFrom G e p := fun h =>
      (M.reach (M.reachM h M.hme.symm) M.pm).1 M.hme.symm
    -- a site of `pro` before the merge that is reached is the op of `p`
    have proSite : r = pro → GFrom G' e m → ∀ t : Nat × Option Nat, t.1 ≠ p → GDefSite G r t → GFrom G e t.1 →
        False := by
      intro hrp hm t hne hdt hft
      have := hG.once r t (p, some 0) hft hdt (hreachP hm) ⟨_, op, M.hp, rfl, by rw [hrp]; exact M.hd⟩
      rw [this] at hne
      exact hne rfl
    rcases cls s hs hd with ⟨e1, r1⟩ | ⟨e1, r1⟩ | ⟨e1, r1⟩ | ⟨n1, n2, d1, f1⟩ <;>
      rcases cls s' hs' hd' with ⟨e2, r2⟩ | ⟨e2, r2⟩ | ⟨e2, r2⟩ | ⟨n1', n2', d2, f2⟩
    · rw [e1, e2]
    · exact absurd (r1.symm.trans r2) M.hne
    · exact absurd (r1.symm.trans r2) hap
    · exact absurd (by rw [← r1]; exact dOf s' d2) M.ha.1
    · exact absurd (r2.symm.trans r1) M.hne
    · rw [e1, e2]
    · exact absurd (r1.symm.trans r2) hmp
    · exact absurd (by rw [← r1]; exact dOf s' d2) M.hmm.1
    · exact absurd (r2.symm.trans r1) hap
    · exact absurd (r2.symm.trans r1) hmp
    · rw [e1, e2]
    · exact (proSite r1 (by rw [e1] at hs; exact hs) s' n1' d2 f2).elim
    · exact absurd (by rw [← r2]; exact dOf s d1) M.ha.1
    · exact absurd (by rw [← r2]; exact dOf s d1) M.hmm.1
    · exact (proSite r2 (by rw [e2] at hs'; exact hs') s n1 d1 f1).elim
    · exact hG.once r s s' f1 d1 f2 d2
  · -- reads
    intro o b i r ho hb hr
    rcases M.blk hb with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hxp, hxm, hb0⟩
    · rcases readAt_inv hr with ⟨o1, ho1, hr1⟩ | ⟨hi, hf⟩
      · obtain ⟨hi0, ho1e⟩ := single_get ho1
        rw [ho1e] at hr1
        replace hr1 := M.hrd _ hr1
        have hop : GFrom G e p := by
          rw [← hx]
          exact (M.reach ho (by rw [hx]; exact M.pm)).1 M.hme.symm
        rcases hG.reads p _ 0 r hop M.hp
          (readAt_body (b := ⟨[], [op], Termin.hop ⟨[], out⟩⟩) (i := 0) rfl hr1) with c | c
        · exact Or.inl (M.defdNew c)
        · exact Or.inr c
      · have hra : r = a := by simpa [finRegs, jmpRegs] using hf
        exact Or.inl ⟨p, _, M.hp', by rw [hdP, hra]; simp⟩
    · rcases readAt_inv hr with ⟨o1, ho1, hr1⟩ | ⟨hi, hf⟩
      · obtain ⟨hi0, ho1e⟩ := single_get ho1
        rw [ho1e] at hr1
        exact Or.inl ⟨m, _, M.hm', by rw [hdM, reads_mov hr1]; simp⟩
      · exact absurd hf List.not_mem_nil
    · rcases hG.reads o b i r ((M.reach ho hxm).1 M.hme.symm) hb0 hr with c | c
      · exact Or.inl (M.defdNew c)
      · exact Or.inr c

/-- **What is available before the merge is available behind it**, at every block but `m`: on a path of the new
graph the block `p` is followed by `m`, which defines `pro`. -/
theorem MergeExt.av (M : MergeExt G G' e p m out a mm pro op op') {x r : Nat} (h : avOf G e x r) (hx : x ≠ m) :
    avOf G' e x r := by
  intro q hq
  obtain ⟨hpath, _, hpm⟩ := M.path hq
  rw [filt_ne _ hx] at hpath
  obtain ⟨o', ho', b', hb', hr⟩ := h _ hpath
  obtain ⟨hoq, hom⟩ := filt_mem ho'
  by_cases hop : o' = p
  · rw [hop, M.hp] at hb'
    cases hb'
    rw [defs_single M.hd] at hr
    have hr' : r = pro := by simpa using hr
    rcases hpm x q rfl (by rw [← hop]; exact hoq) with c | c
    · exact ⟨m, c, _, M.hm', by
        rw [defs_single (show aliasDst (Pole.mov mm pro) = some pro from rfl), hr']
        simp⟩
    · exact absurd c hx
  · exact ⟨o', hoq, b', by rw [M.hoth o' hop hom]; exact hb', hr⟩

end merge

#print axioms gInv_merge
#print axioms MergeExt.av

end Formalization.SkaModel.Total
