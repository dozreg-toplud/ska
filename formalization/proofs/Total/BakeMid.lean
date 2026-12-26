import proofs.Total.StraightMap
import proofs.Total.ColPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The load of the baked registers: `BakeMid`

`member` (Hoon 3680 to 3684) takes the registers that `+bake-need` found known out of the entry need and loads
them at the entry block: `(add-ops o (turn imm.bak |=([r=@uvre n=*] [%imm n r])))`.  `BakeMid`
(`FinishMid.lean`): `MidN` at the need `ned-final` gives `MidN` at the baked need behind the load.

* `bakeNeed_perm`: the registers of the baked need and the baked registers together are a PERMUTATION of the
  registers of the need (`bakeGo_count`, `bakeAll_count`: counted register by register).
* `gInv_bake`: the four path clauses of a graph whose block 0 fills `giv` and hops to `o` are kept when some of
  the fills move to the front of block `o` (every path from block 0 goes through `o`).
* `gInv_self`: the same when the entry block is block 0 itself (the view hides it: nothing is read).
* `bakeMid : BakeMid`.

The clause `live` of `MidN` is used here: `+add-ops` does nothing on a dropping state.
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

/-! ## `+bake-need` permutes the registers -/

theorem count_cons1 (a r : Nat) (l : List Nat) : (r :: l).count a = [r].count a + l.count a := by
  show ([r] ++ l).count a = _
  rw [List.count_append]

theorem flatten_both_count (a r : Nat) (h t : Need) : (flattenNeed (Need.both r h t)).count a =
    [r].count a + ((flattenNeed h).count a + (flattenNeed t).count a) := by
  show ([r] ++ (flattenNeed h ++ flattenNeed t)).count a = _
  rw [List.count_append, List.count_append]

theorem flatten_pair_count (a : Nat) (p q : Need) : (flattenNeed (Need.pair p q)).count a =
    (flattenNeed p).count a + (flattenNeed q).count a := by
  show (flattenNeed p ++ flattenNeed q).count a = _
  rw [List.count_append]

/-- **The trap `all` of `+bake-need` puts every register of the part on `imm`, once.** -/
theorem bakeAll_count : ∀ (ned : Need) (k : Sock) (imm out : List (Nat × Noun)), bakeAll ned k imm = some out →
    ∀ a, (out.map Prod.fst).count a = (flattenNeed ned).count a + (imm.map Prod.fst).count a := by
  intro ned
  induction ned with
  | none =>
    intro k imm out h a
    unfold bakeAll at h
    cases h
    show _ = 0 + _
    rw [Nat.zero_add]
  | this r =>
    intro k imm out h a
    unfold bakeAll at h
    cases hd : knownData k with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      cases h
      exact count_cons1 a r _
  | lax gg r hh t _ _ =>
    intro k imm out h
    unfold bakeAll at h
    cases h
  | pair p q ihp ihq =>
    intro k imm out h a
    unfold bakeAll at h
    cases hl : bakeAll p (So.hed k) imm with
    | none => rw [hl] at h; cases h
    | some i =>
      rw [hl] at h
      simp only [Option.bind_some] at h
      have h1 := ihp _ _ _ hl a
      have h2 := ihq _ _ _ h a
      rw [flatten_pair_count]
      omega
  | both r hh t ihh iht =>
    intro k imm out h a
    unfold bakeAll at h
    cases hd : knownData k with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hl : bakeAll hh (So.hed k) ((r, d) :: imm) with
      | none => rw [hl] at h; cases h
      | some i =>
        rw [hl] at h
        simp only [Option.bind_some] at h
        have h1 := ihh _ _ _ hl a
        have h2 := iht _ _ _ h a
        have e : (((r, d) :: imm).map Prod.fst).count a = [r].count a + (imm.map Prod.fst).count a :=
          count_cons1 a r _
        rw [flatten_both_count]
        omega

theorem bake_cases {t : Option Bool} {all : Option (List (Nat × Noun))} {els : Option (Need × List (Nat × Noun))}
    {out : Need × List (Nat × Noun)}
    (h : (t.bind fun fit => if fit then all.map (fun i => (Need.none, i)) else els) = some out) :
    (∃ i, all = some i ∧ out = (Need.none, i)) ∨ els = some out := by
  cases t with
  | none => cases h
  | some fit =>
    cases fit with
    | true =>
      cases all with
      | none => cases h
      | some i => cases h; exact Or.inl ⟨i, rfl, rfl⟩
    | false => exact Or.inr h

theorem bake_all_case {ned : Need} {k : Sock} {imm i : List (Nat × Noun)} (hi : bakeAll ned k imm = some i) (a : Nat) :
    (flattenNeed (Need.none, i).1).count a + ((Need.none, i).2.map Prod.fst).count a =
      (flattenNeed ned).count a + (imm.map Prod.fst).count a := by
  refine Eq.trans ?_ (bakeAll_count _ _ _ _ hi a)
  show 0 + _ = _
  exact Nat.zero_add _

/-- **`+bake-need` moves registers from the need to `imm`: none is lost, none is doubled.** -/
theorem bakeGo_count : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (out : Need × List (Nat × Noun)),
    bakeGo ned k imm = some out → ∀ a, (flattenNeed out.1).count a + (out.2.map Prod.fst).count a =
      (flattenNeed ned).count a + (imm.map Prod.fst).count a := by
  intro ned
  induction ned with
  | none =>
    intro k imm out h a
    unfold bakeGo at h
    rcases bake_cases h with ⟨i, hi, rfl⟩ | e
    · exact bake_all_case hi a
    · cases e; rfl
  | this r =>
    intro k imm out h a
    unfold bakeGo at h
    rcases bake_cases h with ⟨i, hi, rfl⟩ | e
    · exact bake_all_case hi a
    · cases e; rfl
  | lax gg r hh t _ _ =>
    intro k imm out h a
    unfold bakeGo at h
    rcases bake_cases h with ⟨i, hi, rfl⟩ | e
    · exact bake_all_case hi a
    · cases e
  | pair p q ihp ihq =>
    intro k imm out h a
    unfold bakeGo at h
    rcases bake_cases h with ⟨i, hi, rfl⟩ | e
    · exact bake_all_case hi a
    · cases hl : bakeGo p (So.hed k) imm with
      | none => rw [hl] at e; cases e
      | some l =>
        rw [hl] at e
        simp only [Option.bind_some] at e
        cases hr : bakeGo q (So.tel k) l.2 with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          cases e
          have h1 := ihp _ _ _ hl a
          have h2 := ihq _ _ _ hr a
          show (flattenNeed (consNeed l.1 r.1)).count a + (r.2.map Prod.fst).count a = _
          rw [flatten_consNeed, List.count_append, flatten_pair_count]
          omega
  | both r0 hh t ihh iht =>
    intro k imm out h a
    unfold bakeGo at h
    rcases bake_cases h with ⟨i, hi, rfl⟩ | e
    · exact bake_all_case hi a
    · cases hl : bakeGo hh (So.hed k) imm with
      | none => rw [hl] at e; cases e
      | some l =>
        rw [hl] at e
        simp only [Option.bind_some] at e
        cases hr : bakeGo t (So.tel k) l.2 with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          have h1 := ihh _ _ _ hl a
          have h2 := iht _ _ _ hr a
          have eo : out = (match consNeed l.1 r.1 with
            | Need.pair x y => (Need.both r0 x y, r.2)
            | _ => (Need.this r0, r.2)) := (Option.some.inj e).symm
          rw [flatten_both_count]
          by_cases c : l.1 = Need.none ∧ r.1 = Need.none
          · have e2 : consNeed l.1 r.1 = Need.none := by unfold consNeed; rw [ite_eq_left c]
            rw [e2] at eo
            have eo' : out = (Need.this r0, r.2) := eo
            rw [eo']
            have z1 : (flattenNeed l.1).count a = 0 := by rw [c.1]; rfl
            have z2 : (flattenNeed r.1).count a = 0 := by rw [c.2]; rfl
            show [r0].count a + (r.2.map Prod.fst).count a = _
            omega
          · have e2 : consNeed l.1 r.1 = Need.pair l.1 r.1 := by unfold consNeed; rw [ite_eq_right c]
            rw [e2] at eo
            have eo' : out = (Need.both r0 l.1 r.1, r.2) := eo
            rw [eo']
            show (flattenNeed (Need.both r0 l.1 r.1)).count a + (r.2.map Prod.fst).count a = _
            rw [flatten_both_count]
            omega

/-- **The registers of the baked need and the baked registers are a permutation of the registers of the need.** -/
theorem bakeNeed_perm {ned : Need} {k : Sock} {bak : Need × List (Nat × Noun)} (h : bakeNeed ned k = some bak) :
    (flattenNeed bak.1 ++ bak.2.map Prod.fst).Perm (flattenNeed ned) := by
  rw [List.perm_iff_count]
  intro a
  have h1 := bakeGo_count ned k [] bak h a
  have z : ((([] : List (Nat × Noun)).map Prod.fst).count a) = 0 := rfl
  rw [List.count_append]
  omega

/-! ## The ops of the load -/

/-- The ops that load the baked registers. -/
def immOps (bk : List (Nat × Noun)) : List Pole := bk.map fun (x : Nat × Noun) => Pole.imm x.2 x.1

theorem immOps_cons (x : Nat × Noun) (l : List (Nat × Noun)) : immOps (x :: l) = Pole.imm x.2 x.1 :: immOps l := rfl

theorem immOps_dsts : ∀ bk : List (Nat × Noun), (immOps bk).filterMap aliasDst = bk.map Prod.fst
  | [] => rfl
  | x :: l => by
    show dsts (Pole.imm x.2 x.1 :: immOps l) = _
    rw [dsts_cons_some (d := x.1) rfl]
    show x.1 :: (immOps l).filterMap aliasDst = _
    rw [immOps_dsts l]
    rfl

theorem immOps_regs : ∀ bk : List (Nat × Noun), (immOps bk).flatMap poleRegs = bk.map Prod.fst
  | [] => rfl
  | x :: l => by
    rw [immOps_cons, List.flatMap_cons, immOps_regs l]
    rfl

theorem immOps_reads (bk : List (Nat × Noun)) : ∀ op ∈ immOps bk, aliasReads op = [] := by
  intro op h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact reads_imm _ _

theorem immOps_ren (u : Nat → Nat) : ∀ bk : List (Nat × Noun), (∀ x ∈ bk.map Prod.fst, u x = x) →
    (immOps bk).map (renPole u) = immOps bk
  | [], _ => rfl
  | x :: l, h => by
    have h1 : u x.1 = x.1 := h x.1 (by rw [List.map_cons]; exact List.mem_cons.mpr (Or.inl rfl))
    have h2 := immOps_ren u l (fun y hy => h y (by rw [List.map_cons]; exact List.mem_cons.mpr (Or.inr hy)))
    rw [immOps_cons, List.map_cons, h2]
    show Pole.imm x.2 (u x.1) :: _ = _
    rw [h1]

theorem immOps_get {bk : List (Nat × Noun)} {i r : Nat} {op : Pole} (h : (immOps bk)[i]? = some op)
    (hd : aliasDst op = some r) : (bk.map Prod.fst)[i]? = some r := by
  unfold immOps at h
  rw [List.getElem?_map] at h
  rw [List.getElem?_map]
  cases hx : bk[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    cases h
    have e : some x.1 = some r := hd
    cases e
    rfl

theorem fill_get {giv : List Nat} {i r : Nat} {op : Pole} (h : (fillOps giv)[i]? = some op)
    (hd : aliasDst op = some r) : giv[i]? = some r := by
  unfold fillOps at h
  rw [List.getElem?_map] at h
  cases hx : giv[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    cases h
    have e : some x = some r := hd
    cases e
    rfl

theorem fill_put {giv : List Nat} {i r : Nat} (h : giv[i]? = some r) :
    ∃ op, (fillOps giv)[i]? = some op ∧ aliasDst op = some r := by
  refine ⟨Pole.imm (A 0) r, ?_, rfl⟩
  unfold fillOps
  rw [List.getElem?_map, h]
  rfl

theorem blockDefs_fill (l : List Nat) (t : Termin) : blockDefs ⟨[], fillOps l, t⟩ = l := by
  show [] ++ (fillOps l).filterMap aliasDst = l
  rw [List.nil_append]
  exact dsts_imms l

theorem blockDefs_imm (bk : List (Nat × Noun)) (b : Blob) : blockDefs ⟨b.par, immOps bk ++ b.body, b.fin⟩ =
    b.par ++ (bk.map Prod.fst ++ b.body.filterMap aliasDst) := by
  show b.par ++ (immOps bk ++ b.body).filterMap aliasDst = _
  rw [List.filterMap_append, immOps_dsts]

/-! ## Reads and definitions of a body with ops in front -/

theorem read_pre (imms body : List Pole) (hi : ∀ op ∈ imms, aliasReads op = []) :
    ∀ (i r : Nat), r ∈ (((imms ++ body).drop i).head?.map aliasReads).getD [] →
      imms.length ≤ i ∧ r ∈ ((body.drop (i - imms.length)).head?.map aliasReads).getD [] := by
  induction imms with
  | nil => intro i r h; exact ⟨Nat.zero_le _, h⟩
  | cons a l ih =>
    intro i r h
    cases i with
    | zero =>
      have e : aliasReads a = [] := hi a (List.mem_cons.mpr (Or.inl rfl))
      have h' : r ∈ aliasReads a := h
      rw [e] at h'
      exact (List.not_mem_nil h').elim
    | succ i =>
      have h' : r ∈ (((l ++ body).drop i).head?.map aliasReads).getD [] := h
      obtain ⟨h1, h2⟩ := ih (fun op hop => hi op (List.mem_cons.mpr (Or.inr hop))) i r h'
      refine ⟨Nat.succ_le_succ h1, ?_⟩
      have e : i + 1 - (a :: l).length = i - l.length := by simp
      rw [e]
      exact h2

theorem take_pre (imms body : List Pole) : ∀ i, imms.length ≤ i →
    (imms ++ body).take i = imms ++ body.take (i - imms.length) := by
  induction imms with
  | nil => intro i _; rfl
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => exact absurd hi (by simp)
    | succ i =>
      have h := ih i (Nat.le_of_succ_le_succ hi)
      show a :: (l ++ body).take i = a :: (l ++ body.take (i + 1 - (a :: l).length))
      rw [h]
      simp

theorem fill_noread {giv : List Nat} {t : Jmp} {i r : Nat} (h : ReadAt ⟨[], fillOps giv, Termin.hop t⟩ i r)
    (ht : t.args = []) : False := by
  rcases h with h | ⟨_, h⟩
  · have h2 := read_pre (fillOps giv) [] (fun op hop => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hop
        exact reads_imm _ _) i r (by rw [List.append_nil]; exact h)
    exact absurd h2.2 (by simp)
  · have h' : r ∈ t.args.filterMap id := h
    rw [ht] at h'
    exact (List.not_mem_nil h').elim

theorem readAt_imm {bk : List (Nat × Noun)} {b : Blob} {i r : Nat}
    (h : ReadAt ⟨b.par, immOps bk ++ b.body, b.fin⟩ i r) :
    (immOps bk).length ≤ i ∧ ReadAt b (i - (immOps bk).length) r := by
  rcases h with h | ⟨hi, h⟩
  · obtain ⟨h1, h2⟩ := read_pre _ _ (immOps_reads bk) i r h
    exact ⟨h1, Or.inl h2⟩
  · have hl : i = (immOps bk).length + b.body.length := hi.trans List.length_append
    exact ⟨by omega, Or.inr ⟨by omega, h⟩⟩

theorem nodup_idx : ∀ {l : List Nat}, l.Nodup → ∀ (i j r : Nat), l[i]? = some r → l[j]? = some r → i = j
  | [], _, i, j, r, h, _ => by simp at h
  | a :: l, hn, i, j, r, hi, hj => by
    have hn' := List.nodup_cons.mp hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have e : a = r := by simpa using hi
        have h : r ∈ l := List.mem_of_getElem? (by simpa using hj)
        exact absurd (by rw [e]; exact h) hn'.1
    | succ i =>
      cases j with
      | zero =>
        have e : a = r := by simpa using hj
        have h : r ∈ l := List.mem_of_getElem? (by simpa using hi)
        exact absurd (by rw [e]; exact h) hn'.1
      | succ j => exact congrArg Nat.succ (nodup_idx hn'.2 i j r (by simpa using hi) (by simpa using hj))

/-! ## The path clauses when fills move from block 0 to the entry block -/

/-- **Moving fills from block 0 to the front of the entry block keeps the four path clauses.**  `G` has a block 0
that fills `giv` and hops to `o`; `G'` fills `giv'` there and loads the registers of `bk` in front of block `o`;
`giv'` and the registers of `bk` together are the registers `giv`. -/
theorem gInv_bake {G G' : BG} {o : Nat} {giv giv' : List Nat} {bk : List (Nat × Noun)} {b : Blob} {F : Nat → Prop}
    (ho : o ≠ 0)
    (h0 : G 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩)
    (h0' : G' 0 = some ⟨[], fillOps giv', Termin.hop ⟨[], o⟩⟩)
    (hb : G o = some b)
    (hb' : G' o = some ⟨b.par, immOps bk ++ b.body, b.fin⟩)
    (hk : ∀ k, k ≠ 0 → k ≠ o → G' k = G k)
    (hperm : (giv' ++ bk.map Prod.fst).Perm giv) (hnd : giv.Nodup)
    (h : GInv F G 0) : GInv F G' 0 := by
  have hnd' : (giv' ++ bk.map Prod.fst).Nodup := hperm.nodup_iff.mpr hnd
  have hg1 : giv'.Nodup := (List.nodup_append.mp hnd').1
  have hg2 : (bk.map Prod.fst).Nodup := (List.nodup_append.mp hnd').2.1
  have hdis : ∀ r, r ∈ giv' → r ∈ bk.map Prod.fst → False :=
    fun r h1 h2 => (List.nodup_append.mp hnd').2.2 r h1 r h2 rfl
  have mem : ∀ r, r ∈ giv ↔ r ∈ giv' ∨ r ∈ bk.map Prod.fst := fun r => by
    rw [← hperm.mem_iff, List.mem_append]
  have sk : ∀ k b', G' k = some b' → ∃ b0, G k = some b0 ∧ b0.par = b'.par ∧ b0.fin = b'.fin := by
    intro k b' hb2
    by_cases k0 : k = 0
    · rw [k0, h0'] at hb2; cases hb2
      exact ⟨⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩, by rw [k0]; exact h0, rfl, rfl⟩
    · by_cases ko : k = o
      · rw [ko, hb'] at hb2; cases hb2; exact ⟨b, by rw [ko]; exact hb, rfl, rfl⟩
      · exact ⟨b', by rw [← hk k k0 ko]; exact hb2, rfl, rfl⟩
  have gf : ∀ {x z : Nat}, GFrom G' x z → GFrom G x z := by
    intro x z hf
    induction hf with
    | refl x => exact GFrom.refl x
    | step hb2 hj _ ih =>
      obtain ⟨b0, hb0, _, ef⟩ := sk _ _ hb2
      exact GFrom.step hb0 (by rw [ef]; exact hj) ih
  have gp : ∀ {l : List Nat}, GPath G' 0 l → GPath G 0 l := by
    intro l hl
    induction hl with
    | start => exact GPath.start
    | step _ hb2 hj ih =>
      obtain ⟨b0, hb0, _, ef⟩ := sk _ _ hb2
      exact GPath.step ih hb0 (by rw [ef]; exact hj)
  have dfwd : ∀ r, GDefd G' r → GDefd G r := by
    intro r ⟨k, b2, hb2, hr⟩
    by_cases k0 : k = 0
    · rw [k0, h0'] at hb2; cases hb2; rw [blockDefs_fill] at hr
      exact ⟨0, _, h0, by rw [blockDefs_fill]; exact (mem r).mpr (Or.inl hr)⟩
    · by_cases ko : k = o
      · rw [ko, hb'] at hb2; cases hb2; rw [blockDefs_imm] at hr
        rcases List.mem_append.mp hr with h1 | h1
        · exact ⟨o, b, hb, List.mem_append.mpr (Or.inl h1)⟩
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact ⟨0, _, h0, by rw [blockDefs_fill]; exact (mem r).mpr (Or.inr h2)⟩
          · exact ⟨o, b, hb, List.mem_append.mpr (Or.inr h2)⟩
      · exact ⟨k, b2, by rw [← hk k k0 ko]; exact hb2, hr⟩
  have dmono : ∀ k b0, k ≠ 0 → G k = some b0 → ∀ r, r ∈ blockDefs b0 → ∃ b2, G' k = some b2 ∧ r ∈ blockDefs b2 := by
    intro k b0 k0 hb0 r hr
    by_cases ko : k = o
    · rw [ko, hb] at hb0; cases hb0
      refine ⟨⟨b.par, immOps bk ++ b.body, b.fin⟩, by rw [ko]; exact hb', ?_⟩
      rw [blockDefs_imm]
      have hr' : r ∈ b.par ++ b.body.filterMap aliasDst := hr
      rcases List.mem_append.mp hr' with c | c
      · exact List.mem_append.mpr (Or.inl c)
      · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr c)))
    · exact ⟨b0, by rw [hk k k0 ko]; exact hb0, hr⟩
  have dbwd : ∀ r, GDefd G r → GDefd G' r := by
    intro r ⟨k, b2, hb2, hr⟩
    by_cases k0 : k = 0
    · rw [k0, h0] at hb2; cases hb2; rw [blockDefs_fill] at hr
      rcases (mem r).mp hr with c | c
      · exact ⟨0, _, h0', by rw [blockDefs_fill]; exact c⟩
      · exact ⟨o, _, hb', by rw [blockDefs_imm]; exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl c)))⟩
    · obtain ⟨b3, hb3, hr3⟩ := dmono k b2 k0 hb2 r hr
      exact ⟨k, b3, hb3, hr3⟩
  have path_o : ∀ {l : List Nat}, GPath G' 0 l → l = [0] ∨ o ∈ l := by
    intro l hl
    induction hl with
    | start => exact Or.inl rfl
    | step _ hb2 hj ih =>
      rcases ih with e | e
      · injection e with e1 e2
        rw [e1, h0'] at hb2; cases hb2
        have ej : _ = (⟨[], o⟩ : Jmp) := List.mem_singleton.mp hj
        refine Or.inr ?_
        rw [ej]
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact Or.inr (List.mem_cons.mpr (Or.inr e))
  have gsite : ∀ r', r' ∈ giv → ∃ j, GDefSite G r' (0, some j) := by
    intro r' hr'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr'
    obtain ⟨op, h1, h2⟩ := fill_put hj
    exact ⟨j, _, op, h0, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y by' j hy hj r hr z bz hz hbz
    obtain ⟨b0, hb0, _, ef⟩ := sk y by' hy
    obtain ⟨bz0, hbz0, ep, _⟩ := sk z bz hbz
    rw [← ep]
    exact h.down y b0 j hb0 (by rw [ef]; exact hj) r hr z bz0 (gf hz) hbz0
  · intro x p bx hp hx i r hread hdef
    have hdef0 := dfwd r hdef
    by_cases x0 : x = 0
    · rw [x0, h0'] at hx; cases hx; exact (fill_noread hread rfl).elim
    · by_cases xo : x = o
      · rw [xo, hb'] at hx; cases hx
        obtain ⟨hi, hr0⟩ := readAt_imm hread
        have hp0 : GPath G 0 (o :: p) := by
          have h3 := gp hp
          rwa [xo] at h3
        rcases h.first o p b hp0 hb _ r hr0 hdef0 with c | c | ⟨o', ho', b2, hb2, hr2⟩
        · exact Or.inl c
        · refine Or.inr (Or.inl ?_)
          show r ∈ ((immOps bk ++ b.body).take i).filterMap aliasDst
          rw [take_pre _ _ i hi, List.filterMap_append]
          exact List.mem_append.mpr (Or.inr c)
        · by_cases o0 : o' = 0
          · rw [o0, h0] at hb2; cases hb2; rw [blockDefs_fill] at hr2
            rcases (mem r).mp hr2 with c | c
            · exact Or.inr (Or.inr ⟨0, by rw [← o0]; exact ho', _, h0', by rw [blockDefs_fill]; exact c⟩)
            · refine Or.inr (Or.inl ?_)
              show r ∈ ((immOps bk ++ b.body).take i).filterMap aliasDst
              rw [take_pre _ _ i hi, List.filterMap_append, immOps_dsts]
              exact List.mem_append.mpr (Or.inl c)
          · obtain ⟨b3, hb3, hr3⟩ := dmono o' b2 o0 hb2 r hr2
            exact Or.inr (Or.inr ⟨o', ho', b3, hb3, hr3⟩)
      · have hx0 : G x = some bx := by rw [← hk x x0 xo]; exact hx
        rcases h.first x p bx (gp hp) hx0 i r hread hdef0 with c | c | ⟨o', ho', b2, hb2, hr2⟩
        · exact Or.inl c
        · exact Or.inr (Or.inl c)
        · by_cases o0 : o' = 0
          · rw [o0, h0] at hb2; cases hb2; rw [blockDefs_fill] at hr2
            rcases (mem r).mp hr2 with c | c
            · exact Or.inr (Or.inr ⟨0, by rw [← o0]; exact ho', _, h0', by rw [blockDefs_fill]; exact c⟩)
            · have hop : o ∈ p := by
                rcases path_o hp with e | e
                · injection e with e1 _
                  exact absurd e1 x0
                · rcases List.mem_cons.mp e with e1 | e1
                  · exact absurd e1.symm xo
                  · exact e1
              exact Or.inr (Or.inr ⟨o, hop, _, hb', by
                rw [blockDefs_imm]
                exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl c)))⟩)
          · obtain ⟨b3, hb3, hr3⟩ := dmono o' b2 o0 hb2 r hr2
            exact Or.inr (Or.inr ⟨o', ho', b3, hb3, hr3⟩)
  · intro r s s' h1 d1 h2 d2
    have cls : ∀ s : Nat × Option Nat, GDefSite G' r s →
        (s.1 = 0 ∧ ∃ i, s.2 = some i ∧ giv'[i]? = some r) ∨
        (s.1 = o ∧ ∃ i, s.2 = some i ∧ (bk.map Prod.fst)[i]? = some r) ∨
        (s.1 ≠ 0 ∧ ∃ t, GDefSite G r (s.1, t) ∧ (s.1 ≠ o → t = s.2) ∧
          (s.1 = o → (s.2 = none ∧ t = none) ∨
            ∃ i, s.2 = some i ∧ (immOps bk).length ≤ i ∧ t = some (i - (immOps bk).length))) := by
      intro s d
      obtain ⟨k, oi⟩ := s
      by_cases k0 : k = 0
      · cases oi with
        | none =>
          obtain ⟨b2, hb2, hr⟩ := d
          rw [k0, h0'] at hb2; cases hb2
          exact (List.not_mem_nil hr).elim
        | some i =>
          obtain ⟨b2, op, hb2, hop, hd⟩ := d
          rw [k0, h0'] at hb2; cases hb2
          exact Or.inl ⟨k0, i, rfl, fill_get hop hd⟩
      · by_cases ko : k = o
        · cases oi with
          | none =>
            obtain ⟨b2, hb2, hr⟩ := d
            rw [ko, hb'] at hb2; cases hb2
            exact Or.inr (Or.inr ⟨k0, none, ⟨b, by rw [ko]; exact hb, hr⟩, fun c => absurd ko c,
              fun _ => Or.inl ⟨rfl, rfl⟩⟩)
          | some i =>
            obtain ⟨b2, op, hb2, hop, hd⟩ := d
            rw [ko, hb'] at hb2; cases hb2
            by_cases hi : i < (immOps bk).length
            · have hop' : (immOps bk)[i]? = some op := by
                rw [← List.getElem?_append_left hi]; exact hop
              exact Or.inr (Or.inl ⟨ko, i, rfl, immOps_get hop' hd⟩)
            · have hi' : (immOps bk).length ≤ i := Nat.le_of_not_lt hi
              have hop' : b.body[i - (immOps bk).length]? = some op := by
                rw [← List.getElem?_append_right hi']; exact hop
              exact Or.inr (Or.inr ⟨k0, some (i - (immOps bk).length), ⟨b, op, by rw [ko]; exact hb, hop', hd⟩,
                fun c => absurd ko c, fun _ => Or.inr ⟨i, rfl, hi', rfl⟩⟩)
        · refine Or.inr (Or.inr ⟨k0, oi, ?_, fun _ => rfl, fun c => absurd c ko⟩)
          cases oi with
          | none =>
            obtain ⟨b2, hb2, hr⟩ := d
            exact ⟨b2, by rw [← hk k k0 ko]; exact hb2, hr⟩
          | some i =>
            obtain ⟨b2, op, hb2, hop, hd⟩ := d
            exact ⟨b2, op, by rw [← hk k k0 ko]; exact hb2, hop, hd⟩
    have cross : ∀ s' : Nat × Option Nat, r ∈ giv → s'.1 ≠ 0 → GFrom G' 0 s'.1 →
        (∃ t, GDefSite G r (s'.1, t)) → False := by
      intro s' hr hs hreach ⟨t, dt⟩
      obtain ⟨j, dj⟩ := gsite r hr
      have e := h.once r (0, some j) (s'.1, t) (GFrom.refl 0) dj (gf hreach) dt
      exact hs (congrArg Prod.fst e).symm
    rcases cls s d1 with ⟨e1, i, ei, gi⟩ | ⟨e1, i, ei, gi⟩ | ⟨e1, t, dt, t1, t2⟩ <;>
      rcases cls s' d2 with ⟨e1', i', ei', gi'⟩ | ⟨e1', i', ei', gi'⟩ | ⟨e1', t', dt', t1', t2'⟩
    · have e := nodup_idx hg1 i i' r gi gi'
      exact Prod.ext (e1.trans e1'.symm) (by rw [ei, ei', e])
    · exact (hdis r (List.mem_of_getElem? gi) (List.mem_of_getElem? gi')).elim
    · exact (cross s' ((mem r).mpr (Or.inl (List.mem_of_getElem? gi))) e1' h2 ⟨t', dt'⟩).elim
    · exact (hdis r (List.mem_of_getElem? gi') (List.mem_of_getElem? gi)).elim
    · have e := nodup_idx hg2 i i' r gi gi'
      exact Prod.ext (e1.trans e1'.symm) (by rw [ei, ei', e])
    · exact (cross s' ((mem r).mpr (Or.inr (List.mem_of_getElem? gi))) e1' h2 ⟨t', dt'⟩).elim
    · exact (cross s ((mem r).mpr (Or.inl (List.mem_of_getElem? gi'))) e1 h1 ⟨t, dt⟩).elim
    · exact (cross s ((mem r).mpr (Or.inr (List.mem_of_getElem? gi'))) e1 h1 ⟨t, dt⟩).elim
    · have e := h.once r (s.1, t) (s'.1, t') (gf h1) dt (gf h2) dt'
      have ek : s.1 = s'.1 := (Prod.mk.inj e).1
      have et : t = t' := (Prod.mk.inj e).2
      refine Prod.ext ek ?_
      by_cases so : s.1 = o
      · have so' : s'.1 = o := ek.symm.trans so
        rcases t2 so with ⟨a1, a2⟩ | ⟨i, a1, a2, a3⟩ <;> rcases t2' so' with ⟨c1, c2⟩ | ⟨i', c1, c2, c3⟩
        · rw [a1, c1]
        · rw [a2, c3] at et; cases et
        · rw [a3, c2] at et; cases et
        · rw [a3, c3] at et
          have e4 : i - (immOps bk).length = i' - (immOps bk).length := Option.some.inj et
          rw [a1, c1]
          congr 1
          omega
      · have so' : s'.1 ≠ o := fun c => so (ek.trans c)
        rw [← t1 so, ← t1' so', et]
  · intro x bx i r hx hbx hread
    by_cases x0 : x = 0
    · rw [x0, h0'] at hbx; cases hbx; exact (fill_noread hread rfl).elim
    · by_cases xo : x = o
      · rw [xo, hb'] at hbx; cases hbx
        obtain ⟨_, hr0⟩ := readAt_imm hread
        have hx' : GFrom G 0 o := by
          have h3 := gf hx
          rwa [xo] at h3
        rcases h.reads o b _ r hx' hb hr0 with c | c
        · exact Or.inl (dbwd r c)
        · exact Or.inr c
      · rcases h.reads x bx i r (gf hx) (by rw [← hk x x0 xo]; exact hbx) hread with c | c
        · exact Or.inl (dbwd r c)
        · exact Or.inr c

/-- **The same when the entry block is block 0**: the view hides it, block 0 hops to itself and reads nothing. -/
theorem gInv_self {G G' : BG} {giv giv' : List Nat} {F : Nat → Prop}
    (h0 : G 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], 0⟩⟩)
    (h0' : G' 0 = some ⟨[], fillOps giv', Termin.hop ⟨[], 0⟩⟩)
    (hk : ∀ k, k ≠ 0 → G' k = G k) (hg1 : giv'.Nodup) (h : GInv F G 0) : GInv F G' 0 := by
  have sk : ∀ k b', G' k = some b' → ∃ b0, G k = some b0 ∧ b0.par = b'.par ∧ b0.fin = b'.fin := by
    intro k b' hb2
    by_cases k0 : k = 0
    · rw [k0, h0'] at hb2; cases hb2
      exact ⟨⟨[], fillOps giv, Termin.hop ⟨[], 0⟩⟩, by rw [k0]; exact h0, rfl, rfl⟩
    · exact ⟨b', by rw [← hk k k0]; exact hb2, rfl, rfl⟩
  have gf : ∀ {x z : Nat}, GFrom G' x z → GFrom G x z := by
    intro x z hf
    induction hf with
    | refl x => exact GFrom.refl x
    | step hb2 hj _ ih =>
      obtain ⟨b0, hb0, _, ef⟩ := sk _ _ hb2
      exact GFrom.step hb0 (by rw [ef]; exact hj) ih
  have only : ∀ {x z : Nat}, GFrom G' x z → x = 0 → z = 0 := by
    intro x z hf
    induction hf with
    | refl x => exact id
    | step hb2 hj _ ih =>
      intro e
      rw [e, h0'] at hb2; cases hb2
      have ej : _ = (⟨[], 0⟩ : Jmp) := List.mem_singleton.mp hj
      exact ih (by rw [ej])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y by' j hy hj r hr z bz hz hbz
    obtain ⟨b0, hb0, _, ef⟩ := sk y by' hy
    obtain ⟨bz0, hbz0, ep, _⟩ := sk z bz hbz
    rw [← ep]
    exact h.down y b0 j hb0 (by rw [ef]; exact hj) r hr z bz0 (gf hz) hbz0
  · intro x p bx hp hx i r hread _
    have x0 : x = 0 := only (gPath_from hp x p rfl) rfl
    rw [x0, h0'] at hx; cases hx; exact (fill_noread hread rfl).elim
  · intro r s s' h1 d1 h2 d2
    obtain ⟨k, oi⟩ := s
    obtain ⟨k', oi'⟩ := s'
    have k0 : k = 0 := only h1 rfl
    have k0' : k' = 0 := only h2 rfl
    cases oi with
    | none =>
      obtain ⟨b2, hb2, hr⟩ := d1
      rw [k0, h0'] at hb2; cases hb2
      exact (List.not_mem_nil hr).elim
    | some i =>
      cases oi' with
      | none =>
        obtain ⟨b2, hb2, hr⟩ := d2
        rw [k0', h0'] at hb2; cases hb2
        exact (List.not_mem_nil hr).elim
      | some i' =>
        obtain ⟨b2, op, hb2, hop, hd⟩ := d1
        obtain ⟨b3, op', hb3, hop', hd'⟩ := d2
        rw [k0, h0'] at hb2; cases hb2
        rw [k0', h0'] at hb3; cases hb3
        have e := nodup_idx hg1 i i' r (fill_get hop hd) (fill_get hop' hd')
        rw [k0, k0', e]
  · intro x bx i r hx hbx hread
    have x0 : x = 0 := only hx rfl
    rw [x0, h0'] at hbx; cases hbx; exact (fill_noread hread rfl).elim

/-! ## `BakeMid` -/

theorem addOps_live {g g' : Comp.Gen TM} {o : Nat} {ops : List Pole} {b : Blob} (hd : g.drop = false)
    (hb : HoonMap.get g.blocks o = some b) (h : addOps o ops g = some ((), g')) :
    (∀ k, HoonMap.get g'.blocks k =
        if k = o then some ⟨b.par, ops ++ b.body, b.fin⟩ else HoonMap.get g.blocks k) ∧
      g'.cond = g.cond ∧ g'.re = g.re ∧ g'.drop = g.drop := by
  unfold addOps at h
  rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true), hb] at h
  cases h
  exact ⟨fun k => HoonMap.get_put _ _ _ _, rfl, rfl, rfl⟩

/-- **The load of the baked registers keeps `MidN`**, at the baked need. -/
theorem bakeMid : BakeMid := by
  intro g3 g4 o nedF less bak hM hbak hadd
  have hperm := bakeNeed_perm hbak
  obtain ⟨b, hb, hpar⟩ := hM.ent
  obtain ⟨hget, hcond, hre, hdrop⟩ := addOps_live (ops := immOps bak.2) hM.live hb hadd
  have hnd' : (flattenNeed bak.1 ++ bak.2.map Prod.fst).Nodup := hperm.nodup_iff.mpr hM.given.1
  have hg1 : (flattenNeed bak.1).Nodup := (List.nodup_append.mp hnd').1
  have hdis : ∀ r, r ∈ flattenNeed bak.1 → r ∈ bak.2.map Prod.fst → False :=
    fun r h1 h2 => (List.nodup_append.mp hnd').2.2 r h1 r h2 rfl
  have mem : ∀ r, r ∈ flattenNeed nedF ↔ r ∈ flattenNeed bak.1 ∨ r ∈ bak.2.map Prod.fst := fun r => by
    rw [← hperm.mem_iff, List.mem_append]
  have hget' : ∀ k b', HoonMap.get g4.blocks k = some b' →
      (k = o ∧ b' = ⟨b.par, immOps bak.2 ++ b.body, b.fin⟩) ∨ (k ≠ o ∧ HoonMap.get g3.blocks k = some b') := by
    intro k b' h
    rw [hget] at h
    by_cases ko : k = o
    · rw [ite_eq_left ko] at h; cases h; exact Or.inl ⟨ko, rfl⟩
    · rw [ite_eq_right ko] at h; exact Or.inr ⟨ko, h⟩
  have old : ∀ k b', HoonMap.get g4.blocks k = some b' →
      ∃ b0, HoonMap.get g3.blocks k = some b0 ∧ b0.par = b'.par ∧ b0.fin = b'.fin := by
    intro k b' h
    rcases hget' k b' h with ⟨ko, e⟩ | ⟨_, h'⟩
    · rw [e]; exact ⟨b, by rw [ko]; exact hb, rfl, rfl⟩
    · exact ⟨b', h', rfl, rfl⟩
  have unpb : ∀ x ∈ bak.2.map Prod.fst, unproxy g3.cond x = x :=
    fun x hx => unp_none (hM.given.2.1 x ((mem x).mpr (Or.inr hx))).1
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨hg1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hdrop.trans hM.live, (by intro _ _ _ _ _ _ _ _ h; simp at h), (by intro _ _ _ h; simp at h), ?_,
    (by intro _ _ _ _ _ h; simp at h), (by intro _ _ _ _ h; simp at h)⟩
  · intro k b' h
    obtain ⟨b0, h0, ep, _⟩ := old k b' h
    rw [← ep]; exact hM.par k b0 h0
  · intro k b' j h ht hj
    obtain ⟨b0, h0, _, ef⟩ := old k b' h
    exact hM.two k b0 j h0 (by rw [ef]; exact ht) (by rw [ef]; exact hj)
  · intro k b' j b2 h hj h2
    obtain ⟨b0, h0, _, ef⟩ := old k b' h
    obtain ⟨b20, h20, ep, _⟩ := old _ b2 h2
    rw [← ep]
    exact hM.arity k b0 j b20 h0 (by rw [ef]; exact hj) h20
  · intro k b' h r hr
    rw [hcond]
    rcases hget' k b' h with ⟨ko, e⟩ | ⟨_, h'⟩
    · rw [e, blockDefs_imm] at hr
      rcases List.mem_append.mp hr with c | c
      · exact hM.proxy.1 o b hb r (List.mem_append.mpr (Or.inl c))
      · rcases List.mem_append.mp c with c | c
        · exact (hM.given.2.1 r ((mem r).mpr (Or.inr c))).1
        · exact hM.proxy.1 o b hb r (List.mem_append.mpr (Or.inr c))
    · exact hM.proxy.1 k b' h' r hr
  · intro k e he
    rw [hcond] at he ⊢
    exact hM.proxy.2 k e he
  · intro r hr
    rw [hcond, hre]
    exact hM.given.2.1 r ((mem r).mpr (Or.inl hr))
  · intro r hr k b' h hd
    have hr0 : r ∈ flattenNeed nedF := (mem r).mpr (Or.inl hr)
    rcases hget' k b' h with ⟨ko, e⟩ | ⟨_, h'⟩
    · rw [e, blockDefs_imm] at hd
      rcases List.mem_append.mp hd with c | c
      · exact hM.given.2.2 r hr0 o b hb (List.mem_append.mpr (Or.inl c))
      · rcases List.mem_append.mp c with c | c
        · exact hdis r hr c
        · exact hM.given.2.2 r hr0 o b hb (List.mem_append.mpr (Or.inr c))
    · exact hM.given.2.2 r hr0 k b' h' hd
  · exact ⟨⟨b.par, immOps bak.2 ++ b.body, b.fin⟩, by rw [hget, ite_eq_left rfl], hpar⟩
  · intro k b' h x hx
    rw [hre]
    rcases hget' k b' h with ⟨ko, e⟩ | ⟨_, h'⟩
    · rw [e] at hx
      have hx' : x ∈ b.par ++ blockDefs ⟨b.par, immOps bak.2 ++ b.body, b.fin⟩ := hx
      rw [blockDefs_imm] at hx'
      rcases List.mem_append.mp hx' with c | c
      · exact hM.regs.1 o b hb x (List.mem_append.mpr (Or.inl c))
      · rcases List.mem_append.mp c with c | c
        · exact hM.regs.1 o b hb x (List.mem_append.mpr (Or.inl c))
        · rcases List.mem_append.mp c with c | c
          · exact (hM.given.2.1 x ((mem x).mpr (Or.inr c))).2
          · exact hM.regs.1 o b hb x (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr c))))
    · exact hM.regs.1 k b' h' x hx
  · intro k b' h x hx
    rw [hre]
    rcases hget' k b' h with ⟨ko, e⟩ | ⟨_, h'⟩
    · rw [e] at hx
      have hx' : x ∈ (immOps bak.2 ++ b.body).flatMap poleRegs ++ finRegs b.fin := hx
      rw [List.flatMap_append, immOps_regs] at hx'
      rcases List.mem_append.mp hx' with c | c
      · rcases List.mem_append.mp c with c | c
        · exact (hM.given.2.1 x ((mem x).mpr (Or.inr c))).2
        · exact hM.regs.2.1 o b hb x (List.mem_append.mpr (Or.inl c))
      · exact hM.regs.2.1 o b hb x (List.mem_append.mpr (Or.inr c))
    · exact hM.regs.2.1 k b' h' x hx
  · intro k e he
    rw [hcond] at he
    rw [hre]
    exact hM.regs.2.2 k e he
  · have hv0 : ∀ (g : Comp.Gen TM) (l : List Nat),
        midView g o l (fun _ => []) 0 = some ⟨[], fillOps l, Termin.hop ⟨[], o⟩⟩ := by
      intro g l
      unfold midView
      rw [ite_eq_left rfl]
    have hvk : ∀ k, k ≠ 0 → k ≠ o → midView g4 o (flattenNeed bak.1) (fun _ => []) k =
        midView g3 o (flattenNeed nedF) (fun _ => []) k := by
      intro k k0 ko
      unfold midView
      rw [ite_eq_right k0, ite_eq_right k0, hget, ite_eq_right ko, hcond]
    by_cases o0 : o = 0
    · have hv0' : ∀ (g : Comp.Gen TM) (l : List Nat),
          midView g o l (fun _ => []) 0 = some ⟨[], fillOps l, Termin.hop ⟨[], 0⟩⟩ := by
        intro g l
        rw [hv0, o0]
      exact gInv_self (hv0' g3 _) (hv0' g4 _) (fun k k0 => hvk k k0 (by rw [o0]; exact k0)) hg1 hM.view
    · have e : (immOps bak.2 ++ b.body).map (renPole (unproxy g3.cond)) =
          immOps bak.2 ++ b.body.map (renPole (unproxy g3.cond)) := by
        rw [List.map_append, immOps_ren _ _ unpb]
      have hbo : midView g3 o (flattenNeed nedF) (fun _ => []) o =
          some ⟨b.par.map (unproxy g3.cond), b.body.map (renPole (unproxy g3.cond)),
            renFin (unproxy g3.cond) b.fin⟩ := by
        unfold midView
        rw [ite_eq_right o0, hb]
        simp only [List.append_nil]
        rfl
      have hbo' : midView g4 o (flattenNeed bak.1) (fun _ => []) o =
          some ⟨b.par.map (unproxy g3.cond), immOps bak.2 ++ b.body.map (renPole (unproxy g3.cond)),
            renFin (unproxy g3.cond) b.fin⟩ := by
        unfold midView
        rw [ite_eq_right o0, hget, ite_eq_left rfl, hcond]
        simp only [List.append_nil]
        show some (⟨b.par.map (unproxy g3.cond), (immOps bak.2 ++ b.body).map (renPole (unproxy g3.cond)),
          renFin (unproxy g3.cond) b.fin⟩ : Blob) = _
        rw [e]
      exact gInv_bake (b := ⟨b.par.map (unproxy g3.cond), b.body.map (renPole (unproxy g3.cond)),
        renFin (unproxy g3.cond) b.fin⟩) o0 (hv0 g3 _) (hv0 g4 _) hbo hbo' hvk hperm hM.given.1 hM.view

end Formalization.SkaModel.Total
