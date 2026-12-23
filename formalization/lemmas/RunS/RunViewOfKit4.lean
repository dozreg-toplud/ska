import lemmas.RunS.RunViewOfKit3

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The kit of (LIVE-REL), fourth part: the three steps that were not written (track V, run three, 2026-12-23)

## 1. The cut of `+meet-lax` (`Live.cut`)

The instance of `Live.regionN` (`RunViewOfKit3.lean` section 4b) for one cut: `meetLax` of
`lemmas/Run/Model/Ska/CompLazyRun.lean` 364 (`+meet-lax`, with `forkNeed` 249 and `insertHop` 210).  On any
graph, with the six blocks written out:

* before: `o ↦ ⟨[], P ++ B, fin⟩` (`P`: the ops in front that go away or stay, in the view the fills of the
  entries at `o`; `B`: the body that moves);
* behind: `o ↦ ⟨[], P', hop oif⟩`, `oif ↦ ⟨[], [], brz g o0 o1⟩`, `o0 ↦ ⟨[], P0, hop ⟨a0, barg⟩⟩`,
  `o1 ↦ ⟨[], P1, hop ⟨a1, barg⟩⟩`, `barg ↦ ⟨T, [], hop oin⟩`, `oin ↦ ⟨[], B, fin⟩`.

`T`: the registers of the need that is met (the parameters of the join).  `N`: the new registers (the flag read
by proxy, the registers of `+fork-need`, the registers of the need `l`): the conclusion lets them be live.  `P0`,
`P1`: what the view has in front of `o0` and `o1` (the fills of the two needs of `+fork-need`, as entries in
flight at `o0` and `o1`, so that the next `+meet` at `o0` or `o1` is a step of the kit again: ops in front, or one
more cut); they are `[]` on the raw graph.

Conclusion: what is live behind at `o` or at a block that is none of the six is live there before, or of `N`.

THE HEAD OF A SOFT CALL IS NEVER CUT (for the site; by reading, 2026-12-23 18:45).  In the view a block is the
fills of its entries, its body, then the request ops and the soft fills of the soft calls whose HEAD it is
(`preViewN`, `lemmas/Total/PreOptN.lean` 112).  If the cut block were the head of a soft call, those ops would
stay at `o` in the view behind while the body moves to `oin`, and the shape above (`B` whole at `oin`) would not
be the view's.  It is not: `meetLax` runs `copyTag o [o0, o1]` first, which returns nothing on a block without a
tag (`copyTag`, `CompLazyRun.lean` 203), and the head of an open call has no tag (`CallShape.htag`, in
`StOK.dom.shape`).  So at the site `B` is the renamed raw body alone: no new clause.  (The same argument is in the
law already for the epilogue of a deferred `%mean`, `CallShape.etag`, `RunHop.lean` 225.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs jmpRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. The cut -/

theorem drop_len_add {α : Type} : ∀ (P B : List α) (i : Nat), (P ++ B).drop (P.length + i) = B.drop i
  | [], B, i => by simp
  | a :: P, B, i => by
    have e : (a :: P).length + i = (P.length + i) + 1 := by rw [List.length_cons]; omega
    rw [e, List.cons_append, List.drop_succ_cons]
    exact drop_len_add P B i

theorem take_len_add {α : Type} : ∀ (P B : List α) (i : Nat), (P ++ B).take (P.length + i) = P ++ B.take i
  | [], B, i => by simp
  | a :: P, B, i => by
    have e : (a :: P).length + i = (P.length + i) + 1 := by rw [List.length_cons]; omega
    rw [e, List.cons_append, List.take_succ_cons, take_len_add P B i, List.cons_append]

/-- A read of the tail of a body is a read of the whole body. -/
theorem readAt_tail {P B : List Pole} {fin : Termin} {p p' : List Nat} {i r : Nat}
    (h : ReadAt ⟨p', B, fin⟩ i r) : ReadAt ⟨p, P ++ B, fin⟩ (P.length + i) r := by
  rcases h with h | ⟨hi, hr⟩
  · refine Or.inl ?_
    show r ∈ ((((P ++ B).drop (P.length + i)).head?.map aliasReads).getD [])
    rw [drop_len_add]
    exact h
  · refine Or.inr ⟨?_, hr⟩
    show P.length + i = (P ++ B).length
    rw [List.length_append, (hi : i = B.length)]

/-- The six labels of a cut. -/
def CutL (o oif o0 o1 barg oin k : Nat) : Prop :=
  k = o ∨ k = oif ∨ k = o0 ∨ k = o1 ∨ k = barg ∨ k = oin

/-- **The certificate of the cut** (section 4b of `RunViewOfKit3.lean`): at the cut block what was live there
before or is new; at the block of the body also what the ops in front defined (`D`); at the four blocks between
what the ops in front defined and the join does not give (`T`). -/
def CutAv (G : BG) (N : Nat → Prop) (D T : List Nat) (o oin : Nat) (k r : Nat) : Prop :=
  if k = o then Live G o r ∨ N r
  else if k = oin then Live G o r ∨ r ∈ D ∨ N r
  else Live G o r ∨ (r ∈ D ∧ r ∉ T) ∨ N r

theorem cutAv_o {G : BG} {N : Nat → Prop} {D T : List Nat} {o oin r : Nat} :
    CutAv G N D T o oin o r ↔ (Live G o r ∨ N r) := by
  unfold CutAv
  rw [if_pos rfl]

theorem cutAv_oin {G : BG} {N : Nat → Prop} {D T : List Nat} {o oin r : Nat} (h : oin ≠ o) :
    CutAv G N D T o oin oin r ↔ (Live G o r ∨ r ∈ D ∨ N r) := by
  unfold CutAv
  rw [if_neg h, if_pos rfl]

theorem cutAv_mid {G : BG} {N : Nat → Prop} {D T : List Nat} {o oin k r : Nat} (h1 : k ≠ o) (h2 : k ≠ oin) :
    CutAv G N D T o oin k r ↔ (Live G o r ∨ (r ∈ D ∧ r ∉ T) ∨ N r) := by
  unfold CutAv
  rw [if_neg h1, if_neg h2]

/-- **(K-CUT)**: the cut of `+meet-lax` on any graph.  What is live behind at the cut block or at a block that is
none of the six is live there before, or is a new register (`N`).

`hnew`: of the six, a block outside jumps to the cut block only (the five others are new labels).  `hfin`: the end
of the cut block leaves the six.  `hP'r`: the ops that stay in front read what was live at the block, new
registers, or what they define in front.  `hP'D`: they define what the ops in front before defined, but for the
parameters of the join.  `hP0`, `hP1`: the two blocks that meet read new registers or what they define. -/
theorem Live.cut {G G' : BG} {o oif o0 o1 barg oin g : Nat} {P P' B P0 P1 : List Pole} {fin : Termin}
    {T a0 a1 : List Nat} (N : Nat → Prop)
    (hd : [o, oif, o0, o1, barg, oin].Nodup)
    (hGo : G o = some ⟨[], P ++ B, fin⟩)
    (hG'o : G' o = some ⟨[], P', Termin.hop (jmp0 oif)⟩)
    (hoif : G' oif = some ⟨[], [], Termin.brz g (jmp0 o0) (jmp0 o1)⟩)
    (ho0 : G' o0 = some ⟨[], P0, Termin.hop ⟨a0.map some, barg⟩⟩)
    (ho1 : G' o1 = some ⟨[], P1, Termin.hop ⟨a1.map some, barg⟩⟩)
    (hbarg : G' barg = some ⟨T, [], Termin.hop (jmp0 oin)⟩)
    (hoin : G' oin = some ⟨[], B, fin⟩)
    (hout : ∀ k, ¬ CutL o oif o0 o1 barg oin k → G' k = G k)
    (hnew : ∀ x b j, ¬ CutL o oif o0 o1 barg oin x → G x = some b → j ∈ getJmps b.fin →
      CutL o oif o0 o1 barg oin j.there → j.there = o)
    (hfin : ∀ j ∈ getJmps fin, ¬ CutL o oif o0 o1 barg oin j.there)
    (hg : N g)
    (hP'r : ∀ i r, ReadAt ⟨[], P', Termin.hop (jmp0 oif)⟩ i r →
      Live G o r ∨ N r ∨ r ∈ (P'.take i).filterMap aliasDst)
    (hP'D : ∀ r ∈ P.filterMap aliasDst, r ∉ T → r ∈ P'.filterMap aliasDst)
    (hP0 : ∀ i r, ReadAt ⟨[], P0, Termin.hop ⟨a0.map some, barg⟩⟩ i r →
      N r ∨ r ∈ (P0.take i).filterMap aliasDst)
    (hP1 : ∀ i r, ReadAt ⟨[], P1, Termin.hop ⟨a1.map some, barg⟩⟩ i r →
      N r ∨ r ∈ (P1.take i).filterMap aliasDst)
    {k r : Nat} (h : Live G' k r) (hk : k = o ∨ ¬ CutL o oif o0 o1 barg oin k) : Live G k r ∨ N r := by
  classical
  -- the six labels are apart
  have n1 := (List.nodup_cons.1 hd).1
  have hd2 := (List.nodup_cons.1 hd).2
  have n2 := (List.nodup_cons.1 hd2).1
  have hd3 := (List.nodup_cons.1 hd2).2
  have n3 := (List.nodup_cons.1 hd3).1
  have hd4 := (List.nodup_cons.1 hd3).2
  have n4 := (List.nodup_cons.1 hd4).1
  have hd5 := (List.nodup_cons.1 hd4).2
  have n5 := (List.nodup_cons.1 hd5).1
  have e_o_oif : o ≠ oif := fun e => n1 (by simp [e])
  have e_o_o0 : o ≠ o0 := fun e => n1 (by simp [e])
  have e_o_o1 : o ≠ o1 := fun e => n1 (by simp [e])
  have e_o_barg : o ≠ barg := fun e => n1 (by simp [e])
  have e_o_oin : o ≠ oin := fun e => n1 (by simp [e])
  have e_oif_oin : oif ≠ oin := fun e => n2 (by simp [e])
  have e_o0_oin : o0 ≠ oin := fun e => n3 (by simp [e])
  have e_o1_oin : o1 ≠ oin := fun e => n4 (by simp [e])
  have e_barg_oin : barg ≠ oin := fun e => n5 (by simp [e])
  -- the blocks of the region behind
  have hblk : ∀ x b', CutL o oif o0 o1 barg oin x → G' x = some b' →
      (o = x ∧ b' = ⟨[], P', Termin.hop (jmp0 oif)⟩) ∨
      (oif = x ∧ b' = ⟨[], [], Termin.brz g (jmp0 o0) (jmp0 o1)⟩) ∨
      (o0 = x ∧ b' = ⟨[], P0, Termin.hop ⟨a0.map some, barg⟩⟩) ∨
      (o1 = x ∧ b' = ⟨[], P1, Termin.hop ⟨a1.map some, barg⟩⟩) ∨
      (barg = x ∧ b' = ⟨T, [], Termin.hop (jmp0 oin)⟩) ∨
      (oin = x ∧ b' = ⟨[], B, fin⟩) := by
    intro x b' hx hb'
    rcases hx with e | e | e | e | e | e
    · rw [e, hG'o] at hb'
      exact Or.inl ⟨e.symm, (Option.some.inj hb').symm⟩
    · rw [e, hoif] at hb'
      exact Or.inr (Or.inl ⟨e.symm, (Option.some.inj hb').symm⟩)
    · rw [e, ho0] at hb'
      exact Or.inr (Or.inr (Or.inl ⟨e.symm, (Option.some.inj hb').symm⟩))
    · rw [e, ho1] at hb'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm, (Option.some.inj hb').symm⟩)))
    · rw [e, hbarg] at hb'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm, (Option.some.inj hb').symm⟩))))
    · rw [e, hoin] at hb'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm, (Option.some.inj hb').symm⟩))))
  have hmid : ∀ {x v : Nat}, x ≠ o → x ≠ oin →
      (CutAv G N (P.filterMap aliasDst) T o oin x v ↔
        (Live G o v ∨ (v ∈ P.filterMap aliasDst ∧ v ∉ T) ∨ N v)) := fun h1 h2 => cutAv_mid h1 h2
  have hNil : ∀ (i v : Nat), ¬ v ∈ (((([] : List Pole).drop i).head?.map aliasReads).getD []) := by
    intro i v hv
    simp at hv
  have key : (CutL o oif o0 o1 barg oin k → CutAv G N (P.filterMap aliasDst) T o oin k r) ∧
      (¬ CutL o oif o0 o1 barg oin k → Live G k r ∨ N r) := by
    refine Live.regionN (CutL o oif o0 o1 barg oin) (CutAv G N (P.filterMap aliasDst) T o oin) N hout
      ?_ ?_ ?_ ?_ h
    · -- a block outside jumps into the region: to the cut block
      intro x b j hx hb hj hCj v hav
      have e := hnew x b j hx hb hj hCj
      rw [e] at hav ⊢
      exact cutAv_o.1 hav
    · -- the reads of the region
      intro x b' hx hb' i v hr
      rcases hblk x b' hx hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hP'r i v hr with h1 | h1 | h1
        · exact Or.inl (cutAv_o.2 (Or.inl h1))
        · exact Or.inl (cutAv_o.2 (Or.inr h1))
        · exact Or.inr (Or.inr h1)
      · rcases hr with h1 | ⟨_, h1⟩
        · exact absurd h1 (hNil i v)
        · have hvg : v = g := by simpa [finRegs, jmpRegs, jmp0] using h1
          exact Or.inl ((hmid e_o_oif.symm e_oif_oin).2 (Or.inr (Or.inr (by rw [hvg]; exact hg))))
      · rcases hP0 i v hr with h1 | h1
        · exact Or.inl ((hmid e_o_o0.symm e_o0_oin).2 (Or.inr (Or.inr h1)))
        · exact Or.inr (Or.inr h1)
      · rcases hP1 i v hr with h1 | h1
        · exact Or.inl ((hmid e_o_o1.symm e_o1_oin).2 (Or.inr (Or.inr h1)))
        · exact Or.inr (Or.inr h1)
      · rcases hr with h1 | ⟨_, h1⟩
        · exact absurd h1 (hNil i v)
        · have : False := by simpa [finRegs, jmpRegs, jmp0] using h1
          exact this.elim
      · have hr' : ReadAt ⟨[], P ++ B, fin⟩ (P.length + i) v := readAt_tail hr
        by_cases hD : v ∈ P.filterMap aliasDst
        · exact Or.inl ((cutAv_oin e_o_oin.symm).2 (Or.inr (Or.inl hD)))
        · by_cases hB : v ∈ (B.take i).filterMap aliasDst
          · exact Or.inr (Or.inr hB)
          · have hnot : v ∉ ((P ++ B).take (P.length + i)).filterMap aliasDst := by
              rw [take_len_add, List.filterMap_append, List.mem_append]
              exact fun hh => hh.elim hD hB
            exact Or.inl ((cutAv_oin e_o_oin.symm).2 (Or.inl (Live.read hGo hr' (by simp) hnot)))
    · -- the jumps inside the region
      intro x b' j hx hb' hj hCj v hav
      rcases hblk x b' hx hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ej : j = jmp0 oif := by simpa [getJmps] using hj
        subst ej
        rcases (hmid (x := oif) e_o_oif.symm e_oif_oin).1 hav with h1 | ⟨h1, h2⟩ | h1
        · exact Or.inl (cutAv_o.2 (Or.inl h1))
        · refine Or.inr ?_
          show v ∈ ([] : List Nat) ++ P'.filterMap aliasDst
          rw [List.nil_append]
          exact hP'D v h1 h2
        · exact Or.inl (cutAv_o.2 (Or.inr h1))
      · have ej : j = jmp0 o0 ∨ j = jmp0 o1 := by simpa [getJmps] using hj
        rcases ej with rfl | rfl
        · exact Or.inl ((hmid e_o_oif.symm e_oif_oin).2 ((hmid (x := o0) e_o_o0.symm e_o0_oin).1 hav))
        · exact Or.inl ((hmid e_o_oif.symm e_oif_oin).2 ((hmid (x := o1) e_o_o1.symm e_o1_oin).1 hav))
      · have ej : j = ⟨a0.map some, barg⟩ := by simpa [getJmps] using hj
        subst ej
        exact Or.inl ((hmid e_o_o0.symm e_o0_oin).2 ((hmid (x := barg) e_o_barg.symm e_barg_oin).1 hav))
      · have ej : j = ⟨a1.map some, barg⟩ := by simpa [getJmps] using hj
        subst ej
        exact Or.inl ((hmid e_o_o1.symm e_o1_oin).2 ((hmid (x := barg) e_o_barg.symm e_barg_oin).1 hav))
      · have ej : j = jmp0 oin := by simpa [getJmps] using hj
        subst ej
        rcases (cutAv_oin (oin := oin) e_o_oin.symm).1 hav with h1 | h1 | h1
        · exact Or.inl ((hmid e_o_barg.symm e_barg_oin).2 (Or.inl h1))
        · by_cases hT : v ∈ T
          · refine Or.inr ?_
            show v ∈ T ++ ([] : List Pole).filterMap aliasDst
            exact List.mem_append_left _ hT
          · exact Or.inl ((hmid e_o_barg.symm e_barg_oin).2 (Or.inr (Or.inl ⟨h1, hT⟩)))
        · exact Or.inl ((hmid e_o_barg.symm e_barg_oin).2 (Or.inr (Or.inr h1)))
      · exact absurd hCj (hfin j hj)
    · -- the jumps out of the region: the end of the body only
      intro x b' j hx hb' hj hnCj v hl
      rcases hblk x b' hx hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ej : j = jmp0 oif := by simpa [getJmps] using hj
        subst ej
        exact absurd (Or.inr (Or.inl rfl)) hnCj
      · have ej : j = jmp0 o0 ∨ j = jmp0 o1 := by simpa [getJmps] using hj
        rcases ej with rfl | rfl
        · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnCj
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hnCj
      · have ej : j = ⟨a0.map some, barg⟩ := by simpa [getJmps] using hj
        subst ej
        exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hnCj
      · have ej : j = ⟨a1.map some, barg⟩ := by simpa [getJmps] using hj
        subst ej
        exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hnCj
      · have ej : j = jmp0 oin := by simpa [getJmps] using hj
        subst ej
        exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hnCj
      · rcases hl with hl | hn
        · by_cases hD : v ∈ P.filterMap aliasDst
          · exact Or.inl ((cutAv_oin e_o_oin.symm).2 (Or.inr (Or.inl hD)))
          · by_cases hB : v ∈ B.filterMap aliasDst
            · refine Or.inr ?_
              show v ∈ ([] : List Nat) ++ B.filterMap aliasDst
              rw [List.nil_append]
              exact hB
            · have hnot : v ∉ blockDefs ⟨[], P ++ B, fin⟩ := by
                show v ∉ ([] : List Nat) ++ (P ++ B).filterMap aliasDst
                rw [List.nil_append, List.filterMap_append, List.mem_append]
                exact fun hh => hh.elim hD hB
              exact Or.inl ((cutAv_oin e_o_oin.symm).2 (Or.inl (Live.edge hGo hj hl hnot)))
        · exact Or.inl ((cutAv_oin e_o_oin.symm).2 (Or.inr (Or.inr hn)))
  rcases hk with e | hk
  · have hC : CutL o oif o0 o1 barg oin k := Or.inl e
    have hav := key.1 hC
    rw [e] at hav ⊢
    exact cutAv_o.1 hav
  · exact key.2 hk

/-! ## 2. The birth of a soft call (`+soft-bond`), on any graph

`softBond` (`lemmas/Run/Model/Ska/SccLoopSoft.lean` 61; the state behind is `bondS`, `lemmas/RunS/RunBorn.lean`):
three hop blocks `last ↦ hop t`, `bond ↦ hop last`, `head ↦ hop bond` in front of the block `t` of the call, the
record moved to the block of the bond with that head, and the callee's need (the sure need `gs` of the goal)
handed back as ONE entry at the new soft label.  In the view the fill of that entry is at the END of the head
block (`entSoft`), behind the request ops of the call (none at birth): `Q` below.  So the goal's sure registers
are defined at the head, nothing is read there, and what is live at the head was live at `t` and is no register of
`gs`: (LIVE-REL) from `[t]` with `gs` to `[head]` with no sure register.

`hold` is the site's part: what is live at `t` behind was live there before (the old blocks keep their view: the
record that moves has no request yet, and no soft label names it yet). -/

/-- A read at a place of a block is a read of an op of its body or of its end. -/
theorem readAt_op_or_fin {b : Blob} {i x : Nat} (h : ReadAt b i x) :
    (∃ op ∈ b.body, x ∈ aliasReads op) ∨ x ∈ finRegs b.fin := by
  rcases h with h | ⟨_, h⟩
  · cases hd : (b.body.drop i).head? with
    | none => rw [hd] at h; simp at h
    | some op =>
      rw [hd] at h
      exact Or.inl ⟨op, List.mem_of_mem_drop (List.mem_of_mem_head? (Option.mem_def.2 hd)), by simpa using h⟩
  · exact Or.inr h

/-- What is live at an empty block that hops without an argument is live at its target. -/
theorem Live.hopNil {G : BG} {k t r : Nat} (hb : G k = some ⟨[], [], Termin.hop (jmp0 t)⟩) (h : Live G k r) :
    Live G t r := by
  rcases Live.inv h hb with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj, -⟩
  · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
    · exact absurd hop (by simp)
    · have : False := by simpa [finRegs, jmpRegs, jmp0] using hx
      exact this.elim
  · have ej : j = jmp0 t := by simpa [getJmps] using hj
    subst ej
    exact hlj

/-- **(K-BIRTH)**: (LIVE-REL) of the birth of a soft call. -/
theorem LiveRel.birth {G G' : BG} {t l o h : Nat} {Q : List Pole} {gs : List Nat}
    (hl : G' l = some ⟨[], [], Termin.hop (jmp0 t)⟩)
    (ho : G' o = some ⟨[], [], Termin.hop (jmp0 l)⟩)
    (hh : G' h = some ⟨[], Q, Termin.hop (jmp0 o)⟩)
    (hQr : ∀ op ∈ Q, aliasReads op = [])
    (hQd : ∀ r ∈ gs, r ∈ Q.filterMap aliasDst)
    (hold : ∀ r, Live G' t r → Live G t r) :
    LiveRel G G' [t] gs [h] [] := by
  intro h' hh' r hr
  have e : h' = h := List.mem_singleton.1 hh'
  rw [e] at hr
  refine Or.inr ?_
  rcases Live.inv hr hh with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj, hnd⟩
  · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
    · rw [hQr op hop] at hx
      exact absurd hx (by simp)
    · have : False := by simpa [finRegs, jmpRegs, jmp0] using hx
      exact this.elim
  · have ej : j = jmp0 o := by simpa [getJmps] using hj
    subst ej
    have hng : r ∉ gs := fun hg => hnd (by
      show r ∈ ([] : List Nat) ++ Q.filterMap aliasDst
      rw [List.nil_append]
      exact hQd r hg)
    exact ⟨hng, t, List.mem_singleton.2 rfl, hold r (Live.hopNil hl (Live.hopNil ho hlj))⟩

/-! ## 2b. The birth of a soft call on the view

`liveRel_softBond`: (K-BIRTH) on the views of the state `s` before `+soft-bond` (the record `c` of the call is at
the block `call`, as `+soft-new` put it, with no request) and of a state `s'` behind it that is given by its
fields (`bondS s call c region` of `lemmas/RunS/RunBorn.lean` has them by `rfl` and `HoonMap.get_put`,
`HoonMap.get_del`; this file does not import `RunBorn.lean`, a site file).  The entries in flight `F` are below
`bo-gen`; the entry handed back is `e0`, at the new soft label `bo-gen + 3`.

What the site owes: `hinj` (two open calls share no head block: from `CallShape.head`, the head of a call hops to
the block of its bond; the record that `+soft-new` just put has the block of the call as its head, which is the
head of no older call), `hsoft` (the blocks of the bonds and the heads are below `bo-gen`), `hsofp` (a soft label
names a call below `bo-gen` other than the new one). -/

theorem flatMap_nil_of {α β : Type} {f : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = []) → l.flatMap f = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, h a List.mem_cons_self, flatMap_nil_of fun b hb => h b (List.mem_cons_of_mem _ hb)]
    first | rfl | done

/-- No request is recorded at the calls whose head is `k`: no request op at the block `k`. -/
theorem reqOps_nil_req {soft : TM SoftCall} {k : Nat}
    (h : ∀ o c, HoonMap.get soft o = some c → c.head = k → c.req = []) : reqOps soft k = [] := by
  have key : ∀ p ∈ (Formalization.Compiler.TreapMap.tap soft).filter (fun p => p.2.head == k), p.2.req = [] := by
    intro p hp
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    exact h p.1 p.2 ((Formalization.Compiler.TreapMap.mem_tap _ p.1 p.2).mp h1) (by simpa using h2)
  unfold reqOps
  rw [flatMap_nil_of (fun p hp => by simp [key p hp]), flatMap_nil_of (fun p hp => by simp [key p hp])]
  first | rfl | done

theorem filter_oneK {α : Type} (key : α → Nat) (p : α → Bool) : ∀ (l : List α),
    l.Pairwise (fun a b => key a ≠ key b) → ∀ a ∈ l, p a = true → (∀ b ∈ l, p b = true → key b = key a) →
    l.filter p = [a] := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons c rest ih =>
    intro hp a ha hpa hall
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 ha with rfl | har
    · rw [List.filter_cons_of_pos hpa]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro b hb hpb
      exact h1 b hb (hall b (List.mem_cons_of_mem _ hb) hpb).symm
    · have hc : p c = false := by
        cases hpc : p c with
        | false => rfl
        | true => exact absurd (hall c List.mem_cons_self hpc) (h1 a har)
      rw [List.filter_cons_of_neg (by rw [hc]; exact Bool.false_ne_true)]
      exact ih h2 a har hpa fun b hb hpb => hall b (List.mem_cons_of_mem _ hb) hpb

/-- Two open calls share no head block (the text of `HeadInj`, `lemmas/Total/SoftFold.lean`, which is above the
site files and not imported here). -/
def HeadInjK (sf : TM SoftCall) : Prop :=
  ∀ x e x' e', HoonMap.get sf x = some e → HoonMap.get sf x' = some e' → e.head = e'.head → x = x'

/-- The request ops at the head of a call are those of the call (`reqOps_some` of `SoftFold.lean`). -/
theorem reqOps_oneK {sf : TM SoftCall} (hinj : HeadInjK sf) {x : Nat} {e : SoftCall}
    (h : HoonMap.get sf x = some e) :
    reqOps sf e.head = (e.req.map fun q => Pole.cel q.1) ++ e.req.flatMap fun q => fillOps (flattenNeed q.2.1) := by
  have hL : ((Formalization.Compiler.TreapMap.tap sf).filter fun p => p.2.head == e.head) = [(x, e)] := by
    refine filter_oneK (fun p : Nat × SoftCall => p.1) _ _
      ((Formalization.Compiler.TreapMap.tap_pairwise sf).imp fun h => h.1) (x, e)
      ((Formalization.Compiler.TreapMap.mem_tap sf x e).2 h) (by simp) ?_
    intro b hb hpb
    obtain ⟨y, e'⟩ := b
    have hy := (Formalization.Compiler.TreapMap.mem_tap sf y e').1 hb
    exact hinj y e' x e hy h (by simpa using hpb)
  unfold reqOps
  rw [hL]
  simp

/-- Two maps of open calls with the same calls at the head `k`, but for calls without a request, have the same
request ops at `k`. -/
theorem reqOps_same {sf sf' : TM SoftCall} (hinj : HeadInjK sf) (hinj' : HeadInjK sf') {k : Nat}
    (h1 : ∀ x e, HoonMap.get sf x = some e → e.head = k → e.req = [] ∨ HoonMap.get sf' x = some e)
    (h2 : ∀ x e, HoonMap.get sf' x = some e → e.head = k → e.req = [] ∨ HoonMap.get sf x = some e) :
    reqOps sf' k = reqOps sf k := by
  classical
  by_cases hex : ∃ x e, HoonMap.get sf x = some e ∧ e.head = k ∧ e.req ≠ []
  · obtain ⟨x, e, hx, hk, hne⟩ := hex
    have hx' : HoonMap.get sf' x = some e := (h1 x e hx hk).resolve_left hne
    rw [← hk, reqOps_oneK hinj hx, reqOps_oneK hinj' hx']
  · have a : reqOps sf k = [] := reqOps_nil_req fun o c hc hk =>
      Classical.byContradiction fun hne => hex ⟨o, c, hc, hk, hne⟩
    have b : reqOps sf' k = [] := reqOps_nil_req fun o c hc hk => by
      rcases h2 o c hc hk with h | h
      · exact h
      · exact Classical.byContradiction fun hne => hex ⟨o, c, h, hk, hne⟩
    rw [a, b]

/-- **(K-BIRTH) on the view.** -/
theorem liveRel_softBond {s s' : GenSf TM} {call : Nat} {c c' : SoftCall} {e0 : LazyEnt LS}
    {F : List (LazyEnt LS)}
    (hlab : ∀ o b0, HoonMap.get s.g.blocks o = some b0 → o < s.g.bo ∧ ∀ t ∈ finTargets b0.fin, t < s.g.bo)
    (h0 : s.g.bo ≠ 0) (hcall : call < s.g.bo) (hF : FlightOK s F)
    (hc : HoonMap.get s.soft call = some c) (hreq : c.req = []) (hinj : HeadInjK s.soft)
    (hsoft : ∀ x e, HoonMap.get s.soft x = some e → x < s.g.bo ∧ e.head < s.g.bo)
    (hsofp : ∀ l p, HoonMap.get s.sofp l = some p → p.o < s.g.bo ∧ p.o ≠ call)
    (hbl : ∀ k, HoonMap.get s'.g.blocks k =
      if k = s.g.bo + 2 then some ⟨[], [], Termin.hop (jmp0 (s.g.bo + 1))⟩
      else if k = s.g.bo + 1 then some ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩
      else if k = s.g.bo then some ⟨[], [], Termin.hop (jmp0 call)⟩ else HoonMap.get s.g.blocks k)
    (hcond : s'.g.cond = s.g.cond)
    (hso : ∀ x, HoonMap.get s'.soft x =
      if x = s.g.bo + 1 then some c' else if x = call then none else HoonMap.get s.soft x)
    (hc' : c'.head = s.g.bo + 2 ∧ c'.req = [])
    (hsp : ∀ l, HoonMap.get s'.sofp l =
      if l = s.g.bo + 3 then some ⟨s.g.bo + 1, 1, 1⟩ else HoonMap.get s.sofp l)
    (he0 : e0.o = s.g.bo + 3) :
    LiveRel (viewE F s) (viewE (e0 :: F) s') [call] (flattenNeed e0.sure.ned) [s.g.bo + 2] [] := by
  classical
  have hFo : ∀ f ∈ F, f.o < s.g.bo := hF
  -- the homes of the soft labels
  have home0 : softHome s' (s.g.bo + 3) = some (s.g.bo + 2) := by
    unfold softHome
    rw [hsp, if_pos rfl]
    show (HoonMap.get s'.soft (s.g.bo + 1)).map (·.head) = _
    rw [hso, if_pos rfl]
    show some c'.head = _
    rw [hc'.1]
  have homeF : ∀ x, x < s.g.bo → softHome s' x = softHome s x := by
    intro x hx
    unfold softHome
    rw [hsp, if_neg (show ¬ x = s.g.bo + 3 by omega)]
    cases hp : HoonMap.get s.sofp x with
    | none => rfl
    | some p =>
      obtain ⟨h1, h2⟩ := hsofp x p hp
      show (HoonMap.get s'.soft p.o).map (·.head) = (HoonMap.get s.soft p.o).map (·.head)
      rw [hso, if_neg (show ¬ p.o = s.g.bo + 1 by omega), if_neg h2]
  -- the entries
  have ownEq : ∀ k, entOwnL (e0 :: F) s' k = entOwnL F s k := by
    intro k
    unfold entOwnL entOwn
    show (List.filter (fun e : LazyEnt LS => softHome s' e.o == Option.none && e.o == k) (e0 :: F)).flatMap _ =
      (List.filter (fun e : LazyEnt LS => softHome s e.o == Option.none && e.o == k) F).flatMap _
    have hneg : ¬ ((fun e : LazyEnt LS => softHome s' e.o == Option.none && e.o == k) e0) = true := by
      show ¬ (softHome s' e0.o == Option.none && e0.o == k) = true
      rw [he0, home0]
      intro h
      simp at h
    rw [List.filter_cons_of_neg (p := fun e : LazyEnt LS => softHome s' e.o == Option.none && e.o == k) hneg]
    congr 1
    exact List.filter_congr fun f hf => by simp only [homeF f.o (hFo f hf)]
  have softEq : ∀ k, k ≠ s.g.bo + 2 → entSoftL (e0 :: F) s' k = entSoftL F s k := by
    intro k hk
    unfold entSoftL entSoft
    show (List.filter (fun e : LazyEnt LS => softHome s' e.o == some k) (e0 :: F)).flatMap _ =
      (List.filter (fun e : LazyEnt LS => softHome s e.o == some k) F).flatMap _
    have hneg : ¬ ((fun e : LazyEnt LS => softHome s' e.o == some k) e0) = true := by
      show ¬ (softHome s' e0.o == some k) = true
      rw [he0, home0]
      intro h
      exact hk (Option.some.inj (beq_iff_eq.1 h)).symm
    rw [List.filter_cons_of_neg (p := fun e : LazyEnt LS => softHome s' e.o == some k) hneg]
    congr 1
    exact List.filter_congr fun f hf => by simp only [homeF f.o (hFo f hf)]
  -- the calls
  have hinj' : HeadInjK s'.soft := by
    intro x1 e1 x2 e2 h1 h2 hh
    rw [hso] at h1 h2
    by_cases a1 : x1 = s.g.bo + 1
    · by_cases a2 : x2 = s.g.bo + 1
      · rw [a1, a2]
      · rw [if_pos a1] at h1
        rw [if_neg a2] at h2
        by_cases b2 : x2 = call
        · rw [if_pos b2] at h2
          cases h2
        · rw [if_neg b2] at h2
          have hlt := (hsoft x2 e2 h2).2
          cases h1
          rw [hc'.1] at hh
          omega
    · rw [if_neg a1] at h1
      by_cases b1 : x1 = call
      · rw [if_pos b1] at h1
        cases h1
      · rw [if_neg b1] at h1
        by_cases a2 : x2 = s.g.bo + 1
        · rw [if_pos a2] at h2
          have hlt := (hsoft x1 e1 h1).2
          cases h2
          rw [hc'.1] at hh
          omega
        · rw [if_neg a2] at h2
          by_cases b2 : x2 = call
          · rw [if_pos b2] at h2
            cases h2
          · rw [if_neg b2] at h2
            exact hinj x1 e1 x2 e2 h1 h2 hh
  have reqOld : ∀ k, k < s.g.bo → reqOps s'.soft k = reqOps s.soft k := by
    intro k hk
    refine reqOps_same hinj hinj' ?_ ?_
    · intro x e hx hek
      by_cases a : x = call
      · left
        rw [a, hc] at hx
        cases hx
        exact hreq
      · right
        have hlt := (hsoft x e hx).1
        rw [hso, if_neg (show ¬ x = s.g.bo + 1 by omega), if_neg a]
        exact hx
    · intro x e hx hek
      rw [hso] at hx
      by_cases a1 : x = s.g.bo + 1
      · rw [if_pos a1] at hx
        cases hx
        exact Or.inl hc'.2
      · rw [if_neg a1] at hx
        by_cases b : x = call
        · rw [if_pos b] at hx
          cases hx
        · rw [if_neg b] at hx
          exact Or.inr hx
  have headNe : ∀ k, k = s.g.bo ∨ k = s.g.bo + 1 → ∀ o c2, HoonMap.get s'.soft o = some c2 → c2.head ≠ k := by
    intro k hk o c2 h2
    rw [hso] at h2
    by_cases a1 : o = s.g.bo + 1
    · rw [if_pos a1] at h2
      cases h2
      rw [hc'.1]
      omega
    · rw [if_neg a1] at h2
      by_cases b : o = call
      · rw [if_pos b] at h2
        cases h2
      · rw [if_neg b] at h2
        have hlt := (hsoft o c2 h2).2
        omega
  have reqH : reqOps s'.soft (s.g.bo + 2) = [] := reqOps_nil_req fun o c2 h2 hk => by
    rw [hso] at h2
    by_cases a1 : o = s.g.bo + 1
    · rw [if_pos a1] at h2
      cases h2
      exact hc'.2
    · rw [if_neg a1] at h2
      by_cases b : o = call
      · rw [if_pos b] at h2
        cases h2
      · rw [if_neg b] at h2
        have hlt := (hsoft o c2 h2).2
        exact absurd hk (by omega)
  have ownN : ∀ n, s.g.bo ≤ n → n < s.g.bo + 3 → entOwnL (e0 :: F) s' n = [] := fun n h1 h2 =>
    entOwn_nil fun e he => by
      rcases List.mem_cons.1 he with e1 | hf
      · rw [e1, he0]
        omega
      · have hlt := hFo e hf
        omega
  have softN : ∀ n, n = s.g.bo ∨ n = s.g.bo + 1 → entSoftL (e0 :: F) s' n = [] := fun n hn =>
    entSoft_nil (headNe n hn)
  -- the three new blocks in the view
  have vl : viewE (e0 :: F) s' s.g.bo = some ⟨[], [], Termin.hop (jmp0 call)⟩ := by
    rw [viewE_ne (e0 :: F) s' h0, hbl, if_neg (show ¬ s.g.bo = s.g.bo + 2 by omega),
      if_neg (show ¬ s.g.bo = s.g.bo + 1 by omega), if_pos rfl, ownN _ (Nat.le_refl _) (by omega),
      reqOps_nil (headNe _ (Or.inl rfl)), softN _ (Or.inl rfl)]
    first | rfl | done
  have vo : viewE (e0 :: F) s' (s.g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 s.g.bo)⟩ := by
    rw [viewE_ne (e0 :: F) s' (Nat.succ_ne_zero _), hbl, if_neg (show ¬ s.g.bo + 1 = s.g.bo + 2 by omega),
      if_pos rfl, ownN _ (by omega) (by omega), reqOps_nil (headNe _ (Or.inr rfl)), softN _ (Or.inr rfl)]
    first | rfl | done
  have vh : viewE (e0 :: F) s' (s.g.bo + 2) =
      some ⟨[], fillOps (entSoftL (e0 :: F) s' (s.g.bo + 2)), Termin.hop (jmp0 (s.g.bo + 1))⟩ := by
    rw [viewE_ne (e0 :: F) s' (Nat.succ_ne_zero _), hbl, if_pos rfl, ownN _ (by omega) (by omega), reqH]
    first | rfl | done
  -- the old labels: the same view
  have vold : ∀ k, k < s.g.bo → viewE (e0 :: F) s' k = viewE F s k := by
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0, viewE_zero, viewE_zero]
    · rw [viewE_ne _ _ hk0, viewE_ne _ _ hk0, hbl, if_neg (show ¬ k = s.g.bo + 2 by omega),
        if_neg (show ¬ k = s.g.bo + 1 by omega), if_neg (show ¬ k = s.g.bo by omega), ownEq k,
        softEq k (by omega), reqOld k hk, hcond]
  refine LiveRel.birth (l := s.g.bo) (o := s.g.bo + 1) vl vo vh (fun op hop => fillOps_reads hop) ?_ ?_
  · intro r hr
    rw [fillOps_dst]
    exact mem_entSoftL.2 ⟨e0, List.mem_cons_self, by rw [he0]; exact home0, hr⟩
  · intro r hr
    exact (Live.under (T := fun t => s.g.bo ≤ t) (fun k hk => vold k (Nat.lt_of_not_le hk))
      (fun t ht hg => absurd ht (Nat.not_le_of_lt (viewE_from_lt hlab hg hcall)))).1 hr

/-! ## 3. The blocks of `+mono-try-call`, on any graph

`monoTryLoop` (`lemmas/Run/Model/Ska/CompDirectM.lean` 52; Hoon `+mono-try-call`, line 7483): the noun in the
register `r` is taken apart along the need `ned` of the callee, toward the block `o` (the optimistic call); where
a cell is wanted and the noun is an atom the code goes to `fail` (the pessimistic call, which reads the whole
subject).  Per `%this`: one block `[%mov r rn] → o`.  Per cell: TWO blocks, the test `%clq r split fail` and the
split `[%hed r rh] [%tal r rt] ([%mov r rn]) → oh`, with the loops of the head (toward the loop of the tail) and of
the tail (toward `o`) between.  `TryG` is that shape on a graph; `Live.tryG`: what is live at the block handed
back is `r`, or is live at `o` and no register of `ned`, or is live at `fail`. -/

theorem erase_pair {s d x : Nat} (h : x ∈ [s, d].erase d) : x = s := by
  by_cases e : s = d
  · subst e
    rw [List.erase_cons_head] at h
    exact List.mem_singleton.1 h
  · rw [List.erase_cons, if_neg (by simpa using e), List.erase_cons_head] at h
    exact List.mem_singleton.1 h

theorem aliasReads_mov {s d x : Nat} (h : x ∈ aliasReads (Pole.mov s d)) : x = s := erase_pair h
theorem aliasReads_hed {s d x : Nat} (h : x ∈ aliasReads (Pole.hed s d)) : x = s := erase_pair h
theorem aliasReads_tal {s d x : Nat} (h : x ∈ aliasReads (Pole.tal s d)) : x = s := erase_pair h

/-- **The blocks of `+mono-try-call`** for the need `ned` read from the register `r`, toward `o`, handing back
`o'`. -/
inductive TryG (G : BG) (fail : Nat) : Need → Nat → Nat → Nat → Prop where
  | none (r o : Nat) : TryG G fail Need.none r o o
  | this {rn r o o' : Nat} : G o' = some ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩ →
      TryG G fail (Need.this rn) r o o'
  | pair {h t : Need} {r rh rt o ot oh os o' : Nat} : TryG G fail t rt o ot → TryG G fail h rh ot oh →
      G os = some ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop (jmp0 oh)⟩ →
      G o' = some ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩ → TryG G fail (Need.pair h t) r o o'
  | both {h t : Need} {rn r rh rt o ot oh os o' : Nat} : TryG G fail t rt o ot → TryG G fail h rh ot oh →
      G os = some ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop (jmp0 oh)⟩ →
      G o' = some ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩ → TryG G fail (Need.both rn h t) r o o'

/-- **(K-TRY)**: what is live at the head of the blocks of `+mono-try-call`. -/
theorem Live.tryG {G : BG} {fail : Nat} {ned : Need} {r o o' : Nat} (h : TryG G fail ned r o o') :
    ∀ {x : Nat}, Live G o' x → x = r ∨ (x ∉ flattenNeed ned ∧ Live G o x) ∨ Live G fail x := by
  induction h with
  | none r o =>
    intro x hl
    exact Or.inr (Or.inl ⟨by simp [flattenNeed], hl⟩)
  | @this rn r o o' hb =>
    intro x hl
    rcases Live.inv hl hb with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj, hnd⟩
    · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
      · have eop : op = Pole.mov r rn := by simpa using hop
        rw [eop] at hx
        exact Or.inl (aliasReads_mov hx)
      · have : False := by simpa [finRegs, jmpRegs, jmp0] using hx
        exact this.elim
    · have ej : j = jmp0 o := by simpa [getJmps] using hj
      subst ej
      refine Or.inr (Or.inl ⟨fun hx => hnd ?_, hlj⟩)
      have ex : x = rn := by simpa [flattenNeed] using hx
      simp [blockDefs, aliasDst, ex]
  | @pair hN tN r rh rt o ot oh os o' ht hh hos hcl iht ihh =>
    intro x hl
    rcases Live.inv hl hcl with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj, -⟩
    · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
      · exact absurd hop (by simp)
      · exact Or.inl (by simpa [finRegs, jmpRegs, jmp0] using hx)
    · have ej : j = jmp0 os ∨ j = jmp0 fail := by simpa [getJmps] using hj
      rcases ej with rfl | rfl
      · rcases Live.inv hlj hos with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj2, hnd⟩
        · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
          · have eop : op = Pole.hed r rh ∨ op = Pole.tal r rt := by simpa using hop
            rcases eop with rfl | rfl
            · exact Or.inl (aliasReads_hed hx)
            · exact Or.inl (aliasReads_tal hx)
          · have : False := by simpa [finRegs, jmpRegs, jmp0] using hx
            exact this.elim
        · have ej : j = jmp0 oh := by simpa [getJmps] using hj
          subst ej
          have h1 : x ≠ rh := fun e => hnd (by simp [blockDefs, aliasDst, e])
          have h2 : x ≠ rt := fun e => hnd (by simp [blockDefs, aliasDst, e])
          rcases ihh hlj2 with e | ⟨hnh, hlot⟩ | hf
          · exact absurd e h1
          · rcases iht hlot with e | ⟨hnt, hlo⟩ | hf
            · exact absurd e h2
            · refine Or.inr (Or.inl ⟨fun hx => ?_, hlo⟩)
              rcases List.mem_append.1 (by simpa [flattenNeed] using hx : x ∈ flattenNeed hN ++ flattenNeed tN)
                with hx | hx
              · exact hnh hx
              · exact hnt hx
            · exact Or.inr (Or.inr hf)
          · exact Or.inr (Or.inr hf)
      · exact Or.inr (Or.inr hlj)
  | @both hN tN rn r rh rt o ot oh os o' ht hh hos hcl iht ihh =>
    intro x hl
    rcases Live.inv hl hcl with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj, -⟩
    · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
      · exact absurd hop (by simp)
      · exact Or.inl (by simpa [finRegs, jmpRegs, jmp0] using hx)
    · have ej : j = jmp0 os ∨ j = jmp0 fail := by simpa [getJmps] using hj
      rcases ej with rfl | rfl
      · rcases Live.inv hlj hos with ⟨i, hread, -, -⟩ | ⟨j, hj, hlj2, hnd⟩
        · rcases readAt_op_or_fin hread with ⟨op, hop, hx⟩ | hx
          · have eop : op = Pole.hed r rh ∨ op = Pole.tal r rt ∨ op = Pole.mov r rn := by simpa using hop
            rcases eop with rfl | rfl | rfl
            · exact Or.inl (aliasReads_hed hx)
            · exact Or.inl (aliasReads_tal hx)
            · exact Or.inl (aliasReads_mov hx)
          · have : False := by simpa [finRegs, jmpRegs, jmp0] using hx
            exact this.elim
        · have ej : j = jmp0 oh := by simpa [getJmps] using hj
          subst ej
          have h1 : x ≠ rh := fun e => hnd (by simp [blockDefs, aliasDst, e])
          have h2 : x ≠ rt := fun e => hnd (by simp [blockDefs, aliasDst, e])
          have h3 : x ≠ rn := fun e => hnd (by simp [blockDefs, aliasDst, e])
          rcases ihh hlj2 with e | ⟨hnh, hlot⟩ | hf
          · exact absurd e h1
          · rcases iht hlot with e | ⟨hnt, hlo⟩ | hf
            · exact absurd e h2
            · refine Or.inr (Or.inl ⟨fun hx => ?_, hlo⟩)
              rcases List.mem_cons.1 (by simpa [flattenNeed] using hx :
                x ∈ rn :: (flattenNeed hN ++ flattenNeed tN)) with hx | hx
              · exact h3 hx
              · rcases List.mem_append.1 hx with hx | hx
                · exact hnh hx
                · exact hnt hx
            · exact Or.inr (Or.inr hf)
          · exact Or.inr (Or.inr hf)
      · exact Or.inr (Or.inr hlj)

/-- (LIVE-REL) of two lists of heads handed back at once (the optimistic and the pessimistic call block). -/
theorem LiveRel.heads {Ga Gb : BG} {H gs H1 H2 s' : List Nat} (h1 : LiveRel Ga Gb H gs H1 s')
    (h2 : LiveRel Ga Gb H gs H2 s') : LiveRel Ga Gb H gs (H1 ++ H2) s' := by
  intro h' hh' r hr
  rcases List.mem_append.1 hh' with hm | hm
  · exact h1 h' hm r hr
  · exact h2 h' hm r hr

/-- **(LIVE-REL) of the blocks of `+mono-try-call`**, on the graph behind: from the two call blocks (`o` the
optimistic one, `fail` the pessimistic one) with the callee's need to the block handed back with the one register
`r`.  `hfail`: no register of the callee's need is live at the pessimistic call block. -/
theorem LiveRel.tryG {G : BG} {fail : Nat} {ned : Need} {r o o' : Nat} (h : TryG G fail ned r o o')
    (hfail : ∀ x ∈ flattenNeed ned, ¬ Live G fail x) :
    LiveRel G G [o, fail] (flattenNeed ned) [o'] [r] := by
  intro h' hh' x hx
  have e : h' = o' := List.mem_singleton.1 hh'
  rw [e] at hx
  rcases Live.tryG h hx with e | ⟨hn, hl⟩ | hf
  · exact Or.inl (List.mem_singleton.2 e)
  · exact Or.inr ⟨hn, o, by simp, hl⟩
  · exact Or.inr ⟨fun hm => hfail x hm hf, fail, by simp, hf⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.Live.cut
#print axioms Formalization.SkaModel.Total.LiveRel.birth
#print axioms Formalization.SkaModel.Total.liveRel_softBond
#print axioms Formalization.SkaModel.Total.Live.tryG
#print axioms Formalization.SkaModel.Total.LiveRel.tryG
