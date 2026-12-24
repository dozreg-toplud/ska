import lemmas.RunS.RunSplitSoft
import lemmas.RunS.RunIntoSoft
import lemmas.RunS.RunFamGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The pass of (HOME): `+split` and `+into` as steps of the families

Track RN1, thirty-eighth run (2026-12-22, Fable 5.2).  The leaves `split` and `into` of the pass: `+split` (Hoon
line 6499) and `+into` (Hoon line 6410) of a need of a goal, entries at soft labels included, keep (FAM-HOME),
and both needs handed back are needs of the pass ((GOAL-FREE), (PEND-FAM)).

An entry at a block is split at its block: the ops of `+split-need` name registers of the entry's need, which
are in no family, and new registers (`FamHome.prep`).  An entry at a soft label is split at the block of the bond
of its call (`+soft-split`, Hoon line 5356): the `con` op there names registers of the entry's need, which are in
the family of the call, and new registers, which join the family as operands of the `con` (`FamHome.bond`,
`SplitN.fams`); the pieces are at new labels of the same call.

1. `MustN.fams`, `SplitN.fams`: a register of a half is a register of the need or an operand of the `con`.
2. `PieceFam`, `SplW.fam`: the walk.
3. `split_fam`: **the leaf**.
4. `IntoN.fams`, `IntW.fam`, `into_fam`: the same for `+into` (`+into-sure` at the block of an entry at a block,
   `+soft-into`, Hoon line 5372, at the block of the bond for an entry at a soft label: the `con` ops of the way
   to the axis, the pieces at new labels of the same call).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The halves of a need with no `%lax` -/

/-- A register of the need that `+must` gives is one of the need, or the register that it gives. -/
theorem MustN.fams {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) :
    ∀ z ∈ flattenNeed nh, z ∈ flattenNeed h ∨ z = hr := by
  intro z hz
  cases M with
  | both _ h1 t1 => exact Or.inl hz
  | this _ => exact Or.inl hz
  | pair p q _ hw =>
    simp only [flattenNeed, List.mem_cons] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inr hz
    · exact Or.inl hz
  | none _ hw =>
    simp only [flattenNeed, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact Or.inr hz

/-- A register of a half of `+split-need` is a register of the need or what the `con` op brings into the family
of the block it stands in (`famOp`). -/
theorem SplitN.fams {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K) :
    ∀ z ∈ flattenNeed nh ++ flattenNeed nt, z ∈ flattenNeed ned ∨ ∃ q ∈ K, z ∈ famOp q := by
  intro z hz
  cases S with
  | pair _ _ => exact Or.inl (by simp only [flattenNeed]; exact hz)
  | none => simp [flattenNeed] at hz
  | this r h t _ _ _ =>
    refine Or.inr ⟨_, List.mem_singleton.2 rfl, ?_⟩
    simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp [famOp, Opt.aliasDst]
  | both r h t hr tr nh nt M1 M2 =>
    rcases List.mem_append.1 hz with hz | hz
    · rcases M1.fams z hz with h1 | rfl
      · exact Or.inl (by simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl h1))
      · exact Or.inr ⟨_, List.mem_singleton.2 rfl, by simp [famOp, Opt.aliasDst]⟩
    · rcases M2.fams z hz with h1 | rfl
      · exact Or.inl (by simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr h1))
      · exact Or.inr ⟨_, List.mem_singleton.2 rfl, by simp [famOp, Opt.aliasDst]⟩

/-! ## 2. The walk -/

/-- **What a walk leaves of a piece** (a block or a label with its sure need): at a block, its registers are in
no family; at a soft label, they are in the family of the call that the label names. -/
def PieceFam (s : GenSf TM) (b : Nat × Sure LS) : Prop :=
  (HoonMap.get s.sofp b.1 = none ∧ ∀ x ∈ flattenNeed b.2.ned, NoFam s x) ∨
  ∃ q c, HoonMap.get s.sofp b.1 = some q ∧ HoonMap.get s.soft q.o = some c ∧
    ∀ x ∈ flattenNeed b.2.ned, Fam s q.o c x

/-- A piece across a step that keeps the calls and its label, by the frame of the families. -/
theorem PieceFam.frame {s1 s' : GenSf TM} {b : Nat × Sure LS} (h : PieceFam s1 b) (hF : FamFr s1 s')
    (hso : s'.soft = s1.soft) (hsp : HoonMap.get s'.sofp b.1 = HoonMap.get s1.sofp b.1)
    (hlt : ∀ x ∈ flattenNeed b.2.ned, x < s1.g.re) : PieceFam s' b := by
  rcases h with ⟨h1, h2⟩ | ⟨q, c, h1, h2, h3⟩
  · exact Or.inl ⟨by rw [hsp]; exact h1, fun x hx => hF.noFam (h2 x hx) (hlt x hx)⟩
  · refine Or.inr ⟨q, c, by rw [hsp]; exact h1, by rw [hso]; exact h2, fun x hx => ?_⟩
    obtain ⟨c', hc', hf⟩ := hF.grow q.o c x h2 (h3 x hx)
    rw [hso, h2] at hc'
    cases hc'
    exact hf

set_option maxHeartbeats 3200000 in
/-- **(FAM-HOME) across a walk of `+split`**: from (FAM-HOME), the registers of the steps at blocks in no family
and those of the steps at soft labels in the family of the call of the label.  Behind the walk: (FAM-HOME), the
frame of the families, the same calls, the labels below `bo-gen` that are no label of a step (or are no soft
label) as they were, and every piece at a block with registers in no family or at a soft label of a call with
its registers in the family of that call. -/
theorem SplW.fam : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s → FamHome s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none →
      (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c t.o) ∧ ∀ x ∈ t.regs, NoFam s x) →
    (∀ t ∈ T, ∀ p, HoonMap.get s.sofp t.o = some p → noLax t.sur.ned = true ∧
      ∃ c, HoonMap.get s.soft p.o = some c ∧ ∀ x ∈ t.regs, Fam s p.o c x) →
    FamHome s' ∧ FamFr s s' ∧ s'.soft = s.soft ∧ s.g.re ≤ s'.g.re ∧
    (∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ ∀ t ∈ T, l ≠ t.o) →
      HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    ∀ t ∈ T, ∀ b ∈ t.hs ++ t.ts, PieceFam s' b
  | [], s, s', M, hok, hH, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨hH, FamFr.refl _, rfl, Nat.le_refl _, fun _ _ _ => rfl, fun t ht => (by cases ht)⟩
  | t :: T, s, s', M, hok, hH, hnd, hlt, hnc, hT, hlabs, hB, hL => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc2 : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hlabs' : (t.o :: T.map (·.o)).Nodup := hlabs
    obtain ⟨hl1, hl2⟩ := List.nodup_cons.1 hlabs'
    have hTo : ∀ t' ∈ T, t'.o ≠ t.o := fun t' ht' e =>
      hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩)
    have key : ∀ (s1 : GenSf TM), SplW s1 s' T → StOK s1 → FamHome s1 → FamFr s s1 → s1.g.cond = s.g.cond →
        s.g.bo ≤ s1.g.bo → s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ l ≠ t.o) →
          HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ x, x < s.g.re → NoFam s x → NoFam s1 x) →
        (∀ b ∈ t.hs ++ t.ts, b.1 < s1.g.bo ∧ (HoonMap.get s1.sofp b.1 = none ∨ ∀ t' ∈ T, b.1 ≠ t'.o) ∧
          (∀ x ∈ flattenNeed b.2.ned, x < s1.g.re) ∧ PieceFam s1 b) →
        FamHome s' ∧ FamFr s s' ∧ s'.soft = s.soft ∧ s.g.re ≤ s'.g.re ∧
        (∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ ∀ t' ∈ t :: T, l ≠ t'.o) →
          HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
        ∀ t' ∈ t :: T, ∀ b ∈ t'.hs ++ t'.ts, PieceFam s' b := by
      intro s1 rest hok1 hH1 f1 hc1 hb1 hr1 hso1 hsp hNF hP
      have hspT : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o := fun t' ht' =>
        hsp t'.o (hT t' (List.mem_cons_of_mem _ ht')) (Or.inr (hTo t' ht'))
      obtain ⟨hH', f', hso', hr', hsp', hP'⟩ := SplW.fam T rest hok1 hH1 nd2
        (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hn => by
          rw [hspT t' ht'] at hn
          obtain ⟨a, b⟩ := hB t' (List.mem_cons_of_mem _ ht') hn
          exact ⟨fun o' c hc => a o' c (by rw [← hso1]; exact hc),
            fun x hx => hNF x (hlt2 x (List.mem_flatMap.2 ⟨t', ht', hx⟩)) (b x hx)⟩)
        (fun t' ht' p hp => by
          rw [hspT t' ht'] at hp
          obtain ⟨a, c, hc, hF⟩ := hL t' (List.mem_cons_of_mem _ ht') p hp
          refine ⟨a, c, by rw [hso1]; exact hc, fun x hx => ?_⟩
          obtain ⟨c', hc', hf⟩ := f1.grow p.o c x hc (hF x hx)
          rw [hso1, hc] at hc'
          cases hc'
          exact hf)
      refine ⟨hH', f1.trans f' hr1, by rw [hso', hso1], Nat.le_trans hr1 hr', fun l hl hd => ?_,
        fun t' ht' b hb => ?_⟩
      · have e1 : HoonMap.get s1.sofp l = HoonMap.get s.sofp l :=
          hsp l hl (hd.imp id (fun h => h t (List.mem_cons.2 (Or.inl rfl))))
        rw [← e1]
        exact hsp' l (Nat.lt_of_lt_of_le hl hb1) (hd.imp (fun h => by rw [e1]; exact h)
          (fun h t' ht' => h t' (List.mem_cons_of_mem _ ht')))
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · obtain ⟨a, b', c, d⟩ := hP b hb
          exact d.frame f' hso' (hsp' b.1 a b') c
        · exact hP' t' ht' b hb
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      obtain ⟨hHB, hNF0⟩ := hB (⟨o, sur, hs, ts⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) hn
      have hts : HoonMap.get s.soft o = none := by
        cases hq : HoonMap.get s.soft o with
        | none => rfl
        | some c => exact absurd (Or.inl rfl) (hHB o c hq)
      have hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o :=
        fun o' c hc => ⟨fun e => hHB o' c hc (Or.inr (Or.inl e.symm)),
          fun e => hHB o' c hc (Or.inr (Or.inr (Or.inr e.symm)))⟩
      obtain ⟨hok1, hcd, hbo, hre, hrg, _⟩ := split_step_nodef hok step nd1 hlt1 hnc1 hts hpo
      obtain ⟨_, hn0⟩ := splitSure_some step
      obtain ⟨K, S, P0, _, hregn, hKr⟩ := splitNeed_specL hn0 hok.nodrop nd1 hlt1
      have P : Prep (at1 o K) s.g gb := P0
      have hcK : ∀ x, ∀ p ∈ at1 o K x, p ∈ K := fun x p hp => by
        unfold at1 at hp
        by_cases hx : x = o
        · rw [if_pos hx] at hp; exact hp
        · rw [if_neg hx] at hp; cases hp
      have hunp := unpM_prep P (fun x p hp y hy => by
        rcases S.kregs p (hcK x p hp) y hy with h | h
        · exact hnc1 y h
        · exact cond_none_of_ge hok h)
      have hKb : ∀ o' c, HoonMap.get s.soft o' = some c → at1 o K o' = [] := fun o' c hc => by
        unfold at1
        rw [if_neg (fun e => by rw [e, hts] at hc; cases hc)]
      obtain ⟨hH1, f1⟩ := hH.prep (sb := ⟨gb, s.soft, s.sofp⟩) hok rfl hcd (K := at1 o K) hunp
        (fun y p hp x hx => by
          rcases S.kregs p (hcK y p hp) x hx with h | h
          · exact hNF0 x h
          · exact NoFam.of_ge hok h)
        hKb
      have k1 : FamKeep s ⟨gb, s.soft, s.sofp⟩ := FamKeep.same rfl (fun o' c hc => by
        show HoonMap.get (unpM gb) o' = _
        rw [hunp o', hKb o' c hc]
        cases HoonMap.get (unpM s.g) o' <;> rfl)
      have hsub : ∀ b ∈ hs ++ ts, b.1 = o ∧
          ∀ x ∈ flattenNeed b.2.ned, x ∈ flattenNeed sh.ned ++ flattenNeed st.ned := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · rcases hh with rfl | ⟨_, rfl⟩
          · rw [List.mem_singleton.1 hb]; exact ⟨rfl, fun x hx => List.mem_append_left _ hx⟩
          · cases hb
        · rcases ht with rfl | ⟨_, rfl⟩
          · rw [List.mem_singleton.1 hb]; exact ⟨rfl, fun x hx => List.mem_append_right _ hx⟩
          · cases hb
      refine key ⟨gb, s.soft, s.sofp⟩ rest hok1 hH1 f1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun x _ hx => k1.noFam hx) (fun b hb => ?_)
      obtain ⟨e1, e2⟩ := hsub b hb
      have hlo : o < s.g.bo := hT (⟨o, sur, hs, ts⟩ : Wst) (List.mem_cons.2 (Or.inl rfl))
      have hno : HoonMap.get s.sofp b.1 = none := by rw [e1]; exact hn
      refine ⟨by rw [e1]; show o < gb.bo; rw [hbo]; exact hlo, Or.inl hno, fun x hx => hregn x (e2 x hx),
        Or.inl ⟨hno, fun x hx => ?_⟩⟩
      rcases hrg x (e2 x hx) with h | h
      · exact k1.noFam (hNF0 x h)
      · exact k1.noFam (NoFam.of_ge hok h)
    | @lab _ s1 _ e bh bt _ hl step rest =>
      obtain ⟨p0, hp0⟩ := isSome_get hl
      obtain ⟨hnl, c, hc, hF⟩ :=
        hL (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) p0 hp0
      obtain ⟨p, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, hprep, _, hregs, hK, _, _, _⟩ :=
        haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
        softSplit_gate step hok.nodrop hnl nd1 hlt1
      have hpe : p = p0 := by rw [hp0] at hg; exact (Option.some.inj hg).symm
      subst hpe
      obtain ⟨hok1, hsoft, hgg, hle, _, hkeep, _, hents, _⟩ := softSplit_ok hok hg hprep hK S.pure e3 e4
        (descend_sub (p.node, p.pre) 0) (descend_sub (p.node, p.pre) 1)
        (descend_apart (p.node, p.pre) (Sub.refl _) (Sub.refl _))
      have hcond : s1.g.cond = s.g.cond := by
        rw [hgg]; show g1.cond = _; rw [hprep.rest]
      have hre : s1.g.re = g1.re := by rw [hgg]
      have hunp1 : unpM s1.g = unpM g1 := by rw [hgg]; rfl
      have hsh : ∀ b ∈ bh, b.sure = sh := by
        intro b hb
        rcases (mkPiece_st e3).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩
        · rw [ea] at hb; cases hb
        · rw [ea] at hb; rw [List.mem_singleton.1 hb]
      have hst : ∀ b ∈ bt, b.sure = st := by
        intro b hb
        rcases (mkPiece_st e4).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩
        · rw [ea] at hb; cases hb
        · rw [ea] at hb; rw [List.mem_singleton.1 hb]
      have hu := unpM_prep hprep (fun z q hq y hy => by
          by_cases hz : z = p.o
          · rw [if_pos hz] at hq
            rcases S.opRegs q hq y hy with h1 | h1
            · exact hnc1 y h1
            · rcases (hregs y h1).2 with h2 | h2
              · exact hnc1 y h2
              · exact cond_none_of_ge hok h2
          · rw [if_neg hz] at hq; cases hq)
      obtain ⟨hH1, f1, kb⟩ := hH.bond (sb := s1) hok hsoft hc (K := K)
        (fun y hy => by
          rw [hunp1, hu y]
          cases HoonMap.get (unpM s.g) y with
          | none => rfl
          | some b => simp only [Option.map_some, if_neg hy, List.nil_append])
        (by rw [hunp1, hu p.o, if_pos rfl])
        (fun q hq x hx => by
          rcases S.opRegs q hq x hx with h1 | h1
          · exact Or.inr (hF x h1)
          · rcases (hregs x h1).2 with h2 | h2
            · exact Or.inr (hF x h2)
            · exact Or.inl (NoFam.of_ge hok h2))
        (fun q hq x hx => by
          have hreg : x ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ x := by
            rcases S.opRegs q hq x (famOp_sub hx) with h1 | h1
            · exact Or.inl h1
            · exact (hregs x h1).2
          rcases hreg with h1 | h1
          · exact Or.inl (hF x h1)
          · refine Or.inr ⟨h1, by rw [hcond]; exact cond_none_of_ge hok h1, fun k d hk => ?_⟩
            rw [hcond] at hk
            have := (hok.cond k d hk).2
            omega)
        (fun k d hk => Or.inl (by rw [← hcond]; exact hk))
        (fun r _ => by rw [hcond])
      obtain ⟨b0, hb0⟩ : ∃ b0, HoonMap.get (unpM s.g) p.o = some b0 := by
        obtain ⟨bb, hbb, _⟩ := (hok.dom.shape p.o c hc).bond
        exact ⟨renBlob (unproxy s.g.cond) bb, by rw [get_unpM, hbb] <;> rfl⟩
      have hblk1 : HoonMap.get (unpM s1.g) p.o = some ⟨b0.par, K ++ b0.body, b0.fin⟩ := by
        rw [hunp1, hu p.o, hb0, if_pos rfl] <;> rfl
      refine key s1 rest hok1 hH1 f1 hcond hle (by rw [hre]; exact hprep.re_le) hsoft
        (fun l hl' hd => hkeep l hl' (by
          rcases hd with h | h
          · intro e'; rw [e', hg] at h; cases h
          · exact h))
        (fun x hx hn o' c' hc' hf => by
          rcases kb o' c' x hc' hf with ⟨c0, hc0, hf0⟩ | ⟨_, h2, _⟩
          · exact hn o' c0 hc0 hf0
          · omega)
        (fun b hb => ?_)
      have hb' : b ∈ (bh ++ bt).map (fun e => (e.o, e.sure)) := by
        rw [List.map_append]; exact hb
      obtain ⟨b1, hb1m, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨h1, h2, _, q, hq, hqo⟩ := hents b1 hb1m
      have hsur : ∀ x ∈ flattenNeed b1.sure.ned, x ∈ flattenNeed sh.ned ++ flattenNeed st.ned := fun x hx => by
        rcases List.mem_append.1 hb1m with hm | hm
        · rw [hsh b1 hm] at hx; exact List.mem_append_left _ hx
        · rw [hst b1 hm] at hx; exact List.mem_append_right _ hx
      refine ⟨h2, Or.inr (fun t' ht' e' => ?_), fun x hx => by rw [hre]; exact (hregs x (hsur x hx)).1,
        Or.inr ⟨q, c, hq, by rw [hqo, hsoft]; exact hc, fun x hx => ?_⟩⟩
      · have := hT t' (List.mem_cons_of_mem _ ht')
        have e'' : b1.o = t'.o := e'
        omega
      · rw [hqo]
        rcases S.fams x (hsur x hx) with h3 | ⟨q', hq', hx'⟩
        · obtain ⟨c', hc', hf⟩ := f1.grow p.o c x hc (hF x h3)
          rw [hsoft, hc] at hc'
          cases hc'
          exact hf
        · exact Or.inr (Or.inr ⟨_, hblk1, List.mem_flatMap.2 ⟨q', List.mem_append_left _ hq', hx'⟩⟩)

/-! ## 3. The leaf -/

set_option maxHeartbeats 3200000 in
/-- **`+split` as a step of the families** (Hoon line 6499; the leaf `split` of the pass of (HOME)): from the
need of a goal of the pass, (FAM-HOME) behind, both halves needs of the pass, and the frame of the families. -/
theorem split_fam {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) (hF : FamG s nex.laz) :
    FamG s' hed ∧ FamG s' tel ∧ FamFr s s' := by
  obtain ⟨hH, hGF, hPF⟩ := hF
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := splitLS_splW h hok
  clear h
  have Nf := G.needFam hok hkeys
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTq : ∀ t ∈ T, (⟨t.o, t.sur, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := fun t ht => by
    obtain ⟨e, he, h1, h2⟩ := hTk t ht
    rw [← h1, ← h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs =
      lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hlabsT : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map
      (·.o)).Nodup := by
    have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  -- the hop block
  obtain ⟨h0, f0, kp0⟩ := hH.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [], Termin.hop nex.th⟩ (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, G.th_args] at hx)
  -- the walk
  obtain ⟨hH', f', hso', hr', hsp', hP'⟩ := SplW.fam
    ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1 h0
    (by rw [hTr]; exact G.nodup)
    (fun x hx => G.regs x (by rw [← hTr]; exact hx))
    (fun x hx => G.ncond x (by rw [← hTr]; exact hx))
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hTlt t ht))
    hlabsT
    (fun t ht hn => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _)),
          fun x hx => kp0.noFam (hGF x (Or.inl hx))⟩
      · obtain ⟨e, he, e1, e2⟩ := hTk t ht
        have hn' : HoonMap.get s.sofp e.o = none := by rw [e1]; exact hn
        obtain ⟨_, a2, a3⟩ := Nf.ent e he
        refine ⟨fun o' c hc hh => ?_,
          fun x hx => kp0.noFam (hGF x (Or.inr ⟨e, he, hn', by rw [e2]; exact hx⟩))⟩
        have hc' : HoonMap.get s.soft o' = some c := hc
        rw [← e1] at hh
        rcases hh with e' | e' | ⟨hk, body, ha⟩ | e'
        · rw [← e', a3] at hc'; cases hc'
        · exact (a2 o' c hc').2.1 e'
        · exact (a2 o' c hc').2.2 e.o body hk ha rfl
        · exact (a2 o' c hc').1 e')
    (fun t ht p hp => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
        rw [hbo_no] at hp'; cases hp'
      · obtain ⟨e, he, e1, e2⟩ := hTk t ht
        have hp' : HoonMap.get s.sofp e.o = some p := by rw [e1]; exact hp
        obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp e.o p hp')
        refine ⟨(hSP _ (hTq t ht) p hp c0 hc0).1, c0, hc0, fun x hx => ?_⟩
        obtain ⟨c1, hc1, hf1⟩ := hPF e he p hp' x (by rw [e2]; exact hx)
        rw [hc0] at hc1; cases hc1
        obtain ⟨c2, hc2, hf2⟩ := f0.grow p.o c0 x hc0 hf1
        have hc2' : HoonMap.get s.soft p.o = some c2 := hc2
        rw [hc0] at hc2'; cases hc2'
        exact hf2)
  have hfr : FamFr s s' := f0.trans f' (Nat.le_refl _)
  have hsp0 : HoonMap.get s'.sofp s.g.bo = none := by
    rw [hsp' s.g.bo (Nat.lt_succ_self _) (Or.inl hbo_no)]; exact hbo_no
  have hfirst : ∀ x, x ∈ flattenNeed hed.sure.ned ∨ x ∈ flattenNeed tel.sure.ned → NoFam s' x := by
    intro x hx
    rcases hx with hx | hx
    · rcases hP' _ (List.mem_cons.2 (Or.inl rfl)) (s.g.bo, hed.sure) (by simp) with ⟨_, h2⟩ | ⟨q, c, hq, _⟩
      · exact h2 x hx
      · have hq' : HoonMap.get s'.sofp s.g.bo = some q := hq
        rw [hsp0] at hq'; cases hq'
    · rcases hP' _ (List.mem_cons.2 (Or.inl rfl)) (s.g.bo, tel.sure) (by simp) with ⟨_, h2⟩ | ⟨q, c, hq, _⟩
      · exact h2 x hx
      · have hq' : HoonMap.get s'.sofp s.g.bo = some q := hq
        rw [hsp0] at hq'; cases hq'
  have hent : ∀ (L : Lazy LS), entKeys L.ents = T.flatMap Wst.hs ∨ entKeys L.ents = T.flatMap Wst.ts →
      ∀ e ∈ L.ents, PieceFam s' (e.o, e.sure) := by
    intro L hL e he
    have hm : (e.o, e.sure) ∈ entKeys L.ents := List.mem_map.2 ⟨e, he, rfl⟩
    rcases hL with hL | hL
    · rw [hL] at hm
      obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hm
      exact hP' t (List.mem_cons_of_mem _ ht) _ (List.mem_append_left _ hb)
    · rw [hL] at hm
      obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hm
      exact hP' t (List.mem_cons_of_mem _ ht) _ (List.mem_append_right _ hb)
  have hfam : ∀ (L : Lazy LS), (∀ x ∈ flattenNeed L.sure.ned, NoFam s' x) →
      (∀ e ∈ L.ents, PieceFam s' (e.o, e.sure)) → FamG s' L := by
    intro L h1 h2
    refine ⟨hH', fun x hx => ?_, fun e he p hp r hr => ?_⟩
    · rcases hx with hx | ⟨e, he, hn, hx⟩
      · exact h1 x hx
      · rcases h2 e he with ⟨_, h3⟩ | ⟨q, c, hq, _⟩
        · exact h3 x hx
        · have hq' : HoonMap.get s'.sofp e.o = some q := hq
          rw [hn] at hq'; cases hq'
    · rcases h2 e he with ⟨h3, _⟩ | ⟨q, c, hq, hc, h3⟩
      · have h3' : HoonMap.get s'.sofp e.o = none := h3
        rw [hp] at h3'; cases h3'
      · have hq' : HoonMap.get s'.sofp e.o = some q := hq
        rw [hp] at hq'; cases hq'
        exact ⟨c, hc, h3 r hr⟩
  exact ⟨hfam hed (fun x hx => hfirst x (Or.inl hx)) (hent hed (Or.inl k2)),
    hfam tel (fun x hx => hfirst x (Or.inr hx)) (hent tel (Or.inr k3)), hfr⟩

/-! ## 4. `+into` -/

/-- A register of the need of the new part or of a sibling of the way of `+into-need` is a register of the need
or what a `con` op of the way brings into the family of the block it stands in. -/
theorem IntoN.fams : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K →
    (∀ z ∈ flattenNeed nd, z ∈ flattenNeed ned ∨ ∃ q ∈ K, z ∈ famOp q) ∧
    ∀ y ∈ sibs, ∀ z ∈ flattenNeed y.2, z ∈ flattenNeed ned ∨ ∃ q ∈ K, z ∈ famOp q := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => exact ⟨fun z hz => Or.inl hz, fun y hy => (by cases hy)⟩
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    obtain ⟨i1, i2⟩ := ih
    have up : ∀ z, z ∈ flattenNeed (if h then nh else nt) ∨ z ∈ flattenNeed (if h then nt else nh) →
        z ∈ flattenNeed ned ∨ ∃ q ∈ K ++ K0, z ∈ famOp q := by
      intro z hz
      have hz' : z ∈ flattenNeed nh ++ flattenNeed nt := by
        cases h
        · rcases hz with hz | hz
          · exact List.mem_append_right _ hz
          · exact List.mem_append_left _ hz
        · rcases hz with hz | hz
          · exact List.mem_append_left _ hz
          · exact List.mem_append_right _ hz
      rcases S.fams z hz' with h3 | ⟨q, hq, h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨q, List.mem_append_right _ hq, h3⟩
    have lift : ∀ z, (z ∈ flattenNeed (if h then nh else nt) ∨ ∃ q ∈ K, z ∈ famOp q) →
        z ∈ flattenNeed ned ∨ ∃ q ∈ K ++ K0, z ∈ famOp q := by
      intro z hz
      rcases hz with hz | ⟨q, hq, h3⟩
      · exact up z (Or.inl hz)
      · exact Or.inr ⟨q, List.mem_append_left _ hq, h3⟩
    refine ⟨fun z hz => lift z (i1 z hz), fun y hy z hz => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact up z (Or.inr hz)
    · exact lift z (i2 y hy z hz)

set_option maxHeartbeats 3200000 in
/-- **(FAM-HOME) across a walk of `+into`**: from (FAM-HOME), the registers of the steps at blocks in no family
and those of the steps at soft labels in the family of the call of the label.  Behind the walk: (FAM-HOME), the
frame of the families, the same calls, the labels below `bo-gen` that are no label of a step (or are no soft
label) as they were, and every piece at a block with registers in no family or at a soft label of a call with
its registers in the family of that call. -/
theorem IntW.fam {axe : Nat} : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s → FamHome s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none →
      (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c t.o) ∧ ∀ x ∈ t.regs, NoFam s x) →
    (∀ t ∈ T, ∀ p, HoonMap.get s.sofp t.o = some p → noLax t.sur.ned = true ∧
      ∃ c, HoonMap.get s.soft p.o = some c ∧ ∀ x ∈ t.regs, Fam s p.o c x) →
    FamHome s' ∧ FamFr s s' ∧ s'.soft = s.soft ∧ s.g.re ≤ s'.g.re ∧
    (∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ ∀ t ∈ T, l ≠ t.o) →
      HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    ∀ t ∈ T, ∀ b ∈ t.hs ++ t.ts, PieceFam s' b
  | [], s, s', M, hok, hH, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨hH, FamFr.refl _, rfl, Nat.le_refl _, fun _ _ _ => rfl, fun t ht => (by cases ht)⟩
  | t :: T, s, s', M, hok, hH, hnd, hlt, hnc, hT, hlabs, hB, hL => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc2 : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hlabs' : (t.o :: T.map (·.o)).Nodup := hlabs
    obtain ⟨hl1, hl2⟩ := List.nodup_cons.1 hlabs'
    have hTo : ∀ t' ∈ T, t'.o ≠ t.o := fun t' ht' e =>
      hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩)
    have key : ∀ (s1 : GenSf TM), IntW axe s1 s' T → StOK s1 → FamHome s1 → FamFr s s1 → s1.g.cond = s.g.cond →
        s.g.bo ≤ s1.g.bo → s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ l ≠ t.o) →
          HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ x, x < s.g.re → NoFam s x → NoFam s1 x) →
        (∀ b ∈ t.hs ++ t.ts, b.1 < s1.g.bo ∧ (HoonMap.get s1.sofp b.1 = none ∨ ∀ t' ∈ T, b.1 ≠ t'.o) ∧
          (∀ x ∈ flattenNeed b.2.ned, x < s1.g.re) ∧ PieceFam s1 b) →
        FamHome s' ∧ FamFr s s' ∧ s'.soft = s.soft ∧ s.g.re ≤ s'.g.re ∧
        (∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ ∀ t' ∈ t :: T, l ≠ t'.o) →
          HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
        ∀ t' ∈ t :: T, ∀ b ∈ t'.hs ++ t'.ts, PieceFam s' b := by
      intro s1 rest hok1 hH1 f1 hc1 hb1 hr1 hso1 hsp hNF hP
      have hspT : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o := fun t' ht' =>
        hsp t'.o (hT t' (List.mem_cons_of_mem _ ht')) (Or.inr (hTo t' ht'))
      obtain ⟨hH', f', hso', hr', hsp', hP'⟩ := IntW.fam T rest hok1 hH1 nd2
        (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hn => by
          rw [hspT t' ht'] at hn
          obtain ⟨a, b⟩ := hB t' (List.mem_cons_of_mem _ ht') hn
          exact ⟨fun o' c hc => a o' c (by rw [← hso1]; exact hc),
            fun x hx => hNF x (hlt2 x (List.mem_flatMap.2 ⟨t', ht', hx⟩)) (b x hx)⟩)
        (fun t' ht' p hp => by
          rw [hspT t' ht'] at hp
          obtain ⟨a, c, hc, hF⟩ := hL t' (List.mem_cons_of_mem _ ht') p hp
          refine ⟨a, c, by rw [hso1]; exact hc, fun x hx => ?_⟩
          obtain ⟨c', hc', hf⟩ := f1.grow p.o c x hc (hF x hx)
          rw [hso1, hc] at hc'
          cases hc'
          exact hf)
      refine ⟨hH', f1.trans f' hr1, by rw [hso', hso1], Nat.le_trans hr1 hr', fun l hl hd => ?_,
        fun t' ht' b hb => ?_⟩
      · have e1 : HoonMap.get s1.sofp l = HoonMap.get s.sofp l :=
          hsp l hl (hd.imp id (fun h => h t (List.mem_cons.2 (Or.inl rfl))))
        rw [← e1]
        exact hsp' l (Nat.lt_of_lt_of_le hl hb1) (hd.imp (fun h => by rw [e1]; exact h)
          (fun h t' ht' => h t' (List.mem_cons_of_mem _ ht')))
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · obtain ⟨a, b', c, d⟩ := hP b hb
          exact d.frame f' hso' (hsp' b.1 a b') c
        · exact hP' t' ht' b hb
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      obtain ⟨hHB, hNF0⟩ := hB (⟨o, sur, hs, ts⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) hn
      have hts : HoonMap.get s.soft o = none := by
        cases hq : HoonMap.get s.soft o with
        | none => rfl
        | some c => exact absurd (Or.inl rfl) (hHB o c hq)
      have hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o :=
        fun o' c hc => ⟨fun e => hHB o' c hc (Or.inr (Or.inl e.symm)),
          fun e => hHB o' c hc (Or.inr (Or.inr (Or.inr e.symm)))⟩
      obtain ⟨hok1, hcd, hbo, hre, hrg, _⟩ := into_step_nodef hok step nd1 hlt1 hnc1 hts hpo
      obtain ⟨lr, _, _, hn0⟩ := intoSure_some step
      obtain ⟨_, sibs, C, Mu, I, _, P0⟩ := intoNeed_specL hn0 hok.nodrop nd1 hlt1
      obtain ⟨_, _, _, hKf, _⟩ := I.facts nd1 hlt1
      have P : Prep (at1 o (C ++ Mu)) s.g gb := P0
      have hcK : ∀ x, ∀ p ∈ at1 o (C ++ Mu) x, p ∈ C ++ Mu := fun x p hp => by
        unfold at1 at hp
        by_cases hx : x = o
        · rw [if_pos hx] at hp; exact hp
        · rw [if_neg hx] at hp; cases hp
      have hunp := unpM_prep P (fun x p hp y hy => by
        rcases ((hKf p (hcK x p hp)).2 y hy).2 with h | h
        · exact hnc1 y h
        · exact cond_none_of_ge hok h)
      have hKb : ∀ o' c, HoonMap.get s.soft o' = some c → at1 o (C ++ Mu) o' = [] := fun o' c hc => by
        unfold at1
        rw [if_neg (fun e => by rw [e, hts] at hc; cases hc)]
      obtain ⟨hH1, f1⟩ := hH.prep (sb := ⟨gb, s.soft, s.sofp⟩) hok rfl hcd (K := at1 o (C ++ Mu)) hunp
        (fun y p hp x hx => by
          rcases ((hKf p (hcK y p hp)).2 x hx).2 with h | h
          · exact hNF0 x h
          · exact NoFam.of_ge hok h)
        hKb
      have k1 : FamKeep s ⟨gb, s.soft, s.sofp⟩ := FamKeep.same rfl (fun o' c hc => by
        show HoonMap.get (unpM gb) o' = _
        rw [hunp o', hKb o' c hc]
        cases HoonMap.get (unpM s.g) o' <;> rfl)
      have hsub : ∀ b ∈ hs ++ ts, b.1 = o ∧
          ∀ x ∈ flattenNeed b.2.ned, x ∈ flattenNeed sh.ned ++ flattenNeed st.ned := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · rcases hh with rfl | ⟨_, rfl⟩
          · rw [List.mem_singleton.1 hb]; exact ⟨rfl, fun x hx => List.mem_append_left _ hx⟩
          · cases hb
        · rcases ht with rfl | ⟨_, rfl⟩
          · rw [List.mem_singleton.1 hb]; exact ⟨rfl, fun x hx => List.mem_append_right _ hx⟩
          · cases hb
      refine key ⟨gb, s.soft, s.sofp⟩ rest hok1 hH1 f1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun x _ hx => k1.noFam hx) (fun b hb => ?_)
      obtain ⟨e1, e2⟩ := hsub b hb
      have hlo : o < s.g.bo := hT (⟨o, sur, hs, ts⟩ : Wst) (List.mem_cons.2 (Or.inl rfl))
      have hno : HoonMap.get s.sofp b.1 = none := by rw [e1]; exact hn
      refine ⟨by rw [e1]; show o < gb.bo; rw [hbo]; exact hlo, Or.inl hno, fun x hx => (hrg x (e2 x hx)).1,
        Or.inl ⟨hno, fun x hx => ?_⟩⟩
      rcases (hrg x (e2 x hx)).2 with h | h
      · exact k1.noFam (hNF0 x h)
      · exact k1.noFam (NoFam.of_ge hok h)
    | @lab _ s1 _ e bh bt _ hl step rest =>
      obtain ⟨p0, hp0⟩ := isSome_get hl
      obtain ⟨hnl, c, hc, hF⟩ :=
        hL (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) p0 hp0
      obtain ⟨p, g1, K, Lf, hg, _, hprep, hmk, hPl, hperm, hK, hLf, _, _, _, nd, sibs, I, hLn⟩ :=
        haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
        softInto_gate step hok hnl nd1 hlt1
      have hpe : p = p0 := by rw [hp0] at hg; exact (Option.some.inj hg).symm
      subst hpe
      obtain ⟨hok1, hsoft, hgg, hle, _, hkeep, _, hents, _, hsure⟩ :=
        mk_ok hok hg hprep (fun q hq x hx => (hK q hq x hx).1) I.pure hmk hPl hperm
      obtain ⟨IF1, IF2⟩ := I.fams
      have hcond : s1.g.cond = s.g.cond := by
        rw [hgg]; show g1.cond = _; rw [hprep.rest]
      have hre : s1.g.re = g1.re := by rw [hgg]
      have hunp1 : unpM s1.g = unpM g1 := by rw [hgg]; rfl
      have hu := unpM_prep hprep (fun z q hq y hy => by
          by_cases hz : z = p.o
          · rw [if_pos hz] at hq
            rcases (hK q hq y hy).2 with h2 | h2
            · exact hnc1 y h2
            · exact cond_none_of_ge hok h2
          · rw [if_neg hz] at hq; cases hq)
      obtain ⟨hH1, f1, kb⟩ := hH.bond (sb := s1) hok hsoft hc (K := K)
        (fun y hy => by
          rw [hunp1, hu y]
          cases HoonMap.get (unpM s.g) y with
          | none => rfl
          | some b => simp only [Option.map_some, if_neg hy, List.nil_append])
        (by rw [hunp1, hu p.o, if_pos rfl])
        (fun q hq x hx => by
          rcases (hK q hq x hx).2 with h2 | h2
          · exact Or.inr (hF x h2)
          · exact Or.inl (NoFam.of_ge hok h2))
        (fun q hq x hx => by
          have hreg : x ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ x := (hK q hq x (famOp_sub hx)).2
          rcases hreg with h1 | h1
          · exact Or.inl (hF x h1)
          · refine Or.inr ⟨h1, by rw [hcond]; exact cond_none_of_ge hok h1, fun k d hk => ?_⟩
            rw [hcond] at hk
            have := (hok.cond k d hk).2
            omega)
        (fun k d hk => Or.inl (by rw [← hcond]; exact hk))
        (fun r _ => by rw [hcond])
      obtain ⟨b0, hb0⟩ : ∃ b0, HoonMap.get (unpM s.g) p.o = some b0 := by
        obtain ⟨bb, hbb, _⟩ := (hok.dom.shape p.o c hc).bond
        exact ⟨renBlob (unproxy s.g.cond) bb, by rw [get_unpM, hbb] <;> rfl⟩
      have hblk1 : HoonMap.get (unpM s1.g) p.o = some ⟨b0.par, K ++ b0.body, b0.fin⟩ := by
        rw [hunp1, hu p.o, hb0, if_pos rfl] <;> rfl
      refine key s1 rest hok1 hH1 f1 hcond hle (by rw [hre]; exact hprep.re_le) hsoft
        (fun l hl' hd => hkeep l hl' (by
          rcases hd with h | h
          · intro e'; rw [e', hg] at h; cases h
          · exact h))
        (fun x hx hn o' c' hc' hf => by
          rcases kb o' c' x hc' hf with ⟨c0, hc0, hf0⟩ | ⟨_, h2, _⟩
          · exact hn o' c0 hc0 hf0
          · omega)
        (fun b hb => ?_)
      have hb' : b ∈ (bh ++ bt).map (fun e => (e.o, e.sure)) := by
        rw [List.map_append]; exact hb
      obtain ⟨b1, hb1m, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨h1, h2, _, q, hq, hqo⟩ := hents b1 hb1m
      obtain ⟨y, hy, ey⟩ := hsure b1 hb1m
      have hsur : ∀ x ∈ flattenNeed b1.sure.ned, x ∈ flattenNeed y.2.1.ned := fun x hx => by
        rw [ey] at hx; exact hx
      refine ⟨h2, Or.inr (fun t' ht' e' => ?_), fun x hx => by rw [hre]; exact ((hLf y hy).2 x (hsur x hx)).1,
        Or.inr ⟨q, c, hq, by rw [hqo, hsoft]; exact hc, fun x hx => ?_⟩⟩
      · have := hT t' (List.mem_cons_of_mem _ ht')
        have e'' : b1.o = t'.o := e'
        omega
      · rw [hqo]
        have hx1 := hsur x hx
        have hfm : x ∈ flattenNeed e.sure.ned ∨ ∃ q ∈ K, x ∈ famOp q := by
          rcases hLn y hy with e1 | e1 | ⟨y', hy', e1⟩
          · rw [e1] at hx1; exact IF1 x hx1
          · rw [e1] at hx1; cases hx1
          · rw [e1] at hx1; exact IF2 y' hy' x hx1
        rcases hfm with h3 | ⟨q', hq', hx'⟩
        · obtain ⟨c', hc', hf⟩ := f1.grow p.o c x hc (hF x h3)
          rw [hsoft, hc] at hc'
          cases hc'
          exact hf
        · exact Or.inr (Or.inr ⟨_, hblk1, List.mem_flatMap.2 ⟨q', List.mem_append_left _ hq', hx'⟩⟩)

set_option maxHeartbeats 3200000 in
/-- **`+into` as a step of the families** (Hoon line 6410; the leaf `into` of the pass of (HOME)): from the
need of a goal of the pass, (FAM-HOME) behind, the need of the new part and the need of the edited noun needs of
the pass, and the frame of the families. -/
theorem into_fam {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) (hF : FamG s nex.laz) :
    FamG s' hed ∧ FamG s' tel ∧ FamFr s s' := by
  obtain ⟨hH, hGF, hPF⟩ := hF
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := intoLS_intW h hok
  clear h
  have Nf := G.needFam hok hkeys
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTq : ∀ t ∈ T, (⟨t.o, t.sur, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := fun t ht => by
    obtain ⟨e, he, h1, h2⟩ := hTk t ht
    rw [← h1, ← h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs =
      lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hlabsT : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map
      (·.o)).Nodup := by
    have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  -- the hop block
  obtain ⟨h0, f0, kp0⟩ := hH.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [], Termin.hop nex.th⟩ (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, G.th_args] at hx)
  -- the walk
  obtain ⟨hH', f', hso', hr', hsp', hP'⟩ := IntW.fam (axe := axe)
    ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1 h0
    (by rw [hTr]; exact G.nodup)
    (fun x hx => G.regs x (by rw [← hTr]; exact hx))
    (fun x hx => G.ncond x (by rw [← hTr]; exact hx))
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hTlt t ht))
    hlabsT
    (fun t ht hn => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _)),
          fun x hx => kp0.noFam (hGF x (Or.inl hx))⟩
      · obtain ⟨e, he, e1, e2⟩ := hTk t ht
        have hn' : HoonMap.get s.sofp e.o = none := by rw [e1]; exact hn
        obtain ⟨_, a2, a3⟩ := Nf.ent e he
        refine ⟨fun o' c hc hh => ?_,
          fun x hx => kp0.noFam (hGF x (Or.inr ⟨e, he, hn', by rw [e2]; exact hx⟩))⟩
        have hc' : HoonMap.get s.soft o' = some c := hc
        rw [← e1] at hh
        rcases hh with e' | e' | ⟨hk, body, ha⟩ | e'
        · rw [← e', a3] at hc'; cases hc'
        · exact (a2 o' c hc').2.1 e'
        · exact (a2 o' c hc').2.2 e.o body hk ha rfl
        · exact (a2 o' c hc').1 e')
    (fun t ht p hp => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
        rw [hbo_no] at hp'; cases hp'
      · obtain ⟨e, he, e1, e2⟩ := hTk t ht
        have hp' : HoonMap.get s.sofp e.o = some p := by rw [e1]; exact hp
        obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp e.o p hp')
        refine ⟨(hSP _ (hTq t ht) p hp c0 hc0).1, c0, hc0, fun x hx => ?_⟩
        obtain ⟨c1, hc1, hf1⟩ := hPF e he p hp' x (by rw [e2]; exact hx)
        rw [hc0] at hc1; cases hc1
        obtain ⟨c2, hc2, hf2⟩ := f0.grow p.o c0 x hc0 hf1
        have hc2' : HoonMap.get s.soft p.o = some c2 := hc2
        rw [hc0] at hc2'; cases hc2'
        exact hf2)
  have hfr : FamFr s s' := f0.trans f' (Nat.le_refl _)
  have hsp0 : HoonMap.get s'.sofp s.g.bo = none := by
    rw [hsp' s.g.bo (Nat.lt_succ_self _) (Or.inl hbo_no)]; exact hbo_no
  have hfirst : ∀ x, x ∈ flattenNeed hed.sure.ned ∨ x ∈ flattenNeed tel.sure.ned → NoFam s' x := by
    intro x hx
    rcases hx with hx | hx
    · rcases hP' _ (List.mem_cons.2 (Or.inl rfl)) (s.g.bo, hed.sure) (by simp) with ⟨_, h2⟩ | ⟨q, c, hq, _⟩
      · exact h2 x hx
      · have hq' : HoonMap.get s'.sofp s.g.bo = some q := hq
        rw [hsp0] at hq'; cases hq'
    · rcases hP' _ (List.mem_cons.2 (Or.inl rfl)) (s.g.bo, tel.sure) (by simp) with ⟨_, h2⟩ | ⟨q, c, hq, _⟩
      · exact h2 x hx
      · have hq' : HoonMap.get s'.sofp s.g.bo = some q := hq
        rw [hsp0] at hq'; cases hq'
  have hent : ∀ (L : Lazy LS), entKeys L.ents = T.flatMap Wst.hs ∨ entKeys L.ents = T.flatMap Wst.ts →
      ∀ e ∈ L.ents, PieceFam s' (e.o, e.sure) := by
    intro L hL e he
    have hm : (e.o, e.sure) ∈ entKeys L.ents := List.mem_map.2 ⟨e, he, rfl⟩
    rcases hL with hL | hL
    · rw [hL] at hm
      obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hm
      exact hP' t (List.mem_cons_of_mem _ ht) _ (List.mem_append_left _ hb)
    · rw [hL] at hm
      obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hm
      exact hP' t (List.mem_cons_of_mem _ ht) _ (List.mem_append_right _ hb)
  have hfam : ∀ (L : Lazy LS), (∀ x ∈ flattenNeed L.sure.ned, NoFam s' x) →
      (∀ e ∈ L.ents, PieceFam s' (e.o, e.sure)) → FamG s' L := by
    intro L h1 h2
    refine ⟨hH', fun x hx => ?_, fun e he p hp r hr => ?_⟩
    · rcases hx with hx | ⟨e, he, hn, hx⟩
      · exact h1 x hx
      · rcases h2 e he with ⟨_, h3⟩ | ⟨q, c, hq, _⟩
        · exact h3 x hx
        · have hq' : HoonMap.get s'.sofp e.o = some q := hq
          rw [hn] at hq'; cases hq'
    · rcases h2 e he with ⟨h3, _⟩ | ⟨q, c, hq, hc, h3⟩
      · have h3' : HoonMap.get s'.sofp e.o = none := h3
        rw [hp] at h3'; cases h3'
      · have hq' : HoonMap.get s'.sofp e.o = some q := hq
        rw [hp] at hq'; cases hq'
        exact ⟨c, hc, h3 r hr⟩
  exact ⟨hfam hed (fun x hx => hfirst x (Or.inl hx)) (hent hed (Or.inl k2)),
    hfam tel (fun x hx => hfirst x (Or.inr hx)) (hent tel (Or.inr k3)), hfr⟩

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms split_fam
open Formalization.SkaModel.RunSpec in
#print axioms into_fam
