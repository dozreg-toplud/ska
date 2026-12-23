import lemmas.RunS.RunFamSplit
import lemmas.RunS.RunNamesLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The pass of (NAMES): `+split` and `+into`

Track RN1, thirty-eighth run (2026-12-22, Fable 5.2).  The twins of `split_fam` and `into_fam` for the frame of
the names of a call (`Names`, `RunFamDef.lean`): `+split` (Hoon line 6499) and `+into` (Hoon line 6410) of the
need of a goal, entries at soft labels included, put ops in front of blocks, and those ops name registers of the
need and new registers.  So a register that is not of the need and was quiet at a block stays quiet there
(`Names.prep`; no block is excused, the ops go in front and the last op of a block stays the last).

The walks need no fact about the families: `SplitPre` is what the steps ask (`split_step_nodef`,
`softSplit_gate`, `softSplit_ok` and their twins of `+into`), `StepQ` what one step leaves.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The walks -/

/-- **What a walk of `+split` or of `+into` asks of its steps**, without the families: the registers of the
needs are apart, below `re-gen` and no proxies, the labels are apart and below `bo-gen`, a block of a step is a
home block of no open call, and a need at a soft label has no `%lax`. -/
structure SplitPre (s : GenSf TM) (T : List Wst) : Prop where
  nodup : (T.flatMap Wst.regs).Nodup
  lt : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re
  ncond : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none
  bo : ∀ t ∈ T, t.o < s.g.bo
  labs : (T.map (·.o)).Nodup
  blk : ∀ t ∈ T, HoonMap.get s.sofp t.o = none → ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c t.o
  lab : ∀ t ∈ T, ∀ p, HoonMap.get s.sofp t.o = some p → noLax t.sur.ned = true

/-- **What one step of such a walk leaves**: a well formed state, (NAMES) with the registers of the step's need
excused, the same proxies and calls, and the labels other than the step's (or that are no soft labels) as they
were. -/
structure StepQ (s s1 : GenSf TM) (t : Wst) : Prop where
  ok : StOK s1
  names : Names s s1 (fun x => x ∈ t.regs) (fun _ => False)
  cond : s1.g.cond = s.g.cond
  bo : s.g.bo ≤ s1.g.bo
  re : s.g.re ≤ s1.g.re
  soft : s1.soft = s.soft
  sofp : ∀ l, l < s.g.bo → (HoonMap.get s.sofp l = none ∨ l ≠ t.o) →
    HoonMap.get s1.sofp l = HoonMap.get s.sofp l

theorem SplitPre.tail {s s1 : GenSf TM} {t : Wst} {T : List Wst} (h : SplitPre s (t :: T)) (S : StepQ s s1 t) :
    SplitPre s1 T := by
  have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := h.nodup
  obtain ⟨_, nd2, _⟩ := List.nodup_append.1 hnd'
  have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
    h.lt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
  have hnc2 : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none := fun x hx =>
    h.ncond x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
  have hlabs' : (t.o :: T.map (·.o)).Nodup := h.labs
  obtain ⟨hl1, hl2⟩ := List.nodup_cons.1 hlabs'
  have hTo : ∀ t' ∈ T, t'.o ≠ t.o := fun t' ht' e =>
    hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩)
  have hspT : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o := fun t' ht' =>
    S.sofp t'.o (h.bo t' (List.mem_cons_of_mem _ ht')) (Or.inr (hTo t' ht'))
  exact ⟨nd2, fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) S.re, fun x hx => by rw [S.cond]; exact hnc2 x hx,
    fun t' ht' => Nat.lt_of_lt_of_le (h.bo t' (List.mem_cons_of_mem _ ht')) S.bo, hl2,
    fun t' ht' hn o' c hc => by
      rw [hspT t' ht'] at hn
      exact h.blk t' (List.mem_cons_of_mem _ ht') hn o' c (by rw [← S.soft]; exact hc),
    fun t' ht' p hp => by
      rw [hspT t' ht'] at hp
      exact h.lab t' (List.mem_cons_of_mem _ ht') p hp⟩

/-- A step, then the rest of the walk. -/
theorem StepQ.then {s s1 s' : GenSf TM} {t : Wst} {T : List Wst} (S : StepQ s s1 t)
    (h : Names s1 s' (fun x => x ∈ T.flatMap Wst.regs) (fun _ => False)) :
    Names s s' (fun x => x ∈ (t :: T).flatMap Wst.regs) (fun _ => False) :=
  (S.names.wide (R' := fun x => x ∈ (t :: T).flatMap Wst.regs) (E' := fun _ => False)
    (fun x _ hx => show x ∈ t.regs ++ T.flatMap Wst.regs from List.mem_append_left _ hx)
    (fun _ _ h => h)).trans h S.re S.bo
    (fun x _ hx => show x ∈ t.regs ++ T.flatMap Wst.regs from List.mem_append_right _ hx) (fun _ _ h => h)

set_option maxHeartbeats 3200000 in
/-- **(NAMES) across a walk of `+split`**: the registers of the needs of the steps are excused, no block is. -/
theorem SplW.names : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s → SplitPre s T →
    Names s s' (fun x => x ∈ T.flatMap Wst.regs) (fun _ => False)
  | [], s, s', M, _, _ => by
    cases M
    exact Names.refl _ _ _
  | t :: T, s, s', M, hok, hW => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hW.nodup
    obtain ⟨nd1, _, _⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hW.lt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hW.ncond x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have key : ∀ (s1 : GenSf TM), SplW s1 s' T → StepQ s s1 t →
        Names s s' (fun x => x ∈ (t :: T).flatMap Wst.regs) (fun _ => False) :=
      fun s1 rest S => S.then (SplW.names T rest S.ok (hW.tail S))
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      have hHB := hW.blk (⟨o, sur, hs, ts⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) hn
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
      exact key ⟨gb, s.soft, s.sofp⟩ rest ⟨hok1,
        Names.prep (sb := ⟨gb, s.soft, s.sofp⟩) hok rfl hcd (K := at1 o K) hunp
          (fun y p hp z hz => (S.kregs p (hcK y p hp) z hz).symm) _,
        hcd, Nat.le_of_eq hbo.symm, hre, rfl, fun _ _ _ => rfl⟩
    | @lab _ s1 _ e bh bt _ hl step rest =>
      obtain ⟨p0, hp0⟩ := isSome_get hl
      have hnl := hW.lab (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) p0 hp0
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
      exact key s1 rest ⟨hok1,
        Names.prep (sb := s1) hok hsoft hcond (K := fun z => if z = p.o then K else [])
          (fun y => by rw [hunp1]; exact hu y)
          (fun y q hq x hx => by
            have hq' : q ∈ (if y = p.o then K else []) := hq
            by_cases hz : y = p.o
            · rw [if_pos hz] at hq'
              rcases S.opRegs q hq' x hx with h1 | h1
              · exact Or.inr h1
              · exact (hregs x h1).2.symm
            · rw [if_neg hz] at hq'; cases hq') _,
        hcond, hle, by rw [hre]; exact hprep.re_le, hsoft,
        fun l hl' hd => hkeep l hl' (by
          rcases hd with h | h
          · intro e'; rw [e', hg] at h; cases h
          · exact h)⟩

set_option maxHeartbeats 3200000 in
/-- **(NAMES) across a walk of `+into`**: the registers of the needs of the steps are excused, no block is. -/
theorem IntW.names {axe : Nat} : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s → SplitPre s T →
    Names s s' (fun x => x ∈ T.flatMap Wst.regs) (fun _ => False)
  | [], s, s', M, _, _ => by
    cases M
    exact Names.refl _ _ _
  | t :: T, s, s', M, hok, hW => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hW.nodup
    obtain ⟨nd1, _, _⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hW.lt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hW.ncond x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have key : ∀ (s1 : GenSf TM), IntW axe s1 s' T → StepQ s s1 t →
        Names s s' (fun x => x ∈ (t :: T).flatMap Wst.regs) (fun _ => False) :=
      fun s1 rest S => S.then (IntW.names T rest S.ok (hW.tail S))
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      have hHB := hW.blk (⟨o, sur, hs, ts⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) hn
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
      exact key ⟨gb, s.soft, s.sofp⟩ rest ⟨hok1,
        Names.prep (sb := ⟨gb, s.soft, s.sofp⟩) hok rfl hcd (K := at1 o (C ++ Mu)) hunp
          (fun y p hp z hz => ((hKf p (hcK y p hp)).2 z hz).2.symm) _,
        hcd, Nat.le_of_eq hbo.symm, hre, rfl, fun _ _ _ => rfl⟩
    | @lab _ s1 _ e bh bt _ hl step rest =>
      obtain ⟨p0, hp0⟩ := isSome_get hl
      have hnl := hW.lab (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (List.mem_cons.2 (Or.inl rfl)) p0 hp0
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
      exact key s1 rest ⟨hok1,
        Names.prep (sb := s1) hok hsoft hcond (K := fun z => if z = p.o then K else [])
          (fun y => by rw [hunp1]; exact hu y)
          (fun y q hq x hx => by
            have hq' : q ∈ (if y = p.o then K else []) := hq
            by_cases hz : y = p.o
            · rw [if_pos hz] at hq'
              exact (hK q hq' x hx).2.symm
            · rw [if_neg hz] at hq'; cases hq') _,
        hcond, hle, by rw [hre]; exact hprep.re_le, hsoft,
        fun l hl' hd => hkeep l hl' (by
          rcases hd with h | h
          · intro e'; rw [e', hg] at h; cases h
          · exact h)⟩

/-! ## 2. The leaves -/

/-- The premises of the walk from the need of a goal, behind the hop block. -/
theorem SplitPre.ofGoal {s : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {T : List Wst}
    (hok : StOK s) (G : GoalN s nex.laz nex.th) (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz)
    (k1 : T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents) :
    StOK (hopS s nex.th) ∧
    SplitPre (hopS s nex.th) ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) ∧
    ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs =
      lazyRegs nex.laz := by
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
  refine ⟨hok1, ⟨by rw [hTr]; exact G.nodup, fun x hx => G.regs x (by rw [← hTr]; exact hx),
    fun x hx => G.ncond x (by rw [← hTr]; exact hx), fun t ht => ?_, hlabsT, fun t ht hn => ?_,
    fun t ht p hp => ?_⟩, hTr⟩
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hTlt t ht)
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _))
    · obtain ⟨e, he, e1, e2⟩ := hTk t ht
      obtain ⟨_, a2, a3⟩ := Nf.ent e he
      intro o' c hc hh
      have hc' : HoonMap.get s.soft o' = some c := hc
      rw [← e1] at hh
      rcases hh with e' | e' | ⟨hk, body, ha⟩ | e'
      · rw [← e', a3] at hc'; cases hc'
      · exact (a2 o' c hc').2.1 e'
      · exact (a2 o' c hc').2.2 e.o body hk ha rfl
      · exact (a2 o' c hc').1 e'
  · rcases List.mem_cons.1 ht with rfl | ht
    · have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
      rw [hbo_no] at hp'; cases hp'
    · obtain ⟨e, he, e1, e2⟩ := hTk t ht
      have hp' : HoonMap.get s.sofp e.o = some p := by rw [e1]; exact hp
      obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp e.o p hp')
      exact (hSP _ (hTq t ht) p hp c0 hc0).1

/-- **`+split` for (NAMES)** (Hoon line 6499): the registers of the need of the goal are excused, no block
is. -/
theorem split_names {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    Names s s' (fun x => x ∈ lazyRegs nex.laz) (fun _ => False) := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := splitLS_splW h hok
  obtain ⟨hok1, hW, hTr⟩ := SplitPre.ofGoal (hed := hed) (tel := tel) hok G hkeys hSP k1
  have N0 : Names s (hopS s nex.th) (fun x => x ∈ lazyRegs nex.laz) (fun _ => False) :=
    Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) ⟨[], [], Termin.hop nex.th⟩
      (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, G.th_args] at hx)
  exact N0.trans (SplW.names _ M hok1 hW) (Nat.le_refl _) (Nat.le_succ _)
    (fun x _ hx => by rw [← hTr]; exact hx) (fun _ _ h => h)

/-- **`+into` for (NAMES)** (Hoon line 6410): the registers of the need of the goal are excused, no block
is. -/
theorem into_names {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    Names s s' (fun x => x ∈ lazyRegs nex.laz) (fun _ => False) := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := intoLS_intW h hok
  obtain ⟨hok1, hW, hTr⟩ := SplitPre.ofGoal (hed := hed) (tel := tel) hok G hkeys hSP k1
  have N0 : Names s (hopS s nex.th) (fun x => x ∈ lazyRegs nex.laz) (fun _ => False) :=
    Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) ⟨[], [], Termin.hop nex.th⟩
      (fun x hx => by simp [Opt.finRegs, Opt.jmpRegs, G.th_args] at hx)
  exact N0.trans (IntW.names (axe := axe) _ M hok1 hW) (Nat.le_refl _) (Nat.le_succ _)
    (fun x _ hx => by rw [← hTr]; exact hx) (fun _ _ h => h)

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms split_names
open Formalization.SkaModel.RunSpec in
#print axioms into_names
