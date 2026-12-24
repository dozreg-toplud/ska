import lemmas.RunS.RunConsN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) for the edit `[%10 [a v] q]` toward `[%next laz th]`, for a need of the class (PIECE)

Track RN1, round of 2026-12-17 (Fable), SPEC-CASES sections 7.0, 7.2 and 7.4.  Hoon lines 4254 to 4266:

```
=^  next  gen  (simple-next goal)
=^  [don=lazy rec=lazy o=@uvar]  gen  (into next p.p.nomm)
=^  nex-r  gen  (past [rec ~ o] q.p.nomm region)
=^  nex-don  gen  $(nomm q.p.nomm, goal [%next don then.nex-r])
=^  nex-don  gen  (past nex-don q.nomm region)
=^  nex-rec  gen  $(nomm q.nomm, goal [%next laz.nex-r then.nex-don])
(copy nex-rec laz.nex-don)
```

The nomm `Nomm.n10 a v q` has the new part `v` (`q.p.nomm`) and the edited noun `q` (`q.nomm`).  At run time the
code runs `q`, then `v`, then the block of `+into`, as `+mink` does.

1. `annot_ten`, `Fits.ten`, `FitsS.ten`, `ridesOn_ten`: the parts of an edit.
2. `ten_next`: the law toward a goal with a need, from the laws of `v` and `q`, in a class of needs with (PIECE).
   It is the composition of `cons_next` (`RunConsN.lean`) with `+into` for `+split` (`into_runS`), the need `rcp`
   of the edited noun in the place of the need of the head and the need `don` of the new part in the place of the
   need of the tail.  Two things differ.  `+into` hands back the need of the new part first, so at the block of
   `+into` the two needs change places once more (`RunS_swapN`).  And the edit crashes when the edited noun has no
   part at the axis: there the block of `+into` crashes (the crash line of `into_runS`).  The axis is not 0
   (`into_runS`), so the nomm does not crash before its parts run.

This file was written from the text of `cons_next` by `ax/gen_ten.py` (a record; edit by hand).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. The parts of an edit -/

/-- An annotated edit is annotated in its two parts on the same subjects. -/
theorem annot_ten {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm v q : Nomm} {a : Nat}
    (h : Annot libT code P f nm) : nm = Nomm.n10 a v q →
      (∃ b, Annot libT code P b v) ∧ (∃ c, Annot libT code P c q) := by
  induction h with
  | n10 _ hb hc => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of an edit gives `Fits` of its two parts on the same subject. -/
theorem Fits.ten {code : Bell → Option Nomm} {a : Nat} {v q : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n10 a v q) subj) : Fits (gul := gul) code v subj ∧ Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAv⟩, _, hAq⟩ := annot_ten hA rfl
  have hF' : FolAt (gul := gul) code v subj ∧ FolAt (gul := gul) code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAv, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

theorem FitsS.ten {code : Bell → Option Nomm} {sup : Option Nomm} {a : Nat} {v q : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.n10 a v q) subj) : FitsS (gul := gul) code sup v subj ∧ FitsS (gul := gul) code sup q subj :=
  ⟨⟨h.1.ten.1, h.2⟩, ⟨h.1.ten.2, h.2⟩⟩

/-- A need that may ride on the run of an edit may ride on the runs of its two parts: `+hinted` of an edit is
the `|` of `+hinted` of the parts (`+hinted`, Hoon line 8065). -/
theorem ridesOn_ten (cod : Bell → Option Bool) (a : Nat) (v q : Nomm) (l : Lazy LS) (x : Noun)
    (h : ridesOn cod (Nomm.n10 a v q) l x = true) : ridesOn cod v l x = true ∧ ridesOn cod q l x = true := by
  unfold ridesOn at h ⊢
  cases hh : hasParts l.sure x with
  | true => simp
  | false =>
    rw [hh] at h
    simp only [Bool.false_or, beq_iff_eq, hinted] at h
    cases hp : hinted cod v with
    | none => rw [hp] at h; simp [orB] at h
    | some b =>
      cases b with
      | true => rw [hp] at h; simp [orB] at h
      | false => rw [hp] at h; simp only [orB] at h; simp [h]

/-! ## 2. The edit toward a goal with a need -/

set_option maxHeartbeats 3200000 in
/-- **The edit `[%10 [axe v] q]` toward `[%next laz th]`** (Hoon lines 4256 to 4266), in a class of needs with
(PIECE) at the states of the run (`hEP`), entries at blocks and at soft labels: `+into`, `+past`, the new part `v`
toward its need `don`, `+past`, the edited noun `q` toward its need, `+copy`.  From the laws of `v` and `q`.
`rcp` is the need of the edited noun that `+into` hands back (the Hoon's `rec`). -/
theorem ten_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEP : ∀ s q, pre s → StOK s → E s q → PieceQ s q)
    (rv rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (axe : Nat) (v q : Nomm)
    (hv : RunLawNGA ans gul (Ents E) pre rv env code sup v) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s2 s3 s4 s5 s6 s7 : GenSf TM} (hok : StOK s1) (hp1 : pre s1)
    {laz : Lazy LS} {th : Jmp} (G : GoalN s1 laz th) (gE : Ents E s1 laz)
    (hst : StatPre s1 (CGoalL.next laz th) region)
    {don rcp : Lazy LS} {o : Nat} {nexh nexFol0 nexFol nexSub nex : NextL LS}
    (h1 : intoLS ⟨laz, th⟩ axe s1 = some ((don, rcp, o), s2))
    (h2 : liftS (pastL env.cod ⟨rcp, jmp0 o⟩ v region) s2 = some (nexh, s3))
    (h3 : rv (CGoalL.next don nexh.th) region s3 = some (nexFol0, s4))
    (h4 : liftS (pastL env.cod nexFol0 q region) s4 = some (nexFol, s5))
    (h5 : rq (CGoalL.next nexh.laz nexFol.th) region s5 = some (nexSub, s6))
    (h6 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, s7)) :
    pre s7 ∧ PostN s1 s7 laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n10 axe v q) laz th s1 s7 nex ∧
      Ents E s7 nex.laz := by
  have hnorm : NormA laz := hst.norm laz (List.mem_singleton.2 rfl)
  have hkeys : KeysOK laz := hst.keys laz (List.mem_singleton.2 rfl)
  have hlax : laxOK laz = true := hst.lax laz (List.mem_singleton.2 rfl)
  have hSP1 : SoftPiece s1 laz := fun q hq => hEP _ _ hp1 hok (gE q hq)
  -- `+into` hands back the need of the new part first: here the need `rcp` of the edited noun stands first
  obtain ⟨hLS, ok2, so2, o_eq, bo_lt, re2, cd2, regs2', nd2', sofpF, entC', keep2, oblk, frame2, tags2, kt, kh, aHT', hax,
    lt, lh, hNrm, run2, crash2⟩ := into_runS (gul := gul) h1 hok G hlax hkeys hSP1
  obtain ⟨⟨nt, nh⟩, hNB⟩ := hNrm hnorm
  obtain ⟨bt, bh⟩ := hNB (hst.normB laz (List.mem_singleton.2 rfl))
  obtain ⟨ndt, ndh, ndth⟩ := List.nodup_append.1 nd2'
  have ndht : ∀ a ∈ lazyRegs rcp, ∀ b ∈ lazyRegs don, a ≠ b := fun a ha b hb e => ndth b hb a ha e.symm
  have regs2 := fun x (hx : x ∈ lazyRegs rcp ++ lazyRegs don) =>
    regs2' x (List.mem_append.2 (List.mem_append.1 hx).symm)
  have entC := fun q (hq : q ∈ entries (A 0) rcp whole ++ entries (A 0) don whole) =>
    entC' q (List.mem_append.2 (List.mem_append.1 hq).symm)
  have aHT : ∀ q ∈ entries (A 0) rcp whole, ∀ e ∈ entries (A 0) don whole, q.o = e.o →
      HoonMap.get s2.sofp q.o = none := fun q hq e he h => by rw [h]; exact aHT' e he q hq h.symm
  have entW : ∀ q ∈ entries (A 0) rcp whole ++ entries (A 0) don whole, ∃ e ∈ entries (A 0) laz whole,
      (HoonMap.get s1.sofp e.o = none ∧ q.o = e.o ∧ HoonMap.get s2.sofp q.o = none) ∨
      ∃ p p', HoonMap.get s1.sofp e.o = some p ∧ s1.g.bo < q.o ∧ q.o < s2.g.bo ∧
        HoonMap.get s2.sofp q.o = some p' ∧ p'.o = p.o := fun q hq => by
    obtain ⟨e, he, h⟩ := entC q hq
    exact ⟨e, he, h.imp (fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩) (fun ⟨p, p', a, b, c, d, f, _⟩ => ⟨p, p', a, b, c, d, f⟩)⟩
  obtain ⟨hD1, hO2⟩ := into_defs h1 hok G hlax hkeys hSP1
  have hNJo : NoJmp s2 o := by
    obtain ⟨b, hb, _⟩ := G.th_blk
    have h3 : th.there < s1.g.bo := unpM_lt hok (by rw [hb]; rfl)
    exact into_noJmp h1 hok so2 (NoJmp.of_ge hok (by omega)) (by show o ≠ th.there; omega)
  have hEJ : EJ s1.g.bo s1 s2 (fun t => t = th.there) :=
    into_ej h1 hok so2 (by obtain ⟨b, hb, _⟩ := G.th_blk; exact unpM_lt hok (by rw [hb]; rfl)) keep2
      (by rw [← o_eq]; exact oblk)
  -- the pass of (HOME): `+into` as a step of the families (`into_fam`, a leaf until the thirty-eighth run)
  have hFS : FamG s1 laz → FamG s2 don ∧ FamG s2 rcp ∧ FamFr s1 s2 := fun hG =>
    into_fam (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hG
  have hSh12 : BlkShape s1 → BlkShape s2 := fun hS =>
    into_shape (nex := ⟨laz, th⟩) h1 hok (by obtain ⟨b, hb, _⟩ := G.th_blk; exact unpM_lt hok (by rw [hb]; rfl))
      G.th_args (par_nil_of_unp G.th_blk) hS G.ncond so2 G.cel frame2
      (into_rawOnce (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1 hS.once)
  have KCS := into_celKeep h1 hok
  have PKS := into_parKeep h1 hok
  -- (ENT-REG-OLD) of a half: an entry of a half at an old block is at the block of an entry of the need, with
  -- registers of that entry or new ones (the first branch of `entC`)
  have hERX : ∀ X : Lazy LS,
      (∀ q ∈ entries (A 0) X whole, q ∈ entries (A 0) rcp whole ++ entries (A 0) don whole) → EntReg s1 laz X :=
    fun X hX q hq hlt r hr => by
      obtain ⟨e, he, h | ⟨p, p', _, h1', _⟩⟩ := entC ⟨q.o, q.sure, A 0, whole⟩ (hX _ (List.mem_map.2 ⟨q, hq, rfl⟩))
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact (h.2.2.2 r hr).imp_right fun h' => ⟨e0, he0, h.2.1.symm, h'⟩
      · exact absurd hlt (Nat.not_lt.2 (Nat.le_of_lt h1'))
  have Fh : PostNH s1 s2 laz th region ⟨rcp, jmp0 o⟩ :=
    PostN.ofFrontS region hok G hLS (into_bk h1 hok G hlax hkeys (fun q hq => hE.sh _ _ (gE q hq))) ok2 so2 o_eq bo_lt re2 cd2 tags2 sofpF frame2 keep2 (into_front (nex := ⟨laz, th⟩) h1 hok cd2) oblk
      (fun q hq => entW q (List.mem_append_left _ hq))
      (fun x hx => regs2 x (List.mem_append_left _ hx)) ndh nh bh kh lh (into_jmps h1 hok so2) hD1
      (fun x hx => hO2 x (List.mem_append_right _ hx)) hNJo hEJ (fun hG => ⟨(hFS hG).2.1, (hFS hG).2.2⟩)
      (into_names (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1) hSh12 KCS.1 PKS
      (by rw [o_eq]; exact celG_ofFront hok ok2 G KCS.1 PKS KCS.2 (fun q hq => entW q (List.mem_append_left _ hq)))
      (hERX _ (fun q hq => List.mem_append_left _ hq))
  have Ft : PostNH s1 s2 laz th region ⟨don, jmp0 o⟩ :=
    PostN.ofFrontS region hok G hLS (into_bk h1 hok G hlax hkeys (fun q hq => hE.sh _ _ (gE q hq))) ok2 so2 o_eq bo_lt re2 cd2 tags2 sofpF frame2 keep2 (into_front (nex := ⟨laz, th⟩) h1 hok cd2) oblk
      (fun q hq => entW q (List.mem_append_right _ hq))
      (fun x hx => regs2 x (List.mem_append_right _ hx)) ndt nt bt kt lt (into_jmps h1 hok so2) hD1
      (fun x hx => hO2 x (List.mem_append_left _ hx)) hNJo hEJ (fun hG => ⟨(hFS hG).1, (hFS hG).2.2⟩)
      (into_names (nex := ⟨laz, th⟩) h1 hok G hkeys hSP1) hSh12 KCS.1 PKS
      (by rw [o_eq]; exact celG_ofFront hok ok2 G KCS.1 PKS KCS.2 (fun q hq => entW q (List.mem_append_right _ hq)))
      (hERX _ (fun q hq => List.mem_append_right _ hq))
  have hp2 : pre s2 := hpre.same so2 hp1
  -- the class of the halves: a piece of an entry at a soft label is at a new label of the same call
  have gX : ∀ q ∈ entries (A 0) rcp whole ++ entries (A 0) don whole, E s2 q := fun q hq => by
    obtain ⟨e, he, h | ⟨p, p', hp', _, _, hq', hpo, hnl, hrg, hTr⟩⟩ := entC q hq
    · exact hE.blk _ _ h.2.2.1
    · refine hE.part s1 s2 e q p p' (gE e he) hp' hq' hpo (by rw [so2]) hnl (fun c hc x hx r hr hrx => ?_)
        (fun c hc => hTr c.ned (hok.soft.regs p.o c hc).1)
      rcases hrg r hr with h | h
      · have := (hok.soft.req p.o c hc x hx).2 r hrx; omega
      · exact h
  have gh2 : Ents E s2 rcp := fun q hq => gX q (List.mem_append_left _ hq)
  have gt2 : Ents E s2 don := fun q hq => gX q (List.mem_append_right _ hq)
  -- an entry of a half below `bo-gen` of `s1` is at a block
  have oldX : ∀ q ∈ entries (A 0) rcp whole ++ entries (A 0) don whole, q.o < s1.g.bo →
      HoonMap.get s2.sofp q.o = none := fun q hq hlt => by
    obtain ⟨e, he, h | ⟨p, p', _, h1, _⟩⟩ := entW q hq
    · exact h.2.2
    · omega
  -- the first `+past`
  have P0 : PostN s2 s2 rcp (jmp0 o) region ⟨rcp, jmp0 o⟩ :=
    PostN.same region ok2 Fh.goalN
      ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact nh), fun l h => (by rw [List.mem_singleton.1 h]; exact kh),
        fun l h => (by rw [List.mem_singleton.1 h]; exact ⟨lh, bh⟩)⟩ rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨Pst, _, gh3, hrideh, e32, p32⟩ := past_thenN (gul := gul) (env := env) (code := code) (sup := none)
    (nm := Nomm.n0 1) hE v ok2 P0 (RunEqNA.id (ans := default) env code s2 rcp (jmp0 o)) gh2 h2
  have Fh3 : PostNH s1 s3 laz th region nexh := Fh.then Pst.toH
  have hp3 : pre s3 := hpre.same e32 hp2
  have hFt3 : FamP s1 s3 laz don := fun hG => by
    obtain ⟨gh, f12⟩ := Fh.fam hG
    obtain ⟨gt, _⟩ := Ft.fam hG
    obtain ⟨g3, f23⟩ := Pst.fam gh
    exact ⟨FamG.fly f23 g3.1 ⟨gt.2.1, gt.2.2⟩ Ft.goalN.regs (fun e he => by rw [p32]), f12.trans f23 Fh.re_le⟩
  obtain ⟨Ft3, hrh⟩ : PostNH s1 s3 laz th region ⟨don, nexh.th⟩ ∧ lazyRegs nexh.laz = lazyRegs rcp := by
    rcases pastL_cases _ _ _ _ _ _ _ ok2.nodrop h2 with ⟨rfl, rfl, _⟩ | ⟨_, _, rfl, rfl⟩
    · exact ⟨Ft, rfl⟩
    · refine ⟨?_, lazyRegs_past s2 ⟨rcp, jmp0 o⟩⟩
      have X : CallExt s2 (pastS s2 (jmp0 o) region) region :=
        { ok := Pst.ok
          shape := Pst.shape
          celKeep := Pst.celKeep
          parKeep := Pst.parKeep
          bo_le := Pst.bo_le
          re_le := Pst.re_le
          frame := fun x hx => by rw [pastS_get, if_neg (by omega)]
          soft_old := fun _ _ => rfl
          sofp_old := fun _ _ => rfl
          cond_old := fun _ _ => rfl
          cond := fun _ _ h => Or.inl h
          tags := fun x hx => by rw [pastS_tags, if_neg (by omega)]
          owns := Owns.sameF rfl (BFr.of_lt ok2 (fun x hx => by rw [pastS_get, if_neg (Nat.ne_of_lt hx)])) }
      exact Ft.ext X (t := s2.g.bo) (Nat.le_refl _) Pst.th_blk Pst.th_soft
        ((CelLab.emitS_new s2 (b := ⟨[], [], Termin.hop (jmp0 o)⟩) opsCel_nil).same rfl) (fun t ht hn hj =>
        (hj.emit ⟨[], [], Termin.hop (jmp0 o)⟩ (by simp [finTargets, jmp0]; exact hn)).same rfl rfl)
        (fun x _ _ hN => NoDef.same (s := emitS s2 ⟨[], [], Termin.hop (jmp0 o)⟩)
          (hN.emit _ (by simp [Opt.blockDefs])) rfl rfl rfl)
        (NoJmp.same (s := emitS s2 ⟨[], [], Termin.hop (jmp0 o)⟩)
          ((NoJmp.of_ge ok2 (Nat.le_refl _)).emit _ (fun hm => by
            obtain ⟨b, hb, _⟩ := Fh.goalN.th_blk
            have h2 : (HoonMap.get (unpM s2.g) (jmp0 o).there).isSome = true := by rw [hb]; rfl
            have h3 : o < s2.g.bo := unpM_lt ok2 h2
            have e : s2.g.bo = o := List.mem_singleton.1 hm
            omega)) rfl rfl)
        ((Own.of_ge ok2 (Nat.le_refl _)).same rfl)
        (EJ.tail (sb := emitS s2 ⟨[], [], Termin.hop (jmp0 o)⟩)
          (EJ.emit ok2 _ (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr ht)) rfl rfl)
        (fun h => (BornP.emit ok2 h ⟨[], [], Termin.hop (jmp0 o)⟩ (fun t ht => by
          simp [finTargets, jmp0] at ht
          obtain ⟨b, hb, _⟩ := Fh.goalN.th_blk
          have h2 : (HoonMap.get (unpM s2.g) (jmp0 o).there).isSome = true := by rw [hb]; rfl
          rw [ht]; exact ⟨unpM_lt ok2 h2, h⟩)).tail (s' := pastS s2 (jmp0 o) region) rfl rfl)
        (ChainN.ofSame ok2.softTop rfl) hFt3
        (Names.past (Ft.names) ok2 Ft.re_le Ft.bo_le (jmp0 o) rfl region)
  have gt3 : Ents E s3 don := fun q hq => hE.mono s2 s3 q (gt2 q hq) (by rw [p32]) (fun p _ => by rw [e32])
  -- an entry of the need of the edited noun and an entry of the need of the new part at one block: the block is no soft label
  have hsh : ∀ q ∈ entries (A 0) nexh.laz whole, ∀ e ∈ entries (A 0) don whole, q.o = e.o →
      HoonMap.get s3.sofp q.o = none := fun q hq e he heq => by
    have elt : e.o < s2.g.bo := (Ft.ent e he).2.lt ok2
    rcases (Pst.ent q hq).1 with h | ⟨e', he', h'⟩
    · omega
    · rw [p32, ← h']; exact aHT e' he' e he (h'.trans heq)
  -- `v` toward the need of the new part, and the second `+past`
  obtain ⟨hp4, Pq, EQ0, gQ0⟩ := hv don nexh.th region s3 s4 nexFol0 h3 hp3 Fh3.ok Ft3.goalN gt3
    ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact nt), fun l h => (by rw [List.mem_singleton.1 h]; exact kt),
      fun l h => (by rw [List.mem_singleton.1 h]; exact ⟨lt, bt⟩)⟩
  obtain ⟨PQ3, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE q Fh3.ok Pq EQ0 gQ0 h4
  have hp5 : pre s5 := hpre.same e54 hp4
  have PQ1 : PostNH s1 s5 laz th region nexFol := Ft3.then PQ3.toH
  have r35 := PQ3.re_le
  have dHT : ∀ x, x ∈ lazyRegs nexh.laz → x ∈ lazyRegs don → False := fun x h1 h2 => by
    rw [hrh] at h1; exact ndht x h1 x h2 rfl
  have hlt3 : ∀ q ∈ entries (A 0) nexh.laz whole, q.o < s3.g.bo := fun q hq => (Fh3.ent q hq).2.lt Fh3.ok
  -- the labels of the need of the edited noun after the run of `q`
  have tr35 : ∀ q ∈ entries (A 0) nexh.laz whole, HoonMap.get s5.sofp q.o = HoonMap.get s3.sofp q.o :=
    fun q hq => by
      by_cases hex : ∃ e ∈ entries (A 0) don whole, e.o = q.o
      · obtain ⟨e, he, heq⟩ := hex
        have h3 := hsh q hq e he heq.symm
        rw [h3]; exact (EntAt.keepN Fh3.ok PQ3 (Fh3.ent q hq).2 h3).2
      · exact PQ3.sofp_old q.o (hlt3 q hq) (fun e he h => hex ⟨e, he, h⟩)
  have eh5 : ∀ q ∈ entries (A 0) nexh.laz whole, EntAt s5 q.o := fun q hq => by
    cases h3 : HoonMap.get s3.sofp q.o with
    | none => exact (EntAt.keepN Fh3.ok PQ3 (Fh3.ent q hq).2 h3).1
    | some p0 => exact Or.inr (by rw [tr35 q hq, h3]; rfl)
  -- the class of the need of the edited noun after the run of `q`: the clause of SPEC-CASES 7.4 (b)
  have gPE : Ents E s5 nexh.laz := fun q hq => by
    refine hE.grow s3 s5 q (gh3 q hq) (tr35 q hq) (fun p hp c' hc' => ?_)
    obtain ⟨c, hc, hb, hn, hk, _, _, _, hr⟩ := PQ3.req_old p.o (Fh3.ok.lab_lt hp) c' hc'
    refine ⟨c, hc, hb, hn, hk, fun y hy => (hr y hy).imp id (fun h r hr1 hr2 => ?_)⟩
    have hrH : r ∈ lazyRegs nexh.laz := entries_regs hq r hr2
    rcases h r hr1 with h | h
    · have := (Fh3.regs r hrH).2; omega
    · exact dHT r hrH h
  -- `q` toward the need of the edited noun, and `+copy`
  -- the rider form of `PQ1` (one half of `+into` and its sub-call, the need of the other half riding): the
  -- form of `+into` (`VwG.intoS`), the first `+past` with the need of the new part riding, `v` and the second
  -- `+past` with the need of the edited noun riding (`VwG.rideThen` twice; the twin of `cons_next`).  Nothing
  -- jumps to the block of `+into`, so nothing jumps to the two targets handed back, and (ENT-FAR) of the riders
  -- is free there (`EntFar.of_noJmp`).
  have hNJ3 : NoJmp s3 nexh.th.there := by
    rcases Pst.th_new with h | h
    · exact Pst.th_nojmp (NoJmp.of_ge ok2 h)
    · exact Pst.th_nojmp (by rw [h]; exact hNJo)
  have hNJ5 : NoJmp s5 nexFol.th.there := by
    rcases PQ3.th_new with h | h
    · exact PQ3.th_nojmp (NoJmp.of_ge Fh3.ok h)
    · exact PQ3.th_nojmp (by rw [h]; exact hNJ3)
  have hQv : Total.VwTodo → StOK s1 → GoalN s1 laz th →
      Total.VwG s1 s5 laz.ents th.there (flattenNeed laz.sure.ned) (nexFol.laz.ents ++ nexh.laz.ents)
        nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed nexh.laz.sure.ned) := fun hT _ _ => by
    have S12 := Total.VwG.intoS hok G hlax hkeys hSP1 h1
    have V23 := Pst.vw trivial hT ok2 Fh.goalN
    have A13 := Total.VwG.rideThen (nq := ⟨rcp, jmp0 o⟩) (R := don.ents) (Xr := flattenNeed don.sure.ned) S12 V23
      Fh.bo_le Fh.re_le Fh.entL Ft.entL (Fh.softWas G) (fun r hr => (Fh.regs r hr).1)
      (fun r hr => (Ft.regs r (Total.mem_sideRegs_lazy.1 hr)).1)
      (fun e he => (Ft.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2.lt ok2)
      (fun q hq hs e he heq => by
        have h0 := aHT ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)
          ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) heq.symm
        have h0' : HoonMap.get s2.sofp q.o = none := h0
        rw [h0'] at hs; cases hs)
      (fun r hr => ⟨(Ft.regs r (Total.mem_sideRegs_lazy.1 hr)).2,
        fun hm => ndht r hm r (Total.mem_sideRegs_lazy.1 hr) rfl⟩)
      (fun F _ => Total.EntFar.of_noJmp Pst.ok.sofp hNJ3.blk Pst.th_soft _)
    have A13' := A13.congrB (Eb' := don.ents ++ nexh.laz.ents)
      (gb' := flattenNeed don.sure.ned ++ flattenNeed nexh.laz.sure.ned)
      (fun e => by simp only [List.mem_append]; exact Or.comm) (fun r => by simp only [List.mem_append]; exact Or.comm)
    have V35 := PQ3.vw trivial hT Fh3.ok Ft3.goalN
    exact Total.VwG.rideThen (nq := ⟨don, nexh.th⟩) (R := nexh.laz.ents)
      (Xr := flattenNeed nexh.laz.sure.ned) A13' V35
      Ft3.bo_le Ft3.re_le Ft3.entL Fh3.entL (Ft3.softWas G) (fun r hr => (Ft3.regs r hr).1)
      (fun r hr => (Fh3.regs r (Total.mem_sideRegs_lazy.1 hr)).1)
      (fun e he => hlt3 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
      (fun q hq hs e he heq => by
        have h0 := hsh ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
          ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩) heq
        have h0' : HoonMap.get s3.sofp e.o = none := h0
        rw [← heq, h0'] at hs; cases hs)
      (fun r hr => ⟨(Fh3.regs r (Total.mem_sideRegs_lazy.1 hr)).2,
        fun hm => dHT r (Total.mem_sideRegs_lazy.1 hr) hm⟩)
      (fun F _ => Total.EntFar.of_noJmp PQ3.ok.sofp hNJ5.blk PQ3.th_soft _)
  obtain ⟨hp7, PP, gb, RUN⟩ := pair_tailN (gul := gul) env code hpre hE hEP rq q hq region PQ1
    hQv hNJ5
    (fun r hr => ⟨(Fh3.regs r hr).1, by have := (Fh3.regs r hr).2; omega⟩)
    Fh3.nodup
    (fun r hr => by rw [PQ3.cond_old r (Fh3.regs r hr).2]; exact Fh3.ncond r hr)
    (fun r hr => PQ3.defs r (Fh3.regs r hr).2 (fun h => dHT r hr h) (Fh3.once r hr))
    (fun r hr hr' => by
      rcases (PQ3.regs r hr').1 with h | h
      · have := (Fh3.regs r hr).2; omega
      · exact dHT r hr h)
    (fun x hx => ⟨(Fh3.ent x hx).1, eh5 x hx⟩)
    (fun x hx t ht => Fh3.ent_tag x hx t (by
      rcases ht with ht | ⟨p0, hp0, ht⟩
      · exact Or.inl (by rw [← PQ3.tags x.o (hlt3 x hx)]; exact ht)
      · rw [tr35 x hx] at hp0
        exact Or.inr ⟨p0, hp0, by rw [← PQ3.tags p0.o (Fh3.ok.lab_lt hp0)]; exact ht⟩))
    (fun o' ho' ⟨x, hx, p0, hp0, hb⟩ => by
      rw [tr35 x hx] at hp0
      refine Fh3.blk o' ho' ⟨x, hx, p0, hp0, ?_⟩
      rcases hb with hb | ⟨c', hc', hd⟩
      · exact Or.inl hb
      · obtain ⟨c, hc, _, _, _, hh, _⟩ := PQ3.req_old p0.o (Fh3.ok.lab_lt hp0) c' hc'
        exact Or.inr ⟨c, hc, by rw [← hh]; exact hd⟩)
    (fun x hx p0 hp0 => Fh3.lab_new x hx p0 (by rw [← tr35 x hx]; exact hp0))
    (fun x hx hlt hs => by
      exfalso
      rw [tr35 x hx, p32] at hs
      rcases (Pst.ent x hx).1 with h | ⟨e', he', h'⟩
      · have := Fh.bo_le; omega
      · rw [← h', oldX e' (List.mem_append_left _ he') (by omega)] at hs; cases hs)
    (fun x hx e he heq => by
      have h3 : HoonMap.get s3.sofp x.o = none := by
        rcases (PQ3.ent e he).1 with h | ⟨e2, he2, h2⟩
        · have := hlt3 x hx; omega
        · exact hsh x hx e2 he2 (heq.trans h2.symm)
      rw [tr35 x hx]; exact h3)
    Fh3.norm Fh3.keys Fh3.lax Fh3.normB gPE gQ hride hp5 h5 h6
    (fun h => absurd h (by
      have h1 := PQ3.th_new
      have h2 : s2.g.bo ≤ nexh.th.there ∨ nexh.th.there = o := Pst.th_new
      have b12 := bo_lt
      have b23 := Pst.bo_le
      omega))
    (fun q hq => PQ3.own.old.1 _ (hlt3 q hq) (Fh3.own.g.ent q hq))
    (fun q hq => PQ3.celKeep _ (hlt3 q hq) (Fh3.celG.entC q hq))
    (fun q hq => PQ3.parKeep _ (hlt3 q hq) (Fh3.celG.entP q hq)) Fh3.entReg
    (fun h => absurd h (by
      have h1 := PQ3.th_new
      have h2 : s2.g.bo ≤ nexh.th.there ∨ nexh.th.there = o := Pst.th_new
      have b12 := bo_lt
      have b23 := Pst.bo_le
      omega))
    (fun hG => by
      obtain ⟨g3h, _⟩ := Fh3.fam hG
      obtain ⟨g3t, _⟩ := Ft3.fam hG
      obtain ⟨g5, f35⟩ := PQ3.fam g3t
      have g := FamG.fly f35 g5.1 ⟨g3h.2.1, g3h.2.2⟩ (fun r hr => (Fh3.regs r hr).2)
        (fun e he => tr35 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
      exact ⟨g.2.1, g.2.2⟩)
  refine ⟨hp7, PP, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hNd hRA hLA hO hF hR hS
  obtain ⟨hFq, hFp⟩ := hF.ten
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) =
      tbind (nommA libT gul ans n w.trace subj q) fun t =>
        tbind (nommA libT gul ans n w.trace subj v) fun x =>
          match edit? axe x t with
          | Option.none => some (Tone.two w.trace)
          | some r => some (Tone.zero r) := by
    have e0 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) =
        if axe = 0 then some (Tone.two w.trace) else
        tbind (nommA libT gul ans n w.trace subj q) fun t =>
          tbind (nommA libT gul ans n w.trace subj v) fun x =>
            match edit? axe x t with
            | Option.none => some (Tone.two w.trace)
            | some r => some (Tone.zero r) := rfl
    rw [e0, if_neg (by omega)]
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hNd hRA hLA hO.pred hFp
    (fun r hr => (ridesOn_ten env.cod axe v q r.1 r.2.1 (hR r hr)).2) hSp
  have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s1.g.re := fun l hl => (hNd l hl).1
  -- the world, the riders and the needs of the two halves, in a state after `s1`
  have wold : ∀ (s' : GenSf TM) (X Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      WOld w s' (X :: Y :: rs.map (·.1)) := fun s' X Y hb hr hX hY => by
    refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
    obtain ⟨hyo, hyr⟩ := hW.frames y hy
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨hx0, hxl⟩ := hyr x hx
    refine ⟨by omega, fun l hl => ?_⟩
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl | hl
    · rw [hl]; intro hm
      rcases hX x hm with h | h
      · omega
      · exact hxl laz List.mem_cons_self h
    · rw [hl]; intro hm
      rcases hY x hm with h | h
      · omega
      · exact hxl laz List.mem_cons_self h
    · exact hxl l (List.mem_cons_of_mem _ hl)
  have needs : ∀ (s' : GenSf TM) (Y : Lazy LS), s1.g.bo ≤ s'.g.bo → s1.g.re ≤ s'.g.re →
      (∀ x ∈ lazyRegs Y, x < s'.g.re) → (∀ y ∈ entries (A 0) Y whole, y.o < s'.g.bo) →
      NeedsOK s' (Y :: rs.map (·.1)) := fun s' Y hb hr hY hYe l hl => by
    simp only [List.mem_cons] at hl
    rcases hl with hl | hl
    · rw [hl]; exact ⟨hY, hYe⟩
    · obtain ⟨hr', he⟩ := hNd l hl
      exact ⟨fun x hx => by have := hr' x hx; omega, fun y hy => by have := he y hy; omega⟩
  have apart : ∀ (X Y : Lazy LS) (vy : Noun) (fy : Form),
      (∀ x ∈ lazyRegs X, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) → (∀ x ∈ lazyRegs Y, s1.g.re ≤ x ∨ x ∈ lazyRegs laz) →
      (∀ x ∈ lazyRegs X, x ∉ lazyRegs Y) → RidersApart ((X, A 0, whole) :: (Y, vy, fy) :: rs) :=
    fun X Y vy fy hX hY hXY =>
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            exact hXY x hx hx'
          · rcases hX x hx with h | h
            · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
            · exact (List.pairwise_cons.1 hRA).1 a ha x h hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rcases hY x hx with h | h
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega
          · exact (List.pairwise_cons.1 hRA).1 a ha x h hx', (List.pairwise_cons.1 hRA).2⟩⟩
  cases hpv : nommA libT gul ans n w.trace subj q with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) = some (Tone.one x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) with
          | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | two x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) = some (Tone.two x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) with
          | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj v) fun x =>
          match edit? axe x vp with
          | Option.none => some (Tone.two w.trace)
          | some r => some (Tone.zero r)).isSome = true := hS
      have hSq := tbind_isSome _ _ hS2
      have hLA3 : LabApart s3 don (ridersE ((nexh.laz, vp, fP) :: rs) ++ w.frames) := by
        intro y hy hs e he heq
        have he' : e ∈ entries vp nexh.laz fP ++ (ridersE rs ++ w.frames) := by
          have h0 : ridersE ((nexh.laz, vp, fP) :: rs) = entries vp nexh.laz fP ++ ridersE rs := by
            simp [ridersE]
          rw [h0, List.append_assoc] at he; exact he
        rcases List.mem_append.1 he' with he1 | he1
        · obtain ⟨q', hq', ho', _⟩ := entries_o he1
          have h3 := hsh q' hq' y hy (ho'.trans heq)
          rw [ho', heq] at h3
          rw [h3] at hs; cases hs
        · have hlt : e.o < s1.g.bo := by
            rcases List.mem_append.1 he1 with he2 | he2
            · obtain ⟨r, hr, hre⟩ := List.mem_flatMap.1 he2
              obtain ⟨q', hq', ho', _⟩ := entries_o hre
              have := (hNd r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
              omega
            · exact (hW.frames e he2).1
          rw [p32, oldX y (List.mem_append_right _ hy) (by omega)] at hs; cases hs
      obtain ⟨fq, hE2⟩ := EQ w subj ((nexh.laz, vp, fP) :: rs) n fc
        (wold s3 don nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1))
        (needs s3 nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Fh3.regs x hx).2)
          (fun y hy => (Fh3.ent y hy).2.lt Fh3.ok))
        (apart don nexh.laz vp fP (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1)
          (fun x hx hx' => dHT x hx' hx))
        hLA3 hO.pred hFq (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ridesOn_of_rides env.cod v nexh.laz vp hrideh
          · exact (ridesOn_ten env.cod axe v q r.1 r.2.1 (hR r hr)).1) hSq
      have hE2' : RunSpec.blur (RunNexS (gul := gul) w s5 nexFol subj fc
            (riders nexFol.th.there ((nexh.laz, vp, fP) :: rs))) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj v with
            | some (Tone.zero vq) => KS (gul := gul) w s3 (CGoalL.next don nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)
            | r => r) := hE2
      cases hqv : nommA libT gul ans n w.trace subj v with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE2'
        cases tq with
        | one x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) = some (Tone.one x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) with
              | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | two x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) = some (Tone.two x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) with
              | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | zero vq =>
          -- the two needs at the block of `+into` are the need of the goal about the edited noun
          obtain ⟨bk, hbk, hpar⟩ := Fh3.th_blk
          have nlt : HoonMap.get s3.sofp nexh.th.there = none := Fh3.ok.not_label (by rw [hbk]; rfl)
          have st1 : KS (gul := gul) w s3 (CGoalL.next don nexh.th) vq fq ((nexh.laz, vp, fP) :: rs) =
              RunNexS (gul := gul) w s3 nexh vp fP (riders nexh.th.there ((don, vq, fq) :: rs)) :=
            RunS_swapN (gul := gul) w Fh3.ok Fh3.th_args nlt (unpM_lt Fh3.ok (by rw [hbk]; rfl)) Fh3.th_soft
              Ft3.keys Fh3.keys Ft3.nodup Fh3.nodup (fun r hr => (Ft3.regs r hr).2) (fun r hr => (Fh3.regs r hr).2)
              (fun q hq => hEP _ _ hp3 Fh3.ok (gt3 q hq)) (fun q hq => hEP _ _ hp3 Fh3.ok (gh3 q hq))
              (fun a ha b hb heq => by have := hsh b hb a ha heq.symm; rw [heq]; exact this)
              rs
              (wold s3 don nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Ft3.regs x hx).1)
                (fun x hx => (Fh3.regs x hx).1))
              (fun l hl => needs s3 nexh.laz Fh3.bo_le Fh3.re_le (fun x hx => (Fh3.regs x hx).2)
                (fun y hy => (Fh3.ent y hy).2.lt Fh3.ok) l (List.mem_cons_of_mem _ hl))
              (apart don nexh.laz vp fP (fun x hx => (Ft3.regs x hx).1) (fun x hx => (Fh3.regs x hx).1)
                (fun x hx hx' => dHT x hx' hx)) vq fq vp fP
          have st2 := past_run (gul := gul) (cod := env.cod) v ok2 P0 h2 w vp fP ((don, vq, fq) :: rs)
            (wold s2 rcp don Fh.bo_le Fh.re_le (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1))
            (needs s2 don Fh.bo_le Fh.re_le (fun x hx => (Ft.regs x hx).2)
              (fun y hy => (Ft.ent y hy).2.lt ok2))
            (apart rcp don vq fq (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1)
              (fun x hx hx' => ndht x hx x hx' rfl))
          obtain ⟨bk2, hbk2, _⟩ := Fh.th_blk
          have nlo : HoonMap.get s2.sofp (jmp0 o).there = none := ok2.not_label (by rw [hbk2]; rfl)
          have sw2 : RunS (gul := gul) w s2 (jmp0 o) (about vp o rcp fP ++ riders o ((don, vq, fq) :: rs)) =
              RunS (gul := gul) w s2 (jmp0 o) (about vq o don fq ++ riders o ((rcp, vp, fP) :: rs)) :=
            RunS_swapN (gul := gul) w ok2 Fh.th_args nlo (unpM_lt ok2 (by rw [hbk2]; rfl)) Fh.th_soft
              kh kt ndh ndt (fun r hr => (Fh.regs r hr).2) (fun r hr => (Ft.regs r hr).2)
              (fun q hq => hEP _ _ hp2 ok2 (gh2 q hq)) (fun q hq => hEP _ _ hp2 ok2 (gt2 q hq))
              aHT rs
              (wold s2 rcp don Fh.bo_le Fh.re_le (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1))
              (fun l hl => needs s2 don Fh.bo_le Fh.re_le (fun x hx => (Ft.regs x hx).2)
                (fun y hy => (Ft.ent y hy).2.lt ok2) l (List.mem_cons_of_mem _ hl))
              (apart rcp don vq fq (fun x hx => (Fh.regs x hx).1) (fun x hx => (Ft.regs x hx).1)
                (fun x hx hx' => ndht x hx x hx' rfl)) vp fP vq fq
          have hch : KS (gul := gul) w s3 (CGoalL.next don nexh.th) vq fq ((nexh.laz, vp, fP) :: rs) =
              RunS (gul := gul) w s2 (jmp0 o) (riders o ((don, vq, fq) :: (rcp, vp, fP) :: rs)) := by
            rw [st1, st2]
            show RunS (gul := gul) w s2 (jmp0 o) (about vp o rcp fP ++ riders o ((don, vq, fq) :: rs)) = _
            rw [sw2, ← riders_cons]
          cases hedt : edit? axe vq vp with
          | none =>
            -- the edited noun has no part at the axis: the block of `+into` crashes, as the edit does
            have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) = some (Tone.two w.trace) := by
              rw [hn2, hpv, hqv]
              show (match edit? axe vq vp with
                | Option.none => some (Tone.two w.trace)
                | some r => some (Tone.zero r)) = _
              rw [hedt]
            refine ⟨f, ?_⟩
            show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) with
                | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f rs
                | r => r)
            rw [e2]
            refine (hE1.trans hE2').trans ?_
            show RunSpec.blur (KS (gul := gul) w s3 (CGoalL.next don nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)) =
              RunSpec.blur (some (Tone.two w.trace))
            rw [hch, crash2 w vq vp fq fP rs hedt]
          | some xn =>
            have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) = some (Tone.zero xn) := by
              rw [hn2, hpv, hqv]
              show (match edit? axe vq vp with
                | Option.none => some (Tone.two w.trace)
                | some r => some (Tone.zero r)) = _
              rw [hedt]
            obtain ⟨f', st3⟩ := run2 w xn vq vp fq fP rs hedt hW hNd hRA hLA
            refine ⟨f', ?_⟩
            show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n10 axe v q) with
                | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next laz th) u f' rs
                | r => r)
            rw [e2]
            refine (hE1.trans hE2').trans ?_
            show RunSpec.blur (KS (gul := gul) w s3 (CGoalL.next don nexh.th) vq fq ((nexh.laz, vp, fP) :: rs)) =
              RunSpec.blur (KS (gul := gul) w s1 (CGoalL.next laz th) xn f' rs)
            rw [hch, st3, riders_cons]
            first | rfl | done

end Formalization.SkaModel.RunSpec
