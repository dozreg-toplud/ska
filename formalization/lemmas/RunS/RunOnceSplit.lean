import lemmas.RunS.RunIntoSoft
import lemmas.RunS.RunOnceOps

/-! # (ONCE) of `+split` and `+into`: the function form (track W, run two, 2026-12-23)

The ops that a walk of `+split` or of `+into` puts in front of the blocks define each register once, in the
form `FrontO` (`RunOnceOps.lean`): one function `K` of the label, the blocks of the state after are those of
the state before with `K x` in front, the destinations of `K x` are distinct inside a block and across blocks.
The destinations are registers of the needs taken apart (for `+into` also registers that the walk made) and
none of the registers of the needs handed back.

1. `MustL.nodupDst`, `SplitL.nodupDst`, `IntoL.nodupDst`, `SplitN.nodupDst`, `IntoN.nodupDst`: the destinations
   of the ops of the relations of `+must-at`, `+split-need`, `+into-need` are distinct.  What the destinations
   are is `SplitL.dfs`, `IntoL.dfs`, `SplitN.dfs`, `IntoN.dfs`, which were there.
2. `split_step_once`, `into_step_once`, `softSplit_once`, `softInto_once`: one step of a walk.
3. `SplW.once`, `IntW.once`: **the walks**, under the hypotheses of `SplW.nodef`, `IntW.nodef`.
4. `split_once`, `into_once`: `+split`, `+into` of the model, under the hypotheses of `split_defs`, `into_defs`
   (without `laxOK`), from the state with the block of the hop (`hopS s nex.th`), as `SplW.frontD` is used.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The destinations of the ops of the relations are distinct -/

theorem mem_opDsts {K : List Pole} {d : Nat} (h : d ∈ opDsts K) : ∃ p ∈ K, Opt.aliasDst p = some d :=
  List.mem_filterMap.1 h

/-- `+must-at`: the ops of `+lax-whole` write the registers of the `%lax` need, each once. -/
theorem MustL.nodupDst {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) : (opDsts Kh).Nodup := by
  cases M with
  | both _ _ _ => exact List.nodup_nil
  | this _ => exact List.nodup_nil
  | pair _ _ _ _ => exact List.nodup_nil
  | none _ _ => exact List.nodup_nil
  | lax g r h t w hw => rw [opDsts_laxWhole]; exact nodup_laxDst hnd

/-- `+split-need`: the own register of the need, and for a `%both` the registers of its `%lax` halves. -/
theorem SplitL.nodupDst {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < N) : (opDsts K).Nodup := by
  cases S with
  | pair _ _ => exact List.nodup_nil
  | none => exact List.nodup_nil
  | this r h t hh ht hne => exact nodup_one r
  | @both r h t nh' nt' hr tr Kh Kt mh mt hne =>
    have hnd' : (r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    obtain ⟨hr1, hnd2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨nH, nT, hdis⟩ := List.nodup_append.1 hnd2
    have hrH : ∀ z ∈ flattenNeed h, z < N := fun z hz => hreg z (by simp [flattenNeed, hz])
    have hrT : ∀ z ∈ flattenNeed t, z < N := fun z hz => hreg z (by simp [flattenNeed, hz])
    have inH : ∀ d ∈ opDsts Kh, d ∈ flattenNeed h := fun d hd => by
      obtain ⟨p, hp, hpd⟩ := mem_opDsts hd
      exact (mh.dfs hrH p hp d hpd).1
    have inT : ∀ d ∈ opDsts Kt, d ∈ flattenNeed t := fun d hd => by
      obtain ⟨p, hp, hpd⟩ := mem_opDsts hd
      exact (mt.dfs hrT p hp d hpd).1
    show (r :: opDsts (Kt ++ Kh)).Nodup
    rw [opDsts_append]
    refine List.nodup_cons.2 ⟨fun hm => ?_,
      List.nodup_append.2 ⟨mt.nodupDst nT, mh.nodupDst nH, fun a ha b hb e => ?_⟩⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact hr1 (List.mem_append_right _ (inT r hm))
      · exact hr1 (List.mem_append_left _ (inH r hm))
    · exact hdis b (inH b hb) a (inT a ha) e.symm
  | lax g r h t =>
    have hnd' : (g :: r :: (flattenNeed nh ++ flattenNeed nt)).Nodup := hnd
    obtain ⟨hg1, _⟩ := List.nodup_cons.1 hnd'
    show [g, r].Nodup
    exact List.nodup_cons.2 ⟨fun hm => hg1 (List.mem_cons.2 (Or.inl (List.mem_singleton.1 hm))), nodup_one r⟩

/-- `+split-need` on a need with no `%lax`: at most one op. -/
theorem SplitN.nodupDst {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K) :
    (opDsts K).Nodup := by
  cases S with
  | pair _ _ => exact List.nodup_nil
  | none => exact List.nodup_nil
  | this r h t _ _ _ => exact nodup_one r
  | both r h t hr tr nh nt _ _ => exact nodup_one r

/-- `+into-need`: a step writes registers of its need and none of its halves; the steps below it write registers
of one half or registers made after the step. -/
theorem IntoL.nodupDst : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    (opDsts (C ++ Mu)).Nodup := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 => intro _ _; exact List.nodup_nil
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    intro hnd hreg
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hcont : (flattenNeed (if hb then nh else nt)).Nodup ∧
        (∀ z ∈ flattenNeed (if hb then nh else nt), z < N1) ∧
        (∀ z ∈ flattenNeed (if hb then nh else nt), z ∈ flattenNeed nh ++ flattenNeed nt) := by
      cases hb
      · exact ⟨n2, fun z hz => hregs z (List.mem_append_right _ hz), fun z hz => List.mem_append_right _ hz⟩
      · exact ⟨n1, fun z hz => hregs z (List.mem_append_left _ hz), fun z hz => List.mem_append_left _ hz⟩
    obtain ⟨c1, c2, c4⟩ := hcont
    have hperm : (opDsts ((C ++ c) ++ (Mu ++ mm))).Perm (opDsts (C ++ Mu) ++ opDsts (c ++ mm)) := by
      simp only [opDsts, List.filterMap_append]
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]
      omega
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨ih c1 c2, S.nodupDst hnd hreg, fun a ha b hb' e => ?_⟩
    obtain ⟨p, hp, hpd⟩ := mem_opDsts ha
    obtain ⟨q, hq, hqd⟩ := mem_opDsts hb'
    obtain ⟨g1, _, _⟩ := I.dfs c1 c2 p hp a hpd
    obtain ⟨g2, g3⟩ := S.dfs hnd hreg q hq b hqd
    have hbN := hreg b g2
    rcases g1 with g1 | g1
    · exact g3 (by rw [← e]; exact c4 a g1)
    · omega

/-- `+into-need` on a need with no `%lax`. -/
theorem IntoN.nodupDst : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    noLax ned = true → (opDsts K).Nodup := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ _ _; exact List.nodup_nil
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hnd hreg hnl
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hon : (flattenNeed (if h then nh else nt)).Nodup := by cases h <;> simp [n1, n2]
    have hl1 : noLax (if h then nh else nt) = true := by cases h <;> simp [l1, l2]
    have hon3 : ∀ z ∈ flattenNeed (if h then nh else nt), z < N1 ∧ z ∈ flattenNeed nh ++ flattenNeed nt := by
      intro z hz
      cases h
      · exact ⟨(hregs z (List.mem_append_right _ hz)).1, List.mem_append_right _ hz⟩
      · exact ⟨(hregs z (List.mem_append_left _ hz)).1, List.mem_append_left _ hz⟩
    have hreg1 : ∀ r ∈ flattenNeed (if h then nh else nt), r < N1 := fun r hr => (hon3 r hr).1
    rw [opDsts_append, List.nodup_append]
    refine ⟨ih hon hreg1 hl1, S.nodupDst, fun a ha b hb e => ?_⟩
    obtain ⟨p, hp, hpd⟩ := mem_opDsts ha
    obtain ⟨q, hq, hqd⟩ := mem_opDsts hb
    obtain ⟨g1, _, _, _⟩ := I.dfs hon hreg1 hl1 p hp a hpd
    obtain ⟨g2, g3⟩ := S.dfs hnd hreg q hq b hqd
    have hbN := hreg b g2
    rcases g1 with g1 | g1
    · exact g3 (by rw [← e]; exact (hon3 a g1).2)
    · omega

/-! ## 2. One step of a walk -/

/-- Ops in front of one block, with distinct destinations in `D`. -/
theorem frontO_at1 {D : Nat → Prop} {o : Nat} {K : List Pole} {g g' : Gen TM}
    (P : Prep (fun x => if x = o then K else []) g g') (hn : (opDsts K).Nodup) (hD : ∀ d ∈ opDsts K, D d) :
    FrontO D g g' := by
  have key : ∀ (z r : Nat), r ∈ opDsts (if z = o then K else []) → z = o ∧ r ∈ opDsts K := by
    intro z r hz
    by_cases e : z = o
    · rw [if_pos e] at hz; exact ⟨e, hz⟩
    · rw [if_neg e] at hz; exact (List.not_mem_nil hz).elim
  refine ⟨fun x => if x = o then K else [], P.blocks, fun x => ?_, fun x y r hx hy => ?_,
    fun x d hx => hD d (key x d hx).2⟩
  · show (opDsts (if x = o then K else [])).Nodup
    by_cases e : x = o
    · rw [if_pos e]; exact hn
    · rw [if_neg e]; exact List.nodup_nil
  · rw [(key x r hx).1, (key y r hy).1]

/-- **(ONCE) of one step of `+split`** at a block: the ops write registers of the need, each once, and none of
the registers of the halves. -/
theorem split_step_once {sur sh st : Sure LS} {o : Nat} {g gb : Gen TM} (hd : g.drop = false)
    (hs : splitSure sur o g = some ((sh, st), gb))
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    FrontO (fun d => d ∈ flattenNeed sur.ned ∧ d ∉ flattenNeed sh.ned ++ flattenNeed st.ned) g gb := by
  obtain ⟨_, hn⟩ := splitSure_some hs
  obtain ⟨K, S, P0, _, _, _⟩ := splitNeed_specL hn hd hnd hlt
  exact frontO_at1 P0 (S.nodupDst hnd hlt) (fun d hd' => by
    obtain ⟨p, hp, hpd⟩ := mem_opDsts hd'
    exact S.dfs hnd hlt p hp d hpd)

/-- **(ONCE) of one step of `+into`** at a block: the ops write registers of the need or registers that the
step made, each once, and none of the registers of the two needs handed back. -/
theorem into_step_once {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g gb : Gen TM} (hd : g.drop = false)
    (hs : intoSure axe sur o g = some ((sd, sr), gb))
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    FrontO (fun d => (d ∈ flattenNeed sur.ned ∨ g.re ≤ d) ∧ d < gb.re ∧
      d ∉ flattenNeed sd.ned ++ flattenNeed sr.ned) g gb := by
  obtain ⟨lr, _, _, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hd hnd hlt
  exact frontO_at1 P0 (I.nodupDst hnd hlt) (fun d hd' => by
    obtain ⟨p, hp, hpd⟩ := mem_opDsts hd'
    show (d ∈ flattenNeed sur.ned ∨ g.re ≤ d) ∧ d < gb.re ∧ d ∉ flattenNeed sd.ned ++ flattenNeed sr.ned
    rw [enr]
    exact I.dfs hnd hlt p hp d hpd)

/-- **(ONCE) of `+soft-split`**: the ops stand in front of the block of the bond. -/
theorem softSplit_once {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    FrontO (fun d => d ∈ flattenNeed e.sure.ned ∧
      d ∉ (bh ++ bt).flatMap fun b => flattenNeed b.sure.ned) s.g s'.g := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, sh, st, g1, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, hcut⟩ :=
    softSplit_gate h hd hnl hnd hreg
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
  have e4' : s'.g.blocks = s3.g.blocks := by
    have h1 := (mkPiece_st e4).2.1
    rw [h1]
  have e3' : s3.g.blocks = g1.blocks := by
    have h1 := (mkPiece_st e3).2.1
    rw [h1]
  refine (frontO_at1 hprep S.nodupDst (fun d hd' => ?_)).congr rfl (e4'.trans e3')
  obtain ⟨q, hq, hqd⟩ := mem_opDsts hd'
  obtain ⟨h1, h2⟩ := S.dfs hnd hreg q hq d hqd
  refine ⟨h1, fun hm => ?_⟩
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hm
  rcases List.mem_append.1 hb with hb | hb
  · rw [hsh b hb] at hxb; exact h2 (List.mem_append_left _ hxb)
  · rw [hst b hb] at hxb; exact h2 (List.mem_append_right _ hxb)

/-- **(ONCE) of `+soft-into`**: the ops stand in front of the block of the bond. -/
theorem softInto_once {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    FrontO (fun d => (d ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ d) ∧ d < s'.g.re ∧
      d ∉ (bh ++ bt).flatMap fun b => flattenNeed b.sure.ned) s.g s'.g := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, g1, K, Lf, hg, ha, hprep, hmk, hPl, hperm, hK, hLf, hcut, hcrash, hNP, nd, sibs, I, hLn⟩ :=
    softInto_gate h hok hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsure⟩ :=
    mk_ok hok hg hprep (fun q hq x hx => (hK q hq x hx).1) I.pure hmk hPl hperm
  have hre : s'.g.re = g1.re := by rw [hgg]
  have eb : s'.g.blocks = g1.blocks := by rw [hgg]
  refine (frontO_at1 hprep (I.nodupDst hnd hreg hnl) (fun d hd' => ?_)).congr rfl eb
  obtain ⟨q, hq, hqd⟩ := mem_opDsts hd'
  obtain ⟨h1, h2, h3, h4⟩ := I.dfs hnd hreg hnl q hq d hqd
  refine ⟨h1, by rw [hre]; exact h2, fun hm => ?_⟩
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hm
  obtain ⟨y, hy, ey⟩ := hsure b hb
  rw [ey] at hxb
  rcases hLn y hy with e1 | e1 | ⟨y', hy', e1⟩
  · rw [e1] at hxb; exact h3 hxb
  · rw [e1] at hxb; cases hxb
  · rw [e1] at hxb; exact h4 y' hy' hxb

/-! ## 3. The walks -/

set_option maxHeartbeats 1600000 in
/-- **(ONCE) of a walk of `+split`**, in the function form: one function of ops for all its steps, the
destinations distinct inside a block and across blocks, each a register of a need of the walk and none of the
halves.  The hypotheses are those of `SplW.nodef`. -/
theorem SplW.once : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    (∀ t ∈ T, HoonMap.get s.soft t.o = none) →
    s.g.re ≤ s'.g.re ∧ (∀ t ∈ T, ∀ z ∈ t.nregs, s.g.re ≤ z ∨ z ∈ t.regs) ∧
    FrontO (fun d => d ∈ T.flatMap Wst.regs ∧ d ∉ T.flatMap Wst.nregs) s.g s'.g
  | [], s, s', M, hok, _, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨Nat.le_refl _, fun t ht => (by cases ht), FrontO.refl _ _⟩
  | t :: T, s, s', M, hok, hnd, hlt, hnc, hT, hlabs, hpc, hPl, hNb => by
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
    have key : ∀ (s1 : GenSf TM), SplW s1 s' T → StOK s1 → s1.g.cond = s.g.cond → s.g.bo ≤ s1.g.bo →
        s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → l ≠ t.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ z ∈ t.nregs, s.g.re ≤ z ∨ z ∈ t.regs) →
        FrontO (fun d => d ∈ t.regs ∧ d ∉ t.nregs) s.g s1.g →
        s.g.re ≤ s'.g.re ∧ (∀ t' ∈ t :: T, ∀ z ∈ t'.nregs, s.g.re ≤ z ∨ z ∈ t'.regs) ∧
        FrontO (fun d => d ∈ (t :: T).flatMap Wst.regs ∧ d ∉ (t :: T).flatMap Wst.nregs) s.g s'.g := by
      intro s1 rest hok1 hc1 hb1 hr1 hso1 hsp hreg1 hstep
      obtain ⟨hr2, rNT, fT⟩ := SplW.once T rest hok1 nd2 (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hs => hpc t' (List.mem_cons_of_mem _ ht') (by
          rw [← hsp t'.o (hT t' (List.mem_cons_of_mem _ ht'))
            (fun e => hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩))]
          exact hs))
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hso1]; exact hc))
        (fun t' ht' => by rw [hso1]; exact hNb t' (List.mem_cons_of_mem _ ht'))
      refine ⟨Nat.le_trans hr1 hr2, fun t' ht' z hz => ?_,
        (hstep.trans fT (fun d a b => nd3 d a.1 d b.1 rfl)).mono (fun d hd => ?_)⟩
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · exact hreg1 z hz
        · exact (rNT t' ht' z hz).imp_left (fun h => Nat.le_trans hr1 h)
      · show d ∈ t.regs ++ T.flatMap Wst.regs ∧ d ∉ t.nregs ++ T.flatMap Wst.nregs
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨List.mem_append_left _ h1, fun hm => ?_⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact h2 hm
          · obtain ⟨t2, ht2, hx2⟩ := List.mem_flatMap.1 hm
            rcases rNT t2 ht2 d hx2 with h3 | h3
            · have := hlt1 d h1; omega
            · exact nd3 d h1 d (List.mem_flatMap.2 ⟨t2, ht2, h3⟩) rfl
        · refine ⟨List.mem_append_right _ h1, fun hm => ?_⟩
          rcases List.mem_append.1 hm with hm | hm
          · rcases hreg1 d hm with h3 | h3
            · have := hlt2 d h1; omega
            · exact nd3 d h3 d h1 rfl
          · exact h2 hm
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      obtain ⟨hok1, hcd, hbo, hre, hrg, _⟩ := split_step_nodef hok step nd1 hlt1 hnc1
        (hNb (⟨o, sur, hs, ts⟩ : Wst) (by simp)) (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      have hsub : ∀ z ∈ (⟨o, sur, hs, ts⟩ : Wst).nregs, z ∈ flattenNeed sh.ned ++ flattenNeed st.ned := by
        intro z hz
        have hz' : z ∈ (hs ++ ts).flatMap (fun b => flattenNeed b.2.ned) := hz
        rw [List.flatMap_append] at hz'
        rcases List.mem_append.1 hz' with hz' | hz'
        · rcases hh with rfl | ⟨_, rfl⟩
          · exact List.mem_append_left _ (by simpa using hz')
          · simp at hz'
        · rcases ht with rfl | ⟨_, rfl⟩
          · exact List.mem_append_right _ (by simpa using hz')
          · simp at hz'
      exact key ⟨gb, s.soft, s.sofp⟩ rest hok1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun z hz => (hrg z (hsub z hz)).symm)
        ((split_step_once hok.nodrop step nd1 hlt1).mono (fun d hd => ⟨hd.1, fun hm => hd.2 (hsub d hm)⟩))
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnl : noLax e.sure.ned = true :=
        hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl
      obtain ⟨p, hp, hok1, hso, hcd, hbo, hre, _, hsp, _, _, _, hrg, _, _, _⟩ :=
        softSplit_st step hok hnl nd1 hlt1 hnc1
      have enr : (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst).nregs =
          (bh ++ bt).flatMap (fun b => flattenNeed b.sure.ned) := by
        simp [Wst.nregs, entKeys, List.flatMap_append, List.flatMap_map]
      exact key s1 rest hok1 hcd hbo hre hso hsp (fun z hz => by
          rw [enr] at hz
          obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.1 hz
          exact ((hrg b hb z hzb).2).symm)
        ((softSplit_once step hok.nodrop hnl nd1 hlt1).mono
          (fun d hd => ⟨hd.1, fun hm => hd.2 (by rw [← enr]; exact hm)⟩))

set_option maxHeartbeats 1600000 in
/-- **(ONCE) of a walk of `+into`**, in the function form: one function of ops for all its steps, the
destinations distinct inside a block and across blocks, each a register of a need of the walk or a register
that the walk made, and none of the registers of the needs handed back.  The hypotheses are those of
`IntW.nodef`. -/
theorem IntW.once {axe : Nat} : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    (∀ t ∈ T, HoonMap.get s.soft t.o = none) →
    s.g.re ≤ s'.g.re ∧ (∀ t ∈ T, ∀ z ∈ t.nregs, z < s'.g.re ∧ (s.g.re ≤ z ∨ z ∈ t.regs)) ∧
    FrontO (fun d => (d ∈ T.flatMap Wst.regs ∨ s.g.re ≤ d) ∧ d < s'.g.re ∧ d ∉ T.flatMap Wst.nregs) s.g s'.g
  | [], s, s', M, hok, _, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨Nat.le_refl _, fun t ht => (by cases ht), FrontO.refl _ _⟩
  | t :: T, s, s', M, hok, hnd, hlt, hnc, hT, hlabs, hpc, hPl, hNb => by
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
    have key : ∀ (s1 : GenSf TM), IntW axe s1 s' T → StOK s1 → s1.g.cond = s.g.cond → s.g.bo ≤ s1.g.bo →
        s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → l ≠ t.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ z ∈ t.nregs, z < s1.g.re ∧ (s.g.re ≤ z ∨ z ∈ t.regs)) →
        FrontO (fun d => (d ∈ t.regs ∨ s.g.re ≤ d) ∧ d < s1.g.re ∧ d ∉ t.nregs) s.g s1.g →
        s.g.re ≤ s'.g.re ∧ (∀ t' ∈ t :: T, ∀ z ∈ t'.nregs, z < s'.g.re ∧ (s.g.re ≤ z ∨ z ∈ t'.regs)) ∧
        FrontO (fun d => (d ∈ (t :: T).flatMap Wst.regs ∨ s.g.re ≤ d) ∧ d < s'.g.re ∧
          d ∉ (t :: T).flatMap Wst.nregs) s.g s'.g := by
      intro s1 rest hok1 hc1 hb1 hr1 hso1 hsp hreg1 hstep
      obtain ⟨hr2, rNT, fT⟩ := IntW.once T rest hok1 nd2 (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hs => hpc t' (List.mem_cons_of_mem _ ht') (by
          rw [← hsp t'.o (hT t' (List.mem_cons_of_mem _ ht'))
            (fun e => hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩))]
          exact hs))
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hso1]; exact hc))
        (fun t' ht' => by rw [hso1]; exact hNb t' (List.mem_cons_of_mem _ ht'))
      refine ⟨Nat.le_trans hr1 hr2, fun t' ht' z hz => ?_,
        (hstep.trans fT (fun d a b => ?_)).mono (fun d hd => ?_)⟩
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · exact ⟨Nat.lt_of_lt_of_le (hreg1 z hz).1 hr2, (hreg1 z hz).2⟩
        · exact ⟨(rNT t' ht' z hz).1, (rNT t' ht' z hz).2.imp_left (fun h => Nat.le_trans hr1 h)⟩
      · obtain ⟨a1, a2, _⟩ := a
        obtain ⟨b1, _, _⟩ := b
        rcases b1 with b1 | b1
        · rcases a1 with a1 | a1
          · exact nd3 d a1 d b1 rfl
          · have := hlt2 d b1; omega
        · omega
      · show (d ∈ t.regs ++ T.flatMap Wst.regs ∨ s.g.re ≤ d) ∧ d < s'.g.re ∧
          d ∉ t.nregs ++ T.flatMap Wst.nregs
        rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · refine ⟨h1.imp_left (fun h => List.mem_append_left _ h), by omega, fun hm => ?_⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact h3 hm
          · obtain ⟨t2, ht2, hx2⟩ := List.mem_flatMap.1 hm
            rcases (rNT t2 ht2 d hx2).2 with h4 | h4
            · omega
            · have h5 : d ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t2, ht2, h4⟩
              rcases h1 with h1 | h1
              · exact nd3 d h1 d h5 rfl
              · have := hlt2 d h5; omega
        · refine ⟨h1.elim (fun h => Or.inl (List.mem_append_right _ h)) (fun h => Or.inr (by omega)), h2,
            fun hm => ?_⟩
          rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨h4, h5⟩ := hreg1 d hm
            rcases h1 with h1 | h1
            · rcases h5 with h5 | h5
              · have := hlt2 d h1; omega
              · exact nd3 d h5 d h1 rfl
            · omega
          · exact h3 hm
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      obtain ⟨hok1, hcd, hbo, hre, hrg, _⟩ := into_step_nodef hok step nd1 hlt1 hnc1
        (hNb (⟨o, sur, hs, ts⟩ : Wst) (by simp)) (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      have hsub : ∀ z ∈ (⟨o, sur, hs, ts⟩ : Wst).nregs, z ∈ flattenNeed sh.ned ++ flattenNeed st.ned := by
        intro z hz
        have hz' : z ∈ (hs ++ ts).flatMap (fun b => flattenNeed b.2.ned) := hz
        rw [List.flatMap_append] at hz'
        rcases List.mem_append.1 hz' with hz' | hz'
        · rcases hh with rfl | ⟨_, rfl⟩
          · exact List.mem_append_left _ (by simpa using hz')
          · simp at hz'
        · rcases ht with rfl | ⟨_, rfl⟩
          · exact List.mem_append_right _ (by simpa using hz')
          · simp at hz'
      exact key ⟨gb, s.soft, s.sofp⟩ rest hok1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun z hz => ⟨(hrg z (hsub z hz)).1, (hrg z (hsub z hz)).2.symm⟩)
        ((into_step_once hok.nodrop step nd1 hlt1).mono
          (fun d hd => ⟨hd.1, hd.2.1, fun hm => hd.2.2 (hsub d hm)⟩))
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnl : noLax e.sure.ned = true :=
        hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl
      obtain ⟨p, hp, hok1, hso, hcd, hbo, hre, _, hsp, _, _, _, hrg, _, _, _⟩ :=
        softInto_st step hok hnl nd1 hlt1 hnc1
      have enr : (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst).nregs =
          (bh ++ bt).flatMap (fun b => flattenNeed b.sure.ned) := by
        simp [Wst.nregs, entKeys, List.flatMap_append, List.flatMap_map]
      exact key s1 rest hok1 hcd hbo hre hso hsp (fun z hz => by
          rw [enr] at hz
          obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.1 hz
          exact ⟨(hrg b hb z hzb).1, ((hrg b hb z hzb).2).symm⟩)
        ((softInto_once step hok hnl nd1 hlt1).mono
          (fun d hd => ⟨hd.1, hd.2.1, fun hm => hd.2.2 (by rw [← enr]; exact hm)⟩))

/-! ## 4. `+split` and `+into` of the model -/

set_option maxHeartbeats 1600000 in
/-- **(ONCE) of `+split`**, from the state with the block of the hop: the ops in front of the blocks write
registers of the need that is split, each once, and none of the registers of the halves.  The hypotheses are
those of `split_defs`, without `laxOK`. -/
theorem split_once {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    s.g.re ≤ s'.g.re ∧
    FrontO (fun d => d ∈ lazyRegs nex.laz ∧ d ∉ lazyRegs hed ++ lazyRegs tel) (hopS s nex.th).g s'.g := by
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := splitLS_splW h hok
  clear h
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
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hlabsT : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (·.o)).Nodup := by
    have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  have hEntH : ∀ (v : Noun) (f : Form), entries v hed f =
      T.flatMap (fun t => t.hs.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k2, List.map_flatMap]
  have hEntT : ∀ (v : Noun) (f : Form), entries v tel f =
      T.flatMap (fun t => t.ts.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k3, List.map_flatMap]
  have hperm : ∀ (x y : Noun) (fh ft : Form), (about x s.g.bo hed fh ++ about y s.g.bo tel ft).Perm
      (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) := by
    intro x y fh ft
    rw [about_eq, about_eq, hEntH, hEntT, List.flatMap_cons]
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ (perm_flatMap_append _ _ T)))
  have hNR : ∀ (x y : Noun) (fh ft : Form), regsOf (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) =
      ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs := by
    intro x y fh ft
    rw [regsOf_flatMap]
    exact flatMap_congr_mem (fun t _ => regsOf_newsW x y fh ft t)
  have hPerm : (lazyRegs hed ++ lazyRegs tel).Perm (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs) := by
    rw [← hNR (A 0) (A 0) whole whole, ← regsOf_about (A 0) s.g.bo hed whole,
      ← regsOf_about (A 0) s.g.bo tel whole, ← regsOf_append]
    exact perm_regsOf (hperm (A 0) (A 0) whole whole)
  obtain ⟨hreM, rN, fO⟩ := SplW.once ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1
    (by rw [hTr]; exact G.nodup)
    (fun x hx => G.regs x (by rw [← hTr]; exact hx))
    (fun x hx => G.ncond x (by rw [← hTr]; exact hx))
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hTlt t ht))
    hlabsT
    (fun t ht hs => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have hs' : (HoonMap.get s.sofp s.g.bo).isSome = true := hs
        rw [hbo_no] at hs'; cases hs'
      · obtain ⟨p, hp⟩ := isSome_get hs
        have hp' : HoonMap.get s.sofp t.o = some p := hp
        obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp t.o p hp')
        exact (hSP _ (hTq t ht) p hp' c0 hc0).1)
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · exact ⟨(G.own.ent _ (hTq t ht) o' c hc).2.1.symm, (G.own.ent _ (hTq t ht) o' c hc).1.symm⟩)
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hok.soft_none (Nat.le_refl _)
      · exact EntAt.soft_none hok (G.ent _ (hTq t ht)))
  refine ⟨hreM, fO.mono (fun d hd => ⟨by rw [← hTr]; exact hd.1, fun hm => hd.2 (hPerm.mem_iff.1 hm)⟩)⟩

set_option maxHeartbeats 1600000 in
/-- **(ONCE) of `+into`**, from the state with the block of the hop: the ops in front of the blocks write
registers of the need that is edited or registers that the arm made, each once, and none of the registers of
the two needs handed back.  The hypotheses are those of `into_defs`, without `laxOK`. -/
theorem into_once {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    s.g.re ≤ s'.g.re ∧
    FrontO (fun d => (d ∈ lazyRegs nex.laz ∨ s.g.re ≤ d) ∧ d < s'.g.re ∧
      d ∉ lazyRegs hed ++ lazyRegs tel) (hopS s nex.th).g s'.g := by
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := intoLS_intW h hok
  clear h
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
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hlabsT : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (·.o)).Nodup := by
    have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  have hEntH : ∀ (v : Noun) (f : Form), entries v hed f =
      T.flatMap (fun t => t.hs.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k2, List.map_flatMap]
  have hEntT : ∀ (v : Noun) (f : Form), entries v tel f =
      T.flatMap (fun t => t.ts.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k3, List.map_flatMap]
  have hperm : ∀ (x y : Noun) (fh ft : Form), (about x s.g.bo hed fh ++ about y s.g.bo tel ft).Perm
      (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) := by
    intro x y fh ft
    rw [about_eq, about_eq, hEntH, hEntT, List.flatMap_cons]
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ (perm_flatMap_append _ _ T)))
  have hNR : ∀ (x y : Noun) (fh ft : Form), regsOf (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) =
      ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs := by
    intro x y fh ft
    rw [regsOf_flatMap]
    exact flatMap_congr_mem (fun t _ => regsOf_newsW x y fh ft t)
  have hPerm : (lazyRegs hed ++ lazyRegs tel).Perm (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs) := by
    rw [← hNR (A 0) (A 0) whole whole, ← regsOf_about (A 0) s.g.bo hed whole,
      ← regsOf_about (A 0) s.g.bo tel whole, ← regsOf_append]
    exact perm_regsOf (hperm (A 0) (A 0) whole whole)
  obtain ⟨hreM, rN, fO⟩ := IntW.once ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1
    (by rw [hTr]; exact G.nodup)
    (fun x hx => G.regs x (by rw [← hTr]; exact hx))
    (fun x hx => G.ncond x (by rw [← hTr]; exact hx))
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hTlt t ht))
    hlabsT
    (fun t ht hs => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have hs' : (HoonMap.get s.sofp s.g.bo).isSome = true := hs
        rw [hbo_no] at hs'; cases hs'
      · obtain ⟨p, hp⟩ := isSome_get hs
        have hp' : HoonMap.get s.sofp t.o = some p := hp
        obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp t.o p hp')
        exact (hSP _ (hTq t ht) p hp' c0 hc0).1)
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · exact ⟨(G.own.ent _ (hTq t ht) o' c hc).2.1.symm, (G.own.ent _ (hTq t ht) o' c hc).1.symm⟩)
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hok.soft_none (Nat.le_refl _)
      · exact EntAt.soft_none hok (G.ent _ (hTq t ht)))
  refine ⟨hreM, fO.mono (fun d hd =>
    ⟨hd.1.imp_left (fun h1 => by rw [← hTr]; exact h1), hd.2.1, fun hm => hd.2.2 (hPerm.mem_iff.1 hm)⟩)⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.SplW.once
#print axioms Formalization.SkaModel.RunSpec.IntW.once
#print axioms Formalization.SkaModel.RunSpec.split_once
#print axioms Formalization.SkaModel.RunSpec.into_once
