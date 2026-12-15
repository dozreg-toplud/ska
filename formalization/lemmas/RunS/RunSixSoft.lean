import lemmas.RunS.RunSixLaw
import lemmas.RunS.RunKernSoft

/-! # `[%6 p q r]` toward a need with entries at soft labels (track RN1, 2026-12-15, Phase E, milestone M2)

The case `[%6 p q r]` toward `[%next laz th]` (`sixNextLCS`, Hoon lines 4201 to 4213) has three branches.

1. Every entry of the need asks for nothing (`+none-equivalent`): the one fork toward the sure part, the entries
   are left where they are.  A request that asks for nothing does nothing, at a block (`sureEmpty_noop`) and at a
   soft label (`RunS_dropE`: its cut is the empty cut), so the law is the law of the one fork toward the need
   without its entries (`six_next_noneS`).
2. `+lerf` answers `~`, since an entry at a soft label is not met by moves alone (`+lazy-soft-ok`): it changes
   nothing (`lerfS_none`), and the case is `+kerf` in front of the one fork toward the one register
   (`kerf_thenS`, on `kerf_lawS`).
3. `+lerf` answers a need: proved where no entry is at a soft label (`lerf_then` of `RunSixLaw.lean`).  Where an
   entry at a soft label is met by moves (in the block of the bond of its call), the law is NOT proved here: it is
   the hypothesis `MovG` of the need.

`MovG q r s laz`: where `+lerf` answers a need, no entry of `laz` is at a soft label.  Every need with no entry at
a soft label has it (`MovG.of_noSoft`), and so has every need whose entries at soft labels are not all movable.

**`sixNextLCS_lawS`**, **`law_sixS`**: `Law NoSoftEnt p → Law NoSoftEnt q → Law NoSoftEnt r →
Law (MovG q r) [%6 p q r]`, at `mono` `|`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `+lerf` that answers `~` changes nothing -/

theorem liftO_state {α : Type} {x : Option α} {g g' : Gen TM} {a : α} (h : liftO x g = some (a, g')) : g' = g := by
  unfold liftO at h
  cases x with
  | none => cases h
  | some y => cases h; rfl

/-- The gate of `+lazy-soft-ok` changes no state. -/
theorem softOkEnt_state (lo : NeedOrd) (e : LazyEnt LS) {s s' : GenSf TM} {b : Bool}
    (h : softOkEnt lo e s = some (b, s')) : s' = s := by
  unfold softOkEnt at h
  obtain ⟨sof, s1, h1, h⟩ := bind_some h
  have h1' : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  cases h1'
  cases hsof : HoonMap.get s.sofp e.o with
  | none =>
    simp only [hsof] at h
    have h' : some (true, s) = some (b, s') := h
    cases h'; rfl
  | some p =>
    simp only [hsof] at h
    obtain ⟨p', s2, h2, h⟩ := bind_some h
    have hs2 : s2 = s := by
      unfold softSaneGot at h2
      rw [hsof] at h2
      cases hl : softLook p e.sure.lok with
      | none =>
        have h2' : (match softLook p e.sure.lok with
          | some true => some (p, s)
          | _ => Option.none) = some (p', s2) := h2
        rw [hl] at h2'; cases h2'
      | some bb =>
        have h2' : (match softLook p e.sure.lok with
          | some true => some (p, s)
          | _ => Option.none) = some (p', s2) := h2
        rw [hl] at h2'
        cases bb with
        | false => cases h2'
        | true => cases h2'; rfl
    rw [hs2] at h
    cases hw : lookOrd (needToOrd e.sure.ned) e.sure.lok with
    | none => simp only [hw] at h; cases h
    | some w =>
      simp only [hw] at h
      have h' : some (movable lo w, s) = some (b, s') := h
      cases h'; rfl

/-- `+lazy-soft-ok` changes no state. -/
theorem lazySoftOk_state (lo : NeedOrd) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM) (b : Bool),
    lazySoftOk lo es s = some (b, s') → s' = s
  | [], s, s', b, h => by
    have h' : some (true, s) = some (b, s') := h
    cases h'; rfl
  | e :: rest, s, s', b, h => by
    simp only [lazySoftOk] at h
    obtain ⟨b1, s1, h1, h⟩ := bind_some h
    have e1 := softOkEnt_state lo e h1
    rw [e1] at h
    cases b1 with
    | true =>
      simp only [if_true] at h
      exact lazySoftOk_state lo rest s s' b h
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      have h' : some (false, s) = some (b, s') := h
      cases h'; rfl

/-- **`+lerf` that answers `~` has changed nothing**: the answer `~` comes right after `+lazy-soft-ok`. -/
theorem lerfS_none {nex : NextL LS} {q r : Nomm} {s s1 : GenSf TM}
    (h : lerfS nex q r s = some (Option.none, s1)) : s1 = s := by
  unfold lerfS at h
  dsimp only at h
  obtain ⟨lo, s0, h0, h⟩ := bind_some h
  have hs0 : s0 = s := by
    obtain ⟨g', hg', hs⟩ := liftS_some h0
    rw [hs, liftO_state hg']
  rw [hs0] at h
  obtain ⟨ok, s1', h1, h⟩ := bind_some h
  have hs1 := lazySoftOk_state lo _ _ _ _ h1
  rw [hs1] at h
  cases ok with
  | false =>
    simp only [Bool.not_false, if_true] at h
    have h' : some ((Option.none : Option (NextL LS)), s) = some (Option.none, s1) := h
    cases h'; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨l, s2, _, h⟩ := bind_some h
    obtain ⟨o, s3, _, h⟩ := bind_some h
    obtain ⟨sx, s4, _, h⟩ := bind_some h
    by_cases hd : sx.g.drop = true
    · rw [if_pos hd] at h
      obtain ⟨⟨ned, ops⟩, s6, _, h⟩ := bind_some h
      obtain ⟨u2, s7, _, h⟩ := bind_some h
      have h' : some (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS), s7) = some (Option.none, s1) := h
      cases h'
    · rw [if_neg hd] at h
      obtain ⟨u, s5, _, h⟩ := bind_some h
      obtain ⟨⟨ned, ops⟩, s6, _, h⟩ := bind_some h
      obtain ⟨u2, s7, _, h⟩ := bind_some h
      have h' : some (some (⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩ : NextL LS), s7) = some (Option.none, s1) := h
      cases h'

/-! ## 2. A request that asks for nothing, at a soft label -/

/-- The cut of a noun for a need that asks for nothing is the empty cut. -/
theorem cutOne_empty (sur : NeedOrd) (k : Sock) (v : Noun) (lok : LS) (node pre : Nat)
    (hl : HoonSet.small lok = true) :
    cutOne sur k ⟨v, Need.none, HoonSet.toList lok, node, pre⟩ = some ⟨[], []⟩ := by
  have hall : (HoonSet.toList lok).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [(HoonSet.small_iff lok).1 hl a ha, slot?_one]; rfl
  show (if (HoonSet.toList lok).all (fun a => (slot? a v).isSome) = true then softCut sur k Need.none v node pre
    else Option.none) = _
  rw [if_pos hall]
  simp only [softCut]

theorem pend_nil (s : GenSf TM) (o : Nat) : pend s [] o = some [] := by
  simp [pend]

/-- The requests that ask for nothing, at the soft labels of a call: nouns whose cuts are empty. -/
theorem pend_empty {s : GenSf TM} (cal : List Nat) (sur : NeedOrd) (k : Sock) (o : Nat) :
    ∀ D : List Req, (∀ q ∈ D, sureEmpty q.sur = true) → TakenR cal sur k (pend s D o) (some [])
  | [], _ => by rw [pend_nil]; exact TakenR.refl _ _ _ _
  | q :: D, h => by
    have ih := pend_empty (s := s) cal sur k o D (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have hq := h q List.mem_cons_self
    unfold sureEmpty at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have h1 : TakenR cal sur k (pend s [q] o) (some []) := by
      rw [pend_one]
      by_cases hb : atBond s o q = true
      · rw [if_pos hb]
        obtain ⟨p, hp⟩ : ∃ p, HoonMap.get s.sofp q.o = some p := by
          unfold atBond at hb
          cases hp : HoonMap.get s.sofp q.o with
          | none => rw [hp] at hb; cases hb
          | some p => exact ⟨p, rfl⟩
        have ht : takePend s q = some ⟨q.v, Need.none, HoonSet.toList q.sur.lok, p.node, p.pre⟩ := by
          unfold takePend
          rw [hp, hq.1]
          rfl
        rw [ht]
        exact TakenR.one_nil (by rw [cutOne_empty _ _ _ _ _ _ hq.2]; exact CutR.refl _ _)
      · rw [if_neg hb]; exact TakenR.refl _ _ _ _
    show TakenR cal sur k (pend s ([q] ++ D) o) (some [])
    rw [pend_append]
    exact TakenR.append (X' := some []) (Y' := some []) h1 ih

/-- Requests that do nothing, dropped from the requests at a block. -/
theorem fills_dropE (A D B F : List Req) (hD : ∀ q ∈ D, ∀ m, fillReq m q = some m) (x : Nat) (m : Regs) :
    fills m (((A ++ (D ++ B)) ++ F).filter (·.o == x)) = fills m (((A ++ B) ++ F).filter (·.o == x)) := by
  simp only [List.filter_append, List.append_assoc]
  rw [fills_append, fills_append (l := A.filter (·.o == x))]
  congr 1; funext m1
  exact fills_noop _ _ m1 (fun q hq => hD q (List.mem_filter.1 hq).1)

set_option maxHeartbeats 800000 in
/-- **Requests that ask for nothing do nothing**, at blocks and at soft labels: the run under the requests
without them is the run under the requests with them. -/
theorem RunS_dropE {s : GenSf TM} (hok : StOK s) (o : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (L1 D L2 : List Req) (hD : ∀ q ∈ D, sureEmpty q.sur = true)
    (hreg : ∀ q ∈ (L1 ++ L2) ++ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re) :
    RunS w s (jmp0 o) (L1 ++ L2) = RunS w s (jmp0 o) (L1 ++ (D ++ L2)) := by
  have hnoop : ∀ q ∈ D, ∀ m, fillReq m q = some m := fun q hq m =>
    sureEmpty_noop q.sur (hD q hq) q.o q.v q.f m
  refine RunS_prepX (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun x => ?_) o hb hso
    w (L1 ++ (D ++ L2)) (L1 ++ L2) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O (A 0) he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk) ?_ J hJ
    · intro a a' hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a') =
          e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1]
      refine TakenR.append (TakenR.refl _ _ _ _) ?_
      rw [List.append_assoc, List.append_assoc, List.append_assoc, pend_append, pend_append, pend_append s L1]
      refine TakenR.append (TakenR.refl _ _ _ _) ?_
      have e2 : pend s (L2 ++ w.frames) x =
          (some ([] : List Taken)).bind fun a => (pend s (L2 ++ w.frames) x).map fun b => a ++ b := by
        cases pend s (L2 ++ w.frames) x <;> rfl
      have hy := TakenR.append (pend_empty (s := s) (flattenNeed e.ned) e.sur e.b.less x D hD)
        (TakenR.refl (flattenNeed e.ned) e.sur e.b.less (pend s (L2 ++ w.frames) x))
      rw [← e2] at hy
      exact hy
    · intro a ts hts
      refine takenAt_regs (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) (fun ts' hts' t ht r hr => ?_) hts
      obtain ⟨q, hq, hn⟩ := pend_regs hts' t ht
      rw [hn] at hr
      have hq' := mem_labs hq
      have hin : q ∈ D ∨ q ∈ (L1 ++ L2) ++ w.frames := by
        rcases List.mem_append.1 hq' with h1 | h1
        · rcases List.mem_append.1 h1 with h2 | h2
          · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h2))
          · rcases List.mem_append.1 h2 with h3 | h3
            · exact Or.inl h3
            · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h3))
        · exact Or.inr (List.mem_append_right _ h1)
      rcases hin with hqD | hqO
      · have hE := hD q hqD
        unfold sureEmpty at hE
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hE
        rw [hE.1] at hr
        simp [flattenNeed] at hr
      · exact hreg q hqO r hr
  · intro x _ _ st tr a a' hA _
    refine entryRel_nil w.O (A 0) st tr _ a' _ ?_
    rw [fills_dropE L1 D L2 w.frames hnoop x a]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O (A 0) w.st w.trace _ w.store _ ?_
    rw [fills_dropE L1 D L2 w.frames hnoop o w.store]
    exact FRel.fills _ (Agree.refl _ _)

/-! ## 3. The branch where every entry asks for nothing -/

theorem mem_regs_thisS {r x : Nat} (h : x ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS))) : x = r := by
  rw [lazyRegs_ofSure] at h
  simpa [flattenNeed] using h

/-- The registers of the sure part are registers of the need. -/
theorem lazyRegs_sure {laz : Lazy LS} {x : Nat} (h : x ∈ lazyRegs (ofSure laz.sure)) : x ∈ lazyRegs laz := by
  rw [lazyRegs_ofSure] at h
  exact mem_lazyRegs.2 (Or.inl h)

set_option maxHeartbeats 800000 in
/-- **(RUN) for `[%6 p q r]` toward `[%next laz th]` where every entry asks for nothing**, `mono` `|`, whatever
soft calls are open, the entries at blocks or at soft labels: the one fork toward the sure part of the need. -/
theorem six_next_noneS (env : CallEnv) (code : Bell → Option Nomm) {G : GenSf TM → Lazy LS → Prop}
    (hGs : ∀ s sur, G s (ofSure sur))
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG AnySoft rp env code p)
    (hq : RunLawNG G AnySoft rq env code q) (hr : RunLawNG G AnySoft rr env code r) (laz : Lazy LS) (th : Jmp)
    (region : List Nat)
    (hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true)
    (sa sb : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS rp rq rr laz th region sa = some (nex, sb))
    (hok : StOK sa) (hG : GoalN sa laz th) (hpre : StatPre sa (CGoalL.next laz th) region) :
    PostN sa sb laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th sa sb nex := by
  have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure laz.sure) whole → False := fun hx => by cases hx
  have h' : sixNextSimpleCS rp rq rr (ofSure laz.sure) th region sa = some (nex, sb) := h
  have hG' : GoalN sa (ofSure laz.sure) th :=
    ⟨hG.th_args, hG.th_blk, hG.th_soft, fun x hx => (noE hx).elim, fun x hx => hG.regs x (lazyRegs_sure hx),
      by
        have := hG.nodup
        rw [lazyRegs_eq] at this
        rw [lazyRegs_ofSure]
        exact (List.nodup_append.1 this).1,
      fun x hx => hG.ncond x (lazyRegs_sure hx)⟩
  have hlax : laxIn false laz.sure.ned = true := by
    have := hpre.lax laz hm
    unfold laxOK at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hpre' : StatPre sa (CGoalL.next (ofSure laz.sure) th) region :=
    StatPre.of_sure (hpre.norm laz hm).1 hlax
  obtain ⟨P, R, _⟩ := six_next_simple env code hGs rp rq rr p q r hp hq hr (ofSure laz.sure) th region rfl sa sb nex
    h' hok hG' (NoSoftEnt.ofSure _ _) hpre'
  refine ⟨?_, ?_⟩
  · exact
      { ok := P.ok
        bo_le := P.bo_le
        re_le := P.re_le
        frame := fun o ho _ _ => P.frame o ho (fun x hx => (noE hx).elim) (fun ⟨x, hx, _⟩ => noE hx)
        soft_keys := P.soft_keys
        soft_old := fun o ho _ => P.soft_old o ho (fun x hx => (noE hx).elim)
        sofp_old := fun l hl _ => P.sofp_old l hl (fun x hx => (noE hx).elim)
        cond_old := P.cond_old
        keep := P.keep
        th_args := P.th_args
        th_new := P.th_new
        th_blk := P.th_blk
        ent := fun x hx => ⟨(P.ent x hx).1.imp id (fun ⟨e, he, _⟩ => (noE he).elim), (P.ent x hx).2⟩
        th_soft := P.th_soft
        regs := fun x hx => ⟨(P.regs x hx).1.imp id lazyRegs_sure, (P.regs x hx).2⟩
        nodup := P.nodup
        ncond := P.ncond
        cond := fun k e hk => (P.cond k e hk).imp id
          (fun hh => ⟨hh.1, hh.2.imp id (fun ⟨x, hx, _⟩ => (noE hx).elim)⟩)
        tags := P.tags
        ent_tag := fun x hx => by
          obtain ⟨t, h1, h2⟩ := P.ent_tag x hx
          exact ⟨t, h1, h2.imp id (fun ⟨y, hy, _⟩ => (noE hy).elim)⟩
        lax := P.lax
        norm := P.norm
        keys := P.keys
        lab_new := fun x hx sp hsp => (P.lab_new x hx sp hsp).imp id (fun ⟨e, he, _⟩ => (noE he).elim) }
  · intro σ w subj rs fuel f hW hN hRA hLA hO hFit hRide hSome
    have hRA' : (∀ b ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs b.1) ∧ RidersApart rs :=
      List.pairwise_cons.1 hRA
    have hW1 : WOld w sa (ofSure laz.sure :: rs.map (·.1)) := by
      refine ⟨hW.store, fun y hy => ⟨(hW.frames y hy).1, fun x hx => ⟨((hW.frames y hy).2 x hx).1, fun l hl hmem => ?_⟩⟩⟩
      rw [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ((hW.frames y hy).2 x hx).2 laz (List.mem_cons_self ..) (lazyRegs_sure hmem)
      · exact ((hW.frames y hy).2 x hx).2 l (List.mem_cons_of_mem _ hl) hmem
    have hRA1 : RidersApart ((ofSure laz.sure, A 0, whole) :: rs) :=
      List.pairwise_cons.2 ⟨fun b hb x hx hmem => hRA'.1 b hb x (lazyRegs_sure hx) hmem, hRA'.2⟩
    obtain ⟨f1, hE1⟩ := R w subj rs fuel f hW1 hN hRA1 (fun y hy => (noE hy).elim) hO hFit hRide hSome
    have hE1' : RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => KS w sa (CGoalL.next (ofSure laz.sure) th) v f1 rs
          | x => x) := hE1
    refine ⟨f1, ?_⟩
    show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => KS w sa (CGoalL.next laz th) v f1 rs
          | x => x)
    rw [hE1']
    cases hn : nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r) with
    | none => rfl
    | some tq =>
      cases tq with
      | zero v =>
        have hD : ∀ x ∈ entries v laz f1, sureEmpty x.sur = true := by
          intro x hx
          unfold noneEquivalentL at hnone
          simp only [Bool.and_eq_true, List.all_eq_true] at hnone
          unfold entries at hx
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          exact hnone.2 e he
        have hta : th = jmp0 th.there := by
          cases th with
          | mk ta tt =>
            have : ta = [] := hG.th_args
            subst this; rfl
        have J : RunS w sa (jmp0 th.there) ([⟨th.there, laz.sure, v, f1⟩] ++ riders th.there rs) =
            RunS w sa (jmp0 th.there) ([⟨th.there, laz.sure, v, f1⟩] ++ (entries v laz f1 ++ riders th.there rs)) := by
          refine RunS_dropE hok th.there hG.th_blk hG.th_soft w _ _ _ hD (fun x hx y hy => ?_)
          rcases List.mem_append.1 hx with h1 | h1
          · rcases List.mem_append.1 h1 with h2 | h2
            · rw [List.mem_singleton.1 h2] at hy
              exact hG.regs y (mem_lazyRegs.2 (Or.inl hy))
            · simp only [riders, List.mem_flatMap] at h2
              obtain ⟨rd, hrd, hx'⟩ := h2
              rw [about_eq] at hx'
              have hNr := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1
              rcases List.mem_cons.1 hx' with rfl | hx'
              · exact hNr y (mem_lazyRegs.2 (Or.inl hy))
              · exact hNr y (entries_regs hx' y hy)
          · exact ((hW.frames x h1).2 y hy).1
        show RunSpec.blur (RunS w sa th (about v th.there (ofSure laz.sure) f1 ++ riders th.there rs)) =
          RunSpec.blur (RunS w sa th (about v th.there laz f1 ++ riders th.there rs))
        rw [hta]
        exact congrArg RunSpec.blur J
      | _ => rfl

/-! ## 4. `+kerf` in front of the one fork toward the one register -/

set_option maxHeartbeats 800000 in
/-- **`+kerf` and then the case** (Hoon lines 4211 to 4213).  From the law of `+kerf` (`KerfPostS`) and (RUN) of
the case toward the one register that `+kerf` hands back, from the state after `+kerf`: (RUN) of the case toward
the goal's need, from the state before `+kerf`. -/
theorem kerf_thenS {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {laz : Lazy LS} {th : Jmp}
    {region : List Nat} {s0 s1 s7 : GenSf TM} {o r : Nat} {nex : NextL LS}
    (KF : KerfPostS s0 s1 laz th o r)
    (P : PostN s1 s7 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) region nex)
    (R : RunEqN env code nm (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) s1 s7 nex) :
    PostN s0 s7 laz th region nex ∧ RunEqN env code nm laz th s0 s7 nex := by
  have ho := KF.o_eq
  have hr := KF.r_eq
  have hbo1 := KF.bo
  have hre1 := KF.re_lt
  have hbo7 := P.bo_le
  have hre7 := P.re_le
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) whole → False :=
    fun hx => by cases hx
  refine ⟨?_, ?_⟩
  · exact
      { ok := P.ok
        bo_le := by omega
        re_le := by omega
        frame := fun x hx hne _ => by
          rw [P.frame x (by omega) (fun y hy => (noE hy).elim) (fun ⟨y, hy, _⟩ => noE hy)]
          exact KF.frame x hx hne
        soft_keys := fun x hx h => P.soft_keys x (by omega) (KF.soft_keys x h)
        soft_old := fun x hx hno => by
          rw [P.soft_old x (by omega) (fun y hy => (noE hy).elim)]
          exact KF.soft_old x hno
        sofp_old := fun l hl hno => by
          rw [P.sofp_old l (by omega) (fun y hy => (noE hy).elim), KF.sofp l,
            if_neg (fun hmem => by
              obtain ⟨y, hy, hyo⟩ := List.mem_map.1 hmem
              exact hno y hy hyo)]
        cond_old := fun k hk => by
          rw [P.cond_old k (by omega), KF.cond_old k hk]
        keep := fun x b hb => by
          obtain ⟨K, hK⟩ := KF.keep x b hb
          obtain ⟨b2, hb2, hp2⟩ := P.keep x _ hK
          exact ⟨b2, hb2, hp2⟩
        th_args := P.th_args
        th_new := by
          rcases P.th_new with h1 | h1
          · exact Or.inl (by omega)
          · exact Or.inl (by
              have h1' : nex.th.there = o := h1
              omega)
        th_blk := P.th_blk
        ent := fun x hx => by
          obtain ⟨h1, h2⟩ := P.ent x hx
          refine ⟨Or.inl ?_, h2⟩
          rcases h1 with h1 | ⟨e, he, _⟩
          · omega
          · exact (noE he).elim
        th_soft := P.th_soft
        regs := fun x hx => by
          obtain ⟨h1, h2⟩ := P.regs x hx
          refine ⟨Or.inl ?_, h2⟩
          rcases h1 with h1 | h1
          · omega
          · have := mem_regs_thisS h1
            omega
        nodup := P.nodup
        ncond := P.ncond
        cond := fun k e hk => by
          rcases P.cond k e hk with h1 | ⟨h1, h2⟩
          · rcases KF.cond k e h1 with h3 | ⟨h3, h4⟩
            · exact Or.inl h3
            · exact Or.inr ⟨Nat.le_of_lt h3, Or.inr h4⟩
          · refine Or.inr ⟨by omega, ?_⟩
            rcases h2 with h2 | ⟨x, hx, _⟩
            · exact Or.inl h2
            · exact (noE hx).elim
        tags := fun x t hx ht => P.tags x t (by omega) (by rw [KF.tags]; exact ht)
        ent_tag := fun x hx => by
          obtain ⟨t, h1, h2⟩ := P.ent_tag x hx
          refine ⟨t, h1, ?_⟩
          rcases h2 with h2 | ⟨y, hy, _⟩
          · exact Or.inl h2
          · exact (noE hy).elim
        lax := P.lax
        norm := P.norm
        keys := P.keys
        lab_new := fun x hx sp hsp => by
          rcases P.lab_new x hx sp hsp with h1 | ⟨e, he, _⟩
          · exact Or.inl (by omega)
          · exact (noE he).elim }
  · intro σ w subj rs fuel f hW hN hRA hLA hO hFit hRide hSome
    have hRA' : (∀ b ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs b.1) ∧ RidersApart rs :=
      List.pairwise_cons.1 hRA
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s0.g.re := fun l hl => (hN l hl).1
    have hW1 : WOld w s1 (ofSure ⟨Need.this r, HoonSet.empty⟩ :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
      rw [List.mem_cons] at hl
      rcases hl with rfl | hl
      · have := mem_regs_thisS hmem
        have := (hyr x hx).1
        omega
      · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
    have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl => by
      obtain ⟨h1, h2⟩ := hN l hl
      exact ⟨fun x hx => by have := h1 x hx; omega, fun y hy => by have := h2 y hy; omega⟩
    have hRA1 : RidersApart ((ofSure ⟨Need.this r, HoonSet.empty⟩, A 0, whole) :: rs) := by
      refine List.pairwise_cons.2 ⟨fun b hb x hx hmem => ?_, hRA'.2⟩
      have := mem_regs_thisS hx
      have := rlt b.1 (List.mem_map_of_mem hb) x hmem
      omega
    obtain ⟨f1, hE1⟩ := R w subj rs fuel f hW1 hN1 hRA1 (fun y hy => (noE hy).elim) hO hFit hRide hSome
    have hE1' : RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj nm with
          | some (Tone.zero v) => KS w s1 (CGoalL.next (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o)) v f1 rs
          | x => x) := hE1
    refine ⟨whole, ?_⟩
    show RunSpec.blur (RunNexS w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj nm with
          | some (Tone.zero v) => KS w s0 (CGoalL.next laz th) v whole rs
          | x => x)
    rw [hE1']
    cases hn : nommF libT (A 0) code fuel w.trace subj nm with
    | none => rfl
    | some tq =>
      cases tq with
      | zero v =>
        have J := KF.run w v f1 rs hW hN hRA hLA
        rw [riders_cons, riders_cons] at J
        exact congrArg RunSpec.blur J
      | _ => rfl

/-- **The state after `+kerf` is a state for the case toward the one register**: the goal is well formed there. -/
theorem kerf_mid {s0 s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat} {region : List Nat}
    (hok0 : StOK s0) (KF : KerfPostS s0 s1 laz th o r) :
    GoalN s1 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) ∧
      StatPre s1 (CGoalL.next (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o)) region := by
  refine ⟨⟨rfl, KF.blk, ?_, fun x hx => (by cases hx), fun x hx => ?_, ?_, fun x hx => ?_⟩,
    StatPre.of_sure trivial rfl⟩
  · show HoonMap.get s1.soft o = none
    rw [KF.o_eq]
    exact KF.soft_keys _ (hok0.soft_none (Nat.le_refl _))
  · rw [mem_regs_thisS hx, KF.r_eq]; exact KF.re_lt
  · rw [lazyRegs_ofSure]; simp [flattenNeed]
  · rw [mem_regs_thisS hx]; exact KF.ncond

/-! ## 5. The case toward a goal with a need -/

/-- Where `+lerf` answers a need, no entry of `laz` is at a soft label.  (The branch that this leaves out: an
entry at a soft label met by moves alone, in the block of the bond of its call.) -/
def MovG (q r : Nomm) (s : GenSf TM) (laz : Lazy LS) : Prop :=
  ∀ th n s1, lerfS ⟨laz, th⟩ q r s = some (some n, s1) → NoSoftEnt s laz

theorem MovG.of_noSoft {q r : Nomm} {s : GenSf TM} {laz : Lazy LS} (h : NoSoftEnt s laz) : MovG q r s laz :=
  fun _ _ _ _ => h

set_option maxHeartbeats 800000 in
/-- **(RUN) for `[%6 p q r]` toward `[%next laz th]`, `mono` `|`** (the model `sixNextLCS`), whatever soft calls
are open, the entries of the need at blocks or at soft labels, from (RUN) for `p`, and for `q` and `r` toward the
needs without entries.  The need is one that `MovG` holds of. -/
theorem sixNextLCS_lawS (env : CallEnv) (code : Bell → Option Nomm) {G : GenSf TM → Lazy LS → Prop}
    (hGs : ∀ s sur, G s (ofSure sur))
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG AnySoft rp env code p)
    (hq : RunLawNG G AnySoft rq env code q) (hr : RunLawNG G AnySoft rr env code r) (laz : Lazy LS) (th : Jmp)
    (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : sixNextLCS rp rq rr q r laz th region sa = some (nex, sb)) (hok : StOK sa) (hG : GoalN sa laz th)
    (hmov : MovG q r sa laz) (hpre : StatPre sa (CGoalL.next laz th) region) :
    PostN sa sb laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th sa sb nex := by
  have h0 := h
  unfold sixNextLCS at h
  by_cases hne : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [if_pos hne] at h
    obtain ⟨ler, s1, hl, h2⟩ := bind_some h
    cases ler with
    | some n =>
      exact sixNextLCS_law env code hGs rp rq rr p q r hp hq hr laz th region sa sb nex h0 hok hG
        (hmov th n s1 hl) hpre
    | none =>
      have hs1 := lerfS_none hl
      rw [hs1] at h2
      obtain ⟨⟨out, pro⟩, s2, hk, h3⟩ := bind_some h2
      have h3' : sixNextSimpleCS rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s2 =
          some (nex, sb) := h3
      have KF := kerf_lawS hk hok hG (hpre.keys laz (List.mem_singleton.2 rfl))
      obtain ⟨hG1, hpre1⟩ := kerf_mid (region := region) hok KF
      obtain ⟨P, R, _⟩ := six_next_simple env code hGs rp rq rr p q r hp hq hr
        (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region rfl s2 sb nex h3' KF.ok hG1
        (NoSoftEnt.ofSure _ _) hpre1
      exact kerf_thenS KF P R
  · rw [if_neg hne] at h
    have hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true := by simpa using hne
    exact six_next_noneS env code hGs rp rq rr p q r hp hq hr laz th region hnone sa sb nex h hok hG hpre

/-! ## 6. The step of the induction at `[%6 p q r]` -/

/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `|`** (`runLCS2`), whatever soft calls are
open, toward the goals whose need `MovG q r` holds of: every need with no entry at a soft label, and every need
with entries at soft labels for which `+lerf` answers `~` or whose entries all ask for nothing. -/
theorem law_sixS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q r : Nomm) (hp : Law NoSoftEnt AnySoft (runLCS2 env snd sup p) env code p)
    (hq : Law NoSoftEnt AnySoft (runLCS2 env snd sup q) env code q)
    (hr : Law NoSoftEnt AnySoft (runLCS2 env snd sup r) env code r) :
    Law (MovG q r) AnySoft (runLCS2 env snd sup (Nomm.n6 p q r)) env code (Nomm.n6 p q r) :=
  ⟨six_flat env snd code sup p q r hp.flat hq.flat hr.flat, fun laz th region sa sb nex h _ hok hG hmov hpre => by
    have h' : sixNextLCS (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) q r laz th
        region sa = some (nex, sb) := by simpa only [runLCS2] using h
    exact ⟨trivial, sixNextLCS_lawS env code NoSoftEnt.ofSure _ _ _ p q r hp.flat hq.next hr.next laz th region sa
      sb nex h' hok hG hmov hpre⟩⟩

end Formalization.SkaModel.RunSpec
