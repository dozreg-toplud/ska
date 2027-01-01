import proofs.Sound.Run.RunLerfSoft
import proofs.Sound.Run.RunFrontVLerf
import proofs.Sound.Run.RunFrontVSite

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%6 p q r]` toward a need with entries at soft labels

The case `[%6 p q r]` toward `[%next laz th]` (`sixNextLCS`, Hoon lines 4892 to 4904) has three branches.

1. Every entry of the need asks for nothing (`+none-equivalent`): the one fork toward the sure part, the entries
   are left where they are.  A request that asks for nothing does nothing, at a block (`sureEmpty_noop`) and at a
   soft label (`RunS_dropE`: its cut is the empty cut), so the law is the law of the one fork toward the need
   without its entries (`six_next_noneS`).
2. `+lerf` answers `~`, since an entry at a soft label is not met by moves alone (`+lazy-soft-ok`): it changes
   nothing (`lerfS_none`), and the case is `+kerf` in front of the one fork toward the one register
   (`kerf_thenS`, on `kerf_lawS`).
3. `+lerf` answers a need (`lerf_lawS` of `RunLerfSoft.lean`): an entry at a block is met by the moves in front
   of the body of its block, and an entry at a soft label by moves in front of the body of the block of the bond
   of its call, which do what the cut of the request at the label does.  This branch takes (PIECE) of the need
   (`SoftPiece`): the live soft entries of a call and its recorded requests hold disjoint pieces of the callee's
   need.  Every need with no entry at a soft label has it (`SoftPiece.of_noSoft`).

**`sixNextLCS_lawS`**, **`law_sixS`**: `LawA (Ents E) p → LawA (Ents E) q → LawA (Ents E) r → LawA (Ents E) [%6 p q
r]`, at `mono` `|`, for every class `E` of entries with (PIECE) (one class for the premises and the conclusion).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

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
  rw [ite_eq_left hall]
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
      · rw [ite_eq_left hb]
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
      · rw [ite_eq_right hb]; exact TakenR.refl _ _ _ _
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
    RunS (gul := gul) w s (jmp0 o) (L1 ++ L2) = RunS (gul := gul) w s (jmp0 o) (L1 ++ (D ++ L2)) := by
  have hnoop : ∀ q ∈ D, ∀ m, fillReq m q = some m := fun q hq m =>
    sureEmpty_noop q.sur (hD q hq) q.o q.v q.f m
  refine RunS_prepX (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun _ _ => rfl) (fun x => ?_) o hb hso
    w (L1 ++ (D ++ L2)) (L1 ++ L2) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O gul he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.pros x e he hk).1) (fun _ _ _ _ _ _ => trivial) J hJ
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
      have hy := TakenR.append (pend_empty (s := s) (List.range s.g.re) e.sur e.b.less x D hD)
        (TakenR.refl (List.range s.g.re) e.sur e.b.less (pend s (L2 ++ w.frames) x))
      rw [← e2] at hy
      exact hy
  · intro x _ _ st tr a a' hA _
    refine entryRel_nil w.O gul st tr _ a' _ ?_
    rw [fills_dropE L1 D L2 w.frames hnoop x a]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O gul w.st w.trace _ w.store _ ?_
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
theorem six_next_noneS (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop}
    (hE : EntClass E)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm)
    {mp : Rets} (hp : RunLawGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rp env code p mp)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rq env code q) (hr : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rr env code r) (laz : Lazy LS)
    (th : Jmp)
    (region : List Nat)
    (hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true)
    (sa sb : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS rp rq rr laz th region sa = some (nex, sb)) (hp0 : EnvIf Ev env.need env.mine sa)
    (hok : StOK sa) (hG : GoalN sa laz th) (hpre : StatPre sa (CGoalL.next laz th) region) :
    EnvIf Ev env.need env.mine sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th sa sb nex ∧
      Ents E sb nex.laz := by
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
      fun x hx => hG.ncond x (lazyRegs_sure hx), fun x hx => hG.once x (lazyRegs_sure hx),
      ⟨fun h => hG.own.th h, fun x hx => (noE hx).elim⟩, ⟨hG.cel.thC, fun x hx => (noE hx).elim, fun x hx => (noE hx).elim⟩⟩
  have hlax : laxIn false laz.sure.ned = true := by
    have := hpre.lax laz hm
    unfold laxOK at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hpre' : StatPre sa (CGoalL.next (ofSure laz.sure) th) region :=
    StatPre.of_sure (hpre.norm laz hm).1 hlax (hpre.normB laz hm).1
  obtain ⟨S, P, R, g, _⟩ := six_next_simple (gul := gul) env code hE rp rq rr p q r hp hq hr (ofSure laz.sure) th region rfl sa sb
    nex h' hp0 hok hG' (NoSoftEnt.ofSure _ _) hpre'
  refine ⟨S, ?_, ?_, g⟩
  · exact
      { ok := P.ok
        shape := P.shape
        celKeep := P.celKeep
        parKeep := P.parKeep
        entReg := EntReg.ofSureG laz P.entReg (Nat.le_refl _) (Nat.le_refl _)
        celG := P.celG
        bo_le := P.bo_le
        re_le := P.re_le
        frame := fun o ho hl _ _ => P.frame o ho hl (fun x hx => (noE hx).elim) (fun ⟨x, hx, _⟩ => noE hx)
        th_lax := P.th_lax
        defs := P.defs.wide (fun x _ h => lazyRegs_sure h)
        once := P.once
        jumps := P.jumps
        th_nojmp := P.th_nojmp
        edges := P.edges
        born := P.born
        chain := P.chain
        names := (P.names).wide (fun x _ h => lazyRegs_sure h) (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)
        fam := (P.fam).ofSure
        own := P.own
        soft_keys := P.soft_keys
        soft_old := fun o ho _ => P.soft_old o ho (fun x hx => (noE hx).elim)
        req_old := ReqOld.of_eq (fun o ho => P.soft_old o ho (fun x hx => (noE hx).elim))
        sofp_old := fun l hl _ => P.sofp_old l hl (fun x hx => (noE hx).elim)
        cond_old := P.cond_old
        keep := P.keep
        vw := fun w hT hok' _ => Total.VwN.unsure
          (noneEq_noFill (laz := ⟨Sure.bunt, laz.ents⟩) hnone) (P.vw w hT hok' hG')
        front := fun o b ho hb _ => P.front o b ho hb (fun x hx => (noE hx).elim)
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
        ent_tag := fun x hx t ht => (P.ent_tag x hx t ht).imp id (fun ⟨y, hy, _⟩ => (noE hy).elim)
        blk := fun o ho hb => by
          obtain ⟨y, hy, _⟩ := P.blk o ho hb
          exact (noE hy).elim
        lax := P.lax
        norm := P.norm
        normB := P.normB
        keys := P.keys
        lab_new := fun x hx sp hsp => (P.lab_new x hx sp hsp).imp id (fun ⟨e, he, _⟩ => (noE he).elim) }
  · intro σ w subj rs fuel f hW hN hRA hLA hO hFit hRide hSome
    have hRA' : (∀ b ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs b.1) ∧ RidersApart rs :=
      List.pairwise_cons.1 hRA
    have hW1 : WOld w sa (ofSure laz.sure :: rs.map (·.1)) := by
      refine ⟨hW.store, fun y hy => ⟨(hW.frames y hy).1, fun x hx => ⟨((hW.frames y hy).2 x hx).1, fun l hl hmem => ?_⟩⟩, by wold_good⟩
      rw [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ((hW.frames y hy).2 x hx).2 laz (List.mem_cons_self ..) (lazyRegs_sure hmem)
      · exact ((hW.frames y hy).2 x hx).2 l (List.mem_cons_of_mem _ hl) hmem
    have hRA1 : RidersApart ((ofSure laz.sure, A 0, whole) :: rs) :=
      List.pairwise_cons.2 ⟨fun b hb x hx hmem => hRA'.1 b hb x (lazyRegs_sure hx) hmem, hRA'.2⟩
    obtain ⟨f1, hE1⟩ := R w subj rs fuel f hW1 hN hRA1 (fun y hy => (noE hy).elim) hO hFit hRide hSome
    have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next (ofSure laz.sure) th) v f1 rs
          | x => x) := hE1
    refine ⟨f1, ?_⟩
    show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f1 rs
          | x => x)
    rw [hE1']
    cases hn : nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r) with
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
        have J : RunS (gul := gul) w sa (jmp0 th.there) ([⟨th.there, laz.sure, v, f1⟩] ++ riders th.there rs) =
            RunS (gul := gul) w sa (jmp0 th.there) ([⟨th.there, laz.sure, v, f1⟩] ++ (entries v laz f1 ++ riders th.there rs)) := by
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
        show RunSpec.blur (RunS (gul := gul) w sa th (about v th.there (ofSure laz.sure) f1 ++ riders th.there rs)) =
          RunSpec.blur (RunS (gul := gul) w sa th (about v th.there laz f1 ++ riders th.there rs))
        rw [hta]
        exact congrArg RunSpec.blur J
      | _ => rfl

/-! ## 4. `+kerf` in front of the one fork toward the one register -/

set_option maxHeartbeats 800000 in
/-- **`+kerf` and then the case** (Hoon lines 4897 to 4898).  From the law of `+kerf` (`KerfPostS`) and (RUN) of
the case toward the one register that `+kerf` hands back, from the state after `+kerf`: (RUN) of the case toward
the goal's need, from the state before `+kerf`. -/
theorem kerf_thenS {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {laz : Lazy LS} {th : Jmp}
    {region : List Nat} {s0 s1 s7 : GenSf TM} {o r : Nat} {nex : NextL LS}
    (KF : KerfPostS (gul := gul) s0 s1 laz th o r)
    (P : PostN s1 s7 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) region nex)
    (R : RunEqNA ans gul env code nm (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) s1 s7 nex) :
    PostN s0 s7 laz th region nex ∧ RunEqNA ans gul env code nm laz th s0 s7 nex := by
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
        shape := fun hS => P.shape (KF.shape hS)
        celKeep := KF.celKeep.trans P.celKeep (by omega)
        parKeep := KF.parKeep.trans P.parKeep (by omega)
        entReg := EntReg.ofSureG laz P.entReg (by omega) (by omega)
        celG := P.celG
        own := OwnP.trans KF.ownA.owns P.own (by omega) (fun h1 h2 => by
          have e : nex.th.there = o := P.th_new.resolve_left (by omega)
          rw [e]; exact KF.own_o)
        defs := KF.defs.trans P.defs (by omega) (fun x hx h => by have := mem_regs_thisS h; omega)
        once := P.once
        bo_le := by omega
        re_le := by omega
        frame := fun x hx _ hne _ => by
          rw [P.frame x (by omega) (fun h => absurd h (by show x ≠ o; omega)) (fun y hy => (noE hy).elim)
            (fun ⟨y, hy, _⟩ => noE hy)]
          exact KF.frame x hx hne
        th_lax := fun h _ => absurd h (by
          rcases P.th_new with h' | h'
          · omega
          · rw [h']; show ¬ o < s0.g.bo; omega)
        jumps := KF.jumps.trans P.jumps (by omega) (fun t ht h => by
          have h' : t = o := h
          omega)
        born := fun hs => P.bornAfter KF.ok.lite (by omega) (BornP.keys hs KF.soft_keys _)
        chain := fun hs => P.chainAfter KF.ok (by omega) (ChainN.ofKeys hs KF.soft_keys) (fun _ _ => KF.own_o.lp)
        edges := fun hok0 => KF.edges.seq (P.edges KF.ok.elt) (by omega) (Or.inl (by show s0.g.bo ≤ o; omega)) (fun h => KF.nojmp (NoJmp.of_elt hok0 h))
        names := KF.names.trans (P.names) (by omega) (by omega)
          (fun x hx h => by have := mem_regs_thisS h; omega) (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)
        fam := KF.fam.then (P.fam) (by omega)
        th_nojmp := fun h => P.th_nojmp (by
          rcases P.th_new with h' | h'
          · exact NoJmp.of_ge KF.ok h'
          · have e : nex.th.there = o := h'
            rw [e] at h ⊢; exact KF.nojmp h)
        soft_keys := fun x hx h => P.soft_keys x (by omega) (KF.soft_keys x h)
        soft_old := fun x hx hno => by
          rw [P.soft_old x (by omega) (fun y hy => (noE hy).elim)]
          exact KF.soft_old x hno
        req_old := KF.req_old.trans (R2 := [])
          (ReqOld.of_eq (fun x hx => P.soft_old x hx (fun y hy => (noE hy).elim)))
          (by omega) (by omega) (fun r hr => Or.inr hr) (fun r hr => by cases hr)
        sofp_old := fun l hl hno => by
          rw [P.sofp_old l (by omega) (fun y hy => (noE hy).elim), KF.sofp l,
            ite_eq_right (fun hmem => by
              obtain ⟨y, hy, hyo⟩ := List.mem_map.1 hmem
              exact hno y hy hyo)]
        cond_old := fun k hk => by
          rw [P.cond_old k (by omega), KF.cond_old k hk]
        keep := fun x b hb => by
          obtain ⟨K, hK⟩ := KF.keep x b hb
          obtain ⟨b2, hb2, hp2⟩ := P.keep x _ hK
          exact ⟨b2, hb2, hp2⟩
        vw := fun w hT hok hG =>
          kerf_then_vw (gul := gul) (sa := s0) KF hok hG (P.vw w hT KF.ok (kerf_goalN hok KF))
            rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl (by omega) (by omega)
        front := fun x b hx hb _ => by
          obtain ⟨K, hK⟩ := KF.keep x b hb
          exact front_trans hK (P.front x _ (by omega) hK (fun y hy => (noE hy).elim))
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
        tags := fun x hx => by rw [P.tags x (by omega), KF.tags]
        ent_tag := fun x hx t ht => by
          rcases P.ent_tag x hx t ht with h2 | ⟨y, hy, _⟩
          · exact Or.inl h2
          · exact (noE hy).elim
        blk := fun x hx hb => by
          obtain ⟨y, hy, _⟩ := P.blk x (by omega) hb
          exact (noE hy).elim
        lax := P.lax
        norm := P.norm
        normB := P.normB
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
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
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
    have hE1' : RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero v) => KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o)) v f1 rs
          | x => x) := hE1
    refine ⟨whole, ?_⟩
    show RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero v) => KS (gul := gul) w s0 (CGoalL.next laz th) v whole rs
          | x => x)
    rw [hE1']
    cases hn : nommA libT gul ans fuel w.trace subj nm with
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
    (hok0 : StOK s0) (KF : KerfPostS (gul := gul) s0 s1 laz th o r) :
    GoalN s1 (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) ∧
      StatPre s1 (CGoalL.next (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o)) region := by
  refine ⟨⟨rfl, KF.blk, ?_, fun x hx => (by cases hx), fun x hx => ?_, ?_, fun x hx => ?_,
    fun x hx => by rw [mem_regs_thisS hx]; exact KF.nodef,
    OwnG.ofSure _ KF.own_o, CelG.ofSure _ KF.cel_o⟩,
    StatPre.of_sure trivial rfl trivial⟩
  · show HoonMap.get s1.soft o = none
    rw [KF.o_eq]
    exact KF.soft_keys _ (hok0.soft_none (Nat.le_refl _))
  · rw [mem_regs_thisS hx, KF.r_eq]; exact KF.re_lt
  · rw [lazyRegs_ofSure]; simp [flattenNeed]
  · rw [mem_regs_thisS hx]; exact KF.ncond

/-! ## 5. The case toward a goal with a need -/

set_option maxHeartbeats 800000 in
/-- **(RUN) for `[%6 p q r]` toward `[%next laz th]`, `mono` `|`** (the model `sixNextLCS`), whatever soft calls
are open, the entries of the need at blocks or at soft labels, from (RUN) for `p`, and for `q` and `r` toward the
needs without entries.  The need is one that (PIECE) holds of (`SoftPiece`). -/
theorem sixNextLCS_lawS (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop}
    (hE : EntClass E) {lay : Nomm → Lay → Option Lay} 
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm)
    (hlq : LayFits (gul := gul) code lay q) (hlr : LayFits (gul := gul) code lay r)
    {mp : Rets} (hp : RunLawGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rp env code p mp)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rq env code q) (hr : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rr env code r) (laz : Lazy LS)
    (th : Jmp)
    (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : sixNextLCS rp rq rr q r laz th region lay sa = some (nex, sb)) (hp0 : EnvIf Ev env.need env.mine sa) (hok : StOK sa)
    (hG : GoalN sa laz th)
    (hpc : SoftPiece sa laz) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ sa q)
    (hpre : StatPre sa (CGoalL.next laz th) region) :
    EnvIf Ev env.need env.mine sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold sixNextLCS at h
  by_cases hne : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [ite_eq_left hne] at h
    obtain ⟨ler, s1, hl, h2⟩ := bind_some h
    cases ler with
    | some n =>
      have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
      obtain ⟨lo, hlo, L⟩ := lerf_lawS (gul := gul) hl hpc hok hG (hpre.keys laz hm) (hpre.lax laz hm) (hpre.norm laz hm).1 (hpre.normB laz hm).1
      -- the view clauses of `+lerf` (`lerfS_vw`, `RunFrontVLerf.lean`); the view clause of the gate at an entry
      -- AT A BLOCK is `lerfGate_ent` (`RunVwLerfGate.lean`), read in a state of the walk
      have hVw : Total.VwG sa s1 laz.ents th.there (flattenNeed laz.sure.ned) [] sa.g.bo
          (flattenNeed n.laz.sure.ned) :=
        lerfS_vw hl hpc hok hG (hpre.keys laz hm) (hpre.lax laz hm) (hpre.norm laz hm).1 (hpre.normB laz hm).1
          (fun l e sx sy hg hso hsp hpl W L hnj hst =>
            have he : e ∈ [e] := List.mem_singleton.2 rfl
            (Total.lerfGate_ent e sx sy hg hso hsp hpl W.ok
              ⟨W.ok.gok, (W.ho e he hpl).1, W.hN, W.lreg, W.sreg e he, W.nodup e he, W.lax e he, W.lnc, W.snd e he⟩
              ⟨(W.ho e he hpl).2, W.pl e he⟩ L.tlt L.gnd L.gnr).1.vw hnj hst)
      obtain ⟨⟨sur, ents⟩, th'⟩ := n
      have he : ents = [] := L.ents
      have ht : th' = jmp0 sa.g.bo := L.th_eq
      subst he ht
      have h2 : sixNextSimpleCS rp rq rr (ofSure sur) (jmp0 sa.g.bo) region s1 = some (nex, sb) := h2
      obtain ⟨hG1, hpre1, hnone1⟩ := lerf_mid (gul := gul) (region := region) hok L
      obtain ⟨S, P, R, g, hth⟩ := six_next_simple (gul := gul) env code hE rp rq rr p q r hp hq hr (ofSure sur) (jmp0 sa.g.bo)
        region hnone1 s1 sb nex h2 (PreOK.envIf.same L.soft hp0) L.ok hG1 (NoSoftEnt.ofSure _ _) hpre1
      obtain ⟨P', R'⟩ := lerf_then (gul := gul) hlo hlq hlr L P R hth (BK.mk (fun al hR hB => L.bondPos al hok hR hB
        (fun q hq p hp c hc => (hsh q hq p hp c hc).1)) (L.recW hok hG.once))
        (fun _ => hVw)
      exact ⟨S, P', R', g⟩
    | none =>
      have hs1 := lerfS_none hl
      rw [hs1] at h2
      obtain ⟨⟨out, pro⟩, s2, hk, h3⟩ := bind_some h2
      have h3' : sixNextSimpleCS rp rq rr (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s2 =
          some (nex, sb) := h3
      have KF := kerf_lawS (gul := gul) hk hok hG (hpre.keys laz (List.mem_singleton.2 rfl)) hsh
        (hpre.norm laz (List.mem_singleton.2 rfl)) (hpre.normB laz (List.mem_singleton.2 rfl))
      obtain ⟨hG1, hpre1⟩ := kerf_mid (gul := gul) (region := region) hok KF
      obtain ⟨S, P, R, g, _⟩ := six_next_simple (gul := gul) env code hE rp rq rr p q r hp hq hr
        (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region rfl s2 sb nex h3'
        (PreOK.envIf sa s2 (RecK.of_reqOld hok.softTop KF.soft_keys KF.req_old) hp0) KF.ok hG1
        (NoSoftEnt.ofSure _ _) hpre1
      obtain ⟨P', R'⟩ := kerf_thenS (gul := gul) KF P R
      exact ⟨S, P', R', g⟩
  · rw [ite_eq_right hne] at h
    have hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true := by simpa using hne
    exact six_next_noneS (gul := gul) env code hE rp rq rr p q r hp hq hr laz th region hnone sa sb nex h hp0 hok hG hpre

/-! ## 6. The step of the induction at `[%6 p q r]` -/

/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `|`** (`runLCS2`), whatever soft calls are
open, in ONE class of needs for the three premises and for the conclusion: any class given entry by entry (`EntClass
E`) whose entries have (PIECE) (`PieceQ`: an entry at a soft label holds a piece of the need of its callee, without
`%lax`, apart from the recorded requests).  The class of the round, `PieceE need`, is one, and the class of the needs
with no entry at a soft label is another.  The law concludes the class of the need handed back, so it composes with
the laws of the other cases with no premise.  `hlq`, `hlr`: `+lay-of` with the shapes of the callees is right about `q` and `r`
(`layFits_layOfR`, `RunLayRets.lean`). -/
theorem law_sixS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hPc : ∀ s q, E s q → PieceQ s q)
    (hlq : LayFits (gul := gul) code (layOfR env.rets) q) (hlr : LayFits (gul := gul) code (layOfR env.rets) r)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd p) env code p env.mine)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd q) env code q env.mine)
    (hr : LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd r) env code r env.mine) :
    LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd (Nomm.n6 p q r)) env code (Nomm.n6 p q r) env.mine :=
  ⟨six_flat env snd code p q r hE hp.flat hq.flat hr.flat,
    fun laz th region sa sb nex h hp0 hok hG hg hpre => by
    have h' : sixNextLCS (runLCS2 env snd p) (runLCS2 env snd q) (runLCS2 env snd r) q r laz th
        region (layOfR env.rets) sa = some (nex, sb) := by simpa only [runLCS2] using h
    exact sixNextLCS_lawS (gul := gul) env code hE _ _ _ p q r hlq hlr hp.flat hq.next hr.next laz th region sa
      sb nex h' hp0 hok hG (fun x hx => hPc _ _ (hg x hx)) (fun x hx => hE.sh _ _ (hg x hx)) hpre⟩

end Formalization.SkaModel.RunSpec
