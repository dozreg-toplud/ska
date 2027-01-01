import proofs.Sound.Run.RunLerf
import proofs.Sound.Run.RunMedeNext
import proofs.Sound.Run.RunBondStep
import proofs.Sound.Run.RunRecW
import proofs.Sound.Run.NommAWalk
import proofs.Sound.Run.RunVwLerf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `[%6 p q r]` from the laws of `p`, `q` and `r` (on the flat lazy need,
soft calls open)

`LawA G pre run env code nm`: what the induction over `+run` carries for the nomm `nm` compiled by `run`: (RUN) toward
goals without a need (`RunLawGA G pre`) and toward the goals with a need that `G` holds of (`RunLawNGA G pre`), each
with what the call hands back (`Post`, `PostN`), from the states that `pre` holds of, and with `G` of the need handed
back: ONE class of needs, assumed of the goal's need and concluded of the need handed back.  The classes in use are
given entry by entry (`Ents E`, `EntClass E` of `RunNext.lean`).  In this file, at `mono` `|` it is `LawA (Ents
NoSoftQ) (EnvIf Ev env.need env.mine)`: every well formed state, whatever soft calls are open, and the needs with no entry at a
soft label (the law in the class of the round, (PIECE), is `law_sixS` of `RunSixSoft.lean`).  At `mono` `&` it is
`LawA (Ents E) SoftNone` for every class `E`: the states with no soft call open, where every need is in every class.

**`law_six_H`**: `LawA p → LawA q → LawA r → LawA [%6 p q r]`, at `mono` `&` (`runH`).  No other premise.  The law at
`mono` `|` is `law_sixS` of `RunSixSoft.lean`.

1. `+lerf` reading `sofp.gen` is `+lerf` toward a need with no entry at a soft label:
   `+lazy-soft-ok` answers yes there, and the gate of the walk is the gate without labels
   (`lerfGate_noSofp`).
2. `six_parts`: the product of `[%6 p q r]` has the parts that `lo` names outright, from the laws of `+lay-of`
   and `+lax-ord` (`law_layOf`, `law_laxOrd`).
3. `lerf_mid`, `lerf_then`: the law of `+lerf` (`lerf_law`) in front of the law of the case toward the need
   without entries that `+lerf` hands back.
4. `sixNextLC_law`: the case toward `[%next laz th]` (Hoon lines 4892 to 4898).  With no entry
   that asks, it is the one fork (`six_next_simple`).  With one, `+lerf` answers a need without entries
   (`lerf_law`: it never answers `~` toward a need with no entry at a soft label, so the path of `+kerf` is not
   taken), and the case is the one fork toward that need.
5. `LawA`, `law_one`, `law_one_H` (the law of `[%1 k]`, no premise), `law_six_H`.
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

/-! ## 1. `+lerf` reading `sofp.gen` -/

/-- The gate of the walk of `+lerf` reading `sofp.gen` is the gate at a block that is no soft label. -/
theorem lerfGate_noSofp {D : Nat → Prop} (l : Need) (oLaz : Nat) (sur : Sure LS) (hD : D oLaz) :
    NoSofpAt D (lerfGateS l oLaz sur) (lerfGate l oLaz sur) := by
  unfold lerfGateS lerfGate
  refine NoSofpAt.sofp oLaz hD ?_
  simp only [softLookA, pure_bind]
  refine NoSofpAt.bind (NoSofpAt.lift _) (fun p => ?_)
  obtain ⟨t, lop⟩ := p
  simp only
  by_cases hn : t = Need.none
  · rw [ite_eq_left hn, ite_eq_left hn]; exact NoSofpAt.pure ()
  · rw [ite_eq_right hn, ite_eq_right hn]; exact NoSofpAt.lift _

/-! ## 2. The product of the case has the parts of `lo` -/

/-- **(BOND-POS) IS KEPT BY `+lerf`** (the gate of the join at the entries at soft labels):
from `StOK`, (REQ-NODES) with (LAB-REQ), and (ENT-REG) of the entries of the need against the needs of their callees
(`EntQ`, which the class of the round gives).  The ops put in front of a bond name new registers and registers of the
entries at the labels of the call (`LerfPost.breg`); the labels are retired (`LerfPost.sofp_in`). -/
theorem LerfPost.bondPos {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {lo : NeedOrd} {nex' : NextL LS}
    (L : LerfPost (gul := gul) s s' laz th lo nex') (al : BAlg) (hok : StOK s) (hR : ReqN s) (hB : BondPos s)
    (hE : ∀ q ∈ entries (A 0) laz whole, EntQ s q) : BondPos s' := by
  refine hB.retireL al hok hR L.soft L.sofp_sub (fun o c hc b' hb' => ?_)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (show (HoonMap.get (unpM s.g) o).isSome = true by rw [isSome_unpM]; exact hok.soft.key o c hc)
  obtain ⟨K, hK, hreg⟩ := L.breg o c hc b b' hb hb'
  refine ⟨b, K, hb, hK, fun op hop y hy => ?_⟩
  rcases hreg op hop y hy with h | ⟨q, hq, sp, hsp, ho, hyq⟩
  · exact Or.inl (fun hm => by have := (hok.soft.regs o c hc).1 y hm; omega)
  · subst ho
    rcases (hE q hq sp hsp c hc).regs y hyq with h1 | h1
    · exact Or.inr ⟨q.o, sp, hsp, rfl, L.sofp_in q hq, h1⟩
    · exact Or.inl h1

/-- **(REC-W) IS KEPT BY `+lerf`** (`RunRecW.lean`): the gate records nothing; a destination of an op put in front of
the block of a bond is a new register or a register of an entry of the need (`LerfPost.breg`), which nothing writes
before by (ONCE) of the need. -/
theorem LerfPost.recW {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {lo : NeedOrd} {nex' : NextL LS}
    (L : LerfPost (gul := gul) s s' laz th lo nex') (hok : StOK s) (hO : Once s laz) (h : RecW s) : RecW s' := by
  refine h.stepN (fun o c' hc' => ?_)
  rw [L.soft] at hc'
  refine ⟨c', [], hc', rfl, List.nodup_nil, fun q hq => (by cases hq), fun b' hb' => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (show (HoonMap.get (unpM s.g) o).isSome = true by rw [isSome_unpM]; exact hok.soft.key o c' hc')
  obtain ⟨K, hK, hreg⟩ := L.breg o c' hc' b b' hb hb'
  refine ⟨b, K, hb, hK, fun d hd => ⟨?_, fun q hq => (by cases hq)⟩⟩
  obtain ⟨op, hop, hdst⟩ := List.mem_filterMap.1 hd
  rcases hreg op hop d (aliasDst_mem hdst) with h1 | ⟨q, hq, _, _, _, hyq⟩
  · exact NoDef.of_ge hok h1
  · exact hO d (mem_lazyRegs.2 (Or.inr ⟨q, hq, hyq⟩))

/-- **`+lay-of` is right about the nomm `nm`**: a product of `nm`, on a subject that fits it, fits the lay that `lay`
gives `nm` for an unknown subject. -/
def LayFits (code : Bell → Option Nomm) (lay : Nomm → Lay → Option Lay) (nm : Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (l : Lay) (s v : Noun) (fuel : Nat) (t : Trace), lay nm Lay.p = some l → Fits (gul := gul) code nm s →
    nommF libT gul code fuel t s nm = some (Tone.zero v) → fitsLay l v = true

/-- `+lay-of` at `mono` `&` is right about every nomm (`law_layOf`). -/
theorem layFits_layOf (code : Bell → Option Nomm) (nm : Nomm) : LayFits (gul := gul) code layOf nm :=
  fun l s v fuel t hl _ h => law_layOf code nm Lay.p l s v fuel t hl (fitsLay_p s) h

/-- The product of `[%6 p q r]` is a product of `q` or of `r`, so it fits the lay of one of them, and it has the
parts that `+lax-ord` asks for outright. -/
theorem six_parts {code : Bell → Option Nomm} {laz : Lazy LS} {p q r : Nomm} {lo : NeedOrd} {fuel : Nat}
    {t : Trace} {subj v : Noun} {lay : Nomm → Lay → Option Lay} (hlo : loOf laz q r lay = some lo)
    (hlq : LayFits (gul := gul) code lay q) (hlr : LayFits (gul := gul) code lay r)
    (hF : Fits (gul := gul) code (Nomm.n6 p q r) subj)
    (h : nommF libT gul code fuel t subj (Nomm.n6 p q r) = some (Tone.zero v)) : hasPartsOrd lo v = true := by
  obtain ⟨w, a, b, ha, hb, rfl⟩ := loOf_parts hlo
  refine law_laxOrd w a b v ?_
  cases fuel with
  | zero => cases h
  | succ n =>
    have h' : nommStep libT gul code (nommF libT gul code n) (minkF libT gul n) t subj (Nomm.n6 p q r) =
        some (Tone.zero v) := h
    simp only [nommStep] at h'
    obtain ⟨x, _, h'⟩ := tbind_zero h'
    cases x with
    | cell _ _ => cases h'
    | atom k =>
      match k, h' with
      | 0, h' => exact Or.inl (hlq a subj v n t ha hF.six.2.1 h')
      | 1, h' => exact Or.inr (hlr b subj v n t hb hF.six.2.2 h')
      | _ + 2, h' => cases h'

/-! ## 3. `+lerf` in front of the case -/

/-- **The state after `+lerf` is a state for the case toward the need it hands back**: the goal is well formed
there, the need has no entry, no pair of two `%none`s and no pair inside a `%lax` part. -/
theorem lerf_mid {s0 s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {lo : NeedOrd} {sur : Sure LS} {region : List Nat}
    (hok0 : StOK s0) (L : LerfPost (gul := gul) s0 s1 laz th lo ⟨ofSure sur, jmp0 s0.g.bo⟩) :
    GoalN s1 (ofSure sur) (jmp0 s0.g.bo) ∧ StatPre s1 (CGoalL.next (ofSure sur) (jmp0 s0.g.bo)) region ∧
      noneEquivalentL (⟨Sure.bunt, (ofSure sur).ents⟩ : Lazy LS) = true := by
  refine ⟨⟨rfl, L.blk, ?_, fun x hx => (by cases hx), fun x hx => ?_, ?_, fun x hx => ?_,
    fun x hx => L.once x (by rw [lazyRegs_ofSure] at hx; exact hx),
    OwnG.ofSure _ ((Own.of_ge hok0 (Nat.le_refl _)).same L.soft), CelG.ofSure _ L.cel_o⟩,
    StatPre.of_sure L.norm L.lax L.normB, rfl⟩
  · show HoonMap.get s1.soft s0.g.bo = none
    rw [L.soft]; exact hok0.soft_none (Nat.le_refl _)
  · rw [lazyRegs_ofSure] at hx; exact (L.regs x hx).2
  · rw [lazyRegs_ofSure]; exact L.nodup
  · rw [lazyRegs_ofSure] at hx; exact L.ncond x hx

set_option maxHeartbeats 800000 in
/-- **`+lerf` and then the case.**  From the law of `+lerf` (`LerfPost`) and (RUN) of the case toward the need
that `+lerf` hands back, from the state after `+lerf`: (RUN) of the case toward the goal's need, from the state
before `+lerf`.  The form of the goal's need is the one that the law of `+lerf` gives for the form in which the
case meets the need of `+lerf`. -/
theorem lerf_then {env : CallEnv} {code : Bell → Option Nomm} {p q r : Nomm} {laz : Lazy LS} {th : Jmp}
    {region : List Nat} {s0 s1 s7 : GenSf TM} {lo : NeedOrd} {sur : Sure LS} {nex : NextL LS} {lay : Nomm → Lay → Option Lay} 
    (hlo : loOf laz q r lay = some lo) (hlq : LayFits (gul := gul) code lay q) (hlr : LayFits (gul := gul) code lay r)
    (L : LerfPost (gul := gul) s0 s1 laz th lo ⟨ofSure sur, jmp0 s0.g.bo⟩)
    (hP : PostN s1 s7 (ofSure sur) (jmp0 s0.g.bo) region nex)
    (hR : RunEqNA ans gul env code (Nomm.n6 p q r) (ofSure sur) (jmp0 s0.g.bo) s1 s7 nex)
    (hth : s1.g.bo ≤ nex.th.there) (hbk : BK s0 s1)
    (hV : Total.VwTodo → Total.VwG s0 s1 laz.ents th.there (flattenNeed laz.sure.ned) [] s0.g.bo
      (flattenNeed sur.ned)) :
    PostN s0 s7 laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th s0 s7 nex := by
  have hbo := L.bo_lt
  have hre := L.re_le
  have hbo7 := hP.bo_le
  have hre7 := hP.re_le
  have hreg : ∀ x ∈ lazyRegs (ofSure sur), (s0.g.re ≤ x ∨ x ∈ lazyRegs laz) ∧ x < s1.g.re := fun x hx => by
    rw [lazyRegs_ofSure] at hx
    obtain ⟨h1, h2⟩ := L.regs x hx
    exact ⟨h1.imp id (fun h => mem_lazyRegs.2 (Or.inl h)), h2⟩
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure sur) whole → False := fun hx => by cases hx
  refine ⟨?_, ?_⟩
  · exact
      { ok := hP.ok
        bo_le := by omega
        re_le := by omega
        frame := fun o ho _ hne hsb => by
          rw [hP.frame o (by omega) (fun h => absurd h (Nat.ne_of_lt ho)) (fun x hx => (noE hx).elim)
            (fun ⟨x, hx, _⟩ => noE hx)]
          exact L.frame o ho hne hsb
        th_lax := fun h _ => absurd h (by omega)
        defs := L.defs.trans hP.defs (by omega) (fun x hx h => (hreg x h).1.resolve_left (by omega))
        once := hP.once
        jumps := L.jumps.trans hP.jumps (by omega) (fun t ht h => by
          have h' : t = s0.g.bo := h
          omega)
        th_nojmp := fun _ => hP.th_nojmp (NoJmp.of_ge L.ok hth)
        own := OwnP.transNew (Owns.same L.soft hbk (LabSub.of_sub L.sofp_sub)) hP.own (by omega) hth
        edges := fun _ => L.edges.seq (hP.edges L.ok.elt) (by omega) (Or.inl (Nat.le_refl _)) (fun _ => L.nojmp)
        names := L.names.trans (hP.names) hre (by omega)
          (fun x hx h => (hreg x h).1.resolve_left (by omega)) (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)
        fam := L.fam.then (hP.fam) hre
        born := fun hs => hP.bornAfter L.ok.lite (by omega) (BornP.same hs L.soft _)
        chain := fun hs => hP.chainAfter L.ok (by omega) (ChainN.ofSame hs L.soft)
          (fun _ _ => OwnLP.of_top hs L.ok L.soft (Nat.le_refl _))
        shape := fun h => hP.shape (L.shape h)
        celKeep := L.celKeep.trans hP.celKeep (Nat.le_of_lt L.bo_lt)
        parKeep := L.parKeep.trans hP.parKeep (Nat.le_of_lt L.bo_lt)
        entReg := EntReg.ofSureG laz hP.entReg (by omega) (by omega)
        celG := hP.celG
        soft_keys := fun o ho h => hP.soft_keys o (by omega) (by rw [L.soft]; exact h)
        soft_old := fun o ho _ => by
          rw [hP.soft_old o (by omega) (fun x hx => (noE hx).elim), L.soft]
        req_old := ReqOld.of_eq (fun o ho => by
          rw [hP.soft_old o (by omega) (fun x hx => (noE hx).elim), L.soft])
        sofp_old := fun l hl hne => by
          rw [hP.sofp_old l (by omega) (fun x hx => (noE hx).elim), L.sofp_old l hne]
        cond_old := fun k hk => by
          rw [hP.cond_old k (by omega), L.cond_old k hk]
        keep := fun o b hb => by
          obtain ⟨b1, hb1, hp1⟩ := L.keep o b hb
          obtain ⟨b2, hb2, hp2⟩ := hP.keep o b1 hb1
          exact ⟨b2, hb2, hp2.trans hp1⟩
        vw := fun _ hT hok _ =>
          -- the view clauses of the gate between its two sides (`hV`, owed by the caller), then those of the
          -- case toward the need that the gate hands back
          Total.VwG.toN (Total.VwG.then (hV hT)
            (hP.vw trivial hT L.ok (lerf_mid (gul := gul) (region := region) hok L).1).toG
            (Nat.le_of_lt L.bo_lt) L.re_le (fun q hq => by cases hq)
            (fun l _ h => by
              obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 h
              rw [L.sofp_sub l p' hp']; rfl)
            (fun r hr => by
              rcases (L.regs r (Total.mem_sideRegs_nil.1 hr)).1 with h | h
              · exact Or.inl h
              · exact Or.inr (Total.mem_sideRegs.2 (Or.inl h))))
        front := fun o b ho hb hne => by
          obtain ⟨K1, h1⟩ := L.front o b hb hne
          exact front_trans h1 (hP.front o _ (by omega) h1 (fun x hx => (noE hx).elim))
        th_args := hP.th_args
        th_new := Or.inl (by omega)
        th_blk := hP.th_blk
        ent := fun x hx => by
          obtain ⟨h1, h2⟩ := hP.ent x hx
          refine ⟨Or.inl ?_, h2⟩
          rcases h1 with h1 | ⟨e, he, _⟩
          · omega
          · exact (noE he).elim
        th_soft := hP.th_soft
        regs := fun x hx => by
          obtain ⟨h1, h2⟩ := hP.regs x hx
          refine ⟨?_, h2⟩
          rcases h1 with h1 | h1
          · exact Or.inl (by omega)
          · exact (hreg x h1).1
        nodup := hP.nodup
        ncond := hP.ncond
        cond := fun k e hk => by
          rcases hP.cond k e hk with h1 | ⟨h1, h2⟩
          · rcases L.cond k e h1 with h3 | ⟨h3, h4⟩
            · exact Or.inl h3
            · obtain ⟨x, hx, h5⟩ := h4
              exact Or.inr ⟨h3, Or.inr ⟨x, hx, h5⟩⟩
          · refine Or.inr ⟨by omega, ?_⟩
            rcases h2 with h2 | ⟨x, hx, _⟩
            · exact Or.inl h2
            · exact (noE hx).elim
        tags := fun o ho => by rw [hP.tags o (by omega), L.tags o ho]
        ent_tag := fun x hx t ht => by
          rcases hP.ent_tag x hx t ht with h2 | ⟨y, hy, _⟩
          · exact Or.inl h2
          · exact (noE hy).elim
        blk := fun o ho hb => by
          obtain ⟨y, hy, _⟩ := hP.blk o (by omega) hb
          exact (noE hy).elim
        lax := hP.lax
        norm := hP.norm
        normB := hP.normB
        keys := hP.keys
        lab_new := fun x hx sp hsp => by
          rcases hP.lab_new x hx sp hsp with h1 | ⟨e, he, _⟩
          · exact Or.inl (by omega)
          · exact (noE he).elim }
  · intro σ w subj rs fuel f hW hN hRA hLA hO hFit hRide hSome
    have hRA' : (∀ b ∈ rs, ∀ x ∈ lazyRegs laz, x ∉ lazyRegs b.1) ∧ RidersApart rs :=
      List.pairwise_cons.1 hRA
    have hW1 : WOld w s1 (ofSure sur :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_, by wold_good⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
      rw [List.mem_cons] at hl
      rcases hl with rfl | hl
      · rcases (hreg x hmem).1 with h1 | h1
        · have := (hyr x hx).1; omega
        · exact (hyr x hx).2 laz (List.mem_cons_self ..) h1
      · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
    have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl => by
      obtain ⟨h1, h2⟩ := hN l hl
      exact ⟨fun x hx => by have := h1 x hx; omega, fun y hy => by have := h2 y hy; omega⟩
    have hRA1 : RidersApart ((ofSure sur, A 0, whole) :: rs) := by
      refine List.pairwise_cons.2 ⟨fun b hb x hx hmem => ?_, hRA'.2⟩
      rcases (hreg x hx).1 with h1 | h1
      · have := (hN b.1 (List.mem_map_of_mem hb)).1 x hmem
        omega
      · exact hRA'.1 b hb x h1 hmem
    obtain ⟨f1, hE1⟩ := hR w subj rs fuel f hW1 hN1 hRA1 (fun y hy => (noE hy).elim) hO hFit hRide hSome
    have hE1' : RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => KS (gul := gul) w s1 (CGoalL.next (ofSure sur) (jmp0 s0.g.bo)) v f1 rs
          | x => x) := hE1
    show ∃ f', RunSpec.blur (RunNexS (gul := gul) w s7 nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r) with
          | some (Tone.zero v) => KS (gul := gul) w s0 (CGoalL.next laz th) v f' rs
          | x => x)
    rw [hE1']
    cases hn : nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r) with
    | none => exact ⟨whole, rfl⟩
    | some tq =>
      cases tq with
      | zero v =>
        obtain ⟨f', J⟩ := L.run w v f1 rs hW hN hRA hLA (six_parts hlo hlq hlr hFit (nommA_prod hO hn).choose_spec)
        rw [riders_cons, riders_cons] at J
        exact ⟨f', congrArg RunSpec.blur J⟩
      | _ => exact ⟨whole, rfl⟩

/-- **`+lerf` on the code, at a goal of the case.**  It answers a need without entries at a new block, with the
law `LerfPost`. -/
theorem lerf_at {s0 s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {region : List Nat}
    {lay : Nomm → Lay → Option Lay} {ler : Option (NextL LS)} (hl0 : lerf ⟨laz, th⟩ q r lay s0.g = some (ler, s1.g)) (e1 : s1.soft = s0.soft)
    (e2 : s1.sofp = s0.sofp) (hns : NoSoftEnt s0 laz) (hok : StOK s0) (hG : GoalN s0 laz th)
    (hpre : StatPre s0 (CGoalL.next laz th) region) :
    ∃ lo sur, loOf laz q r lay = some lo ∧ ler = some ⟨ofSure sur, jmp0 s0.g.bo⟩ ∧
      LerfPost (gul := gul) s0 s1 laz th lo ⟨ofSure sur, jmp0 s0.g.bo⟩ ∧
      (Total.VwTodo → Total.VwG s0 s1 laz.ents th.there (flattenNeed laz.sure.ned) [] s0.g.bo
        (flattenNeed sur.ned)) := by
  have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
  obtain ⟨lo, nex', hlo, hres, L⟩ := lerf_law (gul := gul) hl0 hns hok hG (hpre.keys laz hm) (hpre.lax laz hm)
    (hpre.norm laz hm).1 (hpre.normB laz hm).1
  have es : (⟨s1.g, s0.soft, s0.sofp⟩ : GenSf TM) = s1 := by
    cases s1 with
    | mk g1 a b =>
      have e1' : a = s0.soft := e1
      have e2' : b = s0.sofp := e2
      subst e1' e2'; rfl
  rw [es] at L
  obtain ⟨⟨sur, ents⟩, th'⟩ := nex'
  have he : ents = [] := L.ents
  have ht : th' = jmp0 s0.g.bo := L.th_eq
  subst he ht
  -- the view law of the gate `+lerf` (`Total.lerf_vw`, `RunVwLerf.lean`): no scaffold use in this file
  obtain ⟨ned, hres', hV⟩ := Total.lerf_vw hl0 hns hok hG (hpre.keys laz hm) (hpre.lax laz hm)
  rw [es] at hV
  have hned : sur.ned = ned := by
    rw [hres] at hres'
    have h1 := Option.some.inj hres'
    exact congrArg (fun n : NextL LS => n.laz.sure.ned) h1
  rw [← hned] at hV
  exact ⟨lo, sur, hlo, hres, L, fun _ => hV⟩

/-! ## 4. The case toward a goal with a need -/

set_option maxHeartbeats 800000 in
/-- **The same at `mono` `&`** (the model `sixNextLC`, every step on the code alone), from a state with no soft
call open. -/
theorem sixNextLC_law (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop}
    (hE : EntClass E)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawGA ans gul (Ents E) SoftNone (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNGA ans gul (Ents E) SoftNone (fun g rg => liftS (rr g rg)) env code r) (laz : Lazy LS) (th : Jmp)
    (region : List Nat)
    (sa sb : GenSf TM) (nex : NextL LS) (h : liftS (sixNextLC rp rq rr q r laz th region) sa = some (nex, sb))
    (hp0 : SoftNone sa) (hok : StOK sa) (hG : GoalN sa laz th) (hpre : StatPre sa (CGoalL.next laz th) region) :
    SoftNone sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code (Nomm.n6 p q r) laz th sa sb nex ∧
      Ents E sb nex.laz := by
  have hns : NoSoftEnt sa laz := NoSoftEnt.of_none hok hp0 laz
  unfold sixNextLC at h
  by_cases hne : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [ite_eq_left hne, liftS_bind] at h
    obtain ⟨ler, s1, hl, h2⟩ := bind_some h
    have e1 : s1.soft = sa.soft := (liftS_soft hl).1
    have e2 : s1.sofp = sa.sofp := liftS_sofp hl
    have hl0 : lerf ⟨laz, th⟩ q r layOf sa.g = some (ler, s1.g) := (liftS_soft hl).2
    obtain ⟨lo, sur, hlo, hres, L, hVL⟩ := lerf_at (gul := gul) hl0 e1 e2 hns hok hG hpre
    subst hres
    have h2 : liftS (sixNextSimpleC rp rq rr (ofSure sur) (jmp0 sa.g.bo) region) s1 = some (nex, sb) := h2
    obtain ⟨hG1, hpre1, hnone1⟩ := lerf_mid (gul := gul) (region := region) hok L
    obtain ⟨S, P, R, g, hth⟩ := six_next_simple_H (gul := gul) env code hE rp rq rr p q r hp hq hr (ofSure sur) (jmp0 sa.g.bo)
      region hnone1 s1 sb nex h2 (fun o => by rw [e1]; exact hp0 o) L.ok hG1 hpre1
    obtain ⟨P', R'⟩ := lerf_then (gul := gul) hlo (layFits_layOf code q) (layFits_layOf code r) L P R hth (BK.mk (fun al hR hB => L.bondPos al hok hR hB
      (fun q hq p hp => by rw [hns.entries hq] at hp; cases hp)) (L.recW hok hG.once)) hVL
    exact ⟨S, P', R', g⟩
  · rw [ite_eq_right hne] at h
    have hnone : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true := by simpa using hne
    obtain ⟨S, P, R, g, _⟩ := six_next_simple_H (gul := gul) env code hE rp rq rr p q r hp hq hr laz th region hnone sa sb nex h
      hp0 hok hG hpre
    exact ⟨S, P, R, g⟩

/-! ## 5. The law of a nomm, and the step of the induction at `[%6 p q r]` -/

/-- **What the induction over `+run` carries for the nomm `nm` compiled by `run`**: (RUN) toward goals without a need
and toward the goals with a need that `G` holds of, from the states that `pre` holds of, each with what the call hands
back (`Post`, `PostN`), with `pre` of the state after, and with `G` of the need handed back (ONE class of needs,
assumed of the goal and concluded of the need handed back, so that the laws of two calls compose with no premise).
`mine` is the shape of the product at `%done`: `env.mine` at `mono` `|`, `~` at `mono` `&`. -/
structure LawA (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm)
    (mine : Rets := Rets.one) : Prop where
  flat : RunLawGA ans gul G pre run env code nm mine
  next : RunLawNGA ans gul G pre run env code nm

/-- `LawA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `proofs/Sound/Compile`, `proofs/Total` and `proofs/Sound/Backward` read (`proofs/Sound/Run/RunRef.lean` gives it
from `LawA`). -/
structure Law (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (gul : Noun := A 0)
    (mine : Rets := Rets.one) : Prop where
  flat : RunLawG (gul := gul) G pre run env code nm (mine := mine)
  next : RunLawNG (gul := gul) G pre run env code nm

/-- **The law of `[%1 k]`, `mono` `|`**, whatever soft calls are open, in the class of the needs with no entry at a
soft label.  `hd` is the law toward `%done` where the function returns its product in parts: it comes from the law
toward `[%next ..]` and the law of `+done-next`. -/
theorem law_one (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (k : Noun)
    (hd : env.mine ≠ Rets.one → RunLawDoneA ans gul (Ents NoSoftQ) (EnvIf Ev env.need env.mine)
      (runLCS2 env snd (Nomm.n1 k)) env code (Nomm.n1 k) env.mine) :
    LawA ans gul (Ents NoSoftQ) (EnvIf Ev env.need env.mine) (runLCS2 env snd (Nomm.n1 k)) env code (Nomm.n1 k) env.mine :=
  ⟨run_one_flat env snd code k (Ents.ofSure NoSoftQ) hd,
    (one_next_S env snd code k).congr (fun _ _ => Ents.noSoft_iff.symm)⟩

/-- **The law of `[%1 k]`, `mono` `&`**, with no premise, in every class of needs given entry by entry. -/
theorem law_one_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (k : Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E) :
    LawA ans gul (Ents E) SoftNone (runH env snd (Nomm.n1 k)) env code (Nomm.n1 k) :=
  ⟨run_one_flat_H env snd code k (Ents.ofSure E), one_next_H env snd code k hE⟩

/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `&`** (`runH`, the lifted `runLCHR`), in
every class of needs given entry by entry. -/
theorem law_six_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd p) env code p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd q) env code q)
    (hr : LawA ans gul (Ents E) SoftNone (runH env snd r) env code r) :
    LawA ans gul (Ents E) SoftNone (runH env snd (Nomm.n6 p q r)) env code (Nomm.n6 p q r) :=
  ⟨six_flat_H env snd code p q r hE hp.flat hq.flat hr.flat,
    fun laz th region sa sb nex h hp0 hok hG _ hpre => by
    have h' : liftS (sixNextLC (runLCHR env snd true p) (runLCHR env snd true q)
        (runLCHR env snd true r) q r laz th region) sa = some (nex, sb) := by
      simpa only [runH, runLCHR, runLCHG, runLCX, hintLay] using h
    exact sixNextLC_law (gul := gul) env code hE _ _ _ p q r hp.flat hq.next hr.next laz th region sa sb nex
      h' hp0 hok hG hpre⟩

end Formalization.SkaModel.RunSpec
