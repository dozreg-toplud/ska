import lemmas.RunS.RunEpiBorn
import lemmas.RunS.RunChainBorn
import lemmas.RunS.RunMeanDefer
import lemmas.RunS.RunTrapFit
import lemmas.RunS.RunBornMean
import lemmas.RunS.RunBornReb
import lemmas.RunS.RunPairBorn
import lemmas.RunS.RunVwBorn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The deferred `[%mean p b q body k]` with a soft call, `mono` `|` (Hoon lines 4329 to 4343)

Track RN1, round of 2026-12-16 (Fable).  Sub-form 3 of SPEC-CASES 6.9 when `+sound` of the trap formula `p` and
the need `b-ned` of the arm is false:

```
=.  gen  (soft-new prol %mean bell ~ sub-ned [%none ~] 0 there.then.nex-fol2 `[epil body])
(soft-bond nex-arg0 region)
=^  nex-trap  gen  $(nomm p.nomm, goal [%next nex-arg])
(copy nex-trap laz.nex-fol2)
```

The parts of the trap are fetched softly: the push never crashes.  `RunMeanDefer.lean` has the interface
(`DeferLawA`, `law_meanDefer_of`); this file proves `DeferLawA` for the soft call (`defer_soft`):

* the bracket up to `+lazy-bound`, without the prologue block (`bracket_pre`: the run from `then.nex-fol2` in the
  world with the frame);
* the state after the prologue block, `+soft-new` and `+soft-bond` hands back toward the goal what the bracket
  did, with the head as its target (`PostN.ext`);
* the trap formula toward the born need, with the need of the bracket riding, and `+copy` (`pair_tailB`);
* the born blocks (`born_law2`): the run from the head is the run from `then.nex-fol2` with one mean frame, on
  a store that differs at the registers of `sub-ned`;
* the plain interpreter does not read the content of a mean frame (`nommF_blur`).

Premises, beside `EnvOK` and the class holding the born entry (`BornIn`): `CodeOK` and a normal sock of the
bell, which give (TRAP-CELL) at the subject of the node (`trap_cell`, `RunTrapFit.lean`; since run eighteen of
track FIN), and the sock of the bell is not `%void`.  They are facts of the analysis (the bell is made from the
sock of the product of `p`, Hoon lines 2699 to 2708; a bell's sock is never `%void`, line 1939).

Contents: `PostN.ext`, `bracket_pre`, `defer_soft`, `law_meanDefer_soft`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- **What a run handed back, after blocks that change nothing old** (`CallExt`), with a new block `t` as the
target: still what a call toward the goal hands back.  The operand is taken at any flag `W`; what is handed
back is a HALF (`PostNH`): the view of the blocks of `X` is stated by the caller in the rider form. -/
theorem PostN.extX {sa s4 s5 : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nb : NextL LS}
    {ex : Nat → Prop} {W : Prop} (P : PostN sa s4 laz th region nb W) (X : CallExtX ex s4 s5 region)
    (hexA : ∀ o, o < sa.g.bo → ¬ ex o) (hexE : ∀ q ∈ entries (A 0) nb.laz whole, ¬ ex q.o)
    {t : Nat} (ht : s4.g.bo ≤ t)
    (hblk : ∃ b, HoonMap.get (unpM s5.g) t = some b ∧ b.par = []) (hsoft : HoonMap.get s5.soft t = none)
    (htc : CelLab s5 t)
    (hJ : Jmps s4 s5 (fun x => x = nb.th.there)) (hD : Defs s4 s5 NoT)
    (hNJ : NoJmp s5 t) (hOw : Own s5 t) (hE : EJ s4.g.bo s4 s5 (fun x => x = nb.th.there))
    (hB : BornP sa.g.bo s4 nb.th.there → BornP sa.g.bo s5 t) (hC : ChainN s4.g.bo s5)
    (hF : FamP sa s5 laz nb.laz)
    (hN : Names sa s5 (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)) :
    PostNH sa s5 laz th region ⟨nb.laz, jmp0 t⟩ := by
  have b1 := P.bo_le
  have b2 := X.bo_le
  have r1 := P.re_le
  have r2 := X.re_le
  have eo : ∀ q ∈ entries (A 0) nb.laz whole, q.o < s4.g.bo := fun q hq => EntAt.lt P.ok (P.ent q hq).2
  exact
    { ok := X.ok
      shape := fun hS => X.shape (P.shape hS)
      celKeep := P.celKeep.trans X.celKeep P.bo_le
      parKeep := P.parKeep.trans X.parKeep P.bo_le
      celG := ⟨htc, fun q hq => X.celKeep _ (eo q hq) (P.celG.entC q hq),
        fun q hq => X.parKeep _ (eo q hq) (P.celG.entP q hq)⟩
      entReg := P.entReg
      th_nojmp := fun _ => hNJ
      born := fun hs => hB (P.born hs)
      chain := fun hs => (P.chain hs).seq hC hE P.ok X.ok P.bo_le (SoftFr.of_eq P.ok.softLt X.soft_old)
        (fun t ht hn _ => by
          have e : t = nb.th.there := ht
          subst e
          exact (P.own.th hn).lp)
      edges := fun hok => (P.edges hok).seqT hE P.bo_le
        (P.tgt hok (Nat.le_refl _) ⟨Or.inr rfl, fun a => NoJmp.of_elt hok a⟩)
      own := ⟨P.own.old.transX X.owns P.bo_le hexA, fun _ => hOw,
        ⟨fun _ => hOw, fun q hq => X.owns.1 _ (eo q hq) (hexE q hq) (P.own.g.ent q hq)⟩⟩
      defs := P.defs.trans hD P.re_le (fun _ _ h => h.elim)
      once := fun x hx => hD x (P.regs x hx).2 (fun h => h) (P.once x hx)
      bo_le := by omega
      re_le := by omega
      frame := fun o ho hl hne hnb => by rw [X.frame o (by omega), P.frame o ho hl hne hnb]
      th_lax := fun h _ => absurd h (by show ¬ t < sa.g.bo; omega)
      jumps := P.jumps.trans hJ P.bo_le (fun x hx h => by
        have h' : x = nb.th.there := h
        have h2 : nb.th.there = th.there := P.th_new.resolve_left (by omega)
        exact h'.trans h2)
      soft_keys := fun o ho h => by rw [X.soft_old o (by omega)]; exact P.soft_keys o ho h
      soft_old := fun o ho hc => by rw [X.soft_old o (by omega), P.soft_old o ho hc]
      req_old := fun o ho c' hc' => P.req_old o ho c' (by rw [← X.soft_old o (by omega)]; exact hc')
      sofp_old := fun l hl hc => by rw [X.sofp_old l (by omega), P.sofp_old l hl hc]
      cond_old := fun k hk => by rw [X.cond_old k (by omega), P.cond_old k hk]
      keep := fun o b hb => by
        obtain ⟨b', hb', hp⟩ := P.keep o b hb
        exact ⟨b', by rw [X.frame o (unpM_lt P.ok (by rw [hb']; rfl))]; exact hb', hp⟩
      vw := fun h => h.elim
      front := fun o b ho hb hne => by
        obtain ⟨K, hK⟩ := P.front o b ho hb hne
        exact ⟨K, by rw [X.frame o (unpM_lt P.ok (by rw [hK]; rfl))]; exact hK⟩
      th_args := rfl
      th_new := Or.inl (by show sa.g.bo ≤ t; omega)
      th_blk := hblk
      ent := fun q hq => by
        refine ⟨(P.ent q hq).1, ?_⟩
        have ho := eo q hq
        rcases (P.ent q hq).2 with ⟨hb, hs⟩ | hl
        · exact Or.inl ⟨by rw [X.frame _ ho]; exact hb, by rw [X.soft_old _ ho]; exact hs⟩
        · exact Or.inr (by rw [X.sofp_old _ ho]; exact hl)
      th_soft := hsoft
      regs := fun r hr => ⟨(P.regs r hr).1, by have := (P.regs r hr).2; omega⟩
      nodup := P.nodup
      ncond := fun r hr => by rw [X.cond_old r (P.regs r hr).2]; exact P.ncond r hr
      cond := fun k e h => by
        rcases X.cond k e h with h | ⟨hk, h⟩
        · exact P.cond k e h
        · exact Or.inr ⟨by omega, Or.inl h⟩
      tags := fun o ho => by rw [X.tags o (by omega), P.tags o ho]
      ent_tag := fun q hq t' ht' => by
        have ho := eo q hq
        refine P.ent_tag q hq t' ?_
        rcases ht' with ht' | ⟨p, hp, ht'⟩
        · exact Or.inl (by rw [← X.tags _ ho]; exact ht')
        · rw [X.sofp_old _ ho] at hp
          exact Or.inr ⟨p, hp, by rw [← X.tags _ (P.ok.lab_lt hp)]; exact ht'⟩
      blk := fun o ho hb => by
        obtain ⟨q, hq, p, hp, h⟩ := hb
        rw [X.sofp_old _ (eo q hq)] at hp
        refine P.blk o ho ⟨q, hq, p, hp, ?_⟩
        rcases h with h | ⟨e, he, h⟩
        · exact Or.inl h
        · rw [X.soft_old _ (P.ok.lab_lt hp)] at he
          exact Or.inr ⟨e, he, h⟩
      lax := P.lax
      norm := P.norm
      normB := P.normB
      keys := P.keys
      lab_new := fun q hq p hp => by
        rw [X.sofp_old _ (eo q hq)] at hp
        exact P.lab_new q hq p hp
      names := hN
      fam := hF }

/-- `PostN.extX` when no old label is taken. -/
theorem PostN.ext {sa s4 s5 : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nb : NextL LS}
    {W : Prop} (P : PostN sa s4 laz th region nb W) (X : CallExt s4 s5 region) {t : Nat} (ht : s4.g.bo ≤ t)
    (hblk : ∃ b, HoonMap.get (unpM s5.g) t = some b ∧ b.par = []) (hsoft : HoonMap.get s5.soft t = none)
    (htc : CelLab s5 t)
    (hJ : Jmps s4 s5 (fun x => x = nb.th.there)) (hD : Defs s4 s5 NoT)
    (hNJ : NoJmp s5 t) (hOw : Own s5 t) (hE : EJ s4.g.bo s4 s5 (fun x => x = nb.th.there))
    (hB : BornP sa.g.bo s4 nb.th.there → BornP sa.g.bo s5 t) (hC : ChainN s4.g.bo s5)
    (hF : FamP sa s5 laz nb.laz)
    (hN : Names sa s5 (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)) :
    PostNH sa s5 laz th region ⟨nb.laz, jmp0 t⟩ :=
  P.extX (X.toX (fun _ => False)) (fun _ _ h => h) (fun _ _ h => h) ht hblk hsoft htc hJ hD hNJ hOw hE hB hC hF hN

set_option maxHeartbeats 3200000 in
/-- **The bracket of a hint without the prologue block**: `+past-if`, the block `epil` of the op `opE`, the
hinted formula `q` toward the need of the goal and `epil`, `+lazy-bound` (`bracket_core` of `RunHintStat.lean`
up to its last step).  In a world where `opE` turns the trace `T t` into `t`, the code from the `next` that
`+lazy-bound` hands back, run in the trace `T t` with riders that have all their parts, does what the plain
interpreter does with `q` in the trace `T t`, and with a product, what the goal does in the trace `t`.  For a
soft call of kind `%mean`: a failed try jumps past the prologue block, with the frame pushed by the bond. -/
theorem bracket_pre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code) {sup : Option Nomm}
    (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (q : Nomm)
    (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q) (opE : Pole)
    (hdE : Opt.aliasDst opE = none)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s2 s3 s4 : GenSf TM} {n1 nf nb : NextL LS}
    {epil : Nat}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (huE : ∀ x ∈ Opt.poleRegs opE, x < sa.g.re ∧ HoonMap.get sa.g.cond x = none)
    (hrE : ∀ c : TM (Nat × List Nat), (∀ x ∈ Opt.poleRegs opE, HoonMap.get c x = none) →
      renPole (unproxy c) opE = opE)
    (h1 : liftS (pastIfL snd ⟨laz, th⟩ q region) sa = some (n1, s1))
    (h2 : liftS (emit ⟨[], [opE], Termin.hop n1.th⟩) s1 = some (epil, s2))
    (h2q : rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3))
    (h3 : liftS (lazyBound nf region) s3 = some (nb, s4))
    (hnE : FamG sa laz → ∀ x ∈ Opt.poleRegs opE, NoFam sa x) :
    pre s4 ∧ PostNX (fun x => x ∈ Opt.poleRegs opE) sa s4 laz th region nb False ∧
    (Total.VwTodo → ∀ X : List Nat, (∀ x ∈ Opt.poleRegs opE, x ∈ X) →
      (∀ x ∈ X, x < sa.g.re ∧ x ∉ lazyRegs laz) →
      Total.VwG sa s4 laz.ents th.there (flattenNeed laz.sure.ned ++ X) nb.laz.ents nb.th.there
        (flattenNeed nb.laz.sure.ned ++ X)) ∧
    Ents E s4 nb.laz ∧ nb.laz.sure = Sure.bunt ∧
    (sa.g.bo ≤ epil ∧ epil < s4.g.bo ∧ (∀ q ∈ entries (A 0) nb.laz whole, q.o ≠ epil) ∧
      (∀ u, u < sa.g.bo → ∀ o, ¬ Before s4 o epil u) ∧
      (∀ o' c', HoonMap.get s4.soft o' = some c' → ¬ OwnLab o' c' epil) ∧
      (∀ x ∈ Opt.poleRegs opE, x ∉ lazyRegs laz → Unused sa x → Quiet s4 epil x) ∧
      ((∃ K t, HoonMap.get (unpM s4.g) epil = some ⟨[], K ++ [opE], Termin.hop t⟩) ∧
        HoonMap.get s4.g.tags epil = none)) ∧
    (∀ {σ : Type} (w : World σ) (T : Trace → Trace) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      (∀ m : Regs, execPole libT w.O gul w.st opE m (T w.trace) = some (Tone.zero (A 0), m, w.trace, w.st)) →
      WOld w sa (laz :: rs.map (·.1)) → traceG (T w.trace) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) → OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup q subj →
      (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
      (nommA libT gul ans n (T w.trace) subj q).isSome = true →
      ∃ f', RunSpec.blur (RunS (gul := gul) (w.tr (T w.trace)) s4 (jmp0 nb.th.there)
          (riders nb.th.there ((nb.laz, subj, f) :: rs))) =
        RunSpec.blur (match nommA libT gul ans n (T w.trace) subj q with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
          | r => r)) := by
  obtain ⟨F1, F2, F3s, F3r, F3c, F4, F5⟩ := pastIf_step (gul := gul) env snd code hE hen q region hok hG hS hg h1
  have G1 := F1.goalN
  have St1 : StatPre s1 (CGoalL.next n1.laz n1.th) region := StatPre.of_next F1.norm F1.keys F1.lax F1.normB
  obtain ⟨bk1, hbk1, hpar1⟩ := G1.th_blk
  have ht1 : n1.th.there < s1.g.bo := unpM_lt F1.ok (by rw [hbk1]; rfl)
  have hta1 : n1.th = jmp0 n1.th.there := by
    have ha := G1.th_args
    cases hn : n1.th with
    | mk ta tt =>
      rw [hn] at ha
      have : ta = [] := ha
      subst this; rfl
  cases (emit_eq s1 _ F1.ok.nodrop).symm.trans h2
  have ok2 : StOK (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) :=
    StOK_emitOp F1.ok G1.th_args ht1 G1.th_soft opE hdE (fun x hx => by rw [F3r]; exact (huE x hx).1)
  have P12 := emit_post region opE F1.ok G1 St1 ok2 hdE
  have PA2 := F1.toPostN1.then P12 False (fun h => h.elim)
  have FA2 : FamP sa (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) laz n1.laz := fun hF => by
    obtain ⟨g1, f1⟩ := F1.fam hF
    obtain ⟨g2, f2⟩ := emit_fam opE F1.ok G1 (fun x hx => by
      rw [unproxy_noProxy (by rw [F3c]; exact (huE x hx).2)]
      exact f1.noFam (hnE hF x hx) (huE x hx).1) g1
    exact ⟨g2, f1.trans f2 F1.re_le⟩
  -- (NAMES): the block of `opE` names the registers of `opE`, which are excused
  have NA2 : Names sa (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
      (fun x => x ∈ lazyRegs laz ∨ x ∈ Opt.poleRegs opE)
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
    Names.emitAfter ((F1.names).wide (fun _ _ h => Or.inl h) (fun _ _ h => h)) F1.ok F1.bo_le _ (fun x hx => by
      have hx' : x ∈ Opt.poleRegs opE := by
        simp [Opt.finRegs, Opt.jmpRegs, G1.th_args] at hx; exact hx
      rw [unproxy_noProxy (by rw [F3c]; exact (huE x hx').2)]
      exact Or.inr (Or.inr hx'))
  have G2 := P12.goalN
  have St2 : StatPre (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) (CGoalL.next n1.laz (jmp0 s1.g.bo)) region :=
    StatPre.of_next P12.norm P12.keys P12.lax P12.normB
  have pre2 : pre (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) := hpre.same (s := s1) rfl (hpre.same F3s hpa)
  have g2 : Ents E (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) n1.laz :=
    fun x hx => hE.mono s1 _ x (F2 x hx) rfl (fun _ _ => rfl)
  obtain ⟨hp3, P23, R23, g3⟩ := hq n1.laz (jmp0 s1.g.bo) region _ s3 nf h2q pre2 ok2 G2 g2 St2
  have PA3 := PA2.then P23.toPostN1 False (fun h => h.elim)
  have FA3 : FamP sa s3 laz nf.laz := (FA2).then (P23.fam) PA2.re_le
  have NA3 : Names sa s3 (fun x => x ∈ lazyRegs laz ∨ x ∈ Opt.poleRegs opE)
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
    Names.thenP (NA2) PA2.toPostN0 (P23.names)
  have G3 := P23.goalN
  have St3 : StatPre s3 (CGoalL.next nf.laz nf.th) region := StatPre.of_next P23.norm P23.keys P23.lax P23.normB
  obtain ⟨P34, g4, hbunt, hnb, hs43, F6⟩ := lazyBound_step (gul := gul) env code hE region P23.ok G3 St3 g3 h3
  have PA4 := PA3.then P34.toPostN1 False (fun h => h.elim)
  have FA4 : FamP sa s4 laz nb.laz := (FA3).then (P34.fam) PA3.re_le
  have NA4 : Names sa s4 (fun x => x ∈ lazyRegs laz ∨ x ∈ Opt.poleRegs opE)
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
    Names.thenP (NA3) PA3.toPostN0 (P34.names)
  -- the registers of `opE` that occurred nowhere are named by the last op of the epilogue block alone
  have hEpQ : ∀ x ∈ Opt.poleRegs opE, x ∉ lazyRegs laz → Unused sa x → Quiet s4 s1.g.bo x :=
    fun x hx hxl hU => by
      have hx1 : x < s1.g.re := by rw [F3r]; exact (huE x hx).1
      have hn1 : x ∉ lazyRegs n1.laz := fun h =>
        (F1.regs x h).1.elim (fun h' => by have := (huE x hx).1; omega) hxl
      have U1 : Unused s1 x := by
        rcases pastIfL_cases snd ⟨laz, th⟩ q region sa s1 n1 hok.nodrop h1 with ⟨_, e, _⟩ | ⟨_, e, _⟩
        · rw [e]; exact hU
        · rw [e]; exact hU.past th hG.th_args region
      have Q2 : Quiet (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) s1.g.bo x :=
        U1.emitPop _ (fun y hy => by simp [Opt.finRegs, Opt.jmpRegs, G1.th_args] at hy)
      have Q3 : Quiet s3 s1.g.bo x := P23.names x s1.g.bo hx1 hn1 (Nat.lt_succ_self _)
        (fun ⟨e, he, heq⟩ => by have := (G1.ent e he).lt F1.ok; omega) Q2
      have hn3 : x ∉ lazyRegs nf.laz := fun h =>
        (P23.regs x h).1.elim (fun h' => by have h'' : s1.g.re ≤ x := h'; omega) hn1
      exact P34.names x s1.g.bo (Nat.lt_of_lt_of_le hx1 P23.re_le) hn3
        (by have b2 : s1.g.bo + 1 ≤ s3.g.bo := P23.bo_le; omega)
        (fun ⟨e, he, heq⟩ => by
          rcases (P23.ent e he).1 with h | ⟨e1, he1, ee⟩
          · have h' : s1.g.bo + 1 ≤ e.o := h
            omega
          · have := (G1.ent e1 he1).lt F1.ok
            omega) Q3
  have G4 := P34.goalN
  have St4 : StatPre s4 (CGoalL.next nb.laz nb.th) region := StatPre.of_next P34.norm P34.keys P34.lax P34.normB
  have hEp : sa.g.bo ≤ s1.g.bo ∧ s1.g.bo < s4.g.bo ∧ ∀ q ∈ entries (A 0) nb.laz whole, q.o ≠ s1.g.bo := by
    have b1 := F1.bo_le
    have b2 : s1.g.bo + 1 ≤ s3.g.bo := P23.bo_le
    have b3 := P34.bo_le
    refine ⟨b1, by omega, fun q hq e => ?_⟩
    rcases (P34.ent q hq).1 with h | ⟨e1, he1, ee⟩
    · omega
    · rcases (P23.ent e1 he1).1 with h | ⟨e2, he2, ee2⟩
      · have h' : s1.g.bo + 1 ≤ e1.o := h
        omega
      · have := (G1.ent e2 he2).lt F1.ok
        omega
  have hEpF : ∀ u, u < sa.g.bo → ∀ o, ¬ Before s4 o s1.g.bo u := fun u hu o => by
    have b1 := F1.bo_le
    exact epi_fresh (n := s1.g.bo + 1) (s := emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
      ((P23.edges ok2.elt).pfr.trans ((P34.edges P23.ok.elt).pfr.mono P23.bo_le))
      ((NoJmp.of_ge F1.ok (Nat.le_refl _)).emit _ (fun hm => by
        have e : s1.g.bo = n1.th.there := List.mem_singleton.1 hm
        omega)) (Nat.lt_succ_self _) (by omega) (by omega)
  have hEpO : ∀ o' c', HoonMap.get s4.soft o' = some c' → ¬ OwnLab o' c' s1.g.bo := fun o' c' hc' hx => by
    have b2 : s1.g.bo + 1 ≤ s3.g.bo := P23.bo_le
    have b3 := P34.bo_le
    have hown2 : Own (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) s1.g.bo :=
      (Own.of_ge F1.ok (Nat.le_refl _)).same rfl
    have hown4 : Own s4 s1.g.bo :=
      P34.own.old.1 _ (by omega) (P23.own.old.1 _ (Nat.lt_succ_self _) hown2)
    have hk : ∀ o, o < s1.g.bo + 1 → HoonMap.get s1.soft o = none → HoonMap.get s4.soft o = none :=
      fun o ho hn => P34.soft_keys o (by omega) (P23.soft_keys o ho hn)
    obtain ⟨n1', n2', n3'⟩ := hown4 o' c' hc'
    rcases hx with e | e | e | e | ⟨hk2, body, ha⟩
    · have hp := (P34.ok.dom.shape o' c' hc').pos
      cases hs1 : HoonMap.get s1.soft o' with
      | none => rw [hk o' (by omega) hs1] at hc'; cases hc'
      | some c1 =>
        have h1 := F1.ok.head_lt hs1
        have hp1 := (F1.ok.dom.shape o' c1 hs1).pos
        omega
    · rw [hk o' (by omega) (F1.ok.soft_none (by omega))] at hc'; cases hc'
    · exact n1' e
    · exact n2' e
    · exact n3' _ body hk2 ha rfl
  -- (EPI-SHAPE), (EPI-TAG): the block of `opE` gets ops only in front (it holds no entry of the two goals), and no tag
  have hEpS : (∃ K t, HoonMap.get (unpM s4.g) s1.g.bo = some ⟨[], K ++ [opE], Termin.hop t⟩) ∧
      HoonMap.get s4.g.tags s1.g.bo = none := by
    have b2 : s1.g.bo + 1 ≤ s3.g.bo := P23.bo_le
    have e2 : HoonMap.get (unpM (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩).g) s1.g.bo =
        some ⟨[], [opE], Termin.hop (renJmp (unproxy s1.g.cond) n1.th)⟩ := by
      rw [get_unpM_emitS, if_pos rfl]
      show some (⟨[], [renPole (unproxy s1.g.cond) opE], Termin.hop (renJmp (unproxy s1.g.cond) n1.th)⟩ : Blob) = _
      rw [hrE s1.g.cond (fun x hx => by rw [F3c]; exact (huE x hx).2)]
    obtain ⟨K3, e3⟩ := P23.front s1.g.bo _ (Nat.lt_succ_self _) e2
      (fun e he heq => by have := (G1.ent e he).lt F1.ok; omega)
    obtain ⟨K4, e4⟩ := P34.front s1.g.bo _ (by omega) e3 (fun e he heq => by
      rcases (P23.ent e he).1 with h | ⟨e1, he1, ee⟩
      · have h' : s1.g.bo + 1 ≤ e.o := h
        omega
      · have := (G1.ent e1 he1).lt F1.ok
        omega)
    refine ⟨⟨K4 ++ K3, _, by rw [e4, List.append_assoc]⟩, ?_⟩
    rw [P34.tags s1.g.bo (by omega), P23.tags s1.g.bo (Nat.lt_succ_self _)]
    show HoonMap.get s1.g.tags s1.g.bo = none
    cases ht : HoonMap.get s1.g.tags s1.g.bo with
    | none => rfl
    | some t => exact absurd (F1.ok.tagl _ t ht) (Nat.lt_irrefl _)
  refine ⟨hpre.same (s := s3) hs43 hp3, { toPostN1 := PA4, fam := FA4, names := NA4 }, ?_, g4, hbunt,
    ⟨hEp.1, hEp.2.1, hEp.2.2, hEpF, hEpO, hEpQ, hEpS⟩, ?_⟩
  · -- the view clauses of the bracket, the registers `X` of the op in flight (`RunVwHint.lean`): `+past-if`, the
    -- block of `opE`, `q`, `+lazy-bound`.  The scaffold feeds the fields of the three calls.
    intro hT X hXE hX
    have hX1 : ∀ r ∈ X, r < s1.g.re ∧ r ∉ lazyRegs n1.laz := fun r hr => by
      refine ⟨by rw [F3r]; exact (hX r hr).1, fun hm => ?_⟩
      rcases (F1.regs r hm).1 with h | h
      · have := (hX r hr).1
        omega
      · exact (hX r hr).2 h
    have hX3 : ∀ r ∈ X, r < s3.g.re ∧ r ∉ lazyRegs nf.laz := fun r hr => by
      refine ⟨Nat.lt_of_lt_of_le (hX r hr).1 PA3.re_le, fun hm => ?_⟩
      rcases (PA3.regs r hm).1 with h | h
      · have := (hX r hr).1
        omega
      · exact (hX r hr).2 h
    have T1 := (F1.vw trivial hT hok hG).ride X hX
    have T2 : Total.VwG s1 (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) n1.laz.ents n1.th.there
        (flattenNeed n1.laz.sure.ned ++ X) n1.laz.ents s1.g.bo (flattenNeed n1.laz.sure.ned ++ X) :=
      Total.VwG.emitOp (s1 := s1) (s0 := s1) rfl rfl rfl rfl rfl F1.ok G1.th_args ht1
        (fun e he => (G1.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt F1.ok)
        (fun r hr => by
          rw [hrE s1.g.cond (fun x hx => by rw [F3c]; exact (huE x hx).2)] at hr
          exact hXE r hr)
    have T3 := (P23.vw trivial hT ok2 G2).ride X hX1
    have T4 := (P34.vw trivial hT P23.ok G3).ride X hX3
    exact F1.toPostN0.vwgThen hG T1 (T2.thenEmit (P23.toPostN0.vwgThen G2 T3 T4))
  intro σ w T subj rs n f hopE hW hGT hN hRA hLA hO hF hH hSome
  have W1 := WOld.post F1 hW
  have N1 := NeedsOK.post F1 hN
  have W2 := WOld.post0 PA2.toPostN0 hW
  have N2 := NeedsOK.post0 PA2.toPostN0 hN
  have A2 := RidersApart.post0 PA2.toPostN0 hN hRA (A 0) whole
  have L2 := LabApart.post0 PA2.toPostN0 hok hG hW hN hLA
  have W3 := WOld.post0 PA3.toPostN0 hW
  have N3 := NeedsOK.post0 PA3.toPostN0 hN
  have A3 := RidersApart.post0 PA3.toPostN0 hN hRA (A 0) whole
  have hbo : nb.th.there = s3.g.bo := by rw [hnb]; rfl
  rw [hbo]
  -- (LAZY-BOUND)
  have W3' : WOld (w.tr (T w.trace)) s3 (nf.laz :: rs.map (·.1)) := ⟨W3.store, W3.frames, by wold_good⟩
  rw [F6 (w.tr (T w.trace)) subj f rs W3' N3 A3]
  -- the law of `q`, in the world inside the hint
  have W2' : WOld (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) (n1.laz :: rs.map (·.1)) :=
    ⟨W2.store, W2.frames, by wold_good⟩
  obtain ⟨f', hq'⟩ := R23 (w.tr (T w.trace)) subj rs n f W2' N2 A2 L2 hO hF
    (fun r hr => ridesOn_parts env.cod q _ _ (hH r hr)) hSome
  refine ⟨f', ?_⟩
  have hqE : RunSpec.blur (RunNexS (gul := gul) (w.tr (T w.trace)) s3 nf subj f (riders nf.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans n (T w.trace) subj q with
        | some (Tone.zero v) => KS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
            (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs
        | r => r) := hq'
  rw [hqE]
  cases hv : nommA libT gul ans n (T w.trace) subj q with
  | none => rfl
  | some tn =>
    cases tn with
    | one x => rfl
    | two x => rfl
    | zero v =>
      -- (EPIL), and (PAST-IF)
      show RunSpec.blur (KS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
        (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs) = RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) v f' rs)
      congr 1
      have hc1 : ∀ x ∈ Opt.poleRegs opE, HoonMap.get s1.g.cond x = none := fun x hx => by
        rw [F3c]; exact (huE x hx).2
      have N1' : NeedsOK s1 (((n1.laz, v, f') :: rs).map (·.1)) := fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨G1.regs, fun e he => (G1.ent e he).lt F1.ok⟩
        · exact N1 l hl
      have W1' : WOld (w.tr (T w.trace)) s1 (n1.laz :: rs.map (·.1)) := ⟨W1.store, W1.frames, by wold_good⟩
      have stepE := hint_block (gul := gul) F1.ok n1.th.there ⟨bk1, hbk1, hpar1⟩ opE (hrE _ hc1) (w.tr (T w.trace))
        ((n1.laz, v, f') :: rs) w.trace W1' N1' (RidersApart.post F1 hN hRA v f')
        (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact F4 subj _ (T w.trace) v hF.1 (nommA_prod hO hv).choose_spec
          · exact hH r hr)
        (fun m1 _ => hopE m1)
      rw [World.tr_self] at stepE
      have e1 : KS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
            (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs =
          RunS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop (jmp0 n1.th.there)⟩) (jmp0 s1.g.bo)
            (riders s1.g.bo ((n1.laz, v, f') :: rs)) := by
        rw [riders_cons, ← hta1]; rfl
      rw [e1, stepE, riders_cons]
      have e2 : RunS (gul := gul) w s1 (jmp0 n1.th.there) (about v n1.th.there n1.laz f' ++ riders n1.th.there rs) =
          RunNexS (gul := gul) w s1 n1 v f' (riders n1.th.there rs) := by
        rw [← hta1]; rfl
      rw [e2, F5 w v f' rs hW hN hRA]
      rfl

set_option maxHeartbeats 3200000 in
/-- **The deferred `%mean` with a soft call** (`+sound` of `p` and `b-ned` false, Hoon lines 4329 to 4336): the
law of what follows `+simple-next`.  The trap formula runs toward the need of the arm as one entry at the main
label of a soft call of kind `%mean`; the bond fetches the parts softly; with every part there the prologue
block pushes `[%meaf bell parts]`, with one missing the bond pushes `[%mean S]` and jumps past the prologue
block; the code of `q` runs, `%hme` pops the frame.  Premises: (TRAP-CELL) and a bell sock that is not
`%void`. -/
theorem defer_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hen : EnvOK (gul := gul) env snd code) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q)
    {bNed : NeedOrd} (hbn : env.need b = some bNed) (hs : snd p bNed = false) (hnlo : ordNoLax bNed = true)
    (hc : CodeOK libT code) (htc : Drv.sockNorm b.less = true) (hvoid : b.less ≠ Sock.void)
    {subNed : Need} (hnd : (flattenNeed subNed).Nodup) (hord : needToOrd subNed = bNed) (hnn : NoPNN subNed) (hnb : NoBNN subNed) :
    DeferLawA ans gul E (EnvIf Ev env.need) (meanDeferEnd snd rp rq p q b body bNed subNed) env code sup (Nomm.mean p b q body k)
      subNed := by
  intro R laz th region sx sb nex h hpa hok hG hg hS hR hreg hcn hnl hno hun
  unfold meanDeferEnd at h
  obtain ⟨n1, s1, h1, h⟩ := bind_some h
  obtain ⟨epil, s2, h2, h⟩ := bind_some h
  obtain ⟨nf, s3, h2q, h⟩ := bind_some h
  obtain ⟨nb, s4, h3, h⟩ := bind_some h
  obtain ⟨prol, s5, h5, h⟩ := bind_some h
  obtain ⟨na, s5', ha, h⟩ := bind_some h
  rw [hs] at ha
  simp only [Bool.false_eq_true, if_false] at ha
  obtain ⟨nt, s6, h6, h7c⟩ := bind_some h
  have h7 : liftS (copyL nt nb.laz) s6 = some (nex, sb) :=
    (twin_copyLS (D := fun _ => False) nt nb.laz).toLift h7c
  have huX : ∀ x ∈ flattenNeed subNed, x < sx.g.re ∧ HoonMap.get sx.g.cond x = none :=
    fun x hx => ⟨(hreg x hx).2, hcn x hx⟩
  have hnlo' : ordNoLax (needToOrd subNed) = true := by rw [hord]; exact hnlo
  have hnl' : noLax subNed = true := by rw [noLax_ord]; exact hnlo'
  -- the bracket, up to `+lazy-bound`
  obtain ⟨hp4, PB, VB, gB, hbunt, ⟨hepA, hepB, hepE, hepF, hepO, hepQ, ⟨K7, t7, hepS⟩, hepT⟩, EQB⟩ := bracket_pre (gul := gul) env snd code PreOK.envIf hE hen rq q hq
    (Pole.hme b (flattenNeed subNed) body) rfl hpa hok hG hg hS
    (fun x hx => huX x hx)
    (fun c hc => by
      show Pole.hme b ((flattenNeed subNed).map (unproxy c)) body = _
      rw [map_unproxy_fix (v := flattenNeed subNed) hc])
    h1 h2 h2q h3 (fun _ x hx => (hun x hx).noFam)
  have G4 := PB.goalN
  obtain ⟨bk4, hbk4, hpar4⟩ := G4.th_blk
  have ht4 : nb.th.there < s4.g.bo := unpM_lt PB.ok (by rw [hbk4]; rfl)
  have htb : nb.th = jmp0 nb.th.there := by
    have ha' := G4.th_args
    cases hn : nb.th with
    | mk ta tt =>
      rw [hn] at ha'
      have : ta = [] := ha'
      subst this; rfl
  have hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s4.g.cond r = none := fun r hr => by
    rw [PB.cond_old _ (hreg r hr).2]; exact hcn r hr
  have hr4 : ∀ r ∈ flattenNeed subNed, r < s4.g.re := fun r hr => by
    have := (hreg r hr).2; have := PB.re_le; omega
  -- the prologue block, `+soft-new`, `+soft-bond`
  rw [htb] at h5
  cases (emit_eq s4 _ PB.ok.nodrop).symm.trans h5
  obtain ⟨u, s5a, hsn, hsb⟩ := bind_some ha
  rw [softNew_eq] at hsn
  cases hsn
  have hsoft : HoonMap.get (newS (emitS s4 ⟨[], [Pole.hmp b (flattenNeed subNed) body],
      Termin.hop (jmp0 nb.th.there)⟩) s4.g.bo
        (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none)).soft s4.g.bo =
      some (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none) := by
    simp [newS, HoonMap.get_put]
  cases hse : sureEmpty (⟨subNed, HoonSet.empty⟩ : Sure LS) with
  | true =>
    rw [softBond_empty (newS (emitS s4 ⟨[], [Pole.hmp b (flattenNeed subNed) body],
        Termin.hop (jmp0 nb.th.there)⟩) s4.g.bo
          (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none))
      PB.ok.nodrop _ _ hsoft _ hse region] at hsb
    cases hsb
  | false =>
  rw [softBond_eq (newS (emitS s4 ⟨[], [Pole.hmp b (flattenNeed subNed) body],
      Termin.hop (jmp0 nb.th.there)⟩) s4.g.bo
        (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none))
    PB.ok.nodrop _ _ hsoft _ hse region] at hsb
  cases hsb
  obtain ⟨S5, hS5⟩ : ∃ S5 : GenSf TM, S5 = bornS s4 ⟨[], [Pole.hmp b (flattenNeed subNed) body],
      Termin.hop (jmp0 nb.th.there)⟩
      (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none) region := ⟨_, rfl⟩
  have h6' : rp (CGoalL.next (softLaz (s4.g.bo + 4) subNed) (jmp0 (s4.g.bo + 3))) region S5 = some (nt, s6) := by
    rw [hS5]; exact h6
  have X : CallExtX (fun o => o = epil) s4 S5 region := by
    rw [hS5]
    refine (born_extX PB.ok _ ?_ ?_ ?_ _ ?_ hr4 (fun hk => by cases hk) rfl region
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact G4.th_soft) rfl hnd hsc rfl hvoid
      (fun hk => by cases hk) (fun _ ep body ha => by cases ha; exact hepB) (Nat.le_refl 2)
      (fun _ => ⟨epil, body, rfl⟩) (fun hk => by cases hk)
      (fun _ ep body ha o' c' hc' => by cases ha; exact hepO o' c' hc') (fun _ => rfl)
      (fun hk => by cases hk) (fun _ ep body ha => by cases ha; rfl)
      (fun _ => par_nil_of_unp G4.th_blk) (fun _ => hnl')
      (fun _ ep body ha => by cases ha; exact ⟨epi_of_unp hepS rfl, hepT⟩) (fun hk => by cases hk)).mono
      (fun o h => by obtain ⟨_, bd, h⟩ := h; cases h; rfl)
    · intro t ht
      simp [finTargets, jmp0] at ht
      rw [ht]; exact ht4
    · intro x hx
      simp [Opt.blockDefs, Opt.aliasDst] at hx
    · intro x hx
      simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      exact hr4 x hx
    · intro _
      simp [newRec, finTargets, jmp0]
  have hNB : ∀ x, NoDef s4 x → NoDef S5 x := fun x hN => by
    rw [hS5]
    exact hN.born _ _ _ (by simp [Opt.blockDefs, Opt.aliasDst]) (fun hk => by cases hk) rfl
  have hbo5 : S5.g.bo = s4.g.bo + 5 := by rw [hS5]; rfl
  have hb5 : ∃ bk, HoonMap.get (unpM S5.g) (s4.g.bo + 3) = some bk ∧ bk.par = [] := by
    refine ⟨hopB (s4.g.bo + 2), ?_, rfl⟩
    rw [hS5, bornS_unpM, if_pos rfl]
  have hso5 : HoonMap.get S5.soft (s4.g.bo + 3) = none := by
    rw [hS5, bornS_soft, if_neg (by omega), if_neg (by omega)]
    exact PB.ok.soft_none (by omega)
  -- the pass of (HOME): the bracket, then the birth; the registers of `sub-ned` are at home of the new call
  -- by the names behind the bracket (the last conclusion of `bracket_pre`, from the field `names` of the posts)
  have hFQ : FamP (rew sx R) S5 laz nb.laz := fun hG0 => by
    obtain ⟨g4, f4⟩ := PB.fam (FamG.reSet.2 hG0)
    have hn4 : ∀ r ∈ flattenNeed subNed, NoFam s4 r := fun r hr => f4.noFam (hun r hr).noFam (hreg r hr).2
    have hren : renBlob (unproxy s4.g.cond) (⟨[], [Pole.hmp b (flattenNeed subNed) body],
        Termin.hop (jmp0 nb.th.there)⟩ : Blob) =
        ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop (jmp0 nb.th.there)⟩ := by
      show (⟨[], [Pole.hmp b ((flattenNeed subNed).map (unproxy s4.g.cond)) body],
        Termin.hop (jmp0 nb.th.there)⟩ : Blob) = _
      rw [map_unproxy_fix (v := flattenNeed subNed) hsc]
    obtain ⟨hH5, hold, hgrow⟩ := g4.1.born PB.ok ⟨[], [Pole.hmp b (flattenNeed subNed) body],
        Termin.hop (jmp0 nb.th.there)⟩
      (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none) region rfl rfl
      (fun _ ep bd ha => by cases ha; exact hepB)
      (fun x hx => by
        rw [hren] at hx
        simp [bregs, Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        exact hn4 x hx)
      hn4
      (fun r hr => (hepQ r hr (hnl r hr) (hun r hr)).home (PB.defs r (hreg r hr).2 (hnl r hr) (hno r hr)) _ rfl rfl)
      (fun hk => by cases hk)
    have hsp : ∀ e ∈ nb.laz.ents, HoonMap.get S5.sofp e.o = HoonMap.get s4.sofp e.o := fun e he =>
      X.sofp_old _ (EntAt.lt PB.ok (PB.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).2)
    have f5 : FamFr (rew sx R) S5 := by
      rw [hS5]; exact FamFr.ofBorn (f4.reL hR) (fun x hx => (hreg x hx).1) hold hgrow
    refine ⟨⟨by rw [hS5]; exact hH5, fun x hx o c' hc' hf => ?_, fun e he p hp r hr => ?_⟩, f5⟩
    · have hx4 : BlkReg s4 nb.laz x :=
        hx.imp id (fun ⟨e, he, hp, hy⟩ => ⟨e, he, by rw [← hsp e he]; exact hp, hy⟩)
      rw [hS5] at hc' hf
      rcases hold o c' x hc' hf with ⟨_, hxn⟩ | ⟨c0, hc0, hf0⟩
      · rcases (PB.regs _ hx4.mem).1 with h | h
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg x hxn).2 h)
        · exact hnl x hxn h
      · exact g4.2.1 x hx4 o c0 hc0 hf0
    · rw [hsp e he] at hp
      obtain ⟨c0, hc0, hf0⟩ := g4.2.2 e he p hp r hr
      obtain ⟨c', hc', hf'⟩ := hgrow _ c0 r hc0 hf0
      exact ⟨c', by rw [hS5]; exact hc', by rw [hS5]; exact hf'⟩
  have hXB : ∀ x, x ∈ Opt.poleRegs (Pole.hme b (flattenNeed subNed) body) → R ≤ x := fun x h => (hreg x h).1
  have PQ : PostNH (rew sx R) S5 laz th region ⟨nb.laz, jmp0 (s4.g.bo + 3)⟩ :=
    (PB.rew_base hR hXB).extX X (fun o ho e => by
        have h1 : o < sx.g.bo := ho
        omega) (fun q hq e => hepE q hq e) (by omega) hb5 hso5
      (by rw [hS5]; exact celLab_bornS_head _ _ _ region) (by
      rw [hS5]
      exact bornS_jmps s4 _ _ region (T := fun x => x = nb.th.there)
        (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr ht) (fun _ => Or.inr rfl))
      (fun x _ _ hN => hNB x hN)
      (by
        rw [hS5]
        exact bornS_noJmp s4 _ _ region (NoJmp.of_ge PB.ok (by omega)) (Or.inr (Nat.le_refl _))
          (fun hm => by
            have e : s4.g.bo + 3 = nb.th.there := List.mem_singleton.1 hm
            omega)
          (fun _ e => by
            have e' : nb.th.there = s4.g.bo + 3 := e
            omega))
      (by rw [hS5]; exact own_bornS PB.ok _ _ region rfl (fun _ ep body ha => by cases ha; exact hepB) (by omega))
      (by
        rw [hS5]
        exact EJ.born s4 _ _ region PB.ok (T := fun x => x = nb.th.there)
          (fun t ht => by simp [finTargets, jmp0] at ht; exact Or.inr ht) (fun _ => Or.inr rfl))
      (fun h => by
        rw [hS5]
        exact BornP.born s4 _ _ region PB.ok (n := sx.g.bo) (th1 := nb.th.there) PB.bo_le h ht4
          (fun g hg => by simp [finTargets, jmp0] at hg; exact hg) (fun _ => rfl)
          (fun _ ep body ha => by cases ha; exact ⟨hepB, fun u hu => hepF u hu _⟩))
      (by
        have ok5 := X.ok
        rw [hS5] at ok5 ⊢
        exact ChainN.born s4 _ _ region PB.ok ok5
          (fun t ht => by simp [finTargets, jmp0] at ht; rw [ht]; exact ht4) (fun _ => ht4))
      hFQ
      (by
        rw [hS5]
        refine Names.born ((PB.rew_base hR hXB).names) PB.ok PB.bo_le _ _ region rfl (fun x hx => ?_)
          (fun x hx => Or.inl (hreg x hx).1) (fun hk => by cases hk)
        have hren : renBlob (unproxy s4.g.cond) (⟨[], [Pole.hmp b (flattenNeed subNed) body],
            Termin.hop (jmp0 nb.th.there)⟩ : Blob) =
            ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop (jmp0 nb.th.there)⟩ := by
          show (⟨[], [Pole.hmp b ((flattenNeed subNed).map (unproxy s4.g.cond)) body],
            Termin.hop (jmp0 nb.th.there)⟩ : Blob) = _
          rw [map_unproxy_fix (v := flattenNeed subNed) hsc]
        rw [hren] at hx
        simp [bregs, Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        exact Or.inl (hreg x hx).1)
  have eo4 : ∀ q ∈ entries (A 0) nb.laz whole, q.o < s4.g.bo := fun q hq => EntAt.lt PB.ok (PB.ent q hq).2
  have NP : NewNeed E (rew s4 R) S5 region (softLaz (s4.g.bo + 4) subNed) := by
    rw [hS5]
    exact born_newNeed hEB (s0 := rew s4 R) PB.ok rfl _ _ region subNed
      (fun r hr => ⟨(hreg r hr).1, hr4 r hr⟩) hnd hsc hnn hnb hnlo' rfl rfl
      (by show env.need b = some (needToOrd subNed); rw [hord]; exact hbn)
      (fun r hr => by
        have h0 := hNB r (PB.defs r (hreg r hr).2 (hnl r hr) (hno r hr))
        rw [hS5] at h0
        exact h0) rfl (fun _ ep body ha => by cases ha; exact hepB)
  -- the view clauses of the operand of the pair's tail, in the form between two sides: the registers of `sub-ned`
  -- join the side at the step from `rew sx R` to `sx` and ride through the bracket (`VB`); the birth of the soft
  -- call of the deferred `%mean` moves them into the entry at the new soft label (`VwG.bornMean`)
  have VQ : Total.VwTodo → Total.VwG (rew sx R) S5 laz.ents th.there (flattenNeed laz.sure.ned)
      (nb.laz.ents ++ (softLaz (s4.g.bo + 4) subNed).ents) (s4.g.bo + 3)
      (flattenNeed nb.laz.sure.ned ++ flattenNeed (softLaz (s4.g.bo + 4) subNed).sure.ned) := fun hT =>
    Total.VwG.freshThen (s := rew sx R) (s' := sx) rfl rfl rfl rfl (Nat.le_refl _) hR
      (fun ents y b j hb hj r hr hm => by
        obtain ⟨b', hb', hf⟩ := Total.viewE_args_open hb hj hr
        exact (hun r hm).blk y b' hb' (List.mem_append_right _ hf))
      (fun r hr => (hreg r hr).1)
      (PB.toPostN1.toPostN0.vwgThen hG
        (VB hT (flattenNeed subNed) (fun x hx => by simpa [Opt.poleRegs] using hx)
          (fun x hx => ⟨(hreg x hx).2, hnl x hx⟩))
        (by
          have ok5 := X.ok
          rw [hS5] at ok5 ⊢
          exact Total.VwG.bornMean PB.ok ok5 ht4 rfl
            (fun e he => eo4 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)) hsc))
      (fun F o c hc q hq _ hm => (((hun _ hm).call o c hc).2.2 q hq).1 rfl)
  obtain ⟨VW, hpb, PP, gb, EQT⟩ := pair_tailB_core (gul := gul) env code PreOK.envIf hE rp p hp region PQ.toH
    VQ
    (by
      -- nothing jumps to the head of the born call (track V 6, 2026-12-24: the binder `hNJf` of the pair tail)
      show NoJmp S5 (s4.g.bo + 3)
      rw [hS5]
      exact bornS_noJmp s4 _ _ region (NoJmp.of_ge PB.ok (by omega)) (Or.inr (Nat.le_refl _))
        (fun hm => by
          have e : s4.g.bo + 3 = nb.th.there := List.mem_singleton.1 hm
          omega)
        (fun _ e => by
          have e' : nb.th.there = s4.g.bo + 3 := e
          omega))
    (sK := rew s4 R) (by show sx.g.bo ≤ s4.g.bo; exact PB.bo_le) (by show s4.g.bo ≤ S5.g.bo; omega)
    (Nat.le_refl _) eo4
    (fun q hq p' hp' => by
      rw [X.sofp_old _ (eo4 q hq)] at hp'
      exact PB.ok.lab_lt hp')
    NP
    (fun r hr hr' => by
      rw [lazyRegs_softLaz] at hr
      rcases (PB.regs _ hr').1 with hx | hx
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg r hr).2 hx)
      · exact hnl r hr hx)
    (fun x hx => hE.mono s4 S5 x (gB x hx) (X.sofp_old _ (eo4 x hx))
      (fun p' hp' => X.soft_old _ (PB.ok.lab_lt hp')))
    (rides_of_empty env.cod p _ (by rw [hbunt]; exact sureEmpty_bunt))
    (by rw [hS5]; exact EnvIf.born _ _ region hp4 (fun hk => (hk rfl).elim)) h6' h7
    (fun h => absurd (show s4.g.bo + 3 < sx.g.bo from h) (by have h' : sx.g.bo ≤ s4.g.bo := PB.bo_le; omega))
    (fun _ => by
      rw [hS5]
      refine ⟨fun x hx => ?_, fun e he p' hp' r hr => ?_⟩
      · rcases hx with hx | ⟨e, he, hp', _⟩
        · cases hx
        · have he' : e ∈ [(⟨s4.g.bo + 4, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] := he
          rw [List.mem_singleton.1 he', bornS_sofp, if_pos rfl] at hp'
          cases hp'
      · have he' : e ∈ [(⟨s4.g.bo + 4, [], ⟨subNed, HoonSet.empty⟩⟩ : LazyEnt LS)] := he
        rw [List.mem_singleton.1 he'] at hp' hr
        rw [bornS_sofp, if_pos rfl] at hp'
        cases hp'
        exact ⟨bornRec (newRec s4.g.bo 2 b none subNed NeedOrd.none 0 nb.th.there (some (epil, body)) none)
          s4.g.bo, by rw [bornS_soft, if_pos rfl], Or.inl hr⟩)
  -- the view of the whole case from `rew sx R`, with no guard: an old label that is soft behind the birth was
  -- soft behind the bracket (the birth keeps the old labels), so soft in `sx`
  refine ⟨hpb, PP, VW (fun l hl h => PB.toPostN1.toPostN0.softWas hG l hl (by
    rw [X.sofp_old l (Nat.lt_of_lt_of_le (show l < sx.g.bo from hl) PB.bo_le)] at h
    exact h)), gb, ?_⟩
  -- the equation
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hRd hSome
  cases fuel with
  | zero => simp [nommF, nommA] at hSome
  | succ m =>
    have hn : nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) =
        tbind (nommA libT gul ans m w.trace subj p) fun trap =>
          nommA libT gul ans m (ans.frm b k trap :: w.trace) subj q := by
      simp only [nommA, nommStepA, tbind_ret]
    have hhd : hinted env.cod (Nomm.mean p b q body k) = some true := rfl
    have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr =>
      hasParts_hinted env.cod _ r.1 r.2.1 hhd (hRd r hr)
    have hFh := hF.1.meanDyn.hintD
    rw [hn] at hSome
    have hSh : (nommA libT gul ans m w.trace subj p).isSome = true := tbind_isSome _ _ hSome
    obtain ⟨fc, fP, hT⟩ := EQT w subj rs m f hW hN hRA hO.pred ⟨hFh.1, hF.2⟩
      (fun r hr => ridesOn_parts env.cod p r.1 r.2.1 (hH r hr)) hSh
    have hT' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans m w.trace subj p with
          | some (Tone.zero c) => KS (gul := gul) w S5 (CGoalL.next (softLaz (s4.g.bo + 4) subNed) (jmp0 (s4.g.bo + 3))) c fP
              ((nb.laz, subj, fc) :: rs)
          | x => x) := hT
    cases hcv : nommA libT gul ans m w.trace subj p with
    | none => rw [hcv] at hSh; cases hSh
    | some tc =>
      rw [hcv] at hT' hSome
      cases tc with
      | one x =>
        refine ⟨f, fun K _ _ => ?_⟩
        rw [hn, hcv]; exact hT'
      | two x =>
        refine ⟨f, fun K _ _ => ?_⟩
        rw [hn, hcv]; exact hT'
      | zero c =>
        have hSq : (nommA libT gul ans m (ans.frm b k c :: w.trace) subj q).isSome = true := hSome
        -- the world and the riders, old for `sx` and for `s4`
        have hWx : WOld w sx (laz :: rs.map (·.1)) :=
          ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hR, fun e he => ⟨(hW.frames e he).1, fun r hr => by
            obtain ⟨a1, a2⟩ := (hW.frames e he).2 r hr
            have a1' : r < R := a1
            exact ⟨Nat.lt_of_lt_of_le a1' hR, a2⟩⟩, by wold_good⟩
        have hNx : NeedsOK sx (rs.map (·.1)) := fun l hl =>
          ⟨fun r hr => by
            have a1 : r < R := (hN l hl).1 r hr
            exact Nat.lt_of_lt_of_le a1 hR, (hN l hl).2⟩
        have rlt : ∀ r ∈ rs, ∀ y ∈ lazyRegs r.1, y < R := fun r hr y hy =>
          (hN r.1 (List.mem_map_of_mem hr)).1 y hy
        have hW4 : WOld w s4 (((nb.laz, subj, fc) :: rs : List Rider).map (·.1)) := WOld.post0 PB.toPostN0 hWx
        have hN4 : NeedsOK s4 (((nb.laz, subj, fc) :: rs : List Rider).map (·.1)) := fun l hl => by
          rcases List.mem_cons.1 hl with rfl | hl
          · exact ⟨G4.regs, fun e he => (G4.ent e he).lt PB.ok⟩
          · exact NeedsOK.post0 PB.toPostN0 hNx l hl
        have hRA4 : RidersApart ((nb.laz, subj, fc) :: rs) := RidersApart.post0 PB.toPostN0 hNx hRA subj fc
        have hH4 : ∀ r ∈ ((nb.laz, subj, fc) :: rs : List Rider), hasParts r.1.sure r.2.1 = true := fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · show hasParts nb.laz.sure subj = true
            rw [hbunt]; exact hasParts_bunt subj
          · exact hH r hr
        have hdis : ∀ r ∈ ((nb.laz, subj, fc) :: rs : List Rider), ∀ y ∈ lazyRegs r.1,
            y ∉ flattenNeed subNed := fun r hr y hy hyS => by
          rcases List.mem_cons.1 hr with rfl | hr
          · rcases (PB.regs y hy).1 with hx | hx
            · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg y hyS).2 hx)
            · exact hnl y hyS hx
          · have := rlt r hr y hy
            have := (hreg y hyS).1
            omega
        -- (BORN-MEAN): the run from the head is the run from `then.nex-fol2` with one mean frame
        obtain ⟨fr, mK, hfr, hmK, hBorn⟩ := born_law2C (gul := gul) PB.ok nb.th.there ⟨bk4, hbk4, hpar4⟩ G4.th_soft b body subNed
          hnlo' hnl' hnd hsc none NeedOrd.none 0 (some (epil, body)) none region (by rw [← hS5]; exact X)
          w c fP ((nb.laz, subj, fc) :: rs) hW4 hN4 hRA4 hdis hH4 hvoid
          (fun z a hz hza => trap_cell (gul := gul) hc htc hF.1 (nommA_prod hO hcv).choose_spec hz hza)
        have hBorn' : KS (gul := gul) w S5 (CGoalL.next (softLaz (s4.g.bo + 4) subNed) (jmp0 (s4.g.bo + 3))) c fP
              ((nb.laz, subj, fc) :: rs) =
            RunS (gul := gul) { w with store := mK, trace := fr :: w.trace } s4 (jmp0 nb.th.there)
              (riders nb.th.there ((nb.laz, subj, fc) :: rs)) := by
          rw [← hBorn, hS5, riders_cons]
          rfl
        -- the frame of the born blocks is alike to the frame of the reference (the node facts `hot`, `cold`)
        obtain ⟨hnbT, hfitT, hheadT, hcellT⟩ := Fits.meanTrapA hc hO hF.1 hcv
        have hfrE : blurT fr = blurT (Tag.mean, c) := hfr.alike hO hnl' hnd hord hbn hnbT hfitT hheadT hcellT
        -- the two traces are the same up to the content of mean frames
        have hbl : RunSpec.blur (nommA libT gul ans m (fr :: w.trace) subj q) =
            RunSpec.blur (nommA libT gul ans m (ans.frm b k c :: w.trace) subj q) :=
          nommA_blur_top hO m w.trace subj q _ _ (by rw [hfrE, hO.frm])
        have hSq' : (nommA libT gul ans m (fr :: w.trace) subj q).isSome = true := by
          rw [blur_isSome hbl]; exact hSq
        -- the bracket, in the world with the store that the bond left
        have hWm : WOld { w with store := mK } sx (laz :: rs.map (·.1)) :=
          ⟨fun k x hk => by
            by_cases hkS : k ∈ flattenNeed subNed
            · exact (hreg k hkS).2
            · have hk' : HoonMap.get w.store k = some x := by rw [← hmK k hkS]; exact hk
              exact hWx.store k x hk', hWx.frames, by wold_good⟩
        obtain ⟨f', hB⟩ := EQB { w with store := mK } (fun t => fr :: t) subj rs m fc
          (fun m' => by simp [execPole, localPole, popTrace])
          hWm (traceG_mean hfrE hWx.good) hNx hRA hLA hO.pred ⟨hFh.2, hF.2⟩ hH hSq'
        have hB2 : RunSpec.blur (RunS (gul := gul) { w with store := mK, trace := fr :: w.trace } s4 (jmp0 nb.th.there)
              (riders nb.th.there ((nb.laz, subj, fc) :: rs))) =
            RunSpec.blur (match nommA libT gul ans m (fr :: w.trace) subj q with
              | some (Tone.zero v) => KS (gul := gul) { w with store := mK } sx (CGoalL.next laz th) v f' rs
              | r => r) := hB
        have e2 : nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) =
            nommA libT gul ans m (ans.frm b k c :: w.trace) subj q := by
          rw [hn, hcv]; rfl
        refine ⟨f', fun K _ hK => ?_⟩
        rw [e2]
        refine hT'.trans ?_
        show RunSpec.blur (KS (gul := gul) w S5 (CGoalL.next (softLaz (s4.g.bo + 4) subNed) (jmp0 (s4.g.bo + 3))) c fP
          ((nb.laz, subj, fc) :: rs)) = _
        rw [hBorn']
        refine hB2.trans ?_
        exact blur_match2 hbl _ _ (fun v => hK v mK hmK)

/-- **The law of the deferred `[%mean p b q body k]` with a soft call, `mono` `|`** (sub-form 3 of SPEC-CASES
6.9 when `+sound` of `p` and the need of the arm is false: (BORN-MEAN)), whatever soft calls are open, in every
class of needs given entry by entry that holds the born entry (`BornIn`): from the laws of `p` and `q`.  Of
`env` it takes that the need of an arm has no `%lax` part (`EnvOK`).  Premises that are facts of the analysis:
`CodeOK`, a normal bell sock (they give (TRAP-CELL), `trap_cell`) and a bell sock that is not `%void`. -/
theorem law_meanDefer_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) (bNed : NeedOrd) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hk : meanKonst env b = none) (hbn : env.need b = some bNed) (hs : snd p bNed = false)
    (hc : CodeOK libT code) (htc : Drv.sockNorm b.less = true) (hvoid : b.less ≠ Sock.void)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.mean p b q body k)) env code sup
      (Nomm.mean p b q body k) :=
  law_meanDefer_of (gul := gul) env snd code sup p b q body k bNed hE hk hbn (fun _ hnd hord hnn hnb =>
    defer_soft (gul := gul) env snd code hE hEB hen _ _ p q b body k hp.next hq.next hbn hs (hen.nolax b _ hbn) hc htc hvoid hnd
      hord hnn hnb)

end Formalization.SkaModel.RunSpec
