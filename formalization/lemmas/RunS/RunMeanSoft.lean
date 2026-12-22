import lemmas.RunS.RunEpiBorn
import lemmas.RunS.RunChainBorn
import lemmas.RunS.RunMeanDefer
import lemmas.RunS.RunTrapFit
import lemmas.RunS.RunBornMean
import lemmas.RunS.RunPairBorn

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
target: still what a call toward the goal hands back. -/
theorem PostN.extX {sa s4 s5 : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nb : NextL LS}
    {ex : Nat → Prop} (P : PostN sa s4 laz th region nb) (X : CallExtX ex s4 s5 region)
    (hexA : ∀ o, o < sa.g.bo → ¬ ex o) (hexE : ∀ q ∈ entries (A 0) nb.laz whole, ¬ ex q.o)
    {t : Nat} (ht : s4.g.bo ≤ t)
    (hblk : ∃ b, HoonMap.get (unpM s5.g) t = some b ∧ b.par = []) (hsoft : HoonMap.get s5.soft t = none)
    (hJ : Jmps s4 s5 (fun x => x = nb.th.there)) (hD : Defs s4 s5 NoT)
    (hNJ : NoJmp s5 t) (hOw : Own s5 t) (hE : EJ s4.g.bo s4 s5 (fun x => x = nb.th.there))
    (hB : BornP sa.g.bo s4 nb.th.there → BornP sa.g.bo s5 t) (hC : ChainN s4.g.bo s5)
    (hF : FamP sa s5 laz nb.laz)
    (hN : Names sa s5 (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)) :
    PostN sa s5 laz th region ⟨nb.laz, jmp0 t⟩ := by
  have b1 := P.bo_le
  have b2 := X.bo_le
  have r1 := P.re_le
  have r2 := X.re_le
  have eo : ∀ q ∈ entries (A 0) nb.laz whole, q.o < s4.g.bo := fun q hq => EntAt.lt P.ok (P.ent q hq).2
  exact
    { ok := X.ok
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
      keys := P.keys
      lab_new := fun q hq p hp => by
        rw [X.sofp_old _ (eo q hq)] at hp
        exact P.lab_new q hq p hp
      names := hN
      fam := hF }

/-- `PostN.extX` when no old label is taken. -/
theorem PostN.ext {sa s4 s5 : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nb : NextL LS}
    (P : PostN sa s4 laz th region nb) (X : CallExt s4 s5 region) {t : Nat} (ht : s4.g.bo ≤ t)
    (hblk : ∃ b, HoonMap.get (unpM s5.g) t = some b ∧ b.par = []) (hsoft : HoonMap.get s5.soft t = none)
    (hJ : Jmps s4 s5 (fun x => x = nb.th.there)) (hD : Defs s4 s5 NoT)
    (hNJ : NoJmp s5 t) (hOw : Own s5 t) (hE : EJ s4.g.bo s4 s5 (fun x => x = nb.th.there))
    (hB : BornP sa.g.bo s4 nb.th.there → BornP sa.g.bo s5 t) (hC : ChainN s4.g.bo s5)
    (hF : FamP sa s5 laz nb.laz)
    (hN : Names sa s5 (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)) :
    PostN sa s5 laz th region ⟨nb.laz, jmp0 t⟩ :=
  P.extX (X.toX (fun _ => False)) (fun _ _ h => h) (fun _ _ h => h) ht hblk hsoft hJ hD hNJ hOw hE hB hC hF hN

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
    pre s4 ∧ PostNX (fun x => x ∈ Opt.poleRegs opE) sa s4 laz th region nb ∧ Ents E s4 nb.laz ∧
    nb.laz.sure = Sure.bunt ∧
    (sa.g.bo ≤ epil ∧ epil < s4.g.bo ∧ (∀ q ∈ entries (A 0) nb.laz whole, q.o ≠ epil) ∧
      (∀ u, u < sa.g.bo → ∀ o, ¬ Before s4 o epil u) ∧
      (∀ o' c', HoonMap.get s4.soft o' = some c' → ¬ OwnLab o' c' epil) ∧
      (∀ x ∈ Opt.poleRegs opE, x ∉ lazyRegs laz → Unused sa x → Quiet s4 epil x)) ∧
    (∀ {σ : Type} (w : World σ) (T : Trace → Trace) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      (∀ m : Regs, execPole libT w.O gul w.st opE m (T w.trace) = some (Tone.zero (A 0), m, w.trace, w.st)) →
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) → OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup q subj →
      (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
      (nommA libT gul ans n (T w.trace) subj q).isSome = true →
      ∃ f', RunSpec.blur (RunS (gul := gul) (w.tr (T w.trace)) s4 (jmp0 nb.th.there)
          (riders nb.th.there ((nb.laz, subj, f) :: rs))) =
        RunSpec.blur (match nommA libT gul ans n (T w.trace) subj q with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
          | r => r)) := sorry -- STUB (BWD port, script commit): the hand proof is in the next commits (hand2.py)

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
    {subNed : Need} (hnd : (flattenNeed subNed).Nodup) (hord : needToOrd subNed = bNed) (hnn : NoPNN subNed) :
    DeferLawA ans gul E (EnvIf Ev env.need) (meanDeferEnd snd rp rq p q b body bNed subNed) env code sup (Nomm.mean p b q body k)
      subNed := sorry -- STUB (BWD port, script commit): the hand proof is in the next commits (hand2.py)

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
  law_meanDefer_of (gul := gul) env snd code sup p b q body k bNed hE hk hbn (fun _ hnd hord hnn =>
    defer_soft (gul := gul) env snd code hE hEB hen _ _ p q b body k hp.next hq.next hbn hs (hen.nolax b _ hbn) hc htc hvoid hnd
      hord hnn)

end Formalization.SkaModel.RunSpec
