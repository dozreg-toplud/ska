import lemmas.RunS.RunHintDrop
import lemmas.RunS.RunMeanMono
import lemmas.RunS.RunBornTail
import lemmas.RunS.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%mean p b q body k]` with a constant (sub-form 2 of SPEC-CASES 6.9, Hoon lines 4303 to 4343)

Track RN1, round of 2026-12-16 (Fable).  `+mean-konst` (Hoon line 4603) gives `[~ n]`: the arm of the trap is
pure and its product is known (since the round of 2026-12-22: known whole to `+eval-finalized` from the bell
alone, `env.konst b`).  Then `b-ned` is `[%none ~]`, so `+need-ord-alloc-regs` makes no register and
`sub-v` is empty:

```
=^  nex   gen  simple-next
=^  nex=next  gen  (past-if nex q.nomm region)
=^  epil  gen  (emit ~ ~[[%hce n body]] %hop then.nex)
=^  nex-fol1  gen  $(nomm q.nomm, goal nex(then [~ epil]))
=^  nex-fol2=next  gen  (lazy-bound nex-fol1 region)
=^  prol  gen  (emit ~ ~[[%hcp n body]] %hop then.nex-fol2)
::  (sound p.nomm [%none ~]) is & (+sound-far, line 8002): no soft call
=^  nex-trap  gen  $(nomm p.nomm, goal [%next (lazy-from-need [%none ~]) ~ prol])
(copy nex-trap laz.nex-fol2)
```

The code of the trap formula `p` runs first, toward a need that asks nothing: its product is dropped, a crash
or a block of it is that of the plain interpreter.  Then `%hcp n` pushes `[%meac n]`, the code of `q` runs,
`%hce n` pops the frame.  The plain interpreter pushes `[%mean trap]`, `trap` the product of `p`.  The two
frames are mean frames, so the two traces are the same up to the content of mean frames, and the plain
interpreter does not read that content (`nommF_blur`): (RUN), which is stated up to it, holds.

When `+sound` of `p` and `[%none ~]` is false the Hoon goes to `+soft-new` and `+soft-bond`, and `+soft-bond`
crashes at `+ent-ne` (the need is empty).  The model fails there too (`softBond_empty`), so the law says nothing
of that path; in the Hoon the path is dead (`+sound-far` is `&` at `%none`, line 8002).

Nothing here says that `n` is the product of the trap's arm: (RUN) does not see the content of a mean frame.
That statement is (MEAN) of SPEC-CASES 6.9, `MeanOK` at the end of this file.

Contents: `blur_isSome`, `blur_match`, `meanKonstS`, `meanKonstR`, `konst_core`, `konst_nextS`, `konst_nextH`,
`runLCS2_meanKonst`, `runH_meanKonst`, `law_meanKonst`, `law_meanKonst_H`, `MeanOK`.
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

/-- Two outcomes that are the same up to the content of mean frames are both there or both not. -/
theorem blur_isSome {a b : Option Tone} (h : RunSpec.blur a = RunSpec.blur b) : a.isSome = b.isSome := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb => cases tb <;> simp [RunSpec.blur] at h
  | some ta => 
    cases b with
    | none => cases ta <;> simp [RunSpec.blur] at h
    | some tb => rfl

/-- What follows a product is the same when two outcomes are the same up to the content of mean frames. -/
theorem blur_match {a b : Option Tone} (h : RunSpec.blur a = RunSpec.blur b) (K : Noun → Option Tone) :
    RunSpec.blur (match (generalizing := false) a with | some (Tone.zero v) => K v | r => r) =
      RunSpec.blur (match (generalizing := false) b with | some (Tone.zero v) => K v | r => r) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb => cases tb <;> simp [RunSpec.blur] at h
  | some ta =>
    cases b with
    | none => cases ta <;> simp [RunSpec.blur] at h
    | some tb =>
      rcases blur_cases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
      · rfl
      · rfl
      · exact h

/-- The model of `$` at `[%mean p b q body k]` when `+mean-konst` gives the constant `n` (Hoon lines 4303 to
4343 at `konst` `[~ n]`), over the runs `rp` of the trap formula and `rq` of the hinted formula, `mono` `|`.
`+need-ord-alloc-regs` of `[%none ~]` is `[%none ~]` and makes no register. -/
def meanKonstS (snd : Nomm → NeedOrd → Bool) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (n body : Noun) : CGoalL LS → List Nat → CMS TM (NextL LS) := fun goal region => do
  let nex ← liftS (simpleNextL goal)
  let nex ← liftS (pastIfL snd nex q region)
  let epil ← liftS (emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩)
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← liftS (lazyBound nexFol1 region)
  let prol ← liftS (emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩)
  let nexArg0 : NextL LS := ⟨ofSure Sure.bunt, jmp0 prol⟩
  let nexArg ← (if snd p NeedOrd.none then pure nexArg0 else do
    softNew prol 2 b Option.none Need.none NeedOrd.none 0 nexFol2.th.there (some (epil, body))
    softBond nexArg0 region : CMS TM (NextL LS))
  let nexTrap ← rp (CGoalL.next nexArg.laz nexArg.th) region
  copyLS nexTrap nexFol2.laz

/-- The same at `mono` `&`, in `CM`: the model fails when `+sound` of `p` and `[%none ~]` is false. -/
def meanKonstR (snd : Nomm → NeedOrd → Bool) (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm)
    (n body : Noun) : CGoalL LS → List Nat → CM TM (NextL LS) := fun goal region => do
  let nex ← simpleNextL goal
  let nex ← pastIfL snd nex q region
  let epil ← emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← lazyBound nexFol1 region
  let prol ← emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩
  if !(snd p NeedOrd.none) then fun _ => Option.none else do
  let nexTrap ← rp (CGoalL.next (ofSure Sure.bunt) (jmp0 prol)) region
  copyL nexTrap nexFol2.laz

set_option maxHeartbeats 3200000 in
/-- **(MEAN) with a constant** (SPEC-CASES 6.9, sub-form 2), toward a goal with a need, from the steps of its
run.  The trap formula runs toward the empty need; the bracket of the hinted formula is between `%hcp n` and
`%hce n`; the frame of the code is `[%meac n]` where the plain interpreter has `[%mean trap]`. -/
theorem konst_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (n body : Noun) (k : Option Noun)
    (hk : meanKonst env b = some n)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s2 s3 s4 s5 s6 sb : GenSf TM}
    {n1 nf nb nt nex : NextL LS} {epil prol : Nat}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (h1 : liftS (pastIfL snd ⟨laz, th⟩ q region) sa = some (n1, s1))
    (h2 : liftS (emit ⟨[], [Pole.hce n body], Termin.hop n1.th⟩) s1 = some (epil, s2))
    (h2q : rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3))
    (h3 : liftS (lazyBound nf region) s3 = some (nb, s4))
    (h5 : liftS (emit ⟨[], [Pole.hcp n body], Termin.hop nb.th⟩) s4 = some (prol, s5))
    (h6 : rp (CGoalL.next (ofSure Sure.bunt) (jmp0 prol)) region s5 = some (nt, s6))
    (h7 : liftS (copyL nt nb.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code sup (Nomm.mean p b q body k) laz th sa sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨hp5, PB, VB, gB, hbunt, EQB⟩ := bracket_core (gul := gul) env snd code hpre hE hen rq q hq (Pole.hce n body)
    (Pole.hcp n body) rfl rfl hpa hok hG hg hS (fun x hx => by cases hx) (fun x hx => by cases hx)
    (fun _ _ => rfl) (fun _ _ => rfl) h1 h2 h2q h3 h5 (fun _ x hx => by cases hx) (fun _ x hx => by cases hx)
  have PB := PB.toPostN (fun x _ h => by rcases h with h | h <;> cases h)
  obtain ⟨hpb, PP, gb, EQT⟩ := pair_tailGoal (gul := gul) env code hpre hE rp p hp region PB.toH
    -- the ops `%hce` / `%hcp` read no register: the bracket's view with no rider, and the need of the pair asks
    -- nothing
    (fun hT => by
      have h := VB hT [] (fun x hx => by cases hx) (fun x hx => by cases hx) (fun x hx => by cases hx)
      rw [List.append_nil, List.append_nil] at h
      have e : flattenNeed nb.laz.sure.ned ++ flattenNeed (Sure.bunt : Sure LS).ned = flattenNeed nb.laz.sure.ned :=
        List.append_nil _
      rw [e]
      exact h) (surP := Sure.bunt)
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    (by simp [Sure.bunt, flattenNeed])
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    trivial rfl trivial gB (rides_of_empty env.cod p _ (by rw [hbunt]; exact sureEmpty_bunt)) hp5 h6 h7 (fun _ => rfl)
    (fun _ r hr => by simp [Sure.bunt, flattenNeed] at hr)
  refine ⟨hpb, PP, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hSome
  cases fuel with
  | zero => simp [nommF, nommA] at hSome
  | succ m =>
    have hn : nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) =
        tbind (nommA libT gul ans m w.trace subj p) fun trap =>
          nommA libT gul ans m (ans.frm b k trap :: w.trace) subj q := by
      simp only [nommA, nommStepA, tbind_ret]
    have hhd : hinted env.cod (Nomm.mean p b q body k) = some true := rfl
    have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr =>
      hasParts_hinted env.cod _ r.1 r.2.1 hhd (hR r hr)
    have hFh := hF.1.meanDyn.hintD
    rw [hn] at hSome
    have hSh : (nommA libT gul ans m w.trace subj p).isSome = true := tbind_isSome _ _ hSome
    obtain ⟨fc, fP, hT⟩ := EQT w subj rs m f hW hN hRA hO.pred ⟨hFh.1, hF.2⟩
      (fun r hr => ridesOn_parts env.cod p r.1 r.2.1 (hH r hr)) hSh
    have hT' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans m w.trace subj p with
          | some (Tone.zero c) => RunNexS (gul := gul) w s5 ⟨nb.laz, jmp0 prol⟩ subj fc
              (riders prol ((ofSure Sure.bunt, c, fP) :: rs))
          | x => x) := hT
    cases hcv : nommA libT gul ans m w.trace subj p with
    | none => rw [hcv] at hSh; cases hSh
    | some tc =>
      rw [hcv] at hT' hSome
      cases tc with
      | one x =>
        refine ⟨f, ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
            | r => r)
        rw [hn, hcv]; exact hT'
      | two x =>
        refine ⟨f, ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
            | r => r)
        rw [hn, hcv]; exact hT'
      | zero c =>
        have hSq : (nommA libT gul ans m (ans.frm b k c :: w.trace) subj q).isSome = true := hSome
        -- the frame of the code is alike to the frame of the reference (the node fact `konst` of the class)
        obtain ⟨hnbT, hfitT, hheadT, -⟩ := Fits.meanTrapA hc hO hF.1 hcv
        have hfrE : blurT (Tag.meac, n) = blurT (Tag.mean, c) := hO.mean.konst b n c hk hnbT hfitT hheadT
        -- the two traces are the same up to the content of mean frames
        have hbl : RunSpec.blur (nommA libT gul ans m ((Tag.meac, n) :: w.trace) subj q) =
            RunSpec.blur (nommA libT gul ans m (ans.frm b k c :: w.trace) subj q) :=
          nommA_blur_top hO m w.trace subj q _ _ (by rw [hfrE, hO.frm])
        have hSq' : (nommA libT gul ans m ((Tag.meac, n) :: w.trace) subj q).isSome = true := by
          rw [blur_isSome hbl]; exact hSq
        obtain ⟨f', hB⟩ := EQB w (fun t => (Tag.meac, n) :: t) (fun _ => True) subj rs m fc
          (fun m' => by simp [execPole, localPole, popTrace])
          (fun m' _ => by simp [execPole, localPole])
          hW (traceG_mean hfrE hW.good) hN hRA hLA hO.pred ⟨hFh.2, hF.2⟩ hH (fun _ _ _ => trivial) hSq'
        -- the rider of the empty need does nothing
        obtain ⟨bk, hbk, hpar⟩ := PB.goalN.th_blk
        have no : HoonMap.get s5.sofp prol = none := PB.ok.not_label (by
          have h' : HoonMap.get (unpM s5.g) prol = some bk := hbk
          rw [h']; rfl)
        have hBn : ∀ m', fillReq m' (⟨prol, Sure.bunt, c, fP⟩ : Req) = some m' :=
          fun m' => fillReq_empty m' _ _ c fP sureEmpty_bunt
        have z : labs s5 [(⟨prol, Sure.bunt, c, fP⟩ : Req)] = [] :=
          labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact no)
        have hdrop : RunNexS (gul := gul) w s5 ⟨nb.laz, jmp0 prol⟩ subj fc (riders prol ((ofSure Sure.bunt, c, fP) :: rs)) =
            RunS (gul := gul) w s5 (jmp0 prol) (riders prol ((nb.laz, subj, fc) :: rs)) := by
          show RunS (gul := gul) w s5 (jmp0 prol) (about subj prol nb.laz fc ++ riders prol ((ofSure Sure.bunt, c, fP) :: rs)) =
            RunS (gul := gul) w s5 (jmp0 prol) (riders prol ((nb.laz, subj, fc) :: rs))
          rw [riders_cons, riders_cons]
          refine RunS_reqEq w _
            (L := about subj prol nb.laz fc ++ ([⟨prol, Sure.bunt, c, fP⟩] ++ riders prol rs))
            ((ReqEq.refl _).append (ReqEq.drop_nop _ _ hBn)) ?_
          simp only [labs_append, z, List.nil_append]
          rfl
        have e2 : nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) =
            nommA libT gul ans m (ans.frm b k c :: w.trace) subj q := by
          rw [hn, hcv]; rfl
        refine ⟨f', ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
            | r => r)
        rw [e2]
        have hT2 : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (RunNexS (gul := gul) w s5 ⟨nb.laz, jmp0 prol⟩ subj fc
              (riders prol ((ofSure Sure.bunt, c, fP) :: rs))) := hT'
        rw [hT2, hdrop]
        exact hB.trans (blur_match hbl fun v => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs)

/-- **(RUN) at `%mean` with a constant toward a goal with a need, `mono` `|`.** -/
theorem konst_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (n body : Noun) (k : Option Noun)
    (sup : Option Nomm) (hk : meanKonst env b = some n)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rp env code sup p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (meanKonstS snd rp rq p q b n body) env code sup (Nomm.mean p b q body k) := by
  intro laz th region sa sb nex h hps hok hG hg hS
  unfold meanKonstS at h
  obtain ⟨nx, s0, hsn, h⟩ := bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨n1, s1, h1, h⟩ := bind_some h
  obtain ⟨epil, s2, h2, h⟩ := bind_some h
  obtain ⟨nf, s3, h2q, h⟩ := bind_some h
  obtain ⟨nb, s4, h3, h⟩ := bind_some h
  obtain ⟨prol, s5, h5, h⟩ := bind_some h
  obtain ⟨na, s5', ha, h⟩ := bind_some h
  have hd5 : s5.g.drop = false := by
    obtain ⟨_, PB, _⟩ := bracket_core (gul := gul) env snd code PreOK.envIf hE hen rq q hq (Pole.hce n body)
      (Pole.hcp n body) rfl rfl hps hok hG hg hS (fun x hx => by cases hx) (fun x hx => by cases hx)
      (fun _ _ => rfl) (fun _ _ => rfl) h1 h2 h2q h3 h5 (fun _ x hx => by cases hx) (fun _ x hx => by cases hx)
    exact PB.ok.nodrop
  cases hs : snd p NeedOrd.none with
  | false =>
    rw [hs] at ha
    simp only [Bool.false_eq_true, if_false] at ha
    obtain ⟨u, s5a, hnew, hbond⟩ := bind_some ha
    rw [softNew_eq] at hnew
    cases hnew
    rw [softBond_empty (newS s5 prol (newRec prol 2 b none Need.none NeedOrd.none 0 nb.th.there
      (some (epil, body)) none)) hd5 prol (newRec prol 2 b none Need.none NeedOrd.none 0 nb.th.there
      (some (epil, body)) none) (by simp [newS, HoonMap.get_put]) Sure.bunt sureEmpty_bunt
      region] at hbond
    cases hbond
  | true =>
    rw [hs] at ha
    simp only [if_true] at ha
    have ha' : some ((⟨ofSure Sure.bunt, jmp0 prol⟩ : NextL LS), s5) = some (na, s5') := ha
    cases ha'
    obtain ⟨nt, s6, h6, h7⟩ := bind_some h
    exact konst_core (gul := gul) env snd code PreOK.envIf hE hen hc rp rq p q b n body k hk hp hq hps hok hG hg hS h1 h2 h2q h3 h5
      h6 ((twin_copyLS (D := fun _ => False) nt nb.laz).toLift h7)

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem konst_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code)
    (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm) (b : Bell) (n body : Noun) (k : Option Noun)
    (sup : Option Nomm) (hk : meanKonst env b = some n)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rp g r)) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (meanKonstR snd rp rq p q n body g r)) env code sup
      (Nomm.mean p b q body k) := by
  intro laz th region sa sb nex h hps hok hG hg hS
  have h : liftS (meanKonstR snd rp rq p q n body (CGoalL.next laz th) region) sa = some (nex, sb) := h
  unfold meanKonstR at h
  obtain ⟨nx, s0, hsn, h⟩ := liftS_bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨n1, s1, h1, h⟩ := liftS_bind_some h
  obtain ⟨epil, s2, h2, h⟩ := liftS_bind_some h
  obtain ⟨nf, s3, h2q, h⟩ := liftS_bind_some h
  obtain ⟨nb, s4, h3, h⟩ := liftS_bind_some h
  obtain ⟨prol, s5, h5, h⟩ := liftS_bind_some h
  cases hs : snd p NeedOrd.none with
  | false =>
    rw [hs] at h
    simp [liftS] at h
  | true =>
    rw [hs] at h
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨nt, s6, h6, h7⟩ := liftS_bind_some h
    exact konst_core (gul := gul) env snd code PreOK.none hE hen hc (fun g r => liftS (rp g r)) (fun g r => liftS (rq g r))
      p q b n body k hk hp hq hps hok hG hg hS h1 h2 h2q h3 h5 h6 h7

/-- The model of `$` at `%mean` with a constant, `mono` `|`. -/
theorem runLCS2_meanKonst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (n : Noun) (hk : meanKonst env b = some n) :
    (runLCS2 env snd sup (Nomm.mean p b q body k) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      meanKonstS snd (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q b n body := by
  funext goal region
  rw [runLCS2]
  simp only [hk]
  rfl

/-- The same at `mono` `&`. -/
theorem runH_meanKonst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (n : Noun) (hk : meanKonst env b = some n) :
    runH env snd sup (Nomm.mean p b q body k) = fun goal region =>
      liftS (meanKonstR snd (runLCHR env snd true sup p) (runLCHR env snd true sup q) p q n body goal region) := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, hk]
  rfl

/-- **The law of `[%mean p b q body k]` when `+mean-konst` gives a constant, `mono` `|`** (sub-form 2 of
SPEC-CASES 6.9), whatever soft calls are open, in every class of needs given entry by entry: from the laws of
`p` and `q`.  Of `env` it takes (SOUND) only (`EnvOK`), for the sure part that `+past-if` leaves at the
epilogue.  No premise about the constant. -/
theorem law_meanKonst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm)
    (body : Noun)
    (k : Option Noun) (n : Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = some n)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.mean p b q body k)) env code sup
      (Nomm.mean p b q body k) := by
  rw [runLCS2_meanKonst env snd sup p b q body k n hk]
  have hn := konst_nextS (gul := gul) env snd code hE hen hc _ _ p q b n body k sup hk hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold meanKonstS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem law_meanKonst_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm)
    (body : Noun)
    (k : Option Noun) (n : Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = some n)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.mean p b q body k)) env code sup
      (Nomm.mean p b q body k) := by
  rw [runH_meanKonst env snd sup p b q body k n hk]
  have hn := konst_nextH (gul := gul) env snd code hE hen hc (runLCHR env snd true sup p) (runLCHR env snd true sup q) p q b n
    body k sup hk hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none (fun goal region sa r h => ?_) hn, hn⟩
  have h : liftS (meanKonstR snd (runLCHR env snd true sup p) (runLCHR env snd true sup q) p q n body goal
    region) sa = some r := h
  unfold meanKonstR at h
  obtain ⟨nz, s1, hsn, h⟩ := liftS_bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show liftS (simpleNextL (CGoalL.next nz.laz nz.th) >>= _) s1 = some r
  rw [liftS_bind, cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

/-- **(MEAN)** (SPEC-CASES 6.9; reading confirmed by the author on 2026-12-16: "the constant is the product of
the trap for all valid bells for that trap"): the constant that `+mean-konst` (Hoon line 4603) gives for a
`%mean` with the bell `b` is the product of the code of `b` on every subject that fits the sock of `b`.

RESTATED in the round of 2026-12-22 (the fifth Hoon round, `+mean-konst` takes the bell alone): the constant is
`env.konst b`, the data of the product sock of `+eval-finalized` of the bell when that says `pure` and the sock
is known whole; the field `k` of the nomm is not read any more, and the statement does not name it.  (The
statement of 2026-12-16, over `k`, was FALSE of the Hoon of that day: track FIN, run eighteen, the stale constant.)

A statement, NOT a premise: no theorem of this track takes it, because (RUN) is stated up to the content of
mean frames and the constant is nowhere else.  It is not proved here: for the environment of the driver its
truth is the soundness of the sock of `+eval-finalized` under `pure` (track FIN: `efGo_pure`). -/
def MeanOK (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (gul : Noun := A 0) : Prop :=
  ∀ n, meanKonst env b = some n → ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x →
    ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.zero n

end Formalization.SkaModel.RunSpec
