import lemmas.RunS.RunMeanKonst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The deferred `[%mean p b q body k]` at `mono` `|` (sub-form 3 of SPEC-CASES 6.9, Hoon lines 4303 to 4343)

Track RN1, round of 2026-12-16 (Fable).  `+mean-konst` gives `~` and the arm of the trap has a need `b-ned`:

```
=^  sub-ned  gen  (need-ord-alloc-regs b-ned)
=^  nex   gen  simple-next
=^  nex=next  gen  (past-if nex q.nomm region)
=^  epil  gen  (emit ~ ~[[%hme bell sub-v body]] %hop then.nex)
=^  nex-fol1  gen  $(nomm q.nomm, goal nex(then [~ epil]))
=^  nex-fol2=next  gen  (lazy-bound nex-fol1 region)
=^  prol  gen  (emit ~ ~[[%hmp bell sub-v body]] %hop then.nex-fol2)
=/  nex-arg0=next  [(lazy-from-need sub-ned) ~ prol]
=^  nex-arg  gen  ?:  (sound p.nomm b-ned)  [nex-arg0 gen]
                  =.  gen  (soft-new prol %mean bell ~ sub-ned [%none ~] 0 there.then.nex-fol2 `[epil body])
                  (soft-bond nex-arg0 region)
=^  nex-trap  gen  $(nomm p.nomm, goal [%next nex-arg])
(copy nex-trap laz.nex-fol2)
```

The registers of `sub-ned` are made BEFORE `+simple-next`: toward `%done` or `%pick` the register of the goal
is higher than they are.  So the law of what follows `+simple-next` is stated from a state `sx` in which the
registers of `sub-ned` are old but apart from everything (`DeferLawA`): its frame facts are from `sx` with
`re-gen` set back to `R`, the `re-gen` before the registers were made (as `kerf_then_rew` for a call), and its
equation ends in what the goal does with the product WITH the request of `sub-ned` about the trap still riding
(`DeferEqA`).  `defer_next` and `defer_flat` turn such a law into the law of the case toward a goal with a need
and toward `%done` and `%pick`; there the request is dropped (`RunS_drop_rider`, `KS_flat_drop`).

This file proves `DeferLawA` when `+sound` of `p` and `b-ned` holds (`defer_sound`): no soft call.  The trap
has the parts of `sub-ned` ((SOUND)), `%hmp` reads them and pushes `[%meaf bell parts]`, where the plain
interpreter pushes `[%mean trap]`: both are mean frames, and the plain interpreter does not read their content
(`nommF_blur`).

Contents: `PostN.rew_base`, `map_unproxy_fix`, `blur_match2`, `meanDeferEnd`, `meanDeferS`, `runLCS2_meanDefer`,
`DeferEqA`, `DeferLawA`, `defer_sound`, `defer_next`, `defer_flat`, `law_meanDefer_of`, `law_meanDefer_sound`.
((TRAP-CELL) is a theorem since run eighteen of track FIN: `trap_cell`, `RunTrapFit.lean`.)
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

/-- The frame facts of a run from a state hold from the state with `re-gen` set back. -/
theorem PostN1.rew_base {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN1 sa sb laz th region nex W) {R : Nat} (hR : R ≤ sa.g.re) :
    PostN1 (rew sa R) sb laz th region nex W where
  shape := fun hS => P.shape (hS.same rfl)
  celKeep := fun o ho h => P.celKeep o ho (h.same rfl)
  parKeep := fun o ho h => P.parKeep o ho (h.same rfl)
  entReg := EntReg.base P.entReg (Nat.le_refl _) hR
  celG := P.celG
  defs := P.defs.base (sa := rew sa R) hR rfl rfl rfl
  once := P.once
  ok := P.ok
  th_nojmp := fun h => P.th_nojmp (NoJmp.same (s := rew sa R) (s' := sa) h rfl rfl)
  own := ⟨⟨fun o ho h => P.own.old.1 o ho h, P.own.old.2.1, fun h => P.own.old.2.2.1 h,
    fun al h hB => P.own.old.2.2.2 al h hB⟩, fun h => P.own.th h, P.own.g⟩
  bo_le := P.bo_le
  re_le := Nat.le_trans hR P.re_le
  frame := P.frame
  soft_keys := P.soft_keys
  soft_old := P.soft_old
  req_old := P.req_old.base (sa := rew sa R) (Nat.le_refl _) hR rfl
  sofp_old := P.sofp_old
  cond_old := fun k hk => P.cond_old k (Nat.lt_of_lt_of_le hk hR)
  keep := P.keep
  vw := fun w hT hok hG =>
    Total.VwN.rewBase (sa := rew sa R) (P.vw w hT (StOK_rew (s := rew sa R) (M := sa.g.re) hok hR) (hG.rew hR))
      rfl rfl rfl rfl rfl hR
  front := P.front
  th_args := P.th_args
  th_new := P.th_new
  th_blk := P.th_blk
  ent := P.ent
  th_soft := P.th_soft
  regs := fun r hr => ⟨(P.regs r hr).1.elim (fun h => Or.inl (Nat.le_trans hR h)) Or.inr, (P.regs r hr).2⟩
  nodup := P.nodup
  ncond := P.ncond
  cond := fun k e h => (P.cond k e h).elim Or.inl (fun h' => Or.inr ⟨Nat.le_trans hR h'.1, h'.2⟩)
  th_lax := P.th_lax
  jumps := P.jumps.base (sa := rew sa R) (Nat.le_refl _) rfl rfl
  edges := fun hok => (P.edges (hok.same (s' := sa) rfl rfl rfl)).base (sa := rew sa R) rfl rfl
  born := fun hs => P.born (hs.same (s' := sa) rfl rfl)
  chain := fun hs => P.chain (hs.same (s' := sa) rfl rfl)
  tags := P.tags
  ent_tag := P.ent_tag
  blk := P.blk
  lax := P.lax
  norm := P.norm
  normB := P.normB
  keys := P.keys
  lab_new := P.lab_new

/-- The frame facts, the step of the families and (NAMES) of a run from a state hold from the state with `re-gen`
set back. -/
theorem PostN.rew_base {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN sa sb laz th region nex) {R : Nat} (hR : R ≤ sa.g.re) :
    PostN (rew sa R) sb laz th region nex :=
  { toPostN1 := P.toPostN1.rew_base hR
    names := fun x ep hx hr hep he hq =>
      P.names x ep (Nat.lt_of_lt_of_le hx hR) hr hep he (Quiet.reSet.2 hq)
    fam := fun hG => by
      obtain ⟨g, f⟩ := P.fam (FamG.reSet.2 hG)
      exact ⟨g, f.reL hR⟩ }

/-- **What a bracket hands back, from the state with `re-gen` set back below the registers of its ops**: the
plain post (the registers that the ops name are new there). -/
theorem PostNX.rew_base {X : Nat → Prop} {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat}
    {nex : NextL LS} {W : Prop} (P : PostNX X sa sb laz th region nex W) {R : Nat} (hR : R ≤ sa.g.re)
    (hX : ∀ x, X x → R ≤ x) : PostN (rew sa R) sb laz th region nex W :=
  { toPostN1 := P.toPostN1.rew_base hR
    names := fun x ep hx hr hep he hq =>
      P.names x ep (Nat.lt_of_lt_of_le hx hR)
        (fun h => h.elim hr (fun h' => absurd (hX x h') (Nat.not_le_of_lt hx))) hep he (Quiet.reSet.2 hq)
    fam := fun hG => by
      obtain ⟨g, f⟩ := P.fam (FamG.reSet.2 hG)
      exact ⟨g, f.reL hR⟩ }

theorem map_unproxy_fix {c : TM (Nat × List Nat)} : ∀ {v : List Nat}, (∀ x ∈ v, HoonMap.get c x = none) →
    v.map (unproxy c) = v
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, unproxy_fix (h a List.mem_cons_self),
      map_unproxy_fix (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- What follows a product is the same up to the content of mean frames when the two outcomes are, and what
follows is. -/
theorem blur_match2 {a b : Option Tone} (h : RunSpec.blur a = RunSpec.blur b) (K K' : Noun → Option Tone)
    (hK : ∀ v, RunSpec.blur (K v) = RunSpec.blur (K' v)) :
    RunSpec.blur (match (generalizing := false) a with | some (Tone.zero v) => K v | r => r) =
      RunSpec.blur (match (generalizing := false) b with | some (Tone.zero v) => K' v | r => r) := by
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
      · exact hK v
      · rfl
      · exact h

/-- The deferred `%mean` after `+simple-next` (Hoon lines 4317 to 4343 at `konst` `~`), over the runs `rp` of
the trap formula and `rq` of the hinted formula. -/
def meanDeferEnd (snd : Nomm → NeedOrd → Bool) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (body : Noun) (bNed : NeedOrd) (subNed : Need) (nx : NextL LS) (region : List Nat) :
    CMS TM (NextL LS) := do
  let nex ← liftS (pastIfL snd nx q region)
  let epil ← liftS (emit ⟨[], [Pole.hme b (flattenNeed subNed) body], Termin.hop nex.th⟩)
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← liftS (lazyBound nexFol1 region)
  let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
  let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
  let nexArg ← (if snd p bNed then pure nexArg0 else do
    softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
    softBond nexArg0 region : CMS TM (NextL LS))
  let nexTrap ← rp (CGoalL.next nexArg.laz nexArg.th) region
  copyLS nexTrap nexFol2.laz

/-- The deferred `%mean` (Hoon lines 4303 to 4343 at `konst` `~` and the need `bNed` of the arm). -/
def meanDeferS (snd : Nomm → NeedOrd → Bool) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (body : Noun) (bNed : NeedOrd) : CGoalL LS → List Nat → CMS TM (NextL LS) := fun goal region => do
  let subNed ← liftS (needOrdAllocRegs bNed)
  let nex ← liftS (simpleNextL goal)
  meanDeferEnd snd rp rq p q b body bNed subNed nex region

/-- The model of `$` at the deferred `%mean`, `mono` `|`. -/
theorem runLCS2_meanDefer (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (bNed : NeedOrd) (hk : meanKonst env b = none)
    (hbn : env.need b = some bNed) :
    (runLCS2 env snd sup (Nomm.mean p b q body k) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      meanDeferS snd (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q b body bNed := by
  funext goal region
  rw [runLCS2]
  simp only [hk, hbn]
  rfl

/-- **The equation of the deferred `%mean` after `+simple-next`**, from `sx` to `sb` with `nex`: the code is
the plain interpreter on the `%mean`, then what the goal does with the product.  What the goal does is asked in
the two forms that the registers of `subNed` may be left in: the request of `subNed` about a noun that has its
parts still rides (a sound trap: `%hmp` read the registers that the request fills); or the store differs from
the world's only at the registers of `subNed` (a soft call: the bond wrote them, a failed try wrote 0). -/
def DeferEqA (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (subNed : Need)
    (laz : Lazy LS) (th : Jmp) (R : Nat) (sx sb : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w (rew sx R) (laz :: rs.map (·.1)) → NeedsOK (rew sx R) (rs.map (·.1)) →
    RidersApart ((laz, A 0, whole) :: rs) → LabApart sx laz (ridersE rs ++ w.frames) →
    OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommA libT gul ans fuel w.trace subj nm).isSome = true →
    ∃ f', ∀ K : Noun → Option Tone,
      (∀ v trap fP, fits subNed trap = true →
        RunSpec.blur (KS (gul := gul) w sx (CGoalL.next laz th) v f' ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs)) =
          RunSpec.blur (K v)) →
      (∀ v (mK : Regs), (∀ k, k ∉ flattenNeed subNed → HoonMap.get mK k = HoonMap.get w.store k) →
        RunSpec.blur (KS (gul := gul) { w with store := mK } sx (CGoalL.next laz th) v f' rs) = RunSpec.blur (K v)) →
      RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero v) => K v
          | r => r)

/-- **The law of the deferred `%mean` after `+simple-next`**, with registers of `subNed` that are old in `sx`,
not below `R`, no proxies and not of the goal's need. -/
def DeferLawA (ans : CallAns) (gul : Noun) (E : GenSf TM → Req → Prop) (pre : GenSf TM → Prop)
    (run : NextL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (sup : Option Nomm) (nm : Nomm) (subNed : Need) : Prop :=
  ∀ (R : Nat) (laz : Lazy LS) (th : Jmp) (region : List Nat) (sx sb : GenSf TM) (nex : NextL LS),
    run ⟨laz, th⟩ region sx = some (nex, sb) → pre sx → StOK sx → GoalN sx laz th → Ents E sx laz →
    StatPre sx (CGoalL.next laz th) region → R ≤ sx.g.re →
    (∀ x ∈ flattenNeed subNed, R ≤ x ∧ x < sx.g.re) →
    (∀ x ∈ flattenNeed subNed, HoonMap.get sx.g.cond x = none) →
    (∀ x ∈ flattenNeed subNed, x ∉ lazyRegs laz) → (∀ x ∈ flattenNeed subNed, NoDef sx x) →
    (∀ x ∈ flattenNeed subNed, Unused sx x) →
    pre sb ∧ PostN (rew sx R) sb laz th region nex ∧
      (Total.VwTodo → Total.VwN (rew sx R) sb laz th nex) ∧ Ents E sb nex.laz ∧
      DeferEqA ans gul env code sup nm subNed laz th R sx sb nex

set_option maxHeartbeats 3200000 in
/-- **The deferred `%mean` whose trap is sound** (`+sound` of `p` and `b-ned`): no soft call.  The trap
formula runs toward the need `subNed`; `%hmp` reads the parts of the trap and pushes `[%meaf bell parts]`,
the code of `q` runs, `%hme` pops the frame. -/
theorem defer_sound (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (body : Noun) (k : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    {bNed : NeedOrd} (hs : snd p bNed = true) (hbn : env.need b = some bNed) (hnlo : ordNoLax bNed = true)
    {subNed : Need} (hnd : (flattenNeed subNed).Nodup) (hord : needToOrd subNed = bNed) (hnn : NoPNN subNed) (hnb : NoBNN subNed) :
    DeferLawA ans gul E pre (meanDeferEnd snd rp rq p q b body bNed subNed) env code sup (Nomm.mean p b q body k)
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
  simp only [if_true] at ha
  have ha' : some ((⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ : NextL LS), s5) = some (na, s5') := ha
  cases ha'
  obtain ⟨nt, s6, h6, h7c⟩ := bind_some h
  have h7 : liftS (copyL nt nb.laz) s6 = some (nex, sb) :=
    (twin_copyLS (D := fun _ => False) nt nb.laz).toLift h7c
  have huX : ∀ x ∈ flattenNeed subNed, x < sx.g.re ∧ HoonMap.get sx.g.cond x = none :=
    fun x hx => ⟨(hreg x hx).2, hcn x hx⟩
  obtain ⟨hp5, PB, VB, gB, hbunt, EQB⟩ := bracket_core (gul := gul) env snd code hpre hE hen rq q hq
    (Pole.hme b (flattenNeed subNed) body) (Pole.hmp b (flattenNeed subNed) body) rfl rfl hpa hok hG hg hS
    (fun x hx => huX x hx) (fun x hx => huX x hx)
    (fun c hc => by
      show Pole.hme b ((flattenNeed subNed).map (unproxy c)) body = _
      rw [map_unproxy_fix (v := flattenNeed subNed) hc])
    (fun c hc => by
      show Pole.hmp b ((flattenNeed subNed).map (unproxy c)) body = _
      rw [map_unproxy_fix (v := flattenNeed subNed) hc])
    h1 h2 h2q h3 h5 (fun _ x hx => (hun x hx).noFam) (fun _ x hx => (hun x hx).noFam)
  have PQ : PostNH (rew sx R) s5 laz th region ⟨nb.laz, jmp0 prol⟩ := PB.rew_base hR (fun x h => by
    have hx : x ∈ flattenNeed subNed := by
      rcases h with h | h <;> simpa [Opt.poleRegs] using h
    exact (hreg x hx).1)
  -- the view clauses of the bracket from `rew sx R`, in the form between two sides: the registers of `sub-ned`
  -- (in use nowhere in `sx`) join the side at the step from `rew sx R` to `sx`, then ride through the bracket;
  -- this is the rider-form argument of the pair's tail (`hQ` of `VwN.pairTail` with the need `sub-ned` riding)
  have VQ : Total.VwTodo → Total.VwG (rew sx R) s5 laz.ents th.there (flattenNeed laz.sure.ned) nb.laz.ents prol
      (flattenNeed nb.laz.sure.ned ++ flattenNeed subNed) := fun hT =>
    Total.VwG.freshThen (s := rew sx R) (s' := sx) rfl rfl rfl rfl (Nat.le_refl _) hR
      (fun ents y b j hb hj r hr hm => by
        obtain ⟨b', hb', hf⟩ := Total.viewE_args_open hb hj hr
        exact (hun r hm).blk y b' hb' (List.mem_append_right _ hf))
      (fun r hr => (hreg r hr).1)
      (VB hT (flattenNeed subNed) (fun x hx => by simpa [Opt.poleRegs] using hx)
        (fun x hx => by simpa [Opt.poleRegs] using hx) (fun x hx => ⟨(hreg x hx).2, hnl x hx⟩))
      (fun F o c hc q hq _ hm => (((hun _ hm).call o c hc).2.2 q hq).1 rfl)
  obtain ⟨VW, hpb, PP, gb, EQT⟩ := pair_tailGoal_core (gul := gul) env code hpre hE rp p hp region PQ.toH VQ
    (surP := ⟨subNed, HoonSet.empty⟩)
    (fun r hr => ⟨(hreg r hr).1, Nat.lt_of_lt_of_le (hreg r hr).2 PB.re_le⟩)
    hnd
    (fun r hr => by rw [PB.cond_old _ (hreg r hr).2]; exact hcn r hr)
    (fun r hr => PB.defs r (hreg r hr).2 (hnl r hr) (hno r hr))
    (fun r hr hr' => by
      rcases (PB.regs _ hr').1 with hx | hx
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg r hr).2 hx)
      · exact hnl r hr hx)
    hnn (by rw [laxIn_ord, hord]; exact laxInO_noLax bNed hnlo) hnb gB
    (rides_of_empty env.cod p _ (by rw [hbunt]; exact sureEmpty_bunt)) hp5 h6 h7
    (fun _ => by show noLax subNed = true; rw [noLax_ord, hord]; exact hnlo)
    (fun hF r hr => by
      obtain ⟨_, fB⟩ := PB.fam (FamG.reSet.2 hF)
      exact fB.noFam (hun r hr).noFam (hreg r hr).2)
  -- the view of the whole case from `rew sx R`, with no guard: the tail's view behind the operand's blocks;
  -- the goal is read in `sx` (the soft labels of `rew sx R` are those of `sx`)
  refine ⟨hpb, PP, VW (PB.toPostN1.toPostN0.softWas hG), gb, ?_⟩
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
          | some (Tone.zero c) => RunNexS (gul := gul) w s5 ⟨nb.laz, jmp0 prol⟩ subj fc
              (riders prol ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs))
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
        -- (SOUND): the trap has the parts of the need
        have hfx : fits subNed c = true := by
          have h1 := hen.sound p bNed hs subj _ w.trace c hFh.1 (nommA_prod hO hcv).choose_spec
          rw [← hord, ← fits_ord] at h1
          exact h1
        cases hm0 : fillNeed fP subNed c w.store with
        | none =>
          have := fillNeed_isSome fP subNed c w.store
          rw [hm0, hfx] at this; cases this
        | some m0 =>
        obtain ⟨vals, hsplV, hrd0⟩ := fill_split fP subNed c w.store m0 (by rw [hord]; exact hnlo) hnd hm0
        -- the frame of the code is alike to the frame of the reference (the node fact `hot` of the class)
        obtain ⟨hnbT, hfitT, hheadT, hcellT⟩ := Fits.meanTrapA hc hO hF.1 hcv
        have hfrE : blurT (Tag.meaf, C b.toNoun (listNoun id vals)) = blurT (Tag.mean, c) :=
          hO.mean.hot b bNed c vals hbn hnbT hcellT hfitT hheadT (hord ▸ hsplV)
        -- the two traces are the same up to the content of mean frames
        have hbl : RunSpec.blur (nommA libT gul ans m
              ((Tag.meaf, C b.toNoun (listNoun id vals)) :: w.trace) subj q) =
            RunSpec.blur (nommA libT gul ans m (ans.frm b k c :: w.trace) subj q) :=
          nommA_blur_top hO m w.trace subj q _ _ (by rw [hfrE, hO.frm])
        have hSq' : (nommA libT gul ans m ((Tag.meaf, C b.toNoun (listNoun id vals)) :: w.trace) subj
            q).isSome = true := by
          rw [blur_isSome hbl]; exact hSq
        have hWb : WOld w sx
            (laz :: (((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs : List Rider).map (·.1))) :=
          ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) hR, fun e he => ⟨(hW.frames e he).1, fun r hr => by
            obtain ⟨a1, a2⟩ := (hW.frames e he).2 r hr
            have a1' : r < R := a1
            refine ⟨Nat.lt_of_lt_of_le a1' hR, fun l hl => ?_⟩
            simp only [List.map_cons, List.mem_cons] at hl
            rcases hl with rfl | rfl | hl
            · exact a2 _ List.mem_cons_self
            · intro hx
              rw [lazyRegs_ofSure] at hx
              have := (hreg r hx).1; omega
            · exact a2 l (List.mem_cons_of_mem _ hl)⟩, by wold_good⟩
        have hNb : NeedsOK sx (((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs : List Rider).map (·.1)) :=
          fun l hl => by
            simp only [List.map_cons, List.mem_cons] at hl
            rcases hl with rfl | hl
            · refine ⟨fun r hr => ?_, fun e he => ?_⟩
              · rw [lazyRegs_ofSure] at hr; exact (hreg r hr).2
              · cases he
            · exact ⟨fun r hr => by
                have a1 : r < R := (hN l hl).1 r hr
                exact Nat.lt_of_lt_of_le a1 hR, (hN l hl).2⟩
        have hRAb : RidersApart ((laz, A 0, whole) :: (ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs) := by
          obtain ⟨ha, hb⟩ := List.pairwise_cons.1 hRA
          refine List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_,
            List.pairwise_cons.2 ⟨fun y hy x hx hx' => ?_, hb⟩⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · have hx' : x ∈ lazyRegs (ofSure ⟨subNed, HoonSet.empty⟩) := hx'
              rw [lazyRegs_ofSure] at hx'
              exact hnl x hx' hx
            · exact ha y hy x hx hx'
          · have hx : x ∈ lazyRegs (ofSure ⟨subNed, HoonSet.empty⟩) := hx
            rw [lazyRegs_ofSure] at hx
            have a1 : x < R := (hN y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)).1 x hx'
            have := (hreg x hx).1; omega
        have hLAb : LabApart sx laz
            (ridersE ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs) ++ w.frames) := by
          rw [ridersE_cons]
          exact hLA
        have hHb : ∀ r ∈ ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs : List Rider),
            hasParts r.1.sure r.2.1 = true := fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hasParts_fits subNed c hfx
          · exact hH r hr
        have hRDb : ∀ m1 o, fills w.store (ridersS o ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs)) = some m1 →
            (flattenNeed subNed).mapM (fun r => read r m1) = some vals := fun m1 o hm => by
          rw [show ridersS o ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs) =
              (⟨o, ⟨subNed, HoonSet.empty⟩, c, fP⟩ : Req) :: ridersS o rs from rfl, fills_cons,
            fillReq_nolook, hm0] at hm
          have hm' : fills m0 (ridersS o rs) = some m1 := hm
          rw [← hrd0]
          exact mapM_congr_mem (fun r hr => read_congr (fills_get _ _ _ hm' r (fun e he hx => by
            simp only [ridersS, List.mem_map] at he
            obtain ⟨rd, hrd, rfl⟩ := he
            have a1 : r < R := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r (mem_lazyRegs.2 (Or.inl hx))
            have := (hreg r hr).1; omega)))
        obtain ⟨f', hB⟩ := EQB w (fun t => (Tag.meaf, C b.toNoun (listNoun id vals)) :: t)
          (fun m' => (flattenNeed subNed).mapM (fun r => read r m') = some vals) subj
          ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs) m fc
          (fun m' => by simp [execPole, localPole, popTrace])
          (fun m' hm => by
            have hm2 : List.mapM (fun x => read x m') (flattenNeed subNed) = some vals := hm
            simp [execPole, localPole, hm2])
          hWb (traceG_mean hfrE hW.good) hNb hRAb hLAb hO.pred ⟨hFh.2, hF.2⟩ hHb hRDb hSq'
        have hT2 : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (RunS (gul := gul) w s5 (jmp0 prol) (about subj prol nb.laz fc ++
              riders prol ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs))) := hT'
        rw [riders_cons] at hB
        have hB2 : RunSpec.blur (RunS (gul := gul) w s5 (jmp0 prol) (about subj prol nb.laz fc ++
              riders prol ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs))) =
            RunSpec.blur (match nommA libT gul ans m
                ((Tag.meaf, C b.toNoun (listNoun id vals)) :: w.trace) subj q with
              | some (Tone.zero v) => KS (gul := gul) w sx (CGoalL.next laz th) v f'
                  ((ofSure ⟨subNed, HoonSet.empty⟩, c, fP) :: rs)
              | r => r) := hB
        have e2 : nommA libT gul ans (m + 1) w.trace subj (Nomm.mean p b q body k) =
            nommA libT gul ans m (ans.frm b k c :: w.trace) subj q := by
          rw [hn, hcv]; rfl
        refine ⟨f', fun K hK _ => ?_⟩
        rw [e2]
        refine hT2.trans (hB2.trans ?_)
        exact blur_match2 hbl _ _ (fun v => hK v c fP hfx)

set_option maxHeartbeats 1600000 in
/-- **The deferred `%mean` toward a goal with a need**, from the law of what follows `+simple-next`.  The
request of `subNed` is dropped at the goal's target: its registers are new. -/
theorem defer_next (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    {sup : Option Nomm} (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell)
    (body : Noun) (k : Option Noun) (bNed : NeedOrd)
    (CORE : ∀ subNed, (flattenNeed subNed).Nodup → needToOrd subNed = bNed → NoPNN subNed → NoBNN subNed →
      DeferLawA ans gul E pre (meanDeferEnd snd rp rq p q b body bNed subNed) env code sup (Nomm.mean p b q body k)
        subNed) :
    RunLawNGA ans gul (Ents E) pre (meanDeferS snd rp rq p q b body bNed) env code sup (Nomm.mean p b q body k) := by
  intro laz th region sa sb nex h hps hok hG hg hS
  unfold meanDeferS at h
  obtain ⟨subNed, s0, ha, h⟩ := bind_some h
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨nx, s0', hsn, h⟩ := bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), rew sa M) = some (nx, s0') := hsn
  cases hsn'
  obtain ⟨hpb, PP, -, gb, EQ⟩ := CORE subNed hnd hord hnn hnb sa.g.re laz th region (rew sa M) sb nex h
    (hpre.same (s := sa) (s' := rew sa M) rfl hps) (StOK_rew hok hM) (hG.rew hM)
    (fun x hx => hE.mono sa _ x (hg x hx) rfl (fun _ _ => rfl)) ⟨hS.norm, hS.keys, hS.laxB⟩ hM hreg
    (fun x hx => cond_none_of_ge hok (hreg x hx).1)
    (fun x hx hx' => by have := hG.regs x hx'; have := (hreg x hx).1; omega)
    (fun x hx => NoDef.same (s := sa) (s' := rew sa M) (NoDef.of_ge hok (hreg x hx).1) rfl rfl rfl)
    (fun x hx => Unused.reSet.1 (Unused.of_ge hok (hreg x hx).1))
  have PP' : PostN sa sb laz th region nex := PP
  refine ⟨hpb, PP', ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hSome
  obtain ⟨f', hK⟩ := EQ w subj rs fuel f hW hN hRA hLA hO hF hR hSome
  refine ⟨f', ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.mean p b q body k) with
      | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
      | r => r)
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hta : th = jmp0 th.there := by
    have ha := hG.th_args
    cases th with
    | mk a t => cases ha; rfl
  refine hK (fun v => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs) (fun v trap fP hfx => ?_) (fun v mK hmK => ?_)
  case refine_2 =>
    -- the store that a bond wrote: it is the world's below `re-gen` of `sa`
    rw [KS_rew]
    congr 1
    have e3 : ∀ w0 : World σ, KS (gul := gul) w0 sa (CGoalL.next laz th) v f' rs =
        RunS (gul := gul) w0 sa (jmp0 th.there) (riders th.there ((laz, v, f') :: rs)) := fun w0 => by
      rw [riders_cons, ← hta]; rfl
    rw [e3, e3]
    refine RunS_agree_riders hok _ hG.th_blk hG.th_soft w mK _
      (List.pairwise_cons.2 ⟨(List.pairwise_cons.1 hRA).1, (List.pairwise_cons.1 hRA).2⟩) (fun x hx => ?_) ?_
    · refine hmK x fun hxS => ?_
      have := (hreg x hxS).1; omega
    · intro e he y hy
      rcases List.mem_append.1 he with he | he
      · obtain ⟨r, hr, hrg⟩ := ridersE_regs he
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hG.regs y (hrg y hy)
        · exact (hN r.1 (List.mem_map_of_mem hr)).1 y (hrg y hy)
      · exact ((hW.frames e he).2 y hy).1
  rw [KS_rew]
  congr 1
  have no : HoonMap.get sa.sofp th.there = none := hok.not_label (by rw [hbt]; rfl)
  have z : labs sa (about trap th.there (ofSure ⟨subNed, HoonSet.empty⟩) fP) = [] :=
    labs_nil_of (fun e he => by
      have he : e ∈ [(⟨th.there, ⟨subNed, HoonSet.empty⟩, trap, fP⟩ : Req)] := he
      rw [List.mem_singleton.1 he]; exact no)
  have NG : NeedsOK sa (((laz, v, f') :: rs : List Rider).map (·.1)) := fun l hl => by
    simp only [List.map_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ⟨hG.regs, fun e he => (hG.ent e he).lt hok⟩
    · exact hN l hl
  have hW' : WOld w sa (((laz, v, f') :: rs : List Rider).map (·.1)) := hW
  have D := RunS_drop_rider (gul := gul) hok th.there ⟨bt, hbt, hpt⟩ hG.th_soft w subNed trap fP
    ((laz, v, f') :: rs) hW' NG (fun r hr => (hreg r hr).1) hfx
  have SW := RunS_reqEq (gul := gul) (s := sa) w (jmp0 th.there)
    (riders_swap th.there laz v f' (ofSure ⟨subNed, HoonSet.empty⟩) trap fP rs (fun x hx hx' => by
      rw [lazyRegs_ofSure] at hx'
      have := (hreg x hx').1; have := hG.regs x hx; omega))
    (by simp only [riders_cons, labs_append, z, List.nil_append])
  have e1 : KS (gul := gul) w sa (CGoalL.next laz th) v f' ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs) =
      RunS (gul := gul) w sa (jmp0 th.there)
        (riders th.there ((laz, v, f') :: (ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs)) := by
    rw [riders_cons, ← hta]; rfl
  have e3 : KS (gul := gul) w sa (CGoalL.next laz th) v f' rs =
      RunS (gul := gul) w sa (jmp0 th.there) (riders th.there ((laz, v, f') :: rs)) := by
    rw [riders_cons, ← hta]; rfl
  rw [e1, e3, SW]; exact D

set_option maxHeartbeats 1600000 in
/-- **The deferred `%mean` toward `%done` and `%pick`**, from the law of what follows `+simple-next`.
`+simple-next` runs after the registers of `subNed` were made (`zero_flat` from the state with them); the
request of `subNed` is dropped at the goal (`KS_flat_drop`). -/
theorem defer_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    {sup : Option Nomm} (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell)
    (body : Noun) (k : Option Noun) (bNed : NeedOrd)
    (CORE : ∀ subNed, (flattenNeed subNed).Nodup → needToOrd subNed = bNed → NoPNN subNed → NoBNN subNed →
      DeferLawA ans gul E pre (meanDeferEnd snd rp rq p q b body bNed subNed) env code sup (Nomm.mean p b q body k)
        subNed) :
    RunLawGA ans gul (Ents E) pre (meanDeferS snd rp rq p q b body bNed) env code sup (Nomm.mean p b q body k) := by
  intro goal region sa sb nex hr hflat hps hok hG hst
  unfold meanDeferS at hr
  obtain ⟨subNed, s0, ha, h⟩ := bind_some hr
  have hnb := alloc_rew_noBNN ha
  obtain ⟨M, rfl, hM, hnd, hreg, hord, hnn⟩ := alloc_rew' ha
  obtain ⟨nz, sx, hsn, h⟩ := bind_some h
  have hz : zeroRun 1 goal (rew sa M) = some (nz, sx) := by
    unfold zeroRun
    rw [if_neg (by decide), cms_bind_some _ hsn, if_pos rfl]
    rfl
  have hok0 : StOK (rew sa M) := StOK_rew hok hM
  have hG0 : GoalOK (rew sa M) goal := by cases goal <;> exact hG
  obtain ⟨hpx, Pq, Eq, g1⟩ := zero_flat (gul := gul) (sup := none) (G := Ents E) (fun s sur => Ents.ofSure E s sur) hpre env
    code 1 goal region (rew sa M) sx nz hz hflat (hpre.same (s := sa) (s' := rew sa M) rfl hps) hok0 hG0
    ⟨hst.norm, hst.keys, hst.laxB⟩
  have hGz : GoalN sx nz.laz nz.th := Pq.goalN hok0 hG0
  obtain ⟨hpb, Pk, Vk, gb, EQ⟩ := CORE subNed hnd hord hnn hnb sa.g.re nz.laz nz.th region sx sb nex h hpx Pq.ok hGz g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB) (Nat.le_trans hM Pq.re_le)
    (fun x hx => ⟨(hreg x hx).1, Nat.lt_of_lt_of_le (hreg x hx).2 Pq.re_le⟩)
    (fun x hx => by rw [Pq.cond_old x (hreg x hx).2]; exact cond_none_of_ge hok (hreg x hx).1)
    (fun x hx hx' => by have h1 : M ≤ x := (Pq.regs x hx').1; have := (hreg x hx).2; omega)
    (fun x hx => Pq.defs x (hreg x hx).2 (fun h => h)
      (NoDef.same (s := sa) (s' := rew sa M) (NoDef.of_ge hok (hreg x hx).1) rfl rfl rfl))
    (fun x hx => simple_flat_unused hflat hok0 hG0 hsn (hreg x hx).2
      (Unused.reSet.1 (Unused.of_ge hok (hreg x hx).1)))
  refine ⟨hpb, Post.then_rew hM Pq Pk Vk, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  have hW1 : WOld w (rew sx sa.g.re) (nz.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => hW.store k x hk, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨hlt, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have h1 : M ≤ r := (Pq.regs r hx).1; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK (rew sx sa.g.re) (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => (hN l hl).1 r hr, fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nz.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun y hy x hx hx' => by
      have a := (hN y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)).1 x hx'
      have c : M ≤ x := (Pq.regs x hx).1
      omega, hRA⟩
  have hL1 : LabApart sx nz.laz (ridersE rs ++ w.frames) := fun e he _ x hx hxe => by
    have h1 : sa.g.bo ≤ e.o := (Pq.ent e he).1
    rcases List.mem_append.1 hx with hx | hx
    · have h2 : x.o < sa.g.bo := hN.ridersE_lt hok x hx
      omega
    · have h2 : x.o < sa.g.bo := (hW.frames x hx).1
      omega
  obtain ⟨f1, hK⟩ := EQ w subj rs fuel f hW1 hN1 hA1 hL1 hO hF hR hS
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans fuel w.trace subj (Nomm.mean p b q body k) with
      | some (Tone.zero u) => KS (gul := gul) w sa goal u whole rs
      | r => r)
  refine hK (fun v => KS (gul := gul) w sa goal v whole rs) (fun v trap fP hfx => ?_) (fun v mK hmK => ?_)
  case refine_2 =>
    -- the store that a bond wrote: `+simple-next` in the world with that store, then the goal, which reads
    -- nothing at or above `re-gen` of `sa`
    have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
      nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
    have hWm : WOld { w with store := mK } (rew sa M) (rs.map (·.1)) :=
      ⟨fun k x hk => by
        by_cases hkS : k ∈ flattenNeed subNed
        · exact (hreg k hkS).2
        · have hk' : HoonMap.get w.store k = some x := by rw [← hmK k hkS]; exact hk
          exact Nat.lt_of_lt_of_le (hW.store k x hk') hM,
       fun e he => by
        obtain ⟨heo, hrg⟩ := hW.frames e he
        exact ⟨heo, fun y hy => ⟨Nat.lt_of_lt_of_le (hrg y hy).1 hM, (hrg y hy).2⟩⟩, by wold_good⟩
    have hNm : NeedsOK (rew sa M) (rs.map (·.1)) := fun l hl =>
      ⟨fun y hy => Nat.lt_of_lt_of_le ((hN l hl).1 y hy) hM, (hN l hl).2⟩
    obtain ⟨f', hqE0⟩ := Eq { w with store := mK } v rs 1 f1 hWm hNm hRA (fun e r hr => hD e r hr) (hO.oneS hS)
      (FitsS.simple code 1 v) (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
    have hqE : RunSpec.blur (RunNexS (gul := gul) { w with store := mK } sx nz v f1 (riders nz.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
          | some (Tone.zero u) => KS (gul := gul) { w with store := mK } (rew sa M) goal u f' rs
          | r => r) := hqE0
    rw [hz1] at hqE
    have hd : KS (gul := gul) { w with store := mK } (rew sa M) goal v f' rs = KS (gul := gul) w sa goal v whole rs :=
      (KS_rew (gul := gul) { w with store := mK } sa M goal v f' rs).trans
        (KS_flat_agree hok hflat hG w mK v f' whole rs hRA
          (fun x hx => hmK x (fun hxS => by have := (hreg x hxS).1; omega))
          (fun e he y hy => by
            rcases List.mem_append.1 he with he | he
            · obtain ⟨r, hr, hrg⟩ := ridersE_regs he
              exact (hN r.1 (List.mem_map_of_mem hr)).1 y (hrg y hy)
            · exact ((hW.frames e he).2 y hy).1))
    have e0 : KS (gul := gul) { w with store := mK } sx (CGoalL.next nz.laz nz.th) v f1 rs =
        RunNexS (gul := gul) { w with store := mK } sx nz v f1 (riders nz.th.there rs) := rfl
    rw [e0]
    exact hqE.trans (congrArg RunSpec.blur hd)
  obtain ⟨hW0, hN0, hRA0⟩ := new_rider_old hM hreg w rs trap fP hW hN hRA
  have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
    nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
  obtain ⟨f', hqE0⟩ := Eq w v ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs) 1 f1 hW0 hN0 hRA0
    (fun e r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hasParts_fits subNed trap hfx
      · exact hD e r hr) (hO.oneS hS) (FitsS.simple code 1 v) (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
  have hqE : RunSpec.blur (RunNexS (gul := gul) w sx nz v f1
        (riders nz.th.there ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs))) =
      RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
        | some (Tone.zero u) => KS (gul := gul) w (rew sa M) goal u f'
            ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs)
        | r => r) := hqE0
  rw [hz1] at hqE
  have hd : KS (gul := gul) w (rew sa M) goal v f' ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs) =
      KS (gul := gul) w sa goal v whole rs :=
    (KS_rew (gul := gul) w sa M goal v f' _).trans
      (KS_flat_drop hok hflat hG w v f' whole subNed trap fP rs hW hN (fun y hy => (hreg y hy).1) hfx)
  have e0 : KS (gul := gul) w sx (CGoalL.next nz.laz nz.th) v f1 ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs) =
      RunNexS (gul := gul) w sx nz v f1 (riders nz.th.there ((ofSure ⟨subNed, HoonSet.empty⟩, trap, fP) :: rs)) := rfl
  rw [e0]
  exact hqE.trans (congrArg RunSpec.blur hd)

/-- **The law of the deferred `%mean`, `mono` `|`, from the law of what follows `+simple-next`.** -/
theorem law_meanDefer_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (bNed : NeedOrd)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = none) (hbn : env.need b = some bNed)
    (CORE : ∀ subNed, (flattenNeed subNed).Nodup → needToOrd subNed = bNed → NoPNN subNed → NoBNN subNed →
      DeferLawA ans gul E (EnvIf Ev env.need) (meanDeferEnd snd (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q b body bNed
        subNed) env code sup (Nomm.mean p b q body k) subNed) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.mean p b q body k)) env code sup
      (Nomm.mean p b q body k) := by
  rw [runLCS2_meanDefer env snd sup p b q body k bNed hk hbn]
  exact ⟨defer_flat env snd code PreOK.envIf hE _ _ p q b body k bNed CORE,
    defer_next env snd code PreOK.envIf hE _ _ p q b body k bNed CORE⟩

/-- **The law of the deferred `[%mean p b q body k]` whose trap is sound, `mono` `|`** (sub-form 3 of
SPEC-CASES 6.9 when `+sound` of `p` and the need of the arm holds: no soft call), whatever soft calls are open,
in every class of needs given entry by entry: from the laws of `p` and `q`.  Of `env` it takes (SOUND) and that
the need of the arm has no `%lax` part (`EnvOK`). -/
theorem law_meanDefer_sound (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) (bNed : NeedOrd) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = none) (hbn : env.need b = some bNed) (hs : snd p bNed = true)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.mean p b q body k)) env code sup
      (Nomm.mean p b q body k) :=
  law_meanDefer_of (gul := gul) env snd code sup p b q body k bNed hE hk hbn (fun _ hnd hord hnn hnb =>
    defer_sound (gul := gul) env snd code PreOK.envIf hE hen hc _ _ p q b body k hp.next hq.next hs hbn (hen.nolax b _ hbn) hnd
      hord
      hnn hnb)

end Formalization.SkaModel.RunSpec
