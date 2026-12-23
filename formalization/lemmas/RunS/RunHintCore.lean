import lemmas.RunS.RunHintStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The bracket of a hint: `+past-if`, `epil`, the hinted formula, `+lazy-bound`, `prol`

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES sections 6.4 to 6.8.  The forms of `[%11 p q]` that emit ops
(Hoon lines 4275 to 4302) share this run:

```
=^  nex=next  gen  (past-if nex q.nomm region)
=^  epil    gen  (emit ~ ~[epil-op] %hop then.nex)
=^  nex-fol  gen  $(nomm q.nomm, goal nex(then [~ epil]))
=^  nex-fol=next  gen  (lazy-bound nex-fol region)
=^  prol    gen  (emit ~ ~[prol-op] %hop then.nex-fol)
```

`bracket_core` is its law, from the law of `q`, for any two ops that define no register: what the run hands
back (`PostN`, by `PostN.then` over the steps), and the equation: in a world where `prol-op` turns the trace `t`
into `T t` and `epil-op` turns `T t` back into `t`, the code from `prol`, with riders that have all their parts,
does what the plain interpreter does with `q` in the trace `T t`, and then the goal in the trace `t`.

Contents: `RunEqNA.id`, `past_step`, `World.tr_self`, `WOld.post`, `NeedsOK.post`,
`RidersApart.post`, `LabApart.post` (each with a twin `.post0` over `PostN0`), `PostNX`, `PostN.thenX`,
`Names.thenP`, `Unused.past`, `ReqEq.drop_nop`, `lazyBound_step`.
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

/-! ## 1. Helpers -/

/-- (RUN) of the run that does nothing, for the nomm `[%0 1]`: used to read `past_thenN` as a step from a
goal. -/
theorem RunEqNA.id (env : CallEnv) (code : Bell → Option Nomm) (s : GenSf TM) (laz : Lazy LS) (th : Jmp) :
    RunEqNA ans gul env code none (Nomm.n0 1) laz th s s ⟨laz, th⟩ := by
  intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
  refine ⟨f, ?_⟩
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
    have e : nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 1) = some (Tone.zero subj) := by
      simp [nommA, nommStepA]
    show RunSpec.blur (RunNexS (gul := gul) w s ⟨laz, th⟩ subj f (riders th.there rs)) =
      RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 1) with
        | some (Tone.zero u) => KS (gul := gul) w s (CGoalL.next laz th) u f rs
        | r => r)
    rw [e]
    rfl

/-- **`+past` as a step from a goal whose sure part asks something**: the block of `+past`, with the sure part
as its entry. -/
theorem past_step (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (region : List Nat) (hok : StOK s) (hG : GoalN s laz th)
    (hst : StatPre s (CGoalL.next laz th) region) (g : Ents E s laz) (he : sureEmpty laz.sure = false) :
    PostN s (pastS s th region) laz th region (pastNex s ⟨laz, th⟩) ∧
      Ents E (pastS s th region) (pastNex s ⟨laz, th⟩).laz := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have P0 : PostN s s laz th region ⟨laz, th⟩ :=
    PostN.same region hok hG hst rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨P, _, g', _⟩ := past_thenN (gul := A 0) (env := env) (code := code) (sup := none) (nm := Nomm.n0 1) hE
    (Nomm.n12 (Nomm.n0 1) (Nomm.n0 1)) hok P0 (RunEqNA.id (ans := default) env code s laz th) g
    (pastL_emit env.cod ⟨laz, th⟩ _ region s hok.nodrop he rfl)
  exact ⟨P, g'⟩

theorem World.tr_self (w : World σ) (t : Trace) : (w.tr t).tr w.trace = w := by
  cases w; rfl

/-- A world that is old for a state and the goal's need is old for the state after a call and the need handed
back. -/
theorem WOld.post0 {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN0 sa sb laz th region nex W) {w : World σ} {rs : List Rider} (hW : WOld w sa (laz :: rs.map (·.1))) :
    WOld w sb (nex.laz :: rs.map (·.1)) :=
  ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) P.re_le, fun e he => by
    obtain ⟨ho, hrg⟩ := hW.frames e he
    refine ⟨Nat.lt_of_lt_of_le ho P.bo_le, fun r hr => ?_⟩
    obtain ⟨hlt, hne⟩ := hrg r hr
    refine ⟨Nat.lt_of_lt_of_le hlt P.re_le, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · intro hx
      rcases (P.regs r hx).1 with h | h
      · omega
      · exact hne laz List.mem_cons_self h
    · exact hne l (List.mem_cons_of_mem _ hl), by wold_good⟩

theorem NeedsOK.post0 {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN0 sa sb laz th region nex W) {rs : List Rider} (hN : NeedsOK sa (rs.map (·.1))) :
    NeedsOK sb (rs.map (·.1)) := fun l hl =>
  ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) P.re_le,
    fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) P.bo_le⟩

theorem RidersApart.post0 {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN0 sa sb laz th region nex W) {rs : List Rider} (hN : NeedsOK sa (rs.map (·.1)))
    (hRA : RidersApart ((laz, A 0, whole) :: rs)) (v : Noun) (f : Form) : RidersApart ((nex.laz, v, f) :: rs) :=
  List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
    rcases (P.regs x hx).1 with h | h
    · have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
      omega
    · exact (List.pairwise_cons.1 hRA).1 b hb x h hx', (List.pairwise_cons.1 hRA).2⟩

theorem LabApart.post0 {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN0 sa sb laz th region nex W) (hok : StOK sa) (hG : GoalN sa laz th) {w : World σ} {rs : List Rider}
    (hW : WOld w sa (laz :: rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1)))
    (hL : LabApart sa laz (ridersE rs ++ w.frames)) : LabApart sb nex.laz (ridersE rs ++ w.frames) :=
  fun e he hs x hx hxe => by
    rcases (P.ent e he).1 with h1 | ⟨e0, he0, heq⟩
    · rcases List.mem_append.1 hx with hx | hx
      · have := hN.ridersE_lt hok x hx; omega
      · have := (hW.frames x hx).1; omega
    · have hs0 : (HoonMap.get sa.sofp e0.o).isSome = true := by
        rcases hG.ent e0 he0 with ⟨hb, _⟩ | hl
        · cases hb' : HoonMap.get (unpM sa.g) e0.o with
          | none => rw [hb'] at hb; cases hb
          | some b =>
            obtain ⟨b1, hb1, _⟩ := P.keep e0.o b hb'
            have hno := P.ok.not_label (o := e0.o) (by rw [hb1]; rfl)
            rw [heq] at hno
            rw [hno] at hs
            cases hs
        · exact hl
      exact hL e0 he0 hs0 x hx (hxe.trans heq.symm)

theorem WOld.post {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN sa sb laz th region nex) {w : World σ} {rs : List Rider} (hW : WOld w sa (laz :: rs.map (·.1))) :
    WOld w sb (nex.laz :: rs.map (·.1)) := WOld.post0 P.toPostN0 hW

theorem NeedsOK.post {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN sa sb laz th region nex) {rs : List Rider} (hN : NeedsOK sa (rs.map (·.1))) :
    NeedsOK sb (rs.map (·.1)) := NeedsOK.post0 P.toPostN0 hN

theorem RidersApart.post {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN sa sb laz th region nex) {rs : List Rider} (hN : NeedsOK sa (rs.map (·.1)))
    (hRA : RidersApart ((laz, A 0, whole) :: rs)) (v : Noun) (f : Form) : RidersApart ((nex.laz, v, f) :: rs) :=
  RidersApart.post0 P.toPostN0 hN hRA v f

theorem LabApart.post {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (P : PostN sa sb laz th region nex) (hok : StOK sa) (hG : GoalN sa laz th) {w : World σ} {rs : List Rider}
    (hW : WOld w sa (laz :: rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1)))
    (hL : LabApart sa laz (ridersE rs ++ w.frames)) : LabApart sb nex.laz (ridersE rs ++ w.frames) :=
  LabApart.post0 P.toPostN0 hok hG hW hN hL

/-! ## 1b. What the bracket of a hint hands back (Fable 5.2, run 39)

The ops of the bracket (`%hde`, `%hme` and their prologue ops) name registers that are not of the goal's need:
the token of a dynamic hint, the registers of `sub-ned` of a deferred `%mean`.  Those registers are below
`re-gen` of the state the bracket starts from, so (NAMES) with the goal's registers alone excused is false of
the bracket (finding F4 of run 38).  The bracket hands back `PostNX X`: `PostN` with the registers `X` of its
ops excused as well.  The caller made those registers in front of the bracket: from the state where they are
new, (NAMES) is the plain one (`PostN.thenX`, `PostNX.rew_base`). -/

/-- `PostN` with (NAMES) excusing also the registers `X`. -/
structure PostNX (X : Nat → Prop) (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (nex : NextL LS) (W : Prop := True) : Prop extends PostN1 sa sb laz th region nex W where
  fam : FamP sa sb laz nex.laz
  names : Names sa sb (fun x => x ∈ lazyRegs laz ∨ X x)
    (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)

/-- No old register is of `X`: the plain post. -/
theorem PostNX.toPostN {X : Nat → Prop} {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat}
    {nex : NextL LS} {W : Prop} (P : PostNX X sa sb laz th region nex W) (hX : ∀ x, x < sa.g.re → ¬ X x) :
    PostN sa sb laz th region nex W :=
  { toPostN1 := P.toPostN1, fam := P.fam
    names := (P.names).wide (fun x hx h => h.elim id (fun h' => absurd h' (hX x hx)))
      (fun _ _ h => h) }

/-- **A step, then a bracket whose ops name registers that are new for the step.** -/
theorem PostN.thenX {X : Nat → Prop} {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat}
    {nq nex : NextL LS} {W1 W2 : Prop} (Pq : PostN sa s1 laz th region nq W1)
    (Pp : PostNX X s1 sb nq.laz nq.th region nex W2)
    (hX : ∀ x, X x → sa.g.re ≤ x) (W : Prop := True)
    (hW : W → W1 ∧ W2 := by intro _; exact ⟨trivial, trivial⟩) : PostN sa sb laz th region nex W :=
  Pq.thenG Pp.toPostN1 ((Pq.fam).then (Pp.fam) Pq.re_le)
    ((Pq.names).trans (Pp.names) Pq.re_le Pq.bo_le
      (fun x hx h => h.elim (fun h' => (Pq.regs x h').1.resolve_left (by omega))
        (fun h' => absurd (hX x h') (by omega)))
      (fun ep hep ⟨q, hq, e⟩ => by
        rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
        · omega
        · exact ⟨e', he', heq.trans e⟩)) W hW

/-- (NAMES) with more registers excused, then (NAMES) of a call toward what the first step handed back. -/
theorem Names.thenP {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq : NextL LS}
    {X : Nat → Prop}
    (h1 : Names sa s1 (fun x => x ∈ lazyRegs laz ∨ X x) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o))
    {W : Prop} (Pq : PostN0 sa s1 laz th region nq W)
    (h2 : Names s1 sb (fun x => x ∈ lazyRegs nq.laz) (fun o => ∃ q ∈ entries (A 0) nq.laz whole, q.o = o)) :
    Names sa sb (fun x => x ∈ lazyRegs laz ∨ X x) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
  h1.trans h2 Pq.re_le Pq.bo_le (fun x hx h => Or.inl ((Pq.regs x h).1.resolve_left (by omega)))
    (fun ep hep ⟨q, hq, e⟩ => by
      rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
      · omega
      · exact ⟨e', he', heq.trans e⟩)

/-- A register that occurs nowhere occurs nowhere behind the block of `+past`. -/
theorem Unused.past {s : GenSf TM} {x : Nat} (h : Unused s x) (t : Jmp) (ht : t.args = []) (region : List Nat) :
    Unused (pastS s t region) x := by
  have e : Unused (emitS s ⟨[], [], Termin.hop t⟩) x :=
    h.emitOf rfl (fun _ => rfl) rfl _ (fun y hy => by simp [Opt.finRegs, Opt.jmpRegs, ht] at hy)
  exact ⟨fun y b hb => e.blk y b hb, e.nprox, e.ndef, e.call, fun y b hb => e.par y b hb⟩

/-- A request that does nothing may be dropped. -/
theorem ReqEq.drop_nop (B : Req) (L : List Req) (hB : ∀ m, fillReq m B = some m) : ReqEq (B :: L) L := by
  intro x m
  rw [List.filter_cons]
  split
  · rw [fills_cons, hB]; rfl
  · rfl

/-! ## 2. `+lazy-bound` after a run -/

/-- **(LAZY-BOUND)** (SPEC-CASES 6.5) **as a step from what a run handed back**: the block of `+past`; the need
handed back has an empty sure part; the run from it is the run from the `next` before. -/
theorem lazyBound_step (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    {s s' : GenSf TM} {nf nb : NextL LS} (region : List Nat) (hok : StOK s) (hG : GoalN s nf.laz nf.th)
    (hst : StatPre s (CGoalL.next nf.laz nf.th) region) (g : Ents E s nf.laz)
    (h : liftS (lazyBound nf region) s = some (nb, s')) :
    PostN s s' nf.laz nf.th region nb ∧ Ents E s' nb.laz ∧ nb.laz.sure = Sure.bunt ∧ nb.th = jmp0 s.g.bo ∧
      s'.soft = s.soft ∧
      (∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider),
        WOld w s (nf.laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((nf.laz, A 0, whole) :: rs) →
        RunS (gul := gul) w s' (jmp0 s.g.bo) (riders s.g.bo ((nb.laz, v, f) :: rs)) =
          RunNexS (gul := gul) w s nf v f (riders nf.th.there rs)) := by
  obtain ⟨ha, rfl, rfl⟩ := lazyBound_cases nf region s s' nb hok.nodrop h
  obtain ⟨bk, hbk, hpar⟩ := hG.th_blk
  have ht : nf.th.there < s.g.bo := unpM_lt hok (by rw [hbk]; rfl)
  have eo : ∀ q ∈ entries (A 0) nf.laz whole, q.o < s.g.bo := fun q hq => (hG.ent q hq).lt hok
  have key : ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider),
      WOld w s (nf.laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((nf.laz, A 0, whole) :: rs) →
      RunNexS (gul := gul) w (pastS s nf.th region) (pastNex s nf) v f (riders s.g.bo rs) =
        RunNexS (gul := gul) w s nf v f (riders nf.th.there rs) := fun w v f rs hW hN hRA =>
    RunNexS_past (gul := gul) hok nf region ha hbk hpar w v f rs eo (hN.ridersE_lt hok)
      (fun q hq => (hW.frames q hq).1) (List.pairwise_cons.1 hRA).2
      (fun r hr x hx hx' => (List.pairwise_cons.1 hRA).1 r hr x hx' (mem_lazyRegs.2 (Or.inl hx)))
  cases he : sureEmpty nf.laz.sure with
  | false =>
    have eNB : (⟨⟨Sure.bunt, entIf s.g.bo [] nf.laz.sure ++ nf.laz.ents⟩, jmp0 s.g.bo⟩ : NextL LS) =
        pastNex s nf := by simp [entIf, he, pastNex]
    rw [eNB]
    obtain ⟨P, g'⟩ := past_step env code hE region hok hG hst g he
    refine ⟨P, g', rfl, rfl, rfl, fun w v f rs hW hN hRA => ?_⟩
    rw [← key w v f rs hW hN hRA, riders_cons]
    rfl
  | true =>
    have eNB : (⟨⟨Sure.bunt, entIf s.g.bo [] nf.laz.sure ++ nf.laz.ents⟩, jmp0 s.g.bo⟩ : NextL LS) =
        ⟨⟨Sure.bunt, nf.laz.ents⟩, jmp0 s.g.bo⟩ := by simp [entIf, he]
    rw [eNB]
    have hned : nf.laz.sure.ned = Need.none := by
      unfold sureEmpty at he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    have eR : lazyRegs (⟨Sure.bunt, nf.laz.ents⟩ : Lazy LS) = lazyRegs nf.laz := by
      simp [lazyRegs, about, entries, Sure.bunt, hned, flattenNeed]
    have ok' := pastS_ok hok nf.th region ht ha hG.th_soft
    have P : PostN s (pastS s nf.th region) nf.laz nf.th region ⟨⟨Sure.bunt, nf.laz.ents⟩, jmp0 s.g.bo⟩ :=
      ⟨hop_post (hV := fun _ _ => Total.VwN.endEq (sb := emitS s ⟨[], [], Termin.hop nf.th⟩)
          (Total.VwN.hopKeep (s1 := s) (s0 := s) rfl rfl rfl rfl rfl hok ha ht
            (fun e he => eo ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)) rfl
            (fun r hr => by rw [hned] at hr; simp [flattenNeed] at hr)) rfl rfl rfl rfl)
        (hSh := fun hS => BlkShape.same (s := emitS s ⟨[], [], Termin.hop nf.th⟩)
          (hS.emitHop hok.toLab [] ha ht (par_nil_of_unp hG.th_blk) hG.cel.thC) rfl)
        (hK := fun o ho h => (h.emitS_old ho ⟨[], [], Termin.hop nf.th⟩).same rfl)
        (hPK := fun o ho h => (h.emitS_old ho ⟨[], [], Termin.hop nf.th⟩).same rfl)
        (hCG := ⟨(CelLab.emitS_new s (b := ⟨[], [], Termin.hop nf.th⟩) opsCel_nil).same rfl,
          fun q hq => ((hG.cel.entC q hq).emitS_old ((hG.ent q hq).lt hok) ⟨[], [], Termin.hop nf.th⟩).same rfl,
          fun q hq => ((hG.cel.entP q hq).emitS_old ((hG.ent q hq).lt hok) ⟨[], [], Termin.hop nf.th⟩).same rfl⟩)
        region hok ok' hG rfl rfl (fun x hx => by rw [pastS_get, if_neg (Nat.ne_of_lt hx)])
        ⟨_, by rw [pastS_get, if_pos rfl], rfl⟩ rfl rfl rfl
        (fun x hx => by rw [pastS_tags, if_neg (Nat.ne_of_lt hx)]) rfl (fun r hr => by rw [← eR]; exact hr)
        (by rw [eR]; exact hG.nodup)
        (by have := hst.lax nf.laz (List.mem_singleton.2 rfl); simpa [laxOK, Sure.bunt, hned, laxIn] using this)
        ⟨trivial, (hst.norm nf.laz (List.mem_singleton.2 rfl)).2⟩
        ⟨trivial, (hst.normB nf.laz (List.mem_singleton.2 rfl)).2⟩
        (hst.keys nf.laz (List.mem_singleton.2 rfl))
        (fun t ht hn hj => (hj.emit ⟨[], [], Termin.hop nf.th⟩ (by simp [finTargets]; exact hn)).same rfl rfl)
        (fun x h => NoDef.same (s := emitS s ⟨[], [], Termin.hop nf.th⟩)
          (h.emit _ (by simp [Opt.blockDefs])) rfl rfl rfl)
        (NoJmp.same (s := emitS s ⟨[], [], Termin.hop nf.th⟩)
          ((NoJmp.of_ge hok (Nat.le_refl _)).emit _ (fun hm => by
            have e : s.g.bo = nf.th.there := List.mem_singleton.1 hm
            omega)) rfl rfl)
        (EJ.tail (sb := emitS s ⟨[], [], Termin.hop nf.th⟩)
          (EJ.emit hok _ (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)) rfl rfl),
        (fun hF => by
          obtain ⟨h5, f5, _⟩ := hF.1.newBare hok (sb := pastS s nf.th region) rfl rfl
            (fun x hx => by rw [pastS_get, if_neg (Nat.ne_of_lt hx)])
            (fun x b hx hb y hy => by
              rw [pastS_get] at hb
              split at hb
              · cases hb
                simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args] at hy
              · rw [hok.unpM_none hx] at hb; cases hb)
            (fun x b hx hb => by
              rw [pastS_get] at hb
              split at hb
              · cases hb; rfl
              · rw [hok.unpM_none hx] at hb; cases hb)
          have g5 : FamG (pastS s nf.th region) nf.laz := FamG.fly f5 h5 hF.2 hG.regs (fun e he => rfl)
          exact ⟨⟨g5.1, fun x hx => g5.2.1 x (hx.elim
            (fun h => absurd h (by simp [Sure.bunt, flattenNeed])) Or.inr), g5.2.2⟩, f5⟩),
        Names.newBare hok (sb := pastS s nf.th region) rfl rfl
          (fun x hx => by rw [pastS_get, if_neg (Nat.ne_of_lt hx)])
          (fun x b hx hb y hy => by
            rw [pastS_get] at hb
            split at hb
            · cases hb
              simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args] at hy
            · rw [hok.unpM_none hx] at hb; cases hb) _ _⟩
    refine ⟨P, fun q hq => hE.mono s _ q (g q hq) rfl (fun _ _ => rfl), rfl, rfl, rfl,
      fun w v f rs hW hN hRA => ?_⟩
    rw [← key w v f rs hW hN hRA]
    have no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
    have hB : ∀ m, fillReq m (⟨s.g.bo, nf.laz.sure, v, f⟩ : Req) = some m :=
      fun m => fillReq_empty m _ _ v f he
    show RunS (gul := gul) w (pastS s nf.th region) (jmp0 s.g.bo) (riders s.g.bo ((⟨Sure.bunt, nf.laz.ents⟩, v, f) :: rs)) =
      RunS (gul := gul) w (pastS s nf.th region) (jmp0 s.g.bo)
        (about v s.g.bo (pastNex s nf).laz f ++ riders s.g.bo rs)
    rw [riders_cons]
    refine RunS_reqEq w _
      (L := [⟨s.g.bo, Sure.bunt, v, f⟩] ++ (entries v nf.laz f ++ riders s.g.bo rs))
      (L' := [⟨s.g.bo, Sure.bunt, v, f⟩] ++
        (⟨s.g.bo, nf.laz.sure, v, f⟩ :: (entries v nf.laz f ++ riders s.g.bo rs)))
      ((ReqEq.refl _).append (ReqEq.drop_nop _ _ hB).symm) ?_
    show labs s ([⟨s.g.bo, Sure.bunt, v, f⟩] ++ (entries v nf.laz f ++ riders s.g.bo rs)) =
      labs s ([⟨s.g.bo, Sure.bunt, v, f⟩] ++
        ([⟨s.g.bo, nf.laz.sure, v, f⟩] ++ (entries v nf.laz f ++ riders s.g.bo rs)))
    have z : labs s [(⟨s.g.bo, nf.laz.sure, v, f⟩ : Req)] = [] :=
      labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact no)
    simp only [labs_append, z, List.nil_append]

end Formalization.SkaModel.RunSpec
