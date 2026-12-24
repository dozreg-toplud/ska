import lemmas.Fin.FinGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (COERCE) at a compile whose need is asked at blocks (track FIN, run five, plan 24.1 steps (C) and (D))

`coerceSim_block`: `CoerceSim` is a theorem at a compile where `then.nex` and no entry of the need that `+run`
hands back is at a soft label, under (LAXFLAT) (below a `%lax` of the need of an entry there is no cell) and
(CAPE-NORM) (the cape of the bell is normalized: no cell of two capes that know nothing).

The parts:

* section 1, `RunS_prep2`: `RunS_prep` (`RunS/RunEquiv.lean`) with the code side started from another store (the
  proof is the proof of `RunS_prep`; `runSoft_tail_prep` takes the two stores already);
* section 2, `glue`: ONE form for requests that are apart in their registers, each of which has its own form
  (`CoerceSim` wants one form for the requests of the need; the gate law gives one per entry);
* section 3, `coerceSim_block`: the walk of `+coerce-lazy` by `walk_wk` over the gate law `coerce_gate`
  (`Fin/FinGate.lean`), then the run of the state after against the run of the state before by `RunS_prep2`,
  on a store that holds the parts of the subject by `ned-final` (`Holds`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

section blurGen
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! ## 1. `RunS_prep` from another store -/

/-- **`RunS_prep` with the code side started from the store `m'`** (the store of the world on the reference side):
the entry at `o` relates the requests honoured on the store of the world to the ops run from `m'`. -/
theorem RunS_prep2 {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp)
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hK : ∀ x e, HoonMap.get s.soft x = some e → K x = [])
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (m' : Regs) (L L' : List Req)
    (hlab : labsU s (L' ++ w.frames) = labsU s (L ++ w.frames))
    (hreg : ∀ q ∈ labs s (L ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hE : ∀ x, x ≠ o → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      m' ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) ⟨w.O, w.st, m', w.frames, w.trace⟩ s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prep hP (fun x => x < s.g.bo ∧ rank x < rank o) K o bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (by rw [hsoft]; exact hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ w.st w.store m' w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx st tr a a' hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) st tr a a' hA hp
  · intro x hx
    exact hookOK_of hok (Nat.le_refl _) hP _ K w.O gul
      (fun y _ => by rw [hsoft]) hcond (fun y e _ he => hK y e he)
      (fun y e _ _ => by rw [pend_sofp hsofp, pend_of_labsU hlab]) hreg
      (fun y e hy he hk => ⟨hok.soft.out y e he hk, Nat.lt_trans (hrankS y e he hk) hy.2⟩) x hx

/-! ## 2. One form for requests apart in their registers -/

/-- A request in the form `F`. -/
def reF (F : Form) (q : Req) : Req := ⟨q.o, q.sur, q.v, F⟩

/-- The form that is, on the registers of each request, the form of the first request that names the register. -/
def glue : List Req → Form
  | [] => whole
  | q :: L => ⟨fun x => if x ∈ flattenNeed q.sur.ned then q.f.isWhole x else (glue L).isWhole x,
      fun x => if x ∈ flattenNeed q.sur.ned then q.f.rest x else (glue L).rest x⟩

/-- Where no register is named twice, the glued form is the form of each request on its registers. -/
theorem glue_agree : ∀ (L : List Req), (regsOf L).Nodup → ∀ q ∈ L, ∀ x ∈ flattenNeed q.sur.ned,
    q.f.isWhole x = (glue L).isWhole x ∧ q.f.rest x = (glue L).rest x
  | [], _, q, hq, _, _ => by cases hq
  | p :: L, hn, q, hq, x, hx => by
    have hn' := nodup_regsOf_append (L1 := [p]) (L2 := L) hn
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [glue, if_pos hx]; exact ⟨trivial, trivial⟩
    · by_cases hp : x ∈ flattenNeed p.sur.ned
      · exact absurd hx (hn'.2.2 p (List.mem_singleton.2 rfl) q hq x hp)
      · have ih := glue_agree L hn'.2.1 q hq x hx
        simp only [glue, if_neg hp]; exact ih

/-- A request in a form that is its own on its registers is honoured the same. -/
theorem fillReq_reF (F : Form) (q : Req) (m : Regs)
    (h : ∀ x ∈ flattenNeed q.sur.ned, q.f.isWhole x = F.isWhole x ∧ q.f.rest x = F.rest x) :
    fillReq m (reF F q) = fillReq m q := by
  unfold fillReq reF
  simp only []
  rw [fillNeed_congr q.f F q.sur.ned q.v m h]

theorem fills_reF (F : Form) (x : Nat) : ∀ (L : List Req),
    (∀ q ∈ L, ∀ y ∈ flattenNeed q.sur.ned, q.f.isWhole y = F.isWhole y ∧ q.f.rest y = F.rest y) → ∀ m,
    fills m ((L.map (reF F)).filter (·.o == x)) = fills m (L.filter (·.o == x))
  | [], _, _ => rfl
  | q :: L, h, m => by
    have ih := fills_reF F x L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    have e : (reF F q).o = q.o := rfl
    rw [e]
    split
    · rw [fills_cons, fills_cons, fillReq_reF F q m (h q (List.mem_cons_self ..))]
      cases fillReq m q with
      | none => rfl
      | some m1 => exact ih m1
    · exact ih m

theorem Reform.map_reF {Φ : Form → Prop} (F : Form) : ∀ {L L' : List Req}, Reform Φ L L' →
    L'.map (reF F) = L.map (reF F)
  | [], [], _ => rfl
  | q :: L, q' :: L', h => by
    rw [List.map_cons, List.map_cons, Reform.map_reF F h.2]
    obtain ⟨⟨h1, h2, h3, _⟩, _⟩ := h
    simp only [reF, h1, h2, h3]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem about_reF (F : Form) (v : Noun) (o : Nat) (l : Lazy LS) :
    (about v o l whole).map (reF F) = about v o l F := by
  simp only [about, entries, List.map_cons, List.map_map]
  rfl

/-- **The requests of a need in forms of their own are the requests in ONE form** (the glued one), where no
register of the need is named twice. -/
theorem reqEq_glue {Φ : Form → Prop} {v : Noun} {o : Nat} {l : Lazy LS} {L' : List Req}
    (hR : Reform Φ (about v o l whole) L') (hn : (lazyRegs l).Nodup) : ReqEq (about v o l (glue L')) L' := by
  intro x m
  rw [← about_reF, ← hR.map_reF (glue L')]
  exact fills_reF (glue L') x L' (glue_agree L' (by rw [hR.regsOf, regsOf_about]; exact hn)) m

/-- The blocks of reformed requests of a need: `o`, and the blocks of the entries. -/
theorem Reform.about_o {Φ : Form → Prop} {v : Noun} {o : Nat} {l : Lazy LS} {L' : List Req}
    (hR : Reform Φ (about v o l RunSpec.whole) L') : ∀ q ∈ L', q.o = o ∨ ∃ e ∈ l.ents, q.o = e.o := by
  intro q hq
  have h : reF RunSpec.whole q ∈ about v o l RunSpec.whole := by
    rw [← about_reF, ← hR.map_reF RunSpec.whole]; exact List.mem_map_of_mem hq
  rw [about_eq] at h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl (congrArg Req.o h)
  · obtain ⟨e, he, h'⟩ := List.mem_map.1 h
    exact Or.inr ⟨e, he, (congrArg Req.o h').symm⟩

theorem jmp0_of_args (j : Jmp) (h : j.args = []) : j = jmp0 j.there := by
  cases j
  simp only at h
  subst h
  rfl

/-! ## 3. (COERCE) at a compile whose need is asked at blocks -/

/-- **(COERCE) at blocks**: `CoerceSim` at a compile where neither `then.nex` nor an entry of the need that
`+run` hands back is at a soft label, under (LAXFLAT) at the sure part and at every entry, and (CAPE-NORM) for the
cape of the bell.  The form of the requests is the glued form of the entries' forms (`formParts` of the `%lax`
parts that `+coerce-sure` splits, turned whole on the registers that `+sure-require-look` turns). -/
theorem coerceSim_block {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {b : Bell}
    {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str)
    (hno : HoonMap.get S.s1.sofp S.nex.th.there = none)
    (hns : ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true) :
    CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3 := by
  have hP := post_gen0 (gul := gul) env snd code nm hc hen hsr hcl S.nex S.s1 S.run
  obtain ⟨hg2, hre, hnd, hreg, _⟩ := S.alloc
  have hok := hP.ok
  obtain ⟨g3, hwalk, hs3⟩ := coerceLazyLS_block (s := { S.s1 with g := S.g2 }) hno hns S.coerce
  rw [walkLazy_gateF S.nedF S.cape _ _ hl0 hle] at hwalk
  have hcond2 : S.g2.cond = S.s1.g.cond := congrArg (·.cond) hg2
  have hdrop2 : S.g2.drop = S.s1.g.drop := congrArg (·.drop) hg2
  have hso : HoonMap.get S.s1.soft S.nex.th.there = none := by
    rcases hP.th_new with h | h
    · exact hP.th_soft h
    · exact h.elim
  intro σ O st trace subj mF hfit hfill
  have hfit' : FitsCape S.cape S.dat subj := by
    have h := hfit
    rw [S.less] at h
    exact h
  have hJ : CoJ S.s1.g.re S.nedF S.g2 := fun y hy =>
    ⟨(hreg y hy).1, (hreg y hy).2, by rw [hcond2]; exact cond_none_of_ge hok (hreg y hy).1⟩
  have hw : WalkPre S.s1.g.re S.g2 (about subj S.nex.th.there S.nex.laz whole) := by
    refine ⟨?_, hre, ?_, ?_, ?_, ?_⟩
    · rw [hdrop2]; exact hok.nodrop
    · rw [regsOf_about]; exact hP.nodup
    · intro r hr; rw [regsOf_about] at hr; exact (hP.regs r hr).2
    · intro k e hk; rw [hcond2] at hk; exact Nat.lt_of_lt_of_le (hok.cond k e hk).1 hre
    · intro r hr; rw [regsOf_about] at hr; rw [hcond2]; exact hP.ncond r hr
  obtain ⟨⟨Lw, K0, hRf, hwk⟩, _⟩ :=
    walk_wk (coerce_gate S.s1.g.re S.nedF S.cape S.dat subj hcn hfit') _ _ _ _ hwalk hJ hw
  -- the blocks of the requests
  have hLo := hRf.about_o
  have hsofpL : ∀ q ∈ Lw, HoonMap.get S.s1.sofp q.o = none := by
    intro q hq
    rcases hLo q hq with h | ⟨e, he, h⟩
    · rw [h]; exact hno
    · rw [h]; exact hns e he
  have hsoftL : ∀ q ∈ Lw, HoonMap.get S.s1.soft q.o = none := by
    intro q hq
    rcases hLo q hq with h | ⟨e, he, h⟩
    · rw [h]; exact hso
    · rw [h]
      have hm : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) S.nex.laz whole :=
        List.mem_map.2 ⟨e, he, rfl⟩
      rcases (hP.ent _ hm).2 with h' | h'
      · exact h'.2
      · have h'' : (HoonMap.get S.s1.sofp e.o).isSome = true := h'
        rw [hns e he] at h''; cases h''
  -- the open code of the state after the walk
  have hok2 : StOK (rew S.s1 S.g2.re) := StOK_rew hok hre
  have hwk' : Wk S.s1.g.re (fun a => Holds S.nedF subj a) (fun _ => False) (rew S.s1 S.g2.re).g g3 Lw K0 := by
    show Wk _ _ _ { S.s1.g with re := S.g2.re } g3 Lw K0
    rw [← hg2]; exact hwk
  have hunp : ∀ x, HoonMap.get (unpM g3) x = (HoonMap.get (unpM S.s1.g) x).map fun b =>
      ⟨b.par, (K0 x).map (renPole (unproxy g3.cond)) ++ b.body, b.fin⟩ := fun x => hwk'.unpM hok2 x
  have hStable : Stable S.s1.g.re (fun a : Regs => Holds S.nedF subj a) := by
    intro a a' ha hab
    exact Holds.congr S.nedF subj a a' (fun x hx => hab x (hreg x hx).1) ha
  have hfr : (World.enter O st trace).frames = [] := rfl
  have hlabs : labs S.s1 (Lw ++ (World.enter O st trace).frames) = [] :=
    labs_nil_of (fun q hq => by rw [hfr, List.append_nil] at hq; exact hsofpL q hq)
  have hlabs0 : labs S.s1 (([] : List Req) ++ (World.enter O st trace).frames) = [] :=
    labs_nil_of (fun q hq => by rw [hfr] at hq; cases hq)
  have hAg : Agree S.s1.g.re HoonMap.empty mF := fun x hx =>
    fillNeed_get whole S.nedF subj HoonMap.empty mF hfill x (fun hx' => by have := (hreg x hx').1; omega)
  have hHolds : Holds S.nedF subj mF := holds_fill whole S.nedF subj HoonMap.empty mF hfill hnd
  have key : RunS (gul := gul) ⟨O, st, mF, [], trace⟩ ⟨g3, S.s1.soft, S.s1.sofp⟩ (jmp0 S.nex.th.there) [] =
      RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there) Lw := by
    refine RunS_prep2 (s := S.s1) (s' := ⟨g3, S.s1.soft, S.s1.sofp⟩) hok hStable
      (fun x => (K0 x).map (renPole (unproxy g3.cond))) hunp rfl rfl ?_ ?_ S.nex.th.there hP.th_blk hso
      (World.enter O st trace) mF Lw [] (labsU_of_labs (hlabs0.trans hlabs.symm)) ?_ ?_ ?_
    · intro k hk
      have := hwk.cond_old k (Nat.lt_of_lt_of_le hk hre)
      rw [hcond2] at this; exact this
    · intro x e he
      show (K0 x).map _ = []
      rw [hwk.nil x (List.filter_eq_nil_iff.2 (fun q hq hqx => by
        have e' : q.o = x := by simpa using hqx
        rw [← e', hsoftL q hq] at he; cases he))]
      rfl
    · rw [hlabs]; intro q hq; cases hq
    · intro x _ st' tr a a' hA hp
      refine entryRel_of_sem (hwk.sem x) O gul st' tr _ [] [] a a' hA (fun y hy => ?_) ?_
      · cases hy; exact hp
      · rw [hfr, List.append_nil]; rfl
    · refine entryRel_of_sem (hwk.sem S.nex.th.there) O gul st trace _ [] [] HoonMap.empty mF hAg
        (fun y hy => ?_) ?_
      · cases hy; exact hHolds
      · rw [hfr, List.append_nil]; rfl
  -- the requests in one form
  have hreq : RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there)
      (about subj S.nex.th.there S.nex.laz (glue Lw)) =
      RunS (gul := gul) (World.enter O st trace) S.s1 (jmp0 S.nex.th.there) Lw := by
    refine RunS_reqEq _ _ (reqEq_glue hRf hP.nodup) ?_
    rw [labs_nil_of hsofpL, labs_nil_of]
    intro q hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hno
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact hns e he
  refine ⟨glue Lw, fun r hr => ⟨r, ?_, rfl⟩⟩
  rw [hs3]
  rw [jmp0_of_args S.nex.th S.th_args] at hr
  rw [← hreq] at key
  exact key.trans hr

/-! ## 4. The tops with (COERCE) owed at soft labels only -/

/-- **(COERCE), owed at soft labels only**: `CoerceSim` from (LAXFLAT), (CAPE-NORM), and `CoerceSim` at a compile
where `then.nex` or an entry of the need is at a soft label. -/
theorem coerceSim_split {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {b : Bell}
    {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true)
    (hSimS : ¬ (HoonMap.get S.s1.sofp S.nex.th.there = none ∧
        ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none) → CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3) :
    CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3 :=
  by
  by_cases h : HoonMap.get S.s1.sofp S.nex.th.there = none ∧
      ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none
  · exact coerceSim_block (gul := gul) hc hen hsr hcl S h.1 h.2 hl0 hle hcn
  · exact hSimS h

end blurGen

/-- **(FIN) from the state behind `+run`, with (COERCE) owed at soft labels only.**  `fin_of_s1`
(`Fin/FinPre.lean`) with `hSim` taken only where `then.nex` or an entry of the need is at a soft label; in its
place (LAXFLAT) at the sure part and the entries, and (CAPE-NORM) for the cape of the bell. -/
theorem fin_of_s1_block (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true)
    (hSimS : ¬ (HoonMap.get S.s1.sofp S.nex.th.there = none ∧
        ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none) → CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true) :
    FinAt (gul := gul) env.need code b nm str :=
  fin_of_s1 (gul := gul) env snd code b nm hc hen hsr hcl S L (coerceSim_split hc hen hsr hcl S hl0 hle hcn hSimS) h1 hT

/-- **(FIN) at a pessimized shape, from the state behind `+run`, with (COERCE) owed at soft labels only.** -/
theorem fin_of_s1_pes_block (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true)
    (hSimS : ¬ (HoonMap.get S.s1.sofp S.nex.th.there = none ∧
        ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none) → CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    FinAt (gul := gul) env.need code b nm str :=
  fin_of_s1_pes (gul := gul) env snd code b nm hc hen hsr hcl S L (coerceSim_split hc hen hsr hcl S hl0 hle hcn hSimS) h1 hT
    hcb hnb

end Formalization.SkaModel.RunSpec
