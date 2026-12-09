import lemmas.Ska.CompNaryTopDirect
import lemmas.Ska.CompGenFour0
import lemmas.Ska.CompHintSixRegS2
import lemmas.Ska.CompNaryTopDN

/-!
# The direct tail call in the class under `%done` (the new tower)

Track B5 (2026-12-07).  `frag0_all` (`CompGenFour0.lean`) puts the pure nomms of `shapeOK` in
`DoneGS`, the class under `%done` (`RunOKGD`, labels possibly repeated); the direct-call run lemmas
(`jmpN_run`, `tailN_done`, `CompNaryTopDirect.lean`) are in the old tower (`RunOKGB`, `DoneOK`).
Here the direct tail call `[2 p q b]` (`q` skipped, `p` pure) joins the new one:

* `RunOKGD.copyBunt`: `+copy` into the need that asks nothing keeps `RunOKGD` under `%done` (the
  text of `RunOKLB.copyBunt` for the new relation: the hop block in front of the result's jump runs
  as the jump itself);
* `doneGS_tailN`: the call in `DoneGS`: the block `[jmp b sub]` (`jmpN_run`, its result has no
  entry, so `RunOKGB.toGD`), `p` under `%next (ofSure sub)` in `NextGC0` (from `frag0_all` when `p`
  is in `Frag0`), composed by `runOKGD_sevenG` as `cm2_done_n7` composes, then the `+copy`.

The n-ary top reads `RunOKGD` with the labels apart (`finishLFC_contractGBN` at `d = true`,
`CompNaryTop.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`+copy` into the need that asks nothing keeps `RunOKGD`** under a goal whose jumps take no
arguments (`%done`; track B29: any goal, `%pick` of `SixGoal` too): the hop block in front of the
result's jump runs as the jump itself (`RunOKLB.copyBunt` for the new relation). -/
theorem RunOKGD.copyBunt {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {goal : CGoal S} {g0 g1 g2 : Gen Map}
    {nex nex' : NextL S} (R : RunOKGD (Map := Map) lib N P f goal g0 g1 nex)
    (hga : ∀ j, GoalJ goal j → j.args = [])
    (hu : UpBelow g0) (d1 : g1.drop = false) (hc : copyL nex (ofSure Sure.bunt) g1 = some (nex', g2)) :
    RunOKGD lib N P f goal g0 g2 nex' := by
  obtain ⟨rfl, r2, b2, d2, c2, k2⟩ := copyL_bunt d1 hc
  rcases nex with ⟨⟨s1, f1, b1⟩, th1⟩
  have hb2 : ∀ k, HoonMap.get g2.blocks k =
      if k = g1.bo then some ⟨[], [], Termin.hop th1⟩ else HoonMap.get g1.blocks k := by
    intro k; rw [k2 k]; simp [Gen.emitted, d1, HoonMap.get_put]
  have hargs : th1.args = [] := by
    rcases R.ent with ⟨b, _, _, ha⟩ | e
    · exact ha
    · exact hga _ e
  have ee : entries (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1 : Lazy S) =
      entries (Lazy.mk s1 f1 b1) := by simp only [entries]
  have lab : ∀ e ∈ entries (Lazy.mk s1 f1 b1), e.1 < g1.bo := fun e he => (R.labs e he).2.1
  have nlab : g1.bo ∉ (entries (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1 : Lazy S)).map Prod.fst :=
    fun hm => by
      rw [ee] at hm
      obtain ⟨e, he, e1⟩ := List.mem_map.mp hm; have := lab e he; omega
  have rb := R.ext.2.1
  have GG : Grow g1 g2 := Grow.congr_right (grow_emit (g := g1) (b := ⟨[], [], Termin.hop th1⟩) (fun j hj => by
    simp [finJumps] at hj; subst hj; exact ⟨R.lo, R.hi⟩)) b2 (by rw [d2, emitted_drop, d1]) k2
  have ag' : ∀ {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
      {cf : Map (Nat × List Nat)} {ned : Need} {s0 s : Noun},
      AgreeGA lib O c gul st t cf ned g0 g2 (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1) s0 s →
      AgreeGA lib O c gul st t cf ned g0 g1 (Lazy.mk s1 f1 b1) s0 s := fun ag =>
    ⟨fun o h0 h1 hn => by rw [ag.1 o h0 (by omega) (by rw [ee]; exact hn), hb2, if_neg (by omega)],
     fun o ho l => by
      obtain ⟨B, th', a, b⟩ := ag.2 o (by rw [ee]; exact ho) l
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      rw [hb2, if_neg (by have := lab e he; omega)] at a
      rw [r2] at b
      exact ⟨B, th', a, by simpa only [suresAt, ee] using b⟩⟩
  have blk : ∀ {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
      {cf : Map (Nat × List Nat)} {ned : Need} {s0 s : Noun},
      AgreeGA lib O c gul st t cf ned g0 g2 (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1) s0 s →
      ∀ regs, goJ lib O c gul st regs t (jmp0 g1.bo) = goJ lib O c gul st regs t th1 := by
    intro σ O c gul st t cf ned s0 s ag regs
    have hb : HoonMap.get c.blocks g1.bo = some ⟨[], [], Termin.hop th1⟩ := by
      rw [ag.1 g1.bo (by omega) (by omega) nlab, hb2, if_pos rfl]
      simp [unproxyBlob, renBlob, renFin, renJmp_nil _ hargs]
    rw [goJ_jmp0 _ _ _ _ hb, execBlob_hop]
  refine ⟨⟨by rw [r2]; exact R.ext.1, by omega, by rw [d2, ← d1, R.ext.2.2.1],
      fun o ho => by rw [hb2, if_neg (by omega)]; exact R.ext.2.2.2 o ho⟩,
    R.grow.trans (GG.toU (R.grow.up hu)).toR, R.cfr.trans (condFresh_of_eq (by omega) c2),
    (by simp only [jmp0]; have := R.lo; have := R.hi; omega), (by simp only [jmp0]; omega),
    Or.inl ⟨_, (by simp only [jmp0]; rw [hb2, if_pos rfl]), rfl, rfl⟩,
    fun r hr => (R.regs r hr).imp id (fun h => ⟨h.1, by rw [r2]; exact h.2⟩), R.dist,
    fun e he => ⟨(R.eregs e (by rw [← ee]; exact he)).1, fun r hr =>
      ⟨((R.eregs e (by rw [← ee]; exact he)).2 r hr).1, by rw [r2]; exact ((R.eregs e (by rw [← ee]; exact he)).2 r hr).2⟩⟩,
    fun e he => by
      have he' : e ∈ entries (Lazy.mk s1 f1 b1) := by rw [← ee]; exact he
      obtain ⟨B, th', hb⟩ := (R.labs e he').2.2
      exact ⟨(R.labs e he').1, by have := (R.labs e he').2.1; omega, B, th',
        by rw [hb2, if_neg (by have := lab e he'; omega)]; exact hb⟩,
    by
      show LabDisj (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1 : Lazy S)
      have := R.labDisj; unfold LabDisj at this ⊢; rw [ee]; exact this,
    fun s hs hf => R.nec s hs (fun h => hf ⟨h.1, (looks_uni _ _ _).mpr ⟨h.2, looks_empty _⟩⟩),
    fun r hr => by rw [c2]; exact R.ncond r hr, fun e he r hr => by rw [c2]; exact R.econd e (by rw [← ee]; exact he) r hr,
    ?_, ?_⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    have G := R.sem cf (fun k hk => by rw [hcf k (by rw [r2]; exact hk), c2]) c ned σ Inv ν O n gul hN hS hF
      st t tm s0 s r hI htr hs hm (fun st' t' => ag' (ag st' t')) (by rw [r2] at hned; exact hned) regs
      ⟨hh.1, ((looks_uni _ _ _).mp hh.2).1⟩ hn
    exact goalSemCM_of_goJ (blk (ag st t) regs) G
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    rw [blk (ag st t) regs] at hres
    obtain ⟨r, hm, G⟩ := R.semB cf (fun k hk => by rw [hcf k (by rw [r2]; exact hk), c2]) c ned σ Inv ν O gul
      hN hS hB st t tm s0 s hI htr hs (fun st' t' => ag' (ag st' t')) (by rw [r2] at hned; exact hned) regs
      ⟨hh.1, ((looks_uni _ _ _).mp hh.2).1⟩ hn res hres
    exact ⟨r, hm, goalSemCM_of_goJ (blk (ag st t) regs) G⟩

/-- **The call block of the direct call at `%pick`** (track B29's named premise, PROVED by track B30):
`jmpN_run`'s counterpart for a `%6` test.  Under `%pick z o` the call block is `callBlockL`'s second
case: `[brn r z o]` (`simpleNextL`, `r` the register after the callee's), `+kerf` of `[ofSure (this r),
jmp0 brn]`, then `[cal b sub pro] hop out`; from the state before the callee's registers
(`needOrdAllocRegs`) it meets `RunOKGD` under the goal with the result `[ofSure sub, jmp0 block]`, for
the tail formula `[2 [0 1] [1 b.fol]]` on subjects that fit the bell, where the callee crashes at once
on those that do not split by its need (`CalleeNec`).  The premises of `jmpN_run`.  The `%cal` block
by `callN_run` from the state after `+kerf` lowered to `g0.re`; `+kerf` by `kerfLBM` from the state
after `[brn r z o]` lowered to `g0.re` (the goal's register `r` below `+kerf`'s start, not below
`g0.re`); `RunOKLS.toGen` (the goal has no entry); the block `[brn r z o]` by `runOKGD_done_of_gen` at
the register `r` and the start `g0.re` (`r` has no `cond` at the end: `+kerf` keeps the `cond` below
its start).  BP1 executed it through the whole (`checks/Glue/BakeDirPast.lean`,
`tools/sweeps/BakeDirPast.lean`: 990,720 runs, no failure). -/
theorem callBlockPick (lib : Lib) {N : Needs} {P : Noun → Prop} {b : Bell} {bNed : NeedOrd} {z o : Jmp}
    {g0 gA g3 : Gen Map} {sub : Need} {cb : Nat} (hNf : N b false = some bNed)
    (hfit : ∀ s, P s → SkaModel.Fits b.less s) (hnec : CalleeNec lib P b bNed)
    (hg : SixGoal true g0.bo (CGoal.pick z o : CGoal S)) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false)
    (hu : UpBelow g0) (hcb : CondBelow g0) (ha : needOrdAllocRegs bNed g0 = some (sub, gA))
    (hcbl : callBlockL b Option.none (flattenNeed sub) (CGoalL.pick z o : CGoalL S) gA = some (cb, g3)) :
    RunOKGD (Map := Map) lib N P (tailFol b.fol) (CGoal.pick z o : CGoal S) g0 g3
      ⟨ofSure ⟨sub, HoonSet.empty⟩, jmp0 cb⟩ := by
  have hjb : JumpsBelow (Termin.brn 0 z o) g0.bo := by
    have := simpleFin_below (r := 0) hg; exact this
  have hjb' : ∀ r, JumpsBelow (Termin.brn r z o) g0.bo := fun r j hj => hjb j hj
  simp only [callBlockL, simpleNextL, bind_apply, re_apply, Option.bind_some, emit_apply, pure_apply] at hcbl
  obtain ⟨⟨⟨out, pro⟩, g2⟩, hk, h⟩ := Option.bind_eq_some_iff.mp hcbl
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨kA, rfl⟩, la, dA, ma⟩ := needOrdAllocRegs_spec bNed _ _ _ ha
  simp only at la ma hk
  -- the state after `[brn kA z o]` (`gB`) and the same with its registers lowered to `g0.re` (`gK`)
  have GB : GrowU g0 (({ g0 with re := kA + 1 } : Gen Map).emitted ⟨[], [], Termin.brn kA z o⟩) :=
    ((grow_reg g0 (kA + 1)).trans (grow_emit (g := { g0 with re := kA + 1 }) (b := ⟨[], [], Termin.brn kA z o⟩)
      (hjb' kA))).toU hu
  have GK : GrowU g0 (({ g0 with re := g0.re } : Gen Map).emitted ⟨[], [], Termin.brn kA z o⟩) :=
    ((grow_reg g0 g0.re).trans (grow_emit (g := { g0 with re := g0.re }) (b := ⟨[], [], Termin.brn kA z o⟩)
      (hjb' kA))).toU hu
  have e0 : entries (ofSure (⟨Need.this kA, HoonSet.empty⟩ : Sure S)) = [] := entries_ofSure _
  obtain ⟨eo, ep, b2, dr2, l2, PF, G2, -, -, -, c0, -⟩ := kerf_specL hk (by simpa [Gen.emitted] using d0)
    (fun x hx => by have := hcb x hx; show x < kA + 1; omega) (GB.up hu) b0 (by simp [Gen.emitted, jmp0])
    (fun e he => by rw [e0] at he; cases he) (by rw [e0]; simp)
  simp only [Gen.emitted] at eo ep b2 dr2 l2 c0
  subst out pro
  have d2 : g2.drop = false := dr2.trans d0
  have hu2 : UpBelow g2 := (GB.trans G2).up hu
  have PFl : ∀ {x : Nat}, x < kA + 1 → HoonMap.get g2.cond x = HoonMap.get g0.cond x := fun hx => PF.1.get_lt hx
  have hcs2 : ∀ x, NMem sub x → HoonMap.get g2.cond x = Option.none := fun x hx => by
    rw [PFl (by have := (ma x hx).2; omega)]; exact condBelow_none hcb (ma x hx).1
  have Rq := callN_run (S := S) (out := g0.bo + 1) (pro := kA + 1) (g2 := g2) lib hNf hfit hnec ha (by simp only; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) d2 hu2 hcs2 c0
  have c3 : (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) (kA + 1)], Termin.hop (jmp0 (g0.bo + 1))⟩).cond =
      g2.cond := by simp only [Gen.emitted, d2]
  have K := kerfLBM (g0 := ({ g0 with re := g0.re } : Gen Map).emitted ⟨[], [], Termin.brn kA z o⟩)
    (k := kA + 1) (L := ofSure (⟨Need.this kA, HoonSet.empty⟩ : Sure S)) (th := jmp0 g0.bo)
    (g' := g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) (kA + 1)], Termin.hop (jmp0 (g0.bo + 1))⟩) hk (by simp only [Gen.emitted]; omega)
    (by simpa [Gen.emitted] using d0) hcb (GK.up hu) rfl b0 (by simp [Gen.emitted, jmp0])
    (by simp [ofSure, sure_mk, Distinct])
    (fun x hx => by
      simp only [ofSure, sure_mk, NMem] at hx; subst hx
      exact ⟨Nat.lt_succ_self _, condBelow_none hcb la⟩)
    (fun e he => by rw [e0] at he; cases he) (by rw [e0]; simp) (fun e he => by rw [e0] at he; cases he)
    (Nat.le_refl _) (condFresh_of_eq (Nat.le_refl _) c3) Rq
  have KG := K.toGen (frontsG_nil e0) (fun e he => by rw [entries_ofSure] at he; cases he) (fun r hr => hr)
  refine runOKGD_done_of_gen (r := kA) (q := g0.re) hg hu hcb d0 la (Nat.le_refl _)
    (Or.inr ⟨by simp only [Gen.emitted]; omega, by
      simp only [Gen.emitted, PFl (Nat.lt_succ_self kA)]; exact condBelow_none hcb la⟩)
    KG K.grow.toR

/-- **The tag clause of the call block at `%pick`**: `[brn r z o]`, `+kerf` of an entry-free need,
the `%cal` block. -/
theorem tagCS_callBlockPick {R : List Nat} {b : Bell} {subV : List Nat} {z o : Jmp} {gA g3 : Gen Map} {cb : Nat}
    (h : callBlockL b Option.none subV (CGoalL.pick z o : CGoalL S) gA = some (cb, g3)) : TagCS R gA g3 := by
  simp only [callBlockL, simpleNextL, bind_apply, re_apply, Option.bind_some, emit_apply, pure_apply] at h
  obtain ⟨⟨⟨out, pro⟩, g2⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have S1 : TagCS R gA (({ gA with re := gA.re + 1 } : Gen Map).emitted ⟨[], [], Termin.brn gA.re z o⟩) :=
    TagCS.of_eqs (by simp [Gen.emitted]) (by simp [Gen.emitted]) (by simp [Gen.emitted])
  have S2 := kerf_tagCS (R := R) hk (fun e hm => by simp [entries_ofSure] at hm)
  exact S1.trans (S2.trans (TagCS.of_eqs (by simp [Gen.emitted]) (by simp [Gen.emitted]) (by simp [Gen.emitted])))

/-- **The direct call `[2 p q b]` in the class under `%done` and (track B29) under `%pick`** (`DoneGS …
pk`, the new tower): `p` in `NextGC0` (every `Frag0` nomm, `frag0_all`), `q` skipped and returning the
callee's formula on every subject, the products of `p` fitting the bell, the need read `N b false`,
the call not soft, and the callee crashing at once on a noun that fits the bell and does not split by
its need (`CalleeNec`).  The premises of `tailN_done` with `NextGC0` for `LOKS`.  The call block: under
`%done` the tail `[jmp b sub]` (`jmpN_run`), under `%pick` `callBlockPick` (track B30); then `p`
under `%next (ofSure sub)` composed by `runOKGD_sevenG`, and `+copy` into the bunt (`RunOKGD.copyBunt`). -/
theorem doneGS_tailN (lib : Lib) {N : Needs} {env : CallEnv} {P : Noun → Prop} {p q : Nomm} {fb fq : Noun}
    {b : Bell} {bNed : NeedOrd} (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : ∀ m, env.sof m p q b bNed = false) (hNf : N b false = some bNed)
    (hnec : CalleeNec lib (SkaModel.Fits b.less) b bNed)
    (Hp : NextGC0 (S := S) (Map := Map) lib N env P fb p) (hq : safeFolFol q = true)
    (hAp : ∀ x gul y, P x → Mink lib gul [] x fb (Tone.zero y) → SkaModel.Fits b.less y)
    (hq1 : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fq = some rc →
      rc = Tone.zero b.fol)
    (hq2 : ∀ {s gul : Noun} {tm : Trace}, P s → Mink lib gul tm s fq (Tone.zero b.fol))
    {pk : Bool} :
    DoneGS S Map lib N env P (n3 (A 2) fb fq) (Nomm.n2 p q (some (b, Option.none))) pk := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  have hfit : ∀ s, Img lib P fb s → SkaModel.Fits b.less s := fun s ⟨x, gul, hx, hm⟩ => hAp x gul s hx hm
  -- the call block: `[jmp b sub]` under `%done`, `callBlockPick` under `%pick`
  obtain ⟨sub, gA, cb, g3, nexS, g5, ha, Rq, TQ, hp, hc⟩ : ∃ (sub : Need) (gA : Gen Map) (cb : Nat) (g3 : Gen Map)
      (nexS : NextL S) (g5 : Gen Map), needOrdAllocRegs bNed g0 = some (sub, gA) ∧
      RunOKGD (Map := Map) lib N (Img lib P fb) (tailFol b.fol) goal g0 g3 ⟨ofSure ⟨sub, HoonSet.empty⟩, jmp0 cb⟩ ∧
      TagCS region g0 g3 ∧
      runLC env sup p (CGoalL.next (ofSure ⟨sub, HoonSet.empty⟩) (jmp0 cb)) region g3 = some (nexS, g5) ∧
      copyL nexS (ofSure Sure.bunt) g5 = some (nex, g2) := by
    cases goal with
    | next _ _ => exact hg.elim
    | done =>
      simp only [CGoal.toL] at hr
      obtain ⟨sub, gA, nexS, g5, ha, hp, hc⟩ := runLC_tailN hring hned (hsof _) hq hr
      refine ⟨sub, gA, gA.bo, _, nexS, g5, ha,
        (jmpN_run (S := S) (Map := Map) lib (P := Img lib P fb) hNf hfit (hnec.mono hfit) b0 d0 hu hcb ha).toGD
          (entries_ofSure _) (fun r h => h), ?_, hp, hc⟩
      exact (TagCS.of_k (kt_needOrdAllocRegsH bNed) (kc_needOrdAllocRegs bNed) (kd_needOrdAllocRegsH bNed) ha).trans
        (TagCS.of_eqs (by simp [Gen.emitted]) (by simp [Gen.emitted]) (by simp [Gen.emitted]))
    | pick z o =>
      obtain rfl : pk = true := hg.1
      simp only [CGoal.toL, runLC, runLCG, runLCX, callL, hring, hned, hsof, Bool.false_eq_true, if_false, hq, if_true,
        callPathL] at hr
      obtain ⟨sub, gA, ha, hr⟩ := bind_some hr
      obtain ⟨cb, g3, hcbl, hr⟩ := bind_some hr
      simp only [pure_apply, bind_apply, Option.bind_some] at hr
      rw [pastL_bunt] at hr
      simp only [pure_apply, Option.bind_some] at hr
      obtain ⟨⟨nexS, g5⟩, hp, hc⟩ := Option.bind_eq_some_iff.mp hr
      exact ⟨sub, gA, cb, g3, nexS, g5, ha, callBlockPick lib hNf hfit (hnec.mono hfit) hg b0 d0 hu hcb ha hcbl,
        (TagCS.of_k (kt_needOrdAllocRegsH bNed) (kc_needOrdAllocRegs bNed) (kd_needOrdAllocRegsH bNed) ha).trans
          (tagCS_callBlockPick hcbl), hp, hc⟩
  have cl := needOrdAllocRegs_clean bNed g0 gA sub ha
  have e3 : entries (ofSure ⟨sub, HoonSet.empty⟩ : Lazy S) = [] := entries_ofSure _
  have ofs : (ofSure (⟨sub, HoonSet.empty⟩ : Sure S)).sure = ⟨sub, HoonSet.empty⟩ := by simp [ofSure, sure_mk]
  have Hp' : PremG (Map := Map) (ofSure ⟨sub, HoonSet.empty⟩) (jmp0 cb) g3 :=
    { goal := Rq.goalOut b0 (fun r hr => absurd hr (hg.noMem r)), nc := Rq.ncond, ec := Rq.econd,
      lu := Raw.labUniq_ofSure _,
      cl := (by rw [ofs]; exact cl), ecl := fun e he => (by rw [e3] at he; cases he),
      sa := fun e he => (by rw [e3] at he; cases he), ta := rfl, bo := Nat.le_trans b0 Rq.ext.2.1,
      drop := Rq.ext.2.2.1.trans d0, up := Rq.grow.up hu, clr := hcl.growR Rq.grow, cb := Rq.cfr.below hcb }
  obtain ⟨Qp, Rp, gup, Resp, T2, E2⟩ := Hp Hp' e3 hp
  have R1 := runOKGD_sevenG (minkC7_direct lib P fb fq b.fol hq1 hq2) Rq Rp (Rq.grow.trans gup) gup.toG
    (fun r hr => absurd hr (hg.noMem r))
  have d5 : g5.drop = false := gup.drop.trans (Rq.ext.2.2.1.trans d0)
  have hga : ∀ j, GoalJ goal j → j.args = [] := by
    cases goal with
    | next _ _ => exact hg.elim
    | done => exact fun _ h => h.elim
    | pick z o => exact fun j h => h.elim (fun e => by subst e; exact hg.2.1) (fun e => by subst e; exact hg.2.2.1)
  have R2 := R1.copyBunt hga hu d5 hc
  have TC : TagCS region g5 g2 := TagCS.of_k (kt_copyL _ _) (kc_copyL _ _) (kd_copyL _ _) hc
  have tg : g2.tags = g5.tags := (kt_copyL _ _).keep _ _ _ hc
  obtain ⟨rfl, -, -, -, -, -⟩ := copyL_bunt d5 hc
  rcases nexS with ⟨⟨s1, f1, b1⟩, th1⟩
  have ee : entries (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1 : Lazy S) =
      entries (Lazy.mk s1 f1 b1) := by simp only [entries]
  refine ⟨R2, ?_, Resp.cl, fun e he => Resp.ecl e (by rw [← ee]; exact he),
    fun e he => Resp.sa e (by rw [← ee]; exact he),
    TQ.trans (T2.trans TC),
    fun e he => by unfold TagOK; rw [tg]; exact E2 e (by rw [← ee]; exact he)⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact Resp.lu (0, Lazy.mk s1 f1 b1) List.mem_cons_self
  · exact Resp.lu e (List.mem_cons_of_mem _ (by rw [← ee]; exact he))

/-- **No `%6` anywhere (`sixCount`, which reads the parts of a call too) is no `%6` at the top**
(`noSix`, which stops at a call). -/
theorem noSix_of_sixCount : ∀ (nm : Nomm), sixCount nm = 0 → noSix nm = true
  | Nomm.cons p q, h | Nomm.n5 p q, h | Nomm.n7 p q, h | Nomm.n10 _ p q, h => by
    simp only [sixCount, Nat.add_eq_zero_iff] at h
    simp only [noSix, noSix_of_sixCount p h.1, noSix_of_sixCount q h.2, Bool.and_self]
  | Nomm.n3 p, h | Nomm.n4 p, h => by simp only [sixCount] at h; simp only [noSix, noSix_of_sixCount p h]
  | Nomm.n6 _ _ _, h => by simp [sixCount] at h
  | Nomm.n0 _, _ | Nomm.n1 _, _ | Nomm.n2 _ _ _, _ | Nomm.n11s _ _ _, _ | Nomm.n11d _ _ _ _, _ | Nomm.n12 _ _, _
  | Nomm.mean _ _ _ _ _, _ => by simp [noSix]

/-- **The direct call `[2 p q b]` (no key, `q` skipped, `p` call-free without `%6`, the callee not
pure) returns a need without entries at every goal**: past the drop test (`callL_direct`; the callee is
not pure, so nothing is dropped) `p` runs under `%next` and `+copy` joins its need, without entries
(`entries_pure_any`), with the bunt (`entries_copyL`).  What `cm2_done_n7`'s `hE` asks of a `q` that
calls at the tail. -/
theorem entries_dirN_any (env : CallEnv) {p q : Nomm} {b : Bell} (hp : p.pure = true) (h6 : noSix p = true)
    (hpb : env.pure b = false) (hq : safeFolFol q = true) {sup : Option Nomm} {goal : CGoalL S}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (h : runLC env sup (Nomm.n2 p q (some (b, Option.none))) goal region g0 = some (nex, g1)) :
    entries nex.laz = [] := by
  simp only [runLC, runLCG, runLCX] at h
  obtain ⟨bNed, -, h⟩ := callL_direct (fun laz th _ => by simp [hpb]) h
  simp only [callPathL, hq, if_true] at h
  obtain ⟨sub, gA, -, h⟩ := bind_some h
  obtain ⟨o, gB, -, h⟩ := bind_some h
  simp only [pure_apply, bind_apply, Option.bind_some] at h
  rw [pastL_bunt] at h
  simp only [pure_apply, Option.bind_some] at h
  obtain ⟨⟨nexS, g5⟩, hp', hc⟩ := Option.bind_eq_some_iff.mp h
  exact entries_copyL hc (entries_pure_any env hp h6 (goal := CGoal.next ⟨sub, HoonSet.empty⟩ (jmp0 o)) hp')
    (entries_ofSure _)

/-! ## The direct call under `%next` in the new tower (track B7)

A direct call off the tail (in a cons, a `%10`, the `p` of a `%7`) runs under `%next`, through
`callBlockL`'s `+kerf` and `%cal` block (`runLC_cal`).  At an entry-free goal (where it runs in the
members: the `don` of `+into`, a half of a split) the old tower's run (`callLBN_runF`, `RunOKLS`)
is the new tower's (`RunOKLS.toGen`): its result has no entry (`entries_dirN_any`), and `SuOf` is
empty. -/

/-- **The tag clause of the direct call under `%next`** (`TagCA`), from `p`'s: the callee's
registers, `+kerf`, the `%cal` block, `p`, `+copy` into the need that asks nothing. -/
theorem tagCA_dirN {env : CallEnv} {p q : Nomm} {b : Bell} {bNed : NeedOrd}
    (hring : env.ring b = Option.none) (hned : env.need b = some bNed) (hsof : ∀ m, env.sof m p q b bNed = false)
    (hq : safeFolFol q = true) (hpure : env.pure b = false) (Tp : TagCA (S := S) (Map := Map) env p) :
    TagCA (S := S) (Map := Map) env (Nomm.n2 p q (some (b, Option.none))) := by
  intro sup L th region g0 g1 nex d0 he hr
  have hp' : (env.pure b && noneEquivalentL L) = false := by rw [hpure]; rfl
  obtain ⟨sub, gA, out, pro, g2, nexS, g5, ha, hk, hp, hc⟩ := runLC_cal hring hned (hsof _) hq hp' hr
  have S1 : TagCS region g0 gA :=
    TagCS.of_k (kt_needOrdAllocRegsH bNed) (kc_needOrdAllocRegs bNed) (kd_needOrdAllocRegsH bNed) ha
  have S2 := kerf_tagCS hk (fun e hm => (he e hm).cs S1)
  have S3 : TagCS region g2 (g2.emitted ⟨[], [Pole.cal b (flattenNeed sub) pro], Termin.hop (jmp0 out)⟩) :=
    TagCS.of_eqs (by simp [Gen.emitted]) (by simp [Gen.emitted]) (by simp [Gen.emitted])
  have d3 := S3.drop.trans (S2.drop.trans (S1.drop.trans d0))
  obtain ⟨S4, Ep⟩ := Tp d3 (noEntries_ofSure _) hp
  obtain ⟨S5, Ec⟩ := copyL_tagC hc Ep (noEntries_ofSure _)
  exact ⟨S1.trans (S2.trans (S3.trans (S4.trans S5))), Ec⟩

/-- **The direct call `[2 p q b]` at flat goals** (`NextG7` at `Flat`, the new tower; track B14,
for the goal of a parked half): `p` meets `LOKSF` and `TagCA` and is call-free without `%6`, `q` is
skipped and returns the callee's formula, the products of `p` fit the bell, the need read is `N b
false`, the call is not soft, the callee is not pure (never dropped) and crashes at once on a noun
that fits the bell and does not split by its need (`CalleeNec`).  The premises of `callLBN_runF`;
the run is `RunOKLS.toGen` of its, the fronts at the goal's labels from the state-level ones
(`FrontsS.frontsG`: the labels of a flat goal are apart by `LabUniq`, the result has no entry,
`entries_dirN_any`), no goal entry re-pointed (`ca_not_repoint`). -/
theorem nextG7_dirN (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {p q : Nomm} {fb fq : Noun}
    {b : Bell} {bNed : NeedOrd} (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : ∀ m, env.sof m p q b bNed = false) (hNf : N b false = some bNed)
    (hnec : CalleeNec lib (SkaModel.Fits b.less) b bNed) (hpure : env.pure b = false)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Tp : TagCA (S := S) (Map := Map) env p)
    (hpp : p.pure = true) (h6 : noSix p = true) (hq : safeFolFol q = true)
    (hAp : ∀ x gul y, P x → Mink lib gul [] x fb (Tone.zero y) → SkaModel.Fits b.less y)
    (hq1 : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fq = some rc →
      rc = Tone.zero b.fol)
    (hq2 : ∀ {s gul : Noun} {tm : Trace}, P s → Mink lib gul tm s fq (Tone.zero b.fol)) :
    NextG7 (S := S) (Map := Map) (fun L => Flat L) lib N env P (n3 (A 2) fb fq)
      (Nomm.n2 p q (some (b, Option.none))) := by
  intro sup region g0 g1 L th nex G hF hT h
  have hp' : (env.pure b && noneEquivalentL L) = false := by rw [hpure]; rfl
  have hc6 : sixCount p ≤ 255 := by rw [sixCount_pure_noSix p hpp h6]; omega
  have hnd : ((entries L).map Prod.fst).Nodup := by
    rw [entries_flat hF]; exact (G.lu (0, L) (List.mem_cons_self ..)).1
  obtain ⟨⟨Q, R⟩, -, -, -, -⟩ := callLBN_runF lib env hring hned hsof hNf hnec Sp hc6 hq hAp hq1 hq2 hp' G.bo
    G.drop G.up G.clr G.cb G.goal.jmp.1 G.goal.jmp.2 G.ta G.goal.dist
    (fun x hx => ⟨G.goal.sregs x hx, G.nc x hx⟩) (fun e he => ⟨(G.goal.lab e he).2.1, (G.goal.lab e he).2.2⟩) hnd
    (fun e he => ⟨(G.goal.eregs e he).1, fun x hx => ⟨(G.goal.eregs e he).2 x hx, G.ec e he x hx⟩⟩)
    hF G.cl G.ecl h
  have E : entries nex.laz = [] := entries_dirN_any env hpp h6 hpure hq h
  have nE : ∀ {α : Prop} e, e ∈ entries nex.laz → α := fun e he => by rw [E] at he; cases he
  have Cl := (lokS_directNF lib env hring hned hsof hNf hnec hpure Sp hq hAp hq1 hq2).clean G.cl h
  obtain ⟨T, Te⟩ := tagCA_dirN hring hned hsof hq hpure Tp G.drop hT h
  have FG := R.fs.frontsG R.re hnd (fun _ => by rw [E]; simp) G.goal.sregs (fun e he => nE e he) R.dreg
  exact ⟨Q, R.toGen FG (fun e he => nE e he) (fun r hr => hr), R.grow.toR.toFrom,
    ca_not_repoint G.goal G.up R.grow.toR,
    ⟨by rw [eq_ofSure_of_entries E]; exact Raw.labUniq_ofSure _, Cl, fun e he => nE e he, fun e he => nE e he,
      fun e he => nE e he⟩, T, Te⟩

/-- **The direct call `[2 p q b]` at entry-free goals** (`NextGC0`; `nextG7_dirN` at the entry-free
goals, which are flat). -/
theorem nextGC0_dirN (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {p q : Nomm} {fb fq : Noun}
    {b : Bell} {bNed : NeedOrd} (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : ∀ m, env.sof m p q b bNed = false) (hNf : N b false = some bNed)
    (hnec : CalleeNec lib (SkaModel.Fits b.less) b bNed) (hpure : env.pure b = false)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (Tp : TagCA (S := S) (Map := Map) env p)
    (hpp : p.pure = true) (h6 : noSix p = true) (hq : safeFolFol q = true)
    (hAp : ∀ x gul y, P x → Mink lib gul [] x fb (Tone.zero y) → SkaModel.Fits b.less y)
    (hq1 : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fq = some rc →
      rc = Tone.zero b.fol)
    (hq2 : ∀ {s gul : Noun} {tm : Trace}, P s → Mink lib gul tm s fq (Tone.zero b.fol)) :
    NextGC0 (S := S) (Map := Map) lib N env P (n3 (A 2) fb fq) (Nomm.n2 p q (some (b, Option.none))) :=
  NextG7.to0 (NextG7.mono (nextG7_dirN lib env hring hned hsof hNf hnec hpure Sp Tp hpp h6 hq hAp hq1 hq2)
    fun _ hL => flat_of_entries hL)

/-- **The direct call `[2 [0 a] q b]` at entry-free goals** (`nextGC0_dirN` at `p = [0 a]`, the
subject of every direct call of the 84 members): `LOKSF` by `lokS_n0`, `TagCA` by
`tagCA_callTreeA`. -/
theorem nextGC0_dirN0 (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {a : Nat} {q : Nomm} {fb fq : Noun}
    {b : Bell} {bNed : NeedOrd} (ha : 1 ≤ a) (M : MinkEq lib P fb (Nomm.n0 a))
    (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : ∀ m, env.sof m (Nomm.n0 a) q b bNed = false) (hNf : N b false = some bNed)
    (hnec : CalleeNec lib (SkaModel.Fits b.less) b bNed) (hpure : env.pure b = false) (hq : safeFolFol q = true)
    (hAp : ∀ x gul y, P x → Mink lib gul [] x fb (Tone.zero y) → SkaModel.Fits b.less y)
    (hq1 : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fq = some rc →
      rc = Tone.zero b.fol)
    (hq2 : ∀ {s gul : Noun} {tm : Trace}, P s → Mink lib gul tm s fq (Tone.zero b.fol)) :
    NextGC0 (S := S) (Map := Map) lib N env P (n3 (A 2) fb fq) (Nomm.n2 (Nomm.n0 a) q (some (b, Option.none))) :=
  nextGC0_dirN lib env hring hned hsof hNf hnec hpure (lokS_n0 (S := S) (Map := Map) (N := N) lib env ha M).toF
    (tagCA_callTreeA env (CallTreeA.n0 a)) rfl rfl hq hAp hq1 hq2

#check @RunOKGD.copyBunt
#check @callBlockPick
#print axioms callBlockPick
#check @tagCS_callBlockPick
#check @doneGS_tailN
#print axioms doneGS_tailN
#print axioms RunOKGD.copyBunt
#print axioms tagCS_callBlockPick
#check @entries_dirN_any
#check @noSix_of_sixCount
#check @tagCA_dirN
#check @nextG7_dirN
#check @nextGC0_dirN
#check @nextGC0_dirN0

end Comp
end SkaModel
end Formalization
