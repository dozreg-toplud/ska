import lemmas.Ska.CompNaryTopDirect
import lemmas.Ska.CompGenFour0
import lemmas.Ska.CompHintSixRegS2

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

/-- **`+copy` into the need that asks nothing keeps `RunOKGD` under `%done`**: the hop block in
front of the result's jump runs as the jump itself (`RunOKLB.copyBunt` for the new relation). -/
theorem RunOKGD.copyBunt {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {g0 g1 g2 : Gen Map}
    {nex nex' : NextL S} (R : RunOKGD (Map := Map) lib N P f (CGoal.done : CGoal S) g0 g1 nex)
    (hu : UpBelow g0) (d1 : g1.drop = false) (hc : copyL nex (ofSure Sure.bunt) g1 = some (nex', g2)) :
    RunOKGD lib N P f (CGoal.done : CGoal S) g0 g2 nex' := by
  obtain ⟨rfl, r2, b2, d2, c2, k2⟩ := copyL_bunt d1 hc
  rcases nex with ⟨⟨s1, f1, b1⟩, th1⟩
  have hb2 : ∀ k, HoonMap.get g2.blocks k =
      if k = g1.bo then some ⟨[], [], Termin.hop th1⟩ else HoonMap.get g1.blocks k := by
    intro k; rw [k2 k]; simp [Gen.emitted, d1, HoonMap.get_put]
  have hargs : th1.args = [] := by
    rcases R.ent with ⟨b, _, _, ha⟩ | e
    · exact ha
    · exact e.elim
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
    obtain ⟨ton, st', a1, a2, a3, a4⟩ := G
    exact ⟨ton, st', a1, a2, (blk (ag st t) regs).trans a3, a4⟩
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    rw [blk (ag st t) regs] at hres
    obtain ⟨r, hm, G⟩ := R.semB cf (fun k hk => by rw [hcf k (by rw [r2]; exact hk), c2]) c ned σ Inv ν O gul
      hN hS hB st t tm s0 s hI htr hs (fun st' t' => ag' (ag st' t')) (by rw [r2] at hned; exact hned) regs
      ⟨hh.1, ((looks_uni _ _ _).mp hh.2).1⟩ hn res hres
    obtain ⟨ton, st', a1, a2, a3, a4⟩ := G
    exact ⟨r, hm, ton, st', a1, a2, (blk (ag st t) regs).trans a3, a4⟩

/-- **The direct tail call `[2 p q b]` in the class under `%done`** (`DoneGS`, the new tower): `p`
in `NextGC0` (every `Frag0` nomm, `frag0_all`), `q` skipped and returning the callee's formula on
every subject, the products of `p` fitting the bell, the need read `N b false`, the call not soft,
and the callee crashing at once on a noun that fits the bell and does not split by its need
(`CalleeNec`).  The premises of `tailN_done` with `NextGC0` for `LOKS`. -/
theorem doneGS_tailN (lib : Lib) {N : Needs} {env : CallEnv} {P : Noun → Prop} {p q : Nomm} {fb fq : Noun}
    {b : Bell} {bNed : NeedOrd} (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : ∀ m, env.sof m p q b bNed = false) (hNf : N b false = some bNed)
    (hnec : CalleeNec lib (SkaModel.Fits b.less) b bNed)
    (Hp : NextGC0 (S := S) (Map := Map) lib N env P fb p) (hq : safeFolFol q = true)
    (hAp : ∀ x gul y, P x → Mink lib gul [] x fb (Tone.zero y) → SkaModel.Fits b.less y)
    (hq1 : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fq = some rc →
      rc = Tone.zero b.fol)
    (hq2 : ∀ {s gul : Noun} {tm : Trace}, P s → Mink lib gul tm s fq (Tone.zero b.fol)) :
    DoneGS S Map lib N env P (n3 (A 2) fb fq) (Nomm.n2 p q (some (b, Option.none))) false := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain rfl := hg.done
  simp only [CGoal.toL] at hr
  obtain ⟨sub, gA, nexS, g5, ha, hp, hc⟩ := runLC_tailN hring hned (hsof _) hq hr
  have hfit : ∀ s, Img lib P fb s → SkaModel.Fits b.less s := fun s ⟨x, gul, hx, hm⟩ => hAp x gul s hx hm
  have e3 : entries (ofSure ⟨sub, HoonSet.empty⟩ : Lazy S) = [] := entries_ofSure _
  have Rq := (jmpN_run (S := S) (Map := Map) lib (P := Img lib P fb) hNf hfit (hnec.mono hfit) b0 d0 hu hcb ha).toGD
    e3 (fun r h => h)
  have cl := needOrdAllocRegs_clean bNed g0 gA sub ha
  have ofs : (ofSure (⟨sub, HoonSet.empty⟩ : Sure S)).sure = ⟨sub, HoonSet.empty⟩ := by simp [ofSure, sure_mk]
  have Hp' : PremG (Map := Map) (ofSure ⟨sub, HoonSet.empty⟩) (jmp0 gA.bo)
      (gA.emitted ⟨[], [], Termin.jmp b (flattenNeed sub)⟩) :=
    { goal := Rq.goalOut b0 (fun r hr => hr.elim), nc := Rq.ncond, ec := Rq.econd, lu := Raw.labUniq_ofSure _,
      cl := (by rw [ofs]; exact cl), ecl := fun e he => (by rw [e3] at he; cases he),
      sa := fun e he => (by rw [e3] at he; cases he), ta := rfl, bo := Nat.le_trans b0 Rq.ext.2.1,
      drop := Rq.ext.2.2.1.trans d0, up := Rq.grow.up hu, clr := hcl.growR Rq.grow, cb := Rq.cfr.below hcb }
  obtain ⟨Qp, Rp, gup, Resp, T2, E2⟩ := Hp Hp' e3 hp
  have R1 := runOKGD_sevenG (minkC7_direct lib P fb fq b.fol hq1 hq2) Rq Rp (Rq.grow.trans gup) gup.toG
    (fun r hr => hr.elim)
  have d5 : g5.drop = false := gup.drop.trans (Rq.ext.2.2.1.trans d0)
  have R2 := R1.copyBunt hu d5 hc
  have TA : TagCS region g0 gA := TagCS.of_k (kt_needOrdAllocRegsH bNed) (kc_needOrdAllocRegs bNed)
    (kd_needOrdAllocRegsH bNed) ha
  have TC : TagCS region g5 g2 := TagCS.of_k (kt_copyL _ _) (kc_copyL _ _) (kd_copyL _ _) hc
  have tg : g2.tags = g5.tags := (kt_copyL _ _).keep _ _ _ hc
  have TE : TagCS region gA (gA.emitted ⟨[], [], Termin.jmp b (flattenNeed sub)⟩) :=
    TagCS.of_eqs (by simp [Gen.emitted]) (by simp [Gen.emitted]) (by simp [Gen.emitted])
  obtain ⟨rfl, -, -, -, -, -⟩ := copyL_bunt d5 hc
  rcases nexS with ⟨⟨s1, f1, b1⟩, th1⟩
  have ee : entries (Lazy.mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ f1 b1 : Lazy S) =
      entries (Lazy.mk s1 f1 b1) := by simp only [entries]
  refine ⟨R2, ?_, Resp.cl, fun e he => Resp.ecl e (by rw [← ee]; exact he),
    fun e he => Resp.sa e (by rw [← ee]; exact he),
    TA.trans (TE.trans (T2.trans TC)),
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
    (hpb : env.pure b = false) (hq : safeFolFol q = true) {sup : Option Nomm} {goal : CGoal S}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (h : runLC env sup (Nomm.n2 p q (some (b, Option.none))) goal.toL region g0 = some (nex, g1)) :
    entries nex.laz = [] := by
  simp only [runLC] at h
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

#check @RunOKGD.copyBunt
#check @doneGS_tailN
#check @entries_dirN_any
#check @noSix_of_sixCount

end Comp
end SkaModel
end Formalization
