import proofs.Total.PreStraight
import proofs.Total.OptWire
import proofs.Total.SccOfSpec
import proofs.Total.UnaryStable

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (OPT-INV) from "the walk gives `PreOpt`" and the step of `+kerf`

`OptInvX` (`OptWire.lean`) says that the straight which `+compile-unary` of the instance hands to `+optimize`
satisfies `OptOK`.  Here it is derived from two statements about one run of `+compile-unary`:

* `WalkPre` (`PreOpt.lean`): the walk at mono `&` hands `PreOpt` to the steps behind it;
* `KerfMid`: `+kerf` takes `PreOpt` to `MidOpt`, the clauses of the blocks behind it with proxies read as bases;

through `straight_optOK` (`PreStraight.lean`: `+to-straight`) and the driver: past its fuel bound the driver's
result is one value, and its straight is the `unaryText` of an environment with the statics of the run
(`Hinted`, `CalledM`, `Axis10`), which is where `WalkPre` and `KerfMid` apply.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-- **The step of `+kerf`**: behind the walk of `+compile-unary`, `+kerf` takes `PreOpt` of what the walk hands
back to `MidOpt` of its own state, at the block and the register it returns. -/
def KerfMid : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (o sub : Nat)
    (s2 : GenSf TM), SndOK snd → Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOpt nex s1 → kerfS nex s1 = some ((o, sub), s2) → MidOpt s2.g o sub

/-- (OPT-INV) of one run of `+compile-unary`, under the statics of the run (at `sndOf code`, with `EnvStat` of the
environment and strictly normal socks of the callees in front). -/
def UnaryOpt : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm → unaryText env (sndOf code) nm = some str → OptOK str

/-- **(OPT-INV) of one run from the walk's `PreOpt` and the step of `+kerf`**. -/
theorem unaryOpt_of (hW : WalkPre) (hK : KerfMid) : UnaryOpt := by
  intro env code nm str hst hno hh hc hx h
  have hsnd := sndOK_sndOf code
  unfold unaryText at h
  have h0 := h
  obtain ⟨⟨nex, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, e2, h⟩ := Option.bind_eq_some_iff.mp h
  have e3 : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := h
  have hP := hW env code nm nex s1 hst hno hh hc hx e1
  have hM := hK env (sndOf code) nm nex s1 o sub s2 hsnd hh hc hx e1 hP e2
  have hblk : (HoonMap.get s2.g.blocks o).isSome = true := by
    obtain ⟨start, hs, -, -⟩ := toStraightF_spec e3
    rw [hs]; rfl
  exact ⟨straight_optOK (unaryStraight hsnd hh hc hx nex s1 o sub s2 e1 e2 hblk) hM e3, _, _, RW.unary_rets h0⟩

/-! ## Through the driver -/

/-- `compileUnary_ret` with (OPT-INV): past the bound, the straight of a returning `Drv.compileUnary`. -/
theorem compileUnary_opt (hU : UnaryOpt) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T)
    (hm : Members T order) {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (hR : Drv.RetsCover T c order)
    (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hn : NaryOK c.nary) (hts : TabS T) (hco : Drv.CacheOK c)
    (log : List Drv.Ev) {func : Bell} {nm : Nomm}
    (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m')
    (hord : ∀ k, k ∈ infoB nm → T.hot k = Option.none → k ∉ scc → (Drv.get c.nary k).isSome = true)
    (hRI : ∀ k, k ∈ infoB nm → ∃ r, Drv.get c.rets k = some r) :
    ∃ fuel, ∀ n u, Drv.compileUnary T (fuel + n) scc order func c log = some u → OptOK u.1 := by
  obtain ⟨fuel, r, hr, p1, p2, p3⟩ := compileScc_ret ht hm ho hR htl hsame hn hts hco log
  refine ⟨fuel, fun n u hu => ?_⟩
  have hh : Hinted (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1).cod nm :=
    hinted_of nm (fun k hk => by
      obtain ⟨m', hm'⟩ := hcl k hk
      exact ht.flag k m' hm')
  have hc : CalledM (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) nm := by
    refine calledM_of nm (fun k hk => ?_) (fun k hk => by
      show ∃ r', Drv.get r.2.1.rets k = some r'
      rw [Drv.compileScc_rets (hr 0)]
      exact hRI k hk)
    show ∃ n, Drv.needOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1 k = some n ∧ ShapeOK n
    unfold Drv.needOf
    cases hhot : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_shapeOK nd (ht.hot k nd hhot)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [ite_eq_left hs]
        refine ⟨_, rfl, ?_⟩
        rw [get_map]
        cases h1 : Drv.get r.1 k with
        | some s => exact snormO_shapeOK _ (p3 k s h1)
        | none => trivial
      · simp only [ite_eq_right hs]
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp (p2 k (Or.inl (hord k hk hhot hs)))
        rw [hs']
        exact ⟨s.need, rfl, snormO_shapeOK _ (p1 k s hs')⟩
  have hrc := compileScc_cok hco (hr n)
  have hst : EnvStat (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) (sndOf T.code) :=
    envStat_of_stOK hts.hot ⟨Drv.compileScc_mem hco (hr n), Drv.tblOK_map hrc.1, Drv.tblOK_nil, hrc.2⟩
  have hno : ∀ k, k ∈ callB nm → Drv.sockNorm k.less = true := fun k hk => by
    obtain ⟨m', hm'⟩ := hcl k hk
    exact hts.norm k m' hm'
  unfold Drv.compileUnary at hu
  rw [hr n] at hu
  simp only [Option.bind_some, hcode, Option.map_eq_some_iff] at hu
  obtain ⟨s, hs, rfl⟩ := hu
  exact hU _ T.code _ _ hst hno hh hc (ht.a10 func nm hcode) ((unaryDone_eq _ _ _).symm.trans hs)

/-- `compileUnaryAll_stable` with (OPT-INV). -/
theorem compileUnaryAll_opt (hU : UnaryOpt) {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (ht : TabOK T) (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {func : Bell}
    {nm : Nomm} (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m') {n : Nat}
    (hn : rk func ≤ n) (c : Drv.Cache) (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS T)
    (hco : Drv.CacheOK c) (hRA : Drv.RetsCoverAll T c) :
    ∃ fuel, ∀ j r u, Drv.compileAll T (fuel + j) (planU T S n func) c log = some r →
      Drv.compileUnary T (fuel + j) (S func).1 (S func).2 func r.1 r.2 = some u → OptOK u.1 := by
  have hfg := hg func ⟨nm, hcode⟩
  have hrank : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → rk k ≤ n := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · have := hr.downU func k hk; omega
    · have := hr.down func k hk; omega
  have hcodeK : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → ∃ m, T.code k = some m := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨nm', hc', hki, -, -⟩ := asksU_mem hk
      rw [hcode] at hc'
      cases hc'
      exact hcl k (infoB_sub_callB nm k hki)
    · exact asksOf_code hfg.1 hk
  obtain ⟨f1, r, h1, h2, h3⟩ := compileAll_ret' ht hts (planU T S n func) c log
    (fun so hso => by
      obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp hso
      exact plan_code hg n (hcodeK k hk) hso)
    (fun so hso => by
      obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp hso
      exact hRA so.2 (fun b hb => ((plan_code hg n (hcodeK k hk) hso).1 b hb).1))
    (listOrder_flatMap _ _ (fun k hk P => plan_order hr n k (hrank k hk) P) _) hc hco
  have hRU : Drv.RetsCover T r.1 (S func).2 :=
    (hRA (S func).2 (fun b hb => (hfg.1 b hb).1)).of_rets (Drv.compileAll_rets _ _ _ _ (h1 0))
  have hin : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → (Drv.get r.1.nary k).isSome = true := fun k hk =>
    h3 k (Or.inr ⟨S k, List.mem_flatMap.mpr ⟨k, hk, plan_last T S n k⟩, hr.self k⟩)
  have ho : OrderOK T (S func).1 (S func).2 r.1.nary := fun b hb nm' hi k hk hh hs => by
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp
      (hin k (List.mem_append_right _ (mem_asksOf hb hi hk hh hs)))
    exact ⟨s, hs', h2 k s hs'⟩
  obtain ⟨f4, h4⟩ := compileUnary_opt hU ht hfg.1 ho hRU hfg.2.2 hfg.2.1 h2 hts
    (compileAll_cok _ _ _ _ hco (h1 0)) r.2 hcode hcl
    (fun k hk hh hs => hin k (List.mem_append_left _ (mem_asksU hcode hk hh hs)))
    (fun k hk => by
      obtain ⟨rr, hrr⟩ := (hRA [k] (fun b hb => by
        cases List.mem_singleton.mp hb
        exact hcl k (infoB_sub_callB nm k hk))).mine k (List.mem_singleton.mpr rfl)
      refine ⟨rr, ?_⟩
      rw [Drv.compileAll_rets _ _ _ _ (h1 0)]
      exact hrr)
  refine ⟨f1 + f4, fun j r' u e1 e2 => ?_⟩
  have e : f1 + f4 + j = f1 + (f4 + j) := by omega
  rw [e, h1] at e1
  cases e1
  exact h4 (f1 + j) u (by rw [show f4 + (f1 + j) = f1 + f4 + j from by omega]; exact e2)

/-- `compileUnaryTop_stable` with (OPT-INV). -/
theorem compileUnaryTop_opt (hU : UnaryOpt) {T : Drv.Tab} {scc : Bell → List Bell} {rk : Bell → Nat}
    (ht : TabOK (withInl T (sccOrd T scc) rk)) (hr : AskRank (withInl T (sccOrd T scc) rk) (sccOrd T scc) rk)
    (hi : InlOK T (sccOrd T scc))
    (hcode : ∀ b, (∃ m, T.code b = some m) → ∀ x, x ∈ scc b → ∃ m, T.code x = some m)
    (hsoft : ∀ b, (∃ m, T.code b = some m) → SoftRet (withInl T (sccOrd T scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : T.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS (withInl T (sccOrd T scc) rk)) (hco : Drv.CacheOK c)
    (hRA : Drv.RetsCoverAll (withInl T (sccOrd T scc) rk) c) :
    ∃ fuel, ∀ j r u,
      Drv.compileAll (withInl T (sccOrd T scc) rk) (fuel + j)
          (planU (withInl T (sccOrd T scc) rk) (sccOrd T scc) n func) c log = some r →
        Drv.compileUnary (withInl T (sccOrd T scc) rk) (fuel + j) (scc func)
          ((orderM T (scc func)).getD []) func r.1 r.2 = some u → OptOK u.1 := by
  have hdU : ∀ b k, k ∈ asksU T (sccOrd T scc) b → rk k < rk b := fun b k hk => hr.downU b k hk
  exact compileUnaryAll_opt hU ht hr
    (fun k hk => sccOK_inl (T := T) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi (hcode k hk)
      (hsoft k hk)) hfunc (hi.closed func nm hfunc) hn c log hc hts hco hRA

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- `compileUnaryScan_stable` with (OPT-INV). -/
theorem compileUnaryScan_opt (hU : UnaryOpt) {lib : Lib} {L : LongB M} (hI : InvB lib L)
    (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Ring} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk)
      (sccOrd (scanTab L fl cole held) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c)
    (hRA : Drv.RetsCoverAll (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) c) :
    ∃ fuel, ∀ j r u,
      Drv.compileAll (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) (fuel + j)
          (planU (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk)
            (sccOrd (scanTab L fl cole held) scc) n func) c log = some r →
        Drv.compileUnary (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) (fuel + j) (scc func)
          ((orderM (scanTab L fl cole held) (scc func)).getD []) func r.1 r.2 = some u → OptOK u.1 := by
  have ht : TabOK (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      wf := scan_wf hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  exact compileUnaryTop_opt hU ht hr hi hcode hsoft hfunc hn c log hc (scan_tabS hI _ _ _ _) hco hRA

/-- `unaryRunP_parts` with (OPT-INV). -/
theorem unaryRunP_opt (hU : UnaryOpt) {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0)
    (hRA : Drv.RetsCoverAll (tabX fS L j sccs scc inl) c0) :
    ∃ fuel, ∀ k r u,
      Drv.compileAll (tabX fS L j sccs scc inl) (fuel + k)
          (planU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r →
        Drv.compileUnary (tabX fS L j sccs scc inl) (fuel + k) (tapKeys scc) (ordX fS L j sccs scc func).2 func
          r.1 r.2 = some u → OptOK u.1 := by
  rw [tabX_eq hinl (sccX_sccT hfS hS hin hscc)] at hRA ⊢
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX0 fS L j sccs scc =
      withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  rw [e] at hRA
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX L b = some pu := fun b m hb => flagX_some hb
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, hr⟩ := compileUnaryScan_opt hU hI hcov (fl := flagX L)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc hco
    hRA
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : tapKeys scc = sccX fS L sccs scc func := by simp [sccX, hfm]
  refine ⟨fuel, fun k r u e1 e2 => ?_⟩
  unfold ordX tab0X at e1 e2
  rw [e] at e1 e2
  rw [ef] at e2
  exact hr k r u e1 e2

/-- **(OPT-INV) of the instance** from (OPT-INV) of one run and (SOFT-RET): the run of the driver at its fuel
`unaFuelX` is the one stable result past the bound, whose straight is the `unaryText` of an environment with the
statics. -/
theorem optInvX_of (hU : UnaryOpt) {lib : Lib} (hsoft : SoftRetX M R lib sccFuelX) : OptInvX M R lib := by
  intro L j c scc func nm hI hcov hin hfunc hS hscc hinl hc hco hg u hu
  have hs := hsoft L j c.sccs scc hI hcov hin hS
  obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.mp (retsX_isSome sccFuelX_ok hI hcov hin hS hscc hinl c.rest.rets)
  have hRA := retsCoverAll_cacheX sccFuelX_ok hI hcov hin hS hscc hinl hg hrt
  have hco' := cacheX_cok (fS := sccFuelX) (L := L) (j := j) (scc := scc) hco
  obtain ⟨f1, r, u1, -, h1⟩ := unaryRunP_parts sccFuelX_ok hI hcov hin hfunc hS hscc hs hinl
    (cacheX sccFuelX L j scc c) hc hco' hRA
  obtain ⟨f2, h2⟩ := unaryRunP_opt hU sccFuelX_ok hI hcov hin hfunc hS hscc hs hinl
    (cacheX sccFuelX L j scc c) hc hco' hRA
  have ho : OptOK u1.1 := h2 f1 r u1 (by rw [Nat.add_comm]; exact (h1 f2).1) (by rw [Nat.add_comm]; exact (h1 f2).2)
  obtain ⟨N, keep, hd⟩ := demandRun_stable
    (cands := asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
      asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func)) h1
  have hrun' : ∃ v, ∀ k, unaryRunX sccFuelX L j c.sccs scc c.rest.inl func
      (cacheX sccFuelX L j scc c) (N + k) = some (u1.1, v) := ⟨_, hd⟩
  obtain ⟨v, hrun⟩ := hrun'
  have hP : ∃ n, UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c) n :=
    ⟨N + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have hu' : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c)
      (fuelOf (UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c))) =
        some (u1.1, v) := by
    rw [← hsp.2 N, Nat.add_comm]
    exact hrun _
  have hu2 : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c)
      (unaFuelX sccFuelX func scc L j c) = some u := hu
  unfold unaFuelX at hu2
  rw [hu'] at hu2
  cases hu2
  exact ho

/-- **(OPT-INV) of the instance from "the walk gives `PreOpt`", the step of `+kerf`, and (SOFT-RET)**. -/
theorem optInvX_of_walk (hW : WalkPre) (hK : KerfMid) {lib : Lib} (hsoft : SoftRetX M R lib sccFuelX) :
    OptInvX M R lib :=
  optInvX_of (unaryOpt_of hW hK) hsoft

end Formalization.SkaModel.Total
