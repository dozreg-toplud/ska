import lemmas.Total.KerfProof
import lemmas.Opt.NaryQ

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track OPT, run one: a predicate of the straight of `+compile-unary`, through the driver

TOT's chain `unaryOpt_of` .. `optInvX_of` (`lemmas/Total/PreWire.lean`) carries ONE predicate of the straight that
`+compile-unary` returns, `OptOK`, from one run (`UnaryOpt`: `unaryText env snd nm = some str` under the statics)
to the instance (`OptInvX`).  Nothing in it reads `OptOK`.  This file is that chain with a predicate `P` in its
place, in the namespace `Formalization.SkaModel.Total.OptP` so that TOT's text resolves its names as it does in
TOT's file (the text of `compileUnary_opt`, `compileUnaryAll_opt`, `compileUnaryTop_opt`, `compileUnaryScan_opt`,
`unaryRunP_opt`, `optInvX_of`, generated from TOT's file; the proofs are TOT's):

* `UnaryP P`: `P` of the straight of one run, under the statics of the run;
* `OptInvP M R P lib`: `P` of the straight that `+compile-unary` of the instance returns;
* **`optInvP_of : UnaryP P → SoftRetX M R lib sccFuelX → OptInvP M R P lib`**;
* `UnaryIs`: "the straight is `unaryText` of an environment with the statics"; `unaryP_is : UnaryP UnaryIs` holds
  by definition, so `optInvP_of unaryP_is` says of every straight of `+compile-unary` of the instance that it is
  the product of the text of one run, and every `UnaryP P` follows from it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total.OptP

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-- `P` of the straight of one run of `+compile-unary`, under the statics of the run (`UnaryOpt` with `P`). -/
def UnaryP (P : Straight TM → Prop) : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm → unaryText env (sndOf code) nm = some str → P str

/-- `P` of the straight that `+compile-unary` of the instance returns (`OptInvX` with `P`). -/
def OptInvP (M : Type → Type → Type) [Treap M] (R : Type) (P : Straight TM → Prop) (lib : Lib) : Prop :=
  ∀ (L : LongB M) (j : JX M R) (c : PokeM.Cache M TM (CRX M)) (scc : M Bell Unit) (func : Bell) (nm : Nomm),
    InvB lib L → CallsCover L.code → CallsIn L.code → FlagsOK L.code j.flags → realOf L.code func = some nm →
    SccsOK L.code c.sccs → (∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) →
    InlInv L j c.rest.inl → NaryOK (Treap.tap c.nary) →
    RunSpec.Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ →
    ∀ u, unaryRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
        (unaFuelX (R := R) sccFuelX func scc L j c) = some u → P u.1

/-! ## Through the driver -/

/-- `compileUnary_ret` with a predicate `P` of the straight in the place of `OptOK`: past the bound, the straight of a returning `Drv.compileUnary`. -/
theorem compileUnary_p {P : Straight TM → Prop} (hU : UnaryP P) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T)
    (hm : Members T order) {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hn : NaryOK c.nary) (hts : TabS T) (hco : Drv.CacheOK c)
    (log : List Drv.Ev) {func : Bell} {nm : Nomm}
    (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m')
    (hord : ∀ k, k ∈ infoB nm → T.hot k = Option.none → k ∉ scc → (Drv.get c.nary k).isSome = true) :
    ∃ fuel, ∀ n u, Drv.compileUnary T (fuel + n) scc order func c log = some u → P u.1 := by
  obtain ⟨fuel, r, hr, p1, p2, p3⟩ := compileScc_ret ht hm ho htl hsame hn hts hco log
  refine ⟨fuel, fun n u hu => ?_⟩
  have hh : Hinted (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1).cod nm :=
    hinted_of nm (fun k hk => by
      obtain ⟨m', hm'⟩ := hcl k hk
      exact ht.flag k m' hm')
  have hc : CalledM (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) nm := by
    refine calledM_of nm (fun k hk => ?_)
    show ∃ n, Drv.needOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1 k = some n ∧ ShapeOK n
    unfold Drv.needOf
    cases hhot : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_shapeOK nd (ht.hot k nd hhot)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [if_pos hs]
        refine ⟨_, rfl, ?_⟩
        rw [get_map]
        cases h1 : Drv.get r.1 k with
        | some s => exact snormO_shapeOK _ (p3 k s h1)
        | none => trivial
      · simp only [if_neg hs]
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

/-- `compileUnaryAll_stable` with a predicate `P` of the straight in the place of `OptOK`. -/
theorem compileUnaryAll_p {P : Straight TM → Prop} (hU : UnaryP P) {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (ht : TabOK T) (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {func : Bell}
    {nm : Nomm} (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m') {n : Nat}
    (hn : rk func ≤ n) (c : Drv.Cache) (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS T)
    (hco : Drv.CacheOK c) :
    ∃ fuel, ∀ j r u, Drv.compileAll T (fuel + j) (planU T S n func) c log = some r →
      Drv.compileUnary T (fuel + j) (S func).1 (S func).2 func r.1 r.2 = some u → P u.1 := by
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
    (listOrder_flatMap _ _ (fun k hk P => plan_order hr n k (hrank k hk) P) _) hc hco
  have hin : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → (Drv.get r.1.nary k).isSome = true := fun k hk =>
    h3 k (Or.inr ⟨S k, List.mem_flatMap.mpr ⟨k, hk, plan_last T S n k⟩, hr.self k⟩)
  have ho : OrderOK T (S func).1 (S func).2 r.1.nary := fun b hb nm' hi k hk hh hs => by
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp
      (hin k (List.mem_append_right _ (mem_asksOf hb hi hk hh hs)))
    exact ⟨s, hs', h2 k s hs'⟩
  obtain ⟨f4, h4⟩ := compileUnary_p hU ht hfg.1 ho hfg.2.2 hfg.2.1 h2 hts
    (compileAll_cok _ _ _ _ hco (h1 0)) r.2 hcode hcl
    (fun k hk hh hs => hin k (List.mem_append_left _ (mem_asksU hcode hk hh hs)))
  refine ⟨f1 + f4, fun j r' u e1 e2 => ?_⟩
  have e : f1 + f4 + j = f1 + (f4 + j) := by omega
  rw [e, h1] at e1
  cases e1
  exact h4 (f1 + j) u (by rw [show f4 + (f1 + j) = f1 + f4 + j from by omega]; exact e2)

/-- `compileUnaryTop_stable` with a predicate `P` of the straight in the place of `OptOK`. -/
theorem compileUnaryTop_p {P : Straight TM → Prop} (hU : UnaryP P) {T : Drv.Tab} {scc : Bell → List Bell} {rk : Bell → Nat}
    (ht : TabOK (withInl T (sccOrd T scc) rk)) (hr : AskRank (withInl T (sccOrd T scc) rk) (sccOrd T scc) rk)
    (hi : InlOK T (sccOrd T scc))
    (hcode : ∀ b, (∃ m, T.code b = some m) → ∀ x, x ∈ scc b → ∃ m, T.code x = some m)
    (hsoft : ∀ b, (∃ m, T.code b = some m) → SoftRet (withInl T (sccOrd T scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : T.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS (withInl T (sccOrd T scc) rk)) (hco : Drv.CacheOK c) :
    ∃ fuel, ∀ j r u,
      Drv.compileAll (withInl T (sccOrd T scc) rk) (fuel + j)
          (planU (withInl T (sccOrd T scc) rk) (sccOrd T scc) n func) c log = some r →
        Drv.compileUnary (withInl T (sccOrd T scc) rk) (fuel + j) (scc func)
          ((orderM T (scc func)).getD []) func r.1 r.2 = some u → P u.1 := by
  have hdU : ∀ b k, k ∈ asksU T (sccOrd T scc) b → rk k < rk b := fun b k hk => hr.downU b k hk
  exact compileUnaryAll_p hU ht hr
    (fun k hk => sccOK_inl (T := T) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi (hcode k hk)
      (hsoft k hk)) hfunc (hi.closed func nm hfunc) hn c log hc hts hco

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- `compileUnaryScan_stable` with a predicate `P` of the straight in the place of `OptOK`. -/
theorem compileUnaryScan_p {P : Straight TM → Prop} (hU : UnaryP P) {lib : Lib} {L : LongB M} (hI : InvB lib L)
    (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Noun} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
      (sccOrd (scanTab L fl cole) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c) :
    ∃ fuel, ∀ j r u,
      Drv.compileAll (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j)
          (planU (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
            (sccOrd (scanTab L fl cole) scc) n func) c log = some r →
        Drv.compileUnary (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j) (scc func)
          ((orderM (scanTab L fl cole) (scc func)).getD []) func r.1 r.2 = some u → P u.1 := by
  have ht : TabOK (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  exact compileUnaryTop_p hU ht hr hi hcode hsoft hfunc hn c log hc (scan_tabS hI _ _ _ _) hco

/-- `unaryRunP_parts` with a predicate `P` of the straight in the place of `OptOK`. -/
theorem unaryRunP_p {P : Straight TM → Prop} (hU : UnaryP P) {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0) :
    ∃ fuel, ∀ k r u,
      Drv.compileAll (tabX fS L j sccs scc inl) (fuel + k)
          (planU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r →
        Drv.compileUnary (tabX fS L j sccs scc inl) (fuel + k) (tapKeys scc) (ordX fS L j sccs scc func).2 func
          r.1 r.2 = some u → P u.1 := by
  rw [tabX_eq hinl (sccX_sccT hfS hS hin hscc)]
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX0 fS L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX j b = some pu := by
    intro b m hb
    obtain ⟨en, hen, -⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨p, hp⟩ := hfl b en hen
    exact ⟨p.1, by simp [flagX, hp]⟩
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, hr⟩ := compileUnaryScan_p hU hI hcov (fl := flagX j)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc hco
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
theorem optInvP_of {P : Straight TM → Prop} (hU : UnaryP P) {lib : Lib} (hsoft : SoftRetX M R lib sccFuelX) : OptInvP M R P lib := by
  intro L j c scc func nm hI hcov hin hfl hfunc hS hscc hinl hc hco u hu
  have hs := hsoft L j c.sccs scc hI hcov hin hfl hS
  obtain ⟨f1, r, u1, -, h1⟩ := unaryRunP_parts sccFuelX_ok hI hcov hin hfl hfunc hS hscc hs hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco
  obtain ⟨f2, h2⟩ := unaryRunP_p hU sccFuelX_ok hI hcov hin hfl hfunc hS hscc hs hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco
  have ho : P u1.1 := h2 f1 r u1 (by rw [Nat.add_comm]; exact (h1 f2).1) (by rw [Nat.add_comm]; exact (h1 f2).2)
  obtain ⟨N, keep, hd⟩ := demandRun_stable
    (cands := asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
      asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func)) h1
  have hrun' : ∃ v, ∀ k, unaryRunX sccFuelX L j c.sccs scc c.rest.inl func
      ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ (N + k) = some (u1.1, v) := ⟨_, hd⟩
  obtain ⟨v, hrun⟩ := hrun'
  have hP : ∃ n, UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ n :=
    ⟨N + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have hu' : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
      (fuelOf (UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)) =
        some (u1.1, v) := by
    rw [← hsp.2 N, Nat.add_comm]
    exact hrun _
  have hu2 : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
      (unaFuelX sccFuelX func scc L j c) = some u := hu
  unfold unaFuelX at hu2
  rw [hu'] at hu2
  cases hu2
  exact ho

/-- "The straight is the product of the text of one run of `+compile-unary` under the statics." -/
def UnaryIs (str : Straight TM) : Prop :=
  ∃ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm),
    EnvStat env (sndOf code) ∧ (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) ∧
    Hinted env.cod nm ∧ CalledM env nm ∧ Axis10 nm ∧ unaryText env (sndOf code) nm = some str

theorem unaryP_is : UnaryP UnaryIs :=
  fun env code nm _ hes hno hh hc hx h => ⟨env, code, nm, hes, hno, hh, hc, hx, h⟩

/-- Every predicate of one run follows from `UnaryIs`. -/
theorem UnaryP.of_is {P : Straight TM → Prop} (hU : UnaryP P) {str : Straight TM} (h : UnaryIs str) : P str := by
  obtain ⟨env, code, nm, hes, hno, hh, hc, hx, e⟩ := h
  exact hU env code nm str hes hno hh hc hx e

end Formalization.SkaModel.Total.OptP

#check @Formalization.SkaModel.Total.OptP.optInvP_of
#print axioms Formalization.SkaModel.Total.OptP.optInvP_of
#print axioms Formalization.SkaModel.Total.OptP.unaryP_is
