import proofs.Sound.Optimizer.MonoQ
import proofs.Total.StrClosedGlue
import proofs.Total.RetsInst
import proofs.Sound.Run.RetsEmitFinish
import proofs.Sound.Rets.FormFacts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The shapes of the straights of the caches have six registers at most

The invariant of the caches says of every straight that it is well formed as to products in parts at some table
of shapes and some shape of the function (`Opt.RetsAnn`, a clause of `OptOK`).  This file keeps the stronger
clause `RetsAnnB`: no shape of that table and not the shape of the function has more than eight registers.  It
is what the two bounds of `+eval-ends` on the code of a poke need (`Opt.retsWf_parts`,
`proofs/Sound/Optimizer/SwitchSane.lean`).

The bound is a fact of the table that a compile reads, so it cannot be a statement of one compile under its
statics (`MemberQ`, `UnaryP`): those do not say what the environment holds.  The road here is the one of
`proofs/Total/StrClosedGlue.lean`, with the table in view:

* `MemR T rt Q`: `member` at `%done` gives a straight with `Q`, in every environment whose table of shapes is
  `rt` and whose `mine` is the entry of the bell;
* `compileAll_rq`, `compileUnary_rq`, `demandRun_rq`, `demandScc_rq`: the driver keeps `Q` of `nary.cache` at a
  cache whose `rets` is `rt` (the driver never writes `rets.cache`: `Drv.compileScc_rets`);
* `retsX_bound`: every entry of the table that the arms hand to the driver (`retsX`) has six registers at most.
  The table has (RETS-GOOD), so an entry is `retsOf loc b`, a trim at `rets-max` (`retsTrim_size_le`);
* `memR_bound`, `unaryR_bound`: at a table with that bound a compile gives `RetsAnnB` (`RW.memberDone_rets`,
  `RW.unary_rets`);
* `unaryArmX_retsB`, `sccArmX_retsB`: `+compile-unary` and `+compile-scc` of the instance;
* **`stepRetsB`**, `direRetsB`, `fullRetsB`, `fastRetsB`: the compile step and the three pokes keep `CacheRB`,
  "every straight of `mono.cache` and of `nary.cache` has `RetsAnnB`", at a state with `InvXN`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **Well formed as to products in parts, at shapes of eight registers at most**: `Opt.RetsAnn` with the bound
on every shape of the table and on the shape of the function. -/
def RetsAnnB (s : Straight TM) : Prop :=
  ∃ (R : Shapes) (r : Rets), RetsWf R r s.blocks ∧ (∀ a, (R a).size ≤ 8) ∧ r.size ≤ 8

/-! ## The driver, with the table of shapes in view -/

/-- **`member` at `%done` gives a straight with `Q`**, at the nomm the table gives the bell, in an environment
whose table of shapes is `rt` and whose `mine` is the entry of the bell. -/
def MemR (T : Drv.Tab) (rt : Drv.Tbl Rets) (Q : Bell → Straight TM → Prop) : Prop :=
  ∀ {hel fre : Cape} (env : CallEnv) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd) (top : NeedOrd)
    (out : MemOut TM), env.rets = Drv.get rt → Drv.get rt b = some env.mine → T.inl b = some nm →
    memberDone env (sndOf T.code) b nm hel fre keep was prev top = some out → Q b out.str

section
variable {T : Drv.Tab} {rt : Drv.Tbl Rets} {Q : Bell → Straight TM → Prop}

theorem doneMember_rq (hQ : MemR T rt Q) {scc : List Bell} {keep : Bool} {b : Bell} {ml : Drv.Tbl NeedOrd}
    {c : Drv.Cache} (hr : c.rets = rt) {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache}
    (h : Drv.doneMember T scc keep b ml c = some r) :
    r.2.2.nary = c.nary ∧ r.2.2.rets = c.rets ∧ Q b r.1.str := by
  obtain ⟨nm, mi, o, hnm, hmi, ho, rfl⟩ := Drv.doneMember_some.mp h
  refine ⟨rfl, rfl, hQ _ _ _ _ _ _ _ _ ?_ ?_ hnm ho⟩
  · show Drv.get c.rets = Drv.get rt
    rw [hr]
  · show Drv.get rt b = some mi
    rw [← hr]
    exact hmi

theorem finalOne_rq (hQ : MemR T rt Q) {scc : List Bell} {keep : Bool} (x : Drv.FinSt) (b : Bell) (x' : Drv.FinSt)
    (hx : x.2.2.1.rets = rt ∧ NaryQ Q x.2.1 ∧ NaryQ Q x.2.2.1.nary) (h : Drv.finalOne T scc keep x b = some x') :
    x'.2.2.1.rets = rt ∧ NaryQ Q x'.2.1 ∧ NaryQ Q x'.2.2.1.nary := by
  unfold Drv.finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨hn, hrr, hq⟩ := doneMember_rq hQ hx.1 hs
  refine ⟨?_, fun k s hg => ?_, ?_⟩
  · show c'.rets = rt
    rw [show c'.rets = x.2.2.1.rets from hrr]
    exact hx.1
  · have hg' : Drv.get (Drv.put x.2.1 b o.str) k = some s := hg
    by_cases e : b = k
    · subst e
      rw [get_put_self] at hg'
      cases hg'
      exact hq
    · rw [get_put_ne _ e] at hg'
      exact hx.2.1 k s hg'
  · show NaryQ Q c'.nary
    rw [show c'.nary = x.2.2.1.nary from hn]
    exact hx.2.2

theorem final_rq (hQ : MemR T rt Q) {scc : List Bell} {keep : Bool} {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    {log : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hr : c.rets = rt)
    (hc : NaryQ Q c.nary) (h : Drv.final T scc keep ml c log = some r) : NaryQ Q r.1 ∧ NaryQ Q r.2.1.nary := by
  unfold Drv.final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, rfl⟩ := h
  have hh : c1.rets = rt ∧ NaryQ Q fin1 ∧ NaryQ Q c1.nary :=
    Drv.foldlM_inv (Drv.finalOne T scc keep)
      (fun x => x.2.2.1.rets = rt ∧ NaryQ Q x.2.1 ∧ NaryQ Q x.2.2.1.nary)
      (fun s a s' hs hh => finalOne_rq hQ s a s' hs hh) scc (ml, [], c, log) _
      ⟨hr, (fun _ _ h => nomatch h), hc⟩ hf
  refine ⟨hh.2.1, fun k s hg => ?_⟩
  have hg' : Drv.get (fin1 ++ c1.nary) k = some s := hg
  rw [get_append] at hg'
  cases h1 : Drv.get fin1 k with
  | some v => rw [h1] at hg'; cases hg'; exact hh.2.1 k _ h1
  | none => rw [h1] at hg'; exact hh.2.2 k s hg'

/-- **`Drv.compileScc` keeps `Q` of `nary.cache`**, at a cache whose table of shapes is `rt`. -/
theorem compileScc_rq (hQ : MemR T rt Q) {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hr : c.rets = rt) (hc : NaryQ Q c.nary)
    (h : Drv.compileScc T fuel scc order c log = some r) : NaryQ Q r.1 ∧ NaryQ Q r.2.1.nary := by
  unfold Drv.compileScc at h
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    cases h
    exact ⟨get_cachedQ hc scc, hc⟩
  · rw [ite_eq_right hall] at h
    by_cases hal : Drv.alone T scc = true
    · rw [ite_eq_left hal] at h
      exact final_rq hQ hr hc h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : m.2.1.nary = c.nary :=
        Drv.foldlM_inv (Drv.mayOne T scc) (fun y => y.2.1.nary = c.nary)
          (fun s a s' hs hh => (mayOne_nary hh).trans hs) (order ++ order) ([], c, log) m rfl hm
      have h2 : x.2.1.nary = m.2.1.nary := sweepLoop_nary fuel _ ([], m.2.1, m.2.2) x hx
      have r1 : m.2.1.rets = c.rets :=
        Drv.foldlM_inv (Drv.mayOne T scc) (fun y => y.2.1.rets = c.rets)
          (fun s a s' hs hh => (Drv.mayOne_rets hh).trans hs) (order ++ order) ([], c, log) m rfl hm
      have r2 : x.2.1.rets = m.2.1.rets := Drv.sweepLoop_rets fuel _ ([], m.2.1, m.2.2) x hx
      exact final_rq hQ (by rw [r2, r1]; exact hr) (by rw [h2, h1]; exact hc) hf

/-- **`Drv.compileAll` keeps `Q` of `nary.cache`.** -/
theorem compileAll_rq (hQ : MemR T rt Q) {fuel : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (r : Drv.Cache × List Drv.Ev), c.rets = rt → NaryQ Q c.nary →
    Drv.compileAll T fuel l c log = some r → NaryQ Q r.1.nary
  | [], c, log, r, _, hc, h => by
    simp only [Drv.compileAll, Option.some.injEq] at h
    subst h
    exact hc
  | (scc, order) :: l, c, log, r, hr, hc, h => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    exact compileAll_rq hQ l _ _ r ((Drv.compileScc_rets h1).trans hr) (compileScc_rq hQ hr hc h1).2 h2

/-- **`Drv.compileUnary` keeps `Q` of `nary.cache`**, and the straight by subject has `Q'` when `unaryDone` of the
code of the bell has, in an environment whose table of shapes is `rt`. -/
theorem compileUnary_rq (hQ : MemR T rt Q) {Q' : Straight TM → Prop} {func : Bell}
    (hU : ∀ (env : CallEnv) (nm : Nomm) (s : Straight TM), env.rets = Drv.get rt → T.code func = some nm →
      unaryDone env (sndOf T.code) nm = some s → Q' s)
    {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {u : Straight TM × Drv.Cache × List Drv.Ev} (hr : c.rets = rt) (hc : NaryQ Q c.nary)
    (h : Drv.compileUnary T fuel scc order func c log = some u) : Q' u.1 ∧ NaryQ Q u.2.1.nary := by
  unfold Drv.compileUnary at h
  obtain ⟨r, hr1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨hU _ nm s ?_ hnm hs, (compileScc_rq hQ hr hc hr1).2⟩
  show Drv.get r.2.1.rets = Drv.get rt
  rw [Drv.compileScc_rets hr1, hr]

/-- **`+compile-unary` on demand keeps `Q` of `nary.cache`.** -/
theorem demandRun_rq (hQ : MemR T rt Q) {Q' : Straight TM → Prop} {func : Bell}
    (hU : ∀ (env : CallEnv) (nm : Nomm) (s : Straight TM), env.rets = Drv.get rt → T.code func = some nm →
      unaryDone env (sndOf T.code) nm = some s → Q' s)
    {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell} {c : Drv.Cache}
    {u : Straight TM × Drv.Cache × List Drv.Ev} (hr : c.rets = rt) (hc : NaryQ Q c.nary)
    (h : demandRun T n pl cands scc order func c = some u) : Q' u.1 ∧ NaryQ Q u.2.1.nary := by
  unfold demandRun at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq' : Drv.compileAll T n pl c [] = some q.1 := by
    rw [← compileAllD_fst, hq]
    rfl
  obtain ⟨a, b⟩ := compileUnary_rq hQ hU ((Drv.compileAll_rets pl c [] q.1 hq').trans hr)
    (compileAll_rq hQ pl c [] q.1 hr hc hq') hu0
  exact ⟨a, naryQ_prune _ b⟩

/-- **`+compile-scc` on demand keeps `Q` of `nary.cache`.** -/
theorem demandScc_rq (hQ : MemR T rt Q) {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (hr : c.rets = rt) (hc : NaryQ Q c.nary)
    (h : demandScc T n pl roots c = some u) : NaryQ Q u.1.nary := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq' : Drv.compileAll T n pl c [] = some q.1 := by
    rw [← compileAllD_fst, hq]
    rfl
  exact naryQ_prune _ (compileAll_rq hQ pl c [] q.1 hr hc hq')

end

/-! ## The bound -/

/-- An entry that `+rets-scc` writes has six registers at most: it is a trim at `rets-max`. -/
theorem retsOf_size (loc : Loc) (b : Bell) : (retsOf loc b).size ≤ 6 := by
  unfold retsOf
  have h := retsTrim_size_le (formRets ((loc b).getD ProdForm.top)) retsMax
  have e : max 1 retsMax = 6 := rfl
  rw [e] at h
  exact h

/-- **At a table whose entries have six registers at most, a compile by arguments gives `RetsAnnB`.** -/
theorem memR_bound {T : Drv.Tab} {rt : Drv.Tbl Rets} (hb : ∀ a v, Drv.get rt a = some v → v.size ≤ 6) :
    MemR T rt (fun _ s => RetsAnnB s) := by
  intro hel fre env b nm keep was prev top out he hm hnm ho
  refine ⟨_, _, RW.memberDone_rets ho, fun a => ?_, ?_⟩
  · show ((env.rets a).getD Rets.one).size ≤ 8
    rw [he]
    cases hg : Drv.get rt a with
    | none => show Rets.one.size ≤ 8; decide
    | some v =>
      have := hb a v hg
      show v.size ≤ 8
      omega
  · have := hb b _ hm
    omega

/-- **At such a table the code by subject has `RetsAnnB`.** -/
theorem unaryR_bound {rt : Drv.Tbl Rets} (hb : ∀ a v, Drv.get rt a = some v → v.size ≤ 6) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {s : Straight TM} (he : env.rets = Drv.get rt)
    (hs : unaryDone env snd nm = some s) : RetsAnnB s := by
  refine ⟨_, _, RW.unary_rets hs, fun a => ?_, by decide⟩
  show ((env.rets a).getD Rets.one).size ≤ 8
  rw [he]
  cases hg : Drv.get rt a with
  | none => show Rets.one.size ≤ 8; decide
  | some v =>
    have := hb a v hg
    show v.size ≤ 8
    omega

section Instance

variable {lib : Lib}

/-- **Every entry of the table that the arms hand to the driver has six registers at most.**  The table is
`+rets-scc` at the SCC of every bell of the code table, from a `rets.cache` with (RETS-GOOD); it has (RETS-GOOD)
(`retsTab_good`), so an entry is what `+rets-scc` writes. -/
theorem retsX_bound {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) {rets : M Bell Rets} (hg : RetsGoodX L j rets)
    {rt : RTbl} (h : retsX fS L j sccs scc inl rets = some rt) :
    ∀ b v, Drv.get rt b = some v → v.size ≤ 6 := by
  have hT := sccX_sccT hfS hS hin hscc
  have hs : SccIs L.code (sccX fS L sccs scc) := sccT_is hT
  have hg' := hg _ hT
  unfold retsX ordX at h
  rw [tabX_scan hfS hI hcov hin hS hscc hinl] at h
  unfold tab0X at h hg'
  have hK := kidRank_scan (held := fun b => Treap.gut j.held b (Cape.no, Cape.no)) hI hcov hs (flagX L)
    (fun b => Treap.get j.cole b)
  unfold drvRets at h
  obtain ⟨hgood, -, -⟩ := retsTab_good hK (allSccs_cls hK (fun b hb => tapKeys_code.mp hb)) hg' h
  intro b v hv
  rw [← rget_eq_get] at hv
  obtain ⟨loc, -, rfl⟩ := hgood.fixed b v hv
  exact retsOf_size loc b

/-- **`+compile-unary` of the instance**: the straight by subject has `RetsAnnB`, the `nary.cache` it leaves
keeps it, and `mono.cache` is not written. -/
theorem unaryArmX_retsB {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit} {func : Bell}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hg : RetsGoodX L j c.rest.rets)
    (hq : ∀ k s, Treap.get c.nary k = some s → RetsAnnB s) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX (unaFuelX sccFuelX) func scc L j h c = some u) :
    RetsAnnB u.1.1 ∧ (∀ k s, Treap.get u.2.nary k = some s → RetsAnnB s) ∧ u.2.mono = c.mono := by
  obtain ⟨rt, w, rs, hrt, hw, -, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw
  have hb := retsX_bound sccFuelX_ok hI hcov hin hS hscc hinl hg hrt
  obtain ⟨a, b⟩ := demandRun_rq (Q := fun _ s => RetsAnnB s) (Q' := RetsAnnB) (memR_bound hb)
    (fun env nm s he _ hs => unaryR_bound hb he hs) (cacheX_rets hrt) (naryQ_tap hq) hw
  exact ⟨a, writeBack_q hq b, rfl⟩

/-- **`+compile-scc` of the instance**: the `nary.cache` it leaves keeps `RetsAnnB`, and `mono.cache` is not
written. -/
theorem sccArmX_retsB {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit} {b : Bell}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b x ∧ CReach L.code x b)
    (hinl : InlInv L j c.rest.inl) (hg : RetsGoodX L j c.rest.rets)
    (hq : ∀ k s, Treap.get c.nary k = some s → RetsAnnB s) {h : H}
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hu : sccArmX sccFuelX (sccCFuelX sccFuelX) scc L j h c = some u) :
    (∀ k s, Treap.get u.2.nary k = some s → RetsAnnB s) ∧ u.2.mono = c.mono := by
  cases htk : (tapKeys scc).head? with
  | none =>
    unfold sccArmX at hu
    simp only [htk, Option.some.injEq] at hu
    subst hu
    exact ⟨hq, rfl⟩
  | some func =>
    obtain ⟨rt, w, rs, hrt, hw, -, rfl⟩ := (sccArmX_some htk).mp hu
    unfold sccRunX at hw
    have hb := retsX_bound sccFuelX_ok hI hcov hin hS hscc hinl hg hrt
    have b := demandScc_rq (Q := fun _ s => RetsAnnB s) (memR_bound hb) (cacheX_rets hrt) (naryQ_tap hq) hw
    exact ⟨writeBack_q hq b, rfl⟩

end Instance

/-! ## The compile step and the pokes -/

/-- **Every straight of `mono.cache` and of `nary.cache` has `RetsAnnB`.** -/
def CacheRB (c : PokeM.Cache M TM (CRX M)) : Prop :=
  (∀ b s, Treap.get c.mono b = some s → RetsAnnB s) ∧ ∀ b s, Treap.get c.nary b = some s → RetsAnnB s

/-- **The compile step of a poke keeps `CacheRB` when it returns**, at a state with `InvXN`. -/
theorem stepRetsB {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib st) (hC : CacheRB st.cache)
    {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M R) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : CacheRB p.2.cache := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show CacheRB p0.2
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv
  have hB := hJ.scan.invB
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hC
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hbc := (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨h1, h2, h3⟩ :=
        unaryArmX_retsB (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn
          hS' hcls hJ.inl hJ.rets hC.2 hu
      refine ⟨fun k s hk => ?_, h2⟩
      have hk' : Treap.get (Treap.put u.2.mono b u.1.1) k = some s := hk
      rw [Treap.get_put] at hk'
      split at hk'
      · cases hk'
        exact h1
      · rw [h3] at hk'
        exact hC.1 k s hk'
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hC
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      have hbc : ∃ e, Treap.get st.long.code b = some e := by
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨h2, h3⟩ :=
        sccArmX_retsB (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn
          hS' hcls hJ.inl hJ.rets hC.2 hu
      refine ⟨fun k s hk => ?_, h2⟩
      have hk' : Treap.get u.2.mono k = some s := hk
      rw [h3] at hk'
      exact hC.1 k s hk'

/-- **A `%dire` poke keeps `CacheRB` when it returns.** -/
theorem direRetsB {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib st) (hC : CacheRB st.cache)
    {b : Bell} {m : Bool} {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : CacheRB st'.cache := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepRetsB hA opt hI hC hp1

/-- **A `%full` poke keeps `CacheRB` when it returns.** -/
theorem fullRetsB (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib}
    {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXN (M := M) (H := H) lib st) (hC : CacheRB st.cache)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hA : StepArms (armsXC A0 env jet fold frozen X)) : CacheRB st'.cache := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXN lib ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    ⟨scanKeepsD A0 hI.inv hk, hI.nary⟩
  split at hp
  · cases hp
    exact hC
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepRetsB hA opt hI1 hC hp1

/-- **A `%fast` poke keeps `CacheRB` when it returns**: the cache is kept or dropped. -/
theorem fastRetsB (Ar : Arms M TM (JX M Total.Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hC : CacheRB st.cache) {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : CacheRB st'.cache := by
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  refine ⟨fun b s hb => ?_, fun b s hb => ?_⟩
  · have hb' : Treap.get q.2.mono b = some s := hb
    rcases hc with e | e
    · rw [e] at hb'
      exact hC.1 b s hb'
    · rw [e] at hb'
      simp [dropCache, Treap.get_empty] at hb'
  · have hb' : Treap.get q.2.nary b = some s := hb
    rcases hc with e | e
    · rw [e] at hb'
      exact hC.2 b s hb'
    · rw [e] at hb'
      simp [dropCache, Treap.get_empty] at hb'

end Formalization.SkaModel.Total
