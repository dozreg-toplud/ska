import proofs.Total.TabStable
import proofs.Total.ScanGrow
import proofs.Total.CodeClosed
import proofs.Total.StartWhole
import proofs.Sound.Compile.FinShapeCover
import proofs.Sound.Optimizer.OptArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The glue of the lift: a poke as a run of the driver

The statements `NeedRun` and `PokeRun` of `NeedKeeps.lean` say what a poke of the instance does in the words of the
model of the driver (`RunAt`: a run of `Drv.compileAll` over a list of SCCs with the statics that the folds take).
This file proves the pieces under them.

* `get_tap`: the table of a map reads as the map;
* `tabOK_tabX0`, **`runAt_of`**: a run of the driver of the instance over a list of SCCs of bells with code, with
  (L-ORDER) from the cache, at the cache with the table of shapes `retsX`, is a `RunAt` (the statics: `Members` by
  `members_inl`, `SccCov` and `ListPart` `sccCov_scan` and `listPart_of_cls`, `Whole` from the classes of the cache,
  the cover of `rets.cache` by `retsCoverAll_tabX` from (RETS-GOOD));
* `drvRets_soundX`: P1 of the driver's table of shapes (the `rt` of `RunAt`) from P1 of the table it is made from;
* `RunAt.facts`: `compileAll_facts` (`RunFacts.lean`) of a `RunAt`;
* **`prune_glue`**: the cache that a compile arm writes back (`pruneC` of the cache of the full run, then
  `writeBack`) keeps every straight of the cache before with its sure need, and every straight of it is one of
  the cache before or the straight the full run leaves at a bell of an SCC of the list, with its sure need.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-- The table of a map reads as the map. -/
theorem get_tap {α : Type} (m : M Bell α) (k : Bell) : Drv.get (Treap.tap m) k = Treap.get m k := by
  cases hg : Drv.get (Treap.tap m) k with
  | some v => exact ((Treap.mem_tap _ k v).mp (tbl_get_mem _ k v hg)).symm
  | none =>
    cases h2 : Treap.get m k with
    | none => rfl
    | some v =>
      have := isSome_tap (m := m) (k := k) (by rw [h2]; rfl)
      rw [hg] at this
      cases this

/-- The totality track's statics of the table that computes `+inlined`. -/
theorem tabOK_tabX0 {lib : Lib} {L : LongB M} (hB : InvB lib L) {j : JX M Regs} (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) :
    TabOK (tabX0 sccFuelX L j sccs scc) :=
  let h := QRet.tabOK_tabX hB (j := j) sccFuelX sccs scc (Treap.empty : M Bell Nomm)
  { a10 := h.a10, closed := h.closed, flag := h.flag, less := h.less, hot := h.hot, wf := h.wf }

/-- **A run of the driver of the instance is a `RunAt`.**  The list holds SCCs (with their two orders) of bells
with code, and has (L-ORDER) from the bells of the cache; the cache has strictly normal needs, holds whole
classes, and no `%lax`; its `rets` is `rets.cache` of a state with (RETS-GOOD), and the run is at the cache with the
table `retsX` gives from it (the cache `cacheX` of the arms). -/
theorem runAt_of {lib : Lib} {L : LongB M} {j : JX M Regs} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) {c0 : Drv.Cache} (hn : NaryOK c0.nary)
    (hw : ∀ a k, CReach L.code a k → CReach L.code k a → (Drv.get c0.nary a).isSome = true →
      (Drv.get c0.nary k).isSome = true)
    (hc0 : Drv.CacheOK c0) {rets : M Bell Rets} (hg : RetsGoodX L j rets) (er : c0.rets = Treap.tap rets)
    {rt : RTbl} (hrt : retsX sccFuelX L j sccs scc inl rets = some rt)
    {l : List (List Bell × List Bell)}
    (hl : ∀ so ∈ l, ∃ b, (Treap.get L.code b).isSome = true ∧ so = ordX sccFuelX L j sccs scc b)
    (ho : ListOrder (tabX sccFuelX L j sccs scc inl) l (fun k => (Drv.get c0.nary k).isSome = true))
    {n : Nat} {c : Drv.Cache} {log : List Drv.Ev}
    (hrun : Drv.compileAll (tabX sccFuelX L j sccs scc inl) n l ⟨c0.nary, c0.sure, rt⟩ [] = some (c, log)) :
    RunAt L j c0 l c := by
  have hT := sccX_sccT sccFuelX_ok hS hin hscc
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccT_is hT
  have hRA : Drv.RetsCoverAll (tabX sccFuelX L j sccs scc inl) ⟨c0.nary, c0.sure, rt⟩ :=
    retsCoverAll_tabX sccFuelX_ok hI hcov hin hS hscc hinl hg hrt rfl
  have hrt' : drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (tapKeys L.code) c0.rets = some rt := by
    unfold retsX at hrt
    rw [tabX_eq (j := j) hinl hT] at hrt
    rw [er]
    exact hrt
  rw [tabX_eq (j := j) hinl hT] at ho hrun hRA
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  have hcode : ∀ so ∈ l, ∀ x ∈ so.2, ∃ m, realOf L.code x = some m := by
    intro so hso x hx
    obtain ⟨b, hb, rfl⟩ := hl so hso
    have hx' : x ∈ sccX sccFuelX L sccs scc b := (sccOrd_mem _ _ b x).mp hx
    exact sccIs_code hs b (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hb)) x hx'
  refine ⟨sccs, scc, n, log, rt, hT, hl, hrt', ⟨?_, ho, hn, fun so hso => hRA so.2 (hcode so hso)⟩, ?_, ?_, ?_,
    ⟨hc0.nary, hc0.sure⟩, hrun⟩
  · intro so hso
    obtain ⟨b, hb, rfl⟩ := hl so hso
    rw [e]
    refine members_inl (scan_a10 hI) (fun b => sccIs_self hs b) (downU_scan hcov hs _ _)
      (inlOK_scan hI hcov hs _ _) ?_
    intro x hx
    have hx' : x ∈ sccX sccFuelX L sccs scc b := (sccOrd_mem _ _ b x).mp hx
    exact sccIs_code hs b (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hb)) x hx'
  · intro so hso
    obtain ⟨b, hb, rfl⟩ := hl so hso
    rw [e]
    exact Drv.sccCov_scan hI hcov hs _ _ b
  · exact Drv.listPart_of_cls (S := ordX sccFuelX L j sccs scc) (fun b k hk => sccIs_cls hs b k hk)
      (fun so hso => let ⟨b, _, e⟩ := hl so hso; ⟨b, e⟩)
  · intro so hso a ha h k hk
    obtain ⟨b, hb, rfl⟩ := hl so hso
    obtain ⟨a1, a2⟩ := (hs.1 b a).mp ha
    obtain ⟨k1, k2⟩ := (hs.1 b k).mp hk
    exact hw a k (a2.trans k1) (k2.trans a1) h

/-- **P1 of the driver's table of shapes**: every entry of the table that `+rets-scc` at the SCCs of the bells `bs`
gives, on the table read off a state with `InvK`, from a table whose entries are true, is true of the products of
its function. -/
theorem drvRets_soundX {L : LongB M} (hK : QRet.InvK libT L) {j : JX M Regs} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {n : Nat} {bs : List Bell} {r rt : RTbl} (hs : RetsAllSound libT (Drv.get r))
    (h : drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) n bs r = some rt) :
    RetsAllSound libT (Drv.get rt) :=
  drvRets_sound (T := tabX0 sccFuelX L j sccs scc) hK.codeOKS.toCodeOK (QRet.inlAnnot_tabX0 hK sccFuelX j sccs scc)
    (fun b v hv => hs b v (by rw [← rget_eq_get]; exact hv)) h

/-- **The driver's table of shapes has an entry at every bell with code**, from a `rets.cache` with (RETS-GOOD). -/
theorem drvRets_hasX {lib : Lib} {L : LongB M} {j : JX M Regs} (hI : InvB lib L) (hcov : CallsCover L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} (hT : SccT L.code (sccX sccFuelX L sccs scc))
    {rets : M Bell Rets} (hg : RetsGoodX L j rets) {rt : RTbl}
    (h : drvRets (tabX0 sccFuelX L j sccs scc) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1)
      (tapKeys L.code) (Treap.tap rets) = some rt) {b : Bell} {m : Nomm} (hb : realOf L.code b = some m) :
    ∃ v, Drv.get rt b = some v := by
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccT_is hT
  have hg' := hg _ hT
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (tab0X L j) (sccOrd (tab0X L j) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  unfold ordX at h
  rw [e] at h
  unfold tab0X at h hg'
  exact (drvRets_has (kidRank_scan hI hcov hs _ _) (fun b hb => tapKeys_code.mp hb) hg' h
    (tapKeys_code.mpr ⟨m, hb⟩)).1

/-- **What a `RunAt` keeps and where its new straights are**: `compileAll_facts` of the run. -/
theorem RunAt.facts {lib : Lib} {L : LongB M} {j : JX M Regs} (hB : InvB lib L)
    {c0 c : Drv.Cache} {l : List (List Bell × List Bell)} (h : RunAt L j c0 l c) :
    (∀ a s, Drv.get c0.nary a = some s → Drv.get c.nary a = some s ∧ Drv.get c.sure a = Drv.get c0.sure a) ∧
    (SureDom c0 → SureDom c) ∧
    ∀ x, Drv.get c0.nary x = Option.none → (Drv.get c.nary x).isSome = true → ∃ so ∈ l, x ∈ so.1 := by
  obtain ⟨sccs, scc, fuel, log, rt, -, -, -, hls, hcv, hpart, hwh, -, hrun⟩ := h
  obtain ⟨hK, hD, hM⟩ := compileAll_facts (tabOK_tabX0 hB sccs scc) l ⟨c0.nary, c0.sure, rt⟩ [] c log
    (fun so hso => (hcv so hso).ord) hpart hwh hls hrun
  refine ⟨hK, hD, fun x hx hs => ?_⟩
  obtain ⟨so, hso, hxs, -⟩ := hM x hx hs
  exact ⟨so, hso, hxs⟩

/-- **The cache a compile arm writes back.**  `cf` keeps the straights of the cache before with their sure needs
(K), and has a new straight only at a bell of an SCC of the list (N); the cache before has (SURE-DOM).  Then the
cut of `cf` (`pruneC`, any list kept) written back over the cache before keeps every straight with its sure need,
and a straight of it is an old one or `cf`'s at a bell of an SCC of the list, with `cf`'s sure need. -/
theorem prune_glue {c : PokeM.Cache M TM (CRX M)} {cx cf : Drv.Cache} {l : List (List Bell × List Bell)}
    (enx : cx.nary = (cacheOf c).nary) (esx : cx.sure = (cacheOf c).sure)
    (hK : ∀ a s, Drv.get (cacheOf c).nary a = some s →
      Drv.get cf.nary a = some s ∧ Drv.get cf.sure a = Drv.get (cacheOf c).sure a)
    (hN : ∀ x, Drv.get (cacheOf c).nary x = Option.none → (Drv.get cf.nary x).isSome = true → ∃ so ∈ l, x ∈ so.1)
    (hd : SureDom (cacheOf c)) (keep : List Bell) :
    (∀ x s, Drv.get (cacheOf c).nary x = some s →
      Drv.get (Treap.tap (writeBack (pruneC cx cf keep).nary c.nary)) x = some s ∧
      Drv.get (Treap.tap (writeBack (pruneC cx cf keep).sure c.rest.sure)) x =
        Drv.get (cacheOf c).sure x) ∧
    ∀ x s, Drv.get (Treap.tap (writeBack (pruneC cx cf keep).nary c.nary)) x = some s →
      Drv.get (cacheOf c).nary x = some s ∨
      ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
        Drv.get (Treap.tap (writeBack (pruneC cx cf keep).sure c.rest.sure)) x = Drv.get cf.sure x) := by
  have ecx : pruneC cx cf keep = pruneC (cacheOf c) cf keep := by
    unfold pruneC
    rw [enx, esx]
  rw [ecx]
  have en : ∀ x, Drv.get (pruneC (cacheOf c) cf keep).nary x =
      if ((Drv.get (cacheOf c).nary x).isSome || decide (x ∈ keep)) = true then Drv.get cf.nary x else none :=
    fun x => by
      unfold pruneC
      exact get_filter_key (fun b => (Drv.get (cacheOf c).nary b).isSome || decide (b ∈ keep)) _ x
  have es : ∀ x, Drv.get (pruneC (cacheOf c) cf keep).sure x =
      if ((Drv.get (cacheOf c).sure x).isSome || decide (x ∈ keep)) = true then Drv.get cf.sure x else none :=
    fun x => by
      unfold pruneC
      exact get_filter_key (fun b => (Drv.get (cacheOf c).sure b).isSome || decide (b ∈ keep)) _ x
  have e0 : ∀ x, Drv.get (cacheOf c).nary x = Treap.get c.nary x := fun x => get_tap c.nary x
  have e1 : ∀ x, Drv.get (cacheOf c).sure x = Treap.get c.rest.sure x := fun x => get_tap c.rest.sure x
  refine ⟨fun x s hx => ?_, fun x s hx => ?_⟩
  · obtain ⟨k1, k2⟩ := hK x s hx
    refine ⟨?_, ?_⟩
    · rw [get_tap, get_writeBack, en, hx, k1]
      rfl
    · rw [get_tap, get_writeBack, es, k2, e1]
      split
      · exact Option.or_self
      · rfl
  · rw [get_tap, get_writeBack, en] at hx
    cases h0 : Drv.get (cacheOf c).nary x with
    | some s0 =>
      obtain ⟨k1, -⟩ := hK x s0 h0
      rw [h0, k1] at hx
      left
      simpa using hx
    | none =>
      have h0' : Treap.get c.nary x = Option.none := by rw [← e0, h0]
      rw [h0, h0'] at hx
      simp only [Option.isSome_none, Bool.false_or, decide_eq_true_eq, Option.or_none] at hx
      split at hx
      · rename_i hk
        refine Or.inr ⟨hN x h0 (by rw [hx]; rfl), hx, ?_⟩
        rw [get_tap, get_writeBack, es]
        have hsn : Treap.get c.rest.sure x = Option.none := by
          cases hs : Treap.get c.rest.sure x with
          | none => rfl
          | some v =>
            have := hd x (by rw [e1, hs]; rfl)
            rw [h0] at this
            cases this
        rw [hsn, ite_eq_left (by simp [hk]), Option.or_none]
      · cases hx

/-! ## The plans of the instance hold SCCs of bells with code -/

/-- (T-MEMBER) of the SCC of a bell with code, at the table of the instance. -/
theorem membersX {lib : Lib} {L : LongB M} {j : JX M Regs} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) {b : Bell} (hb : (Treap.get L.code b).isSome = true) :
    Members (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc b).2 := by
  have hT := sccX_sccT sccFuelX_ok hS hin hscc
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccT_is hT
  rw [tabX_eq (j := j) hinl hT]
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  rw [e]
  refine members_inl (scan_a10 hI) (fun b => sccIs_self hs b) (downU_scan hcov hs _ _)
    (inlOK_scan hI hcov hs _ _) ?_
  intro x hx
  have hx' : x ∈ sccX sccFuelX L sccs scc b := (sccOrd_mem _ _ b x).mp hx
  exact sccIs_code hs b (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hb)) x hx'

/-- An SCC of a plan of a bell with code is the SCC, with its two orders, of a bell with code. -/
theorem planX_code {lib : Lib} {L : LongB M} {j : JX M Regs} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) (n : Nat) {k : Bell} (hk : (Treap.get L.code k).isSome = true) :
    ∀ so ∈ plan (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) n k,
      ∃ b, (Treap.get L.code b).isSome = true ∧ so = ordX sccFuelX L j sccs scc b := fun so hso =>
  plan_mem (Q := fun k => (Treap.get L.code k).isSome = true)
    (fun b k hb hk => by
      obtain ⟨m, hm⟩ := asksOf_code (membersX hI hcov hin hS hscc hinl hb) hk
      exact realOf_some_iff.mp (by rw [show realOf L.code k = some m from hm]; rfl))
    n k hk so hso

/-- A straight of the cut of a cache is a straight of the cache. -/
theorem pruneC_get {c0 c : Drv.Cache} {keep : List Bell} {x : Bell} {s : Straight TM}
    (h : Drv.get (pruneC c0 c keep).nary x = some s) : Drv.get c.nary x = some s := by
  unfold pruneC at h
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))] at h
  split at h
  · exact h
  · cases h

/-! ## The two compile arms as runs -/

/-- **`+compile-scc` of the instance as a run.**  There is a run at the state, from the cache before, over a list
that holds the SCC handed; the straights handed back are the run's; the cache behind keeps every straight with its
sure need, and a straight of it is an old one or the run's at a bell of an SCC of the list, with the run's sure
need. -/
theorem sccArmX_run {lib : Lib} {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {b : Bell} {fC : UnaFuel M Regs} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b x ∧ CReach L.code x b)
    (hbc : (Treap.get L.code b).isSome = true) (hinl : InlInv L j c.rest.inl)
    (hn : NaryOK (Treap.tap c.nary)) (hw : WholeX L.code c.nary) (hc0 : Drv.CacheOK (cacheOf c))
    (hg : RetsGoodX L j c.rest.rets)
    (hd : SureDom (cacheOf c)) {h : H} {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hu : sccArmX sccFuelX fC scc L j h c = some u) :
    ∃ l cf, RunAt L j (cacheOf c) l cf ∧ (∀ x ∈ tapKeys scc, ∃ so ∈ l, x ∈ so.1) ∧
      (∀ x s, Treap.get u.1 x = some s → Drv.get cf.nary x = some s) ∧
      (∀ x s, Drv.get (cacheOf c).nary x = some s →
        Drv.get (cacheOf u.2).nary x = some s ∧ Drv.get (cacheOf u.2).sure x = Drv.get (cacheOf c).sure x) ∧
      ∀ x s, Drv.get (cacheOf u.2).nary x = some s → Drv.get (cacheOf c).nary x = some s ∨
        ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
          Drv.get (cacheOf u.2).sure x = Drv.get cf.sure x) := by
  have hbm : b ∈ tapKeys scc :=
    (mem_tapKeys scc b).mpr ((has_iff scc b).mp ((hscc b).mpr ⟨CReach.refl _, CReach.refl _⟩))
  cases hh : (tapKeys scc).head? with
  | none =>
    rw [List.head?_eq_none_iff.mp hh] at hbm
    cases hbm
  | some func =>
    have hfm : func ∈ tapKeys scc := List.mem_of_mem_head? hh
    obtain ⟨hf1, hf2⟩ := (hscc func).mp ((has_iff scc func).mpr ((mem_tapKeys scc func).mp hfm))
    have hscc' : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func := fun x => by
      rw [hscc x]
      exact ⟨fun h => ⟨hf2.trans h.1, h.2.trans hf1⟩, fun h => ⟨hf1.trans h.1, h.2.trans hf2⟩⟩
    have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc'
    have ef : sccX sccFuelX L c.sccs scc func = tapKeys scc := by simp [sccX, hfm]
    have hfc : (Treap.get L.code func).isSome = true := by
      have hx : func ∈ sccX sccFuelX L c.sccs scc b := (hs.1 b func).mpr ⟨hf1, hf2⟩
      obtain ⟨m, hm⟩ := sccIs_code hs b (Option.isSome_iff_exists.mp (realOf_some_iff.mpr hbc)) func hx
      exact realOf_some_iff.mp (by rw [hm]; rfl)
    obtain ⟨rt, w, rs, hrt, hw', -, rfl⟩ := (sccArmX_some hh).mp hu
    unfold sccRunX at hw'
    unfold demandScc at hw'
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hw'
    have e := congrArg (Option.map Prod.fst) hq
    rw [compileAllD_fst] at e
    have ec : cacheX sccFuelX L j scc c = ⟨(cacheOf c).nary, (cacheOf c).sure, rt⟩ := by
      unfold cacheX
      rw [hrt]
      rfl
    rw [ec] at e
    have hR : RunAt L j (cacheOf c) (plan (tabX sccFuelX L j c.sccs scc c.rest.inl)
        (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length func) q.1.1 :=
      runAt_of hI hcov hin hS hscc' hinl hn
        (fun a k h1 h2 h3 => isSome_tap (hw a k h1 h2 (tap_isSome h3))) hc0 hg rfl hrt
        (planX_code hI hcov hin hS hscc' hinl _ hfc)
        (planX_order hI hcov hin hS hscc' hinl func _) (log := q.1.2) e
    obtain ⟨hK, -, hN⟩ := hR.facts hI
    obtain ⟨g1, g2⟩ := prune_glue (cx := cacheX sccFuelX L j scc c) rfl rfl hK hN hd (wanted q.2 (tapKeys scc))
    refine ⟨_, _, hR, fun x hx => ⟨ordX sccFuelX L j c.sccs scc func, plan_last _ _ _ func, ?_⟩,
      fun x s hx => pruneC_get (readMembers_get hx), g1, g2⟩
    show x ∈ sccX sccFuelX L c.sccs scc func
    rw [ef]
    exact hx

/-- **`+compile-unary` of the instance as a run**: as `sccArmX_run`; the list is the plan in front of the compile
with the SCC of `func` behind it. -/
theorem unaryArmX_run {lib : Lib} {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {func : Bell} {fU : UnaFuel M Regs} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hfc : (Treap.get L.code func).isSome = true) (hinl : InlInv L j c.rest.inl)
    (hn : NaryOK (Treap.tap c.nary)) (hw : WholeX L.code c.nary) (hc0 : Drv.CacheOK (cacheOf c))
    (hg : RetsGoodX L j c.rest.rets)
    (hd : SureDom (cacheOf c)) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX fU func scc L j h c = some u) :
    ∃ l cf, RunAt L j (cacheOf c) l cf ∧
      (∀ x s, Drv.get (cacheOf c).nary x = some s →
        Drv.get (cacheOf u.2).nary x = some s ∧ Drv.get (cacheOf u.2).sure x = Drv.get (cacheOf c).sure x) ∧
      ∀ x s, Drv.get (cacheOf u.2).nary x = some s → Drv.get (cacheOf c).nary x = some s ∨
        ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
          Drv.get (cacheOf u.2).sure x = Drv.get cf.sure x) := by
  have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : sccX sccFuelX L c.sccs scc func = tapKeys scc := by simp [sccX, hfm]
  have eo : (tapKeys scc, (ordX sccFuelX L j c.sccs scc func).2) = ordX sccFuelX L j c.sccs scc func :=
    Prod.ext ef.symm rfl
  have hmf := membersX (j := j) hI hcov hin hS hscc hinl hfc
  obtain ⟨rt, w, rs, hrt, hw', -, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw'
  unfold demandRun at hw'
  obtain ⟨q, hq, hw'⟩ := Option.bind_eq_some_iff.mp hw'
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have e := congrArg (Option.map Prod.fst) hq
  rw [compileAllD_fst] at e
  have ec : cacheX sccFuelX L j scc c = ⟨(cacheOf c).nary, (cacheOf c).sure, rt⟩ := by
    unfold cacheX
    rw [hrt]
    rfl
  rw [ec] at e
  obtain ⟨log1, ev, hall, -, -⟩ := Drv.compileUnary_all (s := v.1) (c' := v.2.1) (log' := v.2.2) (c := q.1.1) (log := q.1.2) e hv
  rw [eo] at hall
  have hcands : ∀ x, x ∈ asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
      asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func) →
      (Treap.get L.code x).isSome = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨nm, hnm, hxi, -, -⟩ := asksU_mem hx
      obtain ⟨m, hm⟩ := (QRet.tabOK_tabX hI sccFuelX c.sccs scc c.rest.inl).closed func nm hnm x hxi
      exact realOf_some_iff.mp (by rw [show realOf L.code x = some m from hm]; rfl)
    · obtain ⟨m, hm⟩ := asksOf_code hmf hx
      exact realOf_some_iff.mp (by rw [show realOf L.code x = some m from hm]; rfl)
  have hR : RunAt L j (cacheOf c) (planU (tabX sccFuelX L j c.sccs scc c.rest.inl)
      (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length func ++ [ordX sccFuelX L j c.sccs scc func])
      v.2.1 := by
    refine runAt_of hI hcov hin hS hscc hinl hn
      (fun a k h1 h2 h3 => isSome_tap (hw a k h1 h2 (tap_isSome h3))) hc0 hg rfl hrt ?_ ?_ hall
    · intro so hso
      rcases List.mem_append.mp hso with hso | hso
      · unfold planU at hso
        obtain ⟨x, hx, hso⟩ := List.mem_flatMap.mp hso
        exact planX_code hI hcov hin hS hscc hinl _ (hcands x hx) so hso
      · exact ⟨func, hfc, List.mem_singleton.mp hso⟩
    · refine listOrder_append _ _ _ ?_ ?_
      · unfold planU
        exact listOrder_flatMap _ _ (fun k _ P => planX_order hI hcov hin hS hscc hinl k P) _
      · refine ⟨fun m hm nm hi k hk hh hsn => Or.inr ?_, trivial⟩
        refine ⟨ordX sccFuelX L j c.sccs scc k, ?_, sccIs_self hs k⟩
        unfold planU
        exact List.mem_flatMap.mpr ⟨k, List.mem_append_right _ (mem_asksOf hm hi hk hh hsn), plan_last _ _ _ k⟩
  obtain ⟨hK, -, hN⟩ := hR.facts hI
  obtain ⟨g1, g2⟩ := prune_glue (cx := cacheX sccFuelX L j scc c) rfl rfl hK hN hd (wanted q.2 (tapKeys scc ++
    askedU (tabX sccFuelX L j c.sccs scc c.rest.inl) (fU func scc L j c) (tapKeys scc)
      (ordX sccFuelX L j c.sccs scc func).2 func
      (asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
        asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func)) q.1.1))
  exact ⟨_, _, hR, g1, g2⟩

/-! ## The compile step of a poke -/

/-- **The compile step of a poke as a run.**  It leaves `long` and the jets state as they are; the cache keeps
every straight with its sure need; and the cache is the one before, or there is a run at the state, from the cache
before, and every straight behind is an old one or the run's at a bell of an SCC of the list, with the run's sure
need. -/
theorem stepRun {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXW (M := M) (H := H) lib st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M Regs) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    p.2.long = st.long ∧ p.2.jets = st.jets ∧
    (∀ x s, Drv.get (cacheOf st.cache).nary x = some s →
      Drv.get (cacheOf p.2.cache).nary x = some s ∧
      Drv.get (cacheOf p.2.cache).sure x = Drv.get (cacheOf st.cache).sure x) ∧
    (cacheOf p.2.cache = cacheOf st.cache ∨
      ∃ l cf, RunAt st.long st.jets (cacheOf st.cache) l cf ∧
        ∀ x s, Drv.get (cacheOf p.2.cache).nary x = some s → Drv.get (cacheOf st.cache).nary x = some s ∨
          ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
            Drv.get (cacheOf p.2.cache).sure x = Drv.get cf.sure x)) := by
  have hb := step_code hA hI.inv.inv h
  have hbs : (Treap.get st.long.code b).isSome = true := by
    obtain ⟨e, he⟩ := hb
    rw [he]; rfl
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv.inv
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hb hq'
  refine ⟨rfl, rfl, ?_⟩
  show (∀ x s, Drv.get (cacheOf st.cache).nary x = some s →
      Drv.get (cacheOf p0.2).nary x = some s ∧ Drv.get (cacheOf p0.2).sure x = Drv.get (cacheOf st.cache).sure x) ∧
    (cacheOf p0.2 = cacheOf st.cache ∨
      ∃ l cf, RunAt st.long st.jets (cacheOf st.cache) l cf ∧
        ∀ x s, Drv.get (cacheOf p0.2).nary x = some s → Drv.get (cacheOf st.cache).nary x = some s ∨
          ((∃ so ∈ l, x ∈ so.1) ∧ Drv.get cf.nary x = some s ∧
            Drv.get (cacheOf p0.2).sure x = Drv.get cf.sure x))
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact ⟨fun x s hx => ⟨hx, rfl⟩, Or.inl rfl⟩
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      obtain ⟨l, cf, hR, g1, g2⟩ := unaryArmX_run
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.scan.invB hJ.cover hJ.callsIn
        hS' hcls hbs hJ.inl hJ.nary hI.whole (cacheOK_of hI.inv) hJ.rets hI.dom hu
      exact ⟨g1, Or.inr ⟨l, cf, hR, g2⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact ⟨fun x s hx => ⟨hx, rfl⟩, Or.inl rfl⟩
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨l, cf, hR, -, -, g1, g2⟩ := sccArmX_run
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.scan.invB hJ.cover hJ.callsIn
        hS' hcls hbs hJ.inl hJ.nary hI.whole (cacheOK_of hI.inv) hJ.rets hI.dom hu
      exact ⟨g1, Or.inr ⟨l, cf, hR, g2⟩⟩

/-- **The straight of a compile step by arguments.**  It is `opt` of the cached straight, or (no straight cached)
`opt` of the straight that a run at the state, from the cache of the state, leaves at the bell, the bell in an SCC
of the list. -/
theorem stepNeed {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXW (M := M) (H := H) lib st) {b : Bell}
    {p : Straight TM × CSt M TM (JX M Regs) H (CRX M)} (h : compileStepF A opt st b false = some p) :
    (∃ s0, Treap.get st.cache.nary b = some s0 ∧ opt s0 = some p.1) ∨
    (Treap.get st.cache.nary b = Option.none ∧ ∃ l cf s0, RunAt st.long st.jets (cacheOf st.cache) l cf ∧
      (∃ so ∈ l, b ∈ so.1) ∧ Drv.get cf.nary b = some s0 ∧ opt s0 = some p.1) := by
  have hb := step_code hA hI.inv.inv h
  have hbs : (Treap.get st.long.code b).isSome = true := by
    obtain ⟨e, he⟩ := hb
    rw [he]; rfl
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', hs', h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv.inv
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hb hq'
  simp only [Bool.false_eq_true, ite_false] at hp0
  unfold compiledNary at hp0
  cases hg : Treap.get st.cache.nary b with
  | some s0 =>
    have hg' : Treap.get ({ st with cache := { st.cache with sccs := q.2 } } :
        CSt M TM (JX M Regs) H (CRX M)).cache.nary b = some s0 := hg
    rw [hg'] at hp0
    cases hp0
    exact Or.inl ⟨s0, rfl, hs'⟩
  | none =>
    have hg' : Treap.get ({ st with cache := { st.cache with sccs := q.2 } } :
        CSt M TM (JX M Regs) H (CRX M)).cache.nary b = Option.none := hg
    rw [hg'] at hp0
    obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
    obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
    cases e
    rw [hA.scc] at hu
    obtain ⟨l, cf, hR, hroot, hhand, -, -⟩ := sccArmX_run
      (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.scan.invB hJ.cover hJ.callsIn
      hS' hcls hbs hJ.inl hJ.nary hI.whole (cacheOK_of hI.inv) hJ.rets hI.dom hu
    have hbm : b ∈ tapKeys q.1 :=
      (mem_tapKeys q.1 b).mpr ((has_iff q.1 b).mp ((hcls b).mpr ⟨CReach.refl _, CReach.refl _⟩))
    exact Or.inr ⟨rfl, l, cf, s0, hR, hroot b hbm, hhand b s0 hs0, hs'⟩

/-! ## The glue at the instance -/

/-- **(NEED-RUN) at the instance**: the statement `NeedRun` of `NeedKeeps.lean`, no premise. -/
theorem needRunI (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    NeedRun (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) := by
  intro st a nd hI hn
  obtain ⟨b', c, new, st1, hd, hc⟩ := needOf_some hn
  simp only [pokeSF] at hd
  obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hd
  cases hp2
  rcases stepNeed (stepArms_I A0 env fold frozen) _ hI.w hp1 with ⟨s0, h0, ho⟩ | ⟨h0, l, cf, s0, hR, hm, hg, ho⟩
  · exact Or.inl ⟨s0, h0, (Opt.optArm_need ho).1.symm.trans hc⟩
  · exact Or.inr ⟨h0, l, cf, s0, hR, hm, hg, (Opt.optArm_need ho).1.symm.trans hc⟩

/-- **(POKE-RUN) at the instance**: the statement `PokeRun` of `NeedKeeps.lean`. -/
theorem pokeRunI (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool} :
    PokeRun (gul := gul) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) := by
  intro st o p st' hI ho hp
  rcases ho with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · simp only [pokeSF] at hp
    obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    obtain ⟨e1, e2, g1, g2⟩ := stepRun (stepArms_I A0 env fold frozen) _ hI.w hp1
    rw [e1, e2]
    exact ⟨⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, g1, g2⟩
  · simp only [pokeSF] at hp
    obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
    have hk' : scanArmX env (jetX XN) fold frozen (anaFuel env (regX XN)) bakeFuel XN s f st.long st.jets st.hot
        = some r := hk
    have hJ := hI.w.inv.inv.inv.inv
    have hG := scanArmX_grow hJ.scan.invB hJ.cover hJ.callsIn hk'
    obtain ⟨-, -, -, -, hold, -, -⟩ := scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hk'
    have hI1 : InvXW libT ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M Regs) H (CRX M)) :=
      ⟨⟨scanKeepsD _ hI.w.inv.inv hk, hI.w.inv.sure⟩,
        wholeX_scan hold hJ.callsIn hI.w.inv.inv.naryK hI.w.whole, hI.w.dom, hI.w.one⟩
    split at hp
    · cases hp
      exact ⟨hG, fun x s hx => ⟨hx, rfl⟩, Or.inl rfl⟩
    · obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
      cases hp2
      obtain ⟨e1, e2, g1, g2⟩ := stepRun (stepArms_I A0 env fold frozen) _ hI1 hp1
      rw [e1, e2]
      exact ⟨hG, g1, g2⟩

end Formalization.SkaModel.Total
