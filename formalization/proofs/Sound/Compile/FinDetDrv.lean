import proofs.Sound.Compile.FinDetTab
import proofs.Sound.Compile.FinShapeStart
import proofs.Total.GhostRun
import proofs.Total.InlCache
import proofs.Sound.Compile.FinRetsKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET), part (c), the driver: the table of trees at the tables that the driver leaves

`TreeTab` (`FinDetTree.lean`) is the one hypothesis about the compile that `needDet_of_trees` takes.
`FinDetTab.lean` has it at ONE final compile (`tree_of_done`).  This file lifts it to a run of the driver, to the
ghost table of the pokes, and to `TreeTab` itself:

1. **`compileAll_drv`**: the walk of the driver's log, BY EVENT: every `done` event `e` of a returned run has `e.top =
   []` and the statics `DrvAt T e.scc e.ml e.c e.b` (they were built inside `compileAll_rd`, `FinEnvRead.lean`, and
   not stated).
2. `TreeAt need PureB b nm nd`: one entry of the table of trees, for the nomm `nm` that `member` compiles for `b`
   and the need `nd` of its straight; `TreeAt.mono` (upwards in the needs and in the flags).
   **`treeAt_of_run_made`**: an entry that a run of the driver made has it, at the needs of the cache behind the
   run and the flags of the table (`FlagB T`).
3. `inl_of_walk`, **`inl_of_inlinedM`**, `inl_withInl`, `InlGraph T`: the graph `Inl T.code nb nm` of `+inlined` from
   the model `inlinedM` (`proofs/Total/Inlined.lean`); `Inl.mono` (the code table grows).
4. `TreeEnt code need PureB b nd`: the entry as the ghost table of the pokes carries it (it does not name `Tab.inl`);
   **`TreeEnt.mono`** (the code table, the needs and the flags grow); `treeEnt_of_run_made`:
   an entry that a run of the driver made has it.  The step of the ghost table over a poke is `ghost_poke_run`
   (`proofs/Total/GhostKeepsI.lean`).
5. **`treeTab_of_ent`**: `TreeTab` of a table `G` of straights whose every entry has `TreeEnt`;
   **`needDet_of_ent`**, **`needDetT_of_ent`**: (NEED-DET) and its converse at such a table from `PureU` alone
   (beside `CodeOK`, `FolOK`, theorems at the states of the pokes).

Nothing of `proofs/Total` is edited.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Total

/-! ## 1. The walk of the log, by event -/

/-- **The statics of the final compiles of a log**: a `done` event is run with an empty `top` and under the statics of
a compile by arguments. -/
abbrev LogDrv (T : Tab) (log : List Ev) : Prop :=
  ∀ e ∈ log, e.kind = Kind.done → e.top = [] ∧ DrvAt T e.scc e.ml e.c e.b

theorem finalOne_drv {T : Tab} {scc : List Bell} {keep : Bool} (x : FinSt) (b : Bell) (x' : FinSt)
    (hx : LogDrv T x.2.2.2) (hd : DrvAt T scc x.1 x.2.2.1 b) (h : finalOne T scc keep x b = some x') :
    LogDrv T x'.2.2.2 := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  intro e he hk
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨rfl, hd⟩
  · exact hx e he hk

theorem final_drv {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} {order : List Bell} {c0 : Cache}
    (hmb : Total.Members T order) (ho : Total.OrderOK T scc order c0.nary) (hsame : ∀ b ∈ scc, b ∈ order)
    (hmln : MlN ml) (hc0 : c.nary = c0.nary) (hR : RetsCover T c order) (hl : LogDrv T log)
    (h : final T scc keep ml c log = some (fin, c', log')) : LogDrv T log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : LogDrv T log1 ∧ MlN ml1 ∧ c1.nary = c0.nary ∧ RetsCover T c1 order :=
    foldlM_inv_mem (finalOne T scc keep)
      (fun x : FinSt => LogDrv T x.2.2.2 ∧ MlN x.1 ∧ x.2.2.1.nary = c0.nary ∧ RetsCover T x.2.2.1 order)
      scc (ml, [], c, log) _
      (fun s a s' ha hs hh =>
        have hst := finalOne_stat hs.2.1 hh
        ⟨finalOne_drv s a s' hs.1 ⟨order, c0, hmb, ho, hsame a ha, hs.2.1, hs.2.2.1, hs.2.2.2⟩ hh, hst.1,
          hst.2.1.trans hs.2.2.1, hs.2.2.2.of_rets (finalOne_rets hh)⟩)
      ⟨hl, hmln, hc0, hR⟩ hf
  exact hh.1

theorem compileScc_drv {T : Tab} (ht : Total.TabOK T) {fuel : Nat} {scc order : List Bell} {c : Cache}
    {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hmb : Total.Members T order)
    (ho : Total.OrderOK T scc order c.nary) (hR : RetsCover T c order) (hsame : ∀ b ∈ scc, b ∈ order)
    (hl : LogDrv T log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) : LogDrv T log' := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact hl
  · rw [ite_eq_right hall] at h
    by_cases hal : alone T scc = true
    · rw [ite_eq_left hal] at h
      exact final_drv hmb ho hsame (fun _ _ h => by cases h) rfl hR hl h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have k1 : SwKeep c log m := foldlM_inv (mayOne T scc) (SwKeep c log)
        (fun s a s' hs hh => mayOne_keep s a s' hs hh) (order ++ order) _ m ⟨rfl, fun e he => Or.inl he⟩ hm
      have k2 : SwKeep c log x := sweepLoop_keep fuel _ ([], m.2.1, m.2.2) x ⟨k1.1, k1.2⟩ hx
      obtain ⟨hxn, hxc⟩ := sweeps_stat ht hmb ho hm hx
      refine final_drv hmb ho hsame hxn hxc (hR.of_rets (sweeps_rets hm hx)) (fun e he hk => ?_) hf
      rcases k2.2 e he with h1 | h1
      · exact hl e h1 hk
      · exact absurd hk h1

/-- **The walk of the driver's log, by event**: every final compile of a returned run of the driver is run with an
empty `top` and under the statics `DrvAt`. -/
theorem compileAll_drv {T : Tab} (ht : Total.TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (c' : Cache) (log' : List Ev),
      (∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2) → ListStat T l c → LogDrv T log →
      compileAll T fuel l c log = some (c', log') → LogDrv T log'
  | [], c, log, c', log', _, _, hl, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hl
  | (scc, order) :: l, c, log, c', log', hsame, hls, hl, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    exact compileAll_drv ht l c1 log1 c' log'
      (fun so hso => hsame so (List.mem_cons_of_mem _ hso)) (hls.tail ht h1)
      (compileScc_drv ht (hls.mem _ List.mem_cons_self) hls.order hls.cover (hsame _ List.mem_cons_self) hl h1) h2

/-! ## 1b. `rets.cache` at the events -/

/-- **`rets.cache` at the final compiles of a log**: every `done` event is run at a cache whose `rets` is `r`. -/
abbrev LogRets (r : Tbl Rets) (log : List Ev) : Prop :=
  ∀ e ∈ log, e.kind = Kind.done → e.c.rets = r

theorem finalOne_logRets {T : Tab} {scc : List Bell} {keep : Bool} {r : Tbl Rets} (x : FinSt) (b : Bell)
    (x' : FinSt) (hx : x.2.2.1.rets = r ∧ LogRets r x.2.2.2) (h : finalOne T scc keep x b = some x') :
    x'.2.2.1.rets = r ∧ LogRets r x'.2.2.2 := by
  refine ⟨(finalOne_rets h).trans hx.1, ?_⟩
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  intro e he hk
  rcases List.mem_cons.mp he with rfl | he
  · exact hx.1
  · exact hx.2 e he hk

theorem final_logRets {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} {r : Tbl Rets} (hc : c.rets = r) (hl : LogRets r log)
    (h : final T scc keep ml c log = some (fin, c', log')) : LogRets r log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact (foldlM_inv (finalOne T scc keep) (fun x : FinSt => x.2.2.1.rets = r ∧ LogRets r x.2.2.2)
    (fun s a s' hs hh => finalOne_logRets s a s' hs hh) scc (ml, [], c, log) _ ⟨hc, hl⟩ hf).2

theorem compileScc_logRets {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hl : LogRets c.rets log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) : LogRets c.rets log' := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact hl
  · rw [ite_eq_right hall] at h
    by_cases hal : alone T scc = true
    · rw [ite_eq_left hal] at h
      exact final_logRets rfl hl h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have k1 : SwKeep c log m := foldlM_inv (mayOne T scc) (SwKeep c log)
        (fun s a s' hs hh => mayOne_keep s a s' hs hh) _ _ m ⟨rfl, fun e he => Or.inl he⟩ hm
      have k2 : SwKeep c log x := sweepLoop_keep fuel _ ([], m.2.1, m.2.2) x ⟨k1.1, k1.2⟩ hx
      have e1 : m.2.1.rets = c.rets :=
        foldlM_keep (mayOne T scc) (fun y : SwSt => y.2.1.rets) (fun _ _ _ hs => mayOne_rets hs) _
          ([], c, log) m hm
      have e2 : x.2.1.rets = m.2.1.rets := sweepLoop_rets fuel _ ([], m.2.1, m.2.2) x hx
      refine final_logRets (e2.trans e1) (fun e he hk => ?_) hf
      rcases k2.2 e he with h1 | h1
      · exact hl e h1 hk
      · exact absurd hk h1

/-- **`rets.cache` at the events of a run of the driver**: every final compile of a returned run of the driver is
run at a cache whose `rets` is that of the cache in front of the run (the driver does not write `rets.cache`;
`+rets-scc` is run by the caller).  Next to `compileAll_drv`: the cache `c1` of `DrvAt` there has the `nary` of the
event's cache, this fact gives its `rets`. -/
theorem compileAll_logRets {T : Tab} {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (c' : Cache) (log' : List Ev),
      LogRets c.rets log → compileAll T fuel l c log = some (c', log') → LogRets c.rets log'
  | [], c, log, c', log', hl, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hl
  | (scc, order) :: l, c, log, c', log', hl, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    have e1 : c1.rets = c.rets := compileScc_rets h1
    rw [← e1]
    exact compileAll_logRets l c1 log1 c' log' (by rw [e1]; exact compileScc_logRets hl h1) h2

/-! ## 2. One entry of the table of trees -/

/-- **One entry of the table of trees**: the nomm `nm` that `member` compiles for the bell `b` has a tree of
`+run-shape` under `%done` whose root `laze` is covered by the need `nd` of the straight of `b`: two subjects that
fit the bell and agree at `nd` agree at the root `laze`. -/
def TreeAt (need : Bell → Option NeedOrd) (PureB : Bell → Prop) (b : Bell) (nm : Nomm) (nd : NeedOrd) : Prop :=
  ∃ lb : Laze LS, Tr need PureB nm GoalS.done lb ∧
    ∀ s s', SkaModel.Fits b.less s → SkaModel.Fits b.less s' → agO nd s s' → AgrL lb s s'

/-- **An entry of the table of trees goes up in the needs and in the flags.** -/
theorem TreeAt.mono {need need' : Bell → Option NeedOrd} {P P' : Bell → Prop} {b : Bell} {nm : Nomm}
    {nd : NeedOrd} (h : TreeAt need P b nm nd) (hn : ∀ a n, need a = some n → need' a = some n)
    (hp : ∀ a, P a → P' a) : TreeAt need' P' b nm nd :=
  let ⟨lb, ht, hc⟩ := h
  ⟨lb, ht.mono_calls (fun a _ n hnd => hn a n hnd) (fun a _ hpa => hp a hpa), hc⟩

/-- The bells that the table flags pure (`pure` of `code.long-ska` is `&`). -/
def FlagB (T : Tab) (b : Bell) : Prop := T.flag b = some true

/-- **`tree_of_done` at the shape of the member** (`mine.gen`): the driver compiles a member in the environment with
its entry of `rets.cache` (`Ev.env`); the tree of `+run-shape` and the cover of its root do not read the shape. -/
theorem tree_of_done_mine {T : Tab} (hT : HotOK T) (hkon : KonT T) {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache}
    {b : Bell} {nm : Nomm} {keep : Bool} {was : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM} {mi : Rets}
    (hst : StOK scc ml [] c) (hs : Total.ShOK (senvOf T scc ml [] c) nm) (hk : sockNorm b.less = true)
    (hml : ∀ p, get ml b = some p → SNormO p)
    (hm : memberDone ((envOf T scc ml [] c).withMine mi) (sndOf T.code) b nm hel fre keep was (get ml b) topB
      = some out) :
    ∃ lb : Laze LS, Tr (senvOf T scc ml [] c).need (PureE (senvOf T scc ml [] c)) nm GoalS.done lb ∧
      ∀ x y, SkaModel.Fits b.less x → SkaModel.Fits b.less y → agO out.str.need x y → AgrL lb x y := by
  obtain ⟨r, st, hr, hle⟩ := memberDone_le hml hm
  obtain ⟨rs, hrs, hw⟩ := simAt hT hst hs hr
  have hsh : rs.shape = r.needNew := shape_of_sum hrs hr hw
  have hno : SNormO rs.shape := sweepRes_norm hrs
  obtain ⟨htr, hcov⟩ := sweep_cover (env := (senvOf T scc ml [] c).withMine mi) hkon
    ((Total.shOK_withMine _ mi nm).2 hs) hk hrs
  refine ⟨rs.l, htr, fun x y hx hy h => hcov x y hx hy ?_⟩
  rw [hsh]
  exact leH_agO _ _ _ _ (hle (hsh ▸ hno)) h

/-- **An entry that a run of the driver made has its tree**, at the needs of the cache behind the run and the flags of
the table.  The premises are the statics of the table, of the list and of the start cache (those of
`compileAll_tab_start`), the normal socks of the bells, and no hot jet. -/
theorem treeAt_of_run_made {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (hkon : KonT T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev} (htb : Total.TabOK T)
    (hls : ListStat T l c0) (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : CacheOK c0) (h : compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm}
    {s : Straight TM} (hg : get c.nary b = some s) (hnew : get c0.nary b = Option.none)
    (hinl : T.inl b = some nm) : TreeAt (tabNeed c) (FlagB T) b nm s.need := by
  have hT : HotOK T :=
    ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩
  · rw [hnew] at ho
    cases ho
  · rw [hinl] at hnm'
    cases hnm'
    subst hb
    obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
    have htab : TabAt T (tabNeed c) e := compileAll_tab_start hhot htb hls hcov hpart hw hc0 h e he hk
    obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1, hR1⟩ :=
      compileAll_drv htb l _ _ c log (fun so hso => (hcov so hso).mem) hls (fun _ h => by cases h) h e he hk
    have hst : StOK e.scc e.ml e.top e.c := hlok e he
    rw [htop] at hst
    have hm' : memberDone ((envOf T e.scc e.ml [] e.c).withMine e.mine) (sndOf T.code) e.b nm (T.held e.b).1
        (T.held e.b).2 e.keep (get e.c.sure e.b) (get e.ml e.b) NeedOrd.none = some out := by
      have h0 := hm
      unfold Ev.env at h0
      rw [htop] at h0
      exact h0
    obtain ⟨nm', hinl', -, hcal, hsd⟩ :=
      Total.sweepStatics htb hmb hoo hbo [] e.ml e.c (fun k n h => by cases h) hmln hc1 (hR1.kids e.b hbo)
    rw [hinl] at hinl'
    cases hinl'
    obtain ⟨⟨m, hcode⟩, -⟩ := hmb e.b hbo
    obtain ⟨lb, htr, hcv⟩ := tree_of_done_mine hT hkon hst (Total.shOK_of nm hcal hsd) (hn e.b m hcode)
      (fun p hp => hmln e.b p hp) hm'
    refine ⟨lb, htr.mono_calls (fun a ha nd hnd => ?_) (fun a _ hpa => hpa), hcv⟩
    have hnd' : (e.env T).need a = some nd := by
      show needOf T e.scc e.ml e.top e.c a = some nd
      rw [htop]
      exact hnd
    by_cases hab : a = e.b
    · rw [hab] at ha hnd' ⊢
      obtain ⟨nd', h1, h2⟩ := htab.2 nm hinl ha
      rw [h1] at hnd'
      cases hnd'
      exact h2
    · exact htab.1 a nd hab hnd'

/-! ## 3. The graph of `+inlined` from its model -/

/-- The graph of `+inlined` on a code table that grows. -/
theorem Inl.mono {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    {nm nm' : Nomm} (h : Inl code nm nm') : Inl code' nm nm' := by
  induction h with
  | cons _ _ i1 i2 => exact Inl.cons i1 i2
  | n0 => exact Inl.n0
  | n1 => exact Inl.n1
  | two _ _ i1 i2 => exact Inl.two i1 i2
  | call _ _ i1 i2 => exact Inl.call i1 i2
  | inline _ hs hc _ i1 i2 => exact Inl.inline i1 hs (hext _ _ hc) i2
  | n3 _ i => exact Inl.n3 i
  | n4 _ i => exact Inl.n4 i
  | n5 _ _ i1 i2 => exact Inl.n5 i1 i2
  | n6 _ _ _ i1 i2 i3 => exact Inl.n6 i1 i2 i3
  | n7 _ _ i1 i2 => exact Inl.n7 i1 i2
  | n10 _ _ i1 i2 => exact Inl.n10 i1 i2
  | n11s _ i => exact Inl.n11s i
  | n11d _ _ i1 i2 => exact Inl.n11d i1 i2
  | n12 _ _ i1 i2 => exact Inl.n12 i1 i2
  | mean _ _ i1 i2 => exact Inl.mean i1 i2

/-- **The walk of `+inlined` is in the graph `Inl`**, when what the recursion hands back at a callee is. -/
theorem inl_of_walk {T : Tab} {S : Bell → List Bell × List Bell} {rec : Bell → Option Nomm}
    (hrec : ∀ c m, rec c = some m → ∃ nc, T.code c = some nc ∧ Inl T.code nc m) :
    ∀ (nm r : Nomm), inlWalk T S rec nm = some r → Inl T.code nm r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact Inl.cons (ihp a ha) (ihq d hd)
  | n0 a => intro r h; simp only [inlWalk, Option.some.injEq] at h; subst h; exact Inl.n0
  | n1 x => intro r h; simp only [inlWalk, Option.some.injEq] at h; subst h; exact Inl.n1
  | n2 p q info ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff] at h
    obtain ⟨p', hp, q', hq, h⟩ := h
    cases info with
    | none =>
      simp only [Option.some.injEq] at h
      subst h
      exact Inl.two (ihp p' hp) (ihq q' hq)
    | some ck =>
      obtain ⟨c, k⟩ := ck
      dsimp only at h
      split at h
      · rename_i ht
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨nc, hnc, hI⟩ := hrec c m hm
        by_cases hbig : inlineMax < nommSize m
        · rw [ite_eq_left hbig]
          exact Inl.call (ihp p' hp) (ihq q' hq)
        · rw [ite_eq_right hbig]
          have hsafe : safeFolFol q = true := by
            unfold inlTry at ht
            simp only [Bool.and_eq_true] at ht
            exact ht.1.2
          exact Inl.inline (ihp p' hp) hsafe hnc hI
      · simp only [Option.some.injEq] at h
        subst h
        exact Inl.call (ihp p' hp) (ihq q' hq)
  | n3 p ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact Inl.n3 (ih a ha)
  | n4 p ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact Inl.n4 (ih a ha)
  | n5 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact Inl.n5 (ihp a ha) (ihq d hd)
  | n6 p q r ihp ihq ihr =>
    intro r' h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    exact Inl.n6 (ihp a ha) (ihq d hd) (ihr e he)
  | n7 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact Inl.n7 (ihp a ha) (ihq d hd)
  | n10 ax v q ihv ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact Inl.n10 (ihv a ha) (ihq d hd)
  | n11s tag q body ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact Inl.n11s (ih a ha)
  | n11d tag h q body ihh ihq =>
    intro r h'
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
    obtain ⟨a, ha, d, hd, rfl⟩ := h'
    exact Inl.n11d (ihh a ha) (ihq d hd)
  | n12 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact Inl.n12 (ihp a ha) (ihq d hd)
  | mean p b q body key ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact Inl.mean (ihp a ha) (ihq d hd)

/-- **What the model of `+inlined` gives for a bell is in the graph `Inl` from the nomm of the code table**, at
every depth. -/
theorem inl_of_inlinedM (T : Tab) (S : Bell → List Bell × List Bell) :
    ∀ (n : Nat) (b : Bell) (nm : Nomm), inlinedM T S n b = some nm → ∃ nb, T.code b = some nb ∧ Inl T.code nb nm
  | 0, _, _, h => by cases h
  | n + 1, b, nm, h => by
    simp only [inlinedM, Option.bind_eq_some_iff] at h
    obtain ⟨nb, hnb, hw⟩ := h
    exact ⟨nb, hnb, inl_of_walk (fun c m hc => inl_of_inlinedM T S n c m hc) nb nm hw⟩

/-- The graph of `+inlined` at the table whose `inl` is the model. -/
theorem inl_withInl (T : Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) {b : Bell} {nm : Nomm}
    (h : (withInl T S rk).inl b = some nm) :
    ∃ nb, (withInl T S rk).code b = some nb ∧ Inl (withInl T S rk).code nb nm :=
  inl_of_inlinedM T S (rk b + 1) b nm h

/-- **(INLINE-GRAPH) of a table**: what `+inlined` answers for a bell is in the graph `Inl` from the nomm of the
code table. -/
def InlGraph (T : Tab) : Prop :=
  ∀ b nm, T.inl b = some nm → ∃ nb, T.code b = some nb ∧ Inl T.code nb nm

theorem inlGraph_withInl (T : Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) :
    InlGraph (withInl T S rk) := fun _ _ h => inl_withInl T S rk h

/-! ## 4. The entry of the ghost table, and its step over one run -/

/-- **One entry of the table of trees, as the ghost table of the pokes carries it**: the bell has code, and SOME
nomm in the graph of `+inlined` from it has `TreeAt`.  It does not name `Tab.inl`, so it does not move when a later
poke reads another `inl.cache`; it goes up in the code table, in the needs and in the flags (`TreeEnt.mono`). -/
def TreeEnt (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (PureB : Bell → Prop) (b : Bell)
    (nd : NeedOrd) : Prop :=
  ∃ nb nmI, code b = some nb ∧ Inl code nb nmI ∧ TreeAt need PureB b nmI nd

/-- **An entry of the ghost table stays one when the code table grows, the table gains needs and bells gain the
flag.** -/
theorem TreeEnt.mono {code code' : Bell → Option Nomm} {need need' : Bell → Option NeedOrd} {P P' : Bell → Prop}
    {b : Bell} {nd : NeedOrd} (h : TreeEnt code need P b nd)
    (hext : ∀ a nb, code a = some nb → code' a = some nb) (hn : ∀ a n, need a = some n → need' a = some n)
    (hp : ∀ a, P a → P' a) : TreeEnt code' need' P' b nd :=
  let ⟨nb, nmI, h1, h2, h3⟩ := h
  ⟨nb, nmI, hext b nb h1, h2.mono hext, h3.mono hn hp⟩

/-- **An entry that a run of the driver made is an entry of the table of trees**, at the needs of the cache
behind the run. -/
theorem treeEnt_of_run_made {T : Tab} (hI : InlGraph T) (hhot : ∀ a, T.hot a = Option.none) (hkon : KonT T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev} (htb : Total.TabOK T)
    (hls : ListStat T l c0) (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : CacheOK c0) (h : compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {s : Straight TM}
    (hg : get c.nary b = some s) (hnew : get c0.nary b = Option.none) :
    TreeEnt T.code (tabNeed c) (FlagB T) b s.need := by
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm, out, hnm, hm, hs⟩
  · rw [hnew] at ho
    cases ho
  · obtain ⟨nb, hnb, hI'⟩ := hI b nm hnm
    exact ⟨nb, nm, hnb, hI', treeAt_of_run_made hhot hkon hn htb hls hcov hpart hw hc0 h hg hnew hnm⟩

/-! ## 5. `TreeTab` and (NEED-DET) at a table of straights -/

/-- **`TreeTab` of a table of straights whose every entry is an entry of the table of trees.** -/
theorem treeTab_of_ent {code : Bell → Option Nomm} {PureB : Bell → Prop} {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt code (gneed G) PureB b s.need) : TreeTab LS code (gneed G) PureB := by
  intro b nb nd hnb hnd
  unfold gneed at hnd
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hnd
  obtain ⟨nb', nmI, hnb', hI, lb, htr, hcv⟩ := hG b s hs
  rw [hnb] at hnb'
  cases hnb'
  exact ⟨nmI, lb, hI, htr, hcv⟩

/-- **(NEED-DET) at a table of straights whose every entry is an entry of the table of trees**, from (PURE-U)
alone (beside `CodeOK` and (FOL), theorems at the states of the pokes). -/
theorem needDet_of_ent {code : Bell → Option Nomm} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code)
    {PureB : Bell → Prop} (hpu : PureU (gul := gul) code PureB) {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt code (gneed G) PureB b s.need) : NeedDet (gul := gul) code (gneed G) :=
  needDet_of_trees hc hfol hpu (treeTab_of_ent hG)

/-- **The converse half at the same table** (the statement of `NeedDetT`, same fuel). -/
theorem needDetT_of_ent {code : Bell → Option Nomm} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code)
    {PureB : Bell → Prop} (hpu : PureU (gul := gul) code PureB) {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt code (gneed G) PureB b s.need) :
    ∀ b nm nd x y t m, code b = some nm → gneed G b = some nd → SkaModel.Fits b.less x →
      Reb nd b.less x y → (nommF libT gul code m t y nm).isSome = true →
      ∃ m', (nommF libT gul code m' t x nm).isSome = true :=
  needDetT_of_trees hc hfol hpu (treeTab_of_ent hG)

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms
