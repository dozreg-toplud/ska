import lemmas.Fin.FinDetTab
import lemmas.Fin.FinShapeStart
import lemmas.Total.GhostRun
import lemmas.Total.InlCache

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET), part (c), the driver: the table of trees at the tables that the driver leaves (track FIN, run seventeen)

`TreeTab` (`FinDetTree.lean`) is the one hypothesis about the compile that `needDet_of_trees` takes.
`FinDetTab.lean` has it at ONE final compile (`tree_of_done`).  This file lifts it to a run of the driver, to the
ghost table of the pokes, and to `TreeTab` itself:

1. **`compileAll_drv`**: the walk of the driver's log, BY EVENT: every `done` event `e` of a returned run has
   `e.top = []` and the totality track's statics `DrvAt T e.scc e.ml e.c e.b` (they were built inside
   `compileAll_rd`, `FinEnvRead.lean`, and not stated).
2. `TreeAt need PureB b nm nd`: one entry of the table of trees, for the nomm `nm` that `member` compiles for `b`
   and the need `nd` of its straight; `TreeAt.mono` (upwards in the needs and in the flags).
   **`treeAt_of_run_made`**: an entry that a run of the driver made has it, at the needs of the cache behind the
   run and the flags of the table (`FlagB T`).  On the pattern of `naryOK_of_run_made`.
3. `inl_of_walk`, **`inl_of_inlinedM`**, `inl_withInl`, `InlGraph T`: the graph `Inl T.code nb nm` of `+inlined`
   from the totality track's model `inlinedM` (`lemmas/Total/Inlined.lean`); `Inl.mono` (the code table grows).
4. `TreeEnt code need PureB b nd`: the entry as the ghost table of the pokes carries it (it does not name
   `Tab.inl`); **`TreeEnt.mono`** (the code table, the needs and the flags grow); `treeEnt_of_run_made`;
   **`treeEnt_ghost_step`**: the step of the ghost table over one run of the driver, on the pattern of the totality
   track's `naryOK_ghost_step` (`lemmas/Total/GhostRun.lean`), with its premise `NeedSame` and no other.
5. **`treeTab_of_ent`**: `TreeTab` of a table `G` of straights whose every entry has `TreeEnt`;
   **`needDet_of_ent`**, **`needDetT_of_ent`**: (NEED-DET) and its converse at such a table from `PureU` alone
   (beside `CodeOK`, `FolOK`, theorems at the states of the pokes).

Nothing of `lemmas/Total` is edited.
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

/-- **The statics of the final compiles of a log**: a `done` event is run with an empty `top` and under the
totality track's statics of a compile by arguments. -/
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
    (hmln : MlN ml) (hc0 : c.nary = c0.nary) (hl : LogDrv T log)
    (h : final T scc keep ml c log = some (fin, c', log')) : LogDrv T log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : LogDrv T log1 ∧ MlN ml1 ∧ c1.nary = c0.nary :=
    foldlM_inv_mem (finalOne T scc keep) (fun x : FinSt => LogDrv T x.2.2.2 ∧ MlN x.1 ∧ x.2.2.1.nary = c0.nary)
      scc (ml, [], c, log) _
      (fun s a s' ha hs hh =>
        have hst := finalOne_stat hs.2.1 hh
        ⟨finalOne_drv s a s' hs.1 ⟨order, c0, hmb, ho, hsame a ha, hs.2.1, hs.2.2⟩ hh, hst.1,
          hst.2.1.trans hs.2.2⟩)
      ⟨hl, hmln, hc0⟩ hf
  exact hh.1

theorem compileScc_drv {T : Tab} (ht : Total.TabOK T) {fuel : Nat} {scc order : List Bell} {c : Cache}
    {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hmb : Total.Members T order)
    (ho : Total.OrderOK T scc order c.nary) (hsame : ∀ b ∈ scc, b ∈ order) (hl : LogDrv T log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) : LogDrv T log' := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact hl
  · rw [if_neg hall] at h
    by_cases hal : alone T scc = true
    · rw [if_pos hal] at h
      exact final_drv hmb ho hsame (fun _ _ h => by cases h) rfl hl h
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have k1 : SwKeep c log m := foldlM_inv (mayOne T scc) (SwKeep c log)
        (fun s a s' hs hh => mayOne_keep s a s' hs hh) order _ m ⟨rfl, fun e he => Or.inl he⟩ hm
      have k2 : SwKeep c log x := sweepLoop_keep fuel _ ([], m.2.1, m.2.2) x ⟨k1.1, k1.2⟩ hx
      obtain ⟨hxn, hxc⟩ := sweeps_stat ht hmb ho hm hx
      refine final_drv hmb ho hsame hxn hxc (fun e he hk => ?_) hf
      rcases k2.2 e he with h1 | h1
      · exact hl e h1 hk
      · exact absurd hk h1

/-- **The walk of the driver's log, by event**: every final compile of a returned run of the driver is run with
an empty `top` and under the totality track's statics `DrvAt`. -/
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
      (compileScc_drv ht (hls.mem _ List.mem_cons_self) hls.order (hsame _ List.mem_cons_self) hl h1) h2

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

/-- **An entry that a run of the driver made has its tree**, at the needs of the cache behind the run and the
flags of the table.  The premises are the totality track's statics of the table, of the list and of the start
cache (those of `compileAll_tab_start`), the normal socks of the bells, and no hot jet. -/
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
    obtain ⟨htop, order, c1, hmb, hoo, hbo, hmln, hc1⟩ :=
      compileAll_drv htb l _ _ c log (fun so hso => (hcov so hso).mem) hls (fun _ h => by cases h) h e he hk
    have hst : StOK e.scc e.ml e.top e.c := hlok e he
    rw [htop] at hst
    have hm' : memberDone (envOf T e.scc e.ml [] e.c) (sndOf T.code) e.b nm e.keep (get e.c.sure e.b)
        (get e.ml e.b) NeedOrd.none = some out := by
      have h0 := hm
      unfold Ev.env at h0
      rw [htop] at h0
      exact h0
    obtain ⟨nm', hinl', -, hcal, hsd⟩ :=
      Total.sweepStatics htb hmb hoo hbo [] e.ml e.c (fun k n h => by cases h) hmln hc1
    rw [hinl] at hinl'
    cases hinl'
    obtain ⟨⟨m, hcode⟩, -⟩ := hmb e.b hbo
    obtain ⟨lb, htr, hcv⟩ := tree_of_done hT hkon hst (Total.shOK_of nm hcal hsd) (hn e.b m hcode)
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
        · rw [if_pos hbig]
          exact Inl.call (ihp p' hp) (ihq q' hq)
        · rw [if_neg hbig]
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

/-- **The step of the ghost table over one run of the driver, for the table of trees** (the totality track's
`naryOK_ghost_step`, `lemmas/Total/GhostRun.lean`, is the same step for `NaryOK`).  `Q` holds the start cache
(`hsub`) and has `TreeEnt` at its own needs (`hQ`); the run compiles again no bell at another need (`hsame`, the
totality track's `NeedSame`).  Then every entry of the joined table has `TreeEnt` at the needs of the joined
table.  The predicate `P` of the pure bells is any that the flags of the table imply (`hfp`): the flags
themselves, or a semantic one that goes up over the pokes (`PureS`, `FinPureStatic.lean`). -/
theorem treeEnt_ghost_step {T : Tab} (hI : InlGraph T) (hhot : ∀ a, T.hot a = Option.none) (hkon : KonT T)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev} (htb : Total.TabOK T)
    (hls : ListStat T l c0) (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : CacheOK c0) (h : compileAll T fuel l c0 [] = some (c, log)) {Q : Tbl (Straight TM)}
    {P : Bell → Prop} (hfp : ∀ a, FlagB T a → P a)
    (hsub : ∀ b s, get c0.nary b = some s → get Q b = some s)
    (hQ : ∀ b s, get Q b = some s → TreeEnt T.code (gneed (get Q)) P b s.need)
    (hsame : NeedSame c.nary (get Q)) :
    ∀ b s, gjoin c.nary Q b = some s → TreeEnt T.code (gneed (gjoin c.nary Q)) P b s.need := by
  have hkeep := compileAll_keep hhot htb l _ _ c log hls hcov hpart hw hc0 (fun _ h => by cases h)
    (fun _ h => by cases h) h
  intro b s hg
  unfold gjoin at hg
  cases hcb : get c.nary b with
  | none =>
    rw [hcb, Option.or] at hg
    exact (hQ b s hg).mono (fun _ _ hc => hc) (gneed_join hsame) (fun _ hp => hp)
  | some s1 =>
    rw [hcb, Option.or] at hg
    cases hg
    cases h0 : get c0.nary b with
    | some s0 =>
      have h1 := hkeep b s0 h0
      rw [hcb] at h1
      cases h1
      exact (hQ b s (hsub b s h0)).mono (fun _ _ hc => hc) (gneed_join hsame) (fun _ hp => hp)
    | none =>
      exact (treeEnt_of_run_made hI hhot hkon hn htb hls hcov hpart hw hc0 h hcb h0).mono (fun _ _ hc => hc)
        (tabNeed_join c Q) hfp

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

/-- **The converse half at the same table** (the statement of the backward track's `NeedDetT`, same fuel). -/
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
#print axioms compileAll_drv
#print axioms treeAt_of_run_made
#print axioms inl_of_inlinedM
#print axioms TreeEnt.mono
#print axioms treeEnt_of_run_made
#print axioms treeEnt_ghost_step
#print axioms treeTab_of_ent
#print axioms needDet_of_ent
#print axioms needDetT_of_ent
end Axioms
