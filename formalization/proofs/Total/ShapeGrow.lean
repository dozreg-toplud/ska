import proofs.Total.RetsShapeSt
import proofs.Total.PokeGlue
import proofs.Sound.Compile.FinCoreInv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The table of shapes of a state only grows over a `%dire` and a `%full` poke

`shapeSt st` (`RetsShapeSt.lean`) is what `+rets-scc` gives a bell on the tables of `st`, from `rets.cache` of `st`.
A `%dire` or a `%full` poke adds functions to the code table and replaces none (`+ska-poke` puts into `new-code` only
the bells that `code.long-ska` does not have), and a callee of a function with code has code.  So a function that
had a shape has the same shape behind the poke.  `rets.cache` may change too: a good table (`RetsGoodX`) has one
possible entry at each bell, so the shape does not depend on which good table it is computed from.

* `tabRk`: the table read off the scan with `+inlined` at the rank `rkOf`; `tabSt_rk`: `tabSt` is this table;
* `kidRank_rk`, `inl_rk`, `rets_rk`: `KidRank`, "`+inlined` returns" and (RETS-GOOD) on it;
* `shapeAt_inl`: a bell with a shape has a nomm of `+inlined`; `shapeSt_code`: it has code;
* `retsTabs_scan`: the tables of two states agree at the bells with code of the first, where its code is kept;
* **`shapeSt_grow`**, **`drvRetsLe_shapeSt`**: the growth, and (GK-TAB), from the invariant `InvX` at both states;
* **`shapeSt_poke`**, **`drvRetsLe_poke`**: both at a `%dire` or a `%full` poke of the instance, under `InvM`.
-/

namespace Formalization.SkaModel.Total

variable {gul : Nock.Noun}

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.QRet (StX)

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-! ## The table of a state at the rank `rkOf` -/

/-- The table read off the scan, with the model of `+inlined` at the rank `rkOf`. -/
noncomputable def tabRk (L : LongB M) (j : JX M Regs) (sc : Bell → List Bell) : Drv.Tab :=
  withInl (tab0X L j) (sccOrd (tab0X L j) sc) (rkOf L.code)

/-- The shape of a bell on that table, from a table `r` of `rets.cache`. -/
noncomputable def shapeRk (L : LongB M) (j : JX M Regs) (sc : Bell → List Bell) (r : RTbl) : RetsOf :=
  shapeAt (tabRk L j sc).inl (fun b => ((tabRk L j sc).hot b).isSome) (retsKids (tabRk L j sc))
    (fun b => (sccOrd (tab0X L j) sc b).1) ((Treap.tap L.code).length + 1) r

section

variable {lib : Lib} {L : LongB M} {j : JX M Regs} {sc : Bell → List Bell}

theorem kidRank_rk (hB : InvB lib L) (hcov : CallsCover L.code) (hs : SccIs L.code sc) :
    KidRank (fun b => ∃ m, realOf L.code b = some m) (retsKids (tabRk L j sc))
      (fun b => (sccOrd (tab0X L j) sc b).1) (rkOf L.code) :=
  kidRank_scan hB hcov hs _ _

theorem inl_rk (hB : InvB lib L) (hcov : CallsCover L.code) (hs : SccIs L.code sc) :
    ∀ m, (∃ mm, realOf L.code m = some mm) → ∃ nm, (tabRk L j sc).inl m = some nm ∧ Bake.NoEdit0 nm :=
  inl_noAx0_scan hB hcov hs _ _

/-- A bell with a shape has a nomm of `+inlined`: `+rets-scc` reads the nomm of every member, or finds the entry. -/
theorem shapeAt_inl {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids S : Bell → List Bell} {D : Bell → Prop}
    {fuel : Nat} {r : RTbl} (hg : RetsGood inl hot D kids S r) {b : Bell} (hself : b ∈ S b) {v : Rets}
    (h : shapeAt inl hot kids S fuel r b = some v) : D b ∨ (inl b).isSome = true := by
  obtain ⟨r', hr, -⟩ := shapeAt_some.mp h
  cases fuel with
  | zero => rw [retsScc] at hr; cases hr
  | succ fuel =>
    rw [retsScc] at hr
    split at hr
    · rename_i ha
      exact Or.inl (hg.dom b (List.all_eq_true.mp ha b hself))
    · obtain ⟨r1, h1, -⟩ := Option.bind_eq_some_iff.mp hr
      right
      have key : ∀ (f : RTbl → Bell → Option RTbl) (l : List Bell) (x y : RTbl), l.foldlM f x = some y →
          ∀ m ∈ l, ∃ x' y', f x' m = some y' := by
        intro f l
        induction l with
        | nil => intro _ _ _ m hm; cases hm
        | cons a l ih =>
          intro x y hxy m hm
          rw [List.foldlM_cons] at hxy
          obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp hxy
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨x, z, hz⟩
          · exact ih z y hy m hm
      obtain ⟨x', y', hx⟩ := key _ _ _ _ h1 b hself
      obtain ⟨nm, hnm, -⟩ := Option.bind_eq_some_iff.mp hx
      rw [hnm]
      rfl

/-- **A bell with a shape has code.** -/
theorem shapeRk_code (hs : SccIs L.code sc) {r : RTbl}
    (hg : RetsGood (tabRk L j sc).inl (fun b => ((tabRk L j sc).hot b).isSome)
      (fun b => ∃ m, realOf L.code b = some m) (retsKids (tabRk L j sc)) (fun b => (sccOrd (tab0X L j) sc b).1) r)
    {b : Bell} {v : Rets} (h : shapeRk L j sc r b = some v) : ∃ m, realOf L.code b = some m := by
  rcases shapeAt_inl hg (sccIs_self hs b) h with h | h
  · exact h
  · obtain ⟨e, he⟩ := inlinedM_code (L := L) (j := j) h
    exact ⟨e.nomm, by unfold realOf; rw [he]; rfl⟩

end

/-- **The table of a state is the table at the rank `rkOf`**, under the invariant of the state. -/
theorem tabSt_rk {lib : Lib} {st : StX M H} (hI : InvX lib st) :
    tabSt st = tabRk st.long st.jets (sccRead sccFuelX st.long st.cache.sccs) :=
  withInl_const hI.scan.invB hI.cover (sccT_is (sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn)) _ _ (Nat.le_refl _)

/-- The table of shapes of a state on the table at the rank. -/
theorem shapeSt_rk {lib : Lib} {st : StX M H} (hI : InvX lib st) :
    shapeSt st = shapeRk st.long st.jets (sccRead sccFuelX st.long st.cache.sccs) (Treap.tap st.cache.rest.rets) := by
  unfold shapeSt
  rw [tabSt_rk hI]
  rfl

/-- **A bell with a shape at a state has code there.** -/
theorem shapeSt_code {lib : Lib} {st : StX M H} (hI : InvX lib st) {b : Bell} {v : Rets}
    (h : shapeSt st b = some v) : ∃ m, realOf st.long.code b = some m := by
  have hT := sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn
  rw [shapeSt_rk hI] at h
  exact shapeRk_code (sccT_is hT) (hI.rets _ hT) h

/-! ## Two states, the code of the first kept in the second -/

/-- **The tables of `+rets-scc` at two states agree at the bells with code of the first**, where the second keeps the
code of the first: the nomm of `+inlined`, the driver flag, the callees and the SCC.  (The proof is the one inside
`retsGoodX_scan`, `RetsInst.lean`.) -/
theorem retsTabs_scan {lib : Lib} {L L' : LongB M} {j j' : JX M Regs} (hB : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hB' : InvB lib L') (hcov' : CallsCover L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    {sc sc' : Bell → List Bell} (hsc : SccT L.code sc) (hsc' : SccT L'.code sc') :
    RetsTabs (fun b => ∃ m, realOf L.code b = some m) (tabRk L j sc).inl (tabRk L' j' sc').inl
      (fun b => ((tabRk L j sc).hot b).isSome) (fun b => ((tabRk L' j' sc').hot b).isSome)
      (retsKids (tabRk L j sc)) (retsKids (tabRk L' j' sc'))
      (fun b => (sccOrd (tab0X L j) sc b).1) (fun b => (sccOrd (tab0X L' j') sc' b).1) := by
  have hs : SccIs L.code sc := sccT_is hsc
  have hs' : SccIs L'.code sc' := sccT_is hsc'
  have hD : ∀ b, (∃ m, realOf L.code b = some m) → (Treap.get L.code b).isSome = true := fun b hb => by
    obtain ⟨e, he⟩ := (mem_tapKeys L.code b).mp (tapKeys_code.mpr hb)
    rw [he]
    rfl
  have hcode : ∀ b, (Treap.get L.code b).isSome = true → realOf L'.code b = realOf L.code b := fun b hb => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hb
    unfold realOf
    rw [he, hold b e he]
  have hK := inlinedM_congr (T := tab0X L j) (T' := tab0X L' j') (S := sccOrd (tab0X L j) sc)
    (S' := sccOrd (tab0X L' j') sc') (fun x => (Treap.get L.code x).isSome = true)
    (fun x m hx hm c hc => by
      obtain ⟨m', hm'⟩ := scan_closed hB x m hm c (infoB_sub_callB m c hc)
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm'
      rw [he]; rfl)
    (fun x hx => hcode x hx)
    (fun c hc => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hc
      have h1 := sccT_old hin hold hsc hsc' hc
      simp [inlCand, tab0X, scanTab, sccOrd, he, hold c e he, h1])
    (max (Treap.tap L.code).length (Treap.tap L'.code).length + 1)
  have e1 := fun b => congrFun (congrArg Drv.Tab.inl (withInl_const hB hcov hs (flagX L)
    (fun b => Treap.get j.cole b) (held := fun b => Treap.gut j.held b (Cape.no, Cape.no))
    (Nat.le_max_left (Treap.tap L.code).length (Treap.tap L'.code).length))) b
  have e2 := fun b => congrFun (congrArg Drv.Tab.inl (withInl_const hB' hcov' hs' (flagX L')
    (fun b => Treap.get j'.cole b) (held := fun b => Treap.gut j'.held b (Cape.no, Cape.no))
    (Nat.le_max_right (Treap.tap L.code).length (Treap.tap L'.code).length))) b
  have hinl : ∀ b, (∃ m, realOf L.code b = some m) → (tabRk L' j' sc').inl b = (tabRk L j sc).inl b :=
    fun b hb => (e2 b).symm.trans ((hK b (hD b hb)).trans (e1 b))
  refine ⟨hinl, fun _ _ => rfl, fun b hb => ?_, fun b hb => sccT_old hin hold hsc hsc' (hD b hb)⟩
  show ((tabRk L' j' sc').inl b).elim [] nommCallees ++ (realOf L'.code b).elim [] nommCallees =
    ((tabRk L j sc).inl b).elim [] nommCallees ++ (realOf L.code b).elim [] nommCallees
  rw [hinl b hb, hcode b (hD b hb)]

theorem realOf_old {L L' : LongB M} (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (b : Bell) (h : ∃ m, realOf L.code b = some m) : ∃ m, realOf L'.code b = some m := by
  obtain ⟨m, hm⟩ := h
  unfold realOf at hm ⊢
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨e.nomm, by rw [hold b e he]; rfl⟩

/-- **The table of shapes of a state is included in that of a state that keeps its code**, both with the invariant. -/
theorem shapeSt_grow {lib : Lib} {st st' : StX M H} (hI : InvX lib st) (hI' : InvX lib st')
    (hold : ∀ b e, Treap.get st.long.code b = some e → Treap.get st'.long.code b = some e) :
    RetsOf.le (shapeSt st) (shapeSt st') := by
  intro b v hv
  have hT := sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn
  have hT' := sccRead_sccT sccFuelX_ok hI'.sccs hI'.callsIn
  have hb := shapeSt_code hI hv
  rw [shapeSt_rk hI] at hv
  rw [shapeSt_rk hI']
  exact shapeAt_step (kidRank_rk hI.scan.invB hI.cover (sccT_is hT))
    (retsTabs_scan hI.scan.invB hI.cover hI.callsIn hI'.scan.invB hI'.cover hold hT hT') (realOf_old hold)
    (kidRank_rk hI'.scan.invB hI'.cover (sccT_is hT')) (fun _ _ hm _ hc => retsKids_inl hm hc)
    (inl_rk hI'.scan.invB hI'.cover (sccT_is hT')) (hI.rets _ hT) (hI'.rets _ hT') hb hv
    (Nat.lt_succ_of_le (rkOf_le _ b))

/-- **(GK-TAB)**: the shapes that a run at the state behind reads, started from `rets.cache` of the state before, are
shapes of the state behind. -/
theorem drvRetsLe_shapeSt {lib : Lib} {st st' : StX M H} (hI : InvX lib st) (hI' : InvX lib st')
    (hold : ∀ b e, Treap.get st.long.code b = some e → Treap.get st'.long.code b = some e) :
    DrvRetsLe st'.long st'.jets (cacheOf st.cache).rets (shapeSt st') := by
  intro sccs scc rt hX hrt a v hv
  have hT := sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn
  have hT' := sccRead_sccT sccFuelX_ok hI'.sccs hI'.callsIn
  have hs' := sccT_is hT'
  have hK' := kidRank_rk (j := st'.jets) hI'.scan.invB hI'.cover hs'
  have hinl' := inl_rk (j := st'.jets) hI'.scan.invB hI'.cover hs'
  have hg : RetsGoodX st'.long st'.jets st.cache.rest.rets :=
    retsGoodX_scan hI.scan.invB hI.cover hI.callsIn hI'.scan.invB hI'.cover hold hT hI.rets
  have hrt' : drvRets (tabRk st'.long st'.jets (sccRead sccFuelX st'.long st'.cache.sccs))
      (sccOrd (tab0X st'.long st'.jets) (sccRead sccFuelX st'.long st'.cache.sccs))
      ((Treap.tap st'.long.code).length + 1) (tapKeys st'.long.code) (Treap.tap st.cache.rest.rets) = some rt := by
    rw [← tabSt_rk hI']
    unfold tabX0 ordX at hrt
    rw [sccT_unique hX hT'] at hrt
    exact hrt
  have hsh := drvRets_le_shapeAt hK' hinl' (fun b hb => tapKeys_code.mp hb) (hg _ hT') hrt' hv
    (Nat.lt_succ_of_le (rkOf_le _ a))
  have ha := shapeRk_code hs' (hg _ hT') hsh
  rw [shapeSt_rk hI']
  exact shapeAt_grow hK' (fun _ _ hm _ hc => retsKids_inl hm hc) hinl' (hg _ hT') (hI'.rets _ hT') ha hsh
    (Nat.lt_succ_of_le (rkOf_le _ a))

/-! ## At the pokes of the instance

The invariant is `InvM` at the section's library.  A consumer with the joint invariant `InvJ` (`BwdInvJ.lean`) has it
by `InvJ.at`, at any gate. -/

/-- What both theorems take of a `%dire` or a `%full` poke: the invariant at both states, and the old code kept. -/
theorem poke_invX (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st st' : StX M H} {o : Ovum} {p : Prod TM} (hI : QRet.InvM (gul := gul) libT st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    InvX libT st ∧ InvX libT st' ∧
      ∀ b e, Treap.get st.long.code b = some e → Treap.get st'.long.code b = some e := by
  have hP := QRet.pokeKeepsM (gul := gul) A0 (env := env) (fold := fold) (frozen := frozen) hsoft hW hWN hF
    (optArm passesH)
  have hG := (pokeRunI A0 st o p st' hI ho hp).1.code
  have hI' : QRet.InvM (gul := gul) libT st' := by
    rcases ho with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
    · exact hP.dire st b m p st' hI hp
    · exact hP.full st s f p st' hI hp
  exact ⟨hI.n.inv.inv.inv, hI'.n.inv.inv.inv, hG⟩

/-- **The table of shapes only grows over a `%dire` and a `%full` poke** (`direT`, `fullT` of `PokeSteps`). -/
theorem shapeSt_poke (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st st' : StX M H} {o : Ovum} {p : Prod TM} (hI : QRet.InvM (gul := gul) libT st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    RetsOf.le (shapeSt st) (shapeSt st') :=
  let ⟨h, h', hold⟩ := poke_invX A0 hsoft hW hWN hF hI ho hp
  shapeSt_grow h h' hold

/-- **(GK-TAB) over a `%dire` and a `%full` poke**: the premise `hTab` of `ghostKeepsLT` (`BwdGhostL.lean`). -/
theorem drvRetsLe_poke (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st st' : StX M H} {o : Ovum} {p : Prod TM} (hI : QRet.InvM (gul := gul) libT st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    DrvRetsLe st'.long st'.jets (cacheOf st.cache).rets (shapeSt st') :=
  let ⟨h, h', hold⟩ := poke_invX A0 hsoft hW hWN hF hI ho hp
  drvRetsLe_shapeSt h h' hold

end Formalization.SkaModel.Total
