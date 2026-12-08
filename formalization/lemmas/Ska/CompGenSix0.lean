import lemmas.Ska.CompGenClassT
import lemmas.Ska.CompGenSixD
import lemmas.Ska.CompSixNxRun
import lemmas.Ska.CompTagX

/-!
# `[6 c a b]` under `%next` at an entry-free goal, in `NextGC0`

README Gaps 12.39, item 12 (g).  At a goal with no entry a `%6` is phase S
(`runLC_six_nextE`): `+fork-sure` splits the goal's sure need into `u0`,
`u1` with the fork blocks `o0`, `o1` and the join, the branches run under
`%next (ofSure u1) o1` and `%next (ofSure u0) o0` (goals with no entry, so
`NextGC0` of the branches applies), `+sect` threads nothing (the branches'
tag clause), the test (call-free, a `%6` of `%6`s: `PickFrag`) runs under
`%pick yes nuh` and `+copy` puts the plain fork `[[yes x0] [nuh x1]]` in front
of the test's result (`+past-fork` of a pure test is the identity; track B29: of a hinted test
it wraps each side at its own label, `WrapL`, and `closed0_n6_ent` takes both).

* `genFrag_frag`, `genFrag_sixCount`, `genFrag_noSix`, `TagCS.mono`, `premG_ofSure`.
* `sixBrG_fwd`, `sixBrG_bwd`: a lazy block of the fork, with a branch in
  `RunOKGen` under `%next (ofSure u) ob`, goes on through the fork block and
  the join to the goal (`sixBlkN_fwd`, `sixBlkN_bwd` of `CompSixNxRun.lean`
  are the same text for the old relation `RunOKGB`, which asks the
  agreement at one trace: the new `sem` asks it at every trace, so the old
  lemmas cannot be reused).
* `kernGate_bunt`, `kern_specBunt` (`+kern` on a need whose sure part asks
  nothing walks the entries only), `WalkOKL.growU`, `kern_tagCS`, `copy_blk`,
  `bind_eq_of`, `sixNextSimpleC_tail` (the end of the run, the fork small or
  big).
* **`runOKGen_shut`**: a run whose fork is too big, behind
  `+lazy-shut` (`+kern` fills the fork's lazy blocks from one register `r`
  through proxies) and `+copy` (adds `r` to the test's sure part), is in
  `RunOKGen` with the test's entries: its own `sem` is taken with the input need `[ned r]` for `[s0 s]`,
  the kern's ops filling each lazy block from `r` (`kernFillL`).
* `TagSG`, `frag_of_pure_noSix`, `tagCS_leaf`: a call-free nomm without `%6` at a sure goal sets only tags
  and `cond` keys with its region as a suffix, and its result's entries'
  blocks have such tags (the tag clause of `DoneGS` at a leaf).
* **`closed0_n6_ent`**: `%6` at an entry-free goal is in `NextGC0`, with the
  test of `Frag0` in `DoneGS … true` (its result's entries kept, their tags
  from `DoneGS`'s tag clause) and the
  branches in `NextGC0`: when the fork is small the result is `+copy` of the
  test with the fork, when it is big `runOKGen_shut` of that same run.
  `closed0_n6 : Closed0N6` and the contract on `Frag0`
  (`contract_frag0_of6`) are in `CompGenFour0.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Small pieces -/

theorem genFrag_frag {f : Noun} {nm : Nomm} (h : GenFrag f nm) : ∀ goal : CGoal S, Frag nm goal := by
  induction h with
  | n0 _ => intro goal; simp only [Frag]
  | n1 _ => intro goal; simp only [Frag]
  | n3 _ ih => intro goal; cases goal <;> simp only [Frag] <;> exact fun _ _ => ih _
  | n4 _ ih => intro goal; cases goal <;> simp only [Frag] <;> exact fun _ _ => ih _
  | n5 _ _ ihp ihq => intro goal; exact ⟨fun _ _ => ihp _, fun _ _ => ihq _⟩
  | cons _ _ ihp ihq => intro goal; exact ⟨fun _ _ => ihp _, fun _ _ => ihq _⟩
  | n7 _ _ ihp ihq => intro goal; exact ⟨ihq goal, fun _ _ => ihp _⟩

theorem genFrag_sixCount {f : Noun} {nm : Nomm} (h : GenFrag f nm) : sixCount nm = 0 := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | n3 _ ih => simp only [sixCount, ih]
  | n4 _ ih => simp only [sixCount, ih]
  | n5 _ _ ihp ihq => simp only [sixCount, ihp, ihq]
  | cons _ _ ihp ihq => simp only [sixCount, ihp, ihq]
  | n7 _ _ ihp ihq => simp only [sixCount, ihp, ihq]

theorem TagCS.mono {R R' : List Nat} (hR : ∀ t, Sfx R' t → Sfx R t) {g0 g1 : Gen Map} (h : TagCS R' g0 g1) :
    TagCS R g0 g1 :=
  ⟨TagStep.mono hR h.tags, CondTag.mono hR h.cond, h.drop⟩

theorem TagOK.mono {R R' : List Nat} (hR : ∀ t, Sfx R' t → Sfx R t) {g : Gen Map} {o : Nat} (h : TagOK R' g o) :
    TagOK R g o := fun t e => hR t (h t e)

/-- **A sure goal is in `PremG`** from the state's fields. -/
theorem premG_ofSure {u : Sure S} {o : Nat} {g : Gen Map} (b0 : 1 ≤ g.bo) (ho : 1 ≤ o) (ho' : o < g.bo)
    (du : Distinct u.ned) (hr : ∀ r, NMem u.ned r → r < g.re ∧ HoonMap.get g.cond r = Option.none)
    (hcl : Clean u.ned) (d : g.drop = false) (hu : UpBelow g) (hc : Clear g) (hcb : CondBelow g) :
    PremG (Map := Map) (ofSure u) (jmp0 o) g := by
  have e0 : entries (ofSure u : Lazy S) = [] := entries_ofSure u
  have nE : ∀ e, e ∉ entries (ofSure u : Lazy S) := fun e he => by rw [e0] at he; cases he
  exact { goal := ⟨b0, ⟨ho, ho'⟩, fun e he => absurd he (nE e), fun e he => absurd he (nE e),
            (by unfold LabDisj; rw [e0]; exact List.Pairwise.nil), du, fun r h => (hr r h).1⟩
          nc := fun r h => (hr r h).2
          ec := fun e he => absurd he (nE e)
          lu := Raw.labUniq_ofSure _
          cl := hcl
          ecl := fun e he => absurd he (nE e)
          sa := fun e he => absurd he (nE e)
          ta := rfl
          bo := b0
          drop := d
          up := hu
          clr := hc
          cb := hcb }

/-! ## A lazy block of the fork, the branch in `RunOKGen` -/

section Blk
variable {lib : Lib} {σ : Type} {O : Oracle σ} {cc : Straight Map} {gul : Noun} {Inv : σ → Prop} {ν : σ → Needs}

/-- **A lazy block of the fork, forward**: the block `o` fills the branch's
sure need and hops into the branch, whose `RunOKGen` result goes on through
the fork block `ob` and the join to `th`. -/
theorem sixBrG_fwd {N : Needs} {P : Noun → Prop} {f : Noun} {gA gB : Gen Map} {x : NextL S} {u : Sure S}
    {ob : Nat} {Qx : Wit} (Rx : RunOKGen lib N P f (ofSure u) (jmp0 ob) Qx false gA gB x)
    (hu : ∀ y, NMem u.ned y → y < gA.re)
    {cf : Map (Nat × List Nat)} {ned : Need} {n : Nat} (hN : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O)
    (hF : OracleFwd lib Inv ν O n) (hcf : ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k)
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → gB.re ≤ y ∨ (y < gA.re ∧ ¬ NMem u.ned y))
    {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, EntA lib O cc gul st' t ned lo [x.laz.sure] o [] (Termin.hop x.th) s0 s)
    (ag : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gA gB x.laz s0 s)
    {sur : Sure S} {th : Jmp} (hth : th.args = []) (dsur : Distinct sur.ned) {barg : Nat}
    (hbarg : HoonMap.get cc.blocks barg = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 th.there)⟩)
    (hob : HoonMap.get cc.blocks ob = some ⟨[], [], Termin.hop ⟨(flattenNeed u.ned).map some, barg⟩⟩)
    (hl : u.lok = sur.lok) (hcp : NCopy sur.ned u.ned) (ujs : ∀ y, NMem u.ned y → ¬ NMem sur.ned y)
    {K : Nat → Prop} (hK : ∀ y, K y → (NMem ned y ∨ y < lo) ∧ ¬ NMem x.laz.sure.ned y ∧
      (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y ∧ ¬ NMem sur.ned y)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {r : Tone} (hm : minkF lib gul n tm s f = some r) :
    GoalSemCM lib O cc gul Inv ν K st R2 t tm (jmp0 o) (CGoal.next sur th) r := by
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := Rx.re
    rcases hned y hy with h | h
    · rcases Rx.regs y hy' with e | e
      · have := hu y e; omega
      · omega
    · rcases Rx.regs y hy' with e | e
      · exact h.2 e
      · omega
  have fitsIff : ∀ p, FitsS u p ↔ FitsS sur p := fun p => by simp only [FitsS, hl, hcp.fits p]
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (entA_runK (hblk st) hR2).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    have G : GoalSemCM lib O cc gul Inv ν (fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y) st R3 t tm x.th
        (CGoal.next u (jmp0 ob)) r :=
      goalSemCMD_toCM (GoalSemCMD.mono (fun y hy => KeepN.old hy) (fun _ _ _ h => h)
        (Rx.sem cf hcf cc ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag
        (fun y hy => (hned y hy).elim Or.inl (fun h => Or.inr (Or.inr ⟨h.1,
          fun hg => hg.elim h.2 (fun ⟨e, he, _⟩ => by rw [entries_ofSure] at he; cases he)⟩))) R3 hh3 hn3))
    exact goalSemCM_step (Needs.le_refl _) (fun y hy => k3 y (hK y hy).1 (hK y hy).2.1) e3 _ r
      (goalSemCM_forkN hth dsur hbarg hob hl hcp ujs
        (K' := fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y)
        (fun y hy => ⟨⟨(hK y hy).2.2.1, (hK y hy).2.2.2.1⟩, (hK y hy).2.2.2.2⟩) G)
  · have crash := (entA_runK (hblk st) hR2).2 fi
    rcases (Rx.nec s hs fi).1 gul n tm r hm with rfl | ⟨p, rfl, hp⟩
    · exact ⟨Tone.two t, st, hI, Needs.le_refl _, crash, ToneRel.two htr⟩
    · exact ⟨fun fp => absurd ((fitsIff p).mpr fp) hp,
        fun _ => ⟨Tone.two t, st, hI, Needs.le_refl _, crash, ToneRel.two htr⟩⟩

/-- **A lazy block of the fork, backward.** -/
theorem sixBrG_bwd {N : Needs} {P : Noun → Prop} {f : Noun} {gA gB : Gen Map} {x : NextL S} {u : Sure S}
    {ob : Nat} {Qx : Wit} (Rx : RunOKGen lib N P f (ofSure u) (jmp0 ob) Qx false gA gB x)
    (hu : ∀ y, NMem u.ned y → y < gA.re)
    {cf : Map (Nat × List Nat)} {ned : Need} (hN : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O)
    (hB : OracleBwd lib Inv ν O) (hcf : ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k)
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → gB.re ≤ y ∨ (y < gA.re ∧ ¬ NMem u.ned y))
    {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, EntA lib O cc gul st' t ned lo [x.laz.sure] o [] (Termin.hop x.th) s0 s)
    (ag : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gA gB x.laz s0 s)
    {sur : Sure S} {th : Jmp} (hth : th.args = []) (dsur : Distinct sur.ned) {barg : Nat}
    (hbarg : HoonMap.get cc.blocks barg = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 th.there)⟩)
    (hob : HoonMap.get cc.blocks ob = some ⟨[], [], Termin.hop ⟨(flattenNeed u.ned).map some, barg⟩⟩)
    (hl : u.lok = sur.lok) (hcp : NCopy sur.ned u.ned) (ujs : ∀ y, NMem u.ned y → ¬ NMem sur.ned y)
    {K : Nat → Prop} (hK : ∀ y, K y → (NMem ned y ∨ y < lo) ∧ ¬ NMem x.laz.sure.ned y ∧
      (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y ∧ ¬ NMem sur.ned y)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {res : Tone × σ}
    (hres : goJ lib O cc gul st R2 t (jmp0 o) = some res) :
    ∃ r, Mink lib gul tm s f r ∧ GoalSemCM lib O cc gul Inv ν K st R2 t tm (jmp0 o) (CGoal.next sur th) r := by
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := Rx.re
    rcases hned y hy with h | h
    · rcases Rx.regs y hy' with e | e
      · have := hu y e; omega
      · omega
    · rcases Rx.regs y hy' with e | e
      · exact h.2 e
      · omega
  have fitsIff : ∀ p, FitsS u p ↔ FitsS sur p := fun p => by simp only [FitsS, hl, hcp.fits p]
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (entA_runK (hblk st) hR2).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    obtain ⟨r, hr, G0⟩ := Rx.semB cf hcf cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag
      (fun y hy => (hned y hy).elim Or.inl (fun h => Or.inr (Or.inr ⟨h.1,
          fun hg => hg.elim h.2 (fun ⟨e, he, _⟩ => by rw [entries_ofSure] at he; cases he)⟩))) R3 hh3 hn3 res (e3.symm.trans hres)
    have G : GoalSemCM lib O cc gul Inv ν (fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y) st R3 t tm x.th
        (CGoal.next u (jmp0 ob)) r :=
      goalSemCMD_toCM (GoalSemCMD.mono (fun y hy => KeepN.old hy) (fun _ _ _ h => h) G0)
    exact ⟨r, hr, goalSemCM_step (Needs.le_refl _) (fun y hy => k3 y (hK y hy).1 (hK y hy).2.1) e3 _ r
      (goalSemCM_forkN hth dsur hbarg hob hl hcp ujs
        (K' := fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y)
        (fun y hy => ⟨⟨(hK y hy).2.2.1, (hK y hy).2.2.2.1⟩, (hK y hy).2.2.2.2⟩) G)⟩
  · have crash := (entA_runK (hblk st) hR2).2 fi
    obtain ⟨r, hr, hb⟩ := (Rx.nec s hs fi).2 gul tm
    refine ⟨r, hr, ?_⟩
    rcases hb with rfl | ⟨p, rfl, hp⟩
    · exact ⟨Tone.two t, st, hI, Needs.le_refl _, crash, ToneRel.two htr⟩
    · exact ⟨fun fp => absurd ((fitsIff p).mpr fp) hp,
        fun _ => ⟨Tone.two t, st, hI, Needs.le_refl _, crash, ToneRel.two htr⟩⟩

end Blk

/-! ## The fork past `+lazy-max`: `+lazy-shut` behind the run -/

/-- **`+kern` adds keys with the tags of the lazy blocks of the need.** -/
theorem kern_tagCS {R : List Nat} {o : Nat} {laz : Lazy S} {g g' : Gen Map} {r : Nat}
    (h : kern o laz g = some (r, g')) (hd : g.drop = false) (he : ∀ e ∈ entries laz, TagOK R g e.1) :
    TagCS R g g' := by
  obtain ⟨rfl, h3⟩ := kern_walk h hd
  have s3 : StepTag R g { g with re := g.re + 1 } := StepTag.of_k KC.re' KT.re' KD.re' (re_apply g)
  exact TagCS.of_st (s3.trans (walkLazy_tag (kernGate_tag R g.re o) o laz _ g' h3 (Or.inl rfl)
    (fun e hm => (he e hm).st s3)))

/-- **A run behind `+lazy-shut`**: when the fork `mk bunt F B` of a run into
`o` (the state `g1`, `+copy`'s `addOps o []` of `gE`; its result `W` is the
test's need `X` with the fork added) is too big, `+kern` fills the fork's
lazy blocks from one register `r` through proxies and `+copy` adds `r` to
`X`'s sure part; the whole is in `RunOKGen` with `X`'s entries.  The run's
own `sem` is taken with the input need `[ned r]` for the noun `[s0 s]`: the
kern's ops fill each lazy block of the fork from `r` (`kernFillL`), and the
copy block puts the subject in `r`: the part shared with `six_doneGD` is
`shutEnd_of`. -/
theorem runOKGen_shut {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp}
    {g0 g1 gE gK g9 : Gen Map} {X W : Lazy S} {F : List (ForkE S)} {B : List (Nat × Lazy S)} {o r : Nat}
    {nex : NextL S}
    (R : RunOKGen lib N P f L th noWit false g0 g1 ⟨W, jmp0 o⟩)
    (hW : W.sure = ⟨X.sure.ned, HoonSet.uni X.sure.lok HoonSet.empty⟩)
    (hEE : entries W = entries X ++ entries (mk (Sure.bunt : Sure S) F B))
    (hXl : ∀ e ∈ entries X, e.1 ∉ (entries (mk (Sure.bunt : Sure S) F B)).map Prod.fst)
    (G : GrowR g0 g1) (hL : entries L = []) (hLs : ∀ x, NMem L.sure.ned x → x < g0.re) (hcl : Clean X.sure.ned)
    (luX : Raw.LabUniq X) (eclX : ∀ e ∈ entries X, Clean e.2.sure.ned) (saW : SureApart W)
    (hs1 : ∀ x, NMem X.sure.ned x → g0.re ≤ x ∧ x < gE.re)
    (hadd : addOps o [] gE = some ((), g1)) (hdE : gE.drop = false) (cbE : CondBelow gE) (uE : UpBelow gE)
    (hk : kern o (mk Sure.bunt F B) gE = some (r, gK))
    (hc : copyL ⟨X, jmp0 o⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) gK = some (nex, g9)) :
    RunOKGen lib N P f L th noWit false g0 g9 nex ∧ GrowR g0 g9 ∧ ResG L g0 g9 nex.laz ∧
      entries nex.laz = entries X ∧
      ∀ Rg : List Nat, (∀ e ∈ entries W, TagOK Rg g1 e.1) →
        TagCS Rg g1 g9 ∧ ∀ e ∈ entries nex.laz, TagOK Rg g9 e.1 := by
  obtain ⟨A1, r1, b1, d1⟩ := addOps_nil hadd
  have c1 : g1.cond = gE.cond := (KC.addOps' _ _).keep _ _ _ hadd
  have t1 : g1.tags = gE.tags := (KT.addOps' _ _).keep _ _ _ hadd
  have inX : ∀ e ∈ entries X, e ∈ entries W := fun e he => by rw [hEE]; exact List.mem_append_left _ he
  have inF : ∀ e ∈ entries (mk (Sure.bunt : Sure S) F B), e ∈ entries W := fun e he => by
    rw [hEE]; exact List.mem_append_right _ he
  have TAG : ∀ Rg : List Nat, (∀ e ∈ entries W, TagOK Rg g1 e.1) →
      TagCS Rg g1 g9 ∧ ∀ e ∈ entries nex.laz, TagOK Rg g9 e.1 := fun Rg he => by
    have T1 : TagCS Rg g1 gE := TagCS.of_eqs t1.symm c1.symm d1.symm
    have TK := kern_tagCS (R := Rg) hk hdE (fun e hm => (he e (inF e hm)).cs T1)
    obtain ⟨T9, E9⟩ := copyL_tagC (R := Rg) hc (fun e hm => ((he e (inX e hm)).cs T1).cs TK)
      (noEntries_ofSure _)
    exact ⟨T1.trans (TK.trans T9), E9⟩
  have hWn : W.sure.ned = X.sure.ned := by rw [hW]
  have saX : SureApart X := fun e he x hx hx' => saW e (inX e he) x hx (by rw [hWn]; exact hx')
  have labs : ∀ e ∈ entries W, g0.bo ≤ e.1 ∧
      e.1 < g1.bo ∧ ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩ := fun e he => by
    obtain ⟨h1, B, th', h2⟩ := R.labs e he
    rcases h1 with h1 | h1
    · rw [hL] at h1; cases h1
    · exact ⟨h1.1, h1.2, B, th', h2⟩
  have eW : ∀ e ∈ entries W, ∀ x, NMem e.2.sure.ned x → NMem L.sure.ned x ∨ (g0.re ≤ x ∧ x < g1.re) :=
    fun e he x hx => by
      rcases (R.eregs e he).2 x hx with ⟨e0, he0, _⟩ | h | h
      · rw [hL] at he0; cases he0
      · exact Or.inl h
      · exact Or.inr h
  have E := shutEnd_of lib (X := X) (W := W) hW hEE hXl labs
    (fun e he => ⟨(R.eregs e he).1, fun x hx => by
      rcases eW e he x hx with h | h
      · have := hLs x h; have := R.re; omega
      · omega⟩)
    R.econd R.labDisj (hWn ▸ R.dist) hcl (fun e he x hx hx' => saW e he x hx (by rw [hWn]; exact hx'))
    (fun x hx => R.ncond x (hWn ▸ hx)) hs1 (by have := R.re; omega) R.bo
    ⟨R.lo, R.hi⟩ hadd hdE cbE uE hk hc
  have hX : ∀ e ∈ entries nex.laz, e ∈ entries W := fun e he => by rw [E.ent] at he; exact inX e he
  have lu9 : Raw.LabUniq nex.laz := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [E.laz]; exact luX (0, X) List.mem_cons_self
    · rw [E.ent] at he; exact luX e (List.mem_cons_of_mem _ he)
  obtain ⟨A9, hA9⟩ := E.hop
  have ho : 1 ≤ o ∧ o < g1.bo := ⟨R.lo, R.hi⟩
  refine ⟨{ re := by have := R.re; have := E.re; omega
            bo := by have := R.bo; rw [E.bo]; omega
            drop := by rw [E.drop]; exact R.drop
            keep := fun k hk hn => by
              rw [E.blk k (by have := R.bo; omega) (fun hm => by
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; have := (labs e (inF e he)).1; omega)]
              exact R.keep k hk hn
            grow := (G.trans E.grow.toR).toG
            cfr := R.cfr.trans E.cfr
            lo := by rw [E.th]; simp only [jmp0]; omega
            hi := by rw [E.th, E.bo]; simp only [jmp0]; omega
            ent := Or.inl ⟨⟨[], A9, Termin.hop (jmp0 o)⟩, by rw [E.th]; exact hA9, rfl, by rw [E.th]; rfl⟩
            regs := fun y hy => by
              rcases E.regs y hy with h | h
              · exact Or.inr ⟨(hs1 y h).1, by have := (hs1 y h).2; have := E.re; omega⟩
              · exact Or.inr ⟨by have := R.re; omega, h.2⟩
            dist := E.dist
            eregs := fun e he => ⟨(R.eregs e (hX e he)).1, fun x hx => by
              rcases eW e (hX e he) x hx with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨h.1, by have := E.re; omega⟩)⟩
            labs := fun e he => by
              obtain ⟨l0, l1, B, th', hB⟩ := labs e (hX e he)
              refine ⟨Or.inr ⟨l0, by rw [E.bo]; omega⟩, B, th', ?_⟩
              rw [E.blk e.1 l1 (by rw [E.ent] at he; exact hXl e he)]; exact hB
            labDisj := by
              have hd := R.labDisj
              unfold LabDisj at hd ⊢
              rw [hEE] at hd; rw [E.ent]
              exact (List.pairwise_append.mp hd).1
            dreg := fun s v d w r hq hr => by simp only [noWit] at hq; subst hq; exact hr.elim
            ncond := E.ncond
            econd := fun e he x hx => by
              have hlt : x < g1.re := by
                rcases eW e (hX e he) x hx with h | h
                · have := hLs x h; have := R.re; omega
                · exact h.2
              rw [E.cond x hlt]; exact R.econd e (hX e he) x hx
            fronts := fun e he => absurd he (by simp [hL])
            nec := fun s hs hf => R.nec s hs (fun f6 => hf (E.fits s f6))
            front := fun a ha => absurd ha (by simp [hL])
            sem := ?_
            semB := ?_ }, G.trans E.grow.toR,
    ⟨lu9, E.clean, fun e he => by rw [E.ent] at he; exact eclX e he,
      fun e he x hx hx' => by
        have he' := he
        rw [E.ent] at he'
        rcases E.regs x hx' with h | h
        · exact saX e he' x hx h
        · rcases eW e (hX e he) x hx with h' | h'
          · have := hLs x h'; have := R.re; omega
          · omega,
      fun e he x hx => by
        rcases eW e (hX e he) x hx with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h.1, by have := E.re; omega⟩)⟩, E.ent, TAG⟩
  · -- forward
    intro cf hcf cc ned σ Inv ν O n gul hN hSt hFw st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    obtain ⟨hcf1, ag6, hb6, K⟩ := E.sem cf hcf cc ned σ O gul s0 s
      (hned.mono (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => Or.inr (Or.inl h))
        (fun x hx ⟨e, he, hm⟩ => R.toFrameG.ereg_lt he hm hx)) ag
    have hnW : NedOK g0.re g1.re (SuOf W) (GoalReg L) (Need.pair ned (Need.this g1.re)) := fun x hx => by
      rcases hb6 x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hx with hx | hx
        · rcases hned x hx with h' | h' | h'
          · exact Or.inl (by have := E.re; omega)
          · rcases E.regs x h'.mem with h'' | h''
            · exact absurd h (by have := (hs1 x h'').1; omega)
            · exact Or.inl h''.1
          · exact Or.inr (Or.inr h')
        · simp only [NMem] at hx; have := R.re; omega
    have hkW : ∀ x, KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x →
        KeepN g0.re (SuOf W) (fun x => NMem L.sure.ned x) (Need.pair ned (Need.this g1.re)) x := fun x hx => by
      rcases hx with h | h
      · exact Or.inl ⟨h.1.imp id Or.inl, h.2⟩
      · rcases E.regs x h.2.mem with h' | h'
        · exact Or.inr ⟨Or.inl h.1, h.2.to (by rw [hWn]; exact h')⟩
        · exact Or.inl ⟨Or.inr (Or.inl h.1), fun hm => by have := hLs x hm; have := R.re; omega⟩
    have hkK : ∀ x, KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x → x < g0.re ∨ NMem ned x :=
      fun x hx => hx.elim (fun h => h.1) (fun h => Or.inr h.1)
    obtain ⟨R', hW', hN', kK, eJ⟩ := K st t regs hh hn
    have G6 := R.sem cf hcf1 cc _ σ Inv ν O n gul hN hSt hFw st t tm (C s0 s) s rt hI htr hs hm ag6
      hnW R' hW' hN'
    refine goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) ?_
    exact goalSemCM_step (Needs.le_refl _) (fun x hx => kK x (hkK x hx)) eJ _ rt
      (goalSemCM_monoK hkW _ _
        (goalSemCMD_toCM G6))
  · -- backward
    intro cf hcf cc ned σ Inv ν O gul hN hSt hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨hcf1, ag6, hb6, K⟩ := E.sem cf hcf cc ned σ O gul s0 s
      (hned.mono (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => Or.inr (Or.inl h))
        (fun x hx ⟨e, he, hm⟩ => R.toFrameG.ereg_lt he hm hx)) ag
    have hnW : NedOK g0.re g1.re (SuOf W) (GoalReg L) (Need.pair ned (Need.this g1.re)) := fun x hx => by
      rcases hb6 x hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hx with hx | hx
        · rcases hned x hx with h' | h' | h'
          · exact Or.inl (by have := E.re; omega)
          · rcases E.regs x h'.mem with h'' | h''
            · exact absurd h (by have := (hs1 x h'').1; omega)
            · exact Or.inl h''.1
          · exact Or.inr (Or.inr h')
        · simp only [NMem] at hx; have := R.re; omega
    have hkW : ∀ x, KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x →
        KeepN g0.re (SuOf W) (fun x => NMem L.sure.ned x) (Need.pair ned (Need.this g1.re)) x := fun x hx => by
      rcases hx with h | h
      · exact Or.inl ⟨h.1.imp id Or.inl, h.2⟩
      · rcases E.regs x h.2.mem with h' | h'
        · exact Or.inr ⟨Or.inl h.1, h.2.to (by rw [hWn]; exact h')⟩
        · exact Or.inl ⟨Or.inr (Or.inl h.1), fun hm => by have := hLs x hm; have := R.re; omega⟩
    have hkK : ∀ x, KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x → x < g0.re ∨ NMem ned x :=
      fun x hx => hx.elim (fun h => h.1) (fun h => Or.inr h.1)
    obtain ⟨R', hW', hN', kK, eJ⟩ := K st t regs hh hn
    obtain ⟨rt, hrt, G6⟩ := R.semB cf hcf1 cc _ σ Inv ν O gul hN hSt hB st t tm (C s0 s) s hI htr hs ag6
      hnW
      R' hW' hN' res (eJ.symm.trans hres)
    refine ⟨rt, hrt, goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) ?_⟩
    exact goalSemCM_step (Needs.le_refl _) (fun x hx => kK x (hkK x hx)) eJ _ rt
      (goalSemCM_monoK hkW _ _
        (goalSemCMD_toCM G6))

/-- **The end of `sixNextSimpleC`** from the steps `sixNextSimpleC_apart`
names: `+copy` of the fork when it is small, `+lazy-shut` first when it is
big. -/
theorem sixNextSimpleC_tail {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    {p : Nomm} {laz : Lazy S} {th : Jmp} {region : List Nat} {g0 g9 : Gen Map} {nex : NextL S}
    (h : sixNextSimpleC cod rp rq rr p laz th region g0 = some (nex, g9))
    {s0 s1 : Sure S} {x1 x0 xc : NextL S} {lz lw : Lazy S} {yes nuh : Nat} {gF gR gQ gS gC : Gen Map}
    (hF : forkSure laz.sure th.there g0.bo (g0.bo + 1) { g0 with bo := g0.bo + 1 + 1 } = some ((s0, s1), gF))
    (hR : rr (CGoalL.next (ofSure s1) (jmp0 (g0.bo + 1))) (gF.id :: region) { gF with id := gF.id + 1 } =
      some (x1, gR))
    (hQ : rq (CGoalL.next (ofSure s0) (jmp0 g0.bo)) (gF.id :: region) gR = some (x0, gQ))
    (hS : sect x0 x1 g0.bo (g0.bo + 1) (gF.id :: region) gF.cond gR.cond gQ = some ((lz, yes, nuh), gS))
    (hw : pastFork cod lz p = some lw)
    (hC : rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region gS = some (xc, gC)) :
    (if !(lazyBig (softLess noSoft lw)) then copyL xc lw else do
      let o ← emit ⟨[], [], Termin.hop xc.th⟩
      let lazy ← lazyShut o lw
      copyL ⟨xc.laz, jmp0 o⟩ lazy : CM Map (NextL S)) gC = some (nex, g9) := by
  unfold sixNextSimpleC at h
  have h1 := bind_eq_of (show (oo : CM Map Nat) g0 = some (g0.bo, { g0 with bo := g0.bo + 1 }) from rfl) h
  have h2 := bind_eq_of (show (oo : CM Map Nat) { g0 with bo := g0.bo + 1 } =
    some (g0.bo + 1, { g0 with bo := g0.bo + 1 + 1 }) from rfl) h1
  have h3 := bind_eq_of hF h2
  have h4 := bind_eq_of (show (idM : CM Map Nat) gF = some (gF.id, { gF with id := gF.id + 1 }) from rfl) h3
  have h5 := bind_eq_of (show (getCond : CM Map (Map (Nat × List Nat))) { gF with id := gF.id + 1 } =
    some (gF.cond, { gF with id := gF.id + 1 }) from rfl) h4
  have h6 := bind_eq_of hR h5
  have h7 := bind_eq_of (show (getCond : CM Map (Map (Nat × List Nat))) gR = some (gR.cond, gR) from rfl) h6
  have h8 := bind_eq_of hQ h7
  have h9 := bind_eq_of hS h8
  have h10 := bind_eq_of (show (liftO (pastFork cod lz p) : CM Map (Lazy S)) gS = some (lw, gS) by
    simp [liftO, hw]) h9
  have h11 := bind_eq_of hC h10
  exact h11

/-! ## The tags of a test under `%pick` -/

/-- **The tag clause of a run under `%done` or `%pick` with arg-free jumps**
(the goals of `SixGoal`, without the bound on labels): the run sets only
tags and adds only `cond` keys with its region as a suffix, and its result's
entries' blocks have such tags (`TagCA` at the goals that are not `%next`). -/
abbrev TagSG (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (goal : CGoal S),
    NotNext goal → GoalIn 0 goal → g0.drop = false →
    runLC env sup nm goal.toL region g0 = some (nex, g1) →
    TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1

/-- **A call-free nomm without `%6` is in `Frag` at every goal** (the
converse of `frag_pure_noSix`). -/
theorem frag_of_pure_noSix : ∀ (nm : Nomm), nm.pure = true → noSix nm = true → ∀ goal : CGoal S, Frag nm goal := by
  intro nm
  induction nm with
  | n0 => intro _ _ goal; simp only [Frag]
  | n1 => intro _ _ goal; simp only [Frag]
  | n7 p q ihp ihq =>
    intro hp h6 goal
    simp only [Nomm.pure, noSix, Bool.and_eq_true] at hp h6
    exact ⟨ihq hp.2 h6.2 goal, fun _ _ => ihp hp.1 h6.1 _⟩
  | n3 p ihp =>
    intro hp h6 goal
    simp only [Nomm.pure, noSix] at hp h6
    cases goal <;> simp only [Frag] <;> exact fun _ _ => ihp hp h6 _
  | n4 p ihp =>
    intro hp h6 goal
    simp only [Nomm.pure, noSix] at hp h6
    cases goal <;> simp only [Frag] <;> exact fun _ _ => ihp hp h6 _
  | n5 p q ihp ihq =>
    intro hp h6 goal
    simp only [Nomm.pure, noSix, Bool.and_eq_true] at hp h6
    exact ⟨fun _ _ => ihp hp.1 h6.1 _, fun _ _ => ihq hp.2 h6.2 _⟩
  | cons p q ihp ihq =>
    intro hp h6 goal
    simp only [Nomm.pure, noSix, Bool.and_eq_true] at hp h6
    exact ⟨fun _ _ => ihp hp.1 h6.1 _, fun _ _ => ihq hp.2 h6.2 _⟩
  | n10 x v q ihv ihq =>
    intro hp h6 goal
    simp only [Nomm.pure, noSix, Bool.and_eq_true] at hp h6
    exact ⟨fun _ _ => ihv hp.1 h6.1 _, fun _ _ => ihq hp.2 h6.2 _⟩
  | n6 => intro _ h6; simp [noSix] at h6
  | n2 => intro hp; simp [Nomm.pure] at hp
  | n11s => intro hp; simp [Nomm.pure] at hp
  | n11d => intro hp; simp [Nomm.pure] at hp
  | n12 => intro hp; simp [Nomm.pure] at hp
  | mean => intro hp; simp [Nomm.pure] at hp

/-- **The tag clause of a call-free nomm without `%6`, at any sure goal**
(`runX_tags`, and `runX_keeps` for `cond`): at the goals that are not
`%next` it is `TagSG`. -/
theorem tagCS_leaf (env : CallEnv) {nm : Nomm} (hp : nm.pure = true) (h6 : noSix nm = true)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (goal : CGoal S)
    (gi : GoalIn g0.re goal) (d0 : g0.drop = false)
    (hr : runLC env sup nm goal.toL region g0 = some (nex, g1)) :
    TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1 := by
  have hfx : FragX (S := S) nm := FragX.frag (frag_of_pure_noSix nm hp h6)
  rw [runLC_eq env nm (Nomm.noCall_of_pure nm hp)] at hr
  have hc : sixCount nm ≤ 255 := by rw [sixCount_pure_noSix nm hp h6]; omega
  have K := runX_keeps hfx d0 gi hc hr
  have T := runX_tags hfx d0 gi hc hr
  exact ⟨⟨T.step, CondTag.of_eq K.cnd, K.keeps.drop⟩, T.ent⟩

/-! ## `%6` at an entry-free goal -/

/-- **A branch's tree at the fork, plain or wrapped** (`WrapL`): its labels
apart per node, its needs clean, its registers below `lim`. -/
theorem WrapL.res {y : Nat} {x l : Lazy S} (h : WrapL y x l) (lu : Raw.LabUniq x) (cl : Clean x.sure.ned)
    (ecl : ∀ e ∈ entries x, Clean e.2.sure.ned) {lim : Nat} (hr : ∀ r, NMem x.sure.ned r → r < lim)
    (her : ∀ e ∈ entries x, ∀ r, NMem e.2.sure.ned r → r < lim) :
    ∀ e ∈ (y, l) :: entries l, ((e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup) ∧
      Clean e.2.sure.ned ∧ ∀ r, NMem e.2.sure.ned r → r < lim := by
  have hx : ∀ e ∈ (y, x) :: entries x, ((e.2.bond.map (·.1)).Nodup ∧ (e.2.fork.map (·.1.1)).Nodup) ∧
      Clean e.2.sure.ned ∧ ∀ r, NMem e.2.sure.ned r → r < lim := fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨lu (0, x) List.mem_cons_self, cl, hr⟩
    · exact ⟨lu e (List.mem_cons_of_mem _ he), ecl e he, her e he⟩
  rcases h with rfl | rfl
  · exact hx
  · intro e he
    rw [entries_wrap] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨by simp [bond_mk], by simp [fork_mk]⟩, by simp [sure_mk, Sure.bunt, Clean],
        fun r h => by simp [sure_mk, Sure.bunt, NMem] at h⟩
    · exact hx e he

/-- **`[6 c a b]` under `%next` at an entry-free goal is in `NextGC0`**,
with the test in the class at `%pick` (`DoneGS … true`), the branches in
`NextGC0`: the result is the test's with the fork added (`+copy`), or past
`+lazy-max` the test's with the shut register (`runOKGen_shut`); the test's
entries keep their labels, fills and tags.  Track B29: any test, pure or
hinted (`c.pure = true` dropped): `+past-fork` leaves each side plain or wraps
it at its own label (`WrapL`), so a side's entries are the wrapper (sure
`bunt`, no register), the side's need, and its entries. -/
theorem closed0_n6_ent (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fc fa fb : Noun} {c a b : Nomm}
    (M : MinkC6 lib P f fc fa fb) (Hc : DoneGS S Map lib N env P fc c true)
    (Ha : NextGC0 (S := S) (Map := Map) lib N env P fa a)
    (Hb : NextGC0 (S := S) (Map := Map) lib N env P fb b) :
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n6 c a b) := by
  intro sup region g0 g9 L th nex H hL h
  rw [runLC_six_nextE env sup c a b hL th region] at h
  obtain ⟨u0, u1, x1, x0, xc, lz, lw, yes, nuh, gF, gR, gQ, gS, gC, hF, hR, hQ, hS, hw, hC, hrest⟩ :=
    sixNextSimpleC_apart h
  have d0 : g0.drop = false := H.drop
  have b0 : 1 ≤ g0.bo := H.bo
  have hu : UpBelow g0 := H.up
  have hcl0 : Clear g0 := H.clr
  have hcb0 : CondBelow g0 := H.cb
  have hj1 : 1 ≤ th.there := H.goal.jmp.1
  have hj2 : th.there < g0.bo := H.goal.jmp.2
  have hF' : forkSure L.sure th.there g0.bo (g0.bo + 1) { g0 with bo := g0.bo + 2 } = some ((u0, u1), gF) := hF
  obtain ⟨l0, l1, cp0, cp1, du0, du1, j01, r01, reF, boF, drF, cnF, idF, bk0, bk1, bk2, keepF⟩ :=
    forkSure_spec hF' d0
  have dF : gF.drop = false := drF.trans d0
  have GF : GrowU g0 gF := growU_forkSure hF' d0 hj1 hj2 hu
  have GF' : GrowU g0 { gF with id := gF.id + 1 } :=
    GF.trans (growU_same (g := gF) (g' := { gF with id := gF.id + 1 }) rfl rfl (fun _ => rfl))
  have uF : UpBelow { gF with id := gF.id + 1 } := GF'.up hu
  have clF : Clear { gF with id := gF.id + 1 } := hcl0.growU GF'
  have cbF : CondBelow { gF with id := gF.id + 1 } := fun k hk => by
    simp only at hk ⊢; rw [cnF] at hk; have := hcb0 k hk; omega
  have nkF : ∀ r, g0.re ≤ r → HoonMap.get gF.cond r = Option.none := fun r hr => by
    rw [cnF]; exact condBelow_none hcb0 hr
  -- the no branch
  obtain ⟨Qb, Rb, GUb, Resb, Tb, Eb⟩ := Hb (sup := sup) (region := gF.id :: region)
    (premG_ofSure (g := { gF with id := gF.id + 1 }) (by show 1 ≤ gF.bo; omega) (by omega)
      (by show g0.bo + 1 < gF.bo; omega) du1
      (fun r hr => ⟨(r01 r (Or.inr hr)).2, nkF r (r01 r (Or.inr hr)).1⟩) (cp1.clean H.cl) dF uF clF cbF)
    (entries_ofSure u1) hR
  have dR : gR.drop = false := Rb.drop.trans dF
  have clR : Clear gR := clF.growR GUb
  have cbR : CondBelow gR := Rb.cfr.below cbF
  have uR : UpBelow gR := GUb.up uF
  have bFR : gF.bo ≤ gR.bo := Rb.bo
  have rFR : gF.re ≤ gR.re := Rb.re
  -- the yes branch
  obtain ⟨Qa, Ra, GUa, Resa, Ta, Ea⟩ := Ha (sup := sup) (region := gF.id :: region)
    (premG_ofSure (g := gR) (by omega) (by omega) (by omega) du0
      (fun r hr => ⟨by have := (r01 r (Or.inl hr)).2; omega, by
        rw [Rb.cfr.get_lt (show r < ({ gF with id := gF.id + 1 } : Gen Map).re from (r01 r (Or.inl hr)).2)]
        exact nkF r (r01 r (Or.inl hr)).1⟩) (cp0.clean H.cl) dR uR clR cbR)
    (entries_ofSure u0) hQ
  have dQ : gQ.drop = false := Ra.drop.trans dR
  have bRQ : gR.bo ≤ gQ.bo := Ra.bo
  have rRQ : gR.re ≤ gQ.re := Ra.re
  have uQ : UpBelow gQ := GUa.up uR
  have la : ∀ e ∈ entries x0.laz, gR.bo ≤ e.1 ∧ e.1 < gQ.bo := fun e he => by
    rcases (Ra.labs e he).1 with h' | h'
    · simp [entries_ofSure] at h'
    · exact h'
  have lb : ∀ e ∈ entries x1.laz, gF.bo ≤ e.1 ∧ e.1 < gR.bo := fun e he => by
    rcases (Rb.labs e he).1 with h' | h'
    · simp [entries_ofSure] at h'
    · exact h'
  -- `+sect`
  obtain ⟨rfl, rfl, a0, a1, rfl, SB⟩ := sect_specS dQ Tb.cond Ta.cond hS
  -- `+past-fork`: each side plain, or wrapped at its own label (a hinted test)
  obtain ⟨y0, y1, rfl, w0, w1⟩ : ∃ y0 y1 : Lazy S,
      lw = mk (Sure.bunt : Sure S) [((gQ.bo, y0), (gQ.bo + 1, y1))] [] ∧
        WrapL gQ.bo x0.laz y0 ∧ WrapL (gQ.bo + 1) x1.laz y1 := by
    unfold pastFork at hw
    split at hw
    · cases hw
    · cases hw; exact ⟨_, _, rfl, Or.inl rfl, Or.inl rfl⟩
    · cases hw; exact ⟨_, _, by simp [fork_mk, sure_mk, bond_mk], Or.inr rfl, Or.inr rfl⟩
  have dS : gS.drop = false := SB.2.2.2.1.trans (by simp [dQ])
  have boS : gS.bo = gQ.bo + 2 := SB.2.1.trans (sixGenL_bo _ _ _ _)
  have reS : gS.re = gQ.re := SB.1.trans (sixGenL_re _ _ _ _)
  have cS : gS.cond = gQ.cond := SB.2.2.2.2.2.1.trans (sixGenL_cond _ _ _ _)
  have tS : gS.tags = (sixGenL gQ x0.th x1.th (gF.id :: region)).tags := SB.2.2.2.2.1
  have blkS := SB.2.2.2.2.2.2
  have GQS : GrowU gQ gS := ((grow_sixGenL (gF.id :: region) (jumpsBelow_hop Ra.lo Ra.hi)
    (jumpsBelow_hop Rb.lo (by have := Rb.hi; omega))).toU uQ).trans
    (growU_same SB.2.1 SB.2.2.2.1 SB.2.2.2.2.2.2)
  have uS : UpBelow gS := GQS.up uQ
  have clS : Clear gS := (clR.growR GUa).growU GQS
  have cbS : CondBelow gS := fun k hk => by
    rw [cS] at hk; rw [reS]; exact Ra.cfr.below cbR k hk
  -- the test
  have hgc : SixGoal true gS.bo (CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) : CGoal S) :=
    ⟨rfl, rfl, rfl, ⟨by simp only [jmp0]; omega, by simp only [jmp0]; omega⟩, by simp only [jmp0]; omega,
      by simp only [jmp0]; omega⟩
  obtain ⟨Rc, luc, cxc, eclc, sac, TSC, Ec⟩ := Hc _ hgc (by omega) dS uS clS cbS hC
  have uC : UpBelow gC := Rc.grow.up uS
  have dC : gC.drop = false := Rc.ext.2.2.1.trans dS
  have bSC : gQ.bo + 2 ≤ gC.bo := by have := Rc.ext.2.1; omega
  have rSC : gQ.re ≤ gC.re := by have := Rc.ext.1; omega
  have lc : ∀ e ∈ entries xc.laz, gQ.bo + 2 ≤ e.1 ∧ e.1 < gC.bo := fun e he =>
    ⟨by have := (Rc.labs e he).1; omega, (Rc.labs e he).2.1⟩
  -- `+copy` of the test with the fork: the result when the fork is small
  have hap : ∀ e ∈ xc.laz.fork, e.1.1 ≠ gQ.bo := fun e he => by
    have hm : e.1 ∈ entries xc.laz := by rw [entries_eq]; exact List.mem_append_right _ (fork_mem_entries he)
    have := lc _ hm; omega
  have dE : (gC.emitted ⟨[], [], Termin.hop xc.th⟩).drop = false := by simp [Gen.emitted, dC]
  obtain ⟨nexV, g9V, hcp9⟩ : ∃ nexV g9V, copyL xc (mk (Sure.bunt : Sure S) [((gQ.bo, y0), (gQ.bo + 1, y1))] [])
      gC = some (nexV, g9V) := by
    rw [copyL_six_apart xc y0 y1 gQ.bo (gQ.bo + 1) gC hap]
    unfold addOps
    rw [if_neg (by simp [dE]), emitted_get gC _ dC]
    exact ⟨_, _, rfl⟩
  -- the tags
  have TF : TagCS region g0 { gF with id := gF.id + 1 } :=
    TagCS.of_eqs (by have := (kt_forkSure _ _ _ _).keep _ _ _ hF; exact this) (by show gF.cond = g0.cond; exact cnF)
      (by show gF.drop = g0.drop; exact drF)
  have sfx : ∀ t, Sfx (gF.id :: region) t → Sfx region t := fun t ht => ht.tail
  have TQS : TagCS region gQ gS :=
    ⟨fun o t e => by rw [tS] at e; exact tagStep_sixGenL ⟨[gF.id], rfl⟩ gQ x0.th x1.th o t e,
      CondTag.of_eq cS, dS.trans dQ.symm⟩
  have ty := tags_sixGenL_y (g2 := gQ) x0.th x1.th (gF.id :: region) dQ
  have tyS : TagOK region gS gQ.bo := fun t e => by
    rw [tS, ty.1] at e; cases e; exact ⟨[gF.id], rfl⟩
  have tnS : TagOK region gS (gQ.bo + 1) := fun t e => by
    rw [tS, ty.2] at e; cases e; exact ⟨[gF.id], rfl⟩
  obtain ⟨Scp, Ecp⟩ := copyL_tagC (R := region) hcp9 Ec
    (fun e he => by
      rw [entries_six] at he
      rcases List.mem_append.mp he with h' | h'
      · rcases w0.cases e h' with ⟨hy, -⟩ | rfl | h'
        · rw [hy]; exact tyS.cs TSC
        · exact tyS.cs TSC
        · exact (((Ea e h').mono sfx).cs TQS).cs TSC
      · rcases w1.cases e h' with ⟨hy, -⟩ | rfl | h'
        · rw [hy]; exact tnS.cs TSC
        · exact tnS.cs TSC
        · exact ((((Eb e h').mono sfx).cs (Ta.mono sfx)).cs TQS).cs TSC)
  have Tall : TagCS region g0 g9V :=
    TF.trans ((Tb.mono sfx).trans ((Ta.mono sfx).trans (TQS.trans (TSC.trans Scp))))
  have cl9 : Clean nexV.laz.sure.ned := clean_copyL hcp9 cxc (by simp [Sure.bunt, Clean])
  -- `+copy`
  have hcpy := hcp9
  rw [copyL_six_apart xc y0 y1 gQ.bo (gQ.bo + 1) gC hap] at hcpy
  obtain ⟨⟨u, g9'⟩, hadd, e9⟩ := Option.map_eq_some_iff.mp hcpy
  simp only [Prod.mk.injEq] at e9
  obtain ⟨rfl, rfl⟩ := e9
  obtain ⟨A9, r9, bo9, _⟩ := addOps_nil hadd
  simp only [emitted_re, emitted_bo] at r9 bo9
  have hc9 : g9'.cond = gC.cond := by rw [(KC.addOps' _ _).keep _ _ _ hadd, emitted_cond]
  have cfF : CondFresh g0 { gF with id := gF.id + 1 } := condFresh_of_eq (by simp only; omega) cnF
  have cfC9 : CondFresh gC g9' := condFresh_of_eq (by omega) hc9
  have cfS9 : CondFresh gS g9' := Rc.cfr.trans cfC9
  have cfQ9 : CondFresh gQ g9' := (condFresh_of_eq (by omega) cS).trans cfS9
  have cfR9 : CondFresh gR g9' := Ra.cfr.trans cfQ9
  have cfF9 : CondFresh { gF with id := gF.id + 1 } g9' := Rb.cfr.trans cfR9
  have cf09 : CondFresh g0 g9' := cfF.trans cfF9
  -- the states
  have EF : Ext g0 gF := ⟨reF, by omega, drF, keepF⟩
  have EF' : Ext gF { gF with id := gF.id + 1 } := ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ => rfl⟩
  have ERb : Ext { gF with id := gF.id + 1 } gR :=
    ⟨Rb.re, Rb.bo, Rb.drop, fun o ho => Rb.keep o ho (by simp [entries_ofSure])⟩
  have ERa : Ext gR gQ := ⟨Ra.re, Ra.bo, Ra.drop, fun o ho => Ra.keep o ho (by simp [entries_ofSure])⟩
  have EQS : Ext gQ gS := ⟨by omega, by omega, dS.trans dQ.symm, fun o ho =>
    (blkS o).trans ((ext_sixGenL gQ x0.th x1.th (gF.id :: region)).2.2.2 o ho)⟩
  have E9 : Ext gC g9' := (ext_emit gC _).trans (ext_addOps_nil hadd)
  have EQ9 : Ext gQ g9' := EQS.trans (Rc.ext.trans E9)
  have ER9 : Ext gR g9' := ERa.trans EQ9
  have EF9 : Ext gF g9' := EF'.trans (ERb.trans ER9)
  have E09 : Ext g0 g9' := EF.trans EF9
  have h9k : ∀ k, k ≠ gC.bo → HoonMap.get g9'.blocks k = HoonMap.get gC.blocks k := fun k hk =>
    (A9 k).trans (get_emitted_ne hk)
  have h9o : HoonMap.get g9'.blocks gC.bo = some ⟨[], [], Termin.hop xc.th⟩ :=
    (A9 gC.bo).trans (emitted_get gC _ dC)
  have hGC : ∀ k, k < gQ.bo + 2 → HoonMap.get gC.blocks k =
      HoonMap.get (sixGenL gQ x0.th x1.th (gF.id :: region)).blocks k := fun k hk =>
    (Rc.ext.2.2.2 k (by omega)).trans (blkS k)
  have h9y : HoonMap.get g9'.blocks gQ.bo = some ⟨[], [], Termin.hop x0.th⟩ := by
    rw [h9k _ (by omega), hGC _ (by omega)]; exact sixGenL_get_y _ _ _ dQ
  have h9n : HoonMap.get g9'.blocks (gQ.bo + 1) = some ⟨[], [], Termin.hop x1.th⟩ := by
    rw [h9k _ (by omega), hGC _ (by omega)]; exact sixGenL_get_n _ _ _ dQ
  have h9Q : ∀ k, k < gQ.bo → HoonMap.get g9'.blocks k = HoonMap.get gQ.blocks k := EQ9.2.2.2
  have h9R : ∀ k, k < gR.bo → HoonMap.get g9'.blocks k = HoonMap.get gR.blocks k := ER9.2.2.2
  have h9F : ∀ k, k < gF.bo → HoonMap.get g9'.blocks k = HoonMap.get gF.blocks k := EF9.2.2.2
  have GE := growU_emit (b := ⟨[], [], Termin.hop xc.th⟩) (jumpsBelow_hop Rc.lo Rc.hi) uC
  have G09 : GrowR g0 g9' := GF'.toR.trans (GUb.trans (GUa.trans (GQS.toR.trans (Rc.grow.trans (GE.trans
    (growU_addOps hadd (GE.up uC))).toR))))
  have hxca : xc.th.args = [] := by
    rcases Rc.ent with ⟨_, _, _, e⟩ | e
    · exact e
    · simp only [GoalJ] at e; rcases e with e | e <;> rw [e] <;> rfl
  have ujs0 : ∀ y, NMem u0.ned y → ¬ NMem L.sure.ned y := fun y h1 h2 => by
    have := (r01 y (Or.inl h1)).1; have := H.goal.sregs y h2; omega
  have ujs1 : ∀ y, NMem u1.ned y → ¬ NMem L.sure.ned y := fun y h1 h2 => by
    have := (r01 y (Or.inr h1)).1; have := H.goal.sregs y h2; omega
  -- the entries of the result
  have en := entries_copy_six xc.laz (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
    gQ.bo (gQ.bo + 1) y0 y1
  have memK : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond), e ∈ entries xc.laz ∨
      e ∈ (gQ.bo, y0) :: entries y0 ∨ e ∈ (gQ.bo + 1, y1) :: entries y1 := fun e he => by
    rw [en] at he
    rcases List.mem_append.mp he with h' | h'
    · exact Or.inl h'
    · exact Or.inr (List.mem_append.mp h')
  have inC : ∀ e ∈ entries xc.laz, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_left _ he
  have in0 : ∀ e ∈ (gQ.bo, y0) :: entries y0, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_right _ (List.mem_append_left _ he)
  have in1 : ∀ e ∈ (gQ.bo + 1, y1) :: entries y1, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_right _ (List.mem_append_right _ he)
  have hd0 : ∀ e ∈ (gQ.bo, y0) :: entries y0, e.1 = gQ.bo ∨ (gR.bo ≤ e.1 ∧ e.1 < gQ.bo) := fun e he => by
    rcases w0.cases e he with h' | rfl | h'
    · exact Or.inl h'.1
    · exact Or.inl rfl
    · exact Or.inr (la e h')
  have hd1 : ∀ e ∈ (gQ.bo + 1, y1) :: entries y1, e.1 = gQ.bo + 1 ∨ (gF.bo ≤ e.1 ∧ e.1 < gR.bo) :=
    fun e he => by
      rcases w1.cases e he with h' | rfl | h'
      · exact Or.inl h'.1
      · exact Or.inl rfl
      · exact Or.inr (lb e h')
  have labW : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond), gF.bo ≤ e.1 ∧ e.1 < gC.bo := fun e he => by
    rcases memK e he with h' | h' | h'
    · have := lc e h'; omega
    · rcases hd0 e h' with h'' | h'' <;> omega
    · rcases hd1 e h' with h'' | h'' <;> omega
  have nC0 : ∀ e ∈ (gQ.bo, y0) :: entries y0, ∀ o, gQ.bo + 2 ≤ o → e.1 ≠ o := fun e he o ho => by
    rcases hd0 e he with h | h <;> omega
  have nC1 : ∀ e ∈ (gQ.bo + 1, y1) :: entries y1, ∀ o, gQ.bo + 2 ≤ o → e.1 ≠ o := fun e he o ho => by
    rcases hd1 e he with h | h <;> omega
  have hsW : ∀ o, suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) o =
      atL (entries xc.laz) o ++ (atL ((gQ.bo, y0) :: entries y0) o ++
        atL ((gQ.bo + 1, y1) :: entries y1) o) :=
    fun o => by
      show atL _ o = _
      rw [en, atL_append, atL_append]
  have sC : ∀ o, gQ.bo + 2 ≤ o → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) o = suresAt xc.laz o := fun o h0 => by
    rw [hsW, atL_none (fun e he => nC0 e he o h0), atL_none (fun e he => nC1 e he o h0)]
    simp only [List.append_nil]; rfl
  have nCx : ∀ o, o < gQ.bo + 2 → ∀ e ∈ entries xc.laz, e.1 ≠ o := fun o ho e he => by
    have := lc e he; omega
  have sA : ∀ o, gR.bo ≤ o → o < gQ.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) o = suresAt x0.laz o := fun o h0 h1 => by
    rw [hsW, atL_none (nCx o (by omega)), w0.atL_ne (by omega),
      atL_none (es := (gQ.bo + 1, y1) :: entries y1) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil, List.nil_append]; rfl
  have sB : ∀ o, gF.bo ≤ o → o < gR.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) o = suresAt x1.laz o := fun o h0 h1 => by
    rw [hsW, atL_none (nCx o (by omega)),
      atL_none (es := (gQ.bo, y0) :: entries y0) (fun e he => by rcases hd0 e he with h | h <;> omega),
      w1.atL_ne (by omega)]
    simp only [List.nil_append]; rfl
  have sY : suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) gQ.bo = [x0.laz.sure] ∨ suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) gQ.bo = [Sure.bunt, x0.laz.sure] := by
    rw [hsW, atL_none (nCx gQ.bo (by omega)),
      atL_none (es := (gQ.bo + 1, y1) :: entries y1) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil, List.nil_append]
    exact w0.atL_self (fun e he => by have := la e he; omega)
  have sN : suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) (gQ.bo + 1) = [x1.laz.sure] ∨
      suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) (gQ.bo + 1) = [Sure.bunt, x1.laz.sure] := by
    rw [hsW, atL_none (nCx (gQ.bo + 1) (by omega)),
      atL_none (es := (gQ.bo, y0) :: entries y0) (fun e he => by rcases hd0 e he with h | h <;> omega)]
    simp only [List.nil_append]
    exact w1.atL_self (fun e he => by have := lb e he; omega)
  -- what the program gives the parts
  have core : ∀ (cf : Map (Nat × List Nat)) (cc : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ)
      (gul : Noun) (t : Trace) (s0 s : Noun) (st : σ),
      (∀ k, k < g9'.re → HoonMap.get cf k = HoonMap.get g9'.cond k) →
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned g0 g9' (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) s0 s) →
      HoonMap.get cc.blocks gC.bo = some ⟨[], [], Termin.hop xc.th⟩ ∧
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned gS gC xc.laz s0 s) ∧
      (∀ st' : σ, EntA lib O cc gul st' t ned g9'.re [x0.laz.sure] gQ.bo [] (Termin.hop x0.th) s0 s) ∧
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned gR gQ x0.laz s0 s) ∧
      (∀ st' : σ, EntA lib O cc gul st' t ned g9'.re [x1.laz.sure] (gQ.bo + 1) [] (Termin.hop x1.th) s0 s) ∧
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned { gF with id := gF.id + 1 } gR x1.laz s0 s) ∧
      HoonMap.get cc.blocks g0.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed u0.ned).map some, g0.bo + 2⟩⟩ ∧
      HoonMap.get cc.blocks (g0.bo + 1) = some ⟨[], [], Termin.hop ⟨(flattenNeed u1.ned).map some, g0.bo + 2⟩⟩ ∧
      HoonMap.get cc.blocks (g0.bo + 2) = some ⟨flattenNeed L.sure.ned, [], Termin.hop (jmp0 th.there)⟩ := by
    intro cf cc ned σ O gul t s0 s st hcf ag
    have hcfB : ∀ (gB : Gen Map), CondFresh gB g9' → ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k :=
      fun gB cfB k hk => (hcf k (Nat.lt_of_lt_of_le hk cfB.1)).trans (cfB.get_lt hk)
    have notLabF : ∀ o, o < gF.bo → o ∉ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond)).map Prod.fst := fun o h1 hm => by
      obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
      have := labW e he; omega
    have hcF : ∀ k, g0.bo ≤ k → k < gF.bo →
        HoonMap.get cc.blocks k = (HoonMap.get gF.blocks k).map (unproxyBlob cf) := fun k h0 h1 =>
      ((ag st).1 k h0 (by omega) (notLabF k h1)).trans (by rw [h9F k h1])
    have fixF : ∀ x, (g0.re ≤ x ∧ x < gF.re) → HoonMap.get cf x = Option.none := fun x hx =>
      (hcfB _ cfF9 x hx.2).trans (nkF x hx.1)
    have fork : ∀ (o : Nat) (x : NextL S) (st' : σ),
        o ∈ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond)).map Prod.fst → g0.bo ≤ o →
        HoonMap.get g9'.blocks o = some ⟨[], [], Termin.hop x.th⟩ → x.th.args = [] →
        (suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) o = [x.laz.sure] ∨ suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) o = [Sure.bunt, x.laz.sure]) →
        EntA lib O cc gul st' t ned g9'.re [x.laz.sure] o [] (Termin.hop x.th) s0 s := by
      intro o x st' hm hlo hb hxa hsu
      obtain ⟨B, th', hg, hE⟩ := (ag st').2 o hm hlo
      rw [hb] at hg
      simp only [Option.some.injEq, Blob.mk.injEq, Termin.hop.injEq, true_and] at hg
      obtain ⟨rfl, rfl⟩ := hg
      simp only [List.map_nil, renJmp_nil _ hxa] at hE
      refine hE.imp (fun A' hA => (hA.toOne ?_ ?_).toL)
      · rcases hsu with e | e <;> rw [e] <;> simp
      · rcases hsu with e | e <;> rw [e] <;> simp
    refine ⟨?_, fun st' => ?_, fun st' => fork gQ.bo x0 st' (List.mem_map_of_mem (in0 _ List.mem_cons_self))
        (by omega) h9y a0 sY,
      fun st' => ?_,
      fun st' => fork (gQ.bo + 1) x1 st' (List.mem_map_of_mem (in1 _ List.mem_cons_self)) (by omega) h9n a1 sN,
      fun st' => ?_, ?_, ?_, ?_⟩
    · have hn : gC.bo ∉ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond)).map Prod.fst := fun hm => by
        obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
        have := (labW e he).2; omega
      rw [(ag st).1 gC.bo (by omega) (by omega) hn, h9o]
      simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, renJmp_nil _ hxca]
    · exact AgreeGA.part (ag st') (by omega) (by omega) (by omega)
        (fun o h0 h1 => h9k o (by omega)) (fun e he => (lc e he).2) inC (fun o h0 h1 => sC o (by omega))
    · exact AgreeGA.part (ag st') (by omega) (by omega) (by omega)
        (fun o h0 h1 => h9Q o h1) (fun e he => (la e he).2) (fun e he => in0 e (w0.mem_of he)) sA
    · exact AgreeGA.part (ag st') (by show g0.bo ≤ gF.bo; omega) (by omega) (by omega)
        (fun o h0 h1 => h9R o h1) (fun e he => (lb e he).2) (fun e he => in1 e (w1.mem_of he)) sB
    · rw [hcF _ (Nat.le_refl _) (by omega), bk0, Option.map_some,
        unproxyBlob_fix fixF (blobIn_fin (f := Termin.hop _) (jmpIn_flatten fun x hx => r01 x (Or.inl hx)))]
    · rw [hcF _ (by omega) (by omega), bk1, Option.map_some,
        unproxyBlob_fix fixF (blobIn_fin (f := Termin.hop _) (jmpIn_flatten fun x hx => r01 x (Or.inr hx)))]
    · rw [hcF _ (by omega) (by omega), bk2, Option.map_some,
        unproxyBlob_fix (P := fun x => NMem L.sure.ned x)
          (b := ⟨flattenNeed L.sure.ned, [], Termin.hop (jmp0 th.there)⟩)
          (fun x hx => (hcfB g0 cf09 x (H.goal.sregs x hx)).trans (H.nc x hx))
          ⟨fun x hx => (mem_flatten _ x).mp hx, RegsIn.nil _, jmpIn_jmp0 _ _⟩]
  -- the keeps of the lazy blocks
  have kA : ∀ (ned : Need), (∀ y, NMem ned y → g9'.re ≤ y ∨ (y < g0.re ∧ ¬ NMem L.sure.ned y) ∨ (gS.re ≤ y ∧ y < gC.re)) → ∀ y,
      ((y < g0.re ∨ NMem ned y) ∧ ¬ NMem L.sure.ned y) →
      (NMem ned y ∨ y < g9'.re) ∧ ¬ NMem x0.laz.sure.ned y ∧ (y < gR.re ∨ NMem ned y) ∧ ¬ NMem u0.ned y ∧
        ¬ NMem L.sure.ned y := by
    intro ned hned y ⟨hy, hns⟩
    have hx0 : ∀ z, NMem x0.laz.sure.ned z → g0.re ≤ z ∧ z < gQ.re := fun z hz => by
      rcases Ra.regs z hz with e | e
      · have := r01 z (Or.inl e); omega
      · omega
    rcases hy with hy | hy
    · exact ⟨Or.inr (by omega), fun hm => by have := hx0 y hm; omega, Or.inl (by omega),
        fun hm => by have := (r01 y (Or.inl hm)).1; omega, hns⟩
    · exact ⟨Or.inl hy, fun hm => by have := hx0 y hm; rcases hned y hy with h | h | h <;> omega, Or.inr hy,
        fun hm => by have := r01 y (Or.inl hm); rcases hned y hy with h | h | h <;> omega, hns⟩
  have kB : ∀ (ned : Need), (∀ y, NMem ned y → g9'.re ≤ y ∨ (y < g0.re ∧ ¬ NMem L.sure.ned y) ∨ (gS.re ≤ y ∧ y < gC.re)) → ∀ y,
      ((y < g0.re ∨ NMem ned y) ∧ ¬ NMem L.sure.ned y) →
      (NMem ned y ∨ y < g9'.re) ∧ ¬ NMem x1.laz.sure.ned y ∧
        (y < ({ gF with id := gF.id + 1 } : Gen Map).re ∨ NMem ned y) ∧ ¬ NMem u1.ned y ∧
        ¬ NMem L.sure.ned y := by
    intro ned hned y ⟨hy, hns⟩
    have hx1 : ∀ z, NMem x1.laz.sure.ned z → g0.re ≤ z ∧ z < gR.re := fun z hz => by
      rcases Rb.regs z hz with e | e
      · have := r01 z (Or.inr e); omega
      · simp only at e; omega
    rcases hy with hy | hy
    · exact ⟨Or.inr (by omega), fun hm => by have := hx1 y hm; omega, Or.inl (by simp only; omega),
        fun hm => by have := (r01 y (Or.inr hm)).1; omega, hns⟩
    · exact ⟨Or.inl hy, fun hm => by have := hx1 y hm; rcases hned y hy with h | h | h <;> omega, Or.inr hy,
        fun hm => by have := r01 y (Or.inr hm); rcases hned y hy with h | h | h <;> omega, hns⟩
  -- the registers of the parts
  have raR : ∀ r, NMem x0.laz.sure.ned r → g0.re ≤ r ∧ r < gQ.re := fun r hr => by
    rcases Ra.regs r hr with e | e
    · have := r01 r (Or.inl e); omega
    · omega
  have rbR : ∀ r, NMem x1.laz.sure.ned r → g0.re ≤ r ∧ r < gR.re := fun r hr => by
    rcases Rb.regs r hr with e | e
    · have := r01 r (Or.inr e); omega
    · simp only at e; omega
  have raE : ∀ e ∈ entries x0.laz, ∀ r, NMem e.2.sure.ned r → g0.re ≤ r ∧ r < gQ.re := fun e he r hr => by
    rcases (Ra.eregs e he).2 r hr with ⟨e0, he0, _⟩ | e | e
    · simp [entries_ofSure] at he0
    · have := r01 r (Or.inl e); omega
    · omega
  have rbE : ∀ e ∈ entries x1.laz, ∀ r, NMem e.2.sure.ned r → g0.re ≤ r ∧ r < gR.re := fun e he r hr => by
    rcases (Rb.eregs e he).2 r hr with ⟨e0, he0, _⟩ | e | e
    · simp [entries_ofSure] at he0
    · have := r01 r (Or.inr e); omega
    · simp only at e; omega
  have cRegs : ∀ r, NMem xc.laz.sure.ned r → gS.re ≤ r ∧ r < gC.re := fun r hr =>
    (Rc.regs r hr).resolve_left (fun e => e)
  have cE : ∀ e ∈ entries xc.laz, ∀ r, NMem e.2.sure.ned r → gS.re ≤ r ∧ r < gC.re := fun e he r hr =>
    ⟨((Rc.eregs e he).2 r hr).1.resolve_left (fun e => e), ((Rc.eregs e he).2 r hr).2⟩
  have eRegs : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond), ∀ r, NMem e.2.sure.ned r → g0.re ≤ r ∧ r < gC.re := fun e he r hr => by
    rcases memK e he with h' | h' | h'
    · have := cE e h' r hr; omega
    · rcases w0.cases e h' with ⟨-, hb⟩ | rfl | h'
      · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
      · have := raR r hr; omega
      · have := raE e h' r hr; omega
    · rcases w1.cases e h' with ⟨-, hb⟩ | rfl | h'
      · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
      · have := rbR r hr; omega
      · have := rbE e h' r hr; omega
  have lu9 : Raw.LabUniq (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨n1, n2⟩ := luc (0, xc.laz) List.mem_cons_self
      refine ⟨n1, ?_⟩
      show ((xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]).map (·.1.1)).Nodup
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨n2, by simp, fun x hx y hy => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      rw [hy]; exact hap e he
    · rcases memK e he with h | h | h
      · exact luc e (List.mem_cons_of_mem _ h)
      · exact (w0.res Resa.lu Resa.cl Resa.ecl (fun r h => (raR r h).2) (fun e he r h => (raE e he r h).2) e h).1
      · exact (w1.res Resb.lu Resb.cl Resb.ecl (fun r h => (rbR r h).2) (fun e he r h => (rbE e he r h).2) e h).1
  have RR : RunOKGen lib N P f L th noWit false g0 g9' ⟨mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond, jmp0 gC.bo⟩ ∧
      ResG (Map := Map) L g0 g9' (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) := by
    refine ⟨
      { re := by omega
        bo := by omega
        drop := E09.2.2.1
        keep := fun o ho _ => E09.2.2.2 o ho
        grow := G09.toG
        cfr := cf09
        lo := by simp only [jmp0]; omega
        hi := by simp only [jmp0]; omega
        ent := Or.inl ⟨⟨[], [], Termin.hop xc.th⟩, h9o, rfl, rfl⟩
        regs := fun r hr => Or.inr (by have := cRegs r hr; omega)
        dist := Rc.dist
        eregs := ?_
        labs := ?_
        labDisj := ?_
        dreg := fun s v d w r hq hr => by simp only [noWit] at hq; subst hq; exact hr.elim
        ncond := fun r hr => by rw [hc9]; exact Rc.ncond r hr
        econd := ?_
        fronts := fun e he => absurd he (by simp [hL])
        nec := ?_
        front := fun a ha => absurd ha (by simp [hL])
        sem := ?_
        semB := ?_ }, ⟨lu9, cl9, ?_, ?_, ?_⟩⟩
    · -- eregs
      intro e he
      refine ⟨?_, fun r hr => Or.inr (Or.inr (by have := eRegs e he r hr; omega))⟩
      rcases memK e he with h' | h' | h'
      · exact (Rc.eregs e h').1
      · rcases w0.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb]; trivial
        · exact Ra.dist
        · exact (Ra.eregs e h').1
      · rcases w1.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb]; trivial
        · exact Rb.dist
        · exact (Rb.eregs e h').1
    · -- labs
      intro e he
      rcases memK e he with h' | h' | h'
      · obtain ⟨_, _, B, th', hth'⟩ := Rc.labs e h'
        have := lc e h'
        exact ⟨Or.inr ⟨by omega, by omega⟩, B, th', (h9k _ (by omega)).trans hth'⟩
      · rcases w0.cases e h' with ⟨hy, -⟩ | rfl | h'
        · rw [hy]; exact ⟨Or.inr ⟨by omega, by omega⟩, [], x0.th, h9y⟩
        · exact ⟨Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩, [], x0.th, h9y⟩
        · obtain ⟨_, B, th', hth'⟩ := Ra.labs e h'
          have := la e h'
          exact ⟨Or.inr ⟨by omega, by omega⟩, B, th', (h9Q _ this.2).trans hth'⟩
      · rcases w1.cases e h' with ⟨hy, -⟩ | rfl | h'
        · rw [hy]; exact ⟨Or.inr ⟨by omega, by omega⟩, [], x1.th, h9n⟩
        · exact ⟨Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩, [], x1.th, h9n⟩
        · obtain ⟨_, B, th', hth'⟩ := Rb.labs e h'
          have := lb e h'
          exact ⟨Or.inr ⟨by omega, by omega⟩, B, th', (h9R _ this.2).trans hth'⟩
    · -- labDisj
      unfold LabDisj
      rw [en]
      refine pairwise_apart Rc.labDisj
        (pairwise_apart (w0.pairwise Ra.labDisj (fun e he => by have := la e he; omega))
          (w1.pairwise Rb.labDisj (fun e he => by have := lb e he; omega))
          (fun e he e' he' => by rcases hd0 e he with h | h <;> rcases hd1 e' he' with h' | h' <;> omega))
        (fun e he e' he' => by
          have := lc e he
          rcases List.mem_append.mp he' with h | h
          · rcases hd0 e' h with h' | h' <;> omega
          · rcases hd1 e' h with h' | h' <;> omega)
    · -- econd
      intro e he r hr
      have := eRegs e he r hr
      rcases memK e he with h' | h' | h'
      · rw [hc9]; exact Rc.econd e h' r hr
      · rcases w0.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
        · rw [cfQ9.get_lt (raR r hr).2]; exact Ra.ncond r hr
        · rw [cfQ9.get_lt (raE e h' r hr).2]; exact Ra.econd e h' r hr
      · rcases w1.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
        · rw [cfR9.get_lt (rbR r hr).2]; exact Rb.ncond r hr
        · rw [cfR9.get_lt (rbE e h' r hr).2]; exact Rb.econd e h' r hr
    · -- nec
      intro s hs hfs
      have fo' : ¬ FitsS xc.laz.sure s := fun f => hfs ⟨f.1, (looks_uni_empty _ _).mpr f.2⟩
      obtain ⟨N1, N2⟩ := Rc.nec s hs fo'
      refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
      · obtain ⟨n', hn', rb, hb, hcase⟩ := M.fwd hs hm
        have e2 : rb = Tone.two tm := by
          rcases N1 gul n' tm rb hb with e | ⟨p, _, hp⟩
          · exact e
          · exact hp.elim
        subst e2
        rcases hcase with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨p, e, _⟩
        · exact Or.inl e
        · cases e
        · cases e
        · cases e
      · obtain ⟨rb, hb, hbad⟩ := N2 gul tm
        have e2 : rb = Tone.two tm := by
          rcases hbad with e | ⟨p, _, hp⟩
          · exact e
          · exact hp.elim
        subst e2
        exact ⟨_, (M.bwd hs hb).1 (fun _ e => by cases e), Or.inl rfl⟩
    · -- forward
      intro cf hcf cc ned σ Inv ν O n gul hN hSt hFw st t tm s0 s r hI htr hs hm ag hned regs hh hn
      have hned2 : ∀ y, NMem ned y → g9'.re ≤ y ∨ (y < g0.re ∧ ¬ NMem L.sure.ned y) ∨
          (gS.re ≤ y ∧ y < gC.re ∧ SuOf xc.laz y) := fun y hy => by
        rcases hned y hy with h | h | h
        · exact Or.inl h
        · have hm : NMem xc.laz.sure.ned y := h.mem
          have := (Rc.regs y hm).resolve_left (fun e => e)
          exact Or.inr (Or.inr ⟨this.1, this.2, h.to hm⟩)
        · exact Or.inr (Or.inl ⟨h.1, fun hm => h.2 (Or.inl hm)⟩)
      have hned2' : ∀ y, NMem ned y → g9'.re ≤ y ∨ (y < g0.re ∧ ¬ NMem L.sure.ned y) ∨
          (gS.re ≤ y ∧ y < gC.re) := fun y hy => (hned2 y hy).imp id (fun h => h.imp id (fun h => ⟨h.1, h.2.1⟩))
      have hkO : ∀ x, KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x →
          (x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x := fun x hx =>
        hx.elim id (fun h => ⟨Or.inr h.1, fun hm => by
          rcases hned2 x h.1 with h' | h' | h'
          · have := H.goal.sregs x hm; omega
          · exact h'.2 hm
          · have := H.goal.sregs x hm; omega⟩)
      refine GoalSemCMD.mono (K := fun x => (x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x)
        hkO (fun _ _ _ h => h) (goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) ?_)
      obtain ⟨hc3, -, yesB, -, nuhB, -, hob0, hob1, hbarg⟩ := core cf cc ned σ O gul t s0 s st hcf (fun st' => ag st' t)
      have agC : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gS gC xc.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.1 st'
      have agA : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gR gQ x0.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.1 st'
      have agB : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned { gF with id := gF.id + 1 } gR x1.laz
          s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.2.2.1 st'
      have hcf3 : ∀ k, k < gC.re → HoonMap.get cf k = HoonMap.get gC.cond k := fun k hk =>
        (hcf k (by omega)).trans (by rw [hc9])
      have hcfQ : ∀ k, k < gQ.re → HoonMap.get cf k = HoonMap.get gQ.cond k := fun k hk =>
        (hcf k (by omega)).trans (cfQ9.get_lt hk)
      have hcfR : ∀ k, k < gR.re → HoonMap.get cf k = HoonMap.get gR.cond k := fun k hk =>
        (hcf k (by omega)).trans (cfR9.get_lt hk)
      obtain ⟨n', hn', rb, hb, hcase⟩ := M.fwd hs hm
      have Gc := Rc.sem cf hcf3 cc ned σ Inv ν O n' gul hN hSt (oracleFwd_le hFw (hn')) st t tm s0 s rb
        hI htr hs hb agC (fun x hx => (hned2 x hx).elim (fun h => Or.inl (by omega)) (fun h => h.elim
          (fun h => Or.inr (Or.inr ⟨by omega, fun e => e⟩)) (fun h => Or.inr (Or.inl h.2.2)))) regs ⟨hh.1, (looks_uni_empty _ _).mp hh.2⟩ hn
      have e0 : goJ lib O cc gul st regs t (jmp0 gC.bo) = goJ lib O cc gul st regs t xc.th := by
        rw [goJ_jmp0 _ _ _ _ hc3, execBlob_hop]
      have kc : ∀ (regs' : Map (Option Noun)), (∀ x, KeepN gS.re (SuOf xc.laz)
          (GMem (CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) : CGoal S)) ned x →
          SkaModel.read x regs' = SkaModel.read x regs) → ∀ x, ((x < g0.re ∨ NMem ned x) ∧
          ¬ NMem L.sure.ned x) → SkaModel.read x regs' = SkaModel.read x regs :=
        fun regs' k2 x hx => k2 x (KeepN.old ⟨hx.1.elim (fun h => Or.inl (by omega)) Or.inr, fun e => e⟩)
      rcases hcase with ⟨hnz, hrr⟩ | ⟨rfl, ha⟩ | ⟨rfl, hb'⟩ | ⟨p, rfl, h0, h1, rfl⟩
      · rw [hrr]
        cases rb with
        | zero q => exact absurd rfl (hnz q)
        | one q => exact returnsC_step (Needs.le_refl _) e0 Gc
        | two q => exact returnsC_step (Needs.le_refl _) e0 Gc
      · obtain ⟨G0, -, -⟩ := Gc
        obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G0 rfl
        exact goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r
          (sixBrG_fwd Ra (fun y hy => by have := (r01 y (Or.inl hy)).2; omega) hN hSt
            (oracleFwd_le hFw (hn')) hcfQ (by omega) (fun y hy => (hned2 y hy).elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h =>
              Or.inr ⟨by omega, fun hm => by have := (r01 y (Or.inl hm)).1; omega⟩) (fun h => Or.inl (by omega)))) hs yesB agA H.ta H.goal.dist hbarg hob0 l0 cp0
            ujs0 (kA ned hned2') hI' (frames_mono hν htr)
            (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn) ha)
      · obtain ⟨-, G1, -⟩ := Gc
        obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G1 rfl
        exact goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r
          (sixBrG_fwd Rb (fun y hy => (r01 y (Or.inr hy)).2) hN hSt
            (oracleFwd_le hFw (hn')) hcfR (by omega) (fun y hy => (hned2 y hy).elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h =>
              Or.inr ⟨by simp only; omega, fun hm => by have := (r01 y (Or.inr hm)).1; omega⟩) (fun h => Or.inl (by omega)))) hs nuhB agB H.ta H.goal.dist hbarg hob1 l1 cp1
            ujs1 (kB ned hned2') hI' (frames_mono hν htr)
            (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn) hb')
      · obtain ⟨-, -, G2⟩ := Gc
        exact returnsC_step (Needs.le_refl _) e0 (G2 h0 h1)
    · -- backward
      intro cf hcf cc ned σ Inv ν O gul hN hSt hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
      have hned2 : ∀ y, NMem ned y → g9'.re ≤ y ∨ (y < g0.re ∧ ¬ NMem L.sure.ned y) ∨
          (gS.re ≤ y ∧ y < gC.re ∧ SuOf xc.laz y) := fun y hy => by
        rcases hned y hy with h | h | h
        · exact Or.inl h
        · have hm : NMem xc.laz.sure.ned y := h.mem
          have := (Rc.regs y hm).resolve_left (fun e => e)
          exact Or.inr (Or.inr ⟨this.1, this.2, h.to hm⟩)
        · exact Or.inr (Or.inl ⟨h.1, fun hm => h.2 (Or.inl hm)⟩)
      have hned2' : ∀ y, NMem ned y → g9'.re ≤ y ∨ (y < g0.re ∧ ¬ NMem L.sure.ned y) ∨
          (gS.re ≤ y ∧ y < gC.re) := fun y hy => (hned2 y hy).imp id (fun h => h.imp id (fun h => ⟨h.1, h.2.1⟩))
      have hkO : ∀ x, KeepN g0.re (SuOf nex.laz) (fun x => NMem L.sure.ned x) ned x →
          (x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x := fun x hx =>
        hx.elim id (fun h => ⟨Or.inr h.1, fun hm => by
          rcases hned2 x h.1 with h' | h' | h'
          · have := H.goal.sregs x hm; omega
          · exact h'.2 hm
          · have := H.goal.sregs x hm; omega⟩)
      obtain ⟨hc3, -, yesB, -, nuhB, -, hob0, hob1, hbarg⟩ := core cf cc ned σ O gul t s0 s st hcf (fun st' => ag st' t)
      have agC : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gS gC xc.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.1 st'
      have agA : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gR gQ x0.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.1 st'
      have agB : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned { gF with id := gF.id + 1 } gR x1.laz
          s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.2.2.1 st'
      have hcf3 : ∀ k, k < gC.re → HoonMap.get cf k = HoonMap.get gC.cond k := fun k hk =>
        (hcf k (by omega)).trans (by rw [hc9])
      have hcfQ : ∀ k, k < gQ.re → HoonMap.get cf k = HoonMap.get gQ.cond k := fun k hk =>
        (hcf k (by omega)).trans (cfQ9.get_lt hk)
      have hcfR : ∀ k, k < gR.re → HoonMap.get cf k = HoonMap.get gR.cond k := fun k hk =>
        (hcf k (by omega)).trans (cfR9.get_lt hk)
      have e0 : goJ lib O cc gul st regs t (jmp0 gC.bo) = goJ lib O cc gul st regs t xc.th := by
        rw [goJ_jmp0 _ _ _ _ hc3, execBlob_hop]
      have kc : ∀ (regs' : Map (Option Noun)), (∀ x, KeepN gS.re (SuOf xc.laz)
          (GMem (CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) : CGoal S)) ned x →
          SkaModel.read x regs' = SkaModel.read x regs) → ∀ x, ((x < g0.re ∨ NMem ned x) ∧
          ¬ NMem L.sure.ned x) → SkaModel.read x regs' = SkaModel.read x regs :=
        fun regs' k2 x hx => k2 x (KeepN.old ⟨hx.1.elim (fun h => Or.inl (by omega)) Or.inr, fun e => e⟩)
      obtain ⟨rb, hmb, Gc⟩ := Rc.semB cf hcf3 cc ned σ Inv ν O gul hN hSt hB st t tm s0 s hI htr hs agC
        (fun x hx => (hned2 x hx).elim (fun h => Or.inl (by omega)) (fun h => h.elim
          (fun h => Or.inr (Or.inr ⟨by omega, fun e => e⟩)) (fun h => Or.inr (Or.inl h.2.2)))) regs ⟨hh.1, (looks_uni_empty _ _).mp hh.2⟩ hn res
        (e0.symm.trans hres)
      have MB := M.bwd hs hmb
      suffices hG : ∃ r, Mink lib gul tm s f r ∧
          GoalSemCM lib O cc gul Inv ν (fun x => (x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x) st regs t tm
            (jmp0 gC.bo) (CGoal.next L.sure th) r by
        obtain ⟨r, hr, G⟩ := hG
        exact ⟨r, hr, GoalSemCMD.mono hkO (fun _ _ _ h => h)
          (goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) G)⟩
      cases rb with
      | zero p =>
        by_cases h0 : p = A 0
        · subst h0
          obtain ⟨G0, -, -⟩ := Gc
          obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G0 rfl
          obtain ⟨r, hr, G⟩ := sixBrG_bwd Ra (fun y hy => by have := (r01 y (Or.inl hy)).2; omega) hN hSt hB hcfQ
            (by omega) (fun y hy => (hned2 y hy).elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h =>
              Or.inr ⟨by omega, fun hm => by have := (r01 y (Or.inl hm)).1; omega⟩) (fun h => Or.inl (by omega)))) hs yesB agA H.ta H.goal.dist hbarg hob0 l0 cp0 ujs0 (kA ned hned2') hI'
            (frames_mono hν htr) (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn)
            ((e0.trans e2).symm.trans hres)
          exact ⟨r, MB.2.1 r rfl hr, goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r G⟩
        · by_cases h1 : p = A 1
          · subst h1
            obtain ⟨-, G1, -⟩ := Gc
            obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G1 rfl
            obtain ⟨r, hr, G⟩ := sixBrG_bwd Rb (fun y hy => (r01 y (Or.inr hy)).2) hN hSt hB hcfR
              (by omega) (fun y hy => (hned2 y hy).elim (fun h => Or.inl (by omega)) (fun h => h.elim (fun h =>
              Or.inr ⟨by simp only; omega, fun hm => by have := (r01 y (Or.inr hm)).1; omega⟩) (fun h => Or.inl (by omega)))) hs nuhB agB H.ta H.goal.dist hbarg hob1 l1 cp1 ujs1 (kB ned hned2') hI'
              (frames_mono hν htr) (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn)
              ((e0.trans e2).symm.trans hres)
            exact ⟨r, MB.2.2.1 r rfl hr, goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r G⟩
          · obtain ⟨-, -, G2⟩ := Gc
            exact ⟨_, MB.2.2.2 p rfl h0 h1, returnsC_step (Needs.le_refl _) e0 (G2 h0 h1)⟩
      | one q => exact ⟨_, MB.1 (fun _ e => by cases e), returnsC_step (Needs.le_refl _) e0 Gc⟩
      | two q => exact ⟨_, MB.1 (fun _ e => by cases e), returnsC_step (Needs.le_refl _) e0 Gc⟩
    · -- ecl
      intro e he
      rcases memK e he with h' | h' | h'
      · exact eclc e h'
      · rcases w0.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb]; simp [Sure.bunt, Clean]
        · exact Resa.cl
        · exact Resa.ecl e h'
      · rcases w1.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb]; simp [Sure.bunt, Clean]
        · exact Resb.cl
        · exact Resb.ecl e h'
    · -- sa
      intro e he r hr hr'
      have := cRegs r hr'
      rcases memK e he with h' | h' | h'
      · exact sac e h' r hr hr'
      · rcases w0.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
        · have := raR r hr; omega
        · have := raE e h' r hr; omega
      · rcases w1.cases e h' with ⟨-, hb⟩ | rfl | h'
        · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
        · have := rbR r hr; omega
        · have := rbE e h' r hr; omega
    · -- eat
      intro e he r hr
      exact Or.inr (Or.inr (by have := eRegs e he r hr; omega))
  -- the end of the run: the fork small or big
  have hT := sixNextSimpleC_tail h hF hR hQ hS hw hC
  rw [softLess_noSoft] at hT
  cases hbg : lazyBig (mk (Sure.bunt : Sure S) [((gQ.bo, y0), (gQ.bo + 1, y1))] [])
  · -- small: `+copy` of the test with the fork
    rw [hbg] at hT
    simp only [Bool.not_false, ↓reduceIte] at hT
    have e := hT.symm.trans hcp9
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨noWit, RR.1, G09, RR.2, Tall, Ecp⟩
  · -- big: `+lazy-shut` runs `+kern` on the fork, `+copy` adds its register
    rw [hbg] at hT
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hT
    have h12 := bind_eq_of (emit_apply ⟨[], [], Termin.hop xc.th⟩ gC) hT
    obtain ⟨lz', gL, hL', h13⟩ := bind_some h12
    unfold lazyShut at hL'
    rw [softLess_noSoft, hbg] at hL'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL'
    obtain ⟨rk, gK, hK, hP⟩ := bind_some hL'
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have hEE : entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, y0), (gQ.bo + 1, y1))]) xc.laz.bond) = entries xc.laz ++
        entries (mk (Sure.bunt : Sure S) [((gQ.bo, y0), (gQ.bo + 1, y1))] []) := by
      rw [en, entries_six]
    have hXl : ∀ e ∈ entries xc.laz,
        e.1 ∉ (entries (mk (Sure.bunt : Sure S) [((gQ.bo, y0), (gQ.bo + 1, y1))] [])).map Prod.fst :=
      fun e he hm => by
        obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
        have := lc e he
        rw [entries_six] at he'
        rcases List.mem_append.mp he' with h' | h'
        · rcases hd0 e' h' with h'' | h'' <;> omega
        · rcases hd1 e' h' with h'' | h'' <;> omega
    have cbC : CondBelow gC := Rc.cfr.below cbS
    have cbE : CondBelow (gC.emitted ⟨[], [], Termin.hop xc.th⟩) := fun k hk => by
      rw [emitted_cond] at hk; rw [emitted_re]; exact cbC k hk
    have hs1 : ∀ x, NMem xc.laz.sure.ned x → g0.re ≤ x ∧ x < (gC.emitted ⟨[], [], Termin.hop xc.th⟩).re := by
      intro x hx
      have e1 := (cRegs x hx).1
      have e2 := EQS.1
      have e3 := ERa.1
      have e4 := ERb.1
      have e5 := EF.1
      have e6 := EF'.1
      simp only at e4 e5 e6
      refine ⟨by omega, ?_⟩
      rw [emitted_re]; exact (cRegs x hx).2
    obtain ⟨RB, GB, ResB, -, TB⟩ := runOKGen_shut RR.1 rfl hEE hXl G09 hL (fun x hx => H.goal.sregs x hx) cxc
      luc eclc RR.2.sa hs1 hadd dE cbE (GE.up uC) hK h13
    obtain ⟨TB1, EB⟩ := TB region Ecp
    exact ⟨noWit, RB, GB, ResB, Tall.trans TB1, EB⟩

end Comp
end SkaModel
end Formalization
