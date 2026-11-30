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
tag clause), the test (call-free, `%6`-free: `GenFrag`) runs under
`%pick yes nuh` and `+copy` puts the plain fork `[[yes x0] [nuh x1]]` in front
of the test's result (`+past-fork` of a pure test is the identity).

* `genFrag_frag`, `genFrag_sixCount`, `TagCS.mono`, `premG_ofSure`.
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
* **`runOKGen_shut`**: a run whose lazy result is too big, behind
  `+lazy-shut` (`+kern` fills the lazy blocks from one register `r` through
  proxies) and `+copy` (adds `r` to the sure part), is in `RunOKGen` with no
  entry: its own `sem` is taken with the input need `[ned r]` for `[s0 s]`,
  the kern's ops filling each lazy block from `r` (`kernFillL`).
* **`closed0_n6_ent`**: `%6` at an entry-free goal is in `NextGC0`, with the
  test in `GenFrag` and the branches in `NextGC0`: when the fork is small
  the result is `+copy` of the test with the fork, when it is big
  `runOKGen_shut` of that same run.  `closed0_n6 : Closed0N6`,
  `doneGS_frag0` (`Frag0` under `%done` when its `%done` spine has no `%6`,
  `SixAtDone`), and **`contract_frag0_of6`**: the contract on `Frag0` at
  every root but a `%6` (or a `[7 p q]` whose `q` is one), no premise.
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
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → lo ≤ y) {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, ∃ A, HoonMap.get cc.blocks o = some ⟨[], A, Termin.hop x.th⟩ ∧
      FillSem lib O cc gul st' t ned lo x.laz.sure A s0 s)
    (ag : ∀ (st' : σ) (t' : Trace), AgreeG lib O cc gul st' t' cf ned gA gB x.laz s0 s)
    {sur : Sure S} {th : Jmp} (hth : th.args = []) (dsur : Distinct sur.ned) {barg : Nat}
    (hbarg : HoonMap.get cc.blocks barg = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 th.there)⟩)
    (hob : HoonMap.get cc.blocks ob = some ⟨[], [], Termin.hop ⟨(flattenNeed u.ned).map some, barg⟩⟩)
    (hl : u.lok = sur.lok) (hcp : NCopy sur.ned u.ned) (ujs : ∀ y, NMem u.ned y → ¬ NMem sur.ned y)
    {K : Nat → Prop} (hK : ∀ y, K y → (NMem ned y ∨ y < lo) ∧ ¬ NMem x.laz.sure.ned y ∧
      (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y ∧ ¬ NMem sur.ned y)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {r : Tone} (hm : minkF lib gul n tm s f = some r) :
    GoalSemCM lib O cc gul Inv ν K st R2 t tm (jmp0 o) (CGoal.next sur th) r := by
  obtain ⟨A, hcb, hFl⟩ := hblk st
  have e0 : goJ lib O cc gul st R2 t (jmp0 o) = execBlob lib O cc gul st R2 t ⟨[], A, Termin.hop x.th⟩ [] :=
    goJ_jmp0 _ _ _ _ hcb
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := hned y hy; have := Rx.re
    rcases Rx.regs y hy' with e | e
    · have := hu y e; omega
    · omega
  have fitsIff : ∀ p, FitsS u p ↔ FitsS sur p := fun p => by simp only [FitsS, hl, hcp.fits p]
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (fillSem_runK hFl hR2 x.th).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    have G : GoalSemCM lib O cc gul Inv ν (fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y) st R3 t tm x.th
        (CGoal.next u (jmp0 ob)) r :=
      goalSemCMD_toCM (Rx.sem cf hcf cc ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag
        (fun y hy => Nat.le_trans hlo (hned y hy)) R3 hh3 hn3)
    exact goalSemCM_step (Needs.le_refl _) (fun y hy => k3 y (hK y hy).1 (hK y hy).2.1) (e0.trans e3) _ r
      (goalSemCM_forkN hth dsur hbarg hob hl hcp ujs
        (K' := fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y)
        (fun y hy => ⟨⟨(hK y hy).2.2.1, (hK y hy).2.2.2.1⟩, (hK y hy).2.2.2.2⟩) G)
  · have crash := e0.trans ((fillSem_runK hFl hR2 x.th).2 fi)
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
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → lo ≤ y) {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, ∃ A, HoonMap.get cc.blocks o = some ⟨[], A, Termin.hop x.th⟩ ∧
      FillSem lib O cc gul st' t ned lo x.laz.sure A s0 s)
    (ag : ∀ (st' : σ) (t' : Trace), AgreeG lib O cc gul st' t' cf ned gA gB x.laz s0 s)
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
  obtain ⟨A, hcb, hFl⟩ := hblk st
  have e0 : goJ lib O cc gul st R2 t (jmp0 o) = execBlob lib O cc gul st R2 t ⟨[], A, Termin.hop x.th⟩ [] :=
    goJ_jmp0 _ _ _ _ hcb
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := hned y hy; have := Rx.re
    rcases Rx.regs y hy' with e | e
    · have := hu y e; omega
    · omega
  have fitsIff : ∀ p, FitsS u p ↔ FitsS sur p := fun p => by simp only [FitsS, hl, hcp.fits p]
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (fillSem_runK hFl hR2 x.th).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    obtain ⟨r, hr, G0⟩ := Rx.semB cf hcf cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag
      (fun y hy => Nat.le_trans hlo (hned y hy)) R3 hh3 hn3 res ((e0.trans e3).symm.trans hres)
    have G : GoalSemCM lib O cc gul Inv ν (fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y) st R3 t tm x.th
        (CGoal.next u (jmp0 ob)) r := goalSemCMD_toCM G0
    exact ⟨r, hr, goalSemCM_step (Needs.le_refl _) (fun y hy => k3 y (hK y hy).1 (hK y hy).2.1) (e0.trans e3) _ r
      (goalSemCM_forkN hth dsur hbarg hob hl hcp ujs
        (K' := fun y => (y < gA.re ∨ NMem ned y) ∧ ¬ NMem u.ned y)
        (fun y hy => ⟨⟨(hK y hy).2.2.1, (hK y hy).2.2.2.1⟩, (hK y hy).2.2.2.2⟩) G)⟩
  · have crash := e0.trans ((fillSem_runK hFl hR2 x.th).2 fi)
    obtain ⟨r, hr, hb⟩ := (Rx.nec s hs fi).2 gul tm
    refine ⟨r, hr, ?_⟩
    rcases hb with rfl | ⟨p, rfl, hp⟩
    · exact ⟨Tone.two t, st, hI, Needs.le_refl _, crash, ToneRel.two htr⟩
    · exact ⟨fun fp => absurd ((fitsIff p).mpr fp) hp,
        fun _ => ⟨Tone.two t, st, hI, Needs.le_refl _, crash, ToneRel.two htr⟩⟩

end Blk

/-! ## The fork past `+lazy-max`: `+lazy-shut` behind the run -/

/-- **The gate of `+kern` does nothing on a need that asks nothing.** -/
theorem kernGate_bunt (r o oL : Nat) (g : Gen Map) :
    (kernGate r o oL (Sure.bunt : Sure S) : CM Map Unit) g = some ((), g) := by
  unfold kernGate
  rw [bind_apply, sureRequireLook_bunt]
  simp [pure_apply]

/-- **`+kern` on a lazy need whose sure part asks nothing**: the walk over
the entries only, the block `o` untouched (`kern_specL` without the root). -/
theorem kern_specBunt {o : Nat} {F : List (ForkE S)} {B : List (Nat × Lazy S)} {g g' : Gen Map} {r : Nat}
    (h : kern o (mk Sure.bunt F B) g = some (r, g')) (hd : g.drop = false) (hI : CondBelow g) :
    r = g.re ∧ WalkOKL (ProxyFor r) (KernPW (S := S) (Map := Map) r) { g with re := g.re + 1 } g'
      (entries (mk Sure.bunt F B : Lazy S)) := by
  obtain ⟨rfl, h3⟩ := kern_walk h hd
  have hI1 : CondBelow ({ g with re := g.re + 1 } : Gen Map) := fun k hk => by
    have := hI k hk; simp only; omega
  refine ⟨rfl, ?_⟩
  unfold walkLazy at h3
  rw [bind_apply, kernGate_bunt, Option.bind_some] at h3
  split at h3
  · rename_i hfb
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
    obtain ⟨rfl, rfl⟩ := hfb
    have h' : some ((), ({ g with re := g.re + 1 } : Gen Map)) = some ((), g') := h3
    cases h'
    have e : entries (mk (Sure.bunt : Sure S) [] [] : Lazy S) = [] := by simp [entries, bondEntries, forkEntries]
    rw [e]; exact WalkOKL.nil (ProxyFor.refl g.re) _ _
  · obtain ⟨u2, g2, h2, h4⟩ := bind_some h3
    have WF := walkForks_okL (ProxyFor.refl g.re) (fun _ _ _ a b => ProxyFor.trans a b)
      (fun _ _ h _ hk => ProxyFor.get_lt h hk) (fun _ _ h hb => h.1.below hb) (kernPW_mono g.re)
      (kernGate_okW g.re o) F _ g2 h2 hd hI1
    have WB := walkBonds_okL (ProxyFor.refl g.re) (fun _ _ _ a b => ProxyFor.trans a b)
      (fun _ _ h _ hk => ProxyFor.get_lt h hk) (fun _ _ h hb => h.1.below hb) (kernPW_mono g.re)
      (kernGate_okW g.re o) B g2 g' h4 (WF.drop.trans hd) (WF.cnd.1.below hI1)
    refine (WalkOKL.trans (C := ProxyFor g.re) (fun _ _ _ a b => ProxyFor.trans a b)
      (fun _ _ h _ hk => ProxyFor.get_lt h hk) (kernPW_mono g.re) WF WB).perm ?_
    simp only [entries]
    exact List.perm_append_comm

/-- **A walk that puts ops in front of lazy blocks grows the state**, the
blocks at its labels being `[[] B fin]`. -/
theorem WalkOKL.growU {C : Gen Map → Gen Map → Prop}
    {P : Map (Nat × List Nat) → Nat → Nat → Nat → Sure S → List Pole → Prop} {g g' : Gen Map}
    {es : List (Nat × Lazy S)} (W : WalkOKL C P g g' es)
    (hb : ∀ e ∈ es, ∃ B fin, HoonMap.get g.blocks e.1 = some ⟨[], B, fin⟩) : GrowU g g' := by
  have key : ∀ k, (HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∨
      ∃ B fin A, HoonMap.get g.blocks k = some ⟨[], B, fin⟩ ∧ HoonMap.get g'.blocks k = some ⟨[], A, fin⟩ := by
    intro k
    by_cases hm : k ∈ es.map Prod.fst
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨B, fin, hB⟩ := hb e he
      obtain ⟨As, hA, -, -⟩ := W.at_ e.1
      exact Or.inr ⟨B, fin, _, hB, hA B fin hB⟩
    · exact Or.inl (W.other k hm)
  refine ⟨Nat.le_of_eq W.bo.symm, W.drop, fun k b _ h => ?_, fun k b' h => ?_⟩
  · rcases key k with e | ⟨B, fin, A, h1, h2⟩
    · exact ⟨b, e.trans h, rfl, rfl⟩
    · rw [h1] at h; cases h; exact ⟨_, h2, rfl, rfl⟩
  · rcases key k with e | ⟨B, fin, A, h1, h2⟩
    · exact Or.inl ⟨b', e.symm.trans h, rfl, rfl⟩
    · rw [h2] at h; cases h; exact Or.inl ⟨_, h1, rfl, rfl⟩

/-- **`+kern` adds keys with the tags of the lazy blocks of the need.** -/
theorem kern_tagCS {R : List Nat} {o : Nat} {laz : Lazy S} {g g' : Gen Map} {r : Nat}
    (h : kern o laz g = some (r, g')) (hd : g.drop = false) (he : ∀ e ∈ entries laz, TagOK R g e.1) :
    TagCS R g g' := by
  obtain ⟨rfl, h3⟩ := kern_walk h hd
  have s3 : StepTag R g { g with re := g.re + 1 } := StepTag.of_k KC.re' KT.re' KD.re' (re_apply g)
  exact TagCS.of_st (s3.trans (walkLazy_tag (kernGate_tag R g.re o) o laz _ g' h3 (Or.inl rfl)
    (fun e hm => (he e hm).st s3)))

/-- **The block of `+copy`**: its ops, on registers of the two needs or
fresh ones, in front of the hop; and the copy grows the state. -/
theorem copy_blk {first : Next S} {second : Sure S} {g g' : Gen Map} {nex : Next S}
    (h : copy first second g = some (nex, g')) (hd : g.drop = false) (h1 : NB g.re first.laz.ned)
    (h2 : NB g.re second.ned) (hj : JumpsBelow (Termin.hop first.th) g.bo) (hu : UpBelow g) :
    (∃ A, HoonMap.get g'.blocks g.bo = some ⟨[], A, Termin.hop first.th⟩ ∧
      RegsIn (fun y => NMem first.laz.ned y ∨ NMem second.ned y ∨ (g.re ≤ y ∧ y < g'.re)) A) ∧
    GrowU g g' ∧ g'.cond = g.cond := by
  simp only [copy] at h
  obtain ⟨o, g0, h0, h⟩ := bind_some h
  rw [emit_apply] at h0
  simp only [Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨laz, g3, h1', h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [copyLazy] at h1'
  obtain ⟨⟨n1, o1⟩, g2, h2', h1'⟩ := bind_some h1'
  obtain ⟨_, g4, h3, h1'⟩ := bind_some h1'
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  obtain ⟨Aops, eA, O⟩ := copyNeed_spec _ _ _ _ _ _ h2'
  have RA := copyNeed_regsA (P := fun y => NMem first.laz.ned y ∨ NMem second.ned y ∨ g.re ≤ y) _ _ _ _ _ _ h2'
    (fun y hy => Or.inr (Or.inr hy)) (fun y hy => Or.inl hy) (fun y hy => Or.inr (Or.inl hy)) (RegsIn.nil _)
  have RB := copyNeed_regs _ _ _ _ _ _ h2' h1 h2 (RegsIn.nil _)
  have dE : (g.emitted ⟨[], [], Termin.hop first.th⟩).drop = false := by simp [Gen.emitted, hd]
  have d2 : g2.drop = false := by rw [O.gen]; exact dE
  have GE := growU_emit (b := ⟨[], [], Termin.hop first.th⟩) hj hu
  have G2 : GrowU (g.emitted ⟨[], [], Termin.hop first.th⟩) g2 := by
    rw [O.gen]; exact growU_same rfl rfl (fun _ => rfl)
  have G3 := growU_addOps h3 (G2.up (GE.up hu))
  obtain ⟨b, hb, rfl⟩ := addOps_spec h3 d2
  have hb' : b = ⟨[], [], Termin.hop first.th⟩ := by
    rw [O.gen] at hb
    have e := emitted_get g ⟨[], [], Termin.hop first.th⟩ hd
    have e' : HoonMap.get ({ g.emitted ⟨[], [], Termin.hop first.th⟩ with re := g2.re } : Gen Map).blocks g.bo =
      some ⟨[], [], Termin.hop first.th⟩ := e
    rw [e'] at hb; cases hb; rfl
  subst hb'
  refine ⟨⟨o1, by simp [HoonMap.get_put], fun p hp x hx => ?_⟩, GE.trans (G2.trans G3), ?_⟩
  · simp only at RA RB
    rcases RA p hp x hx with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e, RB p hp x hx⟩)
  · show g2.cond = g.cond
    rw [O.gen]; unfold Gen.emitted; split <;> rfl

/-- **A run behind `+lazy-shut`**: when the lazy need `mk s6 F []` of a run
into `o` (the state `g1`, `+copy`'s `addOps o []` of `gE`) is too big,
`+kern` fills the lazy blocks of `F` from one register `r` through proxies
and `+copy` adds `r` to the sure part `s1`; the whole is in `RunOKGen` with
no entry.  The run's own `sem` is taken with the input need `[ned r]` for
the noun `[s0 s]`: the kern's ops fill each lazy block from `r`
(`kernFillL`), and the copy block puts the subject in `r`. -/
theorem runOKGen_shut {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {L : Lazy S} {th : Jmp}
    {g0 g1 gE gK g9 : Gen Map} {s1 : Sure S} {F F' : List (ForkE S)} {B B' : List (Nat × Lazy S)} {o r : Nat}
    {nex : NextL S}
    (R : RunOKGen lib N P f L th noWit false g0 g1
      ⟨mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ F B, jmp0 o⟩)
    (hEE : entries (mk (Sure.bunt : Sure S) F' B') = entries (mk (⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ : Sure S) F B))
    (G : GrowU g0 g1) (hL : entries L = []) (hLs : ∀ x, NMem L.sure.ned x → x < g0.re) (hcl : Clean s1.ned)
    (hs1 : ∀ x, NMem s1.ned x → g0.re ≤ x ∧ x < gE.re)
    (hadd : addOps o [] gE = some ((), g1)) (hdE : gE.drop = false) (cbE : CondBelow gE) (uE : UpBelow gE)
    (hk : kern o (mk Sure.bunt F' B') gE = some (r, gK))
    (hc : copyL ⟨ofSure s1, jmp0 o⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) gK = some (nex, g9)) :
    RunOKGen lib N P f L th noWit false g0 g9 nex ∧ GrowU g0 g9 ∧ ResG L g0 g9 nex.laz ∧ entries nex.laz = [] ∧
      ∀ Rg : List Nat, (∀ e ∈ entries (mk (Sure.bunt : Sure S) F' B'), TagOK Rg g1 e.1) → TagCS Rg g1 g9 := by
  have cl9 : Clean nex.laz.sure.ned := clean_copyL hc (by simpa [ofSure] using hcl) (by simp [ofSure, Clean])
  have tg9 := fun Rg => (copyL_tagC (R := Rg) hc (noEntries_ofSure s1) (noEntries_ofSure _)).1
  obtain ⟨A1, r1, b1, d1⟩ := addOps_nil hadd
  have c1 : g1.cond = gE.cond := (KC.addOps' _ _).keep _ _ _ hadd
  have t1 : g1.tags = gE.tags := (KT.addOps' _ _).keep _ _ _ hadd
  obtain ⟨rfl, W⟩ := kern_specBunt hk hdE cbE
  have cbE1 : CondBelow ({ gE with re := gE.re + 1 } : Gen Map) := fun k hk => by
    have := cbE k hk; simp only; omega
  have cbK : CondBelow gK := W.cnd.1.below cbE1
  have reK : gE.re + 1 ≤ gK.re := W.le
  have g0E : g0.re ≤ gE.re := by have := R.re; omega
  have boK : gK.bo = gE.bo := W.bo
  have dK : gK.drop = false := W.drop.trans hdE
  have eE := hEE
  have labs : ∀ e ∈ entries (mk (Sure.bunt : Sure S) F' B'), g0.bo ≤ e.1 ∧ e.1 < g1.bo ∧
      ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩ := fun e he => by
    obtain ⟨h1, B, th', h2⟩ := R.labs e (eE ▸ he)
    rcases h1 with h1 | h1
    · rw [hL] at h1; cases h1
    · exact ⟨h1.1, h1.2, B, th', h2⟩
  have GK0 := W.growU (fun e he => by
    obtain ⟨_, _, B, th', h2⟩ := labs e he
    exact ⟨B, _, (A1 e.1).symm.trans h2⟩)
  have GK : GrowU gE gK := ⟨GK0.bo, GK0.drop, GK0.keep, GK0.new⟩
  have G1E : GrowU g1 gE := growU_same b1.symm d1.symm (fun k => (A1 k).symm)
  have TK := fun Rg (he : ∀ e ∈ entries (mk (Sure.bunt : Sure S) F' B'), TagOK Rg g1 e.1) =>
    kern_tagCS (R := Rg) hk hdE (fun e hm => (he e hm).cs (TagCS.of_eqs t1.symm c1.symm d1.symm))
  -- `+copy`
  rw [show (⟨ofSure s1, jmp0 o⟩ : NextL S) = Next.toL ⟨s1, jmp0 o⟩ from rfl, copyL_toL, map_apply] at hc
  obtain ⟨⟨nexO, g9'⟩, hcO, e9⟩ := Option.map_eq_some_iff.mp hc
  simp only [Prod.mk.injEq] at e9
  obtain ⟨rfl, e9b⟩ := e9
  obtain rfl := e9b.symm
  obtain ⟨EK9, thO, bo9, regO, CP⟩ := copy_ok hcO
  have e9re : gK.re ≤ g9.re := EK9.1
  have ho : 1 ≤ o ∧ o < gE.bo := ⟨R.lo, by have := R.hi; simp only [jmp0] at this ⊢; omega⟩
  obtain ⟨⟨A9, hA9, rA9⟩, GK9, cK9⟩ := copy_blk hcO dK (fun y hy => by have := hs1 y hy; omega)
    (fun y hy => by simp only [NMem] at hy; omega) (jumpsBelow_hop ho.1 (by simp only [jmp0]; omega)) (GK.up uE)
  have CPre : CopyPre s1.ned (Need.this gE.re) gK.re :=
    ⟨hcl, trivial, ⟨R.dist, trivial, fun x hx hx' => by
      have := hs1 x hx; simp only [NMem] at hx'; omega⟩, fun y hy => by
      rcases hy with hy | hy
      · have := hs1 y hy; omega
      · simp only [NMem] at hy; omega⟩
  obtain ⟨Dist9, FitsIff, Sem9⟩ := CP CPre
  have eN : entries (Next.toL nexO).laz = [] := entries_ofSure _
  -- `cond` along the way
  have cE : ∀ k, k < gE.re + 1 → HoonMap.get gK.cond k = HoonMap.get gE.cond k := fun k hk =>
    W.cnd.get_lt hk
  have nE : ∀ x, NMem s1.ned x → HoonMap.get g9.cond x = Option.none := fun x hx => by
    rw [cK9, cE x (by have := hs1 x hx; omega), ← c1]; exact R.ncond x hx
  have nr : HoonMap.get g9.cond gE.re = Option.none := by
    rw [cK9, cE _ (Nat.lt_succ_self _)]; exact condBelow_none cbE (Nat.le_refl _)
  have nK : ∀ x, gK.re ≤ x → HoonMap.get g9.cond x = Option.none := fun x hx => by
    rw [cK9]; exact condBelow_none cbK hx
  -- the copy block, unproxied
  have blk9 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
      (HoonMap.get g9.blocks gK.bo).map (unproxyBlob cf) = HoonMap.get g9.blocks gK.bo := fun cf hcf => by
    rw [hA9, Option.map_some]
    congr 1
    refine unproxyBlob_fix (P := fun y => NMem s1.ned y ∨ y = gE.re ∨ (gK.re ≤ y ∧ y < g9.re))
      (b := ⟨[], A9, Termin.hop (jmp0 o)⟩) (fun x hx => ?_)
      ⟨fun x hx => absurd hx List.not_mem_nil, fun p hp x hx => ?_, jmpIn_jmp0 _ _⟩
    · rcases hx with hx | rfl | ⟨h1, h2⟩
      · rw [hcf x (by have := hs1 x hx; have := EK9.1; omega)]; exact nE x hx
      · rw [hcf _ (by have := EK9.1; omega)]; exact nr
      · rw [hcf x h2]; exact nK x h1
    · rcases rA9 p hp x hx with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  -- the agreement the run asks, from the program's
  have ag6 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
      ∀ (cc : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul : Noun) (s0 s : Noun) (st : σ) (t : Trace),
      (∀ x, NMem ned x → g9.re ≤ x) →
      AgreeG lib O cc gul st t cf ned g0 g9 (Next.toL nexO).laz s0 s →
      AgreeG lib O cc gul st t cf (Need.pair ned (Need.this gE.re)) g0 g1
        (mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ F B) (C s0 s) s := by
    intro cf hcf cc ned σ O gul s0 s st t hned ag
    have hcfK : ∀ k, k < gK.re → HoonMap.get cf k = HoonMap.get gK.cond k := fun k hk => by
      rw [hcf k (by have := EK9.1; omega), cK9]
    refine ⟨fun k h0 h1 hnl => ?_, fun k hk h0 => ?_⟩
    · rw [ag.1 k h0 (by omega) (by rw [eN]; simp), EK9.2.2.2 k (by omega),
        W.other k (by rw [eE]; exact hnl), A1 k]
    · obtain ⟨As, hA, pA, qA⟩ := W.at_ k
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, he1, Bb, th', hB⟩ := labs e (eE.symm ▸ he)
      have pA' : (As.map Prod.fst).Perm
          (suresAt (mk (⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ : Sure S) F B) e.1) := by
        have e2 : suresAt (mk (⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ : Sure S) F B) e.1 =
            atL (entries (mk (Sure.bunt : Sure S) F' B')) e.1 := by rw [eE]; rfl
        rw [e2]; exact pA
      have hen : ∀ e' ∈ entries (mk (⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ : Sure S) F B),
          Distinct e'.2.sure.ned ∧ ∀ x, NMem e'.2.sure.ned x → x < gE.re ∧ HoonMap.get cf x = Option.none :=
        fun e' he' => ⟨(R.eregs e' he').1, fun x hx => by
          have hlt : x < gE.re := by
            rcases (R.eregs e' he').2 x hx with ⟨e0, he0, _⟩ | h | h
            · rw [hL] at he0; cases he0
            · have := hLs x h; omega
            · omega
          refine ⟨hlt, ?_⟩
          rw [hcfK x (by omega), cE x (by omega), ← c1]; exact R.econd e' he' x hx⟩
      have hK6 : ∀ x, NMem (Need.pair ned (Need.this gE.re)) x → x = gE.re ∨ gK.re ≤ x := fun x hx => by
        rcases hx with hx | hx
        · exact Or.inr (by have := hned x hx; omega)
        · exact Or.inl hx
      have hcr : HoonMap.get cf gE.re = Option.none := by rw [hcf _ (by omega)]; exact nr
      refine ⟨_, Bb, th', hB, ?_, (kernFillL pA' qA R.labDisj hen (Nat.lt_succ_self _) (by omega) hcr hcfK
        (W.cnd.unproxy_range cbE1 hcfK)
        (fun R (hR : HoldsN (Need.pair ned (Need.this gE.re)) R (C s0 s)) => hR.2) hK6).mono (Nat.le_of_eq r1)⟩
      rw [ag.1 e.1 (by omega) (by omega) (by rw [eN]; simp), EK9.2.2.2 e.1 (by omega),
        hA Bb _ ((A1 e.1).symm.trans hB)]
      simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, List.map_append]
  -- the keeps
  have kK : ∀ (ned : Need), (∀ x, NMem ned x → g9.re ≤ x) → ∀ (R0 R' : Map (Option Noun)),
      (∀ y, ¬ NMem s1.ned y → ¬ NMem (Need.this gE.re) y → SkaModel.read y R' = SkaModel.read y R0) →
      ∀ x, ((x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x) → SkaModel.read x R' = SkaModel.read x R0 := by
    intro ned hned R0 R' k x hx
    refine k x (fun hm => ?_) (fun hm => ?_)
    · have := hs1 x hm
      rcases hx.1 with h | h
      · omega
      · have := hned x h; have := EK9.1; omega
    · simp only [NMem] at hm
      rcases hx.1 with h | h
      · have := R.re; omega
      · have := hned x h; have := EK9.1; omega
  have hcf1 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
      ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k := fun cf hcf k hk => by
    rw [hcf k (by have := EK9.1; omega), cK9, cE k (by omega), c1]
  have agK : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
      ∀ (cc : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul : Noun) (s0 s : Noun) (st : σ) (t : Trace),
      AgreeG lib O cc gul st t cf ned g0 g9 (Next.toL nexO).laz s0 s → Agree cc gK g9 :=
    fun cf hcf cc ned σ O gul s0 s st t ag k h0 h1 => by
      have ek : k = gK.bo := by omega
      subst ek
      rw [ag.1 gK.bo (by have := R.bo; omega) h1 (by rw [eN]; simp), blk9 cf hcf]
  have lu9 : Raw.LabUniq (Next.toL nexO).laz := Raw.labUniq_ofSure _
  have nE9 : ∀ {Q : Nat × Lazy S → Prop}, ∀ e ∈ entries (Next.toL nexO).laz, Q e := fun e he => by
    rw [eN] at he; cases he
  have fitsE : ∀ s, FitsS (⟨Need.this gE.re, HoonSet.empty⟩ : Sure S) s :=
    fun s => ⟨trivial, fun a ha => by rw [toList_empty] at ha; cases ha⟩
  refine ⟨{ re := by have := R.re; have := EK9.1; omega
            bo := by have := R.bo; omega
            drop := EK9.2.2.1.trans (dK.trans (hdE.symm.trans (d1.symm.trans R.drop)))
            keep := fun k hk hn => ?_
            grow := (G.trans (G1E.trans (GK.trans GK9))).toG
            cfr := ?_
            lo := by simp only [Next.toL, thO, jmp0]; omega
            hi := by simp only [Next.toL, thO, jmp0]; omega
            ent := Or.inl ⟨_, by simp only [Next.toL, thO, jmp0]; exact hA9, rfl, by simp only [Next.toL, thO, jmp0]⟩
            regs := fun y hy => by
              rcases regO y hy with h | h | h
              · exact Or.inr ⟨(hs1 y h).1, by have := (hs1 y h).2; have := EK9.1; omega⟩
              · simp only [NMem] at h; exact Or.inr ⟨by have := R.re; omega, by have := EK9.1; omega⟩
              · exact Or.inr ⟨by have := R.re; omega, h.2⟩
            dist := Dist9
            eregs := fun e he => by rw [eN] at he; cases he
            labs := fun e he => by rw [eN] at he; cases he
            labDisj := by unfold LabDisj; rw [eN]; exact List.Pairwise.nil
            dreg := fun s v d w r hq hr => by simp only [noWit] at hq; subst hq; exact hr.elim
            ncond := fun y hy => by
              rcases regO y hy with h | h | h
              · exact nE y h
              · simp only [NMem] at h; subst h; exact nr
              · exact nK y h.1
            econd := fun e he => by rw [eN] at he; cases he
            fronts := fun e he => absurd he (by simp [hL])
            nec := fun s hs hf => R.nec s hs (fun f6 => hf ((FitsIff s).mpr
              ⟨⟨f6.1, (looks_uni_empty _ _).mp f6.2⟩, fitsE s⟩))
            front := fun a ha => absurd ha (by simp [hL])
            sem := ?_
            semB := ?_ }, G.trans (G1E.trans (GK.trans GK9)),
    ⟨lu9, cl9, nE9, nE9, nE9⟩, eN,
    fun Rg he => (TagCS.of_eqs t1.symm c1.symm d1.symm).trans ((TK Rg he).trans (tg9 Rg))⟩
  · rw [EK9.2.2.2 k (by have := R.bo; omega), W.other k (fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; have := (labs e he).1; omega)]
    exact (A1 k).symm.trans (R.keep k hk hn)
  · exact R.cfr.trans ((condFresh_of_eq (by omega) c1.symm).trans
      ((condFresh_of_eq (g0 := gE) (g1 := { gE with re := gE.re + 1 }) (Nat.le_succ _) rfl).trans
        (W.cnd.1.trans (condFresh_of_eq EK9.1 cK9))))
  · -- forward
    intro cf hcf cc ned σ Inv ν O n gul hN hSt hFw st t tm s0 s rt hI htr hs hm ag hned regs hh hn
    obtain ⟨R', hR1, hR2, kR, eJ⟩ := Sem9 dK cc (agK cf hcf cc ned σ O gul s0 s st t (ag st t)) lib σ O st regs t
      gul s hh
    have G6 := R.sem cf (hcf1 cf hcf) cc (Need.pair ned (Need.this gE.re)) σ Inv ν O n gul hN hSt hFw st t tm
      (C s0 s) s rt hI htr hs hm (fun st' t' => ag6 cf hcf cc ned σ O gul s0 s st' t' hned (ag st' t'))
      (fun x hx => by
        rcases hx with hx | hx
        · have := hned x hx; have := EK9.1; omega
        · simp only [NMem] at hx; omega) R' ⟨hR1.1, (looks_uni_empty _ _).mpr hR1.2⟩
      ⟨HoldsN.agree ned (fun y hy => (kK ned hned regs R' kR y ⟨Or.inr hy, fun e => by
          have := hned y hy; have := hLs y e; have := R.re; have := EK9.1; omega⟩)) hn, hR2.1⟩
    refine goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) ?_
    exact goalSemCM_step (Needs.le_refl _) (kK ned hned regs R' kR) eJ _ rt
      (goalSemCM_monoK (fun x hx => ⟨hx.1.imp id Or.inl, hx.2⟩) _ _ (goalSemCMD_toCM G6))
  · -- backward
    intro cf hcf cc ned σ Inv ν O gul hN hSt hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨R', hR1, hR2, kR, eJ⟩ := Sem9 dK cc (agK cf hcf cc ned σ O gul s0 s st t (ag st t)) lib σ O st regs t
      gul s hh
    obtain ⟨rt, hrt, G6⟩ := R.semB cf (hcf1 cf hcf) cc (Need.pair ned (Need.this gE.re)) σ Inv ν O gul hN hSt hB
      st t tm (C s0 s) s hI htr hs (fun st' t' => ag6 cf hcf cc ned σ O gul s0 s st' t' hned (ag st' t'))
      (fun x hx => by
        rcases hx with hx | hx
        · have := hned x hx; have := EK9.1; omega
        · simp only [NMem] at hx; omega) R' ⟨hR1.1, (looks_uni_empty _ _).mpr hR1.2⟩
      ⟨HoldsN.agree ned (fun y hy => (kK ned hned regs R' kR y ⟨Or.inr hy, fun e => by
          have := hned y hy; have := hLs y e; have := R.re; have := EK9.1; omega⟩)) hn, hR2.1⟩
      res (eJ.symm.trans hres)
    refine ⟨rt, hrt, goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) ?_⟩
    exact goalSemCM_step (Needs.le_refl _) (kK ned hned regs R' kR) eJ _ rt
      (goalSemCM_monoK (fun x hx => ⟨hx.1.imp id Or.inl, hx.2⟩) _ _ (goalSemCMD_toCM G6))

/-- **A bind whose first step is known.** -/
theorem bind_eq_of {α β : Type} {x : CM Map α} {f : α → CM Map β} {g g' : Gen Map} {a : α} {r : β × Gen Map}
    (hx : x g = some (a, g')) (h : (x >>= f) g = some r) : f a g' = some r := by
  rw [bind_apply, hx] at h; exact h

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

/-! ## `%6` at an entry-free goal -/

/-- **`[6 c a b]` under `%next` at an entry-free goal is in `NextGC0`**,
with the test in `GenFrag`, the branches in `NextGC0`, and their entries
bounded so that the fork stays below `+lazy-max`. -/
theorem closed0_n6_ent (lib : Lib) (N : Needs) (env : CallEnv) {fc fa fb : Noun} {c a b : Nomm}
    (hcg : GenFrag fc c)
    (Ha : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fa a)
    (Hb : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fb b) :
    ∀ P, NextGC0 (S := S) (Map := Map) lib N env P (n4 (A 6) fc fa fb) (Nomm.n6 c a b) := by
  intro P sup region g0 g9 L th nex H hL h
  have hcp : c.pure = true := genFrag_pure hcg
  have h6c : sixCount c = 0 := genFrag_sixCount hcg
  have hfx : FragX (S := S) c := FragX.frag (genFrag_frag hcg)
  rw [runLC_six_nextE env sup c a b hL th region] at h
  obtain ⟨u0, u1, x1, x0, xc, lz, lw, yes, nuh, gF, gR, gQ, gS, gC, hF, hR, hQ, hS, hw, hC, hrest⟩ :=
    sixNextSimpleC_apart h
  rw [pastFork_pure env.cod lz hcp] at hw
  obtain rfl : lz = lw := Option.some.inj hw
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
  obtain ⟨Qb, Rb, GUb, Resb, Tb, Eb⟩ := Hb P (sup := sup) (region := gF.id :: region)
    (premG_ofSure (g := { gF with id := gF.id + 1 }) (by show 1 ≤ gF.bo; omega) (by omega)
      (by show g0.bo + 1 < gF.bo; omega) du1
      (fun r hr => ⟨(r01 r (Or.inr hr)).2, nkF r (r01 r (Or.inr hr)).1⟩) (cp1.clean H.cl) dF uF clF cbF)
    (entries_ofSure u1) hR
  have dR : gR.drop = false := Rb.drop.trans dF
  have clR : Clear gR := clF.growU GUb
  have cbR : CondBelow gR := Rb.cfr.below cbF
  have uR : UpBelow gR := GUb.up uF
  have bFR : gF.bo ≤ gR.bo := Rb.bo
  have rFR : gF.re ≤ gR.re := Rb.re
  -- the yes branch
  obtain ⟨Qa, Ra, GUa, Resa, Ta, Ea⟩ := Ha P (sup := sup) (region := gF.id :: region)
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
  have clS : Clear gS := (clR.growU GUa).growU GQS
  have cbS : CondBelow gS := fun k hk => by
    rw [cS] at hk; rw [reS]; exact Ra.cfr.below cbR k hk
  -- the test
  have Hc : PickD (S := S) (Map := Map) lib N env P fc c (2 * sixCount c) :=
    pickD_of_uok lib env (uok_x lib hfx) (genFrag_minkEq hcg lib P) (by omega)
  obtain ⟨Rc, sc⟩ := Hc (region := region) (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) rfl rfl
    ⟨⟨by simp only [jmp0]; omega, by simp only [jmp0]; omega⟩, by simp only [jmp0]; omega,
      by simp only [jmp0]; omega⟩ (by omega) dS uS clS cbS hC
  have exc : entries xc.laz = [] := List.eq_nil_of_length_eq_zero (by rw [h6c] at sc; omega)
  have uC : UpBelow gC := Rc.grow.up uS
  have dC : gC.drop = false := Rc.ext.2.2.1.trans dS
  have bSC : gQ.bo + 2 ≤ gC.bo := by have := Rc.ext.2.1; omega
  have rSC : gQ.re ≤ gC.re := by have := Rc.ext.1; omega
  have hCL := hC
  rw [show (CGoalL.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) : CGoalL S) =
      CGoal.toL (CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1))) from rfl,
    runLC_eq env c (Nomm.noCall_of_pure c hcp)] at hCL
  have Kc0 : KeepX S Map c := runX_keeps hfx
  have Tc0 : TagX S Map c := runX_tags hfx
  have Cc0 : CleanA S Map c := runX_clean hfx
  have Kc := Kc0 (goal := CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1))) dS
    ⟨jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩ (by omega) hCL
  have Tc := Tc0 (goal := CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1))) dS
    ⟨jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩ (by omega) hCL
  have cxc : Clean xc.laz.sure.ned := Cc0 (goal := CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)))
    trivial hCL
  -- `+copy` of the test with the fork: the result when the fork is small
  have hap : ∀ e ∈ xc.laz.fork, e.1.1 ≠ gQ.bo := fun e he => by
    have hm : e.1 ∈ entries xc.laz := by rw [entries_eq]; exact List.mem_append_right _ (fork_mem_entries he)
    rw [exc] at hm; cases hm
  have dE : (gC.emitted ⟨[], [], Termin.hop xc.th⟩).drop = false := by simp [Gen.emitted, dC]
  obtain ⟨nexV, g9V, hcp9⟩ : ∃ nexV g9V, copyL xc (mk (Sure.bunt : Sure S) [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))] [])
      gC = some (nexV, g9V) := by
    rw [copyL_six_apart xc x0.laz x1.laz gQ.bo (gQ.bo + 1) gC hap]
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
  have TSC : TagCS region gS gC := ⟨Tc.step, CondTag.of_eq Kc.cnd, Kc.keeps.drop⟩
  have ty := tags_sixGenL_y (g2 := gQ) x0.th x1.th (gF.id :: region) dQ
  have tyS : TagOK region gS gQ.bo := fun t e => by
    rw [tS, ty.1] at e; cases e; exact ⟨[gF.id], rfl⟩
  have tnS : TagOK region gS (gQ.bo + 1) := fun t e => by
    rw [tS, ty.2] at e; cases e; exact ⟨[gF.id], rfl⟩
  obtain ⟨Scp, Ecp⟩ := copyL_tagC (R := region) hcp9 (fun e he => by rw [exc] at he; cases he)
    (fun e he => by
      rw [entries_six] at he
      rcases List.mem_append.mp he with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact tyS.cs TSC
        · exact (((Ea e h').mono sfx).cs TQS).cs TSC
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact tnS.cs TSC
        · exact ((((Eb e h').mono sfx).cs (Ta.mono sfx)).cs TQS).cs TSC)
  have Tall : TagCS region g0 g9V :=
    TF.trans ((Tb.mono sfx).trans ((Ta.mono sfx).trans (TQS.trans (TSC.trans Scp))))
  have cl9 : Clean nexV.laz.sure.ned := clean_copyL hcp9 cxc (by simp [Sure.bunt, Clean])
  -- `+copy`
  have hcpy := hcp9
  rw [copyL_six_apart xc x0.laz x1.laz gQ.bo (gQ.bo + 1) gC hap] at hcpy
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
  have G09 : GrowU g0 g9' := GF'.trans (GUb.trans (GUa.trans (GQS.trans (Rc.grow.trans (GE.trans
    (growU_addOps hadd (GE.up uC)))))))
  have hxca : xc.th.args = [] := by
    rcases Rc.ent with ⟨_, _, _, e⟩ | e
    · exact e
    · simp only [GoalJ] at e; rcases e with e | e <;> rw [e] <;> rfl
  have ujs0 : ∀ y, NMem u0.ned y → ¬ NMem L.sure.ned y := fun y h1 h2 => by
    have := (r01 y (Or.inl h1)).1; have := H.goal.sregs y h2; omega
  have ujs1 : ∀ y, NMem u1.ned y → ¬ NMem L.sure.ned y := fun y h1 h2 => by
    have := (r01 y (Or.inr h1)).1; have := H.goal.sregs y h2; omega
  -- the entries of the result
  have w0 : WrapL gQ.bo x0.laz x0.laz := Or.inl rfl
  have w1 : WrapL (gQ.bo + 1) x1.laz x1.laz := Or.inl rfl
  have en := entries_copy_six xc.laz (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
    gQ.bo (gQ.bo + 1) x0.laz x1.laz
  rw [exc, List.nil_append] at en
  have memK : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond), e ∈ (gQ.bo, x0.laz) :: entries x0.laz ∨
      e ∈ (gQ.bo + 1, x1.laz) :: entries x1.laz := fun e he => by
    rw [en] at he; exact List.mem_append.mp he
  have in0 : ∀ e ∈ (gQ.bo, x0.laz) :: entries x0.laz, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_left _ he
  have in1 : ∀ e ∈ (gQ.bo + 1, x1.laz) :: entries x1.laz, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_right _ he
  have hd0 : ∀ e ∈ (gQ.bo, x0.laz) :: entries x0.laz, e.1 = gQ.bo ∨ (gR.bo ≤ e.1 ∧ e.1 < gQ.bo) := fun e he => by
    rcases List.mem_cons.mp he with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (la e h')
  have hd1 : ∀ e ∈ (gQ.bo + 1, x1.laz) :: entries x1.laz, e.1 = gQ.bo + 1 ∨ (gF.bo ≤ e.1 ∧ e.1 < gR.bo) :=
    fun e he => by
      rcases List.mem_cons.mp he with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (lb e h')
  have labW : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond), gF.bo ≤ e.1 ∧ e.1 < gQ.bo + 2 := fun e he => by
    rcases memK e he with h' | h'
    · rcases hd0 e h' with h'' | h'' <;> omega
    · rcases hd1 e h' with h'' | h'' <;> omega
  have hsW : ∀ o, suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) o =
      atL ((gQ.bo, x0.laz) :: entries x0.laz) o ++ atL ((gQ.bo + 1, x1.laz) :: entries x1.laz) o :=
    fun o => by
      show atL _ o = _
      rw [en, atL_append]
  have sC : ∀ o, gQ.bo + 2 ≤ o → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) o = suresAt xc.laz o := fun o h0 => by
    rw [hsW, atL_none (es := (gQ.bo, x0.laz) :: entries x0.laz) (fun e he => by rcases hd0 e he with h | h <;> omega),
      atL_none (es := (gQ.bo + 1, x1.laz) :: entries x1.laz) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    show [] ++ [] = atL _ o
    rw [exc]; rfl
  have sA : ∀ o, gR.bo ≤ o → o < gQ.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) o = suresAt x0.laz o := fun o h0 h1 => by
    rw [hsW, w0.atL_ne (by omega),
      atL_none (es := (gQ.bo + 1, x1.laz) :: entries x1.laz) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil]; rfl
  have sB : ∀ o, gF.bo ≤ o → o < gR.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) o = suresAt x1.laz o := fun o h0 h1 => by
    rw [hsW, atL_none (es := (gQ.bo, x0.laz) :: entries x0.laz) (fun e he => by rcases hd0 e he with h | h <;> omega),
      w1.atL_ne (by omega)]
    simp only [List.nil_append]; rfl
  have sY : suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) gQ.bo = [x0.laz.sure] ∨ suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) gQ.bo = [Sure.bunt, x0.laz.sure] := by
    rw [hsW, atL_none (es := (gQ.bo + 1, x1.laz) :: entries x1.laz) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil]
    exact w0.atL_self (fun e he => by have := la e he; omega)
  have sN : suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) (gQ.bo + 1) = [x1.laz.sure] ∨
      suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) (gQ.bo + 1) = [Sure.bunt, x1.laz.sure] := by
    rw [hsW, atL_none (es := (gQ.bo, x0.laz) :: entries x0.laz) (fun e he => by rcases hd0 e he with h | h <;> omega)]
    simp only [List.nil_append]
    exact w1.atL_self (fun e he => by have := lb e he; omega)
  -- what the program gives the parts
  have core : ∀ (cf : Map (Nat × List Nat)) (cc : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ)
      (gul : Noun) (t : Trace) (s0 s : Noun) (st : σ),
      (∀ k, k < g9'.re → HoonMap.get cf k = HoonMap.get g9'.cond k) →
      (∀ st' : σ, AgreeG lib O cc gul st' t cf ned g0 g9' (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) s0 s) →
      HoonMap.get cc.blocks gC.bo = some ⟨[], [], Termin.hop xc.th⟩ ∧
      (∀ st' : σ, AgreeUB lib O cc gul st' t cf ned gS gC xc.laz s0 s) ∧
      (∀ st' : σ, ∃ A, HoonMap.get cc.blocks gQ.bo = some ⟨[], A, Termin.hop x0.th⟩ ∧
        FillSem lib O cc gul st' t ned g9'.re x0.laz.sure A s0 s) ∧
      (∀ st' : σ, AgreeG lib O cc gul st' t cf ned gR gQ x0.laz s0 s) ∧
      (∀ st' : σ, ∃ A, HoonMap.get cc.blocks (gQ.bo + 1) = some ⟨[], A, Termin.hop x1.th⟩ ∧
        FillSem lib O cc gul st' t ned g9'.re x1.laz.sure A s0 s) ∧
      (∀ st' : σ, AgreeG lib O cc gul st' t cf ned { gF with id := gF.id + 1 } gR x1.laz s0 s) ∧
      HoonMap.get cc.blocks g0.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed u0.ned).map some, g0.bo + 2⟩⟩ ∧
      HoonMap.get cc.blocks (g0.bo + 1) = some ⟨[], [], Termin.hop ⟨(flattenNeed u1.ned).map some, g0.bo + 2⟩⟩ ∧
      HoonMap.get cc.blocks (g0.bo + 2) = some ⟨flattenNeed L.sure.ned, [], Termin.hop (jmp0 th.there)⟩ := by
    intro cf cc ned σ O gul t s0 s st hcf ag
    have hcfB : ∀ (gB : Gen Map), CondFresh gB g9' → ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k :=
      fun gB cfB k hk => (hcf k (Nat.lt_of_lt_of_le hk cfB.1)).trans (cfB.get_lt hk)
    have notLabF : ∀ o, o < gF.bo → o ∉ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond)).map Prod.fst := fun o h1 hm => by
      obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
      have := labW e he; omega
    have hcF : ∀ k, g0.bo ≤ k → k < gF.bo →
        HoonMap.get cc.blocks k = (HoonMap.get gF.blocks k).map (unproxyBlob cf) := fun k h0 h1 =>
      ((ag st).1 k h0 (by omega) (notLabF k h1)).trans (by rw [h9F k h1])
    have fixF : ∀ x, (g0.re ≤ x ∧ x < gF.re) → HoonMap.get cf x = Option.none := fun x hx =>
      (hcfB _ cfF9 x hx.2).trans (nkF x hx.1)
    have fork : ∀ (o : Nat) (x : NextL S) (st' : σ),
        o ∈ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond)).map Prod.fst → g0.bo ≤ o →
        HoonMap.get g9'.blocks o = some ⟨[], [], Termin.hop x.th⟩ → x.th.args = [] →
        (suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) o = [x.laz.sure] ∨ suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) o = [Sure.bunt, x.laz.sure]) →
        ∃ A, HoonMap.get cc.blocks o = some ⟨[], A, Termin.hop x.th⟩ ∧
          FillSem lib O cc gul st' t ned g9'.re x.laz.sure A s0 s := by
      intro o x st' hm hlo hb hxa hsu
      obtain ⟨A, B, th', hg, hcb, hF⟩ := (ag st').2 o hm hlo
      rw [hb] at hg
      simp only [Option.some.injEq, Blob.mk.injEq, Termin.hop.injEq, true_and] at hg
      obtain ⟨rfl, rfl⟩ := hg
      refine ⟨A, by rw [hcb]; simp [renJmp_nil _ hxa], hF.toOne ?_ ?_⟩
      · rcases hsu with e | e <;> rw [e] <;> simp
      · rcases hsu with e | e <;> rw [e] <;> simp
    refine ⟨?_, fun st' => ?_, fun st' => fork gQ.bo x0 st' (List.mem_map_of_mem (in0 _ List.mem_cons_self))
        (by omega) h9y a0 sY,
      fun st' => ?_,
      fun st' => fork (gQ.bo + 1) x1 st' (List.mem_map_of_mem (in1 _ List.mem_cons_self)) (by omega) h9n a1 sN,
      fun st' => ?_, ?_, ?_, ?_⟩
    · have hn : gC.bo ∉ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond)).map Prod.fst := fun hm => by
        obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
        have := (labW e he).2; omega
      rw [(ag st).1 gC.bo (by omega) (by omega) hn, h9o]
      simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, renJmp_nil _ hxca]
    · refine AgreeG.toUB (AgreeG.part (ag st') (by omega) (by omega) (by omega)
        (fun o h0 h1 => h9k o (by omega)) (fun e he => by rw [exc] at he; cases he)
        (fun e he => by rw [exc] at he; cases he) (fun o h0 h1 => sC o (by omega))) (by rw [exc]; simp)
        (fun e he => by rw [exc] at he; cases he)
    · exact AgreeG.part (ag st') (by omega) (by omega) (by omega)
        (fun o h0 h1 => h9Q o h1) (fun e he => (la e he).2) (fun e he => in0 e (List.mem_cons_of_mem _ he)) sA
    · exact AgreeG.part (ag st') (by show g0.bo ≤ gF.bo; omega) (by omega) (by omega)
        (fun o h0 h1 => h9R o h1) (fun e he => (lb e he).2) (fun e he => in1 e (List.mem_cons_of_mem _ he)) sB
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
  have kA : ∀ (ned : Need), (∀ y, NMem ned y → g9'.re ≤ y) → ∀ y,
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
    · have := hned y hy
      exact ⟨Or.inl hy, fun hm => by have := hx0 y hm; omega, Or.inr hy,
        fun hm => by have := (r01 y (Or.inl hm)).2; omega, hns⟩
  have kB : ∀ (ned : Need), (∀ y, NMem ned y → g9'.re ≤ y) → ∀ y,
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
    · have := hned y hy
      exact ⟨Or.inl hy, fun hm => by have := hx1 y hm; omega, Or.inr hy,
        fun hm => by have := (r01 y (Or.inr hm)).2; omega, hns⟩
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
  have eRegs : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond), ∀ r, NMem e.2.sure.ned r → g0.re ≤ r ∧ r < gQ.re := fun e he r hr => by
    rcases memK e he with h' | h'
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact raR r hr
      · exact raE e h' r hr
    · rcases List.mem_cons.mp h' with rfl | h'
      · have := rbR r hr; omega
      · have := rbE e h' r hr; omega
  have cRegs : ∀ r, NMem xc.laz.sure.ned r → gS.re ≤ r ∧ r < gC.re := fun r hr =>
    (Rc.regs r hr).resolve_left (fun e => e)
  have lu9 : Raw.LabUniq (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) := by
    rcases hx : xc.laz with ⟨s', F', B'⟩
    rw [hx] at exc
    have hF0 : F' = [] := by
      cases F' with
      | nil => rfl
      | cons e F'' => simp [entries, forkEntries] at exc
    have hB0 : B' = [] := by
      cases B' with
      | nil => rfl
      | cons e B'' => cases e; simp [entries, bondEntries, hF0] at exc
    subst hF0 hB0
    refine (Raw.labUniq_mk _ _ _).mpr ⟨by simp [bond_mk], by simp [fork_mk], by simp [bond_mk], fun x hx' => ?_⟩
    simp only [fork_mk, List.nil_append, List.mem_singleton] at hx'
    subst hx'
    exact ⟨Resa.lu, Resb.lu⟩
  have RR : RunOKGen lib N P (n4 (A 6) fc fa fb) L th noWit false g0 g9' ⟨mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond, jmp0 gC.bo⟩ ∧
      ResG (Map := Map) L g0 g9' (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) := by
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
      rcases memK e he with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact Ra.dist
        · exact (Ra.eregs e h').1
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact Rb.dist
        · exact (Rb.eregs e h').1
    · -- labs
      intro e he
      rcases memK e he with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩, [], x0.th, h9y⟩
        · obtain ⟨_, B, th', hth'⟩ := Ra.labs e h'
          have := la e h'
          exact ⟨Or.inr ⟨by omega, by omega⟩, B, th', (h9Q _ this.2).trans hth'⟩
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩, [], x1.th, h9n⟩
        · obtain ⟨_, B, th', hth'⟩ := Rb.labs e h'
          have := lb e h'
          exact ⟨Or.inr ⟨by omega, by omega⟩, B, th', (h9R _ this.2).trans hth'⟩
    · -- labDisj
      unfold LabDisj
      rw [en]
      exact pairwise_apart (w0.pairwise Ra.labDisj (fun e he => by have := la e he; omega))
        (w1.pairwise Rb.labDisj (fun e he => by have := lb e he; omega))
        (fun e he e' he' => by rcases hd0 e he with h | h <;> rcases hd1 e' he' with h' | h' <;> omega)
    · -- econd
      intro e he r hr
      have := eRegs e he r hr
      rcases memK e he with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · rw [cfQ9.get_lt (raR r hr).2]; exact Ra.ncond r hr
        · rw [cfQ9.get_lt (raE e h' r hr).2]; exact Ra.econd e h' r hr
      · rcases List.mem_cons.mp h' with rfl | h'
        · rw [cfR9.get_lt (rbR r hr).2]; exact Rb.ncond r hr
        · rw [cfR9.get_lt (rbE e h' r hr).2]; exact Rb.econd e h' r hr
    · -- nec
      intro s hs hfs
      have fo' : ¬ FitsS xc.laz.sure s := fun f => hfs ⟨f.1, (looks_uni_empty _ _).mpr f.2⟩
      obtain ⟨N1, N2⟩ := Rc.nec s hs fo'
      refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
      · obtain ⟨n', hn', rb, hb, hcase⟩ := minkF_sixC hm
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
        exact ⟨_, (mink_sixC_bwd (fc := fa) (fd := fb) hb).1 (fun _ e => by cases e), Or.inl rfl⟩
    · -- forward
      intro cf hcf cc ned σ Inv ν O n gul hN hSt hFw st t tm s0 s r hI htr hs hm ag hned regs hh hn
      refine goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) ?_
      obtain ⟨hc3, agC, yesB, -, nuhB, -, hob0, hob1, hbarg⟩ := core cf cc ned σ O gul t s0 s st hcf (fun st' => ag st' t)
      have agA : ∀ (st' : σ) (t' : Trace), AgreeG lib O cc gul st' t' cf ned gR gQ x0.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.1 st'
      have agB : ∀ (st' : σ) (t' : Trace), AgreeG lib O cc gul st' t' cf ned { gF with id := gF.id + 1 } gR x1.laz
          s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.2.2.1 st'
      have hcf3 : ∀ k, k < gC.re → HoonMap.get cf k = HoonMap.get gC.cond k := fun k hk =>
        (hcf k (by omega)).trans (by rw [hc9])
      have hcfQ : ∀ k, k < gQ.re → HoonMap.get cf k = HoonMap.get gQ.cond k := fun k hk =>
        (hcf k (by omega)).trans (cfQ9.get_lt hk)
      have hcfR : ∀ k, k < gR.re → HoonMap.get cf k = HoonMap.get gR.cond k := fun k hk =>
        (hcf k (by omega)).trans (cfR9.get_lt hk)
      obtain ⟨n', hn', rb, hb, hcase⟩ := minkF_sixC hm
      have Gc := Rc.sem cf hcf3 cc ned σ Inv ν O n' gul hN hSt (oracleFwd_le hFw (Nat.le_of_lt hn')) st t tm s0 s rb
        hI htr hs hb agC (fun x hx => by have := hned x hx; omega) regs ⟨hh.1, (looks_uni_empty _ _).mp hh.2⟩ hn
      have e0 : goJ lib O cc gul st regs t (jmp0 gC.bo) = goJ lib O cc gul st regs t xc.th := by
        rw [goJ_jmp0 _ _ _ _ hc3, execBlob_hop]
      have kc : ∀ (regs' : Map (Option Noun)), (∀ x, ((x < gS.re ∨ NMem ned x) ∧
          ¬ GMem (CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) : CGoal S) x) →
          SkaModel.read x regs' = SkaModel.read x regs) → ∀ x, ((x < g0.re ∨ NMem ned x) ∧
          ¬ NMem L.sure.ned x) → SkaModel.read x regs' = SkaModel.read x regs :=
        fun regs' k2 x hx => k2 x ⟨hx.1.elim (fun h => Or.inl (by omega)) Or.inr, fun e => e⟩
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
            (oracleFwd_le hFw (Nat.le_of_lt hn')) hcfQ (by omega) hned hs yesB agA H.ta H.goal.dist hbarg hob0 l0 cp0
            ujs0 (kA ned hned) hI' (frames_mono hν htr)
            (HoldsN.agree ned (fun x hx => k2 x ⟨Or.inr hx, fun e => e⟩) hn) ha)
      · obtain ⟨-, G1, -⟩ := Gc
        obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G1 rfl
        exact goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r
          (sixBrG_fwd Rb (fun y hy => (r01 y (Or.inr hy)).2) hN hSt
            (oracleFwd_le hFw (Nat.le_of_lt hn')) hcfR (by omega) hned hs nuhB agB H.ta H.goal.dist hbarg hob1 l1 cp1
            ujs1 (kB ned hned) hI' (frames_mono hν htr)
            (HoldsN.agree ned (fun x hx => k2 x ⟨Or.inr hx, fun e => e⟩) hn) hb')
      · obtain ⟨-, -, G2⟩ := Gc
        exact returnsC_step (Needs.le_refl _) e0 (G2 h0 h1)
    · -- backward
      intro cf hcf cc ned σ Inv ν O gul hN hSt hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
      obtain ⟨hc3, agC, yesB, -, nuhB, -, hob0, hob1, hbarg⟩ := core cf cc ned σ O gul t s0 s st hcf (fun st' => ag st' t)
      have agA : ∀ (st' : σ) (t' : Trace), AgreeG lib O cc gul st' t' cf ned gR gQ x0.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st hcf (fun st'' => ag st'' t')).2.2.2.1 st'
      have agB : ∀ (st' : σ) (t' : Trace), AgreeG lib O cc gul st' t' cf ned { gF with id := gF.id + 1 } gR x1.laz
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
      have kc : ∀ (regs' : Map (Option Noun)), (∀ x, ((x < gS.re ∨ NMem ned x) ∧
          ¬ GMem (CGoal.pick (jmp0 gQ.bo) (jmp0 (gQ.bo + 1)) : CGoal S) x) →
          SkaModel.read x regs' = SkaModel.read x regs) → ∀ x, ((x < g0.re ∨ NMem ned x) ∧
          ¬ NMem L.sure.ned x) → SkaModel.read x regs' = SkaModel.read x regs :=
        fun regs' k2 x hx => k2 x ⟨hx.1.elim (fun h => Or.inl (by omega)) Or.inr, fun e => e⟩
      obtain ⟨rb, hmb, Gc⟩ := Rc.semB cf hcf3 cc ned σ Inv ν O gul hN hSt hB st t tm s0 s hI htr hs agC
        (fun x hx => by have := hned x hx; omega) regs ⟨hh.1, (looks_uni_empty _ _).mp hh.2⟩ hn res
        (e0.symm.trans hres)
      have MB := mink_sixC_bwd (fc := fa) (fd := fb) hmb
      suffices hG : ∃ r, Mink lib gul tm s (n4 (A 6) fc fa fb) r ∧
          GoalSemCM lib O cc gul Inv ν (fun x => (x < g0.re ∨ NMem ned x) ∧ ¬ NMem L.sure.ned x) st regs t tm
            (jmp0 gC.bo) (CGoal.next L.sure th) r by
        obtain ⟨r, hr, G⟩ := hG
        exact ⟨r, hr, goalSemCM_toCMD (fun _ => ⟨A 0, rfl⟩) G⟩
      cases rb with
      | zero p =>
        by_cases h0 : p = A 0
        · subst h0
          obtain ⟨G0, -, -⟩ := Gc
          obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G0 rfl
          obtain ⟨r, hr, G⟩ := sixBrG_bwd Ra (fun y hy => by have := (r01 y (Or.inl hy)).2; omega) hN hSt hB hcfQ
            (by omega) hned hs yesB agA H.ta H.goal.dist hbarg hob0 l0 cp0 ujs0 (kA ned hned) hI'
            (frames_mono hν htr) (HoldsN.agree ned (fun x hx => k2 x ⟨Or.inr hx, fun e => e⟩) hn)
            ((e0.trans e2).symm.trans hres)
          exact ⟨r, MB.2.1 r rfl hr, goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r G⟩
        · by_cases h1 : p = A 1
          · subst h1
            obtain ⟨-, G1, -⟩ := Gc
            obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G1 rfl
            obtain ⟨r, hr, G⟩ := sixBrG_bwd Rb (fun y hy => (r01 y (Or.inr hy)).2) hN hSt hB hcfR
              (by omega) hned hs nuhB agB H.ta H.goal.dist hbarg hob1 l1 cp1 ujs1 (kB ned hned) hI'
              (frames_mono hν htr) (HoldsN.agree ned (fun x hx => k2 x ⟨Or.inr hx, fun e => e⟩) hn)
              ((e0.trans e2).symm.trans hres)
            exact ⟨r, MB.2.2.1 r rfl hr, goalSemCM_step hν (kc regs' k2) (e0.trans e2) _ r G⟩
          · obtain ⟨-, -, G2⟩ := Gc
            exact ⟨_, MB.2.2.2 p rfl h0 h1, returnsC_step (Needs.le_refl _) e0 (G2 h0 h1)⟩
      | one q => exact ⟨_, MB.1 (fun _ e => by cases e), returnsC_step (Needs.le_refl _) e0 Gc⟩
      | two q => exact ⟨_, MB.1 (fun _ e => by cases e), returnsC_step (Needs.le_refl _) e0 Gc⟩
    · -- ecl
      intro e he
      rcases memK e he with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact Resa.cl
        · exact Resa.ecl e h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact Resb.cl
        · exact Resb.ecl e h'
    · -- sa
      intro e he r hr hr'
      have := eRegs e he r hr; have := cRegs r hr'; omega
    · -- eat
      intro e he r hr
      exact Or.inr (Or.inr (by have := eRegs e he r hr; omega))
  -- the end of the run: the fork small or big
  have hT := sixNextSimpleC_tail h hF hR hQ hS (pastFork_pure env.cod _ hcp) hC
  rw [softLess_noSoft] at hT
  cases hbg : lazyBig (mk (Sure.bunt : Sure S) [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))] [])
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
    have hfx : xc.laz.fork = [] ∧ xc.laz.bond = [] := by
      rcases hx : xc.laz with ⟨s', F', B'⟩
      rw [hx] at exc
      refine ⟨?_, ?_⟩
      · cases F' with
        | nil => rfl
        | cons e F'' => simp [entries, forkEntries] at exc
      · cases B' with
        | nil => rfl
        | cons e B'' => cases e; simp [entries, bondEntries] at exc
    have hxo : xc.laz = ofSure xc.laz.sure := by
      have hfx' := hfx
      rcases hx : xc.laz with ⟨s', F', B'⟩
      rw [hx] at hfx'
      simp only [fork_mk, bond_mk] at hfx'
      obtain ⟨rfl, rfl⟩ := hfx'
      rfl
    have hEE : entries (mk (Sure.bunt : Sure S) [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))] []) =
        entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((gQ.bo, x0.laz), (gQ.bo + 1, x1.laz))]) xc.laz.bond) := by
      rw [hfx.1, hfx.2]; rfl
    rw [hxo] at h13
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
    obtain ⟨RB, GB, ResB, eB, TB⟩ := runOKGen_shut RR.1 hEE G09 hL (fun x hx => H.goal.sregs x hx) cxc hs1
      hadd dE cbE (GE.up uC) hK h13
    exact ⟨noWit, RB, GB, ResB, Tall.trans (TB region (fun e he => Ecp e (hEE ▸ he))),
      fun e he => by rw [eB] at he; cases he⟩

/-- **`%6` under `%next` at an entry-free goal, no premise.** -/
theorem closed0_n6 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N6 S Map lib N env :=
  fun hc _ _ Ha Hb => closed0_n6_ent lib N env hc Ha Hb

/-- **A `%6` on the `%done` spine**: the root, or the `q` of a `[7 p q]` root,
recursively, is a `%6` (`+comp` runs those under `%done`). -/
def SixAtDone : Nomm → Prop
  | Nomm.n6 _ _ _ => True
  | Nomm.n7 _ q => SixAtDone q
  | _ => False

/-- **`Frag0` under `%done`** when no `%6` is on its `%done` spine: a cons or
`[0 a]` from `NextGC0` at `[don re]`, `[1 k]` (`cm2_done_n1`), `[7 p q]`
(`cm2_done_n7`: `q` under `%done`, `p` in `NextGCS`). -/
theorem doneGS_frag0 (lib : Lib) (N : Needs) (env : CallEnv) {f : Noun} {nm : Nomm} (hf : Frag0 f nm)
    (hs : ¬ SixAtDone nm) : ∀ P, DoneGS S Map lib N env P f nm := by
  revert hs
  induction hf with
  | n0 ha => exact fun _ P => cm2_done_of_next (Or.inr (Or.inr ⟨_, by omega, rfl⟩)) (closedS_n0 lib N env ha P)
  | n1 k => exact fun _ P => cm2_done_n1 lib N env P k
  | cons hp hq _ _ =>
    exact fun _ P => doneGS_of_nextGC0 (Or.inl ⟨_, _, rfl⟩)
      (nextGC0_all_of (closed0_cons lib N env) (closed0_n7 lib N env) (closed0_n6 lib N env) (Frag0.cons hp hq) P)
  | n7 hp _ ihq => exact fun hs => cm2_done_n7 lib N env (nextGCS_consFrag lib N env hp) (ihq hs)
  | n6 _ _ _ _ _ => exact fun hs => absurd trivial hs

/-- **The contract on `Frag0` with no `%6` on its `%done` spine, no
premise**: `doneGS_frag0` (the closures of the cons, of `[7 p q]`
(`CompGenClassT.lean`) and of `%6`). -/
theorem contract_frag0_of6 (lib : Lib) (env : CallEnv) (N : Needs)
    {f : Noun} {nm : Nomm} (hf : Frag0 f nm) (hs : ¬ SixAtDone nm)
    {c : Straight Map} (h : finishLUC (S := S) (Map := Map) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  have H := finishLUC_contractGD (P := fun _ => True) lib N
    (fun hr => (doneGS_frag0 (S := S) (Map := Map) lib N env hf hs (fun _ => True) (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr).1) h
  ⟨H.1, fun s => H.2 s trivial⟩

end Comp
end SkaModel
end Formalization
