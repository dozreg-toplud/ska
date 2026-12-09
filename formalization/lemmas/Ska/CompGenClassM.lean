import lemmas.Ska.CompGenClassL
import lemmas.Ska.CompSixNxTag

/-!
# The `%done` top on `ConsFrag`: the unary contract with no premise

README Gaps 12.39, item 12.  Under `%done`, `[0 a]` and the cons begin with
the block `[don re]` and run under `%next (lazy-from-reg re)` into it
(`runLC_done_next`); that goal meets `PremG` (`cm2_premDon`), and a
`RunOKGen` run there with `GrowU` is `RunOKGD` under `%done`
(`runOKGD_done_of_gen`, the instance at the identity of `unaryGD_ok`, a
block behind the operand's run, which also serves `%4`, `%3`, `%5` under
`%done` in `CompGenFour0.lean`; `AgreeGA.restrict`).  `[1 k]`
under `%done` is the old tower's (`uokc_of_uok`, `RunOKGC.toB`,
`RunOKGB.toGD`).  `[7 p q]`: `q` under `%done` (the class itself), `p` under
`q`'s result in `NextGCS` (its `PremG` from `q`'s `RunOKGD` and the result
facts the class carries), `runOKGD_sevenG`.

* `DoneGS`: the class under `%done`: `RunOKGD` and, of the result, `LabUniq`,
  `Clean` needs, `SureApart` (what `p`'s `PremG` reads).
* `doneGS_consFrag`: every nomm of `ConsFrag` is in it at every `P`.
* `contract_consFrag`: the unary contract of every nomm of `ConsFrag`
  (`finishLUC_contractGD`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A block behind the operand's `RunOKGen` run is `RunOKGD`** (the
`RunOKGen` form of `unaryGTB_ok`, sharing its `sem` `unaryConv`): the
operand's `RunOKGen` (any flag, labels possibly repeated, with `GrowU`)
under `%next u (jmp0 o)`, `u` a sure goal of registers made between `g0`
and `g'` (`ha`), from the state `g'` after the blocks of the parent, those
blocks fixed by unproxying (`hfix`) and the block at `o` turning the
operand's product into `T` of it for the goal (`hblk`; `T` a crash on a
product that does not fit `u`, `hTf`), give `RunOKGD` of the whole for the
goal.  `u` is `lazy-from-reg a` for `%4` and `%3` (`T` the tone of the
operand), `[this a this a+1]` for `%5` (`eqqTone`, the operand the pair). -/
theorem unaryGD_ok {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb : Noun} {T : Trace → Tone → Tone}
    (hT : ∀ tm r, (∀ p, r ≠ Tone.zero p) → T tm r = r)
    (fw : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f = some r →
      ∃ n', n' ≤ n ∧ ∃ rb, minkF lib gul n' tm s fb = some rb ∧ r = T tm rb)
    (bw : ∀ {s gul : Noun} {tm : Trace} {rb : Tone}, P s → Mink lib gul tm s fb rb → Mink lib gul tm s f (T tm rb))
    {goal : CGoal S} {g0 g' g1 : Gen Map} {u : Sure S} {o : Nat} {nexp : NextL S} {Q : Wit} {x : Bool}
    (hTf : ∀ tm x, ¬ FitsS u x → T tm (Tone.zero x) = Tone.two tm)
    (hpre : Ext g0 g') (hgr : GrowU g0 g') (hcnd : g'.cond = g0.cond)
    (ha : ∀ r, NMem u.ned r → g0.re ≤ r ∧ r < g1.re)
    (ho : o < g'.bo) (hfr : Fresh g' (jmp0 o))
    (hp : RunOKGen lib N P fb (ofSure u) (jmp0 o) Q x g' g1 nexp) (Gu : GrowR g' g1)
    (hfix : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
      (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) →
      ∀ k, g0.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (unproxyBlob cf) = HoonMap.get g'.blocks k)
    (hblk : ∀ (c : Straight Map), Agree c g0 g' → ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ)
      (gul : Noun) (st : σ) (regs : Map (Option Noun)) (t tm : Trace) (x : Noun), Inv st →
      Forall2 (FrameRel lib (ν st)) t tm → HoldsN u.ned regs x →
      GoalSemCM lib O c gul Inv ν (Keep g0 g' goal) st regs t tm (jmp0 o) goal (T tm (Tone.zero x))) :
    RunOKGD lib N P f goal g0 g1 nexp := by
  have e0 : entries (ofSure u) = [] := entries_ofSure _
  have l1 := hp.re
  have b1 := hp.bo
  have r0 := hpre.1
  have b0 := hpre.2.1
  have hnedP : ∀ {ned : Need}, NedOK g0.re g1.re (SuOf nexp.laz) (GMem goal) ned →
      NedOK g'.re g1.re (SuOf nexp.laz) (GoalReg (ofSure u)) ned := fun hned =>
    hned.mono (Nat.le_refl _) r0 (fun _ _ h => Or.inr (Or.inl h)) (fun x hx hm => by
      rcases hm with hm | ⟨e, he, _⟩
      · have := ha x hm; omega
      · rw [e0] at he; cases he)
  have hkb : ∀ o', o' < g'.bo → HoonMap.get g1.blocks o' = HoonMap.get g'.blocks o' :=
    fun o' h => hp.keep o' h (by rw [e0]; simp)
  have lab' : ∀ e ∈ entries nexp.laz, g'.bo ≤ e.1 := fun e he =>
    (hp.labs e he).1.elim (fun h => by rw [e0] at h; cases h) (fun h => h.1)
  refine ⟨hpre.trans ⟨l1, b1, hp.drop, hkb⟩, hgr.toR.trans Gu, (condFresh_of_eq hpre.1 hcnd).trans hp.cfr, hp.lo,
    hp.hi, ?_, fun r hr => ?_, hp.dist, fun e he => ⟨(hp.eregs e he).1, fun r hr => ?_⟩,
    fun e he => ⟨by have := lab' e he; omega,
      (hp.labs e he).1.elim (fun h => by rw [e0] at h; cases h) (fun h => h.2), (hp.labs e he).2⟩,
    hp.labDisj,
    fun s hs hf => toneNec (T := T) (fun tm => hT tm _ (fun _ e => by cases e)) fw bw hs hTf (hp.nec s hs hf),
    hp.ncond, hp.econd, ?_, ?_⟩
  · rcases hp.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]; exact Or.inl (hfr.growG (L := ofSure u) ho Gu.toG)
  · rcases hp.regs r hr with h | h
    · have := ha r h; exact Or.inr ⟨this.1, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  · rcases (hp.eregs e he).2 r hr with ⟨e0', h0, _⟩ | h | h
    · rw [e0] at h0; cases h0
    · have := ha r h; exact ⟨Or.inr this.1, by omega⟩
    · exact ⟨Or.inr (by omega), h.2⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    obtain ⟨n', hn', rb, hb, rfl⟩ := fw hs hm
    exact goalSemCM_monoK (fun x hx => keepN_to_cut hned hx) _ _
      (unaryConv hT hTf hcnd hpre.1 l1 b1 hp.cfr hkb lab' hfix hblk hcf (ag st t).1
        (unaryKeep (o := o) hpre.1 ha l1 (ned := Need.ge g1.re ned) (fun x hx => (nmem_ge.mp hx).2)) htr
        (goalSemCM_monoK (fun x hx => keepN_of_cut hx) _ _
          (goalSemCMD_toCM (hp.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn') st t tm s0 s rb hI htr
            hs hb (fun st' t' => (ag st' t').restrict b0) (hnedP hned) regs hh hn))))
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨rb, hmb, G⟩ := hp.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => (ag st' t').restrict b0) (hnedP hned) regs hh hn res hres
    exact ⟨_, bw hs hmb, goalSemCM_monoK (fun x hx => keepN_to_cut hned hx) _ _ <|
      unaryConv hT hTf hcnd hpre.1 l1 b1 hp.cfr hkb lab' hfix hblk hcf (ag st t).1
      (unaryKeep (o := o) hpre.1 ha l1 (ned := Need.ge g1.re ned) (fun x hx => (nmem_ge.mp hx).2))
      htr
      (goalSemCM_monoK (fun x hx => keepN_of_cut hx) _ _ (goalSemCMD_toCM G))⟩

/-- The terminator of the block `+simple-next` makes for a goal `%done`
(`[don r]`) or `%pick` (`[brn r z o]`). -/
def simpleFin (r : Nat) : CGoal S → Termin
  | CGoal.pick z o => Termin.brn r z o
  | _ => Termin.don r

/-- **A `RunOKGen` run under `%next (lazy-from-reg r)` into the block of
`+simple-next`, with `GrowU`, is `RunOKGD` under `%done` or `%pick`**
(`[don r]`, `[brn r z o]`: `simpleFin`; labels possibly repeated):
`unaryGD_ok` with the identity, the block handing the product to the goal
(`goalSemCM_done_of_next`, `goalSemCM_pick_of_next`).  Track B30: at any register `r` from `g0.re`
and any start `q` of the run from `g0.re` (`+simple-next` at `g0`: `r = g0.re`, `q = r + 1`; the
direct call at `%pick`: `r` after the callee's registers, the run from `g0.re`, where it makes them),
the block fixed by unproxying because `r` has no `cond` (`hrq`: `r` below the run's start, or no
`cond` at the end). -/
theorem runOKGD_done_of_gen {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {Q : Wit} {x : Bool}
    {g0 g' : Gen Map} {nex : NextL S} {pk : Bool} {goal : CGoal S} {r q : Nat} (hg : SixGoal pk g0.bo goal)
    (hu : UpBelow g0) (hcb : CondBelow g0) (d0 : g0.drop = false) (hr0 : g0.re ≤ r) (hq0 : g0.re ≤ q)
    (hrq : r < q ∨ (r < g'.re ∧ HoonMap.get g'.cond r = Option.none))
    (R : RunOKGen lib N P f (ofSure (lazyReg r : Sure S)) (jmp0 g0.bo) Q x
      ({ g0 with re := q }.emitted ⟨[], [], simpleFin r goal⟩) g' nex)
    (Gu : GrowR ({ g0 with re := q }.emitted ⟨[], [], simpleFin r goal⟩) g') :
    RunOKGD lib N P f goal g0 g' nex := by
  have hr1 : r < g'.re := by
    rcases hrq with h | ⟨h, _⟩
    · have := R.re; simp only [emitted_re] at this; omega
    · exact h
  have hcf : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < q → HoonMap.get cf k = HoonMap.get g0.cond k) →
      (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g'.cond k) → unproxy cf r = r := fun cf h1 h2 =>
    unproxy_none (by
      rcases hrq with h | ⟨_, e⟩
      · rw [h1 r h]; exact condBelow_none hcb hr0
      · rw [h2 r hr1]; exact e)
  have core : ∀ (fin : Termin), JumpsBelow fin g0.bo → (∀ u : Nat → Nat, u r = r → renFin u fin = fin) →
      (∀ (c : Straight Map) (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ)
        (gul : Noun) (st : σ) (regs : Map (Option Noun)) (t tm : Trace) (x : Noun),
        HoonMap.get c.blocks g0.bo = some ⟨[], [], fin⟩ → Inv st →
        Forall2 (FrameRel lib (ν st)) t tm → HoldsN (lazyReg r : Sure S).ned regs x →
        GoalSemCM lib O c gul Inv ν (Keep g0 ({ g0 with re := q }.emitted ⟨[], [], fin⟩) goal) st regs t tm
          (jmp0 g0.bo) goal (Tone.zero x)) →
      RunOKGen lib N P f (ofSure (lazyReg r : Sure S)) (jmp0 g0.bo) Q x
        ({ g0 with re := q }.emitted ⟨[], [], fin⟩) g' nex →
      GrowR ({ g0 with re := q }.emitted ⟨[], [], fin⟩) g' → RunOKGD lib N P f goal g0 g' nex := by
    intro fin hjb hren hblk R Gu
    refine unaryGD_ok (T := fun _ r => r) (u := lazyReg r) (fun _ _ _ => rfl)
      (fun _ hm => ⟨_, Nat.le_refl _, _, hm, rfl⟩) (fun _ h => h) (fun _ x h => absurd (fitsS_lazyReg _ x) h)
      ((ext_reg_le hq0).trans (ext_emit _ _))
      (((grow_reg g0 q).trans (grow_emit (g := { g0 with re := q }) (b := ⟨[], [], fin⟩) hjb)).toU hu) rfl
      (fun y hy => by have h' : y = r := hy; subst h'; exact ⟨hr0, hr1⟩)
      (by simp [emitted_bo]) (fresh_emitted (by simpa using d0) rfl rfl) R Gu
      (fun cf h1 h2 k k0 k1 => ?_) ?_
    · have hk : k = g0.bo := by simp only [emitted_bo] at k1; omega
      subst hk
      have hb := emitted_get ({ g0 with re := q } : Gen Map) ⟨[], [], fin⟩ (by simpa using d0)
      simp only at hb
      rw [hb]
      simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil,
        hren _ (hcf cf (fun k hk => h1 k (by simpa [emitted_re] using hk)) h2)]
    · intro c hc σ Inv ν O gul st regs t tm x hI htr hx
      exact hblk c σ Inv ν O gul st regs t tm x
        (emitted_get' (by simpa using d0) (hc _ (by simp) (by simp [emitted_bo]))) hI htr hx
  cases goal with
  | next _ _ => exact hg.elim
  | done =>
    refine core (Termin.don r) (fun j hj => by simp [finJumps] at hj) (fun u e => by simp [renFin, e]) ?_ R Gu
    intro c σ Inv ν O gul st regs t tm x hb hI htr hx
    exact goalSemCM_done_of_next (K' := fun _ => True) hb
      ⟨fun _ => ⟨st, regs, hI, Needs.le_refl _, hx, fun _ _ => rfl, rfl⟩, fun nf => absurd (fitsS_lazyReg _ _) nf⟩
  | pick z o =>
    obtain ⟨-, hz, ho, hj⟩ := hg
    refine core (Termin.brn r z o) (fun j hj' => by
        simp only [finJumps, List.mem_cons, List.mem_nil_iff, or_false] at hj'
        rcases hj' with h | h
        · rw [h]; exact hj.1
        · rw [h]; exact hj.2)
      (fun u e => by simp [renFin, e, renJmp_nil _ hz, renJmp_nil _ ho]) ?_ R Gu
    intro c σ Inv ν O gul st regs t tm x hb hI htr hx
    exact goalSemCM_pick_of_next (K' := fun _ => True) (fun _ _ => trivial) htr hb
      ⟨fun _ => ⟨st, regs, hI, Needs.le_refl _, hx, fun _ _ => rfl, rfl⟩, fun nf => absurd (fitsS_lazyReg _ _) nf⟩

/-- **The goal `%next (lazy-from-reg re)` into `[don re]` meets `PremG`**,
from a state as a compile has it. -/
theorem cm2_premDon {g0 : Gen Map} {fin : Termin} (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0) (hcl : Clear g0)
    (hcb : CondBelow g0) (hjb : JumpsBelow fin g0.bo) :
    PremG (Map := Map) (ofSure (lazyReg g0.re : Sure S)) (jmp0 g0.bo)
      ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], fin⟩) := by
  have e0 : entries (ofSure (lazyReg g0.re : Sure S)) = [] := entries_ofSure _
  have G1 : GrowU ({ g0 with re := g0.re + 1 } : Gen Map)
      ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], fin⟩) :=
    growU_emit (g := { g0 with re := g0.re + 1 }) (b := ⟨[], [], fin⟩)
      hjb hu
  have nE : ∀ e, e ∉ entries (ofSure (lazyReg g0.re : Sure S)) := fun e he => by rw [e0] at he; cases he
  refine
    { goal := ⟨(by simp only [Gen.emitted]; omega), ⟨(by simp only [jmp0]; omega),
          (by simp only [jmp0, Gen.emitted]; omega)⟩,
        (fun e he => absurd he (nE e)), (fun e he => absurd he (nE e)),
        (by unfold LabDisj; rw [e0]; exact List.Pairwise.nil), ?_, (fun r hr => ?_)⟩
      nc := fun r hr => ?_
      ec := fun e he => absurd he (nE e)
      lu := Raw.labUniq_ofSure _
      cl := ?_
      ecl := fun e he => absurd he (nE e)
      sa := fun e he => absurd he (nE e)
      ta := rfl
      bo := by simp only [Gen.emitted]; omega
      drop := by simp only [Gen.emitted]; exact d0
      up := G1.up hu
      clr := Clear.growU (g := ({ g0 with re := g0.re + 1 } : Gen Map)) hcl G1
      cb := fun k hk => by have := hcb k hk; simp only [Gen.emitted] at this ⊢; omega }
  · first | trivial | simp [Distinct, lazyReg, ofSure]
  · simp only [lazyReg, ofSure, NMem] at hr; subst hr; simp only [Gen.emitted]; omega
  · simp only [lazyReg, ofSure, NMem] at hr; subst hr; exact condBelow_none hcb (Nat.le_refl _)
  · first | trivial | simp [Clean, lazyReg, ofSure]

section Done
variable (S Map)

/-- **The class under `%done`** (`pk` false), or **under `%pick` as a test**
(`pk` true; the goals of `SixGoal`): from a state as a compile has it, a run
meets `RunOKGD`, and its result `LabUniq`, `Clean` needs and `SureApart`
(what a later part's `PremG` reads, and what a `%6` reads of its test), and
the tag clause (`TagCS`, the result's entries' blocks tagged with the region
as a suffix: what `+sect` of a `%6` reads of its test). -/
def DoneGS (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) (pk : Bool) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g2 : Gen Map} {nex : NextL S} (goal : CGoal S),
    SixGoal pk g0.bo goal → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm goal.toL region g0 = some (nex, g2) →
    RunOKGD (Map := Map) lib N P f goal g0 g2 nex ∧ Raw.LabUniq nex.laz ∧
      Clean nex.laz.sure.ned ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) ∧ SureApart nex.laz ∧
      TagCS region g0 g2 ∧ ∀ e ∈ entries nex.laz, TagOK region g2 e.1

end Done

/-- **`[0 axe]` (`axe ≥ 1`) and the cons under `%done`**, from `NextGCS`
at the goal into `[don re]`. -/
theorem cm2_done_of_next {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hs : (∃ p q, nm = Nomm.cons p q) ∨ (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax))
    (H : NextGCS (S := S) (Map := Map) lib N env P f nm) (T : TagCA (S := S) (Map := Map) env nm) :
    DoneGS S Map lib N env P f nm false := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain rfl := hg.done
  simp only [CGoal.toL] at hr
  rw [runLC_done_next env sup hs region g0] at hr
  obtain ⟨Q, R, gu, nr, Res, FS⟩ :=
    H (cm2_premDon (fin := Termin.don g0.re) b0 d0 hu hcl hcb (fun j hj => by simp [finJumps] at hj)) hr
  obtain ⟨T1, E1⟩ := T (by simpa [Gen.emitted] using d0) (fun e he => by simp [entries_ofSure] at he) hr
  exact ⟨runOKGD_done_of_gen (pk := false) (goal := CGoal.done) rfl hu hcb d0 (Nat.le_refl _) (Nat.le_succ _)
    (Or.inl (Nat.lt_succ_self _)) R gu, Res.lu, Res.cl, Res.ecl, Res.sa, TagCS.trans (by exact TagCS.of_eqs rfl rfl rfl) T1,
    E1⟩

/-- **`[1 k]` under `%done`** (the old tower's `UOKC`). -/
theorem cm2_done_n1 (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (k : Noun) :
    DoneGS S Map lib N env P (quote k) (Nomm.n1 k) false := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  obtain rfl := hg.done
  simp only [CGoal.toL] at hr
  have M1 : MinkEq lib P (quote k) (Nomm.n1 k) := genFrag_minkEq (GenFrag.n1 k) lib P
  have U := uokc_of_uok (S := S) (Map := Map) lib env
    (uok_x lib (FragX.frag (S := S) (nm := Nomm.n1 k) fun _ => trivial)) M1
  have R := U.run (sup := sup) (goal := CGoal.done) (region := region) trivial trivial trivial trivial trivial
    (by simp [Comp.sixCount]) b0 d0 hu hcl hcb (fun r hr => hr.elim) hr
  have hl : nex.laz = ofSure Sure.bunt := by
    simp only [runLC, runLCG, runLCX, bind_apply, re_apply, emit_apply, Option.bind_some, pure_apply, Option.some.injEq,
      Prod.mk.injEq] at hr
    rw [← hr.1]
  have T2 : TagCS region g0 g2 := by
    simp only [runLC, runLCG, runLCX, bind_apply, re_apply, emit_apply, Option.bind_some, pure_apply, Option.some.injEq,
      Prod.mk.injEq] at hr
    rw [← hr.2]; exact TagCS.of_eqs rfl rfl rfl
  have e0 : entries nex.laz = [] := by rw [hl]; exact entries_ofSure _
  have nE : ∀ e, e ∉ entries nex.laz := fun e he => by rw [e0] at he; cases he
  refine ⟨(R.toB (N := N)).toGD e0 (fun r h => by
      have := h.mem; rw [hl] at this; simp [ofSure, Sure.bunt, NMem] at this),
    (by rw [hl]; exact Raw.labUniq_ofSure _), ?_, (fun e he => absurd he (nE e)),
    (fun e he => absurd he (nE e)), T2, fun e he => absurd he (nE e)⟩
  rw [hl]
  first | trivial | simp [Clean, ofSure, Sure.bunt]

/-- **Growth from every base below the re-pointed labels** (track B28): a run that may re-point the
goal labels `labs` where `R` holds grows as `GrowR` from every gen `gb` it grew from whose blocks end at
or below each of those labels (the base of a cons whose parked label the run re-points: the parked
block is new to the cons).  With no label re-pointed it is `GrowR g0 g1` (`GrowR.toFrom`,
`GrowFrom.toR`). -/
def GrowFrom (R : Nat → Prop) (labs : List Nat) (g0 g1 : Gen Map) : Prop :=
  ∀ gb : Gen Map, GrowR gb g0 → (∀ a ∈ labs, R a → gb.bo ≤ a) → GrowR gb g1

theorem GrowR.toFrom {R : Nat → Prop} {labs : List Nat} {g0 g1 : Gen Map} (h : GrowR g0 g1) :
    GrowFrom R labs g0 g1 :=
  fun _ hb _ => hb.trans h

theorem GrowFrom.toR {R : Nat → Prop} {labs : List Nat} {g0 g1 : Gen Map} (h : GrowFrom R labs g0 g1)
    (hR : ∀ a ∈ labs, ¬ R a) : GrowR g0 g1 :=
  h g0 (GrowR.refl g0) fun a ha hr => absurd hr (hR a ha)

/-- **`NextG7`'s clauses for any run under `%next`** (track B14), at the goals `E`
allows: `NextG7` of a nomm is `RunG7` of its `runLC` at every `sup`; the first part of
a cons whose half is parked behind the second part runs in `RunG7` at flat goals
(`runOKGen_consG0`'s `Hps`).  Track B28: over the goal labels `R` the run may re-point
(`RepointG`, `+fork`'s `insertHop`), growing as `GrowFrom R`; `NextG7` is the instance at
no label, where `GrowFrom` is `GrowR` and the re-point clause is the old `¬ RepointG`.
Track B32 (BF3's notes 8.2): the TAG-REGION parameter `pre`: the run's region is `pre ++ region`, the
goal's entries are asked `TagOK region` (its tail), and the tags and `cond` change, and the result's
entries are tagged, within that tail.  `pre = []` (the default) is the old statement (`[] ++ region` is
`region`): `NextG7` and every caller; `pre = [rid]` is the class at the kids of a `+fork` (`KidG7`), whose
entries carry the parked block's tag (`TagOK region`, `kid_tag`) while the branch runs in `rid :: region`. -/
abbrev RunG7 (R : Nat → Prop) (E : Lazy S → Prop) (lib : Lib) (N : Needs) (P : Noun → Prop) (f : Noun)
    (run : CGoalL S → List Nat → CM Map (NextL S)) (pre : List Nat := []) : Prop :=
  ∀ {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S},
    PremG (Map := Map) L th g0 → E L → (∀ e ∈ entries L, TagOK region g0 e.1) →
    run (CGoalL.next L th) (pre ++ region) g0 = some (nex, g1) →
    ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowFrom R ((entries L).map Prod.fst) g0 g1 ∧
      (∀ a ∈ (entries L).map Prod.fst, RepointG g0 g1 a → R a) ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1

/-- **`RunG7` at more re-pointable labels** (track B28). -/
theorem RunG7.monoR {R R' : Nat → Prop} {E : Lazy S → Prop} {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun}
    {run : CGoalL S → List Nat → CM Map (NextL S)} {pre : List Nat}
    (h : RunG7 (S := S) (Map := Map) R E lib N P f run pre)
    (hR : ∀ L, E L → ∀ a ∈ (entries L).map Prod.fst, R a → R' a) :
    RunG7 (S := S) (Map := Map) R' E lib N P f run pre :=
  fun G hE hT hr =>
    let ⟨Q, Ru, g, n, r, T, Et⟩ := h G hE hT hr
    ⟨Q, Ru, fun gb hb hl => g gb hb fun a ha hr => hl a ha (hR _ hE a ha hr),
      fun a ha hp => hR _ hE a ha (n a ha hp), r, T, Et⟩

/-- **What `[7 p q]` asks of `p`**, at the goals `E` allows (`q`'s
results): the run meets `RunOKGen`, grows as `GrowU`, re-points no goal
entry, meets `ResG`, and the tag clause from the goal's entries' tags
(`RunG7` of `runLC env sup nm` at every `sup`).  At
every goal it is `NextGCS` with `TagCA` (`NextGCS.to7`); at the entry-free
goals it is `NextGC0` (`NextGC0.to7`, `CompGenClassS.lean`). -/
abbrev NextG7 (E : Lazy S → Prop) (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) :
    Prop :=
  ∀ {sup : Option Nomm}, RunG7 (S := S) (Map := Map) (fun _ => False) E lib N P f (runLC env sup nm)

theorem NextGCS.to7 {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : NextGCS (S := S) (Map := Map) lib N env P f nm) (ht : TagCA (S := S) (Map := Map) env nm) :
    NextG7 (S := S) (Map := Map) (fun _ => True) lib N env P f nm :=
  fun H _ hE hr =>
    let ⟨Q, R, g, n, r, _⟩ := h H hr
    let T := ht H.drop hE hr
    ⟨Q, R, g.toFrom, n, r, T.1, T.2⟩

/-- **`[7 p q]` under `%done` or `%pick`** (`pk`): `q` at the goal, `p` in
`NextG7` at `q`'s results (`E`: any, with `p` in `NextGCS`, since a result
may have entries; or entry-free, with `p` in `NextGC0`). -/
theorem cm2_done_n7 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fb fc : Noun} {p q : Nomm}
    {pk : Bool} {E : Lazy S → Prop} (M : MinkC7 lib P f fb fc)
    (Hp : NextG7 (S := S) (Map := Map) E lib N env P fb p)
    (hE : ∀ {sup : Option Nomm} {goal : CGoal S} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
      runLC env sup q goal.toL region g0 = some (nex, g1) → E nex.laz)
    (Hq : DoneGS S Map lib N env (Img lib P fb) fc q pk) :
    DoneGS S Map lib N env P f (Nomm.n7 p q) pk := by
  intro sup region g0 g2 nex goal hg b0 d0 hu hcl hcb hr
  rw [runLC_n7] at hr
  obtain ⟨nx, g1, h1, h2⟩ := bind_some hr
  obtain ⟨Rq, lu, cl, ecl, sa, Tq, Eq⟩ := Hq goal hg b0 d0 hu hcl hcb h1
  simp only [NextL.goal] at h2
  have hta : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · cases goal with
      | done => exact e.elim
      | pick z o =>
        rcases e with e | e
        · rw [e]; exact hg.2.1
        · rw [e]; exact hg.2.2.1
      | next _ _ => exact hg.elim
  have Hp' : PremG (Map := Map) nx.laz nx.th g1 :=
    { goal := Rq.goalOut b0 (fun r hr => absurd hr (hg.noMem r)), nc := Rq.ncond, ec := Rq.econd, lu := lu, cl := cl,
      ecl := ecl, sa := sa, ta := hta, bo := Nat.le_trans b0 Rq.ext.2.1, drop := Rq.ext.2.2.1.trans d0,
      up := Rq.grow.up hu, clr := hcl.growR Rq.grow, cb := Rq.cfr.below hcb }
  obtain ⟨Qp, Rp, gup, nrp, Resp, T2, E2⟩ := Hp Hp' (hE h1) Eq h2
  replace gup := gup.toR fun _ _ h => h
  exact ⟨runOKGD_sevenG M Rq Rp (Rq.grow.trans gup) gup.toG (fun r hr => absurd hr (hg.noMem r)), Resp.lu,
    Resp.cl, Resp.ecl, Resp.sa, Tq.trans T2, E2⟩

/-- **`ConsFrag` is in `CallTreeA`**, so it meets `TagCA`
(`tagCA_callTreeA`). -/
theorem ConsFrag.callTree {f : Noun} {nm : Nomm} (h : ConsFrag f nm) : CallTreeA true f nm := by
  induction h with
  | n0 _ => exact CallTreeA.n0 _
  | n1 k => exact CallTreeA.n1 k
  | cons hp hq ihp ihq =>
    obtain ⟨a1, a2, rfl⟩ := genFrag_cell hp.toGen
    have := CallTreeA.cons ihp ihq
    simpa using this
  | n7 _ _ ihp ihq => exact CallTreeA.seven ihp ihq

/-- **Every nomm of `ConsFrag` is in the class under `%done`**, at every `P`. -/
theorem doneGS_consFrag (lib : Lib) (N : Needs) (env : CallEnv) {f : Noun} {nm : Nomm} (hf : ConsFrag f nm) :
    ∀ P, DoneGS S Map lib N env P f nm false := by
  induction hf with
  | n0 ha =>
    intro P
    exact cm2_done_of_next (Or.inr (Or.inr ⟨_, by omega, rfl⟩)) (closedS_n0 lib N env ha (minkEq_n0 lib P _))
      (tagCA_callTreeA env (CallTreeA.n0 _))
  | n1 k => intro P; exact cm2_done_n1 lib N env P k
  | cons hp hq ihp ihq =>
    intro P
    exact cm2_done_of_next (Or.inl ⟨_, _, rfl⟩) (nextGCS_consFrag lib N env (ConsFrag.cons hp hq) P)
      (tagCA_callTreeA env (ConsFrag.cons hp hq).callTree)
  | n7 hp hq ihp ihq =>
    exact fun P => cm2_done_n7 (E := fun _ => True) lib N env (minkC7_seven lib P _ _)
      (NextGCS.to7 (nextGCS_consFrag lib N env hp P) (tagCA_callTreeA env hp.callTree)) (fun _ => trivial) (ihq _)

/-- **THE UNARY CONTRACT ON `ConsFrag`, no premise**: the whole-subject code
that `+comp`'s model makes of a nomm built of `[0 a]` (`a ≥ 1`), `[1 k]`,
the cons and `[7 p q]` has the need `this` and meets both halves of the
contract for its formula, at every subject. -/
theorem contract_consFrag (lib : Lib) (env : CallEnv) (N : Needs) {f : Noun} {nm : Nomm} (hf : ConsFrag f nm)
    {c : Straight Map} (h : finishLUC (S := S) (Map := Map) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  have H := finishLUC_contractGD (P := fun _ => True) lib N
    (fun hr => (doneGS_consFrag (S := S) (Map := Map) lib N env hf (fun _ => True) CGoal.done rfl (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr).1) h
  ⟨H.1, fun s => H.2 s trivial⟩

end Comp
end SkaModel
end Formalization
