import proofs.Sound.Compile.FinGate
import proofs.Sound.Run.RunShapeOpen
import proofs.Sound.Run.RunBondPos

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The checked walk of `+coerce-lazy` does not fail

`coerceLazyLT` (`FinPre.lean`) is the model of `+coerce-lazy` with ONE check: (TRIES-ANY-RE) of every open call
behind each `+soft-ask`.  The finish track's fold (`walk_fold`) takes "the checked walk returns" as a
hypothesis.  Here it is a theorem: where the walk of the model returns, the checked walk returns the same state
(`walk_T`), from the three facts of the recorded requests (`ReqsAll`, `proofs/Sound/Run/RunSoftTries.lean`) kept along
the walk.  All of it is STATIC: no run of code is read.

What an ask must give (`triesAll_asked`), and where each comes from:

* (N) the node of the new request is apart from the node of every recorded request of the call: the node of
  the label is ((LAB-REQ) of `ReqN`), the nodes of two asks at one label are apart when none of the axes holds
  the other (`softRel_apart`), and the asks of `sure-loop` at a soft label are at the axes of the leaves of the
  walk, which are siblings (`sib_apart`).  At a soft label NO ask goes through `.up`: `+uses-up` guards it
  (`askWhole`), so every ask is at the axis `x` of the part itself.
* (C) the strict cover of the new request alone: `shape_reqCov`, from (ENT-SHAPE) of the part of the entry's
  need at the axis (`SubSh`, `proofs/Sound/Run/RunShapeOpen.lean`).
* (F) no op of the body of the block of the bond names a register of the need of a try of the new request: an
  op of the body in front of the walk names no register below the top of the callee's need at the node of a
  soft label of the call ((BOND-POS), second half), and a `%mov r d` that the walk puts there names a register
  of the function's need (`r`, free of every open call) and a register that is pending no more (`d`).

* Section 0: the checked walk at blocks (moved here from `FinAdapt.lean`, word for word).
* Section 1: the invariant `RI` (the three facts, (REQ-SHAPE), and the registers of the bodies of the bonds),
  what a step keeps (`CExt`).
* Section 2: the steps: an ask (`ask_T`), ops in front of a block (`front_gen`), `re-gen` grows (`grow_R`), a
  step that touches one block that is no block of a bond (`Fr`, `RI.frame`).
* Section 3: `sure-loop` at a soft label (`loop_T`).
* Section 4: one entry (`entry_T`), the fold (`ents_T`), the walk (`walk_T`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 0. The checked walk at blocks: with no soft label at the need no ask is made, so no check -/

theorem sofpGet_bind {α : Type} (o : Nat) (k : Option SoftPart → CMS TM α) (s : GenSf TM) :
    (sofpGet o >>= k) s = k (HoonMap.get s.sofp o) s := rfl

theorem sureNoneT_none (o : Nat) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    sureNoneT o Option.none up tgt = sureNoneS o Option.none up tgt := by
  unfold sureNoneT sureNoneS
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    cases up with
    | none => rfl
    | some u => rfl

/-- At a block that is no soft label the checked loop is the loop of the model: no ask, no check. -/
theorem sureLoopT_none (o blk : Nat) : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need),
    sureLoopT o blk Option.none up x nd tgt = sureLoopS o blk Option.none up x nd tgt
  | Need.none, up, x, tgt => by simp only [sureLoopT, sureLoopS, sureNoneT_none]
  | Need.lax _ _ _ _, up, x, tgt => by simp only [sureLoopT, sureLoopS]
  | Need.this r, up, x, tgt => by simp only [sureLoopT, sureLoopS]
  | Need.pair p q, up, x, tgt => by
    cases tgt with
    | none => simp only [sureLoopT, sureLoopS]
    | this d => simp only [sureLoopT, sureLoopS, sureNoneT_none]
    | both d th tt => simp only [sureLoopT, sureLoopS, sureNoneT_none]
    | lax g r th tt =>
      simp only [sureLoopT, sureLoopS, sureLoopT_none o blk p _ _ th, sureLoopT_none o blk q _ _ tt]
    | pair tp tq =>
      simp only [sureLoopT, sureLoopS, sureLoopT_none o blk p _ _ tp, sureLoopT_none o blk q _ _ tq]
  | Need.both r h t, up, x, tgt => by
    cases tgt with
    | none => simp only [sureLoopT, sureLoopS]
    | this d => simp only [sureLoopT, sureLoopS]
    | lax g d th tt => simp only [sureLoopT, sureLoopS]
    | pair tp tq =>
      have e : askWhole Option.none h t tp tq = false := by simp [askWhole]
      simp only [sureLoopT, sureLoopS, sureLoopT_none o blk h _ _ tp, sureLoopT_none o blk t _ _ tq, e,
        Bool.false_eq_true, ite_false]
    | both d th tt =>
      have e : askWhole Option.none h t th tt = false := by simp [askWhole]
      simp only [sureLoopT, sureLoopS, sureLoopT_none o blk h _ _ th, sureLoopT_none o blk t _ _ tt, e,
        Bool.false_eq_true, ite_false]

theorem coerceLazyT_block {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s : GenSf TM}
    (hp : HoonMap.get s.sofp o = none) : coerceLazyT ned o sur less s = coerceLazyS ned o sur less s := by
  unfold coerceLazyT coerceLazyS
  rw [sofpGet_bind, sofpGet_bind, hp]
  simp only [sureLoopT_none]

variable {mine : Rets} {need : Bell → Option NeedOrd}

/-! ## 1. The invariant of the requests, and what a step keeps -/

/-- The register `y` stands below the top of the callee's need at the node of no soft label of the call `o`
((BOND-POS), second half, of one register). -/
def LabFree (s : GenSf TM) (o : Nat) (c : SoftCall) (y : Nat) : Prop :=
  ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y

/-- **The invariant of the requests along the walk**, with the pending registers `P`: the three facts of the
recorded requests of every open call; (REQ-SHAPE); and every register that an op of the body of the block of a
bond names stands below the top of the callee's need at the node of no soft label of the call, or is no
recorded and no pending need register of the call. -/
structure RI (s : GenSf TM) (P : Nat → Nat → Prop) : Prop where
  reqs : ReqsAll s
  sh : ReqShAll s
  bf : ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get s.g.blocks o = some bO →
    ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op, LabFree s o c y ∨ ¬ NdP P o c y

theorem RI.shrink {s : GenSf TM} {P P' : Nat → Nat → Prop} (h : RI s P) (hP : ∀ o r, P' o r → P o r) : RI s P' :=
  ⟨h.reqs, h.sh, fun o c hc bO hbO op hop y hy =>
    (h.bf o c hc bO hbO op hop y hy).imp (fun hl => hl) (fun hn hn' => hn (NdP.mono hP hn'))⟩

/-- **What a step keeps of the records**: an open call behind the step was open, with the same need, and each
of its recorded requests was recorded or is at a node of `N`. -/
def CExt (s s' : GenSf TM) (N : Nat → Nat → Prop) : Prop :=
  ∀ o2 c', HoonMap.get s'.soft o2 = some c' → ∃ c, HoonMap.get s.soft o2 = some c ∧ c'.ned = c.ned ∧
    ∀ q ∈ c'.req, q ∈ c.req ∨ N o2 q.2.2.1

theorem CExt.ofSoft {s s' : GenSf TM} (N : Nat → Nat → Prop) (h : s'.soft = s.soft) : CExt s s' N :=
  fun o2 c' hc' => ⟨c', by rw [← h]; exact hc', rfl, fun q hq => Or.inl hq⟩

theorem CExt.trans {s s1 s2 : GenSf TM} {N : Nat → Nat → Prop} (h1 : CExt s s1 N) (h2 : CExt s1 s2 N) :
    CExt s s2 N := by
  intro o2 c2 hc2
  obtain ⟨c1, hc1, e1, q1⟩ := h2 o2 c2 hc2
  obtain ⟨c0, hc0, e0, q0⟩ := h1 o2 c1 hc1
  exact ⟨c0, hc0, e1.trans e0, fun q hq => (q1 q hq).elim (fun h => q0 q h) Or.inr⟩

theorem CExt.mono {s s' : GenSf TM} {N N' : Nat → Nat → Prop} (h : CExt s s' N) (hN : ∀ o n, N o n → N' o n) :
    CExt s s' N' := by
  intro o2 c' hc'
  obtain ⟨c, hc, e, hq⟩ := h o2 c' hc'
  exact ⟨c, hc, e, fun q hq' => (hq q hq').imp (fun h => h) (hN o2 _)⟩

/-- The need in the record of the call `o` is `cn`. -/
def NedAt (s : GenSf TM) (o : Nat) (cn : Need) : Prop := ∀ c, HoonMap.get s.soft o = some c → c.ned = cn

theorem NedAt.ext {s s' : GenSf TM} {o : Nat} {cn : Need} {N : Nat → Nat → Prop} (h : NedAt s o cn)
    (hX : CExt s s' N) : NedAt s' o cn := fun c' hc' => by
  obtain ⟨c, hc, e, _⟩ := hX o c' hc'
  rw [e]; exact h c hc

/-- A node of the place of an axis at or under `x`, at the label with the part `p`. -/
def PlU (p : SoftPart) (x n : Nat) : Prop := ∃ y p', under x y ∧ softRel p.node p.pre y = some (n, p')

/-- The node of every recorded request of the call of the label is apart from the place of every axis at or
under `x`. -/
def HN (s : GenSf TM) (p : SoftPart) (x : Nat) : Prop :=
  ∀ c, HoonMap.get s.soft p.o = some c → ∀ q ∈ c.req, ∀ y n' p', under x y →
    softRel p.node p.pre y = some (n', p') → NApart n' q.2.2.1

theorem underP_two (x : Nat) : under x (2 * x) := ⟨2, by omega, (pegF_2 x).symm⟩

theorem underP_three (x : Nat) : under x (2 * x + 1) := ⟨3, by omega, (pegF_3 x).symm⟩

theorem HN.sub {s : GenSf TM} {p : SoftPart} {x x' : Nat} (h : HN s p x) (hu : under x x') : HN s p x' :=
  fun c hc q hq y n' p' hy hr => h c hc q hq y n' p' (under_trans hu hy) hr

theorem HN.soft {s s' : GenSf TM} {p : SoftPart} {x : Nat} (h : HN s p x) (e : s'.soft = s.soft) : HN s' p x :=
  fun c hc q hq y n' p' hy hr => h c (by rw [← e]; exact hc) q hq y n' p' hy hr

theorem PlU.sub {p : SoftPart} {x x' n : Nat} (hu : under x x') (h : PlU p x' n) : PlU p x n := by
  obtain ⟨y, p', hy, hr⟩ := h
  exact ⟨y, p', under_trans hu hy, hr⟩

/-- Parts of the two halves of a cell: none holds the other. -/
theorem sib_apart {x y1 y2 : Nat} (hx : 1 ≤ x) (h1 : under (2 * x) y1) (h2 : under (2 * x + 1) y2) :
    ¬ under y1 y2 ∧ ¬ under y2 y1 := by
  have key : ∀ y, under (2 * x) y → under (2 * x + 1) y → False := fun y a b => by
    rcases under_comp (by omega) (by omega) y a b with c | c
    · exact not_under_sib hx c
    · have := under_le c; omega
  exact ⟨fun h => key y2 (under_trans h1 h) h2, fun h => key y1 h1 (under_trans h2 h)⟩

/-- Behind the walk of the first half, the recorded requests are apart from the places of the second. -/
theorem HN.sib {s s1 : GenSf TM} {p : SoftPart} {x : Nat} (hx : 1 ≤ x) (h : HN s p x)
    (hX : CExt s s1 (fun o2 n => o2 = p.o ∧ PlU p (2 * x) n)) : HN s1 p (2 * x + 1) := by
  intro c' hc' q hq y n' p' hy hr
  obtain ⟨c, hc, _, hq'⟩ := hX p.o c' hc'
  rcases hq' q hq with hold | ⟨_, y1, p1, hy1, hr1⟩
  · exact h c hc q hold y n' p' (under_trans (underP_three x) hy) hr
  · have ha := sib_apart hx hy1 hy
    exact softRel_apart hr hr1 ⟨ha.2, ha.1⟩

/-! ## 2. The steps -/

theorem checkS_mk {C : GenSf TM → Prop} {s : GenSf TM} (h : C s) : checkS C s = some ((), s) := by
  unfold checkS
  rw [ite_eq_left h]

/-- **The step at an ask**: the checked ask returns the state of the ask; the invariant of the walk, the
invariant of the requests, and the new request is at the place of the axis. -/
theorem ask_T {s s' : GenSf TM} {P : Nat → Nat → Prop} {l src x : Nat} {nd : Need} {p : SoftPart} {cn : Need}
    (h : softAsk l src nd x s = some ((), s')) (hW : WI mine need s P) (hR : RI s P)
    (hp : HoonMap.get s.sofp l = some p) (hsrc : FreeAll s P src) (hP : ∀ r ∈ flattenNeed nd, P p.o r)
    (hnd : (flattenNeed nd).Nodup) (hnl : noLax nd = true) (hcn : NedAt s p.o cn) (hS : SubSh cn p x nd)
    (hN : ∀ c, HoonMap.get s.soft p.o = some c → ∀ q ∈ c.req, ∀ n' p',
      softRel p.node p.pre x = some (n', p') → NApart n' q.2.2.1) :
    softAskT l src nd x s = some ((), s') ∧
      (WI mine need s' (cut P p.o (flattenNeed nd)) ∧ WExt s P s' (cut P p.o (flattenNeed nd))) ∧
      RI s' (cut P p.o (flattenNeed nd)) ∧
      CExt s s' (fun o2 n => o2 = p.o ∧ ∃ p', softRel p.node p.pre x = some (n, p')) := by
  obtain ⟨p0, node, pre, c, hp0, hrel, hc, e'⟩ := softAsk_some h hW.pre.ok.nodrop
  have hpp : p0 = p := Option.some.inj (hp0.symm.trans hp)
  subst hpp
  have e2 : s' = asked s p0.o c (src, nd, node, pre) := e'
  subst e2
  have ecn : c.ned = cn := hcn c hc
  have hsh : ShapeE c.ned node nd pre := by rw [ecn]; exact (hS node pre hrel).1
  have hN' : ∀ q' ∈ c.req, NApart node q'.2.2.1 := fun q hq => hN c hc q hq node pre hrel
  have hC : ReqCov c (src, nd, node, pre) :=
    shape_reqCov (c := c) (q := (src, nd, node, pre)) hsh hnl (hW.pre.ok.dom.shape p0.o c hc).nodup
  have hF : ReqFree s p0.o c (src, nd, node, pre) := by
    intro bO hbO op hop y hy hyt
    have ht := shape_triesAt c.sur c.b.less c.ned node nd pre hsh y hyt
    rcases hR.bf p0.o c hc bO hbO op hop y hy with hl | hn
    · have hp1 : p0.node ≠ 0 := fun e => ht.1 (by rw [e] at hrel; exact softRel_zero hrel)
      have hu : under p0.node node := (softRel_under hrel).resolve_left ht.1
      exact hl l p0 hp rfl hp1
        (BelowAt.up c.ned 1 p0.node node y (Nat.le_refl 1) (under_one_of (by omega)) hu ht.2)
    · exact hn (Or.inr (hP y (triesRegs_sub c.sur c.b.less (src, nd, node, pre) hyt)))
  have hT : TriesAll (asked s p0.o c (src, nd, node, pre)) :=
    triesAll_asked hW.tries hc (hR.reqs p0.o c hc) hN' hC hF
  have hrun : softAskT l src nd x s = some ((), asked s p0.o c (src, nd, node, pre)) := by
    unfold softAskT
    exact bindS_mk h (checkS_mk hT)
  refine ⟨hrun, step_ask hW hrun hp hsrc hP hnd, ⟨fun o2 e2 h2 => ?_, fun o2 e2 h2 q hq => ?_,
    fun o2 e2 h2 bO hbO op hop y hy => ?_⟩, fun o2 e2 h2 => ?_⟩
  · rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
    · exact (hR.reqs p0.o c hc).ask hN' hC hF
    · exact ReqsOK.other (o := p0.o) (c := c) (q := (src, nd, node, pre)) (hR.reqs o2 e2 h2')
  · rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact ⟨hsh, hnl, softRel_pre_ne hrel, fun axs hax => (hS node pre hrel).2 axs (by rw [← ecn]; exact hax)⟩
      · exact hR.sh p0.o c hc q hq'
    · exact hR.sh o2 e2 h2' q hq
  · have hbO' : HoonMap.get s.g.blocks o2 = some bO := hbO
    rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
    · exact (hR.bf p0.o c hc bO hbO' op hop y hy).imp (fun hl => hl)
        (fun hn hn' => hn ((ndP_ask (q := (src, nd, node, pre)) hP (Or.inr ⟨rfl, rfl⟩) _).1 hn'))
    · exact (hR.bf o2 e2 h2' bO hbO' op hop y hy).imp (fun hl => hl)
        (fun hn hn' => hn ((ndP_ask (q := (src, nd, node, pre)) (e0 := e2) hP (Or.inl ⟨hne, rfl⟩) _).1 hn'))
  · rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
    · exact ⟨c, hc, rfl, fun q hq => (List.mem_cons.1 hq).elim
        (fun e => Or.inr ⟨rfl, by rw [e]; exact ⟨pre, hrel⟩⟩) Or.inl⟩
    · exact ⟨e2, h2', rfl, fun q hq => Or.inl hq⟩

/-- **Ops in front of a block**: the invariant of the requests is kept when, where the block is the block of a
bond, every register of the ops is no recorded and no pending need register of the call behind the step. -/
theorem front_gen {s : GenSf TM} {P P' : Nat → Nat → Prop} {x : Nat} {bX : Blob} {ops : List Pole}
    (hR : RI s P) (hbX : HoonMap.get s.g.blocks x = some bX) (hP : ∀ o r, P' o r → P o r)
    (hreg : ∀ e, HoonMap.get s.soft x = some e → ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p,
      ¬ NdP P' x e y ∧ ∀ q ∈ e.req, y ∉ flattenNeed q.2.1) :
    RI (fronted s x bX ops) P' := by
  refine ⟨fun o2 e2 h2 => ?_, hR.sh.same rfl, fun o2 e2 h2 bO' hb' op hop y hy => ?_⟩
  · have h2' : HoonMap.get s.soft o2 = some e2 := h2
    refine (hR.reqs o2 e2 h2').frame_rec (s' := fronted s x bX ops) (fun bO' hb' => ?_)
    rw [fronted_blk] at hb'
    by_cases ho : o2 = x
    · rw [ite_eq_left ho] at hb'
      cases hb'
      rw [ho] at h2' ⊢
      refine ⟨bX, hbX, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact Or.inr (fun y hy q hq => (hreg e2 h2' p hp y hy).2 q hq)
      · exact Or.inl hp
    · rw [ite_eq_right ho] at hb'
      exact ⟨bO', hb', fun p hp => Or.inl hp⟩
  · have h2' : HoonMap.get s.soft o2 = some e2 := h2
    rw [fronted_blk] at hb'
    by_cases ho : o2 = x
    · rw [ite_eq_left ho] at hb'
      cases hb'
      rw [ho] at h2' ⊢
      rcases List.mem_append.1 hop with hop | hop
      · exact Or.inr (hreg e2 h2' op hop y hy).1
      · exact (hR.bf x e2 h2' bX hbX op hop y hy).imp (fun h => h) (fun hn hn' => hn (NdP.mono hP hn'))
    · rw [ite_eq_right ho] at hb'
      exact (hR.bf o2 e2 h2' bO' hb' op hop y hy).imp (fun h => h) (fun hn hn' => hn (NdP.mono hP hn'))

/-- **The step at a `%mov r d` put in front of the block of a bond.** -/
theorem front_R {s s' : GenSf TM} {P : Nat → Nat → Prop} {o r d : Nat} {e : SoftCall}
    (hW : WI mine need s P) (hR : RI s P) (he : HoonMap.get s.soft o = some e)
    (h : liftS (addOps o [Pole.mov r d]) s = some ((), s')) (hr : FreeAll s P r) (hd : P o d) :
    RI s' (cut P o [d]) ∧ s'.soft = s.soft := by
  obtain ⟨bO, hbO, rfl⟩ := addOps_fronted hW.pre.ok.nodrop h
  have hC := hW.pre.call o e he
  have hrN : ¬ NdP P o e r := fun hn => by
    have h1 := (hr.2 o e he).1
    rw [unproxy_fix (hC.nprox r hn)] at h1
    exact h1 hn
  refine ⟨front_gen hR hbO (fun _ _ hh => hh.1) (fun e' he' p hp y hy => ?_), rfl⟩
  rw [he] at he'
  cases he'
  rw [List.mem_singleton] at hp
  subst hp
  simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨fun hn => hrN (NdP.mono (fun _ _ hh => hh.1) hn), fun q hq hc => hrN (Or.inl ⟨q, hq, hc⟩)⟩
  · refine ⟨?_, fun q hq => hC.pdisj y hd q hq⟩
    rintro (⟨q, hq, hc⟩ | hc)
    · exact hC.pdisj y hd q hq hc
    · exact hc.2 ⟨rfl, List.mem_singleton.2 rfl⟩

/-- **The step where only `re-gen` grows**, with new pending registers `N` of the call `o`. -/
theorem grow_R {s : GenSf TM} {P : Nat → Nat → Prop} {g' : Gen TM} (hok : StOK s) (hR : RI s P)
    (hg : g' = { s.g with re := g'.re }) (o : Nat) (N : List Nat) (hN : ∀ r ∈ N, s.g.re ≤ r) :
    RI ⟨g', s.soft, s.sofp⟩ (fun o' r => P o' r ∨ (o' = o ∧ r ∈ N)) := by
  have hbl : g'.blocks = s.g.blocks := by rw [hg]
  refine ⟨fun o2 e2 h2 => ?_, hR.sh.same rfl, fun o2 e2 h2 bO hbO op hop y hy => ?_⟩
  · have h2' : HoonMap.get s.soft o2 = some e2 := h2
    exact (hR.reqs o2 e2 h2').frame (s' := ⟨g', s.soft, s.sofp⟩)
      (fun bO' hb' => ⟨bO', by rw [← hbl]; exact hb', fun p hp => Or.inl hp⟩)
  · have h2' : HoonMap.get s.soft o2 = some e2 := h2
    have hbO' : HoonMap.get s.g.blocks o2 = some bO := by rw [← hbl]; exact hbO
    have hy' : y < s.g.re :=
      hok.uses o2 bO hbO' y (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, hy⟩))
    refine (hR.bf o2 e2 h2' bO hbO' op hop y hy).imp (fun hl => hl) (fun hn hn' => ?_)
    rcases hn' with hq | hp | ⟨_, hr⟩
    · exact hn (Or.inl hq)
    · exact hn (Or.inr hp)
    · have := hN y hr; omega

/-- **The frame of a step at the block `o`**: the records and the soft labels are the same, and so is every
other block. -/
structure Fr (o : Nat) (s s' : GenSf TM) : Prop where
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  drop : s'.g.drop = s.g.drop
  blk : ∀ z, z ≠ o → HoonMap.get s'.g.blocks z = HoonMap.get s.g.blocks z

theorem Fr.refl (o : Nat) (s : GenSf TM) : Fr o s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Fr.trans {o : Nat} {s s1 s2 : GenSf TM} (h1 : Fr o s s1) (h2 : Fr o s1 s2) : Fr o s s2 :=
  ⟨h2.soft.trans h1.soft, h2.sofp.trans h1.sofp, h2.drop.trans h1.drop,
    fun z hz => (h2.blk z hz).trans (h1.blk z hz)⟩

/-- The invariant of the requests behind a step that touches one block, which is no block of a bond. -/
theorem RI.frame {s s' : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} (hR : RI s P) (hF : Fr o s s')
    (ho : HoonMap.get s.soft o = none) : RI s' P := by
  have hne : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o := fun o2 e2 h2 e => by
    rw [e, ho] at h2; cases h2
  refine ⟨fun o2 e2 h2 => ?_, hR.sh.same hF.soft, fun o2 e2 h2 bO hbO op hop y hy => ?_⟩
  · have h2' : HoonMap.get s.soft o2 = some e2 := by rw [← hF.soft]; exact h2
    exact (hR.reqs o2 e2 h2').frame
      (fun bO' hb' => ⟨bO', by rw [← hF.blk o2 (hne o2 e2 h2')]; exact hb', fun p hp => Or.inl hp⟩)
  · have h2' : HoonMap.get s.soft o2 = some e2 := by rw [← hF.soft]; exact h2
    have hbO' : HoonMap.get s.g.blocks o2 = some bO := by rw [← hF.blk o2 (hne o2 e2 h2')]; exact hbO
    exact (hR.bf o2 e2 h2' bO hbO' op hop y hy).imp
      (fun hl l p hlp => hl l p (by rw [← hF.sofp]; exact hlp)) (fun hn => hn)

theorem fr_add {o : Nat} {ops : List Pole} {s s' : GenSf TM} (hd : s.g.drop = false)
    (h : liftS (addOps o ops) s = some ((), s')) : Fr o s s' := by
  obtain ⟨bO, hbO, rfl⟩ := addOps_fronted hd h
  exact ⟨rfl, rfl, rfl, fun z hz => by rw [fronted_blk, ite_eq_right hz]⟩

theorem fr_kern {o r : Nat} {tgt : Need} {s s' : GenSf TM} (hd : s.g.drop = false)
    (h : liftS (do let ops ← kernNeed r tgt; addOps o ops) s = some ((), s')) : Fr o s s' := by
  obtain ⟨ops, s1, h1, h2⟩ := liftS_bind_some h
  obtain ⟨g1, hk, rfl⟩ := liftS_some h1
  obtain ⟨hg, _, _⟩ := kernNeed_regs hk
  have hd1 : g1.drop = s.g.drop := by rw [hg]
  have hb1 : g1.blocks = s.g.blocks := by rw [hg]
  have F1 : Fr o s ⟨g1, s.soft, s.sofp⟩ := ⟨rfl, rfl, hd1, fun z _ => by show HoonMap.get g1.blocks z = _; rw [hb1]⟩
  exact F1.trans (fr_add (by show g1.drop = false; rw [hd1]; exact hd) h2)

theorem fr_none {o : Nat} {up : Option (Nat × Nat × Nat)} {tgt : Need} {s s' : GenSf TM} (hd : s.g.drop = false)
    (h : sureNoneS o Option.none up tgt s = some ((), s')) : Fr o s s' := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact Fr.refl o _
  · rw [ite_eq_right ht] at h
    cases up with
    | none => exact (crashS_ne h).elim
    | some u =>
      obtain ⟨r, a, pos⟩ := u
      exact fr_kern hd h

/-- **`sure-loop` at a block touches that block alone.** -/
theorem fr_loop (o : Nat) : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (s s' : GenSf TM),
    sureLoopS o o Option.none up x nd tgt s = some ((), s') → s.g.drop = false → Fr o s s'
  | Need.none, up, x, tgt, s, s', h, hd => by
    simp only [sureLoopS] at h
    exact fr_none hd h
  | Need.lax _ _ _ _, up, x, tgt, s, s', h, hd => by
    simp only [sureLoopS] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, s, s', h, hd => by
    simp only [sureLoopS] at h
    exact fr_kern hd h
  | Need.pair pp q, up, x, tgt, s, s', h, hd => by
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact Fr.refl o _
    | this d => simp only [sureLoopS] at h; exact fr_none hd h
    | both d th tt => simp only [sureLoopS] at h; exact fr_none hd h
    | pair tp tq =>
      simp only [sureLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have A := fr_loop o pp _ _ tp s s1 h1 hd
      exact A.trans (fr_loop o q _ _ tq s1 s' h2 (by rw [A.drop]; exact hd))
    | lax g r th tt =>
      simp only [sureLoopS] at h
      obtain ⟨u0, s0, h0, h⟩ := bindS_some h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have F := fr_add hd h0
      have A := fr_loop o pp _ _ th s0 s1 h1 (by rw [F.drop]; exact hd)
      exact (F.trans A).trans (fr_loop o q _ _ tt s1 s' h2 (by rw [A.drop, F.drop]; exact hd))
  | Need.both r hh t, up, x, tgt, s, s', h, hd => by
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact Fr.refl o _
    | this d =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h; exact fr_add hd h
    | lax g d th tt => simp only [sureLoopS] at h; exact fr_add hd h
    | pair tp tq =>
      simp only [sureLoopS] at h
      rw [ite_eq_right (by simp [askWhole])] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have A := fr_loop o hh _ _ tp s s1 h1 hd
      exact A.trans (fr_loop o t _ _ tq s1 s' h2 (by rw [A.drop]; exact hd))
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        rw [ite_eq_right (by simp [askWhole])] at h
        obtain ⟨u0, s0, h0, h⟩ := bindS_some h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        have F := fr_add hd h0
        have A := fr_loop o hh _ _ th s0 s1 h1 (by rw [F.drop]; exact hd)
        exact (F.trans A).trans (fr_loop o t _ _ tt s1 s' h2 (by rw [A.drop, F.drop]; exact hd))

/-! ## 3. `sure-loop` at a soft label -/

theorem usesUp_none {tgt : Need} (h : usesUp Need.none tgt = false) : tgt = Need.none := by
  by_cases ht : tgt = Need.none
  · exact ht
  · simp [usesUp, ht] at h

/-- `sure-loop` at a `%none` part of the input need, at a soft label, when `.up` is not read: nothing is asked. -/
theorem none_T {l : Nat} {p : SoftPart} {up : Option (Nat × Nat × Nat)} {tgt : Need} {s s' : GenSf TM}
    (h : sureNoneS l (some p) up tgt s = some ((), s')) (hu : up = Option.none ∨ tgt = Need.none) :
    tgt = Need.none ∧ s' = s ∧ sureNoneT l (some p) up tgt s = some ((), s') := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    refine ⟨ht, rfl, ?_⟩
    unfold sureNoneT
    rw [ite_eq_left ht]
    rfl
  · rw [ite_eq_right ht] at h
    rcases hu with rfl | hu
    · exact (crashS_ne h).elim
    · exact absurd hu ht

/-- Nothing done: the three parts of the result of the loop. -/
theorem same_T {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} (N : Nat → Nat → Prop) (hW : WI mine need s P)
    (hR : RI s P) :
    (WI mine need s (cut P o []) ∧ WExt s P s (cut P o [])) ∧ RI s (cut P o []) ∧ CExt s s N :=
  ⟨same_soft hW, hR.shrink cut_nil, CExt.ofSoft N rfl⟩

/-- **`sure-loop` at a soft label**: where the loop of the model returns, the checked loop returns the same
state; the invariant of the walk and of the requests; every new request is at the place of an axis at or under
`x`.  `.up` is never read at a soft label (`+uses-up`), so every ask is at the axis of its part. -/
theorem loop_T {l : Nat} {p : SoftPart} {cn : Need} : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat)
    (tgt : Need) (s s' : GenSf TM) (P : Nat → Nat → Prop),
    sureLoopS l p.o (some p) up x nd tgt s = some ((), s') → WI mine need s P → RI s P →
    HoonMap.get s.sofp l = some p →
    (∀ r ∈ flattenNeed nd, FreeAll s P r) → (∀ r a pos, up = some (r, a, pos) → FreeAll s P r) →
    (∀ r ∈ flattenNeed tgt, P p.o r) → (flattenNeed tgt).Nodup → noLax tgt = true →
    1 ≤ x → (up = Option.none ∨ usesUp nd tgt = false) → NedAt s p.o cn → SubSh cn p x tgt → HN s p x →
    sureLoopT l p.o (some p) up x nd tgt s = some ((), s') ∧
      (WI mine need s' (cut P p.o (flattenNeed tgt)) ∧ WExt s P s' (cut P p.o (flattenNeed tgt))) ∧
      RI s' (cut P p.o (flattenNeed tgt)) ∧ CExt s s' (fun o2 n => o2 = p.o ∧ PlU p x n)
  | Need.none, up, x, tgt, s, s', P, h, hW, hR, hp, hned, hup, hP, hnd, hnl, hx, hu, hcn, hS, hH => by
    simp only [sureLoopS] at h
    obtain ⟨rfl, rfl, hT⟩ := none_T h (hu.imp (fun e => e) usesUp_none)
    refine ⟨?_, same_T _ hW hR⟩
    simp only [sureLoopT]
    exact hT
  | Need.lax _ _ _ _, up, x, tgt, s, s', P, h, hW, hR, hp, hned, hup, hP, hnd, hnl, hx, hu, hcn, hS, hH => by
    simp only [sureLoopS] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, s, s', P, h, hW, hR, hp, hned, hup, hP, hnd, hnl, hx, hu, hcn, hS, hH => by
    simp only [sureLoopS] at h
    obtain ⟨T, A, R, X⟩ := ask_T h hW hR hp (hned r (by simp [flattenNeed])) hP hnd hnl hcn hS
      (fun c hc q hq n' p' hr => hH c hc q hq x n' p' (under_refl x) hr)
    refine ⟨?_, A, R, X.mono (fun o n hn => ⟨hn.1, x, hn.2.choose, under_refl x, hn.2.choose_spec⟩)⟩
    simp only [sureLoopT]
    exact T
  | Need.pair pp q, up, x, tgt, s, s', P, h, hW, hR, hp, hned, hup, hP, hnd, hnl, hx, hu, hcn, hS, hH => by
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      refine ⟨?_, same_T _ hW hR⟩
      simp only [sureLoopT]
      rfl
    | this d =>
      simp only [sureLoopS] at h
      have := (none_T h (hu.imp (fun e => e) (fun e => by simp [usesUp] at e))).1
      cases this
    | both d th tt =>
      simp only [sureLoopS] at h
      have := (none_T h (hu.imp (fun e => e) (fun e => by simp [usesUp] at e))).1
      cases this
    | lax g r th tt => simp [noLax] at hnl
    | pair tp tq =>
      simp only [sureLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have e2 : xDown (some p) x 2 = 2 * x := pegF_2 x
      have e3 : xDown (some p) x 3 = 2 * x + 1 := pegF_3 x
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hnl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hnl
      have hupS : ∀ k r a pos, upDownS up k = some (r, a, pos) → FreeAll s P r := fun k r a pos hu => by
        obtain ⟨a0, rfl⟩ := upDown_src hu
        exact hup r a0 pos rfl
      have huu : up = Option.none ∨ (usesUp pp tp = false ∧ usesUp q tq = false) :=
        hu.imp (fun e => e) (fun e => by simpa [usesUp] using e)
      have hSS := SubSh.halves hx hS (Or.inl rfl)
      obtain ⟨T1, A, R1, X1⟩ := loop_T pp (upDownS up 2) _ tp s s1 P h1 hW hR hp
        (fun r hr => hned r (by simp [flattenNeed, hr])) (hupS 2)
        (fun r hr => hP r (by simp [flattenNeed, hr])) ((List.nodup_append.1 hnd').1) hnl'.1
        (by rw [e2]; omega) (huu.imp (fun e => by rw [e]; rfl) (fun e => e.1)) hcn
        (by rw [e2]; exact hSS.1) (by rw [e2]; exact hH.sub (underP_two x))
      have hp1 : HoonMap.get s1.sofp l = some p := by rw [A.2.sofp]; exact hp
      have X1' : CExt s s1 (fun o2 n => o2 = p.o ∧ PlU p (2 * x) n) := by rw [← e2]; exact X1
      obtain ⟨T2, B, R2, X2⟩ := loop_T q (upDownS up 3) _ tq s1 s' _ h2 A.1 R1 hp1
        (fun r hr => A.2.all r (hned r (by simp [flattenNeed, hr])))
        (fun r a pos hu => A.2.all r (hupS 3 r a pos hu))
        (pend_cut (fun r hr => hP r (by simp [flattenNeed, hr]))
          (fun r hr hA => (List.nodup_append.1 hnd').2.2 r hA r hr rfl))
        ((List.nodup_append.1 hnd').2.1) hnl'.2
        (by rw [e3]; omega) (huu.imp (fun e => by rw [e]; rfl) (fun e => e.2)) (hcn.ext X1)
        (by rw [e3]; exact hSS.2) (by rw [e3]; exact hH.sib hx X1')
      have X2' : CExt s1 s' (fun o2 n => o2 = p.o ∧ PlU p (2 * x + 1) n) := by rw [← e3]; exact X2
      refine ⟨?_, seq_soft A B, R2.shrink cut_app,
        (X1'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_two x)⟩)).trans
          (X2'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_three x)⟩))⟩
      simp only [sureLoopT]
      exact bindS_mk T1 T2
  | Need.both r hh t, up, x, tgt, s, s', P, h, hW, hR, hp, hned, hup, hP, hnd, hnl, hx, hu, hcn, hS, hH => by
    have hr : FreeAll s P r := hned r (by simp [flattenNeed])
    have e2 : xDown (some p) x 2 = 2 * x := pegF_2 x
    have e3 : xDown (some p) x 3 = 2 * x + 1 := pegF_3 x
    have hNx : ∀ c, HoonMap.get s.soft p.o = some c → ∀ q ∈ c.req, ∀ n' p',
        softRel p.node p.pre x = some (n', p') → NApart n' q.2.2.1 :=
      fun c hc q hq n' p' hr => hH c hc q hq x n' p' (under_refl x) hr
    have hXx : ∀ {s2 : GenSf TM}, CExt s s2 (fun o2 n => o2 = p.o ∧ ∃ p', softRel p.node p.pre x = some (n, p')) →
        CExt s s2 (fun o2 n => o2 = p.o ∧ PlU p x n) := fun X =>
      X.mono (fun o n hn => ⟨hn.1, x, hn.2.choose, under_refl x, hn.2.choose_spec⟩)
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      refine ⟨?_, same_T _ hW hR⟩
      simp only [sureLoopT]
      rfl
    | lax g d th tt => simp [noLax] at hnl
    | this d =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        have hsome := hW.pre.ok.sofp l p hp
        cases he : HoonMap.get s.soft p.o with
        | none => rw [he] at hsome; cases hsome
        | some e =>
          have F := step_front hW he h hr (hP d (by simp [flattenNeed]))
          have FR := front_R hW hR he h hr (hP d (by simp [flattenNeed]))
          refine ⟨?_, F, FR.1, CExt.ofSoft _ FR.2⟩
          simp only [sureLoopT]
          rw [ite_eq_right hrd]
          exact h
    | pair tp tq =>
      simp only [sureLoopS] at h
      by_cases haw : askWhole (some p) hh t tp tq = true
      · rw [ite_eq_left haw] at h
        obtain ⟨T, A, R, X⟩ := ask_T h hW hR hp hr hP hnd hnl hcn hS hNx
        refine ⟨?_, A, R, hXx X⟩
        simp only [sureLoopT]
        rw [ite_eq_left haw]
        exact T
      rw [ite_eq_right haw] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have haw' : usesUp hh tp = false ∧ usesUp t tq = false := by simpa [askWhole] using haw
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hnl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hnl
      have hSS := SubSh.halves hx hS (Or.inl rfl)
      obtain ⟨T1, A, R1, X1⟩ := loop_T hh (some (r, 2, x)) _ tp s s1 P h1 hW hR hp
        (fun y hy => hned y (by simp [flattenNeed, hy]))
        (fun r' a pos hu => by cases hu; exact hr)
        (fun y hy => hP y (by simp [flattenNeed, hy])) ((List.nodup_append.1 hnd').1) hnl'.1
        (by rw [e2]; omega) (Or.inr haw'.1) hcn (by rw [e2]; exact hSS.1) (by rw [e2]; exact hH.sub (underP_two x))
      have hp1 : HoonMap.get s1.sofp l = some p := by rw [A.2.sofp]; exact hp
      have X1' : CExt s s1 (fun o2 n => o2 = p.o ∧ PlU p (2 * x) n) := by rw [← e2]; exact X1
      obtain ⟨T2, B, R2, X2⟩ := loop_T t (some (r, 3, x)) _ tq s1 s' _ h2 A.1 R1 hp1
        (fun y hy => A.2.all y (hned y (by simp [flattenNeed, hy])))
        (fun r' a pos hu => by cases hu; exact A.2.all _ hr)
        (pend_cut (fun y hy => hP y (by simp [flattenNeed, hy]))
          (fun y hy hA => (List.nodup_append.1 hnd').2.2 y hA y hy rfl))
        ((List.nodup_append.1 hnd').2.1) hnl'.2
        (by rw [e3]; omega) (Or.inr haw'.2) (hcn.ext X1) (by rw [e3]; exact hSS.2)
        (by rw [e3]; exact hH.sib hx X1')
      have X2' : CExt s1 s' (fun o2 n => o2 = p.o ∧ PlU p (2 * x + 1) n) := by rw [← e3]; exact X2
      refine ⟨?_, seq_soft A B, R2.shrink cut_app,
        (X1'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_two x)⟩)).trans
          (X2'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_three x)⟩))⟩
      simp only [sureLoopT]
      rw [ite_eq_right haw]
      exact bindS_mk T1 T2
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        by_cases haw : askWhole (some p) hh t th tt = true
        · rw [ite_eq_left haw] at h
          obtain ⟨T, A, R, X⟩ := ask_T h hW hR hp hr hP hnd hnl hcn hS hNx
          refine ⟨?_, A, R, hXx X⟩
          simp only [sureLoopT]
          rw [ite_eq_right hrd, ite_eq_left haw]
          exact T
        rw [ite_eq_right haw] at h
        obtain ⟨u0, s0, h0, h⟩ := bindS_some h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        have haw' : usesUp hh th = false ∧ usesUp t tt = false := by simpa [askWhole] using haw
        have hnd0 : (d :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
        have hnd' : (flattenNeed th ++ flattenNeed tt).Nodup := (List.nodup_cons.1 hnd0).2
        have hdn : d ∉ flattenNeed th ++ flattenNeed tt := (List.nodup_cons.1 hnd0).1
        have hnl' : noLax th = true ∧ noLax tt = true := by simpa [noLax] using hnl
        have hSS := SubSh.halves hx hS (Or.inr ⟨d, rfl⟩)
        have hsome := hW.pre.ok.sofp l p hp
        cases he : HoonMap.get s.soft p.o with
        | none => rw [he] at hsome; cases hsome
        | some e =>
          have F := step_front hW he h0 hr (hP d (by simp [flattenNeed]))
          have FR := front_R hW hR he h0 hr (hP d (by simp [flattenNeed]))
          have X0 : CExt s s0 (fun o2 n => o2 = p.o ∧ PlU p x n) := CExt.ofSoft _ FR.2
          have hp0 : HoonMap.get s0.sofp l = some p := by rw [F.2.sofp]; exact hp
          obtain ⟨T1, A, R1, X1⟩ := loop_T hh (some (r, 2, x)) _ th s0 s1 _ h1 F.1 FR.1 hp0
            (fun y hy => F.2.all y (hned y (by simp [flattenNeed, hy])))
            (fun r' a pos hu => by cases hu; exact F.2.all _ hr)
            (pend_cut (fun y hy => hP y (by simp [flattenNeed, hy]))
              (fun y hy hA => hdn (by rw [List.mem_singleton] at hA; subst hA; exact List.mem_append_left _ hy)))
            ((List.nodup_append.1 hnd').1) hnl'.1
            (by rw [e2]; omega) (Or.inr haw'.1) (hcn.ext X0) (by rw [e2]; exact hSS.1)
            (by rw [e2]; exact (hH.soft FR.2).sub (underP_two x))
          have hp1 : HoonMap.get s1.sofp l = some p := by rw [A.2.sofp]; exact hp0
          have X1' : CExt s0 s1 (fun o2 n => o2 = p.o ∧ PlU p (2 * x) n) := by rw [← e2]; exact X1
          obtain ⟨T2, B, R2, X2⟩ := loop_T t (some (r, 3, x)) _ tt s1 s' _ h2 A.1 R1 hp1
            (fun y hy => A.2.all y (F.2.all y (hned y (by simp [flattenNeed, hy]))))
            (fun r' a pos hu => by cases hu; exact A.2.all _ (F.2.all _ hr))
            (pend_cut (pend_cut (fun y hy => hP y (by simp [flattenNeed, hy]))
                (fun y hy hA => hdn (by rw [List.mem_singleton] at hA; subst hA; exact List.mem_append_right _ hy)))
              (fun y hy hA => (List.nodup_append.1 hnd').2.2 y hA y hy rfl))
            ((List.nodup_append.1 hnd').2.1) hnl'.2
            (by rw [e3]; omega) (Or.inr haw'.2) ((hcn.ext X0).ext X1) (by rw [e3]; exact hSS.2)
            (by rw [e3]; exact (hH.soft FR.2).sib hx X1')
          have X2' : CExt s1 s' (fun o2 n => o2 = p.o ∧ PlU p (2 * x + 1) n) := by rw [← e3]; exact X2
          have AB := seq_soft A B
          have FAB := seq_soft (A := [d]) F AB
          refine ⟨?_, FAB, (R2.shrink cut_app).shrink (cut_app (A := [d]) (B := flattenNeed th ++ flattenNeed tt)),
            (X0.trans (X1'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_two x)⟩))).trans
              (X2'.mono (fun o n hn => ⟨hn.1, hn.2.sub (underP_three x)⟩))⟩
          simp only [sureLoopT]
          rw [ite_eq_right hrd, ite_eq_right haw]
          exact bindS_mk h0 (bindS_mk T1 T2)

/-! ## 4. One entry, the fold, the walk -/

/-- The parts of a run of the model of `+coerce-sure`. -/
theorem coerceLazyS_parts {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {r : Need × List Pole} (h : coerceLazyS ned o sur less s = some (r, s')) :
    ∃ (lok : LS) (opn : Need) (pre : List Pole) (tgt : Need) (lop : List Pole) (g1 : Gen TM) (s2 : GenSf TM)
      (bot : Need) (kon : List Pole) (g3 : Gen TM) (s4 : GenSf TM),
      (∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s)) ∧
      coerceLok sur.lok less ned = some lok ∧
      laxOpen ned sur.ned (looks lok) = (opn, pre) ∧
      sureRequireLook ⟨opn, lok⟩ s.g = some ((tgt, lop), g1) ∧
      ((HoonMap.get s.sofp o).isSome = true → pre ++ lop = []) ∧
      liftS (addOps (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (pre ++ lop))
        ⟨g1, s.soft, s.sofp⟩ = some ((), s2) ∧
      wholePre ned tgt [] s2.g = some ((bot, kon), g3) ∧
      sureLoopS o (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (HoonMap.get s.sofp o)
        Option.none 1 bot tgt ⟨g3, s2.soft, s2.sofp⟩ = some ((), s4) ∧
      coerceKon (HoonMap.get s.sofp o) ned bot kon s4 = some (r, s') := by
  unfold coerceLazyS at h
  obtain ⟨sof, s0, h0, h⟩ := bindS_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := h0
  cases h0'
  obtain ⟨sane, s0, h0, h⟩ := bindS_some h
  cases sane with
  | false => rw [ite_eq_left (by rfl)] at h; exact (crashS_ne h).elim
  | true =>
    have hs0 : s0 = s ∧ ∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s) := by
      cases hp : HoonMap.get s.sofp o with
      | none => rw [hp] at h0; exact ⟨(pureS_some h0).2, fun p hp' => nomatch hp'⟩
      | some p =>
        rw [hp] at h0
        have h0' : softSane o sur s = some (true, s0) := h0
        have : s0 = s := by
          unfold softSane at h0'
          rw [hp] at h0'
          simp only [Option.bind_some] at h0'
          cases hl : softLook p sur.lok with
          | none => rw [hl] at h0'; cases h0'
          | some b => rw [hl] at h0'; cases h0'; rfl
        subst this
        exact ⟨rfl, fun _ _ => h0'⟩
    obtain ⟨rfl, hsane⟩ := hs0
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨lok, s1, h1, h⟩ := bindS_some h
    obtain ⟨g1, h1', rfl⟩ := liftS_some h1
    cases hl : coerceLok sur.lok less ned with
    | none => rw [hl] at h1'; cases h1'
    | some lok0 =>
      rw [hl] at h1'
      cases h1'
      cases hop : laxOpen ned sur.ned (looks lok) with
      | mk opn pre =>
      try dsimp only at h
      rw [hop] at h
      dsimp only at h
      obtain ⟨tl, s2, h2, h⟩ := bindS_some h
      obtain ⟨tgt, lop⟩ := tl
      obtain ⟨g2, h2', rfl⟩ := liftS_some h2
      dsimp only at h
      by_cases hc1 : ((HoonMap.get s0.sofp o).isSome && !(pre ++ lop).isEmpty) = true
      · rw [ite_eq_left hc1] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hc1] at h
        obtain ⟨u3, s3, h3, h⟩ := bindS_some h
        obtain ⟨bk, s4, h4, h⟩ := bindS_some h
        obtain ⟨bot, kon⟩ := bk
        obtain ⟨g3, h4', rfl⟩ := liftS_some h4
        try dsimp only at h
        obtain ⟨u5, s5, h5, h⟩ := bindS_some h
        refine ⟨lok, opn, pre, tgt, lop, g2, s3, bot, kon, g3, s5, hsane, rfl, hop, h2', fun hsome => ?_, h3, h4',
          h5, h⟩
        rw [hsome] at hc1
        simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hc1
        exact List.isEmpty_iff.1 hc1

/-- The checked `+coerce-sure` from its parts. -/
theorem coerceLazyT_mk {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {lok : LS} {opn : Need} {pre : List Pole} {tgt : Need} {lop : List Pole} {g1 : Gen TM} {s2 : GenSf TM}
    {bot : Need} {kon : List Pole} {g3 : Gen TM} {s4 : GenSf TM} {r : Need × List Pole}
    (hsane : ∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s))
    (hlok : coerceLok sur.lok less ned = some lok) (hop : laxOpen ned sur.ned (looks lok) = (opn, pre))
    (hsrl : sureRequireLook ⟨opn, lok⟩ s.g = some ((tgt, lop), g1))
    (hsoft : (HoonMap.get s.sofp o).isSome = true → pre ++ lop = [])
    (hadd : liftS (addOps (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (pre ++ lop))
        ⟨g1, s.soft, s.sofp⟩ = some ((), s2))
    (hwp : wholePre ned tgt [] s2.g = some ((bot, kon), g3))
    (hloop : sureLoopT o (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o)
        (HoonMap.get s.sofp o) Option.none 1 bot tgt ⟨g3, s2.soft, s2.sofp⟩ = some ((), s4))
    (hkon : coerceKon (HoonMap.get s.sofp o) ned bot kon s4 = some (r, s')) :
    coerceLazyT ned o sur less s = some (r, s') := by
  unfold coerceLazyT
  refine bindS_mk (a := HoonMap.get s.sofp o) (s1 := s) rfl ?_
  have hs : (match HoonMap.get s.sofp o with
      | Option.none => pure true
      | some _ => softSane o sur : CMS TM Bool) s = some (true, s) := by
    cases hp : HoonMap.get s.sofp o with
    | none => rfl
    | some p => exact hsane p hp
  refine bindS_mk hs ?_
  rw [ite_eq_right (by simp)]
  refine bindS_mk (a := lok) (s1 := s) (by show liftS _ s = _; unfold liftS; rw [hlok]; rfl) ?_
  rw [hop]
  dsimp only
  refine bindS_mk (a := (tgt, lop)) (s1 := ⟨g1, s.soft, s.sofp⟩) (by unfold liftS; rw [hsrl]; rfl) ?_
  dsimp only
  rw [ite_eq_right (by
    cases hp : HoonMap.get s.sofp o with
    | none => simp
    | some p => have := hsoft (by rw [hp]; rfl); rw [this]; simp)]
  refine bindS_mk hadd ?_
  refine bindS_mk (a := (bot, kon)) (s1 := ⟨g3, s2.soft, s2.sofp⟩) (by unfold liftS; rw [hwp]; rfl) ?_
  exact bindS_mk hloop hkon

/-- The end of `+coerce-sure` at a block: the state is the same. -/
theorem coerceKon_none {top bot : Need} {kon : List Pole} {s s' : GenSf TM} {r : Need × List Pole}
    (h : coerceKon Option.none top bot kon s = some (r, s')) : s' = s := by
  unfold coerceKon at h
  obtain ⟨s0, s1, h0, h⟩ := bindS_some h
  have e0 : some (s, s) = some (s0, s1) := h0
  cases e0
  by_cases hc : (kon.isEmpty || s.g.drop) = true
  · rw [ite_eq_left hc] at h
    exact (pureS_some h).2
  · rw [ite_eq_right hc] at h
    exact (pureS_some h).2

theorem softSane_look {o : Nat} {sur : Sure LS} {s : GenSf TM} {p : SoftPart}
    (hp : HoonMap.get s.sofp o = some p) (h : softSane o sur s = some (true, s)) :
    softLook p sur.lok = some true := by
  unfold softSane at h
  rw [hp] at h
  simp only [Option.bind_some] at h
  cases hl : softLook p sur.lok with
  | none => rw [hl] at h; cases h
  | some b => rw [hl] at h; cases h; rfl

/-- **What the walk needs of an entry at a soft label, beside `EntOK`**: (ENT-SHAPE) of its need at the part of
the label, against the need in the record of its call; and (LAB-REQ): the node of the label is apart from the
node of every recorded request of its call. -/
structure EntS (s : GenSf TM) (o : Nat) (sur : Sure LS) : Prop where
  shape : ∀ p, HoonMap.get s.sofp o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    ShapeE c.ned p.node sur.ned p.pre
  labreq : ∀ p, HoonMap.get s.sofp o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    ∀ q ∈ c.req, NApart p.node q.2.2.1
  /-- the three clauses of the entry (for the fit of the target, the fourth
  conjunct of `ReqSh`, by `entR_softFits`) -/
  entR : ∀ p, HoonMap.get s.sofp o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    EntR c.ned p.node sur.ned p.pre

/-- The nodes of the requests that one entry records: places of axes of its noun, at the call of its label. -/
def EntN (s : GenSf TM) (o : Nat) : Nat → Nat → Prop :=
  fun o2 n => ∃ p, HoonMap.get s.sofp o = some p ∧ o2 = p.o ∧ PlU p 1 n

/-- **The end of `+coerce-sure`** keeps the invariant of the requests: the conses go in front of the head block
of a call, which is no block of a bond. -/
theorem kon_R {sof : Option SoftPart} {top bot : Need} {kon : List Pole} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} {r : Need × List Pole} (h : coerceKon sof top bot kon s = some (r, s'))
    (hW : WI mine need s P) (hR : RI s P) : RI s' P ∧ s'.soft = s.soft := by
  unfold coerceKon at h
  obtain ⟨s0, s1, h0, h⟩ := bindS_some h
  have e0 : some (s, s) = some (s0, s1) := h0
  cases e0
  by_cases hc : (kon.isEmpty || s.g.drop) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨hR, rfl⟩
  · rw [ite_eq_right hc] at h
    cases sof with
    | none =>
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨hR, rfl⟩
    | some p =>
      obtain ⟨hd, s2, h1, h⟩ := bindS_some h
      have h1' : (HoonMap.get s.soft p.o).map (fun c => (c.head, s)) = some (hd, s2) := h1
      cases hg : HoonMap.get s.soft p.o with
      | none => rw [hg] at h1'; cases h1'
      | some c =>
        rw [hg] at h1'
        cases h1'
        obtain ⟨u, s3, h2, h⟩ := bindS_some h
        obtain ⟨_, rfl⟩ := pureS_some h
        have F := fr_add hW.pre.ok.nodrop h2
        exact ⟨hR.frame F (head_free hW.pre hg).1, F.soft⟩

/-- The conses in front of a block that is no block of a bond keep the invariant of the requests. -/
theorem konAdd_R {o : Nat} {kon : List Pole} {s s' : GenSf TM} {P : Nat → Nat → Prop}
    (h : konAdd o kon s = some ((), s')) (hd : s.g.drop = false) (hR : RI s P)
    (ho : kon ≠ [] → HoonMap.get s.soft o = none) : RI s' P ∧ s'.soft = s.soft := by
  unfold konAdd at h
  by_cases hc : kon.isEmpty = true
  · rw [ite_eq_left hc] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨hR, rfl⟩
  · rw [ite_eq_right hc] at h
    have F := fr_add hd h
    exact ⟨hR.frame F (ho (fun e => hc (by rw [e]; rfl))), F.soft⟩

/-- **One entry**: where `+coerce-sure` of the model returns, the checked one returns the same state; the
invariant of the walk and of the requests are kept; the only registers that are no longer pending are those of
the need of the entry at the call of its soft label; the new requests are at places of axes of its noun. -/
theorem entry_T {nedIn : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} {r : Need × List Pole} (h : coerceLazyS nedIn o sur less s = some (r, s'))
    (hW : WI mine need s P) (hR : RI s P)
    (hsrc : ∀ r ∈ flattenNeed nedIn, FreeAll s P r) (hE : EntOK s P o sur) (hS : EntS s o sur) :
    coerceLazyT nedIn o sur less s = some (r, s') ∧
    ∃ P', WI mine need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧
      (∀ o' r, P o' r → P' o' r ∨ ∃ p, HoonMap.get s.sofp o = some p ∧ o' = p.o ∧ r ∈ flattenNeed sur.ned) ∧
      CExt s s' (EntN s o) ∧
      (∀ x ∈ flattenNeed r.1, FreeAll s' P' x) ∧ (∀ q ∈ r.2, ∀ x ∈ Opt.poleRegs q, FreeAll s' P' x) ∧
      (r.2 ≠ [] → AtBlock s' o) := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, bot, kon, g3, s4, hsane, hlok, hop, hsrl, hsoftc, hadd, hwp, hloop,
    hkon⟩ := coerceLazyS_parts h
  have hsb : (flattenNeed opn).Sublist (flattenNeed sur.ned) := by
    have := laxOpen_sub nedIn sur.ned (looks lok)
    rw [hop] at this; exact this
  have hpreR : ∀ q ∈ pre, ∀ x ∈ Opt.poleRegs q, x ∈ flattenNeed sur.ned := by
    have := laxOpen_regs nedIn sur.ned (looks lok)
    rw [hop] at this; exact this
  have hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re := fun x hx => by
    cases hp : HoonMap.get s.sofp o with
    | none => exact ((hE.free hp).2 x hx).1
    | some p => exact hW.plt _ _ (hE.soft p hp x hx)
  obtain ⟨hg, hre, hndT, hregT, hregL, _, _⟩ :=
    sureRequireLook_sem ⟨opn, lok⟩ s.g g1 tgt lop hsrl (hE.nodup.sublist hsb) (fun x hx => hlt x (hsb.subset hx))
  have hregT' : ∀ x ∈ flattenNeed tgt, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g1.re) :=
    fun x hx => (hregT x hx).imp (fun h => hsb.subset h) id
  have hregL' : ∀ q ∈ pre ++ lop, ∀ x ∈ Opt.poleRegs q,
      x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g1.re) := fun q hq x hx => by
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl (hpreR q hq x hx)
    · exact (hregL q hq x hx).imp (fun h => hsb.subset h) id
  have hd : s.g.drop = false := hW.pre.ok.nodrop
  have hd1 : g1.drop = false := by rw [hg]; exact hd
  cases hp : HoonMap.get s.sofp o with
  | some p =>
    have hadd0 := hadd
    have hloop0 := hloop
    have hkon0 := hkon
    simp only [hp] at hadd hloop hkon
    have hl := hsoftc (by rw [hp]; rfl)
    obtain ⟨hpre0, hlop0⟩ := List.append_eq_nil_iff.1 hl
    subst hpre0
    subst hlop0
    rw [List.nil_append] at hadd
    have hnlo : noLax opn = true := by
      have := (laxOpen_noLax nedIn sur.ned (looks lok) (hE.nolax p hp)).1
      rw [hop] at this; exact this
    have hnl := (sureRequireLook_noLax hsrl hnlo).1
    have hNn : ∀ r ∈ (flattenNeed tgt).filter (fun r => decide (s.g.re ≤ r)), s.g.re ≤ r ∧ r < g1.re :=
      fun r hr => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
        have h2' : s.g.re ≤ r := of_decide_eq_true h2
        rcases hregT' r h1 with h3 | h3
        · have := hlt r h3; omega
        · exact h3
    have G := step_grow hW hg hre p.o ((flattenNeed tgt).filter fun r => decide (s.g.re ≤ r)) hNn
    have GR := grow_R hW.pre.ok hR hg p.o ((flattenNeed tgt).filter fun r => decide (s.g.re ≤ r))
      (fun r hr => (hNn r hr).1)
    have O := step_ops G.1 hadd (Or.inr rfl) (fun hh => (hh rfl).elim) (fun q hq => (nomatch hq))
    obtain ⟨bX, hbX, e2⟩ := addOps_fronted (s := ⟨g1, s.soft, s.sofp⟩) hd1 hadd
    have OR : RI s2 (fun o' r => P o' r ∨ (o' = p.o ∧ r ∈ (flattenNeed tgt).filter fun r => decide (s.g.re ≤ r))) := by
      rw [e2]
      exact front_gen GR hbX (fun _ _ hh => hh) (fun e he q hq => nomatch hq)
    have hsoft2 : s2.soft = s.soft := by rw [e2]; rfl
    have hp2 : HoonMap.get s2.sofp o = some p := by rw [O.2.sofp]; exact hp
    -- the shape of the target at the part of the label
    have hsome := hW.pre.ok.sofp o p hp
    cases hc : HoonMap.get s.soft p.o with
    | none => rw [hc] at hsome; cases hsome
    | some c =>
    have hlk := softSane_look hp (hsane p hp)
    have hkeep : ∀ a ∈ looks lok, LookOK p.node p.pre a := fun a ha => by
      have hm := (lokFold_mem less nedIn (looks sur.lok) HoonSet.empty lok
        (by rw [← coerceLok_eq]; exact hlok)).1 a ((mem_looks a lok).1 ha)
      rcases hm with hm | hm
      · rw [toList_empty] at hm; cases hm
      · exact softLook_ok hlk a ((mem_looks a sur.lok).1 hm)
    have hsh1 : ShapeE c.ned p.node opn p.pre := by
      have := laxOpen_shape c.ned p.node p.pre nedIn sur.ned (looks lok) (hE.nolax p hp) hkeep
        (hS.shape p hp c hc)
      rw [hop] at this; exact this
    have hshT : ShapeE c.ned p.node tgt p.pre := by
      have hsrl' := hsrl
      rw [sureRequireLook_eq] at hsrl'
      exact (lookFold_shape c.ned p.node p.pre _ _ _ s.g g1 tgt hsrl' hkeep hsh1).1
    have hfitT : ∀ axs, softAxes c.ned 1 [] = some axs → softFits axs p.node p.pre tgt 1 = some true := by
      intro axs hax
      have h0 := entR_softFits (hS.entR p hp c hc) (hE.nolax p hp) (softAxes_noLax _ _ _ _ hax)
        (hW.pre.ok.dom.shape p.o c hc).nodup hE.nodup hax
      have h1 := laxOpen_softFits axs p.node p.pre nedIn sur.ned (looks lok) 1 h0
      rw [hop] at h1
      exact sureRequireLook_softFits axs p.node p.pre ⟨opn, lok⟩ s.g g1 tgt _ hsrl (axs_new hW.pre.ok hc hax) h1
    have hcn2 : NedAt s2 p.o c.ned := fun c' hc' => by
      rw [hsoft2, hc] at hc'; cases hc'; rfl
    have hH2 : HN s2 p 1 := fun c' hc' q hq y n' p' _ hr => by
      rw [hsoft2] at hc'
      exact softRel_apart_of hr (hS.labreq p hp c' hc' q hq)
    obtain ⟨ops3, e3, hg3, hre3, _, _, _⟩ := wholePre_regs nedIn tgt [] s2.g g3 bot kon hwp
      (fun r hr => (O.2.all r (G.2.all r (hsrc r hr))).1)
    have Wp := whole_step hwp O.1 (fun x hx => O.2.all x (G.2.all x (hsrc x hx)))
    have OR3 : RI ⟨g3, s2.soft, s2.sofp⟩
        (fun o' r => P o' r ∨ (o' = p.o ∧ r ∈ (flattenNeed tgt).filter fun r => decide (s.g.re ≤ r))) :=
      (grow_R O.1.pre.ok OR hg3 p.o [] (fun r hr => nomatch hr)).shrink (fun _ _ hh => Or.inl hh)
    obtain ⟨T, L, RL, XL⟩ := loop_T bot Option.none 1 tgt ⟨g3, s2.soft, s2.sofp⟩ s4 _ hloop Wp.1 OR3 hp2
      Wp.2.2.1 (fun r a pos hu => (nomatch hu))
      (fun r hr => by
        rcases hregT' r hr with h3 | h3
        · exact Or.inl (hE.soft p hp r h3)
        · exact Or.inr ⟨rfl, List.mem_filter.2 ⟨hr, decide_eq_true h3.1⟩⟩) hndT hnl
      (Nat.le_refl 1) (Or.inl rfl) hcn2 (SubSh.one hshT hfitT) hH2
    have K := kon_step hkon L.1 (fun q hq y hy => L.2.all y (Wp.2.2.2 q hq y hy))
    have KR := kon_R hkon L.1 RL
    have hr : r = (nedIn, []) := K.2.2.elim id (fun a => absurd a.1 (Option.some_ne_none p))
    subst hr
    refine ⟨coerceLazyT_mk hsane hlok hop hsrl hsoftc hadd0 hwp (by simp only [hp]; exact T)
        (by simp only [hp]; exact hkon), _, K.1,
      (((G.2.trans O.2).trans Wp.2.1).trans L.2).trans K.2.1, KR.1, fun o' r hr => ?_, ?_,
      fun x hx => K.2.1.all x (L.2.all x (Wp.2.1.all x (O.2.all x (G.2.all x (hsrc x hx))))),
      fun q hq => absurd hq List.not_mem_nil, fun hh => (hh rfl).elim⟩
    · by_cases hcc : o' = p.o ∧ r ∈ flattenNeed tgt
      · refine Or.inr ⟨p, rfl, hcc.1, ?_⟩
        rcases hregT' r hcc.2 with h3 | h3
        · exact h3
        · have := hW.plt o' r hr; omega
      · exact Or.inl ⟨Or.inl hr, hcc⟩
    · have X0 : CExt s ⟨g3, s2.soft, s2.sofp⟩ (fun o2 n => o2 = p.o ∧ PlU p 1 n) := CExt.ofSoft _ hsoft2
      exact ((X0.trans XL).trans (CExt.ofSoft _ KR.2)).mono (fun o2 n hn => ⟨p, hp, hn.1, hn.2⟩)
  | none =>
    have hT : coerceLazyT nedIn o sur less s = some (r, s') := by rw [coerceLazyT_block hp]; exact h
    simp only [hp] at hadd hloop hkon
    obtain ⟨hB, hfree⟩ := hE.free hp
    have G := grow_free hW hg hre
    have hnew : ∀ y, (y ∈ flattenNeed sur.ned ∨ (s.g.re ≤ y ∧ y < g1.re)) → FreeAt ⟨g1, s.soft, s.sofp⟩ P o y :=
      fun y hy => hy.elim (fun h3 => G.2.loc o y (hfree y h3)) (fun h3 => (freeAll_new hW hg h3.1 h3.2).loc o)
    have O := ops_free hadd G.1 (hB.ext G.2) (fun q hq y hy => hnew y (hregL' q hq y hy))
    obtain ⟨ops3, e3, hg3, hre3, _, _, _⟩ := wholePre_regs nedIn tgt [] s2.g g3 bot kon hwp
      (fun r hr => (O.2.all r (G.2.all r (hsrc r hr))).1)
    have Wp := whole_step hwp O.1 (fun x hx => O.2.all x (G.2.all x (hsrc x hx)))
    have hB3 : AtBlock (⟨g3, s2.soft, s2.sofp⟩ : GenSf TM) o := ((hB.ext G.2).ext O.2).ext Wp.2.1
    have hloopT : sureLoopT o o Option.none Option.none 1 bot tgt ⟨g3, s2.soft, s2.sofp⟩ = some ((), s4) := by
      rw [sureLoopT_none]; exact hloop
    have L := loop_free bot Option.none 1 tgt _ s4 hloopT Wp.1 hB3 Wp.2.2.1 (fun r a pos hu => (nomatch hu))
      (fun d hd => Wp.2.1.loc o d (O.2.loc o d (hnew d (hregT' d hd))))
    have K := kon_step hkon L.1 (fun q hq y hy => L.2.all y (Wp.2.2.2 q hq y hy))
    have e5 : s' = s4 := coerceKon_none hkon
    have hB5 : AtBlock s' o := (hB3.ext L.2).ext K.2.1
    have hb1 : g1.blocks = s.g.blocks := by rw [hg]
    have hdd : g1.drop = s.g.drop := by rw [hg]
    have F0 : Fr o s ⟨g1, s.soft, s.sofp⟩ :=
      ⟨rfl, rfl, hdd, fun z _ => by show HoonMap.get g1.blocks z = _; rw [hb1]⟩
    have F1 := fr_add (s := ⟨g1, s.soft, s.sofp⟩) hd1 hadd
    have hd2 : s2.g.drop = false := by rw [F1.drop]; exact hd1
    have hb3 : g3.blocks = s2.g.blocks := by rw [hg3]
    have hd3 : g3.drop = s2.g.drop := by rw [hg3]
    have F23 : Fr o s2 ⟨g3, s2.soft, s2.sofp⟩ :=
      ⟨rfl, rfl, hd3, fun z _ => by show HoonMap.get g3.blocks z = _; rw [hb3]⟩
    have F2 := fr_loop o bot Option.none 1 tgt ⟨g3, s2.soft, s2.sofp⟩ s4 hloop (by
      show g3.drop = false
      rw [hd3]; exact hd2)
    have FF := ((F0.trans F1).trans F23).trans F2
    refine ⟨hT, P, K.1, (((G.2.trans O.2).trans Wp.2.1).trans L.2).trans K.2.1,
      by rw [e5]; exact hR.frame FF hB.soft, fun o' r hr => Or.inl hr,
      CExt.ofSoft _ (by rw [e5]; exact FF.soft), ?_, ?_, fun _ => hB5⟩
    · rcases K.2.2 with e | ⟨_, e⟩
      · subst e
        exact fun x hx => K.2.1.all x (L.2.all x (Wp.2.1.all x (O.2.all x (G.2.all x (hsrc x hx)))))
      · subst e
        exact fun x hx => K.2.1.all x (L.2.all x (Wp.2.2.1 x hx))
    · rcases K.2.2 with e | ⟨_, e⟩
      · subst e
        exact fun q hq => absurd hq List.not_mem_nil
      · subst e
        exact fun q hq x hx => K.2.1.all x (L.2.all x (Wp.2.2.2 q hq x hx))

/-- **One entry of the walk with its conses in front of its block**: the checked gate returns where the gate of
the model does, and the invariants are kept. -/
theorem ent_T {nedIn : Need} {less : Cape} {o : Nat} {sur : Sure LS} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} (h : coerceEntS nedIn less o sur s = some ((), s')) (hW : WI mine need s P) (hR : RI s P)
    (hsrc : ∀ r ∈ flattenNeed nedIn, FreeAll s P r) (hE : EntOK s P o sur) (hS : EntS s o sur) :
    coerceEntT nedIn less o sur s = some ((), s') ∧
    ∃ P', WI mine need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧
      (∀ o' r, P o' r → P' o' r ∨ ∃ p, HoonMap.get s.sofp o = some p ∧ o' = p.o ∧ r ∈ flattenNeed sur.ned) ∧
      CExt s s' (EntN s o) := by
  unfold coerceEntS at h
  obtain ⟨r, s1, h1, h2⟩ := bindS_some h
  obtain ⟨n1, kon⟩ := r
  obtain ⟨T1, P1, hW1, hX1, hR1, hfr, hC1, _, hk, hB⟩ := entry_T h1 hW hR hsrc hE hS
  have A := konAdd_step (o := o) (kon := kon) h2 hW1 hB hk
  have AR := konAdd_R h2 hW1.pre.ok.nodrop hR1 (fun hh => (hB hh).soft)
  refine ⟨?_, P1, A.1, hX1.trans A.2, AR.1, hfr, hC1.trans (CExt.ofSoft _ AR.2)⟩
  unfold coerceEntT
  exact bindS_mk T1 h2

/-- **The fold over the entries**: the checked walk returns where the walk of the model does. -/
theorem ents_T {nedIn : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM)
    (P : Nat → Nat → Prop),
    walkEntsS (coerceEntS nedIn less) L s = some ((), s') → WI mine need s P → RI s P →
    (∀ r ∈ flattenNeed nedIn, FreeAll s P r) → (∀ e ∈ L, EntOK s P e.o e.sure) →
    (L.map fun e => (e.o, e.sure)).Pairwise (ApartE s.sofp) →
    NodesOK s.sofp → (L.map (·.o)).Nodup → (∀ e ∈ L, EntS s e.o e.sure) →
    walkEntsS (coerceEntT nedIn less) L s = some ((), s') ∧
      ∃ P', WI mine need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧ CExt s s' (fun _ _ => True)
  | [], s, s', P, h, hW, hR, _, _, _, _, _, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨rfl, P, hW, WExt.refl _ P, hR, CExt.ofSoft _ rfl⟩
  | e :: rest, s, s', P, h, hW, hR, hsrc, hE, hA, hN, hK, hS => by
    simp only [walkEntsS] at h ⊢
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    obtain ⟨T1, P1, hW1, hX1, hR1, hfr, hC1⟩ :=
      ent_T h1 hW hR hsrc (hE e (List.mem_cons_self ..)) (hS e (List.mem_cons_self ..))
    rw [List.map_cons, List.pairwise_cons] at hA
    rw [List.map_cons, List.nodup_cons] at hK
    obtain ⟨T2, P2, hW2, hX2, hR2, hC2⟩ := ents_T rest s1 s' P1 h2 hW1 hR1 (fun r hr => hX1.all r (hsrc r hr))
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).ext hX1 (fun p' hp' r hr => by
        rcases hfr p'.o r ((hE e' (List.mem_cons_of_mem _ he')).soft p' hp' r hr) with h3 | ⟨p, hpe, ho, hr'⟩
        · exact h3
        · exact (hA.1 (e'.o, e'.sure) (List.mem_map.2 ⟨e', he', rfl⟩) p p' hpe hp' ho.symm r hr' hr).elim))
      (by rw [hX1.sofp]; exact hA.2) (by rw [hX1.sofp]; exact hN) hK.2
      (fun e' he' => by
        have hS' := hS e' (List.mem_cons_of_mem _ he')
        refine ⟨fun p' hp' c' hc' => ?_, fun p' hp' c' hc' q hq => ?_, fun p' hp' c' hc' => ?_⟩
        · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
          obtain ⟨c, hc, en, _⟩ := hC1 p'.o c' hc'
          rw [en]; exact hS'.shape p' hp0 c hc
        · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
          obtain ⟨c, hc, en, hq'⟩ := hC1 p'.o c' hc'
          rcases hq' q hq with hold | ⟨p, hpe, ho, y, pp, _, hrel⟩
          · exact hS'.labreq p' hp0 c hc q hold
          · have hne : e.o ≠ e'.o := fun e0 => hK.1 (List.mem_map.2 ⟨e', he', e0.symm⟩)
            exact (softRel_apart_of hrel (hN e.o e'.o p p' hpe hp0 hne ho.symm)).symm
        · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
          obtain ⟨c, hc, en, _⟩ := hC1 p'.o c' hc'
          rw [en]; exact hS'.entR p' hp0 c hc)
    exact ⟨bindS_mk T1 T2, P2, hW2, hX1.trans hX2, hR2,
      (hC1.mono (fun _ _ _ => trivial)).trans hC2⟩

/-- **THE CHECKED WALK OF `+coerce-lazy` RETURNS WHERE THE WALK OF THE MODEL DOES**, with the same state, from the
entry invariant of the fold (`WalkIn`), the invariant of the requests (`RI`), (NODES), the labels of the entries
distinct, the block of the `next` no soft label, and (ENT-SHAPE) with (LAB-REQ) of every entry at a soft label.
Behind it: the invariant of the walk and of the requests (so the three facts of the recorded requests, and
(REQ-SHAPE)), and every open call was open with the same need. -/
theorem walk_T {nedIn : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} (h : coerceLazyLS nedIn less o laz s = some ((), s'))
    (hpre : WalkIn mine need s P nedIn o laz) (hR : RI s P) (hN : NodesOK s.sofp)
    (ho : HoonMap.get s.sofp o = none) (hK : (laz.ents.map (·.o)).Nodup)
    (hS : ∀ e ∈ laz.ents, EntS s e.o e.sure) :
    coerceLazyLT nedIn less o laz s = some ((), s') ∧
      ∃ P', WI mine need s' P' ∧ WExt s P s' P' ∧ RI s' P' ∧ CExt s s' (fun _ _ => True) := by
  unfold coerceLazyLS at h
  unfold coerceLazyLT
  obtain ⟨r, s1, h1, h⟩ := bindS_some h
  obtain ⟨ned1, kon⟩ := r
  try dsimp only at h
  obtain ⟨u2, s2, h2, h3⟩ := bindS_some h
  obtain ⟨T1, P1, hW1, hX1, hR1, hfr, hC1, hn1, hk1, hB1⟩ := entry_T h1 hpre.wi hR hpre.src hpre.head
    ⟨fun p hp => (by rw [ho] at hp; cases hp), fun p hp => (by rw [ho] at hp; cases hp),
      fun p hp => (by rw [ho] at hp; cases hp)⟩
  have hA := List.pairwise_cons.1 hpre.apart
  have hC1' : CExt s s1 (fun _ _ => False) := hC1.mono (fun o2 n hn => by
    obtain ⟨p, hp, _⟩ := hn
    rw [ho] at hp; cases hp)
  obtain ⟨T2, P2, hW2, hX2, hR2, hC2⟩ := ents_T laz.ents s1 s2 P1 h2 hW1 hR1 hn1
    (fun e' he' => (hpre.ents e' he').ext hX1 (fun p' hp' r hr => by
      rcases hfr p'.o r ((hpre.ents e' he').soft p' hp' r hr) with h3 | ⟨p, hpe, ho', hr'⟩
      · exact h3
      · exact (hA.1 (e'.o, e'.sure) (List.mem_map.2 ⟨e', he', rfl⟩) p p' hpe hp' ho'.symm r hr' hr).elim))
    (by rw [hX1.sofp]; exact hA.2) (by rw [hX1.sofp]; exact hN) hK
    (fun e' he' => by
      have hS' := hS e' he'
      refine ⟨fun p' hp' c' hc' => ?_, fun p' hp' c' hc' q hq => ?_, fun p' hp' c' hc' => ?_⟩
      · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
        obtain ⟨c, hc, en, _⟩ := hC1' p'.o c' hc'
        rw [en]; exact hS'.shape p' hp0 c hc
      · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
        obtain ⟨c, hc, en, hq'⟩ := hC1' p'.o c' hc'
        rcases hq' q hq with hold | hf
        · exact hS'.labreq p' hp0 c hc q hold
        · exact hf.elim
      · have hp0 : HoonMap.get s.sofp e'.o = some p' := by rw [← hX1.sofp]; exact hp'
        obtain ⟨c, hc, en, _⟩ := hC1' p'.o c' hc'
        rw [en]; exact hS'.entR p' hp0 c hc)
  have A := konAdd_step (o := o) (kon := kon) h3 hW2 (fun hh => (hB1 hh).ext hX2)
    (fun q hq y hy => hX2.all y (hk1 q hq y hy))
  have AR := konAdd_R h3 hW2.pre.ok.nodrop hR2 (fun hh => ((hB1 hh).ext hX2).soft)
  exact ⟨bindS_mk T1 (bindS_mk T2 h3), P2, A.1, (hX1.trans hX2).trans A.2, AR.1,
    ((hC1'.mono (fun _ _ hf => hf.elim)).trans hC2).trans (CExt.ofSoft _ AR.2)⟩

end Formalization.SkaModel.RunSpec
