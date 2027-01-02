import proofs.Total.RetSoftLeaf
import proofs.Sound.Run.RunSoftCut

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run` at mono `|`: `+mede` reading `sofp.gen`, and the case `[%1 k]`

At mono `|` the gate of `+mede` meets entries at soft labels.  Its crash sites, and the clause on the
goal that excludes each:

* `?>  |(?=(~ sof) (soft-look u.sof lok.sur))`: (SOFT-SANE);
* `+sure-require-look`: (LOOK0); its registers: `RegsL`;
* `?>  |(?=(~ sof) =(~ lop))`: the need of a soft entry holds no `%lax`, so a look
  adds no op (`sureRequireLook_lop_noLax`, proved here);
* `+add-ops` at the block of the entry: the entry is at a block, a soft
  entry names a part whose block exists;
* `+crash-need` at a soft label: `head:(~(got by soft.gen) o.u.sof)` and `+add-ops` at that
  head, then `+soft-ask`: `(~(got by sofp.gen) o)` (the label is retired only after the loop), `+soft-rel`, whose `+gep` crashes on a zero axis (the node is 0 or the prefix is not 0; the
  axis `x` of the loop is never 0), and `(~(got by soft.gen) o.p)`;
* the walk retires the label of a soft entry, so a later entry at the same label would be read as a plain
  one: no two entries are at one soft label, and the new block of `+mede` is no soft label.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## A look into a need with no `%lax` adds no op -/

theorem lookPath_lop_noLax (axe : Nat) (hax : 1 ≤ axe) (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole) (hn : noLax n = true) (h : lookPath n axe lop g = some ((n', lop'), g')) :
    lop' = lop ∧ noLax n' = true :=
  (lookPath_keep axe hax n lop g g' n' lop' hn h).imp id And.left

theorem lookFold_lop_noLax : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), noLax n = true → lookFold l (n, lop) g = some ((n', lop'), g') →
    lop' = lop ∧ noLax n' = true
  | [], n, lop, g, g', n', lop', hn, h => by cases h; exact ⟨rfl, hn⟩
  | a :: l, n, lop, g, g', n', lop', hn, h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : lop1 = lop ∧ noLax n1 = true := by
      unfold RunSpec.lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [ite_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨rfl, hn⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, ite_false] at hs
          exact lookPath_lop_noLax a (by omega) n lop g g1 n1 lop1 hn hs
    rw [step.1] at h
    exact lookFold_lop_noLax l n1 lop g1 g' n' lop' step.2 h

/-- **`+sure-require-look` on a need with no `%lax` adds no op.** -/
theorem sureRequireLook_lop_noLax {sur : Sure LS} (hn : noLax sur.ned = true) {g g' : Gen TM}
    {nl : Need × List Pole} (h : sureRequireLook sur g = some (nl, g')) : nl.2 = [] := by
  rw [sureRequireLook_eq] at h
  exact (lookFold_lop_noLax _ _ _ _ _ nl.1 nl.2 hn h).1

/-! ## (SOFT-BLK): the blocks of an open soft call -/

/-- **(SOFT-BLK)**: what the blocks of an open soft call are before `+soft-done`.  `plain` (the block of the call) has
no parameter and no tag, hops to `out`, and is no join; `last` is `plain`, or a block with no tag that hops to it (the
first block of `+soft-bond`).  It is what (SOFT-ENT) of `TermSoft.lean` asks, in a form that the frame `Keeps`
carries. -/
structure SoftBlk (g : Gen TM) (c : SoftCall) : Prop where
  plain : ∃ b t, HoonMap.get g.blocks c.plain = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧ t.there = c.out
  plt : c.plain < g.bo
  ptag : HoonMap.get g.tags c.plain = none
  nj : ¬ Join g c.plain
  last : c.last = c.plain ∨ (c.last < g.bo ∧ HoonMap.get g.tags c.last = none ∧
    ∃ b t, HoonMap.get g.blocks c.last = some b ∧ b.fin = Termin.hop t ∧ t.there = c.plain)

/-- (SOFT-BLK) of an entry: where the state does not drop code and the call is no tail call (`kin` 1). -/
def SoftBlkP (g : Gen TM) (c : SoftCall) : Prop := g.drop = false → c.kin ≠ 1 → SoftBlk g c

/-- (SOFT-BLK) of a state: of every entry of `soft.gen`. -/
def SoftBlkOK (s : GenSf TM) : Prop := ∀ l c, HoonMap.get s.soft l = some c → SoftBlkP s.g c

theorem SoftBlk.keep {g g' : Gen TM} {c : SoftCall} (h : SoftBlk g c) (k : Keeps g g') : SoftBlk g' c := by
  obtain ⟨b, t, hb, hp, hf, et⟩ := h.plain
  obtain ⟨b', t', hb', hf', e', -⟩ := k.hop _ b t h.plt hb hf
  have hn' := k.untag _ (Or.inl h.plt) h.ptag
  have e'' : t'.there = t.there := e'.resolve_right fun hs => by rw [hn'] at hs; cases hs
  have hp' : b'.par = [] := by
    rcases k.par _ b h.plt hb hp with ⟨b'', hb'', hp''⟩ | hj
    · rw [hb'] at hb''; cases hb''; exact hp''
    · exact absurd hj h.nj
  refine ⟨⟨b', t', hb', hp', hf', e''.trans et⟩, Nat.lt_of_lt_of_le h.plt k.bo, hn',
    fun hj => h.nj (k.low _ h.plt hj), ?_⟩
  rcases h.last with e | ⟨hl, hlt, bl, tl, hbl, hfl, etl⟩
  · exact Or.inl e
  · obtain ⟨bl', tl', hbl', hfl', el', -⟩ := k.hop _ bl tl hl hbl hfl
    have hnl := k.untag _ (Or.inl hl) hlt
    exact Or.inr ⟨Nat.lt_of_lt_of_le hl k.bo, hnl, bl', tl', hbl', hfl',
      (el'.resolve_right fun hs => by rw [hnl] at hs; cases hs).trans etl⟩

theorem SoftBlkP.keep {g g' : Gen TM} {c : SoftCall} (h : SoftBlkP g c) (k : Keeps g g') : SoftBlkP g' c :=
  fun hd hk => (h (by rw [← k.drop]; exact hd) hk).keep k

/-- Two entries with the same kind and the same blocks `plain`, `out`, `last` (`+soft-ask` adds a request). -/
def SameBlk (c c' : SoftCall) : Prop :=
  c'.kin = c.kin ∧ c'.plain = c.plain ∧ c'.out = c.out ∧ c'.last = c.last

theorem SameBlk.refl (c : SoftCall) : SameBlk c c := ⟨rfl, rfl, rfl, rfl⟩

theorem SameBlk.trans {c c' c'' : SoftCall} (h : SameBlk c c') (h' : SameBlk c' c'') : SameBlk c c'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem SoftBlkP.congr {g : Gen TM} {c c' : SoftCall} (h : SoftBlkP g c) (e : SameBlk c c') : SoftBlkP g c' := by
  intro hd hk
  obtain ⟨ek, ep, eo, el⟩ := e
  have h1 := h hd (by rw [← ek]; exact hk)
  exact ⟨by rw [ep, eo]; exact h1.plain, by rw [ep]; exact h1.plt, by rw [ep]; exact h1.ptag,
    by rw [ep]; exact h1.nj, by rw [ep, el]; exact h1.last⟩

/-! ## The frame of the loop: `sofp.gen` the same, the heads of `soft.gen` the same -/

/-- Every entry of `soft.gen` is still there, with the same head block; and a label at the new `bo-gen` or above that
had no entry has none (`+soft-new` and `+soft-bond` put entries at blocks they have just made). -/
def SoftHeads (s s' : GenSf TM) : Prop :=
  (∀ l c, HoonMap.get s.soft l = some c → ∃ c', HoonMap.get s'.soft l = some c' ∧ c'.head = c.head) ∧
    (∀ l, s'.g.bo ≤ l → HoonMap.get s.soft l = none → HoonMap.get s'.soft l = none) ∧
    ∀ l c', HoonMap.get s'.soft l = some c' →
      (∃ l0 c0, HoonMap.get s.soft l0 = some c0 ∧ SameBlk c0 c') ∨ SoftBlkP s'.g c'

theorem SoftHeads.refl (s : GenSf TM) : SoftHeads s s :=
  ⟨fun _ c h => ⟨c, h, rfl⟩, fun _ _ h => h, fun l c h => Or.inl ⟨l, c, h, SameBlk.refl c⟩⟩

theorem SoftHeads.of_eq {s s' : GenSf TM} (e : s'.soft = s.soft) : SoftHeads s s' :=
  ⟨fun _ c h => ⟨c, by rw [e]; exact h, rfl⟩, fun _ _ h => by rw [e]; exact h,
    fun l c h => Or.inl ⟨l, c, by rw [← e]; exact h, SameBlk.refl c⟩⟩

theorem SoftHeads.trans {s s' s'' : GenSf TM} (h : SoftHeads s s') (h' : SoftHeads s' s'')
    (k' : Keeps s'.g s''.g) : SoftHeads s s'' :=
  ⟨fun l c hc => by
    obtain ⟨c', hc', e'⟩ := h.1 l c hc
    obtain ⟨c'', hc'', e''⟩ := h'.1 l c' hc'
    exact ⟨c'', hc'', e''.trans e'⟩, fun l hl hn => h'.2.1 l hl (h.2.1 l (Nat.le_trans k'.bo hl) hn),
    fun l c hc => (h'.2.2 l c hc).elim (fun ⟨l0, c0, h0, e0⟩ => (h.2.2 l0 c0 h0).imp
      (fun ⟨l1, c1, h1, e1⟩ => ⟨l1, c1, h1, e1.trans e0⟩) (fun e => (e.congr e0).keep k')) Or.inr⟩

/-- **(SOFT-BLK) is kept**: by a step with the frame `Keeps` of `gen` and `SoftHeads` of the maps. -/
theorem SoftBlkOK.keep {s s' : GenSf TM} (h : SoftBlkOK s) (k : Keeps s.g s'.g) (hs : SoftHeads s s') : SoftBlkOK s' :=
  fun l c hc => (hs.2.2 l c hc).elim (fun ⟨l0, c0, h0, e0⟩ => ((h l0 c0 h0).congr e0).keep k) id

/-- What the loop of `+mede` keeps: `KeepsR` of `gen`, `sofp.gen`, the heads of `soft.gen`. -/
structure KeepsL (s s' : GenSf TM) : Prop where
  g : KeepsR s.g s'.g
  sofp : s'.sofp = s.sofp
  soft : SoftHeads s s'

theorem KeepsL.refl (s : GenSf TM) : KeepsL s s := ⟨KeepsR.refl _, rfl, SoftHeads.refl _⟩

theorem KeepsL.trans {s s' s'' : GenSf TM} (h : KeepsL s s') (h' : KeepsL s' s'') : KeepsL s s'' :=
  ⟨h.g.trans h'.g, h'.sofp.trans h.sofp, h.soft.trans h'.soft h'.g.keep⟩

/-- A step of `CM` lifted keeps the soft maps. -/
theorem Ret.liftL {α : Type} {m : CM TM α} {s : GenSf TM} (hm : RetR m s.g) :
    Ret (Comp.liftS m) s (fun _ s' => KeepsL s s') :=
  (Ret.liftS hm).mono fun _ _ h => ⟨h.1, h.2.2, SoftHeads.of_eq (by rw [h.2.1])⟩

theorem re_retRR (g : Gen TM) : RetR (re : CM TM Nat) g :=
  (re_retR g).mono fun _ _ h => by obtain ⟨-, rfl⟩ := h; exact (OnlyRe.step g).keepsR

theorem addOps_retRR {g : Gen TM} {o : Nat} (h : Blk g o) (ops : List Pole) : RetR (addOps o ops : CM TM Unit) g :=
  (addOps_retR h ops).mono fun _ _ h => h.1

/-- What the loop of `+mede` and `+crash-need` need at the label `o` of an entry: at a block that is no soft
label the block exists; at a soft label the call of its part is in `soft.gen`, the head of that call is a block,
and the node of the part is 0 or its prefix is not 0. -/
structure LoopOK (s : GenSf TM) (o : Nat) : Prop where
  plain : HoonMap.get s.sofp o = none → Blk s.g o
  soft : ∀ sp, HoonMap.get s.sofp o = some sp →
    ∃ c, HoonMap.get s.soft sp.o = some c ∧ Blk s.g c.head ∧ (sp.node = 0 ∨ sp.pre ≠ 0)

theorem LoopOK.keep {s s' : GenSf TM} {o : Nat} (h : LoopOK s o) (k : KeepsL s s') : LoopOK s' o :=
  ⟨fun hn => (h.plain (by rw [← k.sofp]; exact hn)).keep k.g.keep, fun sp hs => by
    obtain ⟨c, hc, hb, hp⟩ := h.soft sp (by rw [← k.sofp]; exact hs)
    obtain ⟨c', hc', eh⟩ := k.soft.1 _ c hc
    exact ⟨c', hc', by rw [eh]; exact hb.keep k.g.keep, hp⟩⟩

/-! ## `+soft-ask` and `+crash-need` -/

theorem pegF_two (x : Nat) : Hoon.pegF x 2 = x * 2 := by rw [Hoon.pegF]; simp

theorem pegF_three (x : Nat) : Hoon.pegF x 3 = x * 2 + 1 := by rw [Hoon.pegF]; simp

/-- `+gep` returns on two axes that are not 0. -/
theorem gep_isSome {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : (gep a b).isSome = true := by
  unfold gep
  simp only [ite_eq_right ha, ite_eq_right hb]
  repeat' split
  all_goals rfl

/-- `+soft-rel` returns at an axis that is not 0, for a part whose node is 0 or whose prefix is not 0. -/
theorem softRel_some {node pre x : Nat} (hx : x ≠ 0) (hp : node = 0 ∨ pre ≠ 0) :
    ∃ r, softRel node pre x = some r := by
  unfold softRel
  by_cases hn : node = 0
  · exact ⟨_, by rw [ite_eq_left hn]⟩
  · have hpre : pre ≠ 0 := hp.resolve_left hn
    rw [ite_eq_right hn]
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (gep_isSome hx hpre)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (gep_isSome hpre hx)
    rw [hd, hy]
    cases d with
    | some d => exact ⟨_, rfl⟩
    | none => exact ⟨_, rfl⟩

theorem sofpGet_ret (l : Nat) (s : GenSf TM) :
    Ret (sofpGet l : CMS TM (Option SoftPart)) s (fun p s' => HoonMap.get s.sofp l = p ∧ s = s') :=
  ⟨_, s, rfl, rfl, rfl⟩

/-- `+soft-ask` returns at a label that names a part whose call is in `soft.gen`. -/
theorem softAsk_ret {s : GenSf TM} {l src x : Nat} {ned : Need} {p : SoftPart} {c : SoftCall}
    (hp : HoonMap.get s.sofp l = some p) (hc : HoonMap.get s.soft p.o = some c) (hx : x ≠ 0)
    (hpre : p.node = 0 ∨ p.pre ≠ 0) :
    Ret (softAsk l src ned x : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  obtain ⟨⟨nd, pr⟩, hr⟩ := softRel_some hx hpre
  by_cases hd : s.g.drop = true
  · exact ⟨(), s, by simp [softAsk, hd], KeepsL.refl s⟩
  · let c' : SoftCall := { c with req := (src, ned, nd, pr) :: c.req }
    have e : softAsk l src ned x s = some ((), { s with soft := HoonMap.put s.soft p.o c' }) := by
      simp [softAsk, hd, hp, hr, hc, c']
    refine ⟨(), _, e, KeepsR.refl _, rfl, fun l' c0 h0 => ?_, fun l' _ hn => ?_, fun l' c0 h0 => Or.inl ?_⟩
    rotate_left 2
    · have h0' : HoonMap.get (HoonMap.put s.soft p.o c') l' = some c0 := h0
      rw [HoonMap.get_put] at h0'
      by_cases hl : l' = p.o
      · rw [ite_eq_left hl] at h0'
        cases h0'
        exact ⟨p.o, c, hc, rfl, rfl, rfl, rfl⟩
      · rw [ite_eq_right hl] at h0'
        exact ⟨l', c0, h0', SameBlk.refl c0⟩
    · show ∃ c', HoonMap.get (HoonMap.put s.soft p.o _) l' = some c' ∧ c'.head = c0.head
      rw [HoonMap.get_put]
      by_cases hl : l' = p.o
      · rw [ite_eq_left hl]
        rw [hl, hc] at h0
        cases h0
        exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_right hl]
        exact ⟨c0, h0, rfl⟩
    · show HoonMap.get (HoonMap.put s.soft p.o _) l' = none
      rw [HoonMap.get_put]
      by_cases hl : l' = p.o
      · rw [hl, hc] at hn; cases hn
      · rw [ite_eq_right hl]; exact hn

/-- `+crash-need` with an immediate atom returns at a label with `LoopOK`, at an axis that is not 0. -/
theorem crashNeedS_ret {s : GenSf TM} {o : Nat} (h : LoopOK s o) (n : Nat) (ned : Need) {x : Nat} (hx : x ≠ 0) :
    Ret (crashNeedS o (Sum.inl n) ned x : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold crashNeedS
  refine Ret.bind (sofpGet_ret o s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  refine Ret.bind (Ret.liftL (re_retRR s.g)) fun r s1 k1 => ?_
  cases hs : HoonMap.get s.sofp o with
  | none =>
    exact (Ret.liftL (addOps_retRR ((h.plain hs).keep k1.g.keep) _)).mono fun _ s2 k2 => k1.trans k2
  | some sp =>
    obtain ⟨c, hc, hb, hp⟩ := (h.keep k1).soft sp (by rw [k1.sofp]; exact hs)
    refine Ret.bind (P := fun hd s' => c.head = hd ∧ s1 = s') ⟨c.head, s1, by simp [softHead, hc], rfl, rfl⟩
      fun hd s2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    refine Ret.bind (Ret.liftL (addOps_retRR hb _)) fun _ s3 k3 => ?_
    obtain ⟨c3, hc3, -⟩ := k3.soft.1 _ c hc
    exact (softAsk_ret (by rw [k3.sofp, k1.sofp]; exact hs) hc3 hx hp).mono fun _ s4 k4 =>
      (k1.trans k3).trans k4

/-! ## The loop and the gate of `+mede` -/

/-- **The loop of `+mede` returns** with the immediates into a block `blk`, at a label with `LoopOK`, at an axis
that is not 0. -/
theorem medeLoopS_ret {o blk : Nat} {soft : Bool} : ∀ (ned : Need) (som : Noun) (x : Nat) (s : GenSf TM),
    Blk s.g blk → LoopOK s o → x ≠ 0 →
    Ret (medeLoopS o blk soft som ned x : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  intro ned
  induction ned with
  | none => intro som x s _ _ _; cases som <;> exact Ret.pure (KeepsL.refl s)
  | this r => intro som x s hb _ _; cases som <;> exact Ret.liftL (addOps_retRR hb _)
  | lax gg r hh t _ _ => intro som x s hb _ _; cases som <;> exact Ret.liftL (addOps_retRR hb _)
  | pair p q ihp ihq =>
    intro som x s hb hl hx
    have hx2 : (if soft = true then Hoon.pegF x 2 else 1) ≠ 0 := by
      split
      · rw [pegF_two]; omega
      · exact Nat.one_ne_zero
    have hx3 : (if soft = true then Hoon.pegF x 3 else 1) ≠ 0 := by
      split
      · rw [pegF_three]; omega
      · exact Nat.one_ne_zero
    cases som with
    | atom n => exact crashNeedS_ret hl n _ hx
    | cell a b =>
      exact Ret.bind (ihp a _ s hb hl hx2) fun _ s1 k1 =>
        (ihq b _ s1 (hb.keep k1.g.keep) (hl.keep k1) hx3).mono fun _ _ k2 => k1.trans k2
  | both r hh t ihh iht =>
    intro som x s hb hl hx
    have hx2 : (if soft = true then Hoon.pegF x 2 else 1) ≠ 0 := by
      split
      · rw [pegF_two]; omega
      · exact Nat.one_ne_zero
    have hx3 : (if soft = true then Hoon.pegF x 3 else 1) ≠ 0 := by
      split
      · rw [pegF_three]; omega
      · exact Nat.one_ne_zero
    cases som with
    | atom n => exact crashNeedS_ret hl n _ hx
    | cell a b =>
      exact Ret.bind (Ret.liftL (addOps_retRR hb _)) fun _ s0 k0 =>
        Ret.bind (ihh a _ s0 (hb.keep k0.g.keep) (hl.keep k0) hx2) fun _ s1 k1 =>
          (iht b _ s1 ((hb.keep k0.g.keep).keep k1.g.keep) ((hl.keep k0).keep k1) hx3).mono fun _ _ k2 =>
            (k0.trans k1).trans k2

/-- What the gate of `+mede` keeps: `KeepsR` of `gen`, a label that names a part afterwards named it before,
the heads of `soft.gen`. -/
structure KeepsM (s s' : GenSf TM) : Prop where
  g : KeepsR s.g s'.g
  sofp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p
  soft : SoftHeads s s'

theorem KeepsM.refl (s : GenSf TM) : KeepsM s s := ⟨KeepsR.refl _, fun _ _ h => h, SoftHeads.refl _⟩

theorem KeepsM.trans {s s' s'' : GenSf TM} (h : KeepsM s s') (h' : KeepsM s' s'') : KeepsM s s'' :=
  ⟨h.g.trans h'.g, fun l p hp => h.sofp l p (h'.sofp l p hp), h.soft.trans h'.soft h'.g.keep⟩

theorem KeepsL.keepsM {s s' : GenSf TM} (h : KeepsL s s') : KeepsM s s' :=
  ⟨h.g, fun _ _ hp => by rw [h.sofp] at hp; exact hp, h.soft⟩

/-- A label that names no part names none afterwards. -/
theorem KeepsM.none {s s' : GenSf TM} (h : KeepsM s s') {l : Nat} (hn : HoonMap.get s.sofp l = none) :
    HoonMap.get s'.sofp l = none := by
  cases hq : HoonMap.get s'.sofp l with
  | none => rfl
  | some p => rw [h.sofp l p hq] at hn; cases hn

/-- The clauses of the gate of `+mede` at the label `o` with the need `sur`: (LOOK0), the registers, `LoopOK`,
and for a soft label (SOFT-SANE), no `%lax` in the need, and the block of the part. -/
structure GateOK (s : GenSf TM) (o : Nat) (sur : Sure LS) : Prop where
  look : Look0 sur
  regs : NeedOK s.g.re sur.ned
  loop : LoopOK s o
  soft : ∀ sp, HoonMap.get s.sofp o = some sp →
    softLook sp sur.lok = some true ∧ noLax sur.ned = true ∧ Blk s.g sp.o

theorem GateOK.keep {s s' : GenSf TM} {o : Nat} {sur : Sure LS} (h : GateOK s o sur) (k : KeepsM s s')
    (hdel : HoonMap.get s'.sofp o = none → HoonMap.get s.sofp o = none) : GateOK s' o sur :=
  ⟨h.look, h.regs.le k.g.re,
    ⟨fun hn => (h.loop.plain (hdel hn)).keep k.g.keep, fun sp hs => by
      obtain ⟨c, hc, hb, hp⟩ := h.loop.soft sp (k.sofp o sp hs)
      obtain ⟨c', hc', eh⟩ := k.soft.1 _ c hc
      exact ⟨c', hc', by rw [eh]; exact hb.keep k.g.keep, hp⟩⟩,
    fun sp hs => by
      obtain ⟨h1, h2, h3⟩ := h.soft sp (k.sofp o sp hs)
      exact ⟨h1, h2, h3.keep k.g.keep⟩⟩

/-- `+sure-require-look` lifted: with `KeepsL`, and no op for a need with no `%lax`. -/
theorem sureRequireLook_retL {s : GenSf TM} {sur : Sure LS} (h0 : Look0 sur) (hok : NeedOK s.g.re sur.ned) :
    Ret (liftS (sureRequireLook sur) : CMS TM (Need × List Pole)) s
      (fun nl s' => KeepsL s s' ∧ (noLax sur.ned = true → nl.2 = [])) := by
  refine (Ret.liftS ((sureRequireLook_retR h0 hok).of_law (Q := fun nl _ => noLax sur.ned = true → nl.2 = [])
    fun nl g' e hn => sureRequireLook_lop_noLax hn e)).mono fun nl s' h => ?_
  obtain ⟨⟨⟨ho, -⟩, hl⟩, hsoft, hsofp⟩ := h
  exact ⟨⟨ho.keepsR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, hl⟩

/-- **The gate of `+mede` returns** at a label with `GateOK`.  Only the label `o` can stop naming a part. -/
theorem medeGateS_ret {s : GenSf TM} {o : Nat} {sur : Sure LS} (h : GateOK s o sur) (som : Noun) :
    Ret (medeGateS som o sur : CMS TM Unit) s
      (fun _ s' => KeepsM s s' ∧ ∀ l, l ≠ o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  unfold medeGateS
  refine Ret.bind (sofpGet_ret o s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  cases hs : HoonMap.get s.sofp o with
  | none =>
    refine Ret.bind (P := fun _ s' => s = s') ⟨(), s, rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retL h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨ned, lop⟩ := nl
    obtain ⟨k1, -⟩ := h1
    show Ret (ite _ crashS _) s1 _
    rw [ite_eq_right (by simp)]
    have hb1 : Blk s1.g o := (h.loop.plain hs).keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hb1 lop)) fun _ s2 k2 => ?_
    refine Ret.bind (medeLoopS_ret ned som 1 s2 (hb1.keep k2.g.keep) ((h.loop.keep k1).keep k2) Nat.one_ne_zero)
      fun _ s3 k3 => ?_
    have k := (k1.trans k2).trans k3
    exact Ret.pure ⟨k.keepsM, fun l _ => by rw [k.sofp]⟩
  | some sp =>
    obtain ⟨hlook, hnl, hbsp⟩ := h.soft sp hs
    refine Ret.bind (P := fun _ s' => s = s')
      ⟨(), s, by unfold softLookA; simp only [hlook]; first | done | rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retL h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨ned, lop⟩ := nl
    obtain ⟨k1, hlop⟩ := h1
    have hlop' : lop = [] := hlop hnl
    subst hlop'
    show Ret (ite _ crashS _) s1 _
    rw [ite_eq_right (by simp)]
    have hb1 : Blk s1.g sp.o := hbsp.keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hb1 [])) fun _ s2 k2 => ?_
    refine Ret.bind (medeLoopS_ret ned som 1 s2 (hb1.keep k2.g.keep) ((h.loop.keep k1).keep k2) Nat.one_ne_zero)
      fun _ s3 k3 => ?_
    have k := (k1.trans k2).trans k3
    refine ⟨(), { s3 with sofp := HoonMap.del s3.sofp o }, rfl, ⟨k.g, fun l p hp => ?_, k.soft⟩, fun l hl => ?_⟩
    · have hp' : HoonMap.get (HoonMap.del s3.sofp o) l = some p := hp
      rw [HoonMap.get_del] at hp'
      split at hp'
      · cases hp'
      · rw [k.sofp] at hp'; exact hp'
    · show HoonMap.get (HoonMap.del s3.sofp o) l = _
      rw [HoonMap.get_del, ite_eq_right hl, k.sofp]

/-! ## The walk and `+mede` -/

/-- The clauses of the entries of a need for the walk of `+mede`: `GateOK` at every entry, and no two entries at
one soft label. -/
def EntsOK (s : GenSf TM) (es : List (LazyEnt LS)) : Prop :=
  (∀ e ∈ es, GateOK s e.o e.sure) ∧
    es.Pairwise fun e1 e2 => e1.o = e2.o → HoonMap.get s.sofp e1.o = none

theorem EntsOK.keep {s s' : GenSf TM} {es : List (LazyEnt LS)} (h : EntsOK s es) (k : KeepsM s s')
    (hdel : ∀ e ∈ es, HoonMap.get s'.sofp e.o = none → HoonMap.get s.sofp e.o = none) : EntsOK s' es :=
  ⟨fun e he => (h.1 e he).keep k (hdel e he), h.2.imp fun hh e => k.none (hh e)⟩

/-! ## The case `[%1 k]` at mono `|` -/

section Cases

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun × SiteK) → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (region : List Nat)

end Cases

end Formalization.SkaModel.Total
