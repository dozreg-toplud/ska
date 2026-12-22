import lemmas.RunS.RunFamGate
import lemmas.RunS.RunFamUse

/-! # The frame of the NAMES of a call: the vocabulary (track RN1, thirty-eighth run, Fable 5.2)

What the birth of the soft call of a deferred `%mean` asks (finding F2 of the run, `DeferNames` in
`RunFamDef.lean`): the registers of `sub-ned` are named by the pop op of the epilogue block since BEFORE the run
of the hinted formula, and must be named by nothing else behind it.  No post carries that yet.  This file fixes
the statement that a post would carry and proves its two ends; NO LAW CITES IT YET.

* `Quiet s ep x`: the register occurs nowhere in the state but in the last op of the block `ep`.
* `Unused.quiet`, `Unused.emitPop`: the producer's end (a register that occurs nowhere, then `+emit` of a block
  whose last op names it).
* `Quiet.home`: the consumer's end (`Home` of the register for any call of kind `%mean` with that epilogue: what
  `FamHome.born` asks).
* `Names sa sb R E`: **the frame**: a register below `re-gen` of `sa` that is not of `R` (the registers of the
  goal) stays quiet at an old block `ep` that is not of `E` (the blocks of the entries of the goal's need: the
  cut of `+meet-lax` moves the code of such a block to a new one).  `Names.refl`, `Names.trans`.

The statement of `Names` for the posts is a HYPOTHESIS of the design: it is the row `sUseFrH` of H74 (0 false)
read at one block, with the clause of the ops in front of the pop op, which no row holds.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(QUIET)**: the register `x` occurs nowhere in the state but in the last op of the block `ep`.  No other
block of the open code names it, nor do the terminator of `ep` and its ops in front of the last; it is no proxy
and what no proxy stands for; no open call has it in its need, as its product, as the source or in the need of
a recorded request. -/
structure Quiet (s : GenSf TM) (ep : Nat) (x : Nat) : Prop where
  blk : ∀ y b, HoonMap.get (unpM s.g) y = some b → y ≠ ep →
    x ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  epi : ∀ b, HoonMap.get (unpM s.g) ep = some b →
    x ∉ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  nprox : HoonMap.get s.g.cond x = none
  ndef : ∀ k e, HoonMap.get s.g.cond k = some e → e.1 ≠ x
  call : ∀ y e', HoonMap.get s.soft y = some e' → x ∉ flattenNeed e'.ned ∧ (e'.kin = 0 → e'.pro ≠ x) ∧
    ∀ q ∈ e'.req, unproxy s.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1

/-- A register that occurs nowhere is quiet at any block. -/
theorem Unused.quiet {s : GenSf TM} {x : Nat} (h : Unused s x) (ep : Nat) : Quiet s ep x :=
  ⟨fun y b hb _ => h.blk y b hb,
    fun b hb hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact h.blk ep b hb (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩))
      · exact h.blk ep b hb (List.mem_append_right _ hx),
    h.nprox, h.ndef, h.call⟩

/-- **The consumer's end**: a register that is quiet at `ep` is at home of any call of kind `%mean` whose
epilogue is `ep`. -/
theorem Quiet.home {s : GenSf TM} {ep x : Nat} (h : Quiet s ep x) (o : Nat) {c : SoftCall} {body : Noun}
    (hk : c.kin = 2) (ha : c.aux = some (ep, body)) : Home s o c x :=
  ⟨fun y b hb hy => h.blk y b hb (fun e => hy (Or.inr (Or.inr ⟨hk, body, by rw [e]; exact ha⟩))),
    fun ep' body' b _ ha' hb => by
      rw [ha] at ha'
      cases ha'
      exact h.epi b hb,
    fun y e' he' q hq => ((h.call y e' he').2.2 q hq).1, fun y e' he' _ => (h.call y e' he').1,
    fun y e' he' hk' => (h.call y e' he').2.1 hk', h.nprox, h.ndef,
    fun y e' he' _ q hq => ((h.call y e' he').2.2 q hq).2⟩

/-- **The producer's end**: a register that occurs nowhere, then `+emit` of a block that names it in its last
op alone (as the open code reads the block): the register is quiet at the new block. -/
theorem Unused.emitPop {s : GenSf TM} {x : Nat} (hu : Unused s x) (b : Blob)
    (hb : ∀ y ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, unproxy s.g.cond y ≠ x) :
    Quiet (emitS s b) s.g.bo x := by
  have hc : (emitS s b).g.cond = s.g.cond := rfl
  refine ⟨fun y b' hb' hy => ?_, fun b' hb' hm => ?_, by rw [hc]; exact hu.nprox,
    fun k e hk => hu.ndef k e (by rw [← hc]; exact hk), fun y e' he' => hu.call y e' he'⟩
  · rw [get_unpM_emitS, if_neg hy] at hb'
    exact hu.blk y b' hb'
  · rw [get_unpM_emitS, if_pos rfl] at hb'
    cases hb'
    have hx' : ∃ y ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x = unproxy s.g.cond y := by
      rcases List.mem_append.1 hm with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        have hp' : p ∈ (b.body.dropLast).map (renPole (unproxy s.g.cond)) := by
          rw [List.map_dropLast]; exact hp
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp'
        rw [poleRegs_renPole] at hxp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxp
        exact ⟨y, List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hy⟩), rfl⟩
      · have hx2 : x ∈ Opt.finRegs (renFin (unproxy s.g.cond) b.fin) := hx
        rw [finRegs_renFin] at hx2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx2
        exact ⟨y, List.mem_append_right _ hy, rfl⟩
    obtain ⟨y, hy, e⟩ := hx'
    exact hb y hy e.symm

/-- **(NAMES)** from `sa` to `sb`, with the excused registers `R` and the excused blocks `E`: an old register
that is not of `R`, quiet at an old block that is not of `E`, is quiet there behind the step. -/
def Names (sa sb : GenSf TM) (R : Nat → Prop) (E : Nat → Prop) : Prop :=
  ∀ x ep, x < sa.g.re → ¬ R x → ep < sa.g.bo → ¬ E ep → Quiet sa ep x → Quiet sb ep x

theorem Names.refl (s : GenSf TM) (R E : Nat → Prop) : Names s s R E := fun _ _ _ _ _ _ h => h

/-- Two steps in a row: the registers and the blocks that the second excuses are new for the first or excused
by it. -/
theorem Names.trans {sa s1 sb : GenSf TM} {R R' E E' : Nat → Prop} (h1 : Names sa s1 R E)
    (h2 : Names s1 sb R' E') (hre : sa.g.re ≤ s1.g.re) (hbo : sa.g.bo ≤ s1.g.bo)
    (hR : ∀ x, x < sa.g.re → R' x → R x) (hE : ∀ ep, ep < sa.g.bo → E' ep → E ep) : Names sa sb R E :=
  fun x ep hx hr hep he hq =>
    h2 x ep (Nat.lt_of_lt_of_le hx hre) (fun h => hr (hR x hx h)) (Nat.lt_of_lt_of_le hep hbo)
      (fun h => he (hE ep hep h)) (h1 x ep hx hr hep he hq)

theorem Names.wide {sa sb : GenSf TM} {R R' E E' : Nat → Prop} (h : Names sa sb R E)
    (hR : ∀ x, x < sa.g.re → R x → R' x) (hE : ∀ ep, ep < sa.g.bo → E ep → E' ep) : Names sa sb R' E' :=
  fun x ep hx hr hep he hq => h x ep hx (fun h' => hr (hR x hx h')) hep (fun h' => he (hE ep hep h')) hq

/-! ## The generic leaves of (QUIET) (the thirty-eighth run, second part)

A register that is quiet at `ep` stays quiet across a step that names it nowhere new.  The leaves follow those of
(FAM-HOME) (`FamHome.frame`, `.prep`, `.use`, `.emit`), with the register in place of a family. -/

/-- **(QUIET) across a step that opens no call and records nothing**: a block other than `ep` that names the
register behind the step is one that named it before (or holds the code of one, as the new block of a cut does);
the same of the ops in front of the last op of `ep` and of its terminator; a new proxy is not the register and
does not stand for it. -/
theorem Quiet.frame {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hreg : ∀ y b', HoonMap.get (unpM sb.g) y = some b' → y ≠ ep → x ∈ bregs b' →
      ∃ y' b, y' ≠ ep ∧ HoonMap.get (unpM sa.g) y' = some b ∧ x ∈ bregs b)
    (hfin : ∀ b', HoonMap.get (unpM sb.g) ep = some b' →
      x ∈ b'.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b'.fin →
      (∃ b, HoonMap.get (unpM sa.g) ep = some b ∧ x ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin) ∨
        ∃ y' b, y' ≠ ep ∧ HoonMap.get (unpM sa.g) y' = some b ∧ x ∈ bregs b)
    (hcond : ∀ k e, HoonMap.get sb.g.cond k = some e → HoonMap.get sa.g.cond k = some e ∨ (k ≠ x ∧ e.1 ≠ x))
    (hun : ∀ r, r < sa.g.re → unproxy sb.g.cond r = unproxy sa.g.cond r) : Quiet sb ep x := by
  refine ⟨fun y b' hb' hy hx => ?_, fun b' hb' hx => ?_, ?_, fun k e hk => ?_, fun y e' he' => ?_⟩
  · obtain ⟨y', b, hy', hb, hxb⟩ := hreg y b' hb' hy hx
    exact h.blk y' b hb hy' hxb
  · rcases hfin b' hb' hx with ⟨b, hb, hxb⟩ | ⟨y', b, hy', hb, hxb⟩
    · exact h.epi b hb hxb
    · exact h.blk y' b hb hy' hxb
  · cases hk : HoonMap.get sb.g.cond x with
    | none => rfl
    | some e =>
      rcases hcond x e hk with h1 | ⟨h1, _⟩
      · rw [h.nprox] at h1; cases h1
      · exact absurd rfl h1
  · rcases hcond k e hk with h1 | ⟨_, h2⟩
    · exact h.ndef k e h1
    · exact h2
  · rw [hso] at he'
    obtain ⟨a, b, c⟩ := h.call y e' he'
    refine ⟨a, b, fun q hq => ⟨?_, (c q hq).2⟩⟩
    rw [hun q.1 (hok.soft.req y e' he' q hq).1]
    exact (c q hq).1

/-- A state with the same open code, calls and proxies. -/
theorem Quiet.sameU {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hso : sb.soft = sa.soft)
    (hU : ∀ y, HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y) (hcond : sb.g.cond = sa.g.cond) :
    Quiet sb ep x :=
  ⟨fun y b hb => h.blk y b (by rw [← hU]; exact hb), fun b hb => h.epi b (by rw [← hU]; exact hb),
    by rw [hcond]; exact h.nprox, fun k e hk => h.ndef k e (by rw [← hcond]; exact hk),
    fun y e' he' => by rw [hcond]; exact h.call y e' (by rw [← hso]; exact he')⟩

/-- The same state with `re-gen` set to another value. -/
theorem Quiet.reSet {s : GenSf TM} {N ep x : Nat} :
    Quiet s ep x ↔ Quiet (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) ep x :=
  ⟨fun h => ⟨fun y b hb => h.blk y b hb, fun b hb => h.epi b hb, h.nprox, fun k e hk => h.ndef k e hk,
      fun y e' he' => h.call y e' he'⟩,
    fun h => ⟨fun y b hb => h.blk y b hb, fun b hb => h.epi b hb, h.nprox, fun k e hk => h.ndef k e hk,
      fun y e' he' => h.call y e' he'⟩⟩

/-- **(QUIET) across ops put in front of blocks** (`K`, as the open code reads them) that do not name the
register, the proxies and the calls the same.  The block `ep` may be one of them: its last op stays the last. -/
theorem Quiet.prep {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond) {K : Nat → List Pole}
    (hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, K y ++ b.body, b.fin⟩)
    (hK : ∀ y, ∀ p ∈ K y, x ∉ Opt.poleRegs p) : Quiet sb ep x := by
  have old : ∀ y b', HoonMap.get (unpM sb.g) y = some b' →
      ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ b' = ⟨b.par, K y ++ b.body, b.fin⟩ := by
    intro y b' hb'
    rw [hunp] at hb'
    cases hb : HoonMap.get (unpM sa.g) y with
    | none => rw [hb] at hb'; cases hb'
    | some b => rw [hb] at hb'; exact ⟨b, rfl, (Option.some.inj hb').symm⟩
  refine h.frame hok hso (fun y b' hb' hy hx => ?_) (fun b' hb' hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
  · obtain ⟨b, hb, rfl⟩ := old y b' hb'
    refine ⟨y, b, hy, hb, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.flatMap_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact absurd hxp (hK y p hp)
      · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  · obtain ⟨b, hb, rfl⟩ := old ep b' hb'
    refine Or.inl ⟨b, hb, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
      rcases mem_dropLast_append hp with hp | hp
      · exact absurd hxp (hK ep p hp)
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hxp⟩)
    · exact List.mem_append_right _ hx

/-- **(QUIET) across new blocks that do not name the register**, the old blocks, the calls and the proxies the
same. -/
theorem Quiet.newBlocks {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hep : ep < sa.g.bo)
    (hso : sb.soft = sa.soft) (hcond : sb.g.cond = sa.g.cond)
    (hold : ∀ y, y < sa.g.bo → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y)
    (hnew : ∀ y b, sa.g.bo ≤ y → HoonMap.get (unpM sb.g) y = some b → x ∉ bregs b) : Quiet sb ep x := by
  refine h.frame hok hso (fun y b' hb' hy hx => ?_) (fun b' hb' hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
  · by_cases hlt : y < sa.g.bo
    · exact ⟨y, b', hy, by rw [← hold y hlt]; exact hb', hx⟩
    · exact absurd hx (hnew y b' (Nat.le_of_not_lt hlt) hb')
  · exact Or.inl ⟨b', by rw [← hold ep hep]; exact hb', hx⟩

/-- **(QUIET) across `+emit`** of a block that does not name the register as the open code reads the block. -/
theorem Quiet.emit {s : GenSf TM} {ep x : Nat} (h : Quiet s ep x) (hok : StOK s) (hep : ep < s.g.bo) (b : Blob)
    (hb : x ∉ bregs (renBlob (unproxy s.g.cond) b)) : Quiet (emitS s b) ep x := by
  refine h.newBlocks hok hep rfl rfl (fun y hy => ?_) (fun y b' hy hb' => ?_)
  · rw [get_unpM_emitS, if_neg (by omega)]
  · rw [get_unpM_emitS] at hb'
    by_cases e : y = s.g.bo
    · rw [if_pos e] at hb'; cases hb'; exact hb
    · rw [if_neg e] at hb'
      have := hok.gok.unp_lt hb'; omega

/-- **(QUIET) across a step at a block other than `ep`**: a register below `re-gen` that is not of the (USES) of
the step. -/
theorem Quiet.use {s : GenSf TM} {g' : Gen TM} {o : Nat} {P : Nat → Prop} {Tg : List Nat → Prop}
    (hok : StOK s) (st : Step s.g g' (· = o) Tg) (hu : UseG s.g g' o P) {ep x : Nat} (hx : x < s.g.re)
    (hP : ¬ P x) (hne : o ≠ ep) (hep : ep < s.g.bo) (h : Quiet s ep x) : Quiet ⟨g', s.soft, s.sofp⟩ ep x := by
  have key : ∀ y b', (y = o ∨ s.g.bo ≤ y) → HoonMap.get (unpM g') y = some b' → x ∉ bregs b' := by
    intro y b' hy hb' hm
    rcases hu.new y b' hy hb' x hm with h1 | h1 | ⟨b, hb, hxb⟩
    · omega
    · exact hP h1
    · exact h.blk o b hb hne hxb
  refine ⟨fun y b' hb' hy hm => ?_, fun b' hb' hm => ?_, ?_, fun k e hk he => ?_, fun y e' he' =>
    ⟨(h.call y e' he').1, (h.call y e' he').2.1, fun q hq => ⟨?_, ((h.call y e' he').2.2 q hq).2⟩⟩⟩
  · have hb'' : HoonMap.get (unpM g') y = some b' := hb'
    by_cases hyo : y = o ∨ s.g.bo ≤ y
    · exact key y b' hyo hb'' hm
    · have hy' := not_or.1 hyo
      rw [st.frameU hok.gok y (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact h.blk y b' hb'' hy hm
  · have hb'' : HoonMap.get (unpM g') ep = some b' := hb'
    rw [st.frameU hok.gok ep hep (fun e => hne e.symm)] at hb''
    exact h.epi b' hb'' hm
  · show HoonMap.get g'.cond x = none
    rw [st.cond_old x hx]; exact h.nprox
  · have hk' : HoonMap.get g'.cond k = some e := hk
    rcases hu.cond k e hk' with h1 | ⟨_, h2 | h2⟩
    · exact h.ndef k e h1 he
    · omega
    · exact hP (he ▸ h2)
  · have he'' : HoonMap.get s.soft y = some e' := he'
    show unproxy g'.cond q.1 ≠ x
    rw [unproxy_congr (st.cond_old q.1 (hok.soft.req y e' he'' q hq).1)]
    exact ((h.call y e' he'').2.2 q hq).1

/-- **(QUIET) across a change of the calls alone**: the open code and the proxies the same, and no call of the
state behind names the register in its need, as its product, or in a recorded request. -/
theorem Quiet.ofCalls {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hg : sb.g = sa.g)
    (hc : ∀ y e', HoonMap.get sb.soft y = some e' →
      (∃ e0, HoonMap.get sa.soft y = some e0 ∧ e'.ned = e0.ned ∧ (e'.kin = 0 → e0.kin = 0 ∧ e'.pro = e0.pro) ∧
        ∀ q ∈ e'.req, q ∈ e0.req ∨ (unproxy sa.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1)) ∨
      (x ∉ flattenNeed e'.ned ∧ (e'.kin = 0 → e'.pro ≠ x) ∧
        ∀ q ∈ e'.req, unproxy sa.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1)) : Quiet sb ep x := by
  refine ⟨fun y b hb => h.blk y b (by rw [← hg]; exact hb), fun b hb => h.epi b (by rw [← hg]; exact hb),
    by rw [hg]; exact h.nprox, fun k e hk => h.ndef k e (by rw [← hg]; exact hk), fun y e' he' => ?_⟩
  rw [hg]
  rcases hc y e' he' with ⟨e0, he0, e1, e2, e3⟩ | h2
  · obtain ⟨a, b, c⟩ := h.call y e0 he0
    refine ⟨by rw [e1]; exact a, fun hk => by rw [(e2 hk).2]; exact b (e2 hk).1, fun q hq => ?_⟩
    rcases e3 q hq with h3 | h3
    · exact c q h3
    · exact h3
  · exact h2

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms Quiet.home
open Formalization.SkaModel.RunSpec in
#print axioms Unused.emitPop
open Formalization.SkaModel.RunSpec in
#print axioms Names.trans
open Formalization.SkaModel.RunSpec in
#print axioms Quiet.prep
open Formalization.SkaModel.RunSpec in
#print axioms Quiet.use
open Formalization.SkaModel.RunSpec in
#print axioms Quiet.ofCalls
