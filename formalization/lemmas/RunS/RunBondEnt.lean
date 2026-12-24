import lemmas.RunS.RunBondSplit
import lemmas.RunS.RunShapeInto
import lemmas.RunS.RunIntoSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The clauses of an entry at a soft label, and (BOND-POS) at `+soft-split` and `+soft-into`
(track RN1, Fable 5.2, thirty-third run, 2026-12-21)

(BOND-POS) (`BondPos` of `RunBondPos.lean`) is the candidate state clause behind `S1Rest.rfree`.  A gate that
puts ops in front of the block of a bond keeps it when the entry at the soft label meets three clauses against
the need `cn` of its callee, `EntR cn node e pre`:

* (ENT-SHAPE), `ShapeE`, which the class of the round has (`ShapeQ` of `RunNext.lean`);
* (ENT-REG), `RegsE`: every register of the entry is a register of the callee's part at the node, or none of
  the callee's;
* (ENT-PATH) with (ENT-OFF), `PathE`: along a prefix that is not 1 the need is pairs whose half beside the way
  has no register of the callee's; nothing, or a `%this` with a register that is none of the callee's, may end
  the way.

`RegsE` and `PathE` are ROWS of the harness H70 (exactly these definitions), not clauses of the class yet.

What is proved here:

1. THE MAKERS OF AN ENTRY AT A SOFT LABEL HAND `EntR` ON: the born entry (`EntR.born`), `+soft-split`
   (`EntR.split`, `softSplit_entR`), `+soft-from` (`EntR.from`, `EntR.grow`, `entR_from`), `+soft-into`
   (`IntoN.wayEntR`, `IntoN.sibEntR`, `softInto_entR`).
2. THE RULES OF THE CLASS AS LEMMAS: `EntQ` (the clauses of one entry of a state), the transfer `EntTr`, and
   `EntQ.blk`, `EntQ.mono`, `EntQ.tr`, `EntQ.grow`; the makers meet `EntTr` (`softSplit_entTr`,
   `softInto_entTr`, `entTr_from`).  `EntClass0` itself is not changed: its files are upstream of this one.
3. (BOND-POS) ACROSS THE TWO GATES, FROM `EntR` ALONE: `softSplit_bondPos_entR` and `softInto_bondPos`, the
   second by `IntoN.opTopsP` (the ops of `+into-need` name only tops of the callee's need under the node of the
   label, of which no node of a piece is a strict ancestor) and the generic gate step `BondPos.gate`.

Used by no law yet: the clauses are not in the class and (BOND-POS) is not in the frame of (OWN) (section 4.89
of the report says what is left).
Since the thirty-fourth run the pure theory that was written here (`BelowAt`, `TopAt`, `RegAt` and their algebra,
`EntR.split`, `softSplit_entR`, `softInto_entR`) is in `RunEntStep.lean`, upstream of the gate specs, and the clauses
`EntR` are in the class of entries (`EntQ` of `RunNext.lean`; `run_entR` of `RunSoftShape.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(BOND-POS) is kept by `+soft-split` when the entry meets the three clauses** against the need of its
callee. -/
theorem softSplit_bondPos_entR {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      EntR c.ned p.node e.sure.ned p.pre) : BondPos s' := by
  refine softSplit_bondPos' h hok hnl hnd hreg hnc hB hR (fun p c hp hc => ?_)
  obtain ⟨hs, hr, hp'⟩ := hE p c hp hc
  refine ⟨hr, fun hn h1 => ?_, fun hn h1 => ?_⟩
  · rcases hp'.off hn h1 with ⟨a, b, he, _⟩ | he | he
    · exact Or.inl ⟨a, b, he⟩
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rw [h1] at hs; exact ShapeE.at_one hn hs

/-! ## The registers that the ops of `+split-need` and of `+into-need` name (toward (BOND-POS) at `+soft-into`) -/

/-- The register at the top of a need of the three clauses is the register at the top of the callee's need at
the node, at the prefix 1, or no register of the callee's need. -/
theorem EntR.top {cn : Need} {node : Nat} {e : Need} {pre y : Nat} (hE : EntR cn node e pre)
    (hnd : (flattenNeed e).Nodup) (ht : TopReg e y) :
    y ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧ TopAt cn 1 node y) := by
  rcases hE.regs y ht.mem with hr | hno
  · have hn : node ≠ 0 := by have := RegAt.ge cn 1 node y hr; omega
    by_cases h1 : pre = 1
    · subst h1
      exact Or.inr ⟨hn, rfl, ShapeAt.decor cn 1 node e y (Nat.le_refl 1) (ShapeE.at_one hn hE.shape) hnd ht hr⟩
    · rcases ht with rfl | ⟨a, b, rfl⟩
      · have hp := hE.path
        rw [PathE] at hp
        rcases hp with hp | hp
        · exact absurd hp h1
        · exact Or.inl hp
      · have hp := hE.path
        rw [PathE] at hp
        exact absurd hp h1
  · exact Or.inl hno

/-- The registers at the tops of the halves of a `%both` of the three clauses are the registers at the tops of
the callee's need at the children of the node, or no registers of the callee's need. -/
theorem EntR.halfTops {cn : Need} {node pre r : Nat} {h t : Need} (hE : EntR cn node (Need.both r h t) pre) :
    (∀ z, TopReg h z → z ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧ TopAt cn 1 (2 * node) z)) ∧
    (∀ z, TopReg t z → z ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧ TopAt cn 1 (2 * node + 1) z)) := by
  have hp := hE.path
  rw [PathE] at hp
  subst hp
  have key : ∀ z, z ∈ flattenNeed (Need.both r h t) → z ∉ flattenNeed cn ∨ node ≠ 0 := by
    intro z hz
    rcases hE.regs z hz with hr | hno
    · exact Or.inr (by have := RegAt.ge cn 1 node z hr; omega)
    · exact Or.inl hno
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases key z (List.mem_cons_of_mem _ (List.mem_append_left _ hz.mem)) with h0 | hn
    · exact Or.inl h0
    · exact Or.inr ⟨hn, rfl,
        (ShapeAt.topAt_half cn 1 node r h t (Nat.le_refl 1) (ShapeE.at_one hn hE.shape)).1 z hz⟩
  · rcases key z (List.mem_cons_of_mem _ (List.mem_append_right _ hz.mem)) with h0 | hn
    · exact Or.inl h0
    · exact Or.inr ⟨hn, rfl,
        (ShapeAt.topAt_half cn 1 node r h t (Nat.le_refl 1) (ShapeE.at_one hn hE.shape)).2 z hz⟩

/-- **The ops of `+split-need` on a need of the three clauses name only tops**: every register of an op is no
register of the callee's need, or the register at the top of the callee's need at the node or at one of its
children (and then the prefix is 1). -/
theorem SplitN.opTops {cn : Need} {node pre N : Nat} {e nh nt : Need} {K : List Pole}
    (hE : EntR cn node e pre) (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N)
    (hnd : (flattenNeed e).Nodup) :
    ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed cn ∨
      (node ≠ 0 ∧ pre = 1 ∧
        (TopAt cn 1 node y ∨ TopAt cn 1 (2 * node) y ∨ TopAt cn 1 (2 * node + 1) y)) := by
  intro op hop y hy
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  have htop : ∀ y, TopReg e y → y ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧
      (TopAt cn 1 node y ∨ TopAt cn 1 (2 * node) y ∨ TopAt cn 1 (2 * node + 1) y)) := by
    intro y ht
    rcases hE.top hnd ht with h | ⟨a, b, c⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, Or.inl c⟩
  cases S with
  | pair _ _ => cases hop
  | none => cases hop
  | this r h t hh ht hne =>
    rw [List.mem_singleton.1 hop] at hy
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (hnew _ hh)
    · exact Or.inl (hnew _ ht)
    · exact htop _ (Or.inl rfl)
  | both r h t hr tr nh nt M1 M2 =>
    rw [List.mem_singleton.1 hop] at hy
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨t0, t1⟩ := hE.halfTops
    rcases hy with rfl | rfl | rfl
    · rcases M1.regTop with h1 | h1
      · exact Or.inl (hnew _ h1)
      · rcases t0 _ h1 with h2 | ⟨a, b, c⟩
        · exact Or.inl h2
        · exact Or.inr ⟨a, b, Or.inr (Or.inl c)⟩
    · rcases M2.regTop with h1 | h1
      · exact Or.inl (hnew _ h1)
      · rcases t1 _ h1 with h2 | ⟨a, b, c⟩
        · exact Or.inl h2
        · exact Or.inr ⟨a, b, Or.inr (Or.inr c)⟩
    · exact htop _ (Or.inr ⟨_, _, rfl⟩)

/-- **The ops of `+into-need` on a need of the three clauses name only tops under the node**: every register
of an op is no register of the callee's need, or the register at the top of the callee's need at a node at or
under the node of the entry. -/
theorem IntoN.opTops {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) → ∀ np : Nat × Nat, EntR cn np.1 ned np.2 →
    (flattenNeed ned).Nodup →
    ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed cn ∨ ∃ m, np.1 ≠ 0 ∧ under np.1 m ∧ TopAt cn 1 m y := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ np _ _ op hop; cases hop
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn np hE hnd op hop y hy
    obtain ⟨S0, S1⟩ := EntR.split (node := np.1) (pre := np.2) hE S hcn (fun r hr => (hregs r hr).2)
    rcases List.mem_append.1 hop with hop | hop
    · have hE' : EntR cn (descend np (if h then 0 else 1)).1 (if h then nh else nt)
          (descend np (if h then 0 else 1)).2 := by
        cases h
        · exact S1
        · exact S0
      have hnd2 : (flattenNeed (if h then nh else nt)).Nodup := by
        cases h
        · exact (List.nodup_append.1 hnd').2.1
        · exact (List.nodup_append.1 hnd').1
      rcases ih (fun r hr => by have := hcn r hr; omega) (descend np (if h then 0 else 1)) hE' hnd2 op hop y hy
        with h0 | ⟨m, hm0, hmu, hmt⟩
      · exact Or.inl h0
      · rcases descend_sub np (if h then 0 else 1) with hz | ⟨hn, hu⟩
        · exact absurd hz hm0
        · exact Or.inr ⟨m, hn, under_trans hu hmu, hmt⟩
    · rcases S.opTops hE hcn hnd op hop y hy with h0 | ⟨hn, _, h1 | h1 | h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨np.1, hn, under_refl _, h1⟩
      · exact Or.inr ⟨2 * np.1, hn, under_child (by omega) (i := 0) (by omega), h1⟩
      · exact Or.inr ⟨2 * np.1 + 1, hn, under_child (by omega) (i := 1) (by omega), h1⟩

/-- **(BOND-POS) across a gate that retires a soft label, puts ops in front of its bond and makes pieces**
(the shape of `+soft-split` and of `+soft-into`): the ops name only registers that are none of the callee's, or
tops of the callee's need at nodes at or under the node of the label of which no piece's node is a strict
ancestor (`Piece` is the set of the nodes of the pieces).  From `StOK` ((NODES): the other labels of the call
are apart) and `ReqN` ((LAB-REQ): the recorded requests are apart from the label). -/
theorem BondPos.gate {s s' : GenSf TM} (hB : BondPos s) (hok : StOK s) (hR : ReqN s) {x : Nat} {sp : SoftPart}
    {c : SoftCall} (Piece : Nat → Prop) (hx : HoonMap.get s.sofp x = some sp)
    (hc : HoonMap.get s.soft sp.o = some c) (hso : s'.soft = s.soft)
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → (HoonMap.get s.sofp l = some p ∧ l ≠ x) ∨
      (p.o = sp.o ∧ Sub sp.node p.node ∧ Piece p.node))
    (hbl : ∀ o b', HoonMap.get (unpM s'.g) o = some b' → ∃ b K, HoonMap.get (unpM s.g) o = some b ∧
      b'.body = K ++ b.body ∧ (o ≠ sp.o → K = []) ∧
      ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed c.ned ∨
        ∃ m, sp.node ≠ 0 ∧ under sp.node m ∧ TopAt c.ned 1 m y ∧
          ∀ k, k ≠ 0 → Piece k → ¬ (under k m ∧ k ≠ m)) :
    BondPos s' := by
  refine hB.step bAlg (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
    (fun l p hl => ?_) ?_
  · rcases hsp l p hl with ⟨h1, _⟩ | ⟨h1, h2, _⟩
    · exact ⟨l, p, h1, rfl, Sub.refl _⟩
    · exact ⟨x, sp, hx, h1, h2⟩
  intro o c' hc' b' hb'
  rw [hso] at hc'
  obtain ⟨b, K, hb, hbody, hK0, hK⟩ := hbl o b' hb'
  refine ⟨b, K, hb, hbody, fun op hop y hy => ?_⟩
  by_cases ho : o = sp.o
  · subst ho
    rw [hc] at hc'; cases hc'
    have hnd := (hok.dom.shape sp.o c hc).nodup
    rcases hK op hop y hy with hno | ⟨m, hn0, hum, htop, hpc⟩
    · exact ⟨fun q hq hq0 => not_belowAt_of_not_mem hno, fun l p hl hpo hp0 => not_belowAt_of_not_mem hno⟩
    · have cmp : ∀ k, k ≠ 0 → BelowAt c.ned 1 k y → (under k m ∧ k ≠ m) ∧ ¬ NApart sp.node k := by
        intro k hk0 hb
        have h1 := TopAt.below_strict c.ned 1 m k y hnd (Nat.le_refl 1) htop hb
        refine ⟨h1, fun hap => ?_⟩
        rcases hap with h | h | ⟨h2, h3⟩
        · exact hn0 h
        · exact hk0 h
        · rcases under_comp (by omega) (by omega) m hum h1.1 with h4 | h4
          · exact h2 h4
          · exact h3 h4
      refine ⟨fun q hq hq0 hb => (cmp _ hq0 hb).2 (hR.2 x sp hx c hc q hq), fun l p hl hpo hp0 hb => ?_⟩
      rcases hsp l p hl with ⟨hl', hne⟩ | ⟨_, _, hpiece⟩
      · exact (cmp _ hp0 hb).2 (hok.dom.nodes x l sp p hx hl' (fun e' => hne e'.symm) hpo.symm)
      · exact hpc _ hp0 hpiece (cmp _ hp0 hb).1
  · rw [hK0 ho] at hop; cases hop

/-! ## The nodes of the pieces of `+soft-into` against the tops that its ops name -/

/-- The nodes of the places of the pieces along the way: the half beside the way at every step, and the place
at the end of the way. -/
def WayP : Nat × Nat → List (Bool × Need) → Nat → Prop
  | np, [], k => k = np.1
  | np, (h, _) :: rest, k =>
    k = (descend np (if h then 1 else 0)).1 ∨ WayP (descend np (if h then 0 else 1)) rest k

theorem WayP.sub : ∀ (sibs : List (Bool × Need)) (np : Nat × Nat) (k : Nat), WayP np sibs k → Sub np.1 k
  | [], np, k, h => by rw [WayP] at h; rw [h]; exact Sub.refl _
  | (b, _) :: rest, np, k, h => by
    rw [WayP] at h
    rcases h with h | h
    · rw [h]; exact descend_sub np _
    · exact Sub.trans (descend_sub np _) (WayP.sub rest _ k h)

/-- **The ops of `+into-need` name only tops of which no piece's node is a strict ancestor**: `IntoN.opTops`
with the nodes of the pieces (`WayP`). -/
theorem IntoN.opTopsP {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) → ∀ np : Nat × Nat, EntR cn np.1 ned np.2 →
    (flattenNeed ned).Nodup →
    ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed cn ∨ ∃ m, np.1 ≠ 0 ∧ under np.1 m ∧ TopAt cn 1 m y ∧
      ∀ k, k ≠ 0 → WayP np sibs k → ¬ (under k m ∧ k ≠ m) := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ np _ _ op hop; cases hop
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn np hE hnd op hop y hy
    obtain ⟨n, pr⟩ := np
    obtain ⟨S0, S1⟩ := EntR.split (node := n) (pre := pr) hE S hcn (fun r hr => (hregs r hr).2)
    rcases List.mem_append.1 hop with hop | hop
    · have hE' : EntR cn (descend (n, pr) (if h then 0 else 1)).1 (if h then nh else nt)
          (descend (n, pr) (if h then 0 else 1)).2 := by
        cases h
        · exact S1
        · exact S0
      have hnd2 : (flattenNeed (if h then nh else nt)).Nodup := by
        cases h
        · exact (List.nodup_append.1 hnd').2.1
        · exact (List.nodup_append.1 hnd').1
      rcases ih (fun r hr => by have := hcn r hr; omega) (descend (n, pr) (if h then 0 else 1)) hE' hnd2 op hop y hy
        with h0 | ⟨m, hm0, hmu, hmt, hmp⟩
      · exact Or.inl h0
      · rcases descend_sub (n, pr) (if h then 0 else 1) with hz | ⟨hn, hu⟩
        · exact absurd hz hm0
        · refine Or.inr ⟨m, hn, under_trans hu hmu, hmt, fun k hk0 hw hkm => ?_⟩
          rw [WayP] at hw
          rcases hw with hw | hw
          · exfalso
            rcases descend_nodes n pr with (h0 | h0) | ⟨hn0, e0, e1⟩
            · cases h
              · exact hk0 (by have hk : k = (descend (n, pr) 0).1 := hw
                              rw [hk]; exact h0)
              · exact (show (descend (n, pr) 0).1 ≠ 0 from hm0) h0
            · cases h
              · exact (show (descend (n, pr) 1).1 ≠ 0 from hm0) h0
              · exact hk0 (by have hk : k = (descend (n, pr) 1).1 := hw
                              rw [hk]; exact h0)
            · cases h
              · have hk : k = 2 * n := by
                  have hk : k = (descend (n, pr) 0).1 := hw
                  rw [hk]; exact e0
                have hu' : under (2 * n + 1) m := by
                  have hx : under (descend (n, pr) 1).1 m := hmu
                  rw [e1] at hx; exact hx
                have hkm1 := hkm.1
                rw [hk] at hkm1
                have := under_sib (by omega : 1 ≤ n) m (i := 0) (j := 1) (by omega) (by omega) hkm1 hu'
                omega
              · have hk : k = 2 * n + 1 := by
                  have hk : k = (descend (n, pr) 1).1 := hw
                  rw [hk]; exact e1
                have hu' : under (2 * n) m := by
                  have hx : under (descend (n, pr) 0).1 m := hmu
                  rw [e0] at hx; exact hx
                have hkm1 := hkm.1
                rw [hk] at hkm1
                have := under_sib (by omega : 1 ≤ n) m (i := 0) (j := 1) (by omega) (by omega) hu' hkm1
                omega
          · exact hmp k hk0 hw hkm
    · rcases S.opTops hE hcn hnd op hop y hy with h0 | ⟨hn, hp1, htops⟩
      · exact Or.inl h0
      · have hn' : n ≠ 0 := hn
        have hp1' : pr = 1 := hp1
        subst hp1'
        obtain ⟨d0, d1⟩ := descend_one' hn'
        have hall : ∀ k, k ≠ 0 → WayP (n, 1) ((h, if h then nt else nh) :: sibs) k → 2 * n ≤ k := by
          intro k hk0 hw
          rw [WayP] at hw
          rcases hw with hw | hw
          · cases h
            · have hk : k = (descend (n, 1) 0).1 := hw
              rw [d0] at hk
              have hk' : k = 2 * n := hk
              omega
            · have hk : k = (descend (n, 1) 1).1 := hw
              rw [d1] at hk
              have hk' : k = 2 * n + 1 := hk
              omega
          · have hs := WayP.sub sibs _ k hw
            cases h
            · have hs' : Sub (descend (n, 1) 1).1 k := hs
              rw [d1] at hs'
              rcases hs' with h0 | ⟨_, hu⟩
              · exact absurd h0 hk0
              · have hle : 2 * n + 1 ≤ k := under_le hu
                omega
            · have hs' : Sub (descend (n, 1) 0).1 k := hs
              rw [d0] at hs'
              rcases hs' with h0 | ⟨_, hu⟩
              · exact absurd h0 hk0
              · have hle : 2 * n ≤ k := under_le hu
                omega
        rcases htops with h1 | h1 | h1
        · refine Or.inr ⟨n, hn, under_refl _, h1, fun k hk0 hw hkm => ?_⟩
          have h2 := hall k hk0 hw
          have h3 := under_le hkm.1
          omega
        · refine Or.inr ⟨2 * n, hn, under_child (by omega) (i := 0) (by omega), h1, fun k hk0 hw hkm => ?_⟩
          have h2 := hall k hk0 hw
          have h3 := under_le hkm.1
          have h4 := hkm.2
          omega
        · refine Or.inr ⟨2 * n + 1, hn, under_child (by omega) (i := 1) (by omega), h1, fun k hk0 hw hkm => ?_⟩
          have h2 := hall k hk0 hw
          have h3 := under_le hkm.1
          have h4 := hkm.2
          have hk : k = 2 * n := by omega
          have hu := hkm.1
          rw [hk] at hu
          exact not_under_sib (by omega) hu

theorem WayP.way : ∀ (sibs : List (Bool × Need)) (np : Nat × Nat), WayP np sibs (wayPl np sibs).1
  | [], np => by rw [WayP, wayPl]
  | (b, _) :: rest, np => by rw [WayP, wayPl]; exact Or.inr (WayP.way rest _)

/-- The pieces of the siblings of the way are at nodes of `WayP`. -/
theorem IntoN.sibWayP {p : SoftPart} :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → ∀ (s : Nat) (np : Nat × Nat) (L : PieceL), 1 ≤ s → Jp p.node p.pre s np →
    SibL p s sibs L → ∀ x ∈ L, sureEmpty x.2.1 = false → WayP np sibs x.1.1 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro s np L _ _ hL x hx
    cases hL
    cases hx
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro s np L hs hJ hL x hx he
    cases hL with
    | cons _ _ _ _ L' pl b hpl hrest =>
      rw [WayP]
      rcases List.mem_cons.1 hx with rfl | hx
      · have hoff : (if h then nt else nh) ≠ Need.none := by
          intro e0
          have he' : sureEmpty (⟨if (if h then nt else nh) = Need.none then Need.none
              else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0)), HoonSet.empty⟩ : Sure LS) =
              false := he
          rw [if_pos e0, sureEmpty_none] at he'
          cases he'
        obtain ⟨node, pre, hr, epl⟩ := hpl hoff
        have hd := hJ (if h then 1 else 0) (by cases h <;> decide) (node, pre) hr
        refine Or.inl ?_
        show pl.1 = (descend np (if h then 1 else 0)).1
        rw [epl]
        show node = (descend np (if h then 1 else 0)).1
        exact congrArg Prod.fst hd
      · exact Or.inr (ih (2 * s + (if h then 0 else 1)) (descend np (if h then 0 else 1)) L' (by omega)
          (Jp.step hJ hs (by cases h <;> decide)) hrest x hx he)

set_option maxHeartbeats 1600000 in
/-- **(BOND-POS) is kept by `+soft-into`** (Hoon line 5368) when the entry meets the three clauses against the
need of its callee: the ops of `+into-need` name tops under the node of the label (`IntoN.opTopsP`), the label
is retired, the pieces are at the nodes of `WayP` or at no node (`BondPos.gate`). -/
theorem softInto_bondPos {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      EntR c.ned p.node e.sure.ned p.pre) : BondPos s' := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      obtain ⟨hsoft, hgeq, _, hold, hnew, hP, _⟩ := hmk.st hlabB
      have hNE := hmk.nonempty
      have hsoft' : s'.soft = s.soft := hsoft
      have hblk : s'.g.blocks = g1.blocks := congrArg (fun g => g.blocks) hgeq
      have labs : ∀ l q, HoonMap.get s'.sofp l = some q →
          (HoonMap.get s.sofp l = some q ∧ l ≠ e.o) ∨
            (q.o = p.o ∧ Sub p.node q.node ∧ (q.node = 0 ∨ WayP (p.node, p.pre) sibs q.node)) := by
        intro l q hlq
        by_cases hlt : l < g1.bo
        · have h1 : HoonMap.get (HoonMap.del s.sofp e.o) l = some q := by
            have h0 := hold l hlt
            rw [← h0]; exact hlq
          rw [HoonMap.get_del] at h1
          by_cases hle : l = e.o
          · rw [if_pos hle] at h1; cases h1
          · rw [if_neg hle] at h1; exact Or.inl ⟨h1, hle⟩
        · obtain ⟨hqo, _, x, hx, b, hb, hbo⟩ := hnew l q (Nat.le_of_not_lt hlt) hlq
          rcases hP x hx with ⟨e0, _⟩ | ⟨l', e1, _, _, hl1⟩
          · rw [e0] at hb; cases hb
          · have hne : sureEmpty x.2.1 = false := hNE x hx b hb
            rw [e1] at hb
            have hbe := List.mem_singleton.1 hb
            subst hbe
            have hll : l' = l := hbo
            subst hll
            have hq' : HoonMap.get s'.sofp l' = some q := hlq
            rw [hl1] at hq'
            cases hq'
            have hw : x.1.1 = 0 ∨ WayP (p.node, p.pre) sibs x.1.1 := by
              rcases List.mem_cons.1 hx with rfl | hx
              · obtain ⟨node, pre, hr, edd⟩ := hdd hne
                show dd.1 = 0 ∨ WayP (p.node, p.pre) sibs dd.1
                rw [edd]
                show node = 0 ∨ WayP (p.node, p.pre) sibs node
                by_cases h1 : axe = 1
                · subst h1
                  obtain ⟨_, esib⟩ := I.stop_nd (Nat.le_refl 1)
                  rw [esib, WayP]
                  rcases softRel_one hr with ⟨_, h0, _⟩ | ⟨_, a1, _⟩
                  · exact Or.inl h0
                  · exact Or.inr a1
                · obtain ⟨e1', _⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _)
                    (node, pre) (by rw [zpeg_one_left]; exact hr)
                  refine Or.inr ?_
                  rw [show node = (wayPl (p.node, p.pre) sibs).1 from congrArg Prod.fst e1']
                  exact WayP.way sibs _
              · rcases List.mem_cons.1 hx with rfl | hx
                · refine Or.inl ?_
                  show dl.1 = 0
                  rw [hdl hne]
                · exact Or.inr (I.sibWayP 1 (p.node, p.pre) L (Nat.le_refl 1) (Jp.base _ _) sL x hx hne)
            refine Or.inr ⟨rfl, ?_, hw⟩
            rcases hw with h0 | hw
            · exact Or.inl h0
            · exact WayP.sub sibs _ _ hw
      have hKnp : ∀ o, ∀ q ∈ (if o = p.o then K else []), ∀ x ∈ Opt.poleRegs q, HoonMap.get s.g.cond x = none := by
        intro o q hq x hx
        by_cases ho : o = p.o
        · rw [if_pos ho] at hq
          rcases ((I.facts hreg hnl).2.1 q hq x hx).2 with h1 | h1
          · exact hnc x h1
          · exact cond_none_of_ge hok h1
        · rw [if_neg ho] at hq; cases hq
      have hU' : unpM s'.g = unpM g1 := by rw [hgeq]; rfl
      have hbody : ∀ o b', HoonMap.get (unpM s'.g) o = some b' → ∃ b, HoonMap.get (unpM s.g) o = some b ∧
          b'.body = (if o = p.o then K else []) ++ b.body := by
        intro o b' hb'
        rw [hU', unpM_prep hprep hKnp o] at hb'
        cases hb0 : HoonMap.get (unpM s.g) o with
        | none => rw [hb0] at hb'; cases hb'
        | some b =>
          rw [hb0] at hb'
          cases hb'
          exact ⟨b, rfl, rfl⟩
      cases hc : HoonMap.get s.soft p.o with
      | none =>
        refine hB.step bAlg (fun o c' hc' => ⟨c', by rw [hsoft'] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
          (fun l q hlq => ?_) ?_
        · rcases labs l q hlq with ⟨h1, _⟩ | ⟨h1, h2, _⟩
          · exact ⟨l, q, h1, rfl, Sub.refl _⟩
          · exact ⟨e.o, p, hg, h1, h2⟩
        · intro o c' hc' b' hb'
          rw [hsoft'] at hc'
          obtain ⟨b, hb, hbd⟩ := hbody o b' hb'
          have ho : o ≠ p.o := fun e0 => by rw [e0, hc] at hc'; cases hc'
          rw [if_neg ho] at hbd
          exact ⟨b, [], hb, hbd, fun op hop => by cases hop⟩
      | some c =>
        have hcn : ∀ r ∈ flattenNeed c.ned, r < s.g.re := (hok.soft.regs p.o c hc).1
        refine hB.gate hok hR (fun k => k = 0 ∨ WayP (p.node, p.pre) sibs k) hg hc hsoft'
          (fun l q hlq => ?_) ?_
        · rcases labs l q hlq with h1 | ⟨h1, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h2, h3⟩
        · intro o b' hb'
          obtain ⟨b, hb, hbd⟩ := hbody o b' hb'
          refine ⟨b, if o = p.o then K else [], hb, hbd, fun ho => if_neg ho, fun op hop y hy => ?_⟩
          by_cases ho : o = p.o
          · rw [if_pos ho] at hop
            rcases I.opTopsP hcn (p.node, p.pre) (hE p c hg hc) hnd op hop y hy with h0 | ⟨m, a1, a2, a3, a4⟩
            · exact Or.inl h0
            · refine Or.inr ⟨m, a1, a2, a3, fun k hk0 hpk => ?_⟩
              rcases hpk with h0 | hpk
              · exact absurd h0 hk0
              · exact a4 k hk0 hpk
          · rw [if_neg ho] at hop; cases hop

/-! ## 6. The frame of (BOND-POS) of the whole walks of `+split` and `+into` (run 34)

The walks `SplW` and `IntW` are steps at blocks that are no bonds (`+split-sure`, `+into-sure` at an entry that is
no soft label) and the two gates (`+soft-split`, `+soft-into`); `BKP` of the walk is the composition. -/

set_option maxHeartbeats 1600000 in
/-- **(BOND-POS) across a walk of `+split`**, when every entry at a soft label meets the three clauses. -/
theorem SplW.bk : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo ∧ (HoonMap.get s.sofp t.o = none → HoonMap.get s.soft t.o = none)) →
    (T.map (·.o)).Nodup →
    (∀ t ∈ T, ∀ p c, HoonMap.get s.sofp t.o = some p → HoonMap.get s.soft p.o = some c →
      EntR c.ned p.node t.sur.ned p.pre ∧ noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    BKP s s'
  | [], s, s', M, _, _, _, _, _, _, _, _, _ => by
    cases M
    exact BKP.refl _
  | t :: T, s, s', M, hok, hlax, hnd, hlt, hnc, hT, hlabs, hpc, hPl => by
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      have hnd' : (flattenNeed sur.ned ++ T.flatMap Wst.regs).Nodup := hnd
      obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
      have hlt1 : ∀ x ∈ flattenNeed sur.ned, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
      have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
      obtain ⟨hbo0, hts0⟩ := hT (⟨o, sur, hs, ts⟩ : Wst) (by simp)
      have hbo0 : o < s.g.bo := hbo0
      haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
      obtain ⟨K, S, hl, P, hok1, hndn, hregn, hunp1, hrun1⟩ := split_step (gul := A 0) hok step
        (hlax (⟨o, sur, hs, ts⟩ : Wst) (by simp)) nd1 hlt1
        (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hn (hts0 hn)
        (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      have hre1 : s.g.re ≤ gb.re := P.re_le
      have hcd : gb.cond = s.g.cond := by
        have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
      have hbo1 : gb.bo = s.g.bo := by
        have e := congrArg (fun g : Gen TM => g.bo) P.rest; exact e
      have ih := SplW.bk T (s := ⟨gb, s.soft, s.sofp⟩) rest
        hok1 (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
        (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
        (fun x hx => by
          show HoonMap.get gb.cond x = none
          rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
        (fun t' ht' => by
          obtain ⟨h1, h2⟩ := hT t' (List.mem_cons_of_mem _ ht')
          exact ⟨by show t'.o < gb.bo; omega, h2⟩)
        (List.nodup_cons.1 hlabs).2
        (fun t' ht' => hpc t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
      have b1 : BKP s ⟨gb, s.soft, s.sofp⟩ := BKP.frameEq rfl (fun o' c hc => by
        have hne : o' ≠ o := fun e => by rw [e, hts0 hn] at hc; cases hc
        show HoonMap.get (unpM gb) o' = _
        rw [hunp1 o']
        simp only [at1, if_neg hne, List.nil_append]
        cases HoonMap.get (unpM s.g) o' <;> rfl) rfl
      exact fun al hR hB => ih al (hR.sub rfl (LabSub.of_eq rfl)) (b1 al hR hB)
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnd' : (flattenNeed e.sure.ned ++ T.flatMap Wst.regs).Nodup := hnd
      obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
      have hlt1 : ∀ x ∈ flattenNeed e.sure.ned, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
      have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
      have hnc1 : ∀ x ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond x = none := fun x hx =>
        hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
      obtain ⟨p, hg⟩ := isSome_get hl
      obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp e.o p hg)
      have hE0 := hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp)
      obtain ⟨_, hnl⟩ := hE0 p c0 hg hc0
      obtain ⟨p1, hg1, hok1, hsoft, hcond, hle, hre1, hkeepB, hkeep, hents, hndl, hndr, hregs, htg1, hfr1, hpn1⟩ :=
        softSplit_st step hok hnl nd1 hlt1 hnc1
      have hlabs' : (e.o :: T.map (·.o)).Nodup := hlabs
      have hkT : ∀ t' ∈ T, t'.o ≠ e.o := fun t' ht' e0 =>
        (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e0⟩)
      have hTo : ∀ t' ∈ T, t'.o < s.g.bo := fun t' ht' => (hT t' (List.mem_cons_of_mem _ ht')).1
      have hsp1 : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o :=
        fun t' ht' => hkeep t'.o (hTo t' ht') (hkT t' ht')
      have ih := SplW.bk T (s := s1) rest hok1
        (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
        (fun x hx => by have := hlt2 x hx; omega)
        (fun x hx => by rw [hcond]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
        (fun t' ht' => by
          obtain ⟨h1, h2⟩ := hT t' (List.mem_cons_of_mem _ ht')
          refine ⟨by omega, fun h => ?_⟩
          rw [hsoft]; exact h2 (by rw [← hsp1 t' ht']; exact h))
        (List.nodup_cons.1 hlabs').2
        (fun t' ht' p' c' hp' hc' => by
          rw [hsp1 t' ht'] at hp'; rw [hsoft] at hc'
          exact hpc t' (List.mem_cons_of_mem _ ht') p' c' hp' hc')
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hsoft]; exact hc))
      exact fun al hR hB => ih al (hR.sub hsoft (softSplit_labSub step))
        (softSplit_bondPos_entR step hok hnl nd1 hlt1 hnc1 hB hR (fun p' c' hp' hc' => (hE0 p' c' hp' hc').1))

set_option maxHeartbeats 1600000 in
/-- **(BOND-POS) across a walk of `+into`**, when every entry at a soft label meets the three clauses. -/
theorem IntW.bk (axe : Nat) : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo ∧ (HoonMap.get s.sofp t.o = none → HoonMap.get s.soft t.o = none)) →
    (T.map (·.o)).Nodup →
    (∀ t ∈ T, ∀ p c, HoonMap.get s.sofp t.o = some p → HoonMap.get s.soft p.o = some c →
      EntR c.ned p.node t.sur.ned p.pre ∧ noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    BKP s s'
  | [], s, s', M, _, _, _, _, _, _, _, _, _ => by
    cases M
    exact BKP.refl _
  | t :: T, s, s', M, hok, hlax, hnd, hlt, hnc, hT, hlabs, hpc, hPl => by
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      have hnd' : (flattenNeed sur.ned ++ T.flatMap Wst.regs).Nodup := hnd
      obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
      have hlt1 : ∀ x ∈ flattenNeed sur.ned, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
      have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
      obtain ⟨hbo0, hts0⟩ := hT (⟨o, sur, hs, ts⟩ : Wst) (by simp)
      have hbo0 : o < s.g.bo := hbo0
      haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
      obtain ⟨K, P, hok1, hndn, hregn, hunp1, hrun1⟩ := into_step (gul := A 0) hok step
        (hlax (⟨o, sur, hs, ts⟩ : Wst) (by simp)) nd1 hlt1
        (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hn (hts0 hn)
        (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      have hre1 : s.g.re ≤ gb.re := P.re_le
      have hcd : gb.cond = s.g.cond := by
        have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
      have hbo1 : gb.bo = s.g.bo := by
        have e := congrArg (fun g : Gen TM => g.bo) P.rest; exact e
      have ih := IntW.bk axe T (s := ⟨gb, s.soft, s.sofp⟩) rest
        hok1 (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
        (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
        (fun x hx => by
          show HoonMap.get gb.cond x = none
          rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
        (fun t' ht' => by
          obtain ⟨h1, h2⟩ := hT t' (List.mem_cons_of_mem _ ht')
          exact ⟨by show t'.o < gb.bo; omega, h2⟩)
        (List.nodup_cons.1 hlabs).2
        (fun t' ht' => hpc t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
      have b1 : BKP s ⟨gb, s.soft, s.sofp⟩ := BKP.frameEq rfl (fun o' c hc => by
        have hne : o' ≠ o := fun e => by rw [e, hts0 hn] at hc; cases hc
        show HoonMap.get (unpM gb) o' = _
        rw [hunp1 o']
        simp only [at1, if_neg hne, List.nil_append]
        cases HoonMap.get (unpM s.g) o' <;> rfl) rfl
      exact fun al hR hB => ih al (hR.sub rfl (LabSub.of_eq rfl)) (b1 al hR hB)
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnd' : (flattenNeed e.sure.ned ++ T.flatMap Wst.regs).Nodup := hnd
      obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
      have hlt1 : ∀ x ∈ flattenNeed e.sure.ned, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
      have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
        hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
      have hnc1 : ∀ x ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond x = none := fun x hx =>
        hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
      obtain ⟨p, hg⟩ := isSome_get hl
      obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp e.o p hg)
      have hE0 := hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp)
      obtain ⟨_, hnl⟩ := hE0 p c0 hg hc0
      obtain ⟨p1, hg1, hok1, hsoft, hcond, hle, hre1, hkeepB, hkeep, hents, hndl, hndr, hregs, htg1, hfr1, hpn1⟩ :=
        softInto_st step hok hnl nd1 hlt1 hnc1
      have hlabs' : (e.o :: T.map (·.o)).Nodup := hlabs
      have hkT : ∀ t' ∈ T, t'.o ≠ e.o := fun t' ht' e0 =>
        (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e0⟩)
      have hTo : ∀ t' ∈ T, t'.o < s.g.bo := fun t' ht' => (hT t' (List.mem_cons_of_mem _ ht')).1
      have hsp1 : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o :=
        fun t' ht' => hkeep t'.o (hTo t' ht') (hkT t' ht')
      have ih := IntW.bk axe T (s := s1) rest hok1
        (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
        (fun x hx => by have := hlt2 x hx; omega)
        (fun x hx => by rw [hcond]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
        (fun t' ht' => by
          obtain ⟨h1, h2⟩ := hT t' (List.mem_cons_of_mem _ ht')
          refine ⟨by omega, fun h => ?_⟩
          rw [hsoft]; exact h2 (by rw [← hsp1 t' ht']; exact h))
        (List.nodup_cons.1 hlabs').2
        (fun t' ht' p' c' hp' hc' => by
          rw [hsp1 t' ht'] at hp'; rw [hsoft] at hc'
          exact hpc t' (List.mem_cons_of_mem _ ht') p' c' hp' hc')
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hsoft]; exact hc))
      exact fun al hR hB => ih al (hR.sub hsoft (softInto_labSub step hok hnl nd1 hlt1))
        (softInto_bondPos step hok hnl nd1 hlt1 hnc1 hB hR (fun p' c' hp' hc' => (hE0 p' c' hp' hc').1))

/-- The hypotheses of the walks of `+split` and `+into` at the state behind the `%hop` block, from the goal. -/
theorem walk_hyps {s : GenSf TM} {nex : NextL LS} {T : List Wst} (T0 : List Wst)
    {hs ts : List (Nat × Sure LS)} (hT0 : T0 = (⟨s.g.bo, nex.laz.sure, hs, ts⟩ : Wst) :: T)
    (hok : StOK s) (G : GoalN s nex.laz nex.th) (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q)
    (k1 : T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents) :
    StOK (hopS s nex.th) ∧
    (∀ t ∈ T0, laxIn false t.sur.ned = true) ∧
    (T0.flatMap Wst.regs).Nodup ∧ (∀ x ∈ T0.flatMap Wst.regs, x < (hopS s nex.th).g.re) ∧
    (∀ x ∈ T0.flatMap Wst.regs, HoonMap.get (hopS s nex.th).g.cond x = none) ∧
    (∀ t ∈ T0, t.o < (hopS s nex.th).g.bo ∧
      (HoonMap.get (hopS s nex.th).sofp t.o = none → HoonMap.get (hopS s nex.th).soft t.o = none)) ∧
    (T0.map (·.o)).Nodup ∧
    (∀ t ∈ T0, ∀ p c, HoonMap.get (hopS s nex.th).sofp t.o = some p →
      HoonMap.get (hopS s nex.th).soft p.o = some c →
      EntR c.ned p.node t.sur.ned p.pre ∧ noLax t.sur.ned = true) ∧
    (∀ t ∈ T0, ∀ o' c, HoonMap.get (hopS s nex.th).soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) := by
  subst hT0
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTq : ∀ t ∈ T, (⟨t.o, t.sur, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := fun t ht => by
    obtain ⟨e, he, h1, h2⟩ := hTk t ht
    rw [← h1, ← h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hTr : ((⟨s.g.bo, nex.laz.sure, hs, ts⟩ : Wst) :: T).flatMap Wst.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  refine ⟨hok1, fun t ht => ?_, by rw [hTr]; exact G.nodup, fun x hx => G.regs x (by rw [← hTr]; exact hx),
    fun x hx => G.ncond x (by rw [← hTr]; exact hx), fun t ht => ?_, ?_, fun t ht p c hp hc => ?_,
    fun t ht o' c hc => ?_⟩
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact lx0
    · obtain ⟨e, he, _, hes⟩ := hTk t ht
      rw [← hes]; exact lxe e he
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨Nat.lt_succ_self _, fun _ => hok.soft_none (Nat.le_refl _)⟩
    · refine ⟨Nat.lt_succ_of_lt (hTlt t ht), fun hno => ?_⟩
      rcases G.ent _ (hTq t ht) with ⟨_, hs⟩ | hs
      · exact hs
      · have hs' : (HoonMap.get s.sofp t.o).isSome = true := hs
        have hno' : HoonMap.get s.sofp t.o = none := hno
        rw [hno'] at hs'; cases hs'
  · have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  · rcases List.mem_cons.1 ht with rfl | ht
    · have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
      rw [hbo_no] at hp'; cases hp'
    · exact hSh _ (hTq t ht) p hp c hc
  · rcases List.mem_cons.1 ht with rfl | ht
    · have h3 := hok.plain_lt (o := o') (c := c) hc
      have h4 := hok.last_lt (o := o') (c := c) hc
      show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
      omega
    · exact ⟨(G.own.ent _ (hTq t ht) o' c hc).2.1.symm, (G.own.ent _ (hTq t ht) o' c hc).1.symm⟩

/-- **The frame of (BOND-POS) of `+split`** toward a goal whose entries are in the class `ShQ`. -/
theorem split_bkp {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q) : BKP s s' := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := splitLS_splW h hok
  obtain ⟨hok1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := walk_hyps _ rfl hok G hlax hkeys hSh k1
  have b := SplW.bk _ M hok1 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : BKP s (hopS s nex.th) := BKP.frameEq rfl (BFr.emit hok _) rfl
  exact fun al hR hB => b al (hR.sub rfl (LabSub.of_eq rfl)) (b0 al hR hB)

/-- **The frame of (BOND-POS) of `+into`** toward a goal whose entries are in the class `ShQ`. -/
theorem into_bkp {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz)
    (hSh : ∀ q ∈ entries (A 0) nex.laz whole, ShQ s q) : BKP s s' := by
  obtain ⟨rfl, T, M, k1, _, _⟩ := intoLS_intW h hok
  obtain ⟨hok1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := walk_hyps _ rfl hok G hlax hkeys hSh k1
  have b := IntW.bk axe _ M hok1 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : BKP s (hopS s nex.th) := BKP.frameEq rfl (BFr.emit hok _) rfl
  exact fun al hR hB => b al (hR.sub rfl (LabSub.of_eq rfl)) (b0 al hR hB)

end Formalization.SkaModel.RunSpec
