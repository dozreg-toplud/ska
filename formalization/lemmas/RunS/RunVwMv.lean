import lemmas.RunS.RunVwCopy
import lemmas.RunS.RunFrontV

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The parts of the view kit of `RunVwSplit.lean` that the site of `+lerf` reads (moved, 2026-12-24)

Moved here VERBATIM from `RunVwSplit.lean` (track V wrote them) on 2026-12-24 by track W on the coordinator's
ruling, for the import order only: `RunVwSplit.lean` imports `RunInto`, `RunSplitSoft`, `RunIntoSoft`, which
stand above the site of `+lerf` (`RunSixLaw`, `RunLerfSoft`, `RunSixSoft`), and that site reads these.  No
statement, name or proof is changed; `RunVwSplit.lean` imports this file.  Its line numbers there, before:

* 198-207 `OpsV` (the ops of one front); 352-374 `unproxy_keepV`, `map_selfV`, `OpsV.ren`; 410-464
  `OpsV.frontEnt` (the front of an entry at its block as a step `FrontE`);
* 467-512 `VwG.idV` (the step that changes nothing), `noJmp_prepV`, `Turn` (the turn of one entry); 713-745
  `Turn.ofOps`;
* 1177-1688 section 5, `MvG` (two graphs that differ by where a set of registers is filled), whole, and of
  section 6 the lemmas `entOwnL_appV` .. `MvG.ofView`.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-- **The ops `K` of one front**, put in front of a block for a need with the registers `ned`, against the
registers `nw` of the needs handed back, at the counter `N` of registers: (READ) a read is of `nw` or of the
destination of an op in front; (COVER) a register of the need is of `nw` or written; every register named is
of the need or new; so is every register of `nw`. -/
structure OpsV (N : Nat) (ned nw : List Nat) (K : List Pole) : Prop where
  rd : RdOps (fun ρ => ρ ∈ nw) K
  cov : ∀ ρ ∈ ned, ρ ∈ nw ∨ ρ ∈ K.filterMap aliasDst
  regs : ∀ p ∈ K, ∀ z ∈ Opt.poleRegs p, z ∈ ned ∨ N ≤ z
  nws : ∀ ρ ∈ nw, ρ ∈ ned ∨ N ≤ ρ

/-- A register of the need, or a new one, is no proxy. -/
theorem unproxy_keepV {s : GenSf TM} (hok : StOK s) {ned : List Nat}
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) {a : Nat} (ha : a ∈ ned ∨ s.g.re ≤ a) :
    unproxy s.g.cond a = a := by
  apply unproxy_fix
  rcases ha with ha | ha
  · exact hnc a ha
  · cases hg : HoonMap.get s.g.cond a with
    | none => rfl
    | some e =>
      have := (hok.cond a e hg).1
      omega

theorem map_selfV {α : Type} {f : α → α} : ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a (by simp), map_selfV (fun x hx => h x (by simp [hx]))]

/-- The ops of a front name no proxy. -/
theorem OpsV.ren {s : GenSf TM} {ned nw : List Nat} {K : List Pole} (hok : StOK s) (V : OpsV s.g.re ned nw K)
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) : K.map (renPole (unproxy s.g.cond)) = K :=
  map_selfV (fun p hp => renPole_id _ p (fun z hz => unproxy_keepV hok hnc (V.regs p hp z hz)))

/-- **The front of an entry at its block, which is no soft label**, as a step `FrontE` from the entry to the
entries `Eb` handed back at the block, with no sure side (any target `t`). -/
theorem OpsV.frontEnt {s : GenSf TM} {gb : Gen TM} {e : LazyEnt LS} {Eb : List (LazyEnt LS)} {nw : List Nat}
    {K : List Pole} (t : Nat) (hok : StOK s) (P : Prep (at1 e.o K) s.g gb)
    (V : OpsV s.g.re (flattenNeed e.sure.ned) nw K)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hns : HoonMap.get s.sofp e.o = none) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hEr : ∀ ρ, ρ ∈ nw ↔ ∃ q ∈ Eb, ρ ∈ flattenNeed q.sure.ned) :
    FrontE [e] Eb t [] [] s ⟨gb, s.soft, s.sofp⟩ := by
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest
    exact e
  have hat : ∀ x, x = e.o → at1 e.o K x = K := fun x hx => by unfold at1; rw [if_pos hx]
  have hnat : ∀ x, x ≠ e.o → at1 e.o K x = [] := fun x hx => by unfold at1; rw [if_neg hx]
  have hin : ∀ ρ, ρ ∈ nw → EntsAt Eb e.o ρ := fun ρ h => by
    obtain ⟨q, hq, hρ⟩ := (hEr ρ).1 h
    exact ⟨q, hq, hEb q hq, hρ⟩
  refine ⟨rfl, rfl, hcd, fun x hx => ?_, fun x b hb => ?_, fun e' hs => ?_, fun r hr => by cases hr⟩
  · show HoonMap.get gb.blocks x = none
    rw [P.blocks x, hx]; rfl
  · refine ⟨at1 e.o K x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show HoonMap.get gb.blocks x = _
      rw [P.blocks x, hb]; rfl
    · by_cases hx : x = e.o
      · rw [hat x hx, V.ren hok hnc, hx]
        exact V.rd.mono (fun ρ h => Or.inr (hin ρ h))
      · rw [hnat x hx]
        exact RdOps.nil _
    · intro _ ρ hρ
      cases hρ
    · rintro ρ ⟨e', he', heo, hρ⟩
      have ee : e' = e := by simpa using he'
      rw [ee] at heo hρ
      rw [hat x heo.symm, ← heo]
      exact (V.cov ρ hρ).imp (hin ρ) id
    · intro d hd
      by_cases hx : x = e.o
      · rw [hat x hx] at hd
        obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
        have hz := V.regs p hp d (aliasDst_mem hpd)
        exact ⟨hz.elim (fun h => Or.inr (Or.inr ⟨e, by simp, hx.symm, h⟩)) Or.inl, unproxy_keepV hok hnc hz⟩
      · rw [hnat x hx] at hd
        exact absurd hd (by simp)
    · rintro ρ ⟨q, hq, hqo, hρ⟩
      exact (V.nws ρ ((hEr ρ).2 ⟨q, hq, hρ⟩)).elim
        (fun h => Or.inr (Or.inr ⟨e, by simp, (hEb q hq).symm.trans hqo, h⟩)) Or.inl
  · constructor
    · intro h
      rw [hEb e' h, hns] at hs
      cases hs
    · intro h
      have ee : e' = e := by simpa using h
      rw [ee, hns] at hs
      cases hs

/-- The step that changes nothing. -/
theorem VwG.idV (s : GenSf TM) (E : List (LazyEnt LS)) (t : Nat) (g : List Nat) : VwG s s E t g E t g :=
  ⟨fun F _ _ h' hh' r hr => by
      by_cases hg : r ∈ g
      · exact Or.inl hg
      · exact Or.inr ⟨hg, h', hh', hr⟩,
    fun F X _ _ _ _ hND hNS => ⟨hND, hNS⟩, fun F _ _ _ _ _ h0 => h0⟩

/-- A step that puts ops in front of blocks keeps "no block jumps to `t`" (the raw half of `NoJmp`). -/
theorem noJmp_prepV {s s' : GenSf TM} {K : Nat → List Pole} {t : Nat}
    (hb : ∀ x, HoonMap.get s'.g.blocks x =
      (HoonMap.get s.g.blocks x).map fun b => (⟨b.par, K x ++ b.body, b.fin⟩ : Blob))
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) :
    ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → t ∉ finTargets b0.fin := by
  intro y b0 h
  rw [hb y] at h
  cases hr : HoonMap.get s.g.blocks y with
  | none => rw [hr] at h; cases h
  | some b1 =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact hnj y b1 hr

/-- **The turn of one entry in the spin of a gate** (`+split` 6611, `+into` 6522): from the state `s` to `s'`
the entry `e` gives the entries `P`.  `vw`: the three view clauses of the turn, with no sure side, at the
target `t` (the gate's new block), in a state where no block jumps to `t` and `t` is no block of a bond (so
the new half of `src` is free, `SrcNS.of_noJmp`, `EntFar.of_noJmp`); `nj`: no block jumps to `t` behind the turn
either.  The products are at the block of the entry or at new labels, and name
registers of the entry or new ones.  A label below the old `bo` that is soft behind was soft before (`was`), and
every label but that of the entry reads as before (`keep`); the soft calls and the proxies are as before. -/
structure Turn (t : Nat) (s s' : GenSf TM) (e : LazyEnt LS) (P : List (LazyEnt LS)) : Prop where
  vw : (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) → HoonMap.get s.soft t = none →
    VwG s s' [e] t [] P t []
  nj : (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) →
    ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → t ∉ finTargets b0.fin
  bo : s.g.bo ≤ s'.g.bo
  re : s.g.re ≤ s'.g.re
  ent : ∀ q ∈ P, q.o < s'.g.bo ∧ (s.g.bo ≤ q.o ∨ q.o = e.o)
  regs : ∀ q ∈ P, ∀ r ∈ flattenNeed q.sure.ned, r < s'.g.re ∧ (s.g.re ≤ r ∨ r ∈ flattenNeed e.sure.ned)
  was : ∀ l, l < s.g.bo → (HoonMap.get s'.sofp l).isSome = true → (HoonMap.get s.sofp l).isSome = true
  keep : ∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l
  soft : s'.soft = s.soft
  cond : s'.g.cond = s.g.cond
  ok : StOK s'

/-- **The turn of an entry at a block that is no soft label**, from the ops of its front. -/
theorem Turn.ofOps {s : GenSf TM} {gb : Gen TM} {e : LazyEnt LS} {Eb : List (LazyEnt LS)} {nw : List Nat}
    {K : List Pole} (t : Nat) (hok : StOK s) (hok' : StOK ⟨gb, s.soft, s.sofp⟩)
    (P : Prep (at1 e.o K) s.g gb) (V : OpsV s.g.re (flattenNeed e.sure.ned) nw K)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hns : HoonMap.get s.sofp e.o = none) (heo : e.o < s.g.bo) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hEr : ∀ ρ, ρ ∈ nw ↔ ∃ q ∈ Eb, ρ ∈ flattenNeed q.sure.ned) (hlt : ∀ ρ ∈ nw, ρ < gb.re) :
    Turn t s ⟨gb, s.soft, s.sofp⟩ e Eb := by
  have hbo : gb.bo = s.g.bo := by
    have e := congrArg (fun g : Gen TM => g.bo) P.rest
    exact e
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest
    exact e
  refine ⟨fun hnj hst => ?_, noJmp_prepV (s := s) (s' := ⟨gb, s.soft, s.sofp⟩) (K := at1 e.o K) P.blocks,
    Nat.le_of_eq hbo.symm, P.re_le, fun q hq => ⟨?_, Or.inr (hEb q hq)⟩, fun q hq r hr => ?_,
    fun l _ h => h, fun l _ _ => rfl, rfl, hcd, hok'⟩
  · exact VwG.ofFront2 (V.frontEnt t hok P hnc hns hEb hEr)
      (fun k b hb => by
        cases hp : HoonMap.get s.sofp k with
        | none => rfl
        | some p =>
          have := (hok.soft.lab k p hp).2
          rw [hb] at this; cases this)
      (StOK.vargs hok)
      (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
      (fun F _ c e' y _ _ h => (List.not_mem_nil h).elim) hnj hst hok.sofp
  · show q.o < gb.bo
    rw [hEb q hq, hbo]
    exact heo
  · have h1 := (hEr r).2 ⟨q, hq, hr⟩
    exact ⟨hlt r h1, (V.nws r h1).symm⟩

/-! ## 5. Two graphs that differ by where a set of registers is filled -/

/-- **Two graphs that differ only by where the registers `R` are filled**: `G` fills them at the end of the
block `h`, `G'` in front of the block `k`.  `h` is `[~ * %hop ~ k]` in both and is the only block that jumps to
`k`.  (The view of an entry at a soft label of the call whose bond block is `k` and whose head is `h`, against
the view of the same entry read as an entry AT `k`.) -/
structure MvG (G G' : BG) (h k : Nat) (R : Nat → Prop) : Prop where
  ne : h ≠ k
  same : ∀ x, x ≠ h → x ≠ k → G' x = G x
  hd : ∃ (par : List Nat) (Y Z Z' : List Pole), G h = some ⟨par, Y ++ Z, Termin.hop (jmp0 k)⟩ ∧
    G' h = some ⟨par, Y ++ Z', Termin.hop (jmp0 k)⟩ ∧ (∀ op ∈ Z, aliasReads op = []) ∧
    (∀ op ∈ Z', aliasReads op = []) ∧ ∀ r, r ∈ Z.filterMap aliasDst ↔ (r ∈ Z'.filterMap aliasDst ∨ R r)
  bd : ∃ (par : List Nat) (W B : List Pole) (fin : Termin), G k = some ⟨par, B, fin⟩ ∧
    G' k = some ⟨par, W ++ B, fin⟩ ∧ (∀ op ∈ W, aliasReads op = []) ∧ ∀ r, r ∈ W.filterMap aliasDst ↔ R r
  pred : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = k → x = h

/-- A read of a block `[par (Y ++ Z) %hop ~ k]` whose end `Z` reads nothing is a read of `Y`, so it is a read
of the block with any other end. -/
theorem read_headV {par : List Nat} {Y Z Z' : List Pole} {k i r : Nat} (hZ : ∀ op ∈ Z, aliasReads op = [])
    (hrd : ReadAt ⟨par, Y ++ Z, Termin.hop (jmp0 k)⟩ i r)
    (hn : r ∉ ((Y ++ Z).take i).filterMap aliasDst) :
    ReadAt ⟨par, Y ++ Z', Termin.hop (jmp0 k)⟩ i r ∧ r ∉ ((Y ++ Z').take i).filterMap aliasDst := by
  have hi : i < Y.length := by
    rcases Nat.lt_or_ge i Y.length with hi | hi
    · exact hi
    · exfalso
      rw [readAt_iff] at hrd
      rcases hrd with ⟨op, hop, hro⟩ | ⟨e, hro⟩
      · have hop' : (Y ++ Z)[i]? = some op := hop
        rw [List.getElem?_append_right hi] at hop'
        rw [hZ op (List.mem_of_getElem? hop')] at hro; cases hro
      · have hro' : r ∈ finRegs (Termin.hop (jmp0 k)) := hro
        simp [finRegs, Formalization.SkaModel.Opt.jmpRegs, jmp0] at hro'
  constructor
  · rw [readAt_iff] at hrd ⊢
    rcases hrd with ⟨op, hop, hro⟩ | ⟨e, _⟩
    · refine Or.inl ⟨op, ?_, hro⟩
      have hop' : (Y ++ Z)[i]? = some op := hop
      show (Y ++ Z')[i]? = some op
      rw [List.getElem?_append_left hi] at hop' ⊢
      exact hop'
    · have e' : i = (Y ++ Z).length := e
      rw [List.length_append] at e'; omega
  · intro hin
    apply hn
    obtain ⟨j, op, hji, hop, hd⟩ := mem_dst_take.1 hin
    have hj : j < Y.length := by omega
    rw [List.getElem?_append_left hj] at hop
    exact mem_dst_take.2 ⟨j, op, hji, by rw [List.getElem?_append_left hj]; exact hop, hd⟩

/-- A block that reaches another is that block, or reaches a block that jumps to it. -/
theorem gFrom_lastV {G : BG} {x z : Nat} (hg : GFrom G x z) :
    x = z ∨ ∃ y b j, GFrom G x y ∧ G y = some b ∧ j ∈ getJmps b.fin ∧ j.there = z := by
  induction hg with
  | refl x => exact Or.inl rfl
  | @step x z b j hb hj hg' ih =>
    right
    rcases ih with e | ⟨y, b', j', h1, h2, h3, h4⟩
    · exact ⟨x, b, j, GFrom.refl x, hb, hj, e⟩
    · exact ⟨y, b', j', GFrom.step hb hj h1, h2, h3, h4⟩

theorem MvG.blkB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x : Nat} {b' : Blob}
    (hb : G' x = some b') : ∃ b, G x = some b ∧ b.fin = b'.fin := by
  obtain ⟨par, Y, Z, Z', g1, g2, _⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, _⟩ := M.bd
  by_cases hx : x = h
  · rw [hx] at hb ⊢; rw [g2] at hb; cases hb; exact ⟨_, g1, rfl⟩
  · by_cases hk : x = k
    · rw [hk] at hb ⊢; rw [g4] at hb; cases hb; exact ⟨_, g3, rfl⟩
    · exact ⟨b', by rw [← M.same x hx hk]; exact hb, rfl⟩

theorem MvG.blkF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x : Nat} {b : Blob}
    (hb : G x = some b) : ∃ b', G' x = some b' ∧ b'.fin = b.fin := by
  obtain ⟨par, Y, Z, Z', g1, g2, _⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, _⟩ := M.bd
  by_cases hx : x = h
  · rw [hx] at hb ⊢; rw [g1] at hb; cases hb; exact ⟨_, g2, rfl⟩
  · by_cases hk : x = k
    · rw [hk] at hb ⊢; rw [g3] at hb; cases hb; exact ⟨_, g4, rfl⟩
    · exact ⟨b, by rw [M.same x hx hk]; exact hb, rfl⟩

/-- Reach is the same in both graphs. -/
theorem MvG.reachB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x z : Nat}
    (hg : GFrom G' x z) : GFrom G x z :=
  gFrom_congr (fun y b' hb' => by
    obtain ⟨b, h1, h2⟩ := M.blkB hb'
    exact ⟨b, h1, fun j hj => ⟨j, by rw [h2]; exact hj, rfl⟩⟩) hg

theorem MvG.reachF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x z : Nat}
    (hg : GFrom G x z) : GFrom G' x z :=
  gFrom_congr (fun y b hb => by
    obtain ⟨b', h1, h2⟩ := M.blkF hb
    exact ⟨b', h1, fun j hj => ⟨j, by rw [h2]; exact hj, rfl⟩⟩) hg

/-- The head reaches the block of the bond. -/
theorem MvG.hopK {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) : GFrom G h k := by
  obtain ⟨par, Y, Z, Z', g1, _⟩ := M.hd
  exact GFrom.step g1 (j := jmp0 k) (by simp [getJmps]) (GFrom.refl k)

/-- A register filled in front of `k` is not live at `k`. -/
theorem MvG.noLiveK {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {r : Nat} (hr : R r) :
    ¬ Live G' k r := by
  obtain ⟨par, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  intro hl
  have hd : r ∈ W.filterMap aliasDst := (hWR r).2 hr
  rcases Live.inv hl g4 with ⟨i, hrd, hp, hn⟩ | ⟨j, hj, _, hn⟩
  · exact hn (read_fills hW hrd hd)
  · apply hn
    show r ∈ par ++ (W ++ B).filterMap aliasDst
    rw [List.filterMap_append]
    exact List.mem_append_right _ (List.mem_append_left _ hd)

set_option maxHeartbeats 800000 in
/-- **What is live with the fills in front of `k` is live with them at the end of `h`.** -/
theorem MvG.liveB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hl : Live G' x r) : Live G x r := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  induction hl with
  | @read x b' i r hb hrd hp hn =>
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g2] at hb; cases hb
      obtain ⟨a1, a2⟩ := read_headV (Z' := Z) hZ' hrd hn
      exact Live.read g1 a1 hp a2
    · by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g4] at hb; cases hb
        rcases readAt_pref hrd with ⟨op, hop, hro⟩ | ⟨hle, hall⟩
        · rw [hW op (List.mem_of_getElem? hop)] at hro; cases hro
        · have h0 : ReadAt ⟨par2, B, fin⟩ (i - W.length) r := hall []
          refine Live.read g3 h0 hp ?_
          intro hin
          apply hn
          obtain ⟨j, op, hji, hop, hd⟩ := mem_dst_take.1 hin
          exact mem_dst_take.2 ⟨j + W.length, op, by omega,
            by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hop, hd⟩
      · rw [M.same x hx hk] at hb
        exact Live.read hb hrd hp hn
  | @edge x b' j r hb hj hl' hn ih =>
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g2] at hb; cases hb
      refine Live.edge g1 hj ih ?_
      intro hin
      have hin' : r ∈ par ++ (Y ++ Z).filterMap aliasDst := hin
      rw [List.filterMap_append] at hin'
      have hn' : r ∉ par ++ (Y.filterMap aliasDst ++ Z'.filterMap aliasDst) := by
        intro h0; apply hn
        show r ∈ par ++ (Y ++ Z').filterMap aliasDst
        rw [List.filterMap_append]; exact h0
      rcases List.mem_append.1 hin' with h1 | h1
      · exact hn' (List.mem_append_left _ h1)
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact hn' (List.mem_append_right _ (List.mem_append_left _ h2))
        · rcases (hZR r).1 h2 with h3 | h3
          · exact hn' (List.mem_append_right _ (List.mem_append_right _ h3))
          · have ej : j = jmp0 k := by simpa [getJmps] using hj
            rw [ej] at hl'
            exact M.noLiveK h3 hl'
    · by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g4] at hb; cases hb
        refine Live.edge g3 hj ih ?_
        intro hin
        apply hn
        have hin' : r ∈ par2 ++ B.filterMap aliasDst := hin
        show r ∈ par2 ++ (W ++ B).filterMap aliasDst
        rw [List.filterMap_append]
        rcases List.mem_append.1 hin' with h1 | h1
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h1)
      · rw [M.same x hx hk] at hb
        exact Live.edge hb hj ih hn

set_option maxHeartbeats 800000 in
/-- **What is live with the fills at the end of `h` is live with them in front of `k`**, at every block but
`k`, and at `k` for a register that is not filled. -/
theorem MvG.liveF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hl : Live G x r) : (x = k → ¬ R r) → Live G' x r := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  induction hl with
  | @read x b i r hb hrd hp hn =>
    intro hxk
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g1] at hb; cases hb
      obtain ⟨a1, a2⟩ := read_headV (Z' := Z') hZ hrd hn
      exact Live.read g2 a1 hp a2
    · by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g3] at hb; cases hb
        have hrd0 : ReadAt ⟨par2, [] ++ B, fin⟩ i r := hrd
        rcases readAt_pref hrd0 with ⟨op, hop, _⟩ | ⟨_, hall⟩
        · simp at hop
        · have h1 : ReadAt ⟨par2, W ++ B, fin⟩ (i + W.length) r := hall W
          refine Live.read g4 h1 hp ?_
          intro hin
          obtain ⟨j, op, hji, hop, hd⟩ := mem_dst_take.1 hin
          by_cases hjw : j < W.length
          · rw [List.getElem?_append_left hjw] at hop
            exact hxk hk ((hWR r).1 (mem_dst.2 ⟨j, op, hop, hd⟩))
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hjw)] at hop
            exact hn (mem_dst_take.2 ⟨j - W.length, op, by omega, hop, hd⟩)
      · rw [← M.same x hx hk] at hb
        exact Live.read hb hrd hp hn
  | @edge x b j r hb hj hl' hn ih =>
    intro hxk
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g1] at hb; cases hb
      have hn' : r ∉ par ++ (Y.filterMap aliasDst ++ Z.filterMap aliasDst) := by
        intro h0; apply hn
        show r ∈ par ++ (Y ++ Z).filterMap aliasDst
        rw [List.filterMap_append]; exact h0
      have hnZ : ¬ R r := fun hr =>
        hn' (List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inr hr))))
      refine Live.edge g2 hj (ih (fun _ => hnZ)) ?_
      intro hin
      have hin' : r ∈ par ++ (Y ++ Z').filterMap aliasDst := hin
      rw [List.filterMap_append] at hin'
      rcases List.mem_append.1 hin' with h1 | h1
      · exact hn' (List.mem_append_left _ h1)
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact hn' (List.mem_append_right _ (List.mem_append_left _ h2))
        · exact hn' (List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inl h2))))
    · have hjk : j.there = k → ¬ R r := fun e => absurd (M.pred x b j hb hj e) hx
      by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g3] at hb; cases hb
        refine Live.edge g4 hj (ih hjk) ?_
        intro hin
        have hin' : r ∈ par2 ++ (W ++ B).filterMap aliasDst := hin
        rw [List.filterMap_append] at hin'
        rcases List.mem_append.1 hin' with h1 | h1
        · exact hn (List.mem_append_left _ h1)
        · rcases List.mem_append.1 h1 with h2 | h2
          · exact hxk hk ((hWR r).1 h2)
          · exact hn (List.mem_append_right _ h2)
      · rw [← M.same x hx hk] at hb
        exact Live.edge hb hj (ih hjk) hn

set_option maxHeartbeats 800000 in
/-- **A definition at or below a block, with the fills in front of `k`**: it is one with the fills at the end
of `h`, or the block is `k` and the register is filled. -/
theorem MvG.defB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hd : DefB G' x r) : DefB G x r ∨ (x = k ∧ R r) := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  obtain ⟨z, bz, hg, hz, hr⟩ := hd
  have hg0 := M.reachB hg
  by_cases hzh : z = h
  · left
    rw [hzh] at hz hg0; rw [g2] at hz; cases hz
    refine ⟨h, _, hg0, g1, ?_⟩
    have hr' : r ∈ par ++ (Y ++ Z').filterMap aliasDst := hr
    show r ∈ par ++ (Y ++ Z).filterMap aliasDst
    rw [List.filterMap_append] at hr' ⊢
    rcases List.mem_append.1 hr' with h1 | h1
    · exact List.mem_append_left _ h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact List.mem_append_right _ (List.mem_append_left _ h2)
      · exact List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inl h2)))
  · by_cases hzk : z = k
    · rw [hzk] at hz hg0; rw [g4] at hz; cases hz
      have hr' : r ∈ par2 ++ (W ++ B).filterMap aliasDst := hr
      rw [List.filterMap_append] at hr'
      have old : r ∈ par2 ++ B.filterMap aliasDst → DefB G x r := fun h1 => ⟨k, _, hg0, g3, h1⟩
      rcases List.mem_append.1 hr' with h1 | h1
      · exact Or.inl (old (List.mem_append_left _ h1))
      · rcases List.mem_append.1 h1 with h2 | h2
        · have hR := (hWR r).1 h2
          rcases gFrom_lastV hg0 with e | ⟨y, b, j, y1, y2, y3, y4⟩
          · exact Or.inr ⟨e, hR⟩
          · have ey := M.pred y b j y2 y3 y4
            rw [ey] at y1
            left
            refine ⟨h, _, y1, g1, ?_⟩
            show r ∈ par ++ (Y ++ Z).filterMap aliasDst
            rw [List.filterMap_append]
            exact List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inr hR)))
        · exact Or.inl (old (List.mem_append_right _ h2))
    · left
      exact ⟨z, bz, hg0, by rw [← M.same z hzh hzk]; exact hz, hr⟩

set_option maxHeartbeats 800000 in
/-- A definition at or below a block, with the fills at the end of `h`, is one with the fills in front of `k`. -/
theorem MvG.defF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hd : DefB G x r) : DefB G' x r := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  obtain ⟨z, bz, hg, hz, hr⟩ := hd
  have hg0 := M.reachF hg
  by_cases hzh : z = h
  · rw [hzh] at hz hg0; rw [g1] at hz; cases hz
    have hr' : r ∈ par ++ (Y ++ Z).filterMap aliasDst := hr
    rw [List.filterMap_append] at hr'
    have old : r ∈ par ++ (Y.filterMap aliasDst ++ Z'.filterMap aliasDst) → DefB G' x r := fun h1 =>
      ⟨h, _, hg0, g2, by
        show r ∈ par ++ (Y ++ Z').filterMap aliasDst
        rw [List.filterMap_append]; exact h1⟩
    rcases List.mem_append.1 hr' with h1 | h1
    · exact old (List.mem_append_left _ h1)
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact old (List.mem_append_right _ (List.mem_append_left _ h2))
      · rcases (hZR r).1 h2 with h3 | h3
        · exact old (List.mem_append_right _ (List.mem_append_right _ h3))
        · refine ⟨k, _, hg0.trans (M.reachF M.hopK), g4, ?_⟩
          show r ∈ par2 ++ (W ++ B).filterMap aliasDst
          rw [List.filterMap_append]
          exact List.mem_append_right _ (List.mem_append_left _ ((hWR r).2 h3))
  · by_cases hzk : z = k
    · rw [hzk] at hz hg0; rw [g3] at hz; cases hz
      refine ⟨k, _, hg0, g4, ?_⟩
      have hr' : r ∈ par2 ++ B.filterMap aliasDst := hr
      show r ∈ par2 ++ (W ++ B).filterMap aliasDst
      rw [List.filterMap_append]
      rcases List.mem_append.1 hr' with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h1)
    · exact ⟨z, bz, hg0, by rw [M.same z hzh hzk]; exact hz, hr⟩

/-- **(ARG-ND) with the fills in front of `k`**, from (ARG-ND) with them at the end of `h`: the only jump to `k`
is the hop of `h`, which passes nothing. -/
theorem MvG.argF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) (hND : ArgND G) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨b, hb, hf⟩ := M.blkB hb'
  rw [← hf] at hj
  rcases M.defB hd with h1 | ⟨h1, _⟩
  · exact hND y b j hb hj r hr h1
  · have ey := M.pred y b j hb hj h1
    obtain ⟨par, Y, Z, Z', g1, _⟩ := M.hd
    rw [ey] at hb; rw [g1] at hb; cases hb
    have ej : j = jmp0 k := by simpa [getJmps] using hj
    rw [ej] at hr
    simp [jmp0] at hr

theorem MvG.argB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) (hND : ArgND G') :
    ArgND G := by
  intro y b j hb hj r hr hd
  obtain ⟨b', hb', hf⟩ := M.blkF hb
  exact hND y b' j hb' (by rw [hf]; exact hj) r hr (M.defF hd)

/-- (ARG-NS) is the same in both graphs. -/
theorem MvG.nsF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {t : Nat} {X : List Nat}
    (hNS : ArgNS G t X) : ArgNS G' t X := by
  intro y b' j hb' hj r hr hg
  obtain ⟨b, hb, hf⟩ := M.blkB hb'
  exact hNS y b j hb (by rw [hf]; exact hj) r hr (M.reachB hg)

theorem MvG.nsB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {t : Nat} {X : List Nat}
    (hNS : ArgNS G' t X) : ArgNS G t X := by
  intro y b j hb hj r hr hg
  obtain ⟨b', hb', hf⟩ := M.blkF hb
  exact hNS y b' j hb' (by rw [hf]; exact hj) r hr (M.reachF hg)

/-- **(SRC-ND) with the fills in front of `k`**, from (SRC-ND) with them at the end of `h`, when no record of
the call at `k` has a filled register as its source. -/
theorem MvG.srcF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {s : GenSf TM}
    (h0 : SrcNDv G s)
    (hR : ∀ c, HoonMap.get s.soft k = some c → ∀ q ∈ c.req, ¬ R (unproxy s.g.cond q.1)) : SrcNDv G' s := by
  intro o c hc q hq hd
  rcases M.defB hd with h1 | ⟨h1, h2⟩
  · exact h0 o c hc q hq h1
  · rw [h1] at hc; exact hR c hc q hq h2

theorem MvG.srcB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {s : GenSf TM}
    (h0 : SrcNDv G' s) : SrcNDv G s := fun o c hc q hq hd => h0 o c hc q hq (M.defF hd)

/-! ## 6. The turn of an entry at a soft label -/

theorem entOwnL_appV (A B : List (LazyEnt LS)) (s : GenSf TM) (x : Nat) :
    entOwnL (A ++ B) s x = entOwnL A s x ++ entOwnL B s x := by
  show ((A ++ B).filter fun e => softHome s e.o == Option.none && e.o == x).flatMap
      (fun e => flattenNeed e.sure.ned) =
    (A.filter fun e => softHome s e.o == Option.none && e.o == x).flatMap (fun e => flattenNeed e.sure.ned) ++
      (B.filter fun e => softHome s e.o == Option.none && e.o == x).flatMap (fun e => flattenNeed e.sure.ned)
  rw [List.filter_append, List.flatMap_append]

theorem entSoftL_appV (A B : List (LazyEnt LS)) (s : GenSf TM) (x : Nat) :
    entSoftL (A ++ B) s x = entSoftL A s x ++ entSoftL B s x := by
  show ((A ++ B).filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) =
    (A.filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) ++
      (B.filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned)
  rw [List.filter_append, List.flatMap_append]

theorem entOwnL_congrV {F : List (LazyEnt LS)} {s s' : GenSf TM}
    (hF : ∀ f ∈ F, softHome s' f.o = softHome s f.o) (x : Nat) : entOwnL F s' x = entOwnL F s x := by
  show (F.filter fun e => softHome s' e.o == Option.none && e.o == x).flatMap
      (fun e => flattenNeed e.sure.ned) =
    (F.filter fun e => softHome s e.o == Option.none && e.o == x).flatMap (fun e => flattenNeed e.sure.ned)
  rw [List.filter_congr (fun f hf => by rw [hF f hf])]

theorem entSoftL_congrV {F : List (LazyEnt LS)} {s s' : GenSf TM}
    (hF : ∀ f ∈ F, softHome s' f.o = softHome s f.o) (x : Nat) : entSoftL F s' x = entSoftL F s x := by
  show (F.filter fun e => softHome s' e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) =
    (F.filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned)
  rw [List.filter_congr (fun f hf => by rw [hF f hf])]

theorem fillOps_appV (a b : List Nat) : fillOps (a ++ b) = fillOps a ++ fillOps b := by
  unfold fillOps; rw [List.map_append]

theorem softHome_ofV {s : GenSf TM} {l : Nat} {p : SoftPart} {c : SoftCall}
    (hp : HoonMap.get s.sofp l = some p) (hc : HoonMap.get s.soft p.o = some c) :
    softHome s l = some c.head := by
  unfold softHome
  rw [hp]
  show (HoonMap.get s.soft p.o).map (·.head) = some c.head
  rw [hc]; rfl

theorem softHome_noneV {s : GenSf TM} {l : Nat} (h : HoonMap.get s.sofp l = none) : softHome s l = none := by
  unfold softHome
  rw [h]; rfl

set_option maxHeartbeats 1600000 in
/-- **The view of entries at soft labels of one call against the view of the same entries read as entries at
the block of its bond**: the entries `Q` are at soft labels of a call whose head block is `h` (in `s`) and are
moved to the block `k` (in `s'`); the two states have the same blocks, proxies and soft calls, and the riders
`F` have the same homes in both.  `h` is a hop to `k`, and the only block that jumps to `k`. -/
theorem MvG.ofView {s s' : GenSf TM} {Q F : List (LazyEnt LS)} {h k : Nat}
    (hb : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hF : ∀ f ∈ F, softHome s' f.o = softHome s f.o)
    (hQ : ∀ q ∈ Q, softHome s q.o = some h) (hk : softHome s' k = none)
    (hne : h ≠ k) (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hhd : ∃ b, HoonMap.get s.g.blocks h = some b ∧ b.fin = Termin.hop (jmp0 k))
    (hbk : ∃ b, HoonMap.get s.g.blocks k = some b)
    (hpred : ∀ x b, HoonMap.get s.g.blocks x = some b → k ∈ finTargets b.fin → x = h) :
    MvG (viewE (Q ++ F) s) (viewE (Q.map (fun q => ({ q with o := k } : LazyEnt LS)) ++ F) s') h k
      (fun r => ∃ q ∈ Q, r ∈ flattenNeed q.sure.ned) := by
  classical
  have oQ : ∀ x, entOwnL Q s x = [] := fun x => List.eq_nil_iff_forall_not_mem.2 (fun a ha => by
    obtain ⟨e, he, h1, _⟩ := mem_entOwnL.1 ha
    rw [hQ e he] at h1; cases h1)
  have sQ : ∀ x, x ≠ h → entSoftL Q s x = [] := fun x hx => List.eq_nil_iff_forall_not_mem.2 (fun a ha => by
    obtain ⟨e, he, h1, _⟩ := mem_entSoftL.1 ha
    rw [hQ e he] at h1
    exact hx (Option.some.inj h1).symm)
  have oQ' : ∀ x, x ≠ k → entOwnL (Q.map (fun q => ({ q with o := k } : LazyEnt LS))) s' x = [] :=
    fun x hx => List.eq_nil_iff_forall_not_mem.2 (fun a ha => by
      obtain ⟨e, he, _, h2, _⟩ := mem_entOwnL.1 ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 he
      exact hx h2.symm)
  have sQ' : ∀ x, entSoftL (Q.map (fun q => ({ q with o := k } : LazyEnt LS))) s' x = [] :=
    fun x => List.eq_nil_iff_forall_not_mem.2 (fun a ha => by
      obtain ⟨e, he, h1, _⟩ := mem_entSoftL.1 ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 he
      have h1' : softHome s' k = some x := h1
      rw [hk] at h1'; cases h1')
  have vG : ∀ x, x ≠ 0 → viewE (Q ++ F) s x = (HoonMap.get s.g.blocks x).map fun b =>
      (⟨b.par.map (unproxy s.g.cond),
        fillOps (entOwnL F s x) ++ (b.body ++ reqOps s.soft x).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL Q s x ++ entSoftL F s x), renFin (unproxy s.g.cond) b.fin⟩ : Blob) :=
    fun x hx => by
      rw [viewE_ne _ _ hx, entOwnL_appV, entSoftL_appV, oQ x, List.nil_append]
  have vG' : ∀ x, x ≠ 0 → viewE (Q.map (fun q => ({ q with o := k } : LazyEnt LS)) ++ F) s' x =
      (HoonMap.get s.g.blocks x).map fun b =>
      (⟨b.par.map (unproxy s.g.cond),
        fillOps (entOwnL (Q.map (fun q => ({ q with o := k } : LazyEnt LS))) s' x ++ entOwnL F s x) ++
          (b.body ++ reqOps s.soft x).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL F s x), renFin (unproxy s.g.cond) b.fin⟩ : Blob) :=
    fun x hx => by
      rw [viewE_ne _ _ hx, entOwnL_appV, entSoftL_appV, sQ' x, List.nil_append, hb, hc, hso,
        entOwnL_congrV hF, entSoftL_congrV hF]
  refine ⟨hne, fun x hxh hxk => ?_, ?_, ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, viewE_zero, viewE_zero]
    · rw [vG x hx, vG' x hx, sQ x hxh, oQ' x hxk]; rfl
  · obtain ⟨b, hb0, hfin⟩ := hhd
    refine ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwnL F s h) ++ (b.body ++ reqOps s.soft h).map (renPole (unproxy s.g.cond)),
      fillOps (entSoftL Q s h ++ entSoftL F s h), fillOps (entSoftL F s h), ?_, ?_,
      fun op h => fillOps_reads h, fun op h => fillOps_reads h, fun r => ?_⟩
    · rw [vG h hh0, hb0]
      simp only [Option.map_some]
      rw [hfin]; rfl
    · rw [vG' h hh0, hb0, oQ' h hne]
      simp only [Option.map_some]
      rw [hfin]; rfl
    · rw [fillOps_dst, fillOps_dst, List.mem_append]
      constructor
      · rintro (h1 | h1)
        · obtain ⟨e, he, _, hx⟩ := mem_entSoftL.1 h1
          exact Or.inr ⟨e, he, hx⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨q, hq, hx⟩)
        · exact Or.inr h1
        · exact Or.inl (mem_entSoftL.2 ⟨q, hq, hQ q hq, hx⟩)
  · obtain ⟨b, hb0⟩ := hbk
    refine ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwnL (Q.map (fun q => ({ q with o := k } : LazyEnt LS))) s' k),
      fillOps (entOwnL F s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoftL F s k),
      renFin (unproxy s.g.cond) b.fin, ?_, ?_, fun op h => fillOps_reads h, fun r => ?_⟩
    · rw [vG k hk0, hb0, sQ k (Ne.symm hne)]; rfl
    · rw [vG' k hk0, hb0, fillOps_appV]
      simp only [Option.map_some, List.append_assoc]
    · rw [fillOps_dst]
      constructor
      · intro h1
        obtain ⟨e, he, _, _, hx⟩ := mem_entOwnL.1 h1
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        exact ⟨q, hq, hx⟩
      · rintro ⟨q, hq, hx⟩
        exact mem_entOwnL.2 ⟨_, List.mem_map_of_mem hq, hk, rfl, hx⟩
  · intro x b j hbx hj hjk
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, viewE_zero] at hbx; cases hbx
    rw [vG x hx0] at hbx
    cases hraw : HoonMap.get s.g.blocks x with
    | none => rw [hraw] at hbx; cases hbx
    | some b0 =>
      rw [hraw] at hbx
      have eb := Option.some.inj hbx
      subst eb
      have hj' : j ∈ getJmps (renFin (unproxy s.g.cond) b0.fin) := hj
      rw [getJmps_ren] at hj'
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
      have e0 : j0.there = k := hjk
      exact hpred x b0 hraw (by rw [← e0]; exact getJmps_tgtV hj0)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.VwG.idV
#print axioms Formalization.SkaModel.Total.Turn.ofOps
#print axioms Formalization.SkaModel.Total.OpsV.frontEnt
#print axioms Formalization.SkaModel.Total.MvG.liveB
#print axioms Formalization.SkaModel.Total.MvG.liveF
#print axioms Formalization.SkaModel.Total.MvG.defB
#print axioms Formalization.SkaModel.Total.MvG.defF
#print axioms Formalization.SkaModel.Total.MvG.argF
#print axioms Formalization.SkaModel.Total.MvG.argB
#print axioms Formalization.SkaModel.Total.MvG.nsF
#print axioms Formalization.SkaModel.Total.MvG.nsB
#print axioms Formalization.SkaModel.Total.MvG.srcF
#print axioms Formalization.SkaModel.Total.MvG.srcB
#print axioms Formalization.SkaModel.Total.MvG.ofView
