import lemmas.RunS.RunSoftEmitCons

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (SOFT-EMIT): the loop of `+soft-emit` over the recorded requests (track RN1, Fable 5.2, 2026-12-17)

`softCutsM` (Hoon line 5449) cuts the recorded requests of one call in order, each by `+soft-cut` (`softCutM`,
whose law is `soft_cut` of `RunSoftEmitCut.lean`), and threads the tables `got` and `chk`.

* `condOrg`: the register that the loop reads the source through (`cond.gen`, one step).
* `hardCuts`: the cuts of the requests in order (`hardCut` of each, the registers and the parts appended); `none`
  where one of them is `none`.
* `soft_cuts`: for requests whose needs name registers below `B` that are no proxies, the ops of the loop, read
  through `u`, run on a store in which the source of each request holds its noun, in which no source is a
  register of the need of a request (`eSrc` of the harness), and of which the tables are true, crash exactly
  when `hardCuts` is `none`, and else leave a store that holds the parts (`CutsPost`: below the old `re-gen` it
  is `fillOwn` of the registers; every part handed on is in its register, which is a source or at or above `B`).

That no register is twice in the needs of the requests (`eReqNodup`) is NOT a premise: `fillOwn` of a register
named twice keeps the later noun, as the ops do. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- `fillOwn` leaves a register that it does not name. -/
theorem fillOwn_get_notin : ∀ (own : List (Nat × Noun)) (m : Regs) (y : Nat), (∀ a ∈ own, a.1 ≠ y) →
    HoonMap.get (fillOwn own m) y = HoonMap.get m y
  | [], _, _, _ => rfl
  | a :: own, m, y, h => by
    show HoonMap.get (fillOwn own (HoonMap.put m a.1 (some a.2))) y = HoonMap.get m y
    rw [fillOwn_get_notin own _ y (fun b hb => h b (List.mem_cons_of_mem _ hb)), HoonMap.get_put,
      if_neg (fun e => h a (List.mem_cons.2 (Or.inl rfl)) e.symm)]

/-- The register that the loop of `+soft-emit` reads a source through: one step of `cond.gen` (Hoon line 5458). -/
def condOrg (cond : TM (Nat × List Nat)) (src : Nat) : Nat :=
  match HoonMap.get cond src with
  | Option.none => src
  | some e => e.1

/-- **The cuts of the recorded requests of a call, in order**: the noun of the request with the source `src` is
`V (og src)`. -/
def hardCuts (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    List (Nat × Need × Nat × Nat) → Option HCut
  | [] => some ⟨[], []⟩
  | q :: rest => (hardCut sur k q.2.1 (V (og q.1)) q.2.2.1 q.2.2.2).bind fun X =>
      (hardCuts sur k og V rest).map fun Y => (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut)

/-- A part handed on by the loop: the register (through `u`) holds the noun of the part, and it is the source of
a request or at or above `B`. -/
def TopsOK (u : Nat → Nat) (B : Nat) (reqs : List (Nat × Need × Nat × Nat)) (m' : Regs)
    (t : Nat × Nat × Need) (c : Nat × Noun × Need) : Prop :=
  t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (u t.2.1) m' = some c.2.1 ∧ ((∃ q ∈ reqs, t.2.1 = q.1) ∨ B ≤ t.2.1)

/-- What the ops of the loop leave, where the cuts are `c`: below `lo` (`re-gen` before) the store is `fillOwn
c.own` of the store before; a register that received a noun is a register of the need of a request; the parts
handed on are in their registers. -/
structure CutsPost (u : Nat → Nat) (B lo : Nat) (reqs : List (Nat × Need × Nat × Nat)) (m m' : Regs) (c : HCut)
    (tops : List (Nat × Nat × Need)) : Prop where
  frame : ∀ y, y < lo → HoonMap.get m' y = HoonMap.get (fillOwn c.own m) y
  own : ∀ a ∈ c.own, ∃ q ∈ reqs, a.1 ∈ flattenNeed q.2.1
  tops : All2 (TopsOK u B reqs m') tops c.tops

/-- One turn of the loop: the request fits, is cut with its source read through `cond.gen`, and the loop goes
on with the tables of the cut. -/
theorem softCutsM_cons {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {src : Nat} {ned : Need}
    {node pre : Nat} {rest : List (Nat × Need × Nat × Nat)} {got : SoftGot} {chk : SoftChk}
    {acc : List Pole × List (Nat × Nat × Need)} {g : Gen TM}
    {r : (List Pole × List (Nat × Nat × Need)) × Gen TM}
    (h : softCutsM axs sur k ((src, ned, node, pre) :: rest) got chk acc g = some r) :
    ∃ o t got1 chk1 g1,
      softCutM sur k (condOrg g.cond src) src ned 1 node pre got chk g = some ((o, t, got1, chk1), g1) ∧
      softCutsM axs sur k rest got1 chk1 (acc.1 ++ o, acc.2 ++ t) g1 = some r := by
  unfold softCutsM at h
  cases hf : softFits axs node pre ned 1 with
  | none => rw [hf] at h; simp [crashM] at h
  | some b =>
    cases b with
    | false => rw [hf] at h; simp [crashM] at h
    | true =>
      rw [hf] at h
      obtain ⟨g0, g0', e0, h⟩ := bindC_some h
      have e0' : (some (g, g) : Option (Gen TM × Gen TM)) = some (g0, g0') := e0
      cases e0'
      obtain ⟨⟨o, t, got1, chk1⟩, g1, e1, h⟩ := bindC_some h
      exact ⟨o, t, got1, chk1, g1, e1, h⟩

set_option maxHeartbeats 1600000 in
/-- **The law of the loop of `+soft-emit` over the requests** (`softCutsM`, Hoon line 5449), from `soft_cut`. -/
theorem soft_cuts (u : Nat → Nat) (B : Nat) (hu : ∀ y, B ≤ y → u y = y) (axs : List (Nat × Nat)) (sur : NeedOrd)
    (k : Sock) (V : Nat → Noun) : ∀ (reqs : List (Nat × Need × Nat × Nat)),
    (∀ q ∈ reqs, ∀ r ∈ flattenNeed q.2.1, r < B ∧ u r = r) →
    ∀ (got : SoftGot) (chk : SoftChk) (acc : List Pole × List (Nat × Nat × Need)) (g g' : Gen TM)
      (ops : List Pole) (tops : List (Nat × Nat × Need)),
    softCutsM axs sur k reqs got chk acc g = some ((ops, tops), g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∃ ops' tops', ops = acc.1 ++ ops' ∧ tops = acc.2 ++ tops' ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (rest : List Pole),
      B ≤ g.re → (∀ q ∈ reqs, u q.1 < g.re) →
      (∀ q ∈ reqs, ∀ q' ∈ reqs, u q.1 ∉ flattenNeed q'.2.1) →
      (∀ q ∈ reqs, q.2.1 ≠ Need.none → read (u q.1) m = some (V (condOrg g.cond q.1))) →
      (∀ org, GotOK B org (V org) 1 got m g.re) → (∀ org, ChkOK org (V org) chk) →
      CutRes O scry st tr m (ops'.map (renPole u) ++ rest) rest
        (fun c m' => CutsPost u B g.re reqs m m' c tops') (hardCuts sur k (condOrg g.cond) V reqs)
  | [], _, got, chk, acc, g, g', ops, tops, hk => by
    have hk' : (some (acc, g) : Option ((List Pole × List (Nat × Nat × Need)) × Gen TM)) =
        some ((ops, tops), g') := hk
    cases hk'
    refine ⟨rfl, Nat.le_refl _, [], [], (List.append_nil _).symm, (List.append_nil _).symm, ?_⟩
    intro σ O scry st tr m rest _ _ _ _ _ _
    show CutRes O scry st tr m _ rest _ (some ⟨[], []⟩)
    exact CutRes.ok_iff.2 ⟨m, rfl, ⟨fun _ _ => rfl, fun a ha => (by cases ha), All2.nil⟩⟩
  | (src, ned, node, pre) :: rq, hN, got, chk, acc, g, g', ops, tops, hk => by
    obtain ⟨o, t, got1, chk1, g1, hc, hr⟩ := softCutsM_cons hk
    have hq : (src, ned, node, pre) ∈ (src, ned, node, pre) :: rq := List.mem_cons.2 (Or.inl rfl)
    have hNq : ∀ r ∈ flattenNeed ned, r < B ∧ u r = r := hN _ hq
    obtain ⟨e2, l2, ops2, tops2, eo, et, sem2⟩ := soft_cuts u B hu axs sur k V rq
      (fun q' hq' => hN q' (List.mem_cons_of_mem _ hq')) got1 chk1 _ g1 g' ops tops hr
    obtain ⟨e1, l1, sem1⟩ := soft_cut u B hu sur k (condOrg g.cond src) (V (condOrg g.cond src)) ned hNq
      src 1 node pre got chk g g1 o t got1 chk1 hc
    have ec : g1.cond = g.cond := by rw [e1]
    refine ⟨gen_re_trans e1 e2, Nat.le_trans l1 l2, o ++ ops2, t ++ tops2, eo.trans (List.append_assoc _ _ _),
      et.trans (List.append_assoc _ _ _), ?_⟩
    intro σ O scry st tr m rest hB hsrc hns hrd hgot hchk
    have R1 := sem1 O scry st tr m (V (condOrg g.cond src)) (ops2.map (renPole u) ++ rest) hB (Nat.le_refl 1)
      (hsrc _ hq) (hns _ hq _ hq) (hrd _ hq) (slot?_one _) (hgot _) (hchk _)
    rw [List.map_append, List.append_assoc]
    show CutRes O scry st tr m _ rest _ ((hardCut sur k ned (V (condOrg g.cond src)) node pre).bind fun X =>
      (hardCuts sur k (condOrg g.cond) V rq).map fun Y => (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut))
    cases hX : hardCut sur k ned (V (condOrg g.cond src)) node pre with
    | none =>
      rw [hX] at R1
      exact CutRes.none_congr R1
    | some X =>
      rw [hX] at R1
      obtain ⟨m1, er1, P1⟩ := CutRes.ok_iff.1 R1
      have P1' : CutPost u (condOrg g.cond src) (V (condOrg g.cond src)) 1 got chk g.re g1.re src m m1 X ned t
        got1 chk1 := P1
      have keep1 : ∀ z, z < g.re → (∀ a ∈ X.own, a.1 ≠ z) → HoonMap.get m1 z = HoonMap.get m z :=
        fun z hz hne => by rw [P1'.frame z hz, fillOwn_get_notin _ _ _ hne]
      have ownB : ∀ a ∈ X.own, a.1 < B := fun a ha => (hNq a.1 (P1'.own a ha)).1
      have keepB : ∀ z, B ≤ z → z < g.re → HoonMap.get m1 z = HoonMap.get m z := fun z hz1 hz2 =>
        keep1 z hz2 (fun a ha e => by have := ownB a ha; omega)
      have hgot1 : ∀ org', GotOK B org' (V org') 1 got1 m1 g1.re := by
        intro org' y r hU hl
        have old : got.lookup (org', y) = some r →
            B ≤ r ∧ r < g1.re ∧ ∃ p, slot? y (V org') = some p ∧ read r m1 = some p := by
          intro hl0
          obtain ⟨b1, b2, p, sp, rp⟩ := hgot org' y r hU hl0
          exact ⟨b1, Nat.lt_of_lt_of_le b2 l1, p, sp, by rw [read_congr (keepB r b1 b2)]; exact rp⟩
        by_cases ho : org' = condOrg g.cond src
        · subst ho
          rcases P1'.gotN y r hl with h0 | ⟨_, c1, c2, p, sp, rp⟩
          · exact old h0
          · exact ⟨Nat.le_trans hB c1, c2, p, sp, rp⟩
        · rw [P1'.gotO org' y ho] at hl
          exact old hl
      have hchk1 : ∀ org', ChkOK org' (V org') chk1 := by
        intro org' y hy
        rcases P1'.chkN org' y hy with h0 | ⟨rfl, hc0⟩
        · exact hchk org' y h0
        · exact hc0
      have R2 := sem2 O scry st tr m1 rest (Nat.le_trans hB l1)
        (fun q' hq' => Nat.lt_of_lt_of_le (hsrc q' (List.mem_cons_of_mem _ hq')) l1)
        (fun q' hq' q'' hq'' => hns q' (List.mem_cons_of_mem _ hq') q'' (List.mem_cons_of_mem _ hq''))
        (fun q' hq' hne => by
          rw [ec, read_congr (keep1 _ (hsrc q' (List.mem_cons_of_mem _ hq')) (fun a ha e =>
            hns q' (List.mem_cons_of_mem _ hq') _ hq (by
              show u q'.1 ∈ flattenNeed ned
              rw [← e]; exact P1'.own a ha)))]
          exact hrd q' (List.mem_cons_of_mem _ hq') hne)
        hgot1 hchk1
      rw [ec] at R2
      cases hY : hardCuts sur k (condOrg g.cond) V rq with
      | none =>
        rw [hY] at R2
        obtain ⟨mc, e⟩ := CutRes.crash_iff.1 R2
        show CutRes O scry st tr m _ rest _ none
        exact CutRes.crash_iff.2 ⟨mc, er1.trans e⟩
      | some Y =>
        rw [hY] at R2
        obtain ⟨m2, er2, P2⟩ := CutRes.ok_iff.1 R2
        have P2' : CutsPost u B g1.re rq m1 m2 Y tops2 := P2
        show CutRes O scry st tr m _ rest _ (some ⟨X.own ++ Y.own, X.tops ++ Y.tops⟩)
        refine CutRes.ok_iff.2 ⟨m2, er1.trans er2, ⟨fun y hy => ?_, fun a ha => ?_, ?_⟩⟩
        · show HoonMap.get m2 y = HoonMap.get (fillOwn (X.own ++ Y.own) m) y
          rw [P2'.frame y (Nat.lt_of_lt_of_le hy l1), fillOwn_append]
          exact fillOwn_get_congr Y.own _ _ y (P1'.frame y hy)
        · rcases List.mem_append.1 ha with h1 | h2
          · exact ⟨_, hq, P1'.own a h1⟩
          · obtain ⟨q', hq', hm⟩ := P2'.own a h2
            exact ⟨q', List.mem_cons_of_mem _ hq', hm⟩
        · have keep2 : ∀ z, z < g1.re → (∀ a ∈ Y.own, a.1 ≠ z) → HoonMap.get m2 z = HoonMap.get m1 z :=
            fun z hz hne => by rw [P2'.frame z hz, fillOwn_get_notin _ _ _ hne]
          have ownB2 : ∀ a ∈ Y.own, a.1 < B := fun a ha => by
            obtain ⟨q', hq', hm⟩ := P2'.own a ha
            exact (hN q' (List.mem_cons_of_mem _ hq') a.1 hm).1
          have hsrcY : ∀ a ∈ Y.own, a.1 ≠ u src := fun a ha e => by
            obtain ⟨q', hq', hm⟩ := P2'.own a ha
            exact hns _ hq q' (List.mem_cons_of_mem _ hq') (by
              show u src ∈ flattenNeed q'.2.1
              rw [← e]; exact hm)
          have keepB2 : ∀ z, B ≤ z → z < g1.re → HoonMap.get m2 z = HoonMap.get m1 z := fun z hz1 hz2 =>
            keep2 z hz2 (fun a ha e => by have := ownB2 a ha; omega)
          show All2 (TopsOK u B ((src, ned, node, pre) :: rq) m2) (t ++ tops2) (X.tops ++ Y.tops)
          refine All2.append (All2.imp (fun a b hab => ?_) P1'.tops) (All2.imp (fun a b hab => ?_) P2'.tops)
          · obtain ⟨t1, t2, t3, t4⟩ := hab
            unfold TopsOK
            rcases t4 with e | ⟨c1, c2⟩ | ⟨y, hU, hl⟩
            · refine ⟨t1, t2, ?_, Or.inl ⟨_, hq, e⟩⟩
              rw [e] at t3 ⊢
              rw [read_congr (keep2 (u src) (Nat.lt_of_lt_of_le (hsrc _ hq) l1) hsrcY)]
              exact t3
            · have hb : B ≤ a.2.1 := Nat.le_trans hB c1
              refine ⟨t1, t2, ?_, Or.inr hb⟩
              rw [hu _ hb] at t3 ⊢
              rw [read_congr (keepB2 _ hb c2)]
              exact t3
            · obtain ⟨b1, b2, _⟩ := hgot _ y a.2.1 hU hl
              refine ⟨t1, t2, ?_, Or.inr b1⟩
              rw [hu _ b1] at t3 ⊢
              rw [read_congr (keepB2 _ b1 (Nat.lt_of_lt_of_le b2 l1))]
              exact t3
          · obtain ⟨t1, t2, t3, t4⟩ := hab
            refine ⟨t1, t2, t3, ?_⟩
            rcases t4 with ⟨q', hq', e⟩ | h
            · exact Or.inl ⟨q', List.mem_cons_of_mem _ hq', e⟩
            · exact Or.inr h

end Formalization.SkaModel.RunSpec
