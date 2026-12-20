import lemmas.Total.PesShape

/-! # `member` at `%done` returns, at a pessimized shape too (track TOT, run nine, 2026-12-20)

`memberDone_pes_ret`: `memberDone_ret` of `ColDone.lean` without its hypothesis (PES) on `finish`.  The finish at
a pessimized shape returns by `finPes_some_ret` (`FinPes.lean`), whose premises are met here:

* (PES-W) by `msgOrdKept_pesW` (`PesShape.lean`): the baked need is strictly normal (`bakeNeed_norm`), and so is
  the previous shape (the hypothesis `hp`, in the place of "no `%lax`");
* the registers of the baked need are below `re-gen`: they are registers of the function's need (`bakeGo_regs`),
  which `+collapse-shape` leaves below `re-gen` (`memberRes_ret`), and `re-gen` does not fall through
  `+coerce-lazy` (`KeepsL`), `+soft-done` (clause `sre` of `PesHyp`) and `+add-ops`;
* every block is below `bo-gen` behind `+soft-done` (clause `lab` of `PesHyp`), hence behind `+add-ops`;
* the bell's sock is not `%void`.

`PesHyp` holds the two clauses on the state behind `+soft-done` that are not proved here: `lab` (row `tailLab`)
and `sre` (row `tailRegs` is its consequence on the registers of the baked need). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

theorem addOps_bo_re {g g' : Gen TM} {o : Nat} {ops : List Pole} (h : addOps o ops g = some ((), g')) :
    g'.bo = g.bo ∧ g'.re = g.re := by
  unfold addOps at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; cases h; exact ⟨rfl, rfl⟩

theorem consNeed_regs {a b : Need} {x : Nat} (h : x ∈ flattenNeed (consNeed a b)) :
    x ∈ flattenNeed a ∨ x ∈ flattenNeed b := by
  unfold consNeed at h
  split at h
  · cases h
  · simpa [flattenNeed] using h

/-- **The registers of the need that `+bake-need` returns are registers of the need it was given.** -/
theorem bakeGo_regs : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (out : Need × List (Nat × Noun)),
    bakeGo ned k imm = some out → ∀ x ∈ flattenNeed out.1, x ∈ flattenNeed ned := by
  intro ned
  induction ned with
  | none =>
    intro k imm out h x hx
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e] at hx; cases hx
    · cases e; exact hx
  | this r =>
    intro k imm out h x hx
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e] at hx; cases hx
    · cases e; exact hx
  | lax gg r hh t _ _ =>
    intro k imm out h x hx
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e] at hx; cases hx
    · cases e
  | pair p q ihp ihq =>
    intro k imm out h x hx
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e] at hx; cases hx
    · cases hl : bakeGo p (So.hed k) imm with
      | none => rw [hl] at e; cases e
      | some l =>
        rw [hl] at e
        simp only [Option.bind_some] at e
        cases hr : bakeGo q (So.tel k) l.2 with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          cases e
          have hx' : x ∈ flattenNeed (consNeed l.1 r.1) := hx
          simp only [flattenNeed, List.mem_append]
          rcases consNeed_regs hx' with c | c
          · exact Or.inl (ihp _ _ _ hl x c)
          · exact Or.inr (ihq _ _ _ hr x c)
  | both r0 hh t ihh iht =>
    intro k imm out h x hx
    unfold bakeGo at h
    rcases bake_shape h with e | e
    · rw [e] at hx; cases hx
    · cases hl : bakeGo hh (So.hed k) imm with
      | none => rw [hl] at e; cases e
      | some l =>
        rw [hl] at e
        simp only [Option.bind_some] at e
        cases hr : bakeGo t (So.tel k) l.2 with
        | none => rw [hr] at e; cases e
        | some r =>
          rw [hr] at e
          cases e
          have hx' : x ∈ flattenNeed (match consNeed l.1 r.1 with
            | Need.pair x y => (Need.both r0 x y, r.2)
            | _ => (Need.this r0, r.2)).1 := hx
          simp only [flattenNeed, List.mem_cons, List.mem_append]
          by_cases c : l.1 = Need.none ∧ r.1 = Need.none
          · have e2 : consNeed l.1 r.1 = Need.none := by unfold consNeed; rw [if_pos c]
            rw [e2] at hx'
            have hx2 : x ∈ flattenNeed (Need.this r0) := hx'
            simp only [flattenNeed, List.mem_singleton] at hx2
            exact Or.inl hx2
          · have e2 : consNeed l.1 r.1 = Need.pair l.1 r.1 := by unfold consNeed; rw [if_neg c]
            rw [e2] at hx'
            have hx2 : x ∈ flattenNeed (Need.both r0 l.1 r.1) := hx'
            simp only [flattenNeed, List.mem_cons, List.mem_append] at hx2
            rcases hx2 with c1 | c1 | c1
            · exact Or.inl c1
            · exact Or.inr (Or.inl (ihh _ _ _ hl x c1))
            · exact Or.inr (Or.inr (iht _ _ _ hr x c1))

theorem snormO_noLaxO : ∀ n : NeedOrd, SNormO n → NoLaxO n
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.lax _ _, h => by simp only [SNormO] at h
  | NeedOrd.pair p q, h => by
    simp only [SNormO] at h
    exact ⟨snormO_noLaxO p h.2.1, snormO_noLaxO q h.2.2⟩
  | NeedOrd.both p q, h => by
    simp only [SNormO] at h
    exact ⟨snormO_noLaxO p h.2.1, snormO_noLaxO q h.2.2⟩

/-! ## `finish` at a pessimized shape -/

/-- **`finish` at a pessimized shape returns**: from `+coerce-lazy` returning, (SOFT-DONE) with `StraightPre` of
the graph handed on, its blocks below `bo-gen` and `re-gen` not fallen; a baked need with no `%lax` whose
registers are below `re-gen`; (PES-W); a sock that is not `%void`. -/
theorem finishS_pes_ret {ring : Bell → Option Noun} {b : Bell} {cape : Cape} {r : MemRes LS} {st : GenSf TM}
    (hco : Ret (coerceLazyLS r.nedFinal cape r.o r.laz : CMS TM Unit) st (fun _ s' => KeepsL st s'))
    (hsoft : ∀ s3, coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone softEmit TreapMap.tap s3 = some g3 ∧ StraightPre g3 r.o ∧
        (∀ x b', HoonMap.get g3.blocks x = some b' → x < g3.bo) ∧ s3.g.re ≤ g3.re)
    (hn : noLax r.bak.1 = true) (hr : ∀ x ∈ flattenNeed r.bak.1, x < st.g.re) {np : NeedOrd}
    (hW : PesW np r.bak.1) (hb : b.less ≠ Sock.void) :
    (finishS ring TreapMap.tap b cape r (some np) st).isSome = true := by
  obtain ⟨u, s3, e3, k3⟩ := hco
  cases u
  obtain ⟨g3, ed, sp, lab, re3⟩ := hsoft s3 e3
  obtain ⟨u, g4, e4, -⟩ := addOps_ret (Or.inr sp.blk : Blk g3 r.o) (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1)
  cases u
  have sp4 := sp.keep (addOps_gkeep e4)
  obtain ⟨ebo, ere⟩ := addOps_bo_re e4
  unfold finishS
  simp only [e3, Option.bind_some, ed, e4, Option.map_some]
  refine finPes_some_ret sp4 (fun x b' hx => ?_) hW hn (fun x hx => ?_) ring b hb
  · obtain ⟨b0, hb0, -⟩ := (addOps_gkeep e4).old x b' hx
    rw [ebo]; exact lab x b0 hb0
  · rw [ere]; exact Nat.lt_of_lt_of_le (hr x hx) (Nat.le_trans k3.g.re re3)

/-! ## `member` at `%done` -/

/-- The two clauses on the state behind `+soft-done` that the finish at a pessimized shape needs beyond
`TailHyp`, not proved in this track: every block is below `bo-gen` (row `tailLab`), and `re-gen` has not fallen
through `+soft-done` (its consequence on the registers of the baked need is the row `tailRegs`). -/
structure PesHyp (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (cape : Cape) (dat : Noun) : Prop where
  lab : ∀ (r : MemRes LS) st s3 g3, memberRes env snd nm (Sock.mk cape dat) = some (r, st) →
    coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
    softDone softEmit TreapMap.tap s3 = some g3 → ∀ x b, HoonMap.get g3.blocks x = some b → x < g3.bo
  sre : ∀ (r : MemRes LS) st s3 g3, memberRes env snd nm (Sock.mk cape dat) = some (r, st) →
    coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
    softDone softEmit TreapMap.tap s3 = some g3 → s3.g.re ≤ g3.re

/-- **`member` at `%done` returns**, with a previous shape or none, pessimized or not: under the static
hypotheses, `TailHyp`, `PesHyp`, and a previous shape that is strictly normal (no `%lax`, no cell and no `%both`
of two `%none`). -/
theorem memberDone_pes_ret {env : CallEnv} {code : Bell → Option Nomm} {cod : Bell → Option Bool}
    {sure : Bell → NeedOrd} (he : env.sof = sofTest (sndOf code) cod sure)
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    (H : TailHyp env (sndOf code) nm cape dat) (HP : PesHyp env (sndOf code) nm cape dat)
    {b : Bell} (hb : b.less = Sock.mk cape dat) (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd)
    (hp : ∀ p, prev = some p → SNormO p) :
    (memberDone env (sndOf code) b nm keep was prev topB).isSome = true := by
  refine memberDone_ret he hh hc hx H hb keep was prev topB (fun p hpp => snormO_noLaxO p (hp p hpp)) ?_
  intro r st p np hprev hres hk hne
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, -, rg, -, ab, hbak, nb, hres'⟩ :=
    memberRes_ret he hh hc hx cape dat
  rw [hres'] at hres
  cases hres
  refine finishS_pes_ret (coerceLazy_member_flat P hcol ho rg ab (H.flat nex s1 hrun)) (fun s3 e3 => ?_) nb
    (fun x hx' => (rg x (bakeGo_regs _ _ _ _ hbak x hx')).2)
    (msgOrdKept_pesW bak.1 p cape np (bakeNeed_norm hbak) (hp p hprev) hk) (by rw [hb]; intro e; cases e)
  obtain ⟨g3, ed⟩ := H.soft _ _ s3 hres' e3
  exact ⟨g3, ed, H.straight _ _ s3 g3 hres' e3 ed, HP.lab _ _ s3 g3 hres' e3 ed, HP.sre _ _ s3 g3 hres' e3 ed⟩

end Formalization.SkaModel.Total
