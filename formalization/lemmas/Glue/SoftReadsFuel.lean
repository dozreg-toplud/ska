import lemmas.Glue.SoftContractFall

/-! # What the fall's contract asks of F2: a fuel BOUND one way, and a fuel-free converse (track SR4)

F2 `RebuildMink lib b np0 np` (`Glue/SoftContractFall.lean`) asks that `+mink` give one result FUEL FOR
FUEL on the subject `x` of a fall and on the subject `rebuild np b.less x` that `+soft-cons` builds.  Its
only user is `fallLeaf_of` (then `bellContractAt_of_fall`), through S5's `contractFwdAt_of_selfCall` and
`contractBwd_of_selfCall`, which ask:

* the forward half (`ContractFwdAt` at slack `1`): whenever `+mink` ends on `x` with `n` fuel, it ends on
  the rebuilt subject with `n` fuel and the same result.  A fuel BOUND one way (the rebuilt run may end
  sooner), and no slack is left for more: the fall makes the call by subject with no Nock step, at the
  fuel `n` of the whole run, and `OracleFwdAt n 1` answers calls by subject below `n + 1`;
* the backward half (`ContractBwd`): whatever `+mink` returns on the rebuilt subject at some fuel, it
  returns on `x` at some fuel (fuel-free).

**`RebuildBound`** is that minimal form; F2 gives it (**`rebuildBound_of_mink`**), and
**`fallLeaf_of_bound`**, **`bellContractAt_of_bound`** give the contract at the fall from it (the
generalization of `fallLeaf_of` / `bellContractAt_of_fall`: those are the instances at
`rebuildBound_of_mink F2`).

The fuel bound is NECESSARY, not an artifact of the proof: **`not_contractFwdAt_of_selfCall`** (S4's
`not_contractFwd_of_selfCall` at any slack `k` and any rebuilt subject `s'`, with
**`oracleFwdAt_dropCall`**) shows that a run that is its bell's call by subject on `[s']` fails
`ContractFwdAt k` once `+mink` ends on `[s b.fol]` with `n` fuel and not on `[s' b.fol]` below `n + k`;
**`rebuild_ends_of_contractFwdAt`**: at slack `1`, the forward contract at the fall forces `+mink` to
end on the rebuilt subject within the subject's fuel.  So "the results agree when both end" does NOT
suffice for the forward half: F2 needs fuel, and `NeedCover` (false fuel for fuel at a dropped pure call,
`not_needCover_drop`) is asked only where the run drops nothing (`Glue/NeedCoverDrop.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

/-- **F2's MINIMAL FORM, what the fall's contract uses** (kind M as F2): at every subject `x` of the bell
that `np` splits and `np0` does not, (1) whenever `+mink` ends on `x` with `n` fuel, it ends on
`rebuild np b.less x` with `n` fuel and the same result (a fuel bound, one way), and (2) whatever
`+mink` returns on the rebuilt subject, it returns on `x` (fuel-free). -/
def RebuildBound (lib : Lib) (b : Bell) (np0 np : NeedOrd) : Prop :=
  ∀ x, Fits b.less x → split np0 x = none → (split np x).isSome →
    (∀ gul n tm r, minkF lib gul n tm x b.fol = some r →
      minkF lib gul n tm (rebuild np b.less x) b.fol = some r) ∧
    (∀ gul tm r, Mink lib gul tm (rebuild np b.less x) b.fol r → Mink lib gul tm x b.fol r)

/-- **F2 gives its minimal form.** -/
theorem rebuildBound_of_mink {lib : Lib} {b : Bell} {np0 np : NeedOrd} (F2 : RebuildMink lib b np0 np) :
    RebuildBound lib b np0 np := fun x hx h0 hs =>
  ⟨fun gul n tm r h => by rw [F2 x hx h0 hs gul n tm]; exact h,
   fun gul tm r ⟨n, h⟩ => ⟨n, by rw [← F2 x hx h0 hs gul n tm]; exact h⟩⟩

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The contract at a fall from F1 and F2's minimal form** (both halves, the forward one at slack
`1`).  `fallLeaf_of F1 F2` is `fallLeaf_of_bound F1 (rebuildBound_of_mink F2)`. -/
theorem fallLeaf_of_bound {lib : Lib} {N : Needs} {b : Bell} {np0 : NeedOrd} {c : Straight Map}
    {nd : NeedOrd} (F1 : FallRun lib b np0 c) (F2 : RebuildBound lib b np0 c.need)
    (hN : N b true = some nd) {x : Noun} (hx : Fits b.less x) (h0 : split np0 x = none)
    {args : List Noun} (ha : split c.need x = some args) :
    ContractFwdAt lib N 1 x b.fol args c ∧ ContractBwd lib N x b.fol args c := by
  have hs : (split c.need x).isSome := by rw [ha]; rfl
  have hrun := F1 x hx h0 args ha
  have hfit := fits_rebuild c.need b.less x hx hs
  obtain ⟨hf, hb⟩ := F2 x hx h0 hs
  exact ⟨contractFwdAt_of_selfCall hrun hfit hN hf, contractBwd_of_selfCall hrun hfit hN hb⟩

/-- **THE RAW LEAF OF `softPess` FROM F1 AND F2's MINIMAL FORM** (`BellContractAt` of n-ary code), with
the contract at the subjects that pass every try (`hP`, open).  `bellContractAt_of_fall F1 F2` is
`bellContractAt_of_bound F1 (rebuildBound_of_mink F2)`. -/
theorem bellContractAt_of_bound {lib : Lib} {N : Needs} {b : Bell} {np0 : NeedOrd} {c : Straight Map}
    {nd : NeedOrd} (F1 : FallRun lib b np0 c) (F2 : RebuildBound lib b np0 c.need)
    (hN : N b true = some nd)
    (hP : ∀ x, Fits b.less x → (split np0 x).isSome → ∀ args, split c.need x = some args →
      ContractFwdAt lib N 1 x b.fol args c ∧ ContractBwd lib N x b.fol args c) :
    BellContractAt lib N b false c := by
  intro x hx args ha
  simp only [Bool.false_eq_true, if_false] at ha
  cases h0 : split np0 x with
  | none => exact fallLeaf_of_bound F1 F2 hN hx h0 ha
  | some _ => exact hP x hx (by rw [h0]; rfl) args ha

end

/-! ## The fuel bound is necessary -/

section
variable {σ : Type}

/-- **Refusing the call of `b` by subject on `[s]` keeps `OracleFwdAt n k`** when `+mink` does not
answer `[s b.fol]` from `[]` below `n + k` (S4's `oracleFwd_dropCall` is the instance at `k = 0`). -/
theorem oracleFwdAt_dropCall {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n k : Nat}
    (h : OracleFwdAt lib Inv ν O n k) {b : Bell} {s gul : Noun}
    (hmin : ∀ j, j < n + k → minkF lib gul j [] s b.fol = none) :
    OracleFwdAt lib Inv ν (dropCall O b s gul) n k where
  call := fun st b' m vals ti tm g s' j r hI hj hfit hargs hfr hmk => by
    unfold dropCall
    simp only
    split
    · rename_i hk
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hk
      unfold argsFor at hargs
      cases hb : ν st b' true with
      | none => rw [hb] at hargs; cases hargs
      | some nd =>
        rw [hb] at hargs
        simp only [Option.bind_some, if_true, Option.some.injEq, List.cons.injEq, and_true] at hargs
        subst hargs
        cases hfr
        simp only [Bool.toNat_true, Nat.one_mul] at hj
        rw [hmin j hj] at hmk
        cases hmk
    · exact h.call st b' m vals ti tm g s' j r hI hj hfit hargs hfr hmk
  nok := h.nok

end

section
variable {Map : Type → Type} [HoonMap Map]

/-- **A run that is its bell's call by subject on `[s']` does not meet the forward contract at slack
`k`** when `+mink` ends on `[s b.fol]` with `n` fuel and does not end on `[s' b.fol]` below `n + k`,
once one oracle meets the premises at `n` and `k` (S4's `not_contractFwd_of_selfCall` is the instance
`k = 0`, `s' = s`). -/
theorem not_contractFwdAt_of_selfCall {lib : Lib} {N : Needs} {c : Straight Map} {s s' gul : Noun}
    {args : List Noun} {b : Bell} {k : Nat}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ), execEntry lib O st c args [] gul = O.call st b true [s'] [] gul)
    {n : Nat} {r : Tone} (hm : minkF lib gul n [] s b.fol = some r)
    (hmin : ∀ j, j < n + k → minkF lib gul j [] s' b.fol = none)
    {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} (hN : ∀ st, Inv st → N ≤ ν st)
    (hS : OracleSteps Inv ν O) (hF : OracleFwdAt lib Inv ν O n k) {st : σ} (hI : Inv st) :
    ¬ ContractFwdAt lib N k s b.fol args c := by
  intro hC
  obtain ⟨ton, st', he, -⟩ := hC σ Inv ν (dropCall O b s' gul) n gul [] [] r hN
    (oracleSteps_dropCall hS b s' gul) (oracleFwdAt_dropCall hF hmin) hm st hI Forall2.nil
  rw [hrun, dropCall_self] at he
  cases he

/-- **At slack `1` the forward contract of a fall forces the rebuilt run to end within the subject's
fuel**: if the run of `c` is its bell's call by subject on `[s']`, `c` meets `ContractFwdAt 1` on `s`,
and some oracle meets the premises at `n`, then wherever `+mink` ends on `[s b.fol]` with `n` fuel it
ends on `[s' b.fol]` with `n` fuel.  So F2 cannot be weakened to "the results agree when both end". -/
theorem rebuild_ends_of_contractFwdAt {lib : Lib} {N : Needs} {c : Straight Map} {s s' gul : Noun}
    {args : List Noun} {b : Bell}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ), execEntry lib O st c args [] gul = O.call st b true [s'] [] gul)
    (hC : ContractFwdAt lib N 1 s b.fol args c) {n : Nat} {r : Tone}
    (hm : minkF lib gul n [] s b.fol = some r)
    (hO : ∃ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (st : σ),
      (∀ st, Inv st → N ≤ ν st) ∧ OracleSteps Inv ν O ∧ OracleFwdAt lib Inv ν O n 1 ∧ Inv st) :
    (minkF lib gul n [] s' b.fol).isSome := by
  obtain ⟨σ, Inv, ν, O, st, hN, hS, hF, hI⟩ := hO
  cases e : minkF lib gul n [] s' b.fol with
  | some _ => rfl
  | none =>
    refine absurd hC (not_contractFwdAt_of_selfCall hrun hm (fun j hj => ?_) hN hS hF hI)
    cases ej : minkF lib gul j [] s' b.fol with
    | none => rfl
    | some r' =>
      have := minkF_le lib gul (n := j) (m := n) (by omega) [] s' b.fol r' ej
      rw [e] at this
      cases this

end

#check @RebuildBound
#check @rebuildBound_of_mink
#check @fallLeaf_of_bound
#check @bellContractAt_of_bound
#check @oracleFwdAt_dropCall
#check @not_contractFwdAt_of_selfCall
#check @rebuild_ends_of_contractFwdAt
#print axioms rebuildBound_of_mink
#print axioms bellContractAt_of_bound
#print axioms not_contractFwdAt_of_selfCall
#print axioms rebuild_ends_of_contractFwdAt

end Glue
end SkaModel
end Formalization
