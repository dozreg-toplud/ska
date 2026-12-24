import lemmas.Total.OptPasses
import lemmas.Total.OptCarry.OptLinkTotalAvail
import lemmas.Total.OptCarry.OptLinkTotalFold
import lemmas.Total.OptCarry.OptLinkTotalSwitch
import lemmas.Total.OptCarry.OptLinkTotalWalkStep
import lemmas.Total.OptCarry.OptAliasPlainDriver

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` with the Hoon's passes returns on a straight with the input invariant (track TOT, run eighteen, 1 a)

The totality proofs of `+alias`, `+trim-trace-hints` and `+switch-chains` of the old layer (`lemmas/Ska/OptAlias*`,
`lemmas/Compiler/OptLinkTotal*`) are red on this head by their imports only.  `lemmas/Total/OptCarry/` holds them,
carried by closure (the declarations that `passTotalN_of`, `readsKeep_of`, `aliasReadsN`, `switchRet_of`,
`driverTot_of`, `firstKeep_kept`, `readsLoop_of_fold` use, and nothing else).  Here they are put together at the
`Passes` value of this head, `passesH` (`OptPasses.lean`):

* **`passTotalN_H`**: `PassTotalN (passesH sfuel) ρ L N TotInv (ReadsIn N)`, when `sfuel` is above every rank;
* **`firstKeep_H`**: `FirstKeep` of the first round from `ReadsLoop` (`ReadsIn N` at the blocks the walk of the
  first `+alias` keeps, on the output of the structural loop);
* **`optimizeH_ret`**: `optimizeH` returns, from some fuel on, on a straight with `StInv ρ L`, `TotInv` and
  `ReadsLoop`; **`optimizeH_ret_reads`**: the same from plain `ReadsIn`;
* **`optIn_H`**: `OptIn passesH s` (`PokeFuel.lean`) from the three, so the fuelled arm `optArm passesH` returns.

THE INPUT INVARIANT, as the old layer left it (`Compiler.optTotal_of_inv`):
`StInv ρ L` (a rank that falls along every jump, targets present, arities, a block `0`, no argument on a two-way
end), `TotInv` (distinct parameters, `PassOK`, `Acyclic`, `DownPar`, `DefFirst`, no `%lti`, single assignment on
the reachable blocks) and `ReadsLoop`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.TotOpt

/-- A switch fuel above every rank of `L`. -/
def sfuelOf (ρ : Nat → Nat) (L : List Nat) : Nat := (L.map ρ).foldr max 0 + 1

theorem sfuelOf_gt (ρ : Nat → Nat) : ∀ (L : List Nat) o, o ∈ L → ρ o < sfuelOf ρ L := by
  intro L o ho
  have : ρ o ≤ (L.map ρ).foldr max 0 := by
    induction L with
    | nil => cases ho
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp ho with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  unfold sfuelOf
  omega

/-! ## The checked trim pass (the eighth Hoon round, 2026-12-23; track OPT, run six)

Since the eighth round `+trim-trace-hints` checks the bracket of its input and returns its input when the check
fails: the trim pass of `passesH` is `Opt.trimGuard` (`lemmas/Ska/OptTrimGuard.lean`).  `Opt.trimGuard_cases`: what
it returns is the result of `Opt.trimTraceHints`, or its input, and it returns wherever `Opt.trimTraceHints`
returns.  So each fact of the carried files about the trim pass holds for the checked pass: by the old fact, or
because the blocks did not change. -/

/-- **The fields of the driver at `TotInv` with the checked trim pass**: every field but `trim` is the field of
`driverTot_of`; `trim` by `Opt.trimGuard_cases`. -/
theorem driverTot_guard {fuel : Nat} {P : Opt.Passes TM} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = Opt.aliasM pick) (ht : P.trim = Opt.trimGuard) :
    Opt.DriverHyp fuel P (fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) TotOpt.Opt.TopoInvR (fun _ _ => True) := by
  have D : Opt.DriverHyp fuel (⟨P.alias, Opt.trimTraceHints, P.switch⟩ : Opt.Passes TM)
      (fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) TotOpt.Opt.TopoInvR (fun _ _ => True) :=
    TotOpt.Opt.driverTot_of hpick ha rfl
  exact
    { topo := D.topo, hops := D.hops, rub := D.rub, middle := D.middle, alias := D.alias, dead := D.dead
      switch := fun _ _ _ _ => trivial
      trim := fun bl topo rev bl' hb hi h => by
        rw [ht] at h
        rcases Opt.trimGuard_cases h with ⟨_, _, _, h'⟩ | ⟨e, -⟩
        · exact D.trim bl topo rev bl' hb hi h'
        · subst e
          exact ⟨trivial, hb, hi⟩ }

/-- **The checked trim pass returns** on a `topo` with `TopoOK`, keeps `StInv` and the measure (`trim_step` for
`Opt.trimTraceHints`). -/
theorem trimGuard_step {ρ : Nat → Nat} {L : List Nat} {bl : TM Blob} {topo : List Nat} {rev : TM (List Nat)}
    (hI : StInv ρ L bl) (ht : Opt.TopoOK bl topo) :
    ∃ bl', Opt.trimGuard bl topo rev = some bl' ∧ StInv ρ L bl' ∧ LexLe (mu ρ L bl') (mu ρ L bl) := by
  obtain ⟨bl1, e, I', l'⟩ := trim_step (rev := rev) hI ht
  obtain ⟨bl2, e2⟩ := Option.isSome_iff_exists.1
    (show (Opt.trimGuard bl topo rev).isSome = true by rw [Opt.trimGuard_isSome, e]; rfl)
  rcases Opt.trimGuard_cases e2 with ⟨_, _, _, h'⟩ | ⟨eq, -⟩
  · rw [e] at h'
    cases h'
    exact ⟨_, e2, I', l'⟩
  · subst eq
    exact ⟨_, e2, hI, Or.inr rfl⟩

/-- **`ReadsKeep` for the passes with the checked trim pass** (`readsKeep_of` for `Opt.trimTraceHints`). -/
theorem readsKeep_guard {pick : List Nat → Nat} {Br : TM Blob → Prop}
    (hA : ∀ N (bl : TM Blob) topo rev f bl', TotOpt.Opt.DInvR bl Br → TotOpt.Opt.TopoInvR bl topo rev → ReadsIn N bl →
      Opt.aliasM pick N bl rev topo = some (f, bl') → ReadsIn N bl') (sfuel N : Nat) :
    ReadsKeep (Map := TM) ⟨Opt.aliasM pick, Opt.trimGuard, TotOpt.Opt.switchChains sfuel⟩ N
      (fun bl => TotOpt.Opt.DInvR bl Br) (ReadsIn N) :=
  have K := readsKeep_of (Br := Br) hA sfuel N
  { hops := K.hops, rub := K.rub, middle := K.middle, alias := K.alias, dead := K.dead
    trim := fun bl topo rev bl' hJ hT hR h => by
      rcases Opt.trimGuard_cases h with ⟨_, _, _, h'⟩ | ⟨e, -⟩
      · exact K.trim bl topo rev bl' hJ hT hR h'
      · subst e
        exact hR }

/-- **`PassTotalN` at the Hoon's passes**, at `TotInv` and `ReadsIn N`: the driver's fields by `driverTot_guard`
(`driverTot_of`), `+alias` by `aliasRetN_of` and `aliasM_step`, `+trim-trace-hints` by `trimGuard_step`
(`trim_step`), `+switch-chains` by `switchRet_of`, `ReadsIn N` kept by `readsKeep_guard` (`readsKeep_of`) and
`aliasReadsN`. -/
theorem passTotalN_H {ρ : Nat → Nat} {L : List Nat} {N sfuel : Nat} (hf : ∀ o ∈ L, ρ o < sfuel) :
    PassTotalN (passesH sfuel) ρ L N (fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) (ReadsIn N) where
  drv := fun _ => driverTot_guard pickH_mem rfl rfl
  alias := fun bl topo rev hI hJ hR hT => by
    obtain ⟨⟨f, bl'⟩, e⟩ := Option.isSome_iff_exists.1 (aliasRetN_of _ pickH_mem ρ L N bl topo rev hI hJ (hR.k _)
      (fun _ _ => trivial) hT)
    obtain ⟨I', l', s'⟩ := aliasM_step hI hT e
    exact ⟨f, bl', e, I', l', s'⟩
  trim := fun bl topo rev hI hJ hT => by
    obtain ⟨bl', e, I', l'⟩ := trimGuard_step (rev := rev) hI hT.1.1
    exact ⟨bl', e, I', l'⟩
  switch := fun bl hI hJ => switchRet_of hf (J := fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) bl hI hJ
  keep := readsKeep_guard (aliasReadsN pickH_mem) sfuel N

/-- **`FirstKeep` at the Hoon's passes** from `ReadsLoop`. -/
theorem firstKeep_H (ρ : Nat → Nat) (L : List Nat) (N sfuel : Nat) :
    FirstKeep (passesH sfuel) ρ L N (fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) (ReadsIn N)
      (ReadsLoop pickH N) (ReadsKept pickH N) :=
  firstKeep_kept pickH_mem rfl ρ L

/-- **`OptIn` of a straight with the input invariant** (`StInv`, `TotInv`, `ReadsLoop`). -/
theorem optIn_H {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsLoop pickH s.nargs s.blocks) :
    OptIn passesH s :=
  ⟨sfuelOf ρ L, ρ, L, _, _, _, _, passTotalN_H (sfuelOf_gt ρ L), firstKeep_H ρ L s.nargs _, hI, hJ, hR⟩

/-- **`+optimize` with the Hoon's passes returns** on a straight with `StInv`, `TotInv` and `ReadsLoop`: at the
switch fuel `sfuelOf ρ L`, from some fuel of the driver on, one answer. -/
theorem optimizeH_ret {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsLoop pickH s.nargs s.blocks) :
    ∃ F s', ∀ fuel, F ≤ fuel → optimizeH fuel (sfuelOf ρ L) s = some s' :=
  optimizeF_totalN (passTotalN_H (sfuelOf_gt ρ L)) (firstKeep_H ρ L s.nargs _) s rfl hI hJ hR

/-- Plain `ReadsIn` gives `ReadsLoop` (no dead set). -/
theorem readsLoop_of_reads {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsIn s.nargs s.blocks) :
    ReadsLoop pickH s.nargs s.blocks :=
  readsLoop_of_fold (P := passesH 0) (fun _ => driverTot_guard pickH_mem rfl rfl)
    (foldSound_none _ s.nargs (fun _ => True)) hI hJ (hR.k _)

/-- **The same from plain `ReadsIn`.** -/
theorem optimizeH_ret_reads {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsIn s.nargs s.blocks) :
    ∃ F s', ∀ fuel, F ≤ fuel → optimizeH fuel (sfuelOf ρ L) s = some s' :=
  optimizeH_ret hI hJ (readsLoop_of_reads hI hJ hR)

end Formalization.SkaModel.Total
