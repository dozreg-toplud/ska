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

/-- The pick of `passesH` picks a member. -/
theorem pickH_mem (l : List Nat) (hl : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => simp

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

/-- **`PassTotalN` at the Hoon's passes**, at `TotInv` and `ReadsIn N`: the driver's fields by `driverTot_of`,
`+alias` by `aliasRetN_of` and `aliasM_step`, `+trim-trace-hints` by `trim_step`, `+switch-chains` by `switchRet_of`,
`ReadsIn N` kept by `readsKeep_of` and `aliasReadsN`. -/
theorem passTotalN_H {ρ : Nat → Nat} {L : List Nat} {N sfuel : Nat} (hf : ∀ o ∈ L, ρ o < sfuel) :
    PassTotalN (passesH sfuel) ρ L N (fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) (ReadsIn N) where
  drv := fun _ => TotOpt.Opt.driverTot_of pickH_mem rfl rfl
  alias := fun bl topo rev hI hJ hR hT => by
    obtain ⟨⟨f, bl'⟩, e⟩ := Option.isSome_iff_exists.1 (aliasRetN_of _ pickH_mem ρ L N bl topo rev hI hJ (hR.k _)
      (fun _ _ => trivial) hT)
    obtain ⟨I', l', s'⟩ := aliasM_step hI hT e
    exact ⟨f, bl', e, I', l', s'⟩
  trim := fun bl topo rev hI hJ hT => by
    obtain ⟨bl', e, I', l'⟩ := trim_step (rev := rev) hI hT.1.1
    exact ⟨bl', e, I', l'⟩
  switch := fun bl hI hJ => switchRet_of hf (J := fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) bl hI hJ
  keep := readsKeep_of (aliasReadsN pickH_mem) sfuel N

/-- **`FirstKeep` at the Hoon's passes** from `ReadsLoop`. -/
theorem firstKeep_H (ρ : Nat → Nat) (L : List Nat) (N sfuel : Nat) :
    FirstKeep (passesH sfuel) ρ L N (fun bl => TotOpt.Opt.DInvR bl (fun _ => True)) (ReadsIn N)
      (ReadsLoop (fun l => l.headD 0) N) (ReadsKept (fun l => l.headD 0) N) :=
  firstKeep_kept pickH_mem rfl ρ L

/-- **`OptIn` of a straight with the input invariant** (`StInv`, `TotInv`, `ReadsLoop`). -/
theorem optIn_H {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsLoop (fun l => l.headD 0) s.nargs s.blocks) :
    OptIn passesH s :=
  ⟨sfuelOf ρ L, ρ, L, _, _, _, _, passTotalN_H (sfuelOf_gt ρ L), firstKeep_H ρ L s.nargs _, hI, hJ, hR⟩

/-- **`+optimize` with the Hoon's passes returns** on a straight with `StInv`, `TotInv` and `ReadsLoop`: at the
switch fuel `sfuelOf ρ L`, from some fuel of the driver on, one answer. -/
theorem optimizeH_ret {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsLoop (fun l => l.headD 0) s.nargs s.blocks) :
    ∃ F s', ∀ fuel, F ≤ fuel → optimizeH fuel (sfuelOf ρ L) s = some s' :=
  optimizeF_totalN (passTotalN_H (sfuelOf_gt ρ L)) (firstKeep_H ρ L s.nargs _) s rfl hI hJ hR

/-- Plain `ReadsIn` gives `ReadsLoop` (no dead set). -/
theorem readsLoop_of_reads {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsIn s.nargs s.blocks) :
    ReadsLoop (fun l => l.headD 0) s.nargs s.blocks :=
  readsLoop_of_fold (P := passesH 0) (fun _ => TotOpt.Opt.driverTot_of pickH_mem rfl rfl)
    (foldSound_none _ s.nargs (fun _ => True)) hI hJ (hR.k _)

/-- **The same from plain `ReadsIn`.** -/
theorem optimizeH_ret_reads {s : Straight TM} {ρ : Nat → Nat} {L : List Nat} (hI : StInv ρ L s.blocks)
    (hJ : TotOpt.Opt.DInvR s.blocks (fun _ => True)) (hR : ReadsIn s.nargs s.blocks) :
    ∃ F s', ∀ fuel, F ≤ fuel → optimizeH fuel (sfuelOf ρ L) s = some s' :=
  optimizeH_ret hI hJ (readsLoop_of_reads hI hJ hR)

end Formalization.SkaModel.Total
