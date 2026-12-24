import lemmas.RunS.RunMeet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# (READ) and (COVER) of the ops of `+meet-moves`, for the view (track W, run six, 2026-12-24)

`+meet-moves` (Hoon line 5011) meets a need `t` from the registers of a need `l`, each read through a new proxy
of the block.  For the view pass (`FrontV` of `RunVwGateDef.lean`): read through the proxies behind, the ops read
registers of `l` and nothing else; they define exactly the registers of `t`, which are no proxies behind.

One lemma, `meetMoves_rd`, over `meetMoves o l t g = some (K, g')` in `CM`, from `meetMoves_sem`
(`RunMoves.lean`) and `meetMoves_dst` (`RunMeet.lean`).  It names no soft label and no walk: the movable case
of `+meet` and the gate of `+lerf` at a soft label both read it.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(READ) and (COVER) of the ops of `+meet-moves`** (Hoon line 5011), in a state that emits code, for needs
whose registers are in the state and apart, those of `t` none twice and no proxies.  Read through the proxies
behind, each op reads registers of `l` only (the new proxies stand for them); every register of `t` is a
destination; every destination is a register of `t` and no proxy behind. -/
theorem meetMoves_rd {o : Nat} {l t : Need} {g g' : Gen TM} {K : List Pole}
    (h : meetMoves o l t g = some (K, g')) (hd : g.drop = false)
    (hck : ∀ k e, HoonMap.get g.cond k = some e → k < g.re)
    (hl : ∀ x ∈ flattenNeed l, x < g.re) (ht : ∀ x ∈ flattenNeed t, x < g.re)
    (hnd : (flattenNeed t).Nodup) (hdis : ∀ x ∈ flattenNeed l, x ∉ flattenNeed t)
    (hnp : ∀ x ∈ flattenNeed t, HoonMap.get g.cond x = none) :
    Total.RdOps (· ∈ flattenNeed l) (K.map (renPole (unproxy g'.cond))) ∧
      (∀ ρ ∈ flattenNeed t, ρ ∈ K.filterMap Opt.aliasDst) ∧
      (∀ d ∈ K.filterMap Opt.aliasDst, d ∈ flattenNeed t ∧ HoonMap.get g'.cond d = none) ∧
      MovesOut g g' o l t K := by
  have M := meetMoves_sem o l t g g' K h hd hck hl ht hnd hdis
  have hnp' : ∀ x ∈ flattenNeed t, HoonMap.get g'.cond x = none := fun x hx => by
    rw [M.cond_old x (ht x hx)]; exact hnp x hx
  have hu : ∀ x ∈ flattenNeed t, unproxy g'.cond x = x := fun x hx => unproxy_fix (hnp' x hx)
  have hpx : ∀ k e, g.re ≤ k → HoonMap.get g'.cond k = some e → unproxy g'.cond k = e.1 := fun k e _ hk => by
    unfold unproxy; rw [hk]
  obtain ⟨hlop, hcov, _⟩ := M.sem (unproxy g'.cond) hu hpx
  have hdst : ∀ d ∈ K.filterMap Opt.aliasDst, d ∈ flattenNeed t := meetMoves_dst h
  refine ⟨fun i op ρ hi hρ => Or.inl ?_, fun ρ hρ => ?_, fun d hd' => ⟨hdst d hd', hnp' d (hdst d hd')⟩, M⟩
  · have hop := hlop op (List.mem_of_getElem? hi)
    cases op with
    | mov s d =>
      have hop' : s ∈ flattenNeed l ∧ d ∈ flattenNeed t := hop
      rw [Total.rdMov hρ]; exact hop'.1
    | imm n d => rw [Total.rdImm] at hρ; cases hρ
    | _ => exact False.elim hop
  · obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 (hcov ρ hρ)
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    rw [Total.aliasDst_renW] at hpd
    cases hd0 : Opt.aliasDst p0 with
    | none => rw [hd0] at hpd; cases hpd
    | some d =>
      rw [hd0] at hpd
      have e : unproxy g'.cond d = ρ := Option.some.inj hpd
      have hdK : d ∈ K.filterMap Opt.aliasDst := List.mem_filterMap.2 ⟨p0, hp0, hd0⟩
      rw [hu d (hdst d hdK)] at e
      rw [← e]; exact hdK

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.meetMoves_rd
