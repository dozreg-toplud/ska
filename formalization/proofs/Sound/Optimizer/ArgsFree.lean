import proofs.Sound.Optimizer.OptAliasPlainDriver
import proofs.Sound.Optimizer.OptTrimGuard

/-!
# No pass of the optimizer's loop defines an argument register

`ArgsFree n bl`: no block that block `0` reaches defines a register below `n`, as a parameter or as the
destination of an op.  `+eval-flow` (`nock-compilation.hoon`) checks it of the code that the interpreter runs:
the registers below `n-args` are the arguments.

Every pass of the loop of `+optimize` keeps it, because a definition at a block reached after the pass is a
definition, of the same register, at a block reached before it: **`DefsBack bl bl'`**.  The proofs are the maps of
the places of definitions that the proofs of single assignment use (`OptAliasPlain.lean`): `+remove-useless-
branching` (`rub_defsBack`), `+remove-empty-middle` (`mid_defsBack`), `+trim-trace-hints` and its checked form
(`trim_defsBack`, `trimGuard_defsBack`), `+remove-dead-code` (`dead_defsBack`), `+remove-hops` (`hops_defsBack`),
`+alias` (`alias_defsBack`, `aliasM_defsBack`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- A definition at a block reached in `bl'` is a definition of the same register at a block reached in `bl`. -/
def DefsBack (bl bl' : Map Blob) : Prop :=
  ∀ r s, Reach bl' s.1 → DefSite bl' r s → ∃ s0, Reach bl s0.1 ∧ DefSite bl r s0

/-- **No block that block `0` reaches defines a register below `n`.** -/
def ArgsFree (n : Nat) (bl : Map Blob) : Prop := ∀ r s, Reach bl s.1 → DefSite bl r s → n ≤ r

theorem ArgsFree.back {n : Nat} {bl bl' : Map Blob} (h : ArgsFree n bl) (hb : DefsBack bl bl') : ArgsFree n bl' :=
  fun r s hr hd => by
    obtain ⟨s0, h1, h2⟩ := hb r s hr hd
    exact h r s0 h1 h2

theorem DefsBack.refl (bl : Map Blob) : DefsBack bl bl := fun _ s hr hd => ⟨s, hr, hd⟩

/-- A member of `blockDefs` is a parameter or the destination of an op. -/
theorem mem_blockDefs {b : Blob} {r : Nat} (h : r ∈ blockDefs b) :
    r ∈ b.par ∨ ∃ (i : Nat) (op : Pole), b.body[i]? = some op ∧ aliasDst op = some r := by
  unfold blockDefs at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hop
    exact Or.inr ⟨i, op, hi, hd⟩

/-- `ArgsFree` in the words of `blockDefs`. -/
theorem ArgsFree.defs {n : Nat} {bl : Map Blob} (h : ArgsFree n bl) {o : Nat} {b : Blob} (ho : Reach bl o)
    (hb : HoonMap.get bl o = some b) : ∀ r ∈ blockDefs b, n ≤ r := by
  intro r hr
  rcases mem_blockDefs hr with hp | ⟨i, op, hi, hd⟩
  · exact h r (o, none) ho ⟨b, hb, hp⟩
  · exact h r (o, some i) ho ⟨b, op, hb, hi, hd⟩

/-- **A pass that keeps labels and parameters and a part of each body has `DefsBack`** (the hypotheses of
`onceR_of_sub` without the order). -/
theorem defsBack_of_sub {bl bl' : Map Blob} (ι : Nat → Nat → Nat) (hreach : ∀ o, Reach bl' o → Reach bl o)
    (hback : ∀ o b', HoonMap.get bl' o = some b' → ∃ b, HoonMap.get bl o = some b ∧ b'.par = b.par ∧
      (∀ j op r, b'.body[j]? = some op → aliasDst op = some r → b.body[ι o j]? = some op)) :
    DefsBack bl bl' := by
  intro r s hr hd
  obtain ⟨o, _ | j⟩ := s
  · obtain ⟨b', hb', hm⟩ := hd
    obtain ⟨b, hb, hp, -⟩ := hback o b' hb'
    exact ⟨(o, none), hreach o hr, b, hb, by rw [← hp]; exact hm⟩
  · obtain ⟨b', op, hb', hop, hdst⟩ := hd
    obtain ⟨b, hb, -, hops⟩ := hback o b' hb'
    exact ⟨(o, some (ι o j)), hreach o hr, b, op, hb, hops j op r hop hdst, hdst⟩

/-- `+remove-useless-branching`. -/
theorem rub_defsBack {bl bl' : Map Blob} {ch : Bool} (h : removeUselessBranching bl = some (ch, bl')) :
    DefsBack bl bl' := by
  have hR := rub_blocks h
  refine defsBack_of_sub (fun _ j => j) (fun o ho => ssk_rub_reach hR ho) (fun o b' hb' => ?_)
  obtain ⟨b, e, hb, he, rfl⟩ := hR.back hb'
  refine ⟨b, hb, rfl, fun j op r hop hd => ?_⟩
  simp only [rubBlob] at hop
  by_cases hi : j < b.body.length
  · rwa [List.getElem?_append_left hi] at hop
  · rw [List.getElem?_append_right (by omega)] at hop
    rw [ssk_rub_epi he op (List.mem_of_getElem? hop)] at hd; cases hd

/-- `+remove-empty-middle`. -/
theorem mid_defsBack {fuel : Nat} {bl bl' : Map Blob} {ch : Bool}
    (h : removeEmptyMiddle fuel bl = some (ch, bl')) : DefsBack bl bl' := by
  have hM := mid_blocks h
  refine defsBack_of_sub (fun _ j => j) (fun o ho => ssk_mid_reach hM ho) (fun o b' hb' => ?_)
  obtain ⟨b, f', hb, -, rfl⟩ := hM.back hb'
  exact ⟨b, hb, rfl, fun j op r hop _ => hop⟩

/-- Filtering bodies. -/
theorem filt_defsBack {bl bl' : Map Blob} {p : Pole → Bool}
    (hg : ∀ o, HoonMap.get bl' o = (HoonMap.get bl o).map fun b => { b with body := b.body.filter p }) :
    DefsBack bl bl' := by
  refine defsBack_of_sub (fun o j => ((HoonMap.get bl o).map fun b => fidx p b.body j).getD j)
    (fun o ho => reach_filt hg ho) (fun o b' hb' => ?_)
  rw [hg] at hb'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  simp only [hb, Option.map_some, Option.getD_some]
  refine ⟨b, rfl, rfl, fun j op r hop _ => ?_⟩
  rw [← List.head?_drop, ← fidx_head, List.head?_drop]; exact hop

/-- `+trim-trace-hints`. -/
theorem trim_defsBack {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimTraceHints bl topo rev = some bl') : DefsBack bl bl' := by
  unfold trimTraceHints at h
  obtain ⟨uns, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact filt_defsBack (trimRun_get bl uns (trimOpened bl))

/-- The checked `+trim-trace-hints`. -/
theorem trimGuard_defsBack {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimGuard bl topo rev = some bl') : DefsBack bl bl' := by
  rcases trimGuard_cases h with ⟨_, _, _, h'⟩ | ⟨e, -⟩
  · exact trim_defsBack h'
  · subst e; exact DefsBack.refl _

/-- `+remove-dead-code`, on a `topo` with `TopoOK`. -/
theorem dead_defsBack {bl bl' : Map Blob} {topo : List Nat} (ht : TopoOK bl topo)
    (h : removeDeadCode bl topo.reverse = some bl') : DefsBack bl bl' := by
  obtain ⟨Sf, W, hout⟩ := ssk_dead_walk ht h
  have hback : ∀ o b', HoonMap.get bl' o = some b' → ∃ b, HoonMap.get bl o = some b ∧
      b' = { b with body := (deadF b.body (Sf o)).1 } := by
    intro o b' hb'
    by_cases ho : o ∈ topo
    · obtain ⟨b, hb, hb2, -⟩ := W.blk o ho
      rw [hb2] at hb'; cases hb'
      exact ⟨b, hb, rfl⟩
    · rw [hout o ho] at hb'; cases hb'
  refine defsBack_of_sub (fun o j => ((HoonMap.get bl o).map fun b => didx b.body (Sf o) j).getD j)
    (fun o hr => ?_) (fun o b' hb' => ?_)
  · induction hr with
    | zero => exact Reach.zero
    | jump _ hb hj ih =>
      obtain ⟨b, hb0, rfl⟩ := hback _ _ hb
      exact Reach.jump (j := _) ih hb0 hj
  · obtain ⟨b, hb, rfl⟩ := hback o b' hb'
    simp only [hb, Option.map_some, Option.getD_some]
    refine ⟨b, rfl, rfl, fun j op r hop _ => ?_⟩
    rw [← List.head?_drop, ← ssk_dd_head, List.head?_drop]; exact hop

/-- `+remove-hops`, on blocks with a rank and distinct parameters. -/
theorem hk_defsBack {bl bl' : Map Blob} {rev : Map (List Nat)} {topo : List Nat}
    (hB : HopsBlocks bl rev topo bl') (hA : Acyclic bl) (hpn : ParNodup bl) : DefsBack bl bl' := by
  obtain ⟨ρ, hρ⟩ := hA
  rintro r ⟨o, opt⟩ hr hs
  have blk : ∃ m, HoonMap.get bl' o = some m := by
    cases opt with
    | none => obtain ⟨m, hm, -⟩ := hs; exact ⟨m, hm⟩
    | some k => obtain ⟨m, -, hm, -⟩ := hs; exact ⟨m, hm⟩
  obtain ⟨m, hm⟩ := blk
  obtain ⟨b, T, F, hb, hmt, rfl⟩ := hB.back o m hm
  obtain ⟨f, hf⟩ := hk_sites hρ hpn hmt hb
  obtain ⟨a1, a2, -⟩ := hk_site hB hb hm hf hr hs
  exact ⟨_, a1, a2⟩

/-- `+remove-hops` at the arguments the driver gives it. -/
theorem hops_defsBack {fuel : Nat} {bl bl' : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {ch : Bool}
    {Br : Map Blob → Prop} (hD : DInvT bl Br) (hi : TopoInv bl topo rev)
    (h : removeHops fuel bl rev topo = some (ch, bl')) : DefsBack bl bl' :=
  hk_defsBack (hops_blocks hi.1.1 hi.1.2.1 h) hD.1.2.1 hD.1.1.1

/-- The walk of `+alias`. -/
theorem alias_defsBack {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {topo : List Nat}
    {rev : Map (List Nat)} {gF : AGen Map} (hT : TopoInvR bl topo rev)
    (h : aliasWalk pick nargs bl topo (aliasInit rev) = some gF) : DefsBack bl gF.new := by
  have hGs := alias_targetsSub hT h
  rintro r ⟨o, opt⟩ hr hd
  cases opt with
  | none =>
    obtain ⟨b', hb', hm⟩ := hd
    obtain ⟨b, _st0, _rb, _rf, hb, -, hbe, -, -⟩ := alias_blk hT h hb'
    rw [hbe] at hm
    exact ⟨(o, none), reach_sub hGs hr, b, hb, hm⟩
  | some i =>
    obtain ⟨b', -, hb', -, -⟩ := id hd
    obtain ⟨b, st0, rb, rf, hb, hrb, hbe, -, -⟩ := alias_blk hT h hb'
    obtain ⟨k, op, -, -, hk, hdk, -, -⟩ := alias_site_op hb' hrb hbe hd
    exact ⟨(o, some k), reach_sub hGs hr, b, op, hb, hk, hdk⟩

/-- The model of `+alias`. -/
theorem aliasM_defsBack {pick : List Nat → Nat} {n : Nat} {bl : Map Blob} {topo : List Nat}
    {rev : Map (List Nat)} {f : Bool} {bl' : Map Blob} (hT : TopoInvR bl topo rev)
    (h : aliasM pick n bl rev topo = some (f, bl')) : DefsBack bl bl' := by
  unfold aliasM at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact alias_defsBack hT hg

end Opt
end SkaModel
end Formalization
