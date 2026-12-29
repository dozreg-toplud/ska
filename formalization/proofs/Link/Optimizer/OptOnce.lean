import proofs.Link.Restated.RevHops
import proofs.Link.Restated.TopoSet
import proofs.Link.Library.SetOps
import proofs.Link.Library.Lists
import proofs.Link.Library.MapOps
import proofs.Link.Molds.Straight
import proofs.Link.Optimizer.OptBranch
import proofs.Sound.Optimizer.OptDriver

/-!
# `+optimize-once` and `+optimize`: the glue

`+optimize-once` calls the passes; `+optimize` turns it to a fixed point.  Here both with the
passes that have a link as those links state them (`bbTopoC`, `revCfgC`, `removeHopsT`, `removeUselessBranching`) and the
others as FUNCTIONS of the statement: `mid` (`+remove-empty-middle`), `ali` (`+alias`), `tri` (`+trim-trace-hints`),
`dea` (`+remove-dead-code`), `onc` (`+optimize-once`), `swi` (`+switch-chains`).  The bell of the structural trap knows
that `topo` begins with the block 0 (`+bb-topo` returns it so: `bbTopoC_head`), so the trap is stated at `0 :: tt`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

abbrev BlM := TreapMap Hoon.mugF Blob
abbrev RevM := TreapMap Hoon.mugF (List Nat)

/-- `(sy topo)`. -/
def syL (topo : List Nat) : LS := topo.foldl HoonSet.put HoonSet.empty

theorem bbTopoC_head {S : Type} [HoonSet S] {fuel : Nat} {bl : BlM} {t : List Nat} (h : bbTopoC S fuel bl = some t) :
    ∃ tt, t = 0 :: tt := by
  unfold bbTopoC at h
  cases fuel with
  | zero => simp [dfsC] at h
  | succ n =>
    simp only [dfsC, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨b, _, r, _, rfl⟩, rfl⟩ := h
    exact ⟨r.1, rfl⟩

section
variable (mid : BlM → Option (Bool × BlM)) (ali : Nat → BlM → RevM → List Nat → Option (Bool × BlM))
  (tri : BlM → List Nat → RevM → Option BlM) (dea : BlM → List Nat → Option BlM) (fuel : Nat)

/-- The structural trap of `+optimize-once` at `topo = 0 :: tt`. -/
def structG : Nat → BlM → List Nat → RevM → Option ((List Nat × RevM) × BlM)
  | 0, _, _, _ => none
  | n + 1, bl, tt, rev =>
    match removeHopsT LS fuel bl rev (0 :: tt) with
    | none => none
    | some (c1, b1) =>
      match removeUselessBranching b1 with
      | none => none
      | some (c2, b2) =>
        match mid b2 with
        | none => none
        | some (c3, b3) =>
          if (c1 || c2 || c3) = true then
            match bbTopoC LS fuel b3 with
            | some (0 :: t2) => structG n b3 t2 (revCfgC b3 (syL (0 :: t2)))
            | _ => none
          else some ((0 :: tt, rev), b3)

/-- `+optimize-once`. -/
def optOnceG (s : Straight (TreapMap Hoon.mugF)) : Option (Bool × Straight (TreapMap Hoon.mugF)) :=
  match bbTopoC LS fuel s.blocks with
  | some (0 :: tt) =>
    (structG mid fuel fuel s.blocks tt (revCfgC s.blocks (syL (0 :: tt)))).bind fun r =>
    (ali s.nargs r.2 r.1.2 r.1.1).bind fun ra =>
    (tri ra.2 (r.1.1.filter fun o => (HoonMap.get ra.2 o).isSome)
      (revCfgC ra.2 (syL (r.1.1.filter fun o => (HoonMap.get ra.2 o).isSome)))).bind fun bt =>
    (dea bt (r.1.1.filter fun o => (HoonMap.get ra.2 o).isSome).reverse).bind fun bd =>
    (removeHopsT LS fuel bd (revCfgC ra.2 (syL (r.1.1.filter fun o => (HoonMap.get ra.2 o).isSome)))
      (r.1.1.filter fun o => (HoonMap.get ra.2 o).isSome)).bind fun r1 =>
    (removeUselessBranching r1.2).bind fun r2 =>
    (mid r2.2).map fun r3 => (ra.1 || r1.1 || r2.1 || r3.1, ⟨s.need, s.nargs, r3.2⟩)
  | _ => none

/-- `+optimize-once` where it returns: the values of its calls, in their order. -/
theorem optOnceG_cases {nd : NeedOrd} {na : Nat} {bl : BlM} {r : Bool × Straight (TreapMap Hoon.mugF)}
    (h : optOnceG mid ali tri dea fuel ⟨nd, na, bl⟩ = some r) :
    ∃ tt topo rev b1 f b2 bt bd c1 b3 c2 b4 c3 b5,
      bbTopoC LS fuel bl = some (0 :: tt) ∧
      structG mid fuel fuel bl tt (revCfgC bl (syL (0 :: tt))) = some ((topo, rev), b1) ∧
      ali na b1 rev topo = some (f, b2) ∧
      tri b2 (topo.filter fun o => (HoonMap.get b2 o).isSome)
        (revCfgC b2 (syL (topo.filter fun o => (HoonMap.get b2 o).isSome))) = some bt ∧
      dea bt (topo.filter fun o => (HoonMap.get b2 o).isSome).reverse = some bd ∧
      removeHopsT LS fuel bd (revCfgC b2 (syL (topo.filter fun o => (HoonMap.get b2 o).isSome)))
        (topo.filter fun o => (HoonMap.get b2 o).isSome) = some (c1, b3) ∧
      removeUselessBranching b3 = some (c2, b4) ∧ mid b4 = some (c3, b5) ∧
      r = (f || c1 || c2 || c3, ⟨nd, na, b5⟩) := by
  unfold optOnceG at h
  split at h
  · rename_i tt ht
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨⟨topo, rev⟩, b1⟩, h1, ⟨f, b2⟩, h2, bt, h3, bd, h4, ⟨c1, b3⟩, h5, ⟨c2, b4⟩, h6, ⟨c3, b5⟩, h7, rfl⟩ := h
    exact ⟨tt, topo, rev, b1, f, b2, bt, bd, c1, b3, c2, b4, c3, b5, ht, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  · cases h

end

/-- The loop of `+optimize-ssa`. -/
def optLoopG (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF))) :
    Nat → Straight (TreapMap Hoon.mugF) → Option (Straight (TreapMap Hoon.mugF))
  | 0, _ => none
  | n + 1, s =>
    match onc s with
    | none => none
    | some (true, s2) => optLoopG onc n s2
    | some (false, s2) => some s2

/-- The final pass is run only after worker arguments have been pruned. -/
def finishG (swi : BlM → Option BlM) (s : Straight (TreapMap Hoon.mugF)) :
    Option (Straight (TreapMap Hoon.mugF)) :=
  (swi s.blocks).map fun b => ⟨s.need, s.nargs, b⟩

/-- Composition on an untrimmed straight. -/
def optimizeG (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF)))
    (swi : BlM → Option BlM) (fuel : Nat) (s : Straight (TreapMap Hoon.mugF)) : Option (Straight (TreapMap Hoon.mugF)) :=
  (optLoopG onc fuel s).bind fun s2 => (swi s2.blocks).map fun b => ⟨s2.need, s2.nargs, b⟩

/-- `topo` opened at its head, the block 0. -/
theorem topo_open (l : List Nat) : listNoun A (0 :: l) = C (A 0) (listNoun A l) := rfl

/-- `+silt` on the list of `(sy topo)`. -/
theorem sy_link (lib : Lib) (l : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.silt.battery (C (listNoun A l) Pill.layer2)) Pill.silt.battery
      = some (Tone.zero (HoonSet.toNoun (syL l))) := siltLS_link lib l gul tr

/-- `+silt` on a list opened at its head. -/
theorem sy_cons_link (lib : Lib) (o : Nat) (l : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.silt.battery (C (C (A o) (listNoun A l)) Pill.layer2)) Pill.silt.battery
      = some (Tone.zero (HoonSet.toNoun (syL (o :: l)))) := siltLS_link lib (o :: l) gul tr

end Link
end Formalization
