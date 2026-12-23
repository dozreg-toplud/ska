import lemmas.Link.Drv.Class

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The folds of a class with the members done so far in the invariant (track DRV, run four)

`armGrowK_foldlM` (`GrowK.lean`) and `armGrowK_final` (`Class.lean`) take the Nock's side between two steps as a
predicate of the model's state and the cache.  The Nock's side of a roll of `+compile-scc-in` is a statement about
the members the roll has been to ("the gate folded over them took the first accumulator here"), and the model's
state does not name them: a member that a `%must` sweep skips leaves the state as it was.  So the invariant gets
the list of the members done:

* **`armGrowK_foldlM_ix`**: the fold over `full`, the invariant `I pre x c` at the split `full = pre ++ rest`;
  a step at `full = p ++ b :: q` takes `I p` to `I (p ++ [b])`; the fold ends in `I full`.
* **`armGrowK_final_ix`**: the final pass with `IF pre`.
* **`armGrowK_alone`**: the compile of a class alone (`Drv.alone`, Hoon 3486: one member that does not call
  itself), which is the final pass at `keep` `|` from the empty tables (Hoon 3655).

Everything here is about functions and options, as in `GrowK.lean`: no Nock.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-- **A fold whose every step is an arm's theorem is one, the invariant reading the items done.** -/
theorem armGrowK_foldlM_ix {ε τ β κ ι : Type} {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop}
    {E : κ → ε} {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) (step : ε → τ → β → Option τ) (V : ε)
    (full : List β) (I : List β → τ → κ → Prop) :
    ∀ (l pre : List β), full = pre ++ l →
      (∀ b ∈ l, MonoK Le (fun e x => step e x b)) →
      (∀ p b q, full = p ++ b :: q → ∀ x y c, step V x b = some y → P c → I p x c →
        ArmGrowK R P E B (fun e x => step e x b) x c y (I (p ++ [b]) y)) →
      ∀ (x y : τ) (c : κ), l.foldlM (step V) x = some y → P c → I pre x c →
        ArmGrowK R P E B (fun e x => l.foldlM (step e) x) x c y (I full y)
  | [], pre, hf, _, _, x, y, c, h, hP, hI => by
    cases h
    rw [List.append_nil] at hf
    rw [hf]
    exact armGrowK_const L hP rfl hI
  | b :: l, pre, hf, hm, hs, x, y, c, h, hP, hI => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp h
    have h1 := hs pre b l hf x z c hz hP hI
    have h2 := armGrowK_bind L (hm b List.mem_cons_self) h1 (fun c1 hP1 hI1 =>
      armGrowK_foldlM_ix L step V full I l (pre ++ [b]) (by rw [hf, List.append_assoc]; rfl)
        (fun b hb => hm b (List.mem_cons_of_mem _ hb)) hs z y c1 hy hP1 hI1)
    refine h2.congr fun e => ?_
    simp only [List.foldlM_cons, Option.bind_eq_bind]

section ClassPre

variable {κ : Type} {R : κ → List Bell → κ → Prop} {P : κ → Prop} {E : κ → Drv.Cache}
  {B : List Bell → κ → Drv.Cache → Prop} {T : Drv.Tab} {scc X order : List Bell}

/-- **The final pass, the invariant reading the members compiled.** -/
theorem armGrowK_final_ix (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X) (V : Drv.Cache)
    (IF : List Bell → EFin → κ → Prop) (keep : Bool)
    (hF : ∀ p b q, scc = p ++ b :: q → ∀ x y c, finalOneE T scc keep V x b = some y → P c → IF p x c →
      ArmGrowK R P E B (fun C x => finalOneE T scc keep C x b) x c y (IF (p ++ [b]) y))
    (x : ESw) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) (c : κ) (h : finalE T scc keep V x = some r)
    (hP : P c) (hI : IF [] (x.1, [], x.2) c) :
    ArmGrowK R P E B (fun C x => finalE T scc keep C x) x c r
      (fun c' => ∃ y, IF scc y c' ∧ r = (y.2.1, y.2.2)) := by
  have h' : (scc.foldlM (finalOneE T scc keep V) (x.1, [], x.2)).map (fun r => (r.2.1, r.2.2)) = some r := h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h'
  have h1 := armGrowK_foldlM_ix L (fun C x b => finalOneE T scc keep C x b) V scc IF scc [] rfl
    (fun b hb => finalOneE_mono hsub hb) hF (x.1, [], x.2) y c hy hP hI
  have h2 := (h1.map (fun r : EFin => (r.2.1, r.2.2))).run (run' := fun c' => ∃ y', IF scc y' c' ∧
    (y.2.1, y.2.2) = (y'.2.1, y'.2.2)) (fun c' _ hc' => ⟨y, hc', rfl⟩)
  exact (ArmGrowK.pre (g := x) (fun x : ESw => ((x.1, [], x.2) : EFin)) h2).congr (fun e => rfl)

/-- **The compile of a class alone** (Hoon 3486, 3655): the final pass at `keep` `|` from the empty tables.  `IF`
is the Nock's side in the roll of `final`, `IEnd` at the end; `g7` is the Nock behind the roll (Hoon 3649, 3650). -/
theorem armGrowK_alone (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X) (V : Drv.Cache) (fuel : Nat)
    (ha : Drv.alone T scc = true) (IF : List Bell → EFin → κ → Prop)
    (IEnd : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd → κ → Prop)
    (hF : ∀ p b q, scc = p ++ b :: q → ∀ x y c, finalOneE T scc false V x b = some y → P c → IF p x c →
      ArmGrowK R P E B (fun C x => finalOneE T scc false C x b) x c y (IF (p ++ [b]) y))
    (g7 : ∀ y c, P c → IF scc y c → IEnd (y.2.1, y.2.2) c)
    (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) (c : κ) (h : sccE T fuel scc order V = some r) (hP : P c)
    (h0 : IF [] ([], [], []) c) :
    ArmGrowK R P E B (fun C (_ : Unit) => sccE T fuel scc order C) () c r (IEnd r) := by
  unfold sccE at h
  rw [if_pos ha] at h
  have h1 := (armGrowK_final_ix L hsub V IF false hF ([], []) r c h hP h0).run
    (run' := IEnd r) (fun c' hP' hc' => by
      obtain ⟨y, hy, e⟩ := hc'
      rw [e]
      exact g7 y c' hP' hy)
  refine (ArmGrowK.pre (g := ()) (fun _ : Unit => (([], []) : ESw)) h1).congr (fun e => ?_)
  try dsimp only
  unfold sccE
  rw [if_pos ha]

end ClassPre

end Formalization.Link

#print axioms Formalization.Link.armGrowK_foldlM_ix
#print axioms Formalization.Link.armGrowK_final_ix
#print axioms Formalization.Link.armGrowK_alone
