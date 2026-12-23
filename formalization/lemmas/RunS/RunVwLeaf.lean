import lemmas.RunS.RunVwComb

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view clauses at the leaf steps of the walk (track VL, run one, 2026-12-23)

What the leaf steps (`%1`, `%0`, ..) pay the field `vw` of `Post` / `PostN0` with, beside the combinators of
`RunVwComb.lean` (track V):

* **`VwF.same`**: a step toward a flat goal that changes no block and hands back a head of the goal with no
  need (`[%1 0]` / `[%1 1]` toward `%pick`).
* **`VwN.viewEq`**: a step toward a goal with a need whose view behind IS the view before, with another list of
  entries (`[%0 ax]`: `+soft-from` names the soft labels of the entries anew, `+from` wraps the needs).
* `ownF`, `softF`, `entOwnL_flat`, `entSoftL_flat`, `ownF_pair`, `softF_pair`, **`viewE_entsEq`**: the view of two
  lists of entries that agree entry by entry (the same registers, the same head block of the soft call, the same
  block for an entry at a block) is the same view.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. A flat goal, the view the same -/

/-- **A step toward a flat goal with the heads `H` that leaves the blocks, the proxies, the calls and the soft
labels as they are and hands back a head of the goal with no need** (`[%1 0]`, `[%1 1]` toward `[%pick z o]`). -/
theorem VwF.same {s s' : GenSf TM} {H : List Nat} {t : Jmp} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) (ht : t.there ∈ H) :
    VwF s s' H ⟨ofSure Sure.bunt, t⟩ := by
  have hV : ∀ ents, viewE ents s' = viewE ents s := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F _ => ?_, fun F X _ _ _ hND hNS => ?_, fun F _ _ h0 => ?_⟩
  · show LiveRel (viewE F s) (viewE F s') H [] [t.there] []
    exact LiveRel.sameView (hV _) (fun h' hh' => by rw [List.mem_singleton.1 hh']; exact ht)
      (fun _ h => by cases h)
  · show ArgND (viewE F s') ∧ ArgNS (viewE F s') t.there X
    rw [hV]
    exact ⟨hND, hNS _ ht⟩
  · show SrcNDv (viewE F s') s'
    rw [hV]
    exact SrcNDv.eq hc hso h0

/-! ## 2. A goal with a need, the view the same under another list of entries -/

/-- **A step toward `[%next laz th]` whose view behind is the view before** (for every list of entries in flight
that the law admits), handing back the goal's target with the registers of the goal's sure need. -/
theorem VwN.viewEq {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS}
    (hth : nex.th.there = th.there) (hsu : flattenNeed nex.laz.sure.ned = flattenNeed laz.sure.ned)
    (hc : sb.g.cond = sa.g.cond) (hso : sb.soft = sa.soft)
    (hV : ∀ F, FlightOK sa F → FlightApart sa laz F →
      viewE (nex.laz.ents ++ F) sb = viewE (laz.ents ++ F) sa) : VwN sa sb laz th nex := by
  refine ⟨fun F hF hA => ?_, fun F X hF hA _ _ hND hNS => ?_, fun F hF hA _ h0 => ?_⟩
  · have e := hV F hF hA
    exact LiveRel.same (fun k r h => by rw [e] at h; exact h)
      (fun h' hh' => by rw [List.mem_singleton.1 hh', hth]; exact List.mem_singleton.2 rfl)
      (fun r hr => by rw [hsu]; exact hr)
  · show ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)
    rw [hV F hF hA, hth, hsu]
    exact ⟨hND, hNS⟩
  · show SrcNDv (viewE (nex.laz.ents ++ F) sb) sb
    rw [hV F hF hA]
    exact SrcNDv.eq hc hso h0

/-! ## 3. Two lists of entries with the same fills -/

theorem filter_flatMap_ite {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ l : List α, (l.filter p).flatMap f = l.flatMap (fun a => if p a = true then f a else [])
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.flatMap_cons]
    by_cases h : p a = true
    · rw [if_pos h, if_pos h, List.flatMap_cons, filter_flatMap_ite p f l]
    · rw [if_neg h, if_neg h, filter_flatMap_ite p f l]
      rfl

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The fill of one entry in front of the block `k`. -/
def ownF (s : GenSf TM) (k : Nat) (e : LazyEnt LS) : List Nat :=
  if (softHome s e.o == Option.none && e.o == k) = true then flattenNeed e.sure.ned else []

/-- The fill of one entry at the end of the head block `k`. -/
def softF (s : GenSf TM) (k : Nat) (e : LazyEnt LS) : List Nat :=
  if (softHome s e.o == some k) = true then flattenNeed e.sure.ned else []

theorem entOwnL_flat (ents : List (LazyEnt LS)) (s : GenSf TM) (k : Nat) :
    entOwnL ents s k = ents.flatMap (ownF s k) :=
  filter_flatMap_ite _ _ ents

theorem entSoftL_flat (ents : List (LazyEnt LS)) (s : GenSf TM) (k : Nat) :
    entSoftL ents s k = ents.flatMap (softF s k) :=
  filter_flatMap_ite _ _ ents

/-- Two entries with the same registers, the same head block of the soft call, and (when at a block) the same
block have the same fill in front of every block. -/
theorem ownF_pair {s s' : GenSf TM} {e e' : LazyEnt LS} (h1 : softHome s' e'.o = softHome s e.o)
    (h2 : softHome s e.o = Option.none → e'.o = e.o)
    (h3 : flattenNeed e'.sure.ned = flattenNeed e.sure.ned) (k : Nat) : ownF s' k e' = ownF s k e := by
  unfold ownF
  rw [h1, h3]
  cases hh : softHome s e.o with
  | none => rw [h2 hh]
  | some x => simp

/-- Two entries with the same registers and the same head block of the soft call have the same fill at the end
of every head block. -/
theorem softF_pair {s s' : GenSf TM} {e e' : LazyEnt LS} (h1 : softHome s' e'.o = softHome s e.o)
    (h3 : flattenNeed e'.sure.ned = flattenNeed e.sure.ned) (k : Nat) : softF s' k e' = softF s k e := by
  unfold softF
  rw [h1, h3]

/-- **The view of two lists of entries with the same fills at every block**, beside entries in flight whose soft
labels read the same: the same view. -/
theorem viewE_entsEq {ents ents' F : List (LazyEnt LS)} {s s' : GenSf TM} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hown : ∀ k, ents'.flatMap (ownF s' k) = ents.flatMap (ownF s k))
    (hsoft : ∀ k, ents'.flatMap (softF s' k) = ents.flatMap (softF s k))
    (hF : ∀ e ∈ F, softHome s' e.o = softHome s e.o) :
    viewE (ents' ++ F) s' = viewE (ents ++ F) s := by
  funext k
  by_cases hk : k = 0
  · rw [hk, viewE_zero, viewE_zero]
  · have f1 : F.flatMap (ownF s' k) = F.flatMap (ownF s k) :=
      flatMap_congr_mem (fun e he => ownF_pair (hF e he) (fun _ => rfl) rfl k)
    have f2 : F.flatMap (softF s' k) = F.flatMap (softF s k) :=
      flatMap_congr_mem (fun e he => softF_pair (hF e he) rfl k)
    have e1 : entOwnL (ents' ++ F) s' k = entOwnL (ents ++ F) s k := by
      rw [entOwnL_flat, entOwnL_flat, List.flatMap_append, List.flatMap_append, hown k, f1]
    have e2 : entSoftL (ents' ++ F) s' k = entSoftL (ents ++ F) s k := by
      rw [entSoftL_flat, entSoftL_flat, List.flatMap_append, List.flatMap_append, hsoft k, f2]
    rw [viewE_ne _ s' hk, viewE_ne _ s hk, hbl, hc, hso, e1, e2]

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.VwF.same
#print axioms Formalization.SkaModel.Total.VwN.viewEq
#print axioms Formalization.SkaModel.Total.viewE_entsEq
