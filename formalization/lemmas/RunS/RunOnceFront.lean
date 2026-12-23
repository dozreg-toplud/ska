import lemmas.RunS.RunOnceSplit

/-! # (RAW-ONCE) across `+split` and `+into` (track RN1, run 47, 2026-12-23)

The site side of the clause (ONCE) at `+split` and `+into`: the raw blocks behind the walk define a register at
one place.  From track W's `split_once` / `into_once` (`RunOnceSplit.lean`, the form `FrontO`: ops in front of
the old blocks, each destination once) and (ONCE) of the goal: no block of the state defines a register of the
need, nor a register at or above `re-gen`.

* `RawOnceB.ofFrontO`: the step.
* `split_rawOnce`, `into_rawOnce`: the hypothesis `hO` of `split_shape` (`RunSplitSoft.lean`) and `into_shape`
  (`RunIntoSoft.lean`), which sit below `RunOnceSplit.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- Ops in front of the old blocks in the form `FrontO`, with destinations that no block of the state defines. -/
theorem RawOnceB.ofFrontO {D : Nat → Prop} {s s' : GenSf TM} (h : RawOnceB s) (hf : FrontO D s.g s'.g)
    (hD : ∀ d, D d → ∀ o b, HoonMap.get s.g.blocks o = some b → d ∉ Opt.blockDefs b) : RawOnceB s' := by
  obtain ⟨K, hb, n, c, d⟩ := hf
  exact h.prep (K := K) hb (fun o _ => ⟨n o, fun r hr => hD r (d o r hr)⟩) (fun o o' r _ _ => c o o' r)

/-- **(RAW-ONCE) behind `+split`.** -/
theorem split_rawOnce {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) (hO : RawOnceB s) : RawOnceB s' := by
  have h1 : RawOnceB (hopS s nex.th) := hO.emitS (blkOnceB_nil _ _) (defFresh_nil _)
  have hf : DefFresh (hopS s nex.th) (lazyRegs nex.laz) :=
    G.defFresh.emitS (fun r _ hm => by simp [Opt.blockDefs] at hm)
  exact h1.ofFrontO (split_once h hok G hkeys hSP).2 (fun d hd => hf d hd.1)

/-- **(RAW-ONCE) behind `+into`.** -/
theorem into_rawOnce {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) (hO : RawOnceB s) : RawOnceB s' := by
  have h1 : RawOnceB (hopS s nex.th) := hO.emitS (blkOnceB_nil _ _) (defFresh_nil _)
  have hf : DefFresh (hopS s nex.th) (lazyRegs nex.laz) :=
    G.defFresh.emitS (fun r _ hm => by simp [Opt.blockDefs] at hm)
  refine h1.ofFrontO (into_once h hok G hkeys hSP).2 (fun d hd o' b hb => ?_)
  rcases hd.1 with h' | h'
  · exact hf d h' o' b hb
  · exact ((hok.defFresh (l := [d]) (by intro r hr; rw [List.mem_singleton.1 hr]; exact h')).emitS
      (b := ⟨[], [], Termin.hop nex.th⟩) (fun r _ hm => by simp [Opt.blockDefs] at hm)) d
      (List.mem_singleton_self _) o' b hb

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.split_rawOnce
#print axioms Formalization.SkaModel.RunSpec.into_rawOnce
