import lemmas.Compiler.BakeCut
import lemmas.Compiler.PokeLinkRestNew
import lemmas.Compiler.PokeLinkLoopRun
import lemmas.Compiler.CompStraightCore
import lemmas.Compiler.CompSccGate

/-!
# `+bake-graph`, linked piece by piece (track P)

The pill's `+bake-graph` against the model `bakeGraph` (`Ska/BakeGraph.lean`),
on the cut of `Compiler/BakeCut.lean`.  Each piece is its own lemma against
the model's function:

* `bg_pkGate`: the gate of the `~(rep in ..)` of `pick` is `pickGate`;
* `bg_pick`: the gate `pick`, built by the gate of `+bake-graph` on any
  sample whose `vars` is the noun of a jug, is `pick`;
* `nmBat_run`, `nm_run`: `+norm-sock` is `normSockH`;
* `bg_res`: the gate `res` of the final pass is `bakeRes`.

What is not linked yet is listed in README Gaps 23 and LEDGER 10.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## `pick` -/

/-- **The gate of the `~(rep in ..)` of `pick`** on a variant `v` and the
best so far, in the gate `pick` slammed on `[c k]`: `pickGate`. -/
theorem bg_pkGate (X cN gb sam : Noun) (k : Sock) (v : Bell) (best : Option Bell) :
    nock (C bgPkGB (C (C v.toNoun (unitNoun Bell.toNoun best)) (C X (C (C cN k.toNoun) (C gb (C sam ana))))))
      bgPkGB = (pickGate k (some best) v).map (unitNoun Bell.toNoun) := by
  rw [bgPkGB_eq, bgPgFit_eq, bgPgMore_eq]
  unfold pickGate
  cases h1 : So.huge v.less k with
  | none =>
    simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
      so_huge_gate, Bell.toNoun, h1]
  | some b1 =>
    cases b1 with
    | false =>
      simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
        so_huge_gate, Bell.toNoun, h1, loob]
    | true =>
      cases best with
      | none =>
        simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
          so_huge_gate, Bell.toNoun, h1, loob, unitNoun]
      | some u =>
        cases h2 : So.huge u.less v.less with
        | none =>
          simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
            so_huge_gate, Bell.toNoun, h1, h2, loob, unitNoun]
        | some b2 =>
          cases b2 <;>
          simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
            so_huge_gate, Bell.toNoun, h1, h2, loob, unitNoun]

/-- A fold of a gate that may crash, over an accumulator that may have
crashed, is the monadic fold. -/
theorem foldl_bind_eq_foldlM {α σ : Type} (g : σ → α → Option σ) :
    ∀ (l : List α) (s : σ), l.foldl (fun acc x => acc.bind fun s => g s x) (some s) = l.foldlM g s
  | [], _ => rfl
  | x :: l, s => by
    simp only [List.foldl_cons, List.foldlM_cons, Option.bind_some]
    cases h : g s x with
    | none =>
      simp only [Option.bind_none, Option.bind_eq_bind]
      induction l with
      | nil => rfl
      | cons y l ih => simpa using ih
    | some t => simpa using foldl_bind_eq_foldlM g l t

/-- The set under `c` in the noun of a jug: the noun of `gut .. ~`. -/
theorem jug_getF (vars : FinMap Bell (FinMap Bell Unit)) (c : Bell) :
    unUnit (unitNoun FinMap.setNoun (FinMap.get vars c)) = (Treap.gut vars c Treap.empty : FinMap Bell Unit).setNoun := by
  have e : (Treap.gut vars c Treap.empty : FinMap Bell Unit) = (FinMap.get vars c).getD FinMap.empty := rfl
  rw [e]
  cases FinMap.get vars c with
  | none => simp [unitNoun, unUnit, FinMap.setNoun_empty]
  | some s => simp [unitNoun, unUnit]

set_option maxHeartbeats 1000000 in
/-- **The gate `pick`** of `+bake-graph`, slammed on a code bell `c` and a
subject `k`, in the gate of `+bake-graph` on a sample whose `vars` is the
noun of the jug: `pick`. -/
theorem bg_pick (gb rootN datN jetN : Noun) (vars : FinMap Bell (FinMap Bell Unit)) (c : Bell) (k : Sock) :
    nock (C bgPickBat (C (C c.toNoun k.toNoun)
        (C gb (C (C rootN (C datN (C jetN (vars.toNoun FinMap.setNoun)))) ana)))) bgPickBat
      = (Bake.pick vars c k).map (unitNoun Bell.toNoun) := by
  have hget := ju_get_gate (mug := mugF) layer2 juIn_layer2 ju.battery (TKey.enc c)
    (vars.toNoun FinMap.setNoun) _ (FinMap.getF_toNoun FinMap.setNoun vars c)
  rw [jug_getF] at hget
  have hrep := rep_gate_list (fun v : Bell => TKey.enc v) (unitNoun Bell.toNoun)
    (fun v best => pickGate k (some best) v) in.battery layer2 bgPkGB
    (C (C (A 1) (A 0)) (C (A 0) (A 0)))
    (C bgPickBat (C (C c.toNoun k.toNoun) (C gb (C (C rootN (C datN (C jetN (vars.toNoun FinMap.setNoun)))) ana))))
    (Treap.gut vars c Treap.empty : FinMap Bell Unit).setNoun
    (Tree.of_isSet (FinMap.isSet_setNoun _))
    ((FinMap.rap (Treap.gut vars c Treap.empty : FinMap Bell Unit)).map Prod.fst)
    (by rw [FinMap.preorder_setNoun', List.map_map]; rfl) none
    (fun v _ best => bg_pkGate _ _ _ _ k v best)
  unfold Bake.pick
  rw [congrArg (nock (C bgPickBat _)) bgPickBat_eq, bgPkFit_eq, bgPkDoor_eq, bgPkGet_eq]
  have hfold : ((Treap.rap (Treap.gut vars c Treap.empty : FinMap Bell Unit)).map Prod.fst).foldl (pickGate k) (some none)
      = ((FinMap.rap (Treap.gut vars c Treap.empty : FinMap Bell Unit)).map Prod.fst).foldlM
          (fun best v => pickGate k (some best) v) none := by
    rw [← foldl_bind_eq_foldlM]
    congr 1
  rw [hfold]
  have hc : (TKey.enc c : Noun) = c.toNoun := rfl
  rw [hc] at hget
  cases h1 : So.huge c.less k with
  | none =>
    simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
      so_huge_gate, Bell.toNoun, h1]
  | some b1 =>
    cases b1 with
    | false =>
      simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
        so_huge_gate, Bell.toNoun, h1, loob, unitNoun]
    | true =>
      simp only [unitNoun] at hrep
      simp [nock_exec, knit_anno.lib.arm_at, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm,
        so_huge_gate, h1, loob, ana_l2, in_arm, in.arm_at, in.rep.arm_at, rep_arm, ju_arm, ju.arm_at,
        ju.get.arm_at, ju_get_arm, hget, hrep]

/-! ## `+norm-sock` -/

/-- **`+norm-sock` on a sock that is a cell is `normCD`**, a crash where a
cell of the cape lies over an atom: induction on the cape, the two recursive
calls on the halves (the `~+` is a hint). -/
theorem nmBat_mk (X : Noun) : ∀ (c : Cape) (d : Noun),
    nock (C nmBat (C (C c.toNoun d) X)) nmBat = (Bake.normCD c d).map fun p => C p.1.toNoun p.2
  | Cape.yes, d => by
    rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.no, d => by
    rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.cell c1 c2, Noun.atom a => by
    rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Cape.toNoun, Bake.normCD]
  | Cape.cell c1 c2, Noun.cell d1 d2 => by
    have e1 := nmBat_mk X c1 d1
    have e2 := nmBat_mk X c2 d2
    rw [congrArg (nock (C nmBat _)) nmBat_eq]
    rcases h1 : Bake.normCD c1 d1 with _ | ⟨cl, dl⟩
    · rw [h1] at e1
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, h1]
    rcases h2 : Bake.normCD c2 d2 with _ | ⟨cr, dr⟩
    · rw [h1] at e1; rw [h2] at e2
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, e2, h1, h2]
    rw [h1] at e1; rw [h2] at e2
    rcases cl with _ | _ | ⟨_, _⟩ <;> rcases cr with _ | _ | ⟨_, _⟩ <;>
      simp [nock_exec, Cape.toNoun, Bake.normCD, e1, e2, h1, h2]

/-- **The gate `+norm-sock`** slammed on a sock, in any context: `normSockH`. -/
theorem nmBat_run (X : Noun) (s : Sock) :
    nock (C nmBat (C s.toNoun X)) nmBat = (normSockH s).map Sock.toNoun := by
  cases s with
  | void => rw [congrArg (nock (C nmBat _)) nmBat_eq]; simp [nock_exec, Sock.toNoun, normSockH, Tag.void]
  | mk c d =>
    simp only [Sock.toNoun, normSockH, Option.map_map]
    rw [nmBat_mk]
    rfl

/-- The arm `+norm-sock` builds its gate (under `~%`). -/
theorem nm_arm (c : Noun) : nock c nmArm = some (C nmBat (C (C (A 1) (A 0)) c)) := by
  rw [nmArm_eq]; simp [nock_exec]

end Compiler
end Formalization
