import lemmas.Link.Lib.All
import lemmas.Ska.PokeJets

/-!
# The bell-keyed graph of `+reverse-bell-graph` (helper k2)

    ++  reverse-bell-graph
      |=  g=(jug bell bell)
      %-  ~(rep by g)
      |=  [[m=bell cs=(set bell)] acc=(jug bell bell)]
      (~(rep in cs) |=([c=bell acc=_acc] (~(put ju acc) c m)))

The models of its two gates, the two folds as `foldlM` (the form of the links `repByT_l2`, `repIn_l2`), and `+put:ju` with
the encoders written at `Bell` and `FinMap`, as a run has them.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Jets Compiler

/-- The inner gate: `(~(put ju acc) c m)`. -/
noncomputable def revPut (m c : Bell) (acc : FinMap Bell (FinMap Bell Unit)) : FinMap Bell (FinMap Bell Unit) := putJu acc c m

/-- The outer gate: the callees `cs` of `m`, each with `m` put among its callers. -/
noncomputable def revStep (m : Bell) (cs : FinMap Bell Unit) (acc : FinMap Bell (FinMap Bell Unit)) :
    FinMap Bell (FinMap Bell Unit) :=
  (Treap.rap cs).foldl (fun acc c => putJu acc c.1 m) acc

/-- A fold as a `foldlM` whose step never fails. -/
theorem foldlM_total {α σ : Type} (f : σ → α → σ) : ∀ (L : List α) (s : σ),
    L.foldlM (fun s p => some (f s p)) s = some (L.foldl f s)
  | [], _ => rfl
  | a :: L, s => by simp [List.foldlM_cons, foldlM_total f L]

theorem revStep_fold (m : Bell) (cs : FinMap Bell Unit) (acc : FinMap Bell (FinMap Bell Unit)) :
    (Treap.rap cs).foldlM (fun s p => some (revPut m p.1 s)) acc = some (revStep m cs acc) :=
  foldlM_total (fun s (p : Bell × Unit) => revPut m p.1 s) _ _

theorem reverseGraph_fold (g : FinMap Bell (FinMap Bell Unit)) :
    (Treap.rap g).foldlM (fun s p => some (revStep p.1 p.2 s)) (Treap.empty : FinMap Bell (FinMap Bell Unit))
      = some (reverseGraph g) :=
  foldlM_total (fun s (p : Bell × FinMap Bell Unit) => revStep p.1 p.2 s) _ _

/-- **`+put:ju`** on a jug of bells. -/
theorem putJu_bell (lib : Lib) (a : FinMap Bell (FinMap Bell Unit)) (k v : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.put.battery (C (C k.toNoun v.toNoun) (C ju.battery (C (FinMap.toNoun FinMap.setNoun a) layer2))))
      ju.put.battery = some (Tone.zero (FinMap.toNoun FinMap.setNoun (putJu a k v))) :=
  putJuT_l2 lib a k v gul tr

end Link
end Formalization

#print axioms Formalization.Link.revStep_fold
#print axioms Formalization.Link.reverseGraph_fold
#print axioms Formalization.Link.putJu_bell
