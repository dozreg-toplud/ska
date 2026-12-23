import lemmas.Link.Mold.LookSet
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

/-! ## The bunt of the mold `bell` in the sample of the inner gate

The gate `|=([c=bell acc=_acc] ..)` is built with the bunt of `bell`, which the Nock makes by the mold `+$  bell` on its
own default sample `[[1 0] 0 0]`; `+rep:in` overwrites it.  What is needed is that the mold returns. -/

/-- The Nock of `+$  bell` (`Pill.ident_mold.battery`), written out. -/
def bellMold : Noun := C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 11) (C (A 0) (A 7)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

/-- The arm of `+$  sock`, written out. -/
def sockArm : Noun := C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 0) (A 13))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 1) (A 1684631414)))) (C (C (A 1) (A 1684631414)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1))))

/-- The arm of `+$  cape`, written out. -/
def capeArm : Noun := C (A 8) (C (C (A 1) (A 1)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) (C (A 0) (A 0))))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1))))

/-- `[[1 0] 0 0]`. -/
abbrev bellBunt : Noun := C (C (A 1) (A 0)) (C (A 0) (A 0))

theorem bellMold_eq : ident_mold.battery = bellMold := by kernel_rfl

theorem bell_bunt_nock {y z : Noun} (hy : slot? 7 y = some z) (h10 : slot? 10 z = some capeArm)
    (h11 : slot? 11 z = some sockArm) : nock (C bellMold (C bellBunt y)) bellMold = some bellBunt := by
  simp [nock_exec, bellMold, sockArm, capeArm, hy, h10, h11]

/-- **The bunt of `bell`**, from the two arms of the core at slot 15 of `ctx` (slot 7 of its slot 3). -/
theorem bell_bunt (lib : Lib) {ctx z z2 : Noun} (hc : slot? 15 ctx = some z) (h11 : slot? 11 z = some sockArm)
    (hc' : slot? 15 ctx = some z2) (h10 : slot? 10 z2 = some capeArm) :
    ∃ y, slot? 3 ctx = some y ∧ ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C ident_mold.battery (C bellBunt y)) ident_mold.battery = some (Tone.zero bellBunt) := by
  obtain rfl : z = z2 := by rw [hc] at hc'; exact Option.some.inj hc'
  rcases ctx with _ | ⟨a, y⟩
  · simp [nock_exec] at hc
  · refine ⟨y, by simp [nock_exec], fun gul tr => ?_⟩
    have hy : slot? 7 y = some z := by
      rcases y with _ | ⟨b, _ | ⟨c, d⟩⟩ <;> simp_all [nock_exec]
    rw [bellMold_eq]
    exact minkR_of_nock lib gul tr (bell_bunt_nock hy h10 h11)

/-- The empty jug, as the bunt of the accumulator. -/
theorem jug_empty_noun : FinMap.toNoun FinMap.setNoun (Treap.empty : FinMap Bell (FinMap Bell Unit)) = A 0 := by
  show (FinMap.empty : FinMap Bell (FinMap Bell Unit)).toNoun FinMap.setNoun = A 0
  unfold FinMap.toNoun
  generalize (FinMap.empty : FinMap Bell (FinMap Bell Unit)).supp = l
  induction l with
  | nil => rfl
  | cons k l ih => simpa [List.foldl, FinMap.step, FinMap.empty] using ih

end Link
end Formalization

#print axioms Formalization.Link.revStep_fold
#print axioms Formalization.Link.reverseGraph_fold
#print axioms Formalization.Link.putJu_bell
#print axioms Formalization.Link.bell_bunt
#print axioms Formalization.Link.jug_empty_noun
