import proofs.Link.State.Molds

/-!
# The gate `hot` of `+inlined` and of `+rets-scc`

One bell (`s6/inlined/$/^0/$`): `|=(c=bell ?=(^ (biff (~(get by call.cole.jets.long-ska) c) ~(get by jets-hot))))`.
`inlHotF` is the gate as the Nock computes it on a `jets-hot` that is `~`; `inlHotF_eq`: it is `|`.  They stand in
a file of their own, on the encoders of the state only, apart from `proofs/Link/Compile/Inlined.lean` and
`proofs/Link/Support/CacheForm.lean`, so that the second facts of `+rets-scc` do not wait for the files under
`proofs/Sound` (`hotBind_empty` is `bind_hot_empty` of `CacheForm.lean` under a name of its own for that reason).
-/

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.Compiler Formalization.SkaModel.Total

/-- The `biff` over the empty map of hot jets. -/
theorem hotBind_empty (o : Option Ring) :
    o.bind (fun r => Treap.get (Treap.empty : FinMap Noun NeedOrd) r.toNoun) = none := by
  cases o
  · rfl
  · exact Treap.get_empty _

/-- **The gate `hot`**, with `jets-hot` the empty map: the `+biff` of `get:by` on `call.cole` and `get:by` on the
empty map. -/
noncomputable def inlHotF (callm : FinMap Bell Ring) (c : Bell) : Bool :=
  ((Treap.get callm c).bind (fun r => Treap.get (Treap.empty : FinMap Noun NeedOrd) r.toNoun)).isSome

/-- The gate `hot` is `|` on a `jets-hot` that is `~`. -/
theorem inlHotF_eq (callm : FinMap Bell Ring) (c : Bell) : inlHotF callm c = false := by
  unfold inlHotF
  rw [hotBind_empty]
  rfl

end Formalization.Link
