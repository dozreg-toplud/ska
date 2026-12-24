module

public import lemmas.Hoon.PutBy
import all lemmas.Pill.Arm.By
public import lemmas.Run.Model.Hoon.DelBy

/-!
`+del:by` of the pill's `hoon.hoon` deletes a key from a map.

```hoon
++  del                                               ::  delete at key b
  ~/  %del
  |*  b=*
  =>  .(b `_?>(?=(^ a) p.n.a)`b)
  |-  ^+  a
  ?~  a
    ~
  ?.  =(b p.n.a)
    ?:  (gor b p.n.a)
      a(l $(a l.a))
    a(r $(a r.a))
  |-  ^-  [$?(~ _a)]
  ?~  l.a  r.a
  ?~  r.a  l.a
  ?:  (mor p.n.l.a p.n.r.a)
    l.a(r $(l.a r.l.a))
  r.a(l $(r.a l.r.a))
```

`by.del.loop1` is the outer loop and `by.del.loop0` the merge of the two
subtrees of the node that holds the key.  The models `delF` and `mergeF`
follow the Hoon; `del_by` says what the arm does to a map.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-! ## The models -/



/-! ## The Nock -/

@[nock_exec] theorem del_arm (d : Noun) :
    nock d by.del.arm = some (C by.del.battery (C (A 0) d)) := by
  nock_open by.del.arm; simp only [nock_exec]

theorem merge_loop {mug : Noun → Nat} (ctx : Noun) (hc : MorIn mug ctx) (b n : Noun) (B : Noun) :
    ∀ l r out, mergeF mug l r = some out →
      nock (C by.del.loop0 (C by.del.loop1 (C by.del.battery (C b (C B (C (C n (C l r)) ctx))))))
        by.del.loop0 = some out := by
  intro l r
  have hmor := mor_gate (mug := mug) ctx hc.2
  have hm := hc.1
  fun_induction mergeF mug l r
  all_goals intro out h
  all_goals first
    | (simp at h; done)
    | skip
  all_goals first
    | (cases h
       nock_open by.del.loop0
       simp [nock_exec, *]
       done)
    | (nock_open by.del.loop0
       simp [nock_exec, *])

theorem del_loop {mug : Noun → Nat} (ctx : Noun) (hc : GorIn mug ctx ∧ MorIn mug ctx) (b a : Noun) :
    ∀ out, delF mug b a = some out →
      nock (C by.del.loop1 (C by.del.battery (C b (C by.battery (C a ctx))))) by.del.loop1
        = some out := by
  have hgor := gor_gate (mug := mug) ctx hc.1.2
  have hg := hc.1.1
  have hmerge := merge_loop ctx hc.2 b
  fun_induction delF mug b a
  all_goals intro out h
  all_goals first
    | (simp at h; done)
    | skip
  all_goals first
    | (cases h
       nock_open by.del.loop1
       simp [nock_exec, *]
       done)
    | (nock_open by.del.loop1
       simp [nock_exec, *])

/-- The gate `del` of the door `by` with map `a`, slammed on `b`. -/
theorem del_gate {mug : Noun → Nat} (ctx : Noun) (hc : GorIn mug ctx ∧ MorIn mug ctx)
    (b a out : Noun) (h : delF mug b a = some out) :
    nock (C by.del.battery (C b (C by.battery (C a ctx)))) by.del.battery = some out := by
  nock_open by.del.battery
  simp only [nock_exec, del_loop ctx hc b a out h]

/-! ## On a map -/




/-- `+del:by` on a map ends, keeps the invariant, and holds the pairs of `a`
under the other keys. -/
theorem del_by {mug : Noun → Nat} (ctx : Noun) (hc : GorIn mug ctx ∧ MorIn mug ctx)
    (a k : Noun) (h : IsMap mug a) :
    ∃ out,
      Eval (C by.del.battery (C k (C by.battery (C a ctx)))) by.del.battery out ∧
      IsMap mug out ∧ ∀ k' v', Get out k' v' ↔ k' ≠ k ∧ Get a k' v' := by
  obtain ⟨out, hd, hm, hg⟩ := delF_spec k h
  exact ⟨out, eval_of_nock (del_gate ctx hc k a out hd), hm, hg⟩

end Hoon
end Formalization

end
