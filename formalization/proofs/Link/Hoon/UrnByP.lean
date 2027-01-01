module

public import proofs.Link.Hoon.MapFolds

/-!
`+urn:by` with a gate that is known only on the entries of the map.

`+urn:by` is `|*  b=$-([* *] *)  |-  ?~  a  ~  a(n n.a(q (b p.n.a q.n.a)), l $(a l.a), r $(a r.a))`: the gate
gets the key and the value, and the key stays.  The pill has no name for this arm (the list of the arms of `by` in
`proofs/generated/tools/pill2lean.py` has no `urn`), so its Nock stands here as two nouns: `urnLoop` (the trap) and
`urnBattery` (the gate that makes the trap and kicks it).  The one caller is `+trim-trace-hints`; the bell that
calls it has this Nock as the formula of the callee, and the link of that bell reads the two as the same noun
(`change`).  `urn_by_P`: on a map whose entries meet `P`, with a gate that maps each `[k v]` with `P k v` to
`f k v`, the gate of `+urn:by` slammed on that gate returns a map with the same keys and the values mapped.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- The trap of `+urn:by`. -/
def urnLoop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 10) (C (C (A 1) (C (C (A 10) (C (C (A 3) (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 504)) (C (A 0) (A 505)))) (C (A 0) (A 2))))))))) (C (A 0) (A 124)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 250))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 251))) (C (A 0) (A 1))))))))) (C (A 0) (A 62))))))

/-- The gate of `+urn:by`: its trap, kicked. -/
def urnBattery : Noun := C (A 8) (C (C (A 1) urnLoop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

theorem urn_loop_P (B ctx fp fs fc : Noun) (P : Noun → Noun → Prop) (f : Noun → Noun → Noun)
    (hf : ∀ k x, P k x → nock (C fp (C (C k x) fc)) fp = some (f k x)) {mug : Noun → Nat} {a : Noun}
    (h : IsMap mug a) :
    (∀ k v, Get a k v → P k v) →
    ∃ out, nock (C urnLoop (C urnBattery (C (C fp (C fs fc)) (C B (C a ctx))))) urnLoop = some out ∧
      IsMap mug out ∧ ∀ k w, Get out k w ↔ ∃ v, Get a k v ∧ w = f k v := by
  induction h with
  | nil =>
    intro _
    refine ⟨A 0, ?_, IsMap.nil, fun k w => by simp [Get_atom]⟩
    nock_open urnLoop
    simp [nock_exec]
  | @node p q l r hl hr hL hR ihl ihr =>
    intro hp
    obtain ⟨l', hl1, hml, hgl⟩ := ihl (fun k v h => hp k v (Get.left h))
    obtain ⟨r', hr1, hmr, hgr⟩ := ihr (fun k v h => hp k v (Get.right h))
    have hq := hf p q (hp p q Get.here)
    refine ⟨C (C p (f p q)) (C l' r'), ?_, ?_, fun k w => ?_⟩
    · nock_open urnLoop
      simp [nock_exec, hq, hl1, hr1]
    · refine IsMap.node hml hmr (fun k w hk => ?_) (fun k w hk => ?_)
      · obtain ⟨v, hv, _⟩ := (hgl k w).1 hk; exact hL k v hv
      · obtain ⟨v, hv, _⟩ := (hgr k w).1 hk; exact hR k v hv
    · rw [Get_node, hgl, hgr]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨q, Get.here, rfl⟩
        · exact ⟨v, Get.left hv, rfl⟩
        · exact ⟨v, Get.right hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rw [Get_node] at hv
        rcases hv with ⟨rfl, rfl⟩ | hv | hv
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
        · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)

/-- **`+urn:by` with a gate known on the entries**: the gate of `+urn:by` slammed on the gate `[fp [fs fc]]`
returns a map with the keys of `a` and each value mapped by `f` at its key. -/
theorem urn_by_P (B ctx fp fs fc : Noun) (P : Noun → Noun → Prop) (f : Noun → Noun → Noun)
    (hf : ∀ k x, P k x → nock (C fp (C (C k x) fc)) fp = some (f k x)) {mug : Noun → Nat} {a : Noun}
    (h : IsMap mug a) (hp : ∀ k v, Get a k v → P k v) :
    ∃ out, nock (C urnBattery (C (C fp (C fs fc)) (C B (C a ctx)))) urnBattery = some out ∧
      IsMap mug out ∧ ∀ k w, Get out k w ↔ ∃ v, Get a k v ∧ w = f k v := by
  obtain ⟨out, ho, hm, hg⟩ := urn_loop_P B ctx fp fs fc P f hf h hp
  refine ⟨out, ?_, hm, hg⟩
  nock_open urnBattery
  simp [nock_exec, ho]

end Hoon
end Formalization

end
