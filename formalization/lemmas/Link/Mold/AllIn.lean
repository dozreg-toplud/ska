import lemmas.Link.Mold.LookSet
import lemmas.Link.Mold.Soft

/-!
# `+all:in` on a look set, and the gate of `+soft-look` (helper k3)

    ++  all  ~/  %all  |*  b=$-(* ?)  |-  ^-  ?  ?~  a  &  ?&((b n.a) $(a l.a) $(a r.a))

The gate is asked in the order node, left, right (`HoonSet.toList`, the order of `~(rep in s)`), up to the first
that gives no: the model's `allO`.  The gate is linked at the members only, as a run of its Nock (`hf`).
`softLook_gate`: the gate of `+soft-look` pulls `+gep` from a core of the context.
-/

namespace Formalization
namespace Link

open Nock Pill SkaModel SkaModel.Comp Compiler

/-- The loop of `+all:in`. -/
def allInLoop : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6)
    (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 252))) (C (A 0) (A 2))))))))
      (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 250))) (C (A 0) (A 1))))))
        (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 251))) (C (A 0) (A 1))))))
          (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))

/-- The formula of the gate `+all:in`. -/
def allInBat : Noun := C (A 8) (C (C (A 1) allInLoop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

theorem allO_append (f : Nat → Option Bool) : ∀ a b : List Nat,
    allO f (a ++ b) = match allO f a with
      | none => none
      | some false => some false
      | some true => allO f b
  | [], b => rfl
  | x :: a, b => by
    simp only [List.cons_append, allO]
    rcases f x with _ | _ | _
    · rfl
    · rfl
    · exact allO_append f a b

theorem allIn_loop (f : Nat → Option Bool) (B gp gs gc ib cx : Noun) : ∀ (t : Compiler.Tr Unit) (r : Bool),
    allO f (t.pre.map Prod.fst) = some r →
    (∀ a ∈ t.pre.map Prod.fst, ∀ b, f a = some b → nock (C gp (C (A a) gc)) gp = some (flag b)) →
    nock (C allInLoop (C B (C (C gp (C gs gc)) (C ib (C (TSet.nodeNoun t) cx))))) allInLoop = some (flag r)
  | Compiler.Tr.nil, r, h, _ => by
    simp only [Compiler.Tr.pre, List.map_nil, allO, Option.some.injEq] at h
    subst h
    nock_open allInLoop
    simp [nock_exec, TSet.nodeNoun, flag]
  | Compiler.Tr.node k v l q, r, h, hf => by
    simp only [Compiler.Tr.pre, List.map_cons, List.map_append, allO, allO_append] at h hf
    have ihl := allIn_loop f B gp gs gc ib cx l
    have ihr := allIn_loop f B gp gs gc ib cx q
    have hn := hf k (by simp)
    have hl : ∀ a ∈ l.pre.map Prod.fst, ∀ b, f a = some b → nock (C gp (C (A a) gc)) gp = some (flag b) :=
      fun a ha => hf a (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inl ha))
    have hr : ∀ a ∈ q.pre.map Prod.fst, ∀ b, f a = some b → nock (C gp (C (A a) gc)) gp = some (flag b) :=
      fun a ha => hf a (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inr ha))
    clear hf
    rcases hk : f k with _ | _ | _
    · simp [hk] at h
    · simp only [hk, Option.some.injEq] at h
      subst h
      have h1 := hn _ hk
      nock_open allInLoop
      simp [nock_exec, TSet.nodeNoun, flag, h1]
    · have h1 := hn _ hk
      simp only [hk] at h
      rcases hh : allO f (l.pre.map Prod.fst) with _ | _ | _
      · simp [hh] at h
      · simp only [hh, Option.some.injEq] at h
        subst h
        have h2 := ihl _ hh hl
        nock_open allInLoop
        simp [nock_exec, TSet.nodeNoun, flag, h1, h2]
      · simp only [hh] at h
        have h2 := ihl _ hh hl
        have h3 := ihr _ h hr
        nock_open allInLoop
        cases r <;> simp [nock_exec, TSet.nodeNoun, flag, h1, h2, h3]

/-- **`+all:in`** on a look set. -/
theorem allIn_l2 (lib : Lib) (f : Nat → Option Bool) (s : LS) (r : Bool) {gp gs gc ib cx : Noun}
    (h : allO f (HoonSet.toList s) = some r)
    (hf : ∀ a ∈ HoonSet.toList s, ∀ b, f a = some b → nock (C gp (C (A a) gc)) gp = some (flag b))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C allInBat (C (C gp (C gs gc)) (C ib (C (HoonSet.toNoun s) cx)))) allInBat
      = some (Tone.zero (flag r)) := by
  have hl := allIn_loop f allInBat gp gs gc ib cx s.t.1 r h hf
  apply minkR_of_nock lib gul tr
  rw [ls_toNoun]
  nock_open allInBat
  simp only [nock_exec, hl]

/-- The gate `|=(a=@ =/(d (gep pre.p a) |(?=(~ d) =(1 u.d))))` of `+soft-look`. -/
def lookGate : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10)
    (C (C (A 6) (C (C (A 0) (A 499)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0))
    (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 5)))) (C (C (A 1) (A 0))
    (C (A 1) (A 1)))))))))

/-- (The answer is stated for ANY `f` with the two values of the Hoon's `|(?=(~ d) =(1 u.d))`: the model's own
`match` is another matcher than one written here, and the two did not unify at the `exact` of the entry.) -/
theorem softLook_gate {a po pn pp : Nat} {d : Option Nat} {fs lk ctx core F gf t : Noun} {f : Option Nat → Bool}
    (h1 : slot? 31 ctx = some core) (h2 : slot? 358358 core = some F) (h3 : nock core F = some (C gf (C t core)))
    (h4 : nock (C gf (C (C (A pp) (A a)) core)) gf = some (unitNoun A d))
    (hf0 : f none = true) (hf1 : ∀ x, f (some x) = decide (x = 1)) :
    nock (C lookGate (C (A a) (C fs (C (C (C (A po) (C (A pn) (A pp))) lk) ctx)))) lookGate
      = some (flag (f d)) := by
  nock_open lookGate
  cases d with
  | none => simp [nock_exec, h1, h2, h3, h4, unitNoun, flag, hf0]
  | some d => by_cases hd : d = 1 <;> simp [nock_exec, h1, h2, h3, h4, unitNoun, flag, hd, eq_comm, hf1]

/-- The two cases of the unit, with the flag written out: the form an entry applies (`?f d` against the model's
own `match` is no pattern for the unifier where `d` is a variable of the context, and two `match`es of one text are
two matchers; at a constructor both reduce). -/
theorem softLook_gate_none {a po pn pp : Nat} {fs lk ctx core F gf t : Noun}
    (h1 : slot? 31 ctx = some core) (h2 : slot? 358358 core = some F) (h3 : nock core F = some (C gf (C t core)))
    (h4 : nock (C gf (C (C (A pp) (A a)) core)) gf = some (unitNoun A (none : Option Nat))) :
    nock (C lookGate (C (A a) (C fs (C (C (C (A po) (C (A pn) (A pp))) lk) ctx)))) lookGate = some (flag true) :=
  softLook_gate (d := none) (f := fun d => match d with | none => true | some d => decide (d = 1)) h1 h2 h3 h4 rfl
    (fun _ => rfl)

theorem softLook_gate_some {a po pn pp x : Nat} {fs lk ctx core F gf t : Noun}
    (h1 : slot? 31 ctx = some core) (h2 : slot? 358358 core = some F) (h3 : nock core F = some (C gf (C t core)))
    (h4 : nock (C gf (C (C (A pp) (A a)) core)) gf = some (unitNoun A (some x))) :
    nock (C lookGate (C (A a) (C fs (C (C (C (A po) (C (A pn) (A pp))) lk) ctx)))) lookGate
      = some (flag (decide (x = 1))) :=
  softLook_gate (d := some x) (f := fun d => match d with | none => true | some d => decide (d = 1)) h1 h2 h3 h4 rfl
    (fun _ => rfl)

end Link
end Formalization

#print axioms Formalization.Link.allIn_l2
#print axioms Formalization.Link.softLook_gate
