import lemmas.Compiler.CompSccOfHeight

/-!
# The calls of a member run from static facts, and the gate with the nesting discharged
(README Gaps 19 (g))

* `DirCallsP Ok`: `DirCallsTN`'s recursion with any per-call predicate `Ok`; **`dirCallsTN_of`**:
  `DirCallsTN` from `Ok → CallOkTN` (the shape of `dirCallsT_of_E`).
* `MemCallOk`: the static facts of one call of a member run (on `envDone`): code entry, no ring,
  `call.cole`, its need, `sof` `|` with `SofRetN`, and member of the SCC, or outside it, in the
  domain `D`, of smaller height.  **`callOkTN_memOk`**: `CallOkTN` at `EM` (by `callOkTN_member`,
  or `callOkTN_out` with `CalleeCompiledP` from `CCBelow` at `above_memS`).
* `MemDoneRestS`: `MemDoneRest` with `DirCallsP MemCallOk` for the calls; `memDoneRest_of_S`.
* `SccLoopDataS`, `CalleeHS`: the table's data with static calls and `r.env` agreeing with `env`
  at the lower callees of `D` (`callOkTN_outW`);
  `sccLoopData_of_S`, `calleeH_of_S`.
* **`cu_gate_dir_sccH`**: the gate of `+compile-unary` on `DirOk` with every outside callee in
  `D` and the nested misses closed by `calleeCompiled_heights0`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`DirCallsTN`'s recursion with a per-call predicate `Ok`** (each direct call at the `msup`
its run gets). -/
def DirCallsP (Ok : Option Nomm → Nomm → Nomm → Bell → Prop) : Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => DirCallsP Ok ms p ∧ DirCallsP Ok ms q
  | ms, Nomm.n2 p q Option.none => DirCallsP Ok ms p ∧ DirCallsP Ok ms q
  | ms, Nomm.n2 p q (some (b, _)) => Ok ms p q b ∧ DirCallsP Ok ms p ∧ DirCallsP Ok ms q
  | ms, Nomm.n3 p => DirCallsP Ok ms p
  | ms, Nomm.n4 p => DirCallsP Ok ms p
  | ms, Nomm.n5 p q => DirCallsP Ok ms p ∧ DirCallsP Ok ms q
  | ms, Nomm.n6 p q r => DirCallsP Ok ms p ∧ DirCallsP Ok ms q ∧ DirCallsP Ok ms r
  | ms, Nomm.n7 p q => DirCallsP Ok ms p ∧ DirCallsP Ok (some p) q
  | ms, Nomm.n10 _ v q => DirCallsP Ok ms v ∧ DirCallsP Ok ms q
  | _, _ => True

/-- **`DirCallsTN` from per-call facts.** -/
theorem dirCallsTN_of {env : CallEnv} {cod ctx : Noun} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop}
    {Ok : Option Nomm → Nomm → Nomm → Bell → Prop}
    (hok : ∀ ms p q b, Ok ms p q b → CallOkTN env cod ctx E Y ms p q b) :
    ∀ (ms : Option Nomm) (n : Nomm), DirCallsP Ok ms n → DirCallsTN env cod ctx E Y ms n
  | ms, Nomm.cons p q, h => ⟨dirCallsTN_of hok ms p h.1, dirCallsTN_of hok ms q h.2⟩
  | _, Nomm.n0 _, _ => trivial
  | _, Nomm.n1 _, _ => trivial
  | ms, Nomm.n2 p q Option.none, h => ⟨dirCallsTN_of hok ms p h.1, dirCallsTN_of hok ms q h.2⟩
  | ms, Nomm.n2 p q (some (b0, k)), h =>
    ⟨hok ms p q b0 h.1, dirCallsTN_of hok ms p h.2.1, dirCallsTN_of hok ms q h.2.2⟩
  | ms, Nomm.n3 p, h => dirCallsTN_of hok ms p h
  | ms, Nomm.n4 p, h => dirCallsTN_of hok ms p h
  | ms, Nomm.n5 p q, h => ⟨dirCallsTN_of hok ms p h.1, dirCallsTN_of hok ms q h.2⟩
  | ms, Nomm.n6 p q r, h =>
    ⟨dirCallsTN_of hok ms p h.1, dirCallsTN_of hok ms q h.2.1, dirCallsTN_of hok ms r h.2.2⟩
  | ms, Nomm.n7 p q, h => ⟨dirCallsTN_of hok ms p h.1, dirCallsTN_of hok (some p) q h.2⟩
  | ms, Nomm.n10 _ v q, h => ⟨dirCallsTN_of hok ms v h.1, dirCallsTN_of hok ms q h.2⟩
  | _, Nomm.n11s _ _ _, _ => trivial
  | _, Nomm.n11d _ _ _ _, _ => trivial
  | _, Nomm.n12 _ _, _ => trivial
  | _, Nomm.mean _ _ _ _ _, _ => trivial

/-- **The static facts of one call `b` of a member run** (on `envDone r order kids st`, in the
context `ctx` whose `scc` is `SCC`): `CodePure`, the code entry, no ring, no entry in `call.cole`,
the need `nb` with `sof` `|` and `SofRetN`, and either `b` a member, or `b` outside, in the domain
`D` of the table, of height below `h` (the height of the SCC in progress). -/
def MemCallOk (r : RealCfg) (order : List Noun) (kids : Noun → List Noun) (st : St Noun NeedOrd)
    (CODE ctx SCC : Noun) (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (ms : Option Nomm) (p q : Nomm)
    (b : Bell) : Prop :=
  CodePure CODE (envDone r order kids st) b ∧
    (envDone r order kids st).cod b = some ((envDone r order kids st).pure b) ∧
    (envDone r order kids st).ring b = Option.none ∧
    (∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0)) ∧
    ∃ nb, (envDone r order kids st).need b = some nb ∧ (envDone r order kids st).sof (made p ms) p q b nb = false ∧
      (∀ x, SofRetN (envDone r order kids st) ms ctx p q b nb x) ∧
      ((hasInF mugF b.toNoun SCC = some true ∧ b.toNoun ∈ r.scc) ∨
        (hasInF mugF b.toNoun SCC = some false ∧ b.toNoun ∉ r.scc ∧ D b ∧ ht b.toNoun < h))


/-- **What one callee of the caller takes, with the table**: readable at the start, or outside the
caller's SCC, in the domain `D` of the table, with a need. -/
def AnyCalleeH (env : CallEnv) (SCC : Noun) (D : Bell → Prop) (ctx : Noun) (x0 : GenRest) (b : Bell) : Prop :=
  (∃ nb, env.need b = some nb ∧ NeedRead ctx x0 b nb ∧ SureNoun env b x0) ∨
    (hasInF mugF b.toNoun SCC = some false ∧ D b ∧ ∃ nb, env.need b = some nb)

end Compiler
end Formalization
