import lemmas.Total.DireGap
import lemmas.Total.ExecCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CODE-CLOSED) at the call graph, and `%dire` at a called bell (track TOT, run twenty-three, task 3)

Ruling R2: the interpreter runs straights that older pokes returned, across later pokes, and issues `%dire` at
the bells of their call ops, by arguments and by subject.  The side condition of `direGapI` ("the bell has code in
the state the core decodes to") has to hold there.  This file has what follows from the invariant alone:

* `CodeLe`, **`full_code`**, **`dire_code`**, `fast_long`: (b) of the ruling.  A `%dire` and a `%fast` poke leave
  `long` as it is; a `%full` poke keeps every entry of `long.code` (the scan's `hold`).  The bell of the `%ir`
  that a `%dire` or a `%full` poke returns has code behind the poke.
* **`creach_code`**, `callB_reach`: (a) of the ruling AT THE CALL GRAPH.  Every bell that the call graph of the
  code table reaches from a bell with code has code (`CallsIn`); the bells that a nomm of the table calls
  (`callB`: the direct calls and the `%mean`s) are reached in one step (`CallsCover`).
* `InvGE lib c0`: `InvXN`, and the code table holds every entry of a fixed table `c0`.  **`pokeKeepsGE`**,
  `fastKeepsGE`: the pokes `%dire`, `%full` and `%fast` keep it, so the interpreter's oracle keeps it
  (`interp_keeps`) and so does the model-level reach (`reachI_keeps`): `reachGE`.
* **`direAnswersGE`**: from a state with `InvGE lib c0`, a `%dire` poke returns, by subject and by arguments, at
  every bell that the call graph of `c0` reaches from a bell with code in `c0`.
* **`direGapC`**: the same over a bridge, at the bell of an `%ir` that a `%dire` or a `%full` poke returned and
  every bell that the call graph behind that poke reaches from it, at every core that has `InvGE` of that table
  (every core that the pokes and the interpreter's steps lead to: `reachGE`).

NOT proved here: (a) of the ruling as it is worded, on the OPS of the straight ("every bell of a call op and of
a `%hmp` op of the straight that the poke returns is reached in the call graph from its bell").  It is a static
fact of the whole emission (the walk, the steps behind it, `+optimize`); it is stated as **`StrClosed`**, a named
premise with no owner yet, and `direGapS` is `direGapC` at the bells of the ops under it.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.Pill Formalization.SkaModel Formalization.Hoon Formalization.Compiler
open Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The code table only grows -/

/-- The table `c'` holds every entry of `c`. -/
def CodeLe (c c' : M Bell (VarEntry M)) : Prop := ∀ b e, Treap.get c b = some e → Treap.get c' b = some e

theorem CodeLe.refl (c : M Bell (VarEntry M)) : CodeLe c c := fun _ _ h => h

theorem CodeLe.trans {c c' c'' : M Bell (VarEntry M)} (h : CodeLe c c') (h' : CodeLe c' c'') : CodeLe c c'' :=
  fun b e hb => h' b e (h b e hb)

/-- The compile step does not write `long`. -/
theorem step_long {A : Arms M TM (JX M R) H (CRX M)} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M R) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : p.2.long = st.long := by
  unfold compileStepF at h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rfl

/-- **The compile step returns only at a bell with code** (a hit of a cache is excluded by the key clauses, and
the compile reads the code of the bell). -/
theorem step_code {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    ∃ e, Treap.get st.long.code b = some e := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · rename_i s0 hs0
      exact hI.monoK b s0 hs0
    · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hp0
      rw [hA.unary] at hu
      exact (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · rename_i s0 hs0
      exact hI.naryK b s0 hs0
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, -⟩ := Option.map_eq_some_iff.mp hp0
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
      · cases hs1.symm.trans hmiss
      · exact hc

/-- **A `%dire` poke that returns** leaves `long` as it is, returns an `%ir` of its bell, and its bell has code. -/
theorem dire_code {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) :
    st'.long = st.long ∧ (∃ c, out = Prod.ir b c (Noun.atom 0)) ∧ ∃ e, Treap.get st.long.code b = some e := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact ⟨step_long hp1, ⟨_, rfl⟩, step_code hA hI.inv hp1⟩

/-- A `%fast` poke leaves `long` as it is. -/
theorem fast_long {A : Arms M TM (JX M R) H (CRX M)} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} {r : Bool} {q : Noun} {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.fast r q) = some (out, st')) : st'.long = st.long := by
  simp only [pokeSF] at hp
  obtain ⟨p, -, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  rfl

/-- **A `%full` poke that returns** keeps every entry of `long.code`, returns an `%ir`, and the bell of the `%ir`
has code behind the poke. -/
theorem full_code (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXN (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st')) :
    CodeLe st.long.code st'.long.code ∧
      ∃ rb c new, out = Prod.ir rb c new ∧ ∃ e, Treap.get st'.long.code rb = some e := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hk' : scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f st.long st.jets st.hot
      = some r := hk
  have hJ := hI.inv.inv.inv
  obtain ⟨-, -, -, -, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hJ.flags hk'
  have hrb : ∃ e, Treap.get r.2.1.code r.1 = some e := by
    unfold realOf at hnb
    cases hg : Treap.get r.2.1.code r.1 with
    | none => rw [hg] at hnb; cases hnb
    | some e => exact ⟨e, rfl⟩
  split at hp
  · cases hp
    exact ⟨hold, _, _, _, rfl, hrb⟩
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    have hl := step_long hp1
    refine ⟨?_, _, _, _, rfl, ?_⟩
    · show CodeLe st.long.code p.2.long.code
      rw [hl]
      exact hold
    · show ∃ e, Treap.get p.2.long.code r.1 = some e
      rw [hl]
      exact hrb

/-! ## The call graph is closed in the code table -/

/-- **Every bell that the call graph reaches from a bell with code has code.** -/
theorem creach_code {code : M Bell (VarEntry M)} (hin : CallsIn code) {b k : Bell} (h : CReach code b k)
    (hb : ∃ e, Treap.get code b = some e) : ∃ e, Treap.get code k = some e := by
  induction h with
  | refl => exact hb
  | step hc _ ih =>
    obtain ⟨e, he, hh⟩ := hc
    exact ih (hin _ e _ he hh)

/-- **The bells that the nomm of a bell calls are reached from it** (the direct calls and the `%mean`s). -/
theorem callB_reach {code : M Bell (VarEntry M)} (hcov : CallsCover code) {b : Bell} {e : VarEntry M}
    (he : Treap.get code b = some e) {k : Bell} (hk : k ∈ callB e.nomm) : CReach code b k :=
  CReach.step ⟨e, he, hcov b e he k hk⟩ (CReach.refl k)

/-- The call graph of a larger table reaches what that of a smaller one reaches. -/
theorem creach_le {c c' : M Bell (VarEntry M)} (hle : CodeLe c c') {b k : Bell} (h : CReach c b k) :
    CReach c' b k := by
  induction h with
  | refl => exact CReach.refl _
  | step hc _ ih =>
    obtain ⟨e, he, hh⟩ := hc
    exact CReach.step ⟨e, hle _ e he, hh⟩ ih

/-! ## The invariant with a fixed table inside -/

/-- **`InvXN`, and the code table holds every entry of the table `c0`.** -/
def InvGE (lib : Lib) (c0 : M Bell (VarEntry M)) (st : CSt M TM (JX M Regs) H (CRX M)) : Prop :=
  InvXN lib RGN st ∧ CodeLe c0 st.long.code

/-- **The two pokes that the interpreter issues keep `InvGE lib c0`** on the instance. -/
theorem pokeKeepsGE (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) (opt : Straight TM → Option (Straight TM)) (c0 : M Bell (VarEntry M)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvGE (M := M) (H := H) lib c0) where
  dire := fun st b m p st' hI hp =>
    ⟨(pokeKeepsNI A0 hrf hsoft hW hWN hF opt).dire st b m p st' hI.1 hp, by
      rw [(dire_code (stepArms_I A0 env fold frozen) hI.1 hp).1]
      exact hI.2⟩
  full := fun st s f p st' hI hp =>
    ⟨(pokeKeepsNI A0 hrf hsoft hW hWN hF opt).full st s f p st' hI.1 hp,
      CodeLe.trans hI.2 (full_code _ hI.1 hp).1⟩

/-- **A `%fast` poke keeps `InvGE lib c0`.** -/
theorem fastKeepsGE (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (opt : Straight TM → Option (Straight TM)) (c0 : M Bell (VarEntry M))
    {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvGE (M := M) (H := H) lib c0 st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st')) : InvGE lib c0 st' :=
  ⟨fastKeepsN (armsI A0 env fold frozen) rfl _ hI.1 hp, by rw [fast_long hp]; exact hI.2⟩

/-- **From a state with `InvGE lib c0` a `%dire` poke returns at every bell that the call graph of `c0` reaches
from a bell with code in `c0`**, by subject and by arguments (`c0` closed under its calls). -/
theorem direAnswersGE (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {c0 : M Bell (VarEntry M)} (hin : CallsIn c0) {st : CSt M TM (JX M Regs) H (CRX M)}
    (hI : InvGE (M := M) (H := H) lib c0 st) {b k : Bell} (hb : ∃ e, Treap.get c0 b = some e)
    (hk : CReach c0 b k) (m : Bool) :
    ∃ r, pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.dire k m) = some r := by
  obtain ⟨e, he⟩ := creach_code hin hk hb
  exact direAnswersN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) (memberOpt_of hWN hF)
    hI.1 ⟨e, hI.2 k e he⟩ m

/-! ## Over a bridge -/

/-- **Every core that a core with `InvGE lib c0` becomes** in the model-level reach of the assembly has it. -/
theorem reachGE (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid)
    {c0 : M Bell (VarEntry M)} {cr cr' : Noun} (hI : InvOf B (InvGE (M := M) (H := H) lib c0) cr)
    (h : ReachI lib (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) cr cr') :
    InvOf B (InvGE lib c0) cr' :=
  reachI_keeps lib (pokeKeeps_of B (pokeKeepsGE A0 hrf hsoft hW hWN (finishOpt_of_two hC hS) _ c0))
    (invKept_of B (fun _ _ _ _ _ hI hp => fastKeepsGE A0 _ c0 hI hp)) hI h

/-- **The interpreter's oracle keeps `InvGE lib c0`** over a bridge: every answer of a call and of `+eval-top`. -/
theorem interpGE (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid)
    (c0 : M Bell (VarEntry M)) (k : Nat) :
    OracleKeeps (InvOf B (InvGE (M := M) (H := H) lib c0))
      (interp lib (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))) k) :=
  interp_keeps lib (pokeKeeps_of B (pokeKeepsGE A0 hrf hsoft hW hWN (finishOpt_of_two hC hS) _ c0)) k

/-- **(CODE-CLOSED) with `direGapI`, at the call graph.**  Let a `%dire` or a `%full` poke return `[%ir b c new]`
and the core `cr1` from a core `cr` that decodes to a state with `InvXN`.  Then `cr1` decodes to a state `st1`
with `InvGE` of its own code table, in which `b` has code; and from EVERY core with `InvGE` of that table (every
core that pokes and steps of the interpreter lead to from `cr1`: `reachGE`, `interpGE`) a `%dire` poke returns, in
either mode, at every bell that the call graph of `st1` reaches from `b`: `b` itself, the bells that its nomm
calls (`callB_reach`), and on. -/
theorem direGapC (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid)
    {cr : Noun} (hI : InvOf B (InvXN (M := M) (H := H) lib RGN) cr) {ov : Ovum}
    (hov : (∃ b m, ov = Ovum.dire b m) ∨ ∃ s f, ov = Ovum.full s f) {b : Bell} {c : Straight TM} {new : Noun}
    {cr1 : Noun}
    (hp : pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)) cr ov = some (Prod.ir b c new, cr1)) :
    ∃ st1, B.dec cr1 = some st1 ∧ InvGE lib st1.long.code st1 ∧ (∃ e, Treap.get st1.long.code b = some e) ∧
      ∀ cr', InvOf B (InvGE lib st1.long.code) cr' → ∀ k, CReach st1.long.code b k → ∀ m,
        ∃ r, pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)) cr' (Ovum.dire k m) = some r := by
  obtain ⟨st, hd, hI⟩ := hI
  obtain ⟨st0, st1, hd0, hp1, rfl⟩ := pkOf_some hp
  rw [hd] at hd0
  cases hd0
  have hF := finishOpt_of_two hC hS
  have hI1 : InvXN lib RGN st1 := by
    rcases hov with ⟨b0, m0, rfl⟩ | ⟨s, f, rfl⟩
    · exact (pokeKeepsNI A0 hrf hsoft hW hWN hF _).dire _ _ _ _ _ hI hp1
    · exact (pokeKeepsNI A0 hrf hsoft hW hWN hF _).full _ _ _ _ _ hI hp1
  have hb1 : ∃ e, Treap.get st1.long.code b = some e := by
    rcases hov with ⟨b0, m0, rfl⟩ | ⟨s, f, rfl⟩
    · obtain ⟨hl, ⟨c', hc'⟩, hb⟩ := dire_code (stepArms_I A0 env fold frozen) hI hp1
      cases hc'
      rw [hl]
      exact hb
    · obtain ⟨-, rb, c', new', hc', hb⟩ := full_code _ hI hp1
      cases hc'
      exact hb
  refine ⟨st1, B.dec_enc cr st st1 hd, ⟨hI1, CodeLe.refl _⟩, hb1, ?_⟩
  rintro cr' ⟨st', hd', hI'⟩ k hk m
  obtain ⟨r, hr⟩ := direAnswersGE A0 (env := env) (fold := fold) (frozen := frozen) hsoft hW hWN hF
    hI1.inv.inv.inv.callsIn hI' hb1 hk m
  exact ⟨(r.1, B.enc cr' r.2), by simp [pkOf, hd', hr]⟩

/-! ## The ops of the straight: the statement that is NOT proved -/

/-- The bell of an op that pushes a `%meaf` frame (`+eval-mook` calls it by arguments, Hoon 10358). -/
def poleMeaf : Pole → Option Bell
  | Pole.hmp a _ _ => some a
  | _ => Option.none

/-- Every bell of a call op, of a call end and of a `%hmp` op of the straight is in `C`. -/
def StrBells (C : Bell → Prop) (s : Straight TM) : Prop :=
  ∀ k b, HoonMap.get s.blocks k = some b →
    (∀ p ∈ b.body, (∀ c, poleCall p = some c → C c.1) ∧ ∀ a, poleMeaf p = some a → C a) ∧
      ∀ c, finCall b.fin = some c → C c.1

/-- **(CODE-CLOSED) (a) on the ops of the straight**, a NAMED PREMISE, not proved: every bell of a call op (either
family), of a call end and of a `%hmp` op of the straight that a `%dire` or a `%full` poke returns from a state
with the invariant is reached, in the call graph of the code table behind the poke, from the bell of the `%ir`.
It is a static fact of the emission: the walk puts a call only at a callee of the nomm, of an inlined callee, or
at the function itself, and the steps behind the walk and `+optimize` add no call. -/
def StrClosed (A0 : Arms M TM (JX M Regs) H (CRX M)) (lib : Lib) (env : Env Regs) (fold frozen : Bool) : Prop :=
  ∀ (st : CSt M TM (JX M Regs) H (CRX M)) (ov : Ovum) (b : Bell) (c : Straight TM) (new : Noun)
    (st' : CSt M TM (JX M Regs) H (CRX M)), InvXN (M := M) (H := H) lib RGN st →
    ((∃ b m, ov = Ovum.dire b m) ∨ ∃ s f, ov = Ovum.full s f) →
    pokeSF (armsI A0 env fold frozen) (optArm passesH) st ov = some (Prod.ir b c new, st') →
    StrBells (fun a => CReach st'.long.code b a) c

/-- **`direGapI` without its side condition at the ops of a returned straight**, under `StrClosed`: at every core
with `InvGE` of the table behind the poke, a `%dire` poke returns, in either mode, at every bell of a call op, of a
call end and of a `%hmp` op of the straight. -/
theorem direGapS (B : StBridge (CSt M TM (JX M Regs) H (CRX M))) (A0 : Arms M TM (JX M Regs) H (CRX M))
    {lib : Lib} {env : Env Regs} {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid)
    (hcl : StrClosed (M := M) (H := H) A0 lib env fold frozen)
    {cr : Noun} (hI : InvOf B (InvXN (M := M) (H := H) lib RGN) cr) {ov : Ovum}
    (hov : (∃ b m, ov = Ovum.dire b m) ∨ ∃ s f, ov = Ovum.full s f) {b : Bell} {c : Straight TM} {new : Noun}
    {cr1 : Noun}
    (hp : pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)) cr ov = some (Prod.ir b c new, cr1)) :
    ∃ st1, B.dec cr1 = some st1 ∧ InvGE lib st1.long.code st1 ∧
      ∀ cr', InvOf B (InvGE lib st1.long.code) cr' →
        StrBells (fun a => ∀ m, ∃ r, pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)) cr'
          (Ovum.dire a m) = some r) c := by
  obtain ⟨st1, hd1, hG, -, hall⟩ := direGapC B A0 hrf hsoft hW hWN hC hS hI hov hp
  obtain ⟨st, hd, hI0⟩ := hI
  obtain ⟨st0, st1', hd0, hp1, rfl⟩ := pkOf_some hp
  rw [hd] at hd0
  cases hd0
  have e1 : st1' = st1 := by
    have := B.dec_enc cr st st1' hd
    rw [this] at hd1
    exact Option.some.inj hd1
  subst e1
  have hs := hcl st ov b c new st1' hI0 hov hp1
  refine ⟨st1', hd1, hG, fun cr' hI' k blk hblk => ?_⟩
  obtain ⟨h1, h2⟩ := hs k blk hblk
  exact ⟨fun p hp' => ⟨fun cc hcc m => hall cr' hI' _ ((h1 p hp').1 cc hcc) m,
      fun a ha m => hall cr' hI' _ ((h1 p hp').2 a ha) m⟩,
    fun cc hcc m => hall cr' hI' _ (h2 cc hcc) m⟩

end Formalization.SkaModel.Total
