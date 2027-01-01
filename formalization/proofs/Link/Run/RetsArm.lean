import proofs.Link.Run.SoftEmitArm
import proofs.Link.Run.ForkNeed

/-!
# The arms of a product in parts that `+soft-emit` calls: `+rets-regs`, `+soft-back`, the moves

`regsL`: the loop of `+rets-regs` as the Hoon runs it, with the registers it has made behind it (`out`, flopped at the
end); `retsRegs_eqL` gives the model.  `softBack_one`, `softBack_pair`: the two ways of `+soft-back`, the second by its
calls in the order of the Hoon.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Hoon Compiler

variable {Map : Type → Type} [HoonMap Map]

/-- The loop of `+rets-regs`: `n` registers to make, `out` those made, the last one first. -/
def regsL : Nat → List Nat → CM Map (List Nat)
  | 0, out => pure out.reverse
  | n + 1, out => do
      let r ← re
      regsL n (r :: out)

omit [HoonMap Map] in
theorem regsL_eq : ∀ (n : Nat) (out : List Nat) (g : Gen Map),
    regsL n out g = (regsN n g).map fun p => (out.reverse ++ p.1, p.2)
  | 0, out, g => by simp [regsL, regsN, pure, StateT.pure]
  | n + 1, out, g => by
    have ih := regsL_eq n (g.re :: out) { g with re := g.re + 1 }
    have e1 : regsL (n + 1) out g = regsL n (g.re :: out) { g with re := g.re + 1 } := rfl
    have e2 : regsN (n + 1) g = (regsN n { g with re := g.re + 1 }).bind fun p => some (g.re :: p.1, p.2) := rfl
    rw [e1, ih, e2]
    cases regsN n { g with re := g.re + 1 } with
    | none => rfl
    | some p => simp

omit [HoonMap Map] in
theorem retsRegs_eqL (ret : Rets) (g : Gen Map) : retsRegs ret g = regsL ret.size [] g := by
  rw [regsL_eq]
  unfold retsRegs
  cases regsN ret.size g with
  | none => rfl
  | some p => rfl

/-- `+weld` of a list of one item, written out, before a list. -/
theorem weldOne_link (lib : Lib) {α : Type} (f : α → Noun) (x : Noun) (l : List α) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (C x (A 0)) (listNoun f l)) c)) Pill.weld.battery = some (Tone.zero (C x (listNoun f l))) := by
  have h := weld_link lib (fun y : Noun => y) [x] (l.map f) c gul tr
  simpa only [listNoun_map, listNoun, List.cons_append, List.nil_append] using h

/-- `+weld` before the call of `+soft-back` that puts its product into the register `w`. -/
theorem weldCsl_link (lib : Lib) (kon ops : List Pole) (b : Bell) (rub w : Nat) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (listNoun Pole.toNoun kon)
      (C (C (A 7107427) (C b.toNoun (C (A rub) (A w)))) (listNoun Pole.toNoun ops))) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (kon ++ Pole.csl b rub w :: ops))) :=
  weld_link lib Pole.toNoun kon (Pole.csl b rub w :: ops) c gul tr

/-- The same for the call with a jet driver. -/
theorem weldCsf_link (lib : Lib) (kon ops : List Pole) (b : Bell) (rub w : Nat) (u : Ring) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (listNoun Pole.toNoun kon)
      (C (C (A 6714211) (C b.toNoun (C (A rub) (C (A w) u.toNoun)))) (listNoun Pole.toNoun ops))) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (kon ++ Pole.csf b rub w u :: ops))) :=
  weld_link lib Pole.toNoun kon (Pole.csf b rub w u :: ops) c gul tr

/-- The block that ends `+soft-back`, folded. -/
theorem doxBlob_fold (l : List Pole) (v0 : Nat) (vs : List Nat) (p q : Rets) :
    C (A 0) (C (listNoun Pole.toNoun l) (C (A 7892836) (C (C (A v0) (listNoun A vs)) (C (A 99) (C p.toNoun q.toNoun)))))
      = Blob.toNoun ⟨[], l, Termin.dox (v0 :: vs) (Rets.pair p q)⟩ := rfl

/-- `(turn opt some)`, the first register written out. -/
theorem turnSomeCons_link (lib : Lib) (o : Nat) (l : List Nat) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (C (A o) (listNoun A l)) (C (C (C (A 1) (A 0)) (C (A 0) (A 6))) (C bs bc))) Pill.layer2))
      Pill.turn.battery = some (Tone.zero (C (C (A 0) (A o)) (listNoun (unitNoun A) (l.map some)))) := by
  have h := turn_link lib A (fun x => C (A 0) (A x)) (o :: l) (C (C (A 1) (A 0)) (C (A 0) (A 6))) bs bc gul tr
    (fun x _ => by simp only [nock_exec])
  rw [listNoun_some_unit] at h
  exact h

/-! The two blocks of a call in parts, folded: the plain call with its product in the registers `o0 :: orest`, the call by the
subject with the parts of its product in `pv`. -/

theorem calBlob_fold (s : Sock) (f : Noun) (v orest : List Nat) (o0 m : Nat) (l : List Pole) :
    C (A 0) (C (C (C (A 7102819) (C (C s.toNoun f) (C (listNoun A v) (A o0)))) (listNoun Pole.toNoun l))
      (C (A 7368552) (C (C (C (A 0) (A o0)) (listNoun (unitNoun A) (orest.map some))) (A m))))
      = Blob.toNoun ⟨[], Pole.cal ⟨s, f⟩ v o0 :: l, Termin.hop ⟨some o0 :: orest.map some, m⟩⟩ := rfl

theorem cafBlob_fold (s : Sock) (f : Noun) (v orest : List Nat) (o0 m : Nat) (l : List Pole) (u : Ring) :
    C (A 0) (C (C (C (A 6709603) (C (C s.toNoun f) (C (listNoun A v) (C (A o0) u.toNoun)))) (listNoun Pole.toNoun l))
      (C (A 7368552) (C (C (C (A 0) (A o0)) (listNoun (unitNoun A) (orest.map some))) (A m))))
      = Blob.toNoun ⟨[], Pole.caf ⟨s, f⟩ v o0 u :: l, Termin.hop ⟨some o0 :: orest.map some, m⟩⟩ := rfl

theorem camBlob_fold (s : Sock) (f : Noun) (v orest : List Nat) (o0 m : Nat) (l : List Pole) (k : Noun) :
    C (A 0) (C (C (C (A 7168355) (C (C s.toNoun f) (C (listNoun A v) (C (A o0) k)))) (listNoun Pole.toNoun l))
      (C (A 7368552) (C (C (C (A 0) (A o0)) (listNoun (unitNoun A) (orest.map some))) (A m))))
      = Blob.toNoun ⟨[], Pole.cam ⟨s, f⟩ v o0 k :: l, Termin.hop ⟨some o0 :: orest.map some, m⟩⟩ := rfl

theorem cslBlob_fold (s : Sock) (f : Noun) (rub w m : Nat) (pv : List Nat) (l : List Pole) :
    C (A 0) (C (C (C (A 7107427) (C (C s.toNoun f) (C (A rub) (A w)))) (listNoun Pole.toNoun l))
      (C (A 7368552) (C (listNoun (unitNoun A) (pv.map some)) (A m))))
      = Blob.toNoun ⟨[], Pole.csl ⟨s, f⟩ rub w :: l, Termin.hop ⟨pv.map some, m⟩⟩ := rfl

theorem csfBlob_fold (s : Sock) (f : Noun) (rub w m : Nat) (pv : List Nat) (l : List Pole) (u : Ring) :
    C (A 0) (C (C (C (A 6714211) (C (C s.toNoun f) (C (A rub) (C (A w) u.toNoun)))) (listNoun Pole.toNoun l))
      (C (A 7368552) (C (listNoun (unitNoun A) (pv.map some)) (A m))))
      = Blob.toNoun ⟨[], Pole.csf ⟨s, f⟩ rub w u :: l, Termin.hop ⟨pv.map some, m⟩⟩ := rfl

theorem csmBlob_fold (s : Sock) (f : Noun) (rub w m : Nat) (pv : List Nat) (l : List Pole) (k : Noun) :
    C (A 0) (C (C (C (A 7172963) (C (C s.toNoun f) (C (A rub) (C (A w) k)))) (listNoun Pole.toNoun l))
      (C (A 7368552) (C (listNoun (unitNoun A) (pv.map some)) (A m))))
      = Blob.toNoun ⟨[], Pole.csm ⟨s, f⟩ rub w k :: l, Termin.hop ⟨pv.map some, m⟩⟩ := rfl

/-- `+soft-back` in a function that returns one noun. -/
theorem softBack_one (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) (g : Gen Map) :
    softBack Rets.one kon b rin rub g = emit ⟨[], kon, match rin with
      | Option.none => Termin.jsp b rub
      | some u => Termin.jsf b rub u⟩ g := rfl

/-- `+soft-back` in a function that returns its product in parts. -/
theorem softBack_pair {p q : Rets} {kon : List Pole} {b : Bell} {rin : Option Ring} {rub : Nat} {g : Gen (TreapMap mugF)}
    {r : Nat × Gen (TreapMap mugF)} (h : softBack (Rets.pair p q) kon b rin rub g = some r) :
    ∃ v0 vs ops g1 g2, retsRegs (Rets.pair p q) { g with re := g.re + 1 } = some (v0 :: vs, g1) ∧
      conv g.re (Rets.pair p q) (v0 :: vs) g1 = some (ops, g2) ∧
      emit ⟨[], kon ++ [match rin with
        | Option.none => Pole.csl b rub g.re
        | some u => Pole.csf b rub g.re u] ++ ops, Termin.dox (v0 :: vs) (Rets.pair p q)⟩ g2 = some r := by
  unfold softBack at h
  obtain ⟨w, g0, e, h⟩ := se_bind h
  cases e
  obtain ⟨v, g1, h1, h⟩ := se_bind h
  obtain ⟨⟨a, l⟩, g1', e, h⟩ := se_bind h
  cases v with
  | nil => cases e
  | cons v0 vs =>
    cases e
    obtain ⟨ops, g2, h2, h3⟩ := se_bind h
    exact ⟨_, _, ops, g1, g2, h1, h2, h3⟩

end Link
end Formalization
