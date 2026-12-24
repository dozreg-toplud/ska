import lemmas.Link.Mold.WalkGates
import lemmas.Link.Mold.LerfOk

/-!
# `+lerf`, the arm (helper k18): the mode after the walk, and the model split on the answer of `+lazy-soft-ok`

* `keepsDropS_walkLazyS`: a walk whose gate keeps the mode keeps it (`+lerf` goes on after `+walk-lazy`).
* `lerfRest`: the body of `lerfS` past the test `?.  (lazy-soft-ok lo laz)`.
* `lerfS_cases`: where `lerfS` returns, the wanted shape and the layouts exist, and either the test fails and the
  result is `~` with the state as it was, or it holds and the rest returns.  The run is split on it before it starts.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

omit [HoonSet S] [HoonMap Map] in
theorem keepsDropS_walkEntsS (f : Nat → Sure S → CMS Map Unit) (hf : ∀ o s, KeepsDropS (f o s)) :
    ∀ L : List (LazyEnt S), KeepsDropS (walkEntsS f L)
  | [] => ⟨fun s r h => by simp only [walkEntsS, pure, StateT.pure, Option.some.injEq] at h; subst h; rfl⟩
  | e :: rest => by
    unfold walkEntsS
    exact keepsDropS_bind' (hf _ _) (fun _ => keepsDropS_walkEntsS f hf rest)

instance keepsDropS_walkLazyS (f : Nat → Sure S → CMS Map Unit) [hf : ∀ o s, KeepsDropS (f o s)] (o : Nat)
    (laz : Lazy S) : KeepsDropS (walkLazyS f o laz) := by
  unfold walkLazyS
  exact keepsDropS_bind' (hf _ _) (fun _ => keepsDropS_walkEntsS f hf _)

/-- `lerfS` past the test of the soft entries. -/
def lerfRest (nex : NextL S) (lo : NeedOrd) : CMS Map (Option (NextL S)) := do
  let l ← liftS (needOrdAllocRegs lo)
  let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let s ← get
  if s.g.drop then pure () else walkLazyS (lerfGateS l) o ⟨Sure.bunt, nex.laz.ents⟩
  let (ned, ops) ← liftS (copyNeed nex.laz.sure.ned l [])
  liftS (addOps o ops)
  pure (some ⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩)

theorem lerfS_cases {nex : NextL S} {q r : Nomm} {g : GenSf Map} {res : Option (NextL S) × GenSf Map}
    (he : lerfS nex q r g = some res) :
    ∃ w a b, lazyWant (⟨Sure.bunt, nex.laz.ents⟩ : Lazy S) = some w ∧ layOf q Lay.p = some a ∧
      layOf r Lay.p = some b ∧
      ((allOL (softOkV g (laxOrd w a b)) nex.laz.ents = some false ∧ res = (Option.none, g)) ∨
       (allOL (softOkV g (laxOrd w a b)) nex.laz.ents = some true ∧ lerfRest nex (laxOrd w a b) g = some res)) := by
  unfold lerfS at he
  rcases hw : lazyWant (⟨Sure.bunt, nex.laz.ents⟩ : Lazy S) with _ | w
  · simp [hw, liftO, liftS, bind, StateT.bind] at he
  rcases ha : layOf q Lay.p with _ | a
  · simp [hw, ha, liftO, liftS, bind, StateT.bind] at he
  rcases hb : layOf r Lay.p with _ | b
  · simp [hw, ha, hb, liftO, liftS, bind, StateT.bind] at he
  refine ⟨w, a, b, rfl, rfl, rfl, ?_⟩
  rcases hk : allOL (softOkV g (laxOrd w a b)) nex.laz.ents with _ | _ | _
  · simp [hw, ha, hb, hk, liftO, liftS, bind, StateT.bind, lazySoftOk_eqV] at he
  · refine Or.inl ⟨rfl, ?_⟩
    simp [hw, ha, hb, hk, liftO, liftS, bind, StateT.bind, pure, StateT.pure, lazySoftOk_eqV] at he
    exact he.symm
  · refine Or.inr ⟨rfl, ?_⟩
    rw [← he]
    simp [lerfRest, hw, ha, hb, hk, liftO, liftS, bind, StateT.bind, lazySoftOk_eqV]

end Link
end Formalization

#print axioms Formalization.Link.keepsDropS_walkLazyS
#print axioms Formalization.Link.lerfS_cases
