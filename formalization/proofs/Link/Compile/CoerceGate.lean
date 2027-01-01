import proofs.Link.Molds.NextResolved
import proofs.Link.Run.SoftWalk
import proofs.Link.Molds.Bell
import proofs.Link.Molds.Op
import proofs.Link.Molds.PoleList
import proofs.Link.Compile.Callee
import proofs.Link.Run.SoftEmitArm

/-!
# The gate of `+coerce-soft` and its second trap

`+coerce-soft`: the walk `coerceSoftW`, a block for the conses of the walk, then, where a request is left,
`+soft-cons` of the entry need, the block of the call by the subject (`+soft-back`), and `+mono-try-call` once per request (`coerceTry`, `NextResolved.lean`).
Here: the mode of `gen` through the arms it calls (`KeepsDrop`), the model split into its steps
(`coerceSoftM_cases`), and the terminator of the block of the call at a ring that comes from `call.cole` as a noun.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-! ## The mode of `gen` -/

instance keepsDrop_monoTryLoop (fail : Nat) (ned : Need) (r o : Nat) :
    KeepsDrop (monoTryLoop fail ned r o : CM (TreapMap Hoon.mugF) _) := by
  fun_induction monoTryLoop (Map := TreapMap Hoon.mugF) fail ned r o <;> keeps_drop

instance keepsDrop_monoTryCallH (ned : Need) (opt sub pes : Nat) :
    KeepsDrop (monoTryCall ned opt sub pes : CM (TreapMap Hoon.mugF) _) := by
  unfold monoTryCall; infer_instance

instance keepsDrop_softConsM' (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock) :
    KeepsDrop (softConsM tom ned axe k : CM (TreapMap Hoon.mugF) _) := by
  fun_induction softConsM (Map := TreapMap Hoon.mugF) tom ned axe k <;> keeps_drop

/-- The model `+mono-try-call` is its loop (the generated link of the gate speaks of the loop). -/
theorem monoTryCall_loop (ned : Need) (opt sub pes : Nat) :
    (monoTryCall ned opt sub pes : CM (TreapMap Hoon.mugF) Nat) = monoTryLoop pes ned sub opt := rfl

/-! ## The bell and its ring -/

/-- The cape and data of the door's bell, read off the slot of the bell (223 of the payload). -/
theorem slot_less {pay : Noun} {b : Bell} (hb : slot? 223 pay = some b.toNoun) : slot? 446 pay = some b.less.toNoun := by
  rw [← slot_part (b := 2) hb (m := 446) (by rfl) (by rfl) (by rfl)]
  obtain ⟨s, f⟩ := b
  simp [Bell.toNoun_mk, nock_exec]

/-- The terminator of the block of the call (`?~(rin [%jsp b rub] [%jsf b rub u.rin])`), as one noun. -/
theorem jumpOpR_none (b : Bell) (s : Nat) : jumpOpR b Option.none (some s) [] = Termin.jsp b s := rfl
theorem jumpOpR_some (b : Bell) (u : Ring) (s : Nat) : jumpOpR b (some u) (some s) [] = Termin.jsf b s u := rfl

/-! ## The model by its steps -/

/-- **`+coerce-soft` by its steps**: the walk; the block of its conses in front of `o` where there are any; then
nothing to try, or the block `fail` of the call by the subject (`+soft-back` at `mine`) and the tries. -/
theorem coerceSoftM_cases {mine : Rets} {b : Bell} {rin : Option Ring} {np : NeedOrd} {ned : Need} {o : Nat}
    {g : Gen (TreapMap Hoon.mugF)} {r : (Need × Nat) × Gen (TreapMap Hoon.mugF)} (hd : g.drop = false)
    (h : coerceSoftM mine b rin np ned o g = some r) :
    ∃ nd req kon g1 body g1', coerceSoftW np ned [] [] g = some ((nd, req, kon), g1) ∧ g1.drop = false ∧
      ((kon = [] ∧ body = o ∧ g1' = g1) ∨
        (kon ≠ [] ∧ emit ⟨[], kon, Termin.hop (jmp0 o)⟩ g1 = some (body, g1'))) ∧ g1'.drop = false ∧
      ((req = [] ∧ r = ((nd, body), g1')) ∨
       (∃ p l ws kon' rub g2 fail g3 first g4, req = p :: l ∧
          softConsM [] nd 1 b.less g1' = some ((ws, kon', rub), g2) ∧ g2.drop = false ∧
          softBack mine kon' b rin rub g2 = some (fail, g3) ∧ g3.drop = false ∧
          coerceTry fail (p :: l) body g3 = some (first, g4) ∧ r = ((nd, first), g4))) := by
  simp only [coerceSoftM, bind, StateT.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟨nd, req, kon⟩, g1⟩, h1, h⟩ := h
  have hd1 : g1.drop = false := by
    rw [← hd]; exact (keepsDrop_coerceSoftW np ned [] []).keeps _ _ h1
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Option.some.injEq, exists_eq_left', hd1,
    Bool.false_eq_true, or_false] at h
  obtain ⟨⟨body, g1'⟩, hb, h⟩ := h
  have hb' : (kon = [] ∧ body = o ∧ g1' = g1) ∨
      (kon ≠ [] ∧ emit ⟨[], kon, Termin.hop (jmp0 o)⟩ g1 = some (body, g1')) := by
    by_cases hk : kon = []
    · rw [ite_eq_left hk] at hb
      cases hb
      exact Or.inl ⟨hk, rfl, rfl⟩
    · rw [ite_eq_right hk] at hb
      exact Or.inr ⟨hk, hb⟩
  have hd1' : g1'.drop = false := by
    rcases hb' with ⟨-, -, rfl⟩ | ⟨-, he⟩
    · exact hd1
    · rw [← hd1]; exact (keepsDrop_emit _).keeps _ _ he
  refine ⟨nd, req, kon, g1, body, g1', h1, hd1, hb', hd1', ?_⟩
  cases req with
  | nil =>
    simp [StateT.pure, pure] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | cons p l =>
    simp only [reduceCtorEq, ite_false, StateT.bind, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨ws, kon', rub⟩, g2⟩, h2, ⟨fail, g3⟩, h3, ⟨first, g4⟩, h4, h5⟩ := h
    have hd2 : g2.drop = false := by
      rw [← hd1']; exact (keepsDrop_softConsM' [] nd 1 b.less).keeps _ _ h2
    have hd3 : g3.drop = false := by
      rw [← hd2]; exact (keepsDrop_softBack mine kon' b rin rub).keeps _ _ h3
    simp only [StateT.pure, pure, Option.some.injEq] at h5
    refine Or.inr ⟨p, l, ws, kon', rub, g2, fail, g3, first, g4, rfl, h2, hd2, h3, hd3, ?_, h5.symm⟩
    rw [← coerceTry_eq]; exact h4

end Link
end Formalization
