import lemmas.Link.Mold.SoftSplit
import lemmas.Link.Mold.Lazy
import lemmas.Link.Lib.Lists

/-!
# `+lazy-soft-ok` (helper k18)

`+lazy-soft-ok` (Hoon `desk/lib/nock-compilation.hoon`, `++  lazy-soft-ok`) is `%+  levy  ents.laz` with a gate that
reads `sofp.gen` and may crash (`?>  (soft-sane ..)`).  The model `lazySoftOk` threads the state and leaves it as it
is: here it is a value of the state (`lazySoftOk_eqV`), and `levyO_l2` is the link of `+levy` with a gate that may
crash: asked only at the items the loop reaches (`allOL`: up to the first that gives no).
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler

/-- `+levy` with a gate that may crash: the items in order, up to the first that gives no. -/
def allOL {α : Type} (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: rest => (f a).bind fun b => if b then allOL f rest else some false

theorem levyO_loop {α : Type} (pn : α → Noun) (f : α → Option Bool) (c bp bs bc : Noun) : ∀ (L : List α) (r : Bool),
    allOL f L = some r →
    (∀ x ∈ L, ∀ b, f x = some b → nock (C bp (C (pn x) bc)) bp = some (loob b)) →
    nock (C levy.loop (C levy.battery (C (C (listNoun pn L) (C bp (C bs bc))) c))) levy.loop = some (loob r) := by
  intro L
  induction L with
  | nil =>
    intro r h _
    simp only [allOL, Option.some.injEq] at h
    subst h
    nock_open levy.loop
    simp [nock_exec, listNoun]
  | cons x xs ih =>
    intro r h hf
    simp only [allOL, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have hx := hf x (by simp) b hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      nock_open levy.loop
      simp [nock_exec, listNoun, hx]
    | true =>
      simp only [↓reduceIte] at h
      have hxs := ih r h (fun y hy => hf y (by simp [hy]))
      nock_open levy.loop
      simp [nock_exec, listNoun, hx, hxs]

/-- **`+levy`** with a gate that may crash. -/
theorem levyO_l2 (lib : Lib) {α : Type} (pn : α → Noun) (f : α → Option Bool) {L : List α} {r : Bool}
    {bp bs bc c : Noun} (h : allOL f L = some r)
    (hf : ∀ x ∈ L, ∀ b, f x = some b → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag b)))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C levy.battery (C (C (listNoun pn L) (C bp (C bs bc))) c)) levy.battery
      = some (Tone.zero (flag r)) := by
  have hl := levyO_loop pn f c bp bs bc L r h (fun x hx b hb => nock_of_minkR (hf x hx b hb (A 0) []))
  refine minkR_of_nock lib gul tr (?_ : _ = some (loob r))
  nock_open levy.battery
  simp only [nock_exec, hl]

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The gate of `+lazy-soft-ok` as a value of the state. -/
def softOkV (s : GenSf Map) (lo : NeedOrd) (e : LazyEnt S) : Option Bool :=
  match HoonMap.get s.sofp e.o with
  | none => some true
  | some p => (softLook p e.sure.lok).bind fun b =>
      if b then (lookOrd (needToOrd e.sure.ned) e.sure.lok).map (movable lo) else none

theorem softOkEnt_eqV (lo : NeedOrd) (e : LazyEnt S) (s : GenSf Map) :
    softOkEnt lo e s = (softOkV s lo e).map fun b => (b, s) := by
  unfold softOkEnt softOkV softSaneGot
  simp only [bind, StateT.bind, sofpGet, Option.bind_some]
  rcases hg : HoonMap.get s.sofp e.o with _ | p
  · rfl
  · rcases hl : softLook p e.sure.lok with _ | _ | _ <;>
      simp only [StateT.bind, bind, hg, hl, Option.bind_none, Option.bind_some, Option.map_none, Bool.false_eq_true, ↓reduceIte]
    rcases lookOrd (needToOrd e.sure.ned) e.sure.lok with _ | w <;> rfl

theorem lazySoftOk_eqV (lo : NeedOrd) (s : GenSf Map) : ∀ (L : List (LazyEnt S)),
    lazySoftOk lo L s = (allOL (softOkV s lo) L).map fun b => (b, s)
  | [] => rfl
  | e :: rest => by
    simp only [lazySoftOk, allOL, bind, StateT.bind, softOkEnt_eqV]
    rcases softOkV s lo e with _ | _ | _
    · rfl
    · rfl
    · simp only [Option.map_some, Option.bind_some, ↓reduceIte]
      exact lazySoftOk_eqV lo s rest

/-- The `need-lazy` with the bunt of `sure` and some entries (`laz.nex(sure *sure)`), folded back to its encoding. -/
theorem lazyNoun_bunt (ents : List (LazyEnt S)) :
    C (C (C (A 1701736302) (A 0)) (A 0)) (listNoun lazyEntNoun ents) = lazyNoun (⟨Sure.bunt, ents⟩ : Lazy S) := by
  simp [lazyNoun_mk, sureNoun, Sure.bunt, needNoun, Tag.none, HoonSet.toNoun_empty]

/-- `lazyNoun_bunt` where the outer cell stands as `Noun.cell` (a rewrite finds its pattern by the head symbol, and
`C` is an abbreviation of it). -/
theorem lazyNoun_buntC (ents : List (LazyEnt S)) :
    Noun.cell (C (C (A 1701736302) (A 0)) (A 0)) (listNoun lazyEntNoun ents) = lazyNoun (⟨Sure.bunt, ents⟩ : Lazy S) :=
  lazyNoun_bunt ents

/-- The model's test `?:  drop.gen` where a fact says that the mode is not dropping (a rewrite with the premise found
by `assumption`: the fact itself stays). -/
theorem ite_dropL {α : Type _} {d : Bool} (a b : α) (h : d = false) : (if d = true then a else b) = b := by
  subst h; rfl

/-- The encoding of a `%lax` need folded back, for a run that has opened it. -/
theorem laxNoun_fold (g r : Nat) (h t : Need) :
    C (A 7889260) (C (A g) (C (A r) (C (needNoun h) (needNoun t)))) = needNoun (Need.lax g r h t) := rfl

/-- A state that the model has built from `g` field by field (`+re`), where a fact says that `g` is not dropping:
the mode as the run of the Nock writes it. -/
theorem gen_mk_drop (g : Gen (Compiler.TreapMap Hoon.mugF)) (a b c : Nat) (e) (f) (k) (h : g.drop = false) :
    (⟨a, b, c, g.drop, e, f, k⟩ : Gen (Compiler.TreapMap Hoon.mugF)) = ⟨a, b, c, false, e, f, k⟩ := by rw [h]

end Link
end Formalization

#print axioms Formalization.Link.levyO_l2
#print axioms Formalization.Link.softOkEnt_eqV
#print axioms Formalization.Link.lazySoftOk_eqV
#print axioms Formalization.Link.lazyNoun_bunt
#print axioms Formalization.Link.lazyNoun_buntC
#print axioms Formalization.Link.ite_dropL
#print axioms Formalization.Link.laxNoun_fold
#print axioms Formalization.Link.gen_mk_drop
