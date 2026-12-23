import lemmas.Link.Molds
import lemmas.Ska.Types
import lemmas.Run.Model.Ska.CompModel
import lemmas.Compiler.TreapMap

/-!
# The encoder of the state of `+comp` (track PIL)

`+comp` is a door `|_  gen=line-short` (Hoon line 2973):

    [re-gen bo-gen id-gen mode blocks tags cond cache soft sofp sofs]

The model's `Gen` (`lemmas/Run/Model/Ska/CompModel.lean`) keeps the first seven fields (`mode` as the flag `drop`).
`genNoun g fr` is the Hoon's noun with the rest, `[cache soft sofp sofs]`, carried as ONE noun `fr`, the frame: an
arm that neither reads nor writes those four is linked for every `fr`.  (The cache is the frame argument that
"main" ruled on 2026-12-23: the model takes `CallEnv.need` pure, the Hoon threads the cache through `gen`.)

A layer two keeps `genNoun` and `Blob.toNoun` FOLDED: `slot?` reads through them (the simproc `slotLit` unfolds
a definition on its way), and what an edit (`gen(blocks ..)`, `blob(body ..)`) leaves, a tuple written out, is
folded back by `genNoun_fold` and `blob_fold`, so that the fact of a callee, stated on `genNoun g fr`, matches.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `?(%drop %run)`. -/
def modeNoun (drop : Bool) : Noun := if drop then A 0x706f7264 else A 0x6e7572

theorem modeNoun_false : modeNoun false = A 0x6e7572 := rfl
theorem modeNoun_true : modeNoun true = A 0x706f7264 := rfl

/-- The mode is `%run` exactly when the model does not drop. -/
theorem modeNoun_run {d : Bool} (h : modeNoun d = A 0x6e7572) : d = false := by
  cases d
  · rfl
  · simp [modeNoun] at h

/-- A value of `cond`: `[def=@uvre tag=(list @uxid)]`. -/
def condNoun (p : Nat × List Nat) : Noun := C (A p.1) (listNoun A p.2)

variable {Map : Type → Type} [HoonMap Map]

/-- **The noun of `gen`**, with the frame `fr = [cache soft sofp sofs]`. -/
def genNoun (g : Gen Map) (fr : Noun) : Noun :=
  C (A g.re) (C (A g.bo) (C (A g.id) (C (modeNoun g.drop)
    (C (HoonMap.toNoun Blob.toNoun g.blocks) (C (HoonMap.toNoun (listNoun A) g.tags)
      (C (HoonMap.toNoun condNoun g.cond) fr))))))

/-- A tuple that an edit of `gen` leaves is the noun of a state. -/
theorem genNoun_fold (re bo id : Nat) (d : Bool) (bl : Map Blob) (tg : Map (List Nat))
    (cd : Map (Nat × List Nat)) (fr : Noun) :
    C (A re) (C (A bo) (C (A id) (C (modeNoun d)
      (C (HoonMap.toNoun Blob.toNoun bl) (C (HoonMap.toNoun (listNoun A) tg)
        (C (HoonMap.toNoun condNoun cd) fr)))))) = genNoun ⟨re, bo, id, d, bl, tg, cd⟩ fr := rfl

/-- A tuple that an edit of a block leaves is the noun of a block. -/
theorem blob_fold (p : List Nat) (l : List Pole) (f : Termin) :
    C (listNoun A p) (C (listNoun Pole.toNoun l) f.toNoun) = Blob.toNoun ⟨p, l, f⟩ := rfl

/-- `+$  need` (Hoon line 2841). -/
def needNoun : Need → Noun
  | Need.pair p q => C (needNoun p) (needNoun q)
  | Need.both r h t => C (A Tag.both) (C (A r) (C (needNoun h) (needNoun t)))
  | Need.this r => C (A Tag.this) (A r)
  | Need.none => C (A Tag.none) (A 0)
  | Need.lax g r h t => C (A Tag.lax) (C (A g) (C (A r) (C (needNoun h) (needNoun t))))

/-- Every `need` is a cell: a test `?=(^ -.ned)` on a pair does not open its head. -/
theorem needNoun_wut (n : Need) : wut (needNoun n) = A 0 := by
  cases n <;> simp [needNoun, nock_exec]

theorem needNoun_ne_atom (n : Need) (a : Nat) : needNoun n ≠ A a := by
  cases n <;> simp [needNoun]

theorem atom_ne_needNoun (n : Need) (a : Nat) : A a ≠ needNoun n := fun h => needNoun_ne_atom n a h.symm

/-! ## The context of a callee in the door

An arm of the door calls another with a `gen` that it changed.  The callee's context fact is about the new core
`[bat gen' pay]`: the battery and the payload are the caller's (`K.le` on the two knowledges, one kernel
evaluation each), and the new `gen` fits what the callee's bell knows of it (`den_gen`: the mode). -/

theorem den_door {st : Store} (hS : st.OK) {kC kE : K} {bat gN gN' pay : Noun}
    (h : den st kC (C bat (C gN pay)))
    (e : kE = K.cell (K.slotP st [false] kE) (K.cell (K.slotP st [true, false] kE) (K.slotP st [true, true] kE)))
    (hb : K.le st (K.slotP st [false] kC) (K.slotP st [false] kE) = true)
    (hp : K.le st (K.slotP st [true, true] kC) (K.slotP st [true, true] kE) = true)
    (hg : den st (K.slotP st [true, false] kE) gN') : den st kE (C bat (C gN' pay)) := by
  have e1 : slotAtPath (C bat (C gN pay)) [false] = some bat := by simp [slotAtPath]
  have e2 : slotAtPath (C bat (C gN pay)) [true, true] = some pay := by simp [slotAtPath]
  rw [e]
  exact ⟨_, _, rfl, le_sound hS _ _ _ hb (slotP_sound hS [false] kC _ _ h e1),
    _, _, rfl, hg, le_sound hS _ _ _ hp (slotP_sound hS [true, true] kC _ _ h e2)⟩

/-- What a bell knows of a part of its subject, handed to a callee that knows no more of that part. -/
theorem den_from {st : Store} (hS : st.OK) {kC k : K} {x y : Noun} (p : List Bool) (h : den st kC x)
    (hy : slotAtPath x p = some y) (hle : K.le st (K.slotP st p kC) k = true) : den st k y :=
  le_sound hS _ _ _ hle (slotP_sound hS p kC _ _ h hy)

/-- The new `gen` fits what the callee knows of it: field by field; the frame (`cache soft sofp sofs`, one noun
that no arm of this kind writes) by what the caller's bell knows of it. -/
syntax "den_gen" : tactic
macro_rules
  | `(tactic| den_gen) => `(tactic| first
      | exact trivial
      | (apply den_cellI <;> den_gen)
      | (refine den_from (mkStore_ok _) [true, false, true, true, true, true, true, true, true]
          ‹den _ _ (C _ (C _ _))› ?_ ?_; focus (simp [slotAtPath, genNoun]; done); kernel_rfl)
      | (simp [den, modeNoun, *]; done))

syntax "den_door" : tactic
macro_rules
  | `(tactic| den_door) => `(tactic| first
      | (refine den_door (mkStore_ok _) ‹den _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | kernel_rfl | den_gen))
      | den_fit)

end Link
end Formalization
