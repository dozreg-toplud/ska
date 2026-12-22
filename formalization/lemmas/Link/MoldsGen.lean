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

end Link
end Formalization
