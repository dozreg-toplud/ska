import lemmas.Run.Model.Ska.CompLazyRun

/-!
# Arms of the door `+comp`: the model restated for the link (track L2M)

One equation per arm, proved against the model as it is (`lemmas/Run/Model/Ska/*`, not changed).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-! ## `+insert-hop` (Hoon line 6328)

The model reads the block and then matches on its field `fin` (`match b.fin with | Termin.hop _ => ..`).  In the
run the block is the value of `(~(got by blocks.gen) a)`, a variable `w`, and the Nock reads `-.fin.blob-from`: the
script stands at `slot? 2 (Termin.toNoun w.fin)` with `w.fin` no constructor (the simproc `slotLit` of
`lemmas/Exec.lean` has by then put `whnfD` of that term, a `match w.fin with ..`, into the goal, and `l2_peek`
reads an encoder applied to a value, not a `match`).  Restated: the two assertions of the Hoon (`?>  ?=(%hop
-.fin.blob-from)`, `?>  =(~ par.blob-from)`) are ONE partial read `blobHop` of the block, and `blobHop b = some
p` is an equation of `b` with a constructor term (`blobHop_some`, for the SPEC key `inline`): the script's
`subst_vars` then makes the block a constructor term BEFORE the run reads it. -/

/-- The block of `+insert-hop`: no parameters, a `%hop` at its end; its body and the jump. -/
def blobHop (b : Blob) : Option (List Pole × Jmp) :=
  match b with
  | ⟨[], body, Termin.hop t⟩ => some (body, t)
  | _ => Option.none

/-- `blobHop` returns exactly on the blocks `[~ body [%hop t]]`. -/
theorem blobHop_some (b : Blob) (body : List Pole) (t : Jmp) :
    blobHop b = some (body, t) ↔ b = ⟨[], body, Termin.hop t⟩ := by
  obtain ⟨par, bd, fin⟩ := b
  cases par <;> cases fin <;> simp [blobHop]

/-- **`+insert-hop` in the Hoon's order, with its callee**: `dropping`, the read of the block `a`, the two
assertions, the CALL of `+emir` on the block `o2` with the body and the end of `a` (the model writes the `put` of
`+emir` out; a script uses the link of a callee where the model's hypothesis holds the callee's call), then `a`
with an empty body and a `%hop` to `o1`, put into the state that `+emir` returned. -/
theorem insertHop_eq (a o1 o2 : Nat) (g : Gen Map) :
    insertHop a o1 o2 g =
      if g.drop then some ((), g) else
      (HoonMap.get g.blocks a).bind fun b =>
      (blobHop b).bind fun p =>
      (emir o2 ⟨[], p.1, Termin.hop p.2⟩ g).bind fun r =>
        some ((), { r.2 with blocks := HoonMap.put r.2.blocks a ⟨[], [], Termin.hop ⟨[], o1⟩⟩ }) := by
  unfold insertHop
  split
  · rfl
  · rename_i hd
    cases hb : HoonMap.get g.blocks a with
    | none => rfl
    | some b =>
      obtain ⟨par, bd, fin⟩ := b
      cases par <;> cases fin <;> simp [blobHop, emir, hd]

/-- The block that `+insert-hop` leaves at `a`, `blob-from(body ~, t.fin [~ o1])` with `par` known to be `~`: the
tuple the Nock builds is the noun of a block (for the link of `put:by`, stated on `Blob.toNoun`; the general
`blob_fold` does not fold it, its lists being the literal `~`).  For the SPEC key `extra`, with `listNoun`. -/
theorem insertHop_blob_fold (o1 : Nat) :
    C (A 0) (C (A 0) (C (A 7368552) (C (A 0) (A o1)))) = Blob.toNoun ⟨[], [], Termin.hop ⟨[], o1⟩⟩ := rfl

#print axioms blobHop_some
#print axioms insertHop_eq

end Link
end Formalization
