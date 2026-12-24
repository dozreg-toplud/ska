import lemmas.Link.ModelEq.ReadersLink
import lemmas.Link.ModelEq.AliasLink
import lemmas.Link.ModelEq.PoleBunt
import lemmas.Link.Mold.LookSet

/-!
# The gate of `+remove-empty-middle` (Hoon 9456; helper k27)

`removeEmptyMiddleL fuel bl`: the loop of the entries (`middleLoopL`) at the jug `readersH bl` that the Nock builds; the
twin `removeEmptyMiddleT` is this function where no block ends in `%lti` (`readersH`'s side condition, `middleLoopK_eq`).
The two folds of the gate at the forms the model has: `+any:by` with the gate `emptyHop`, `+rep:by` with the gate
`rdBlockH` from the empty jug.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-- **`+remove-empty-middle`** as the Nock of the pill computes it. -/
noncomputable def removeEmptyMiddleL (fuel : Nat) (bl : TreapMap mugF Blob) : Option (Bool × TreapMap mugF Blob) :=
  middleLoopL bl (readersH bl) fuel

/-- The test of `+any:by`: some block is empty, has parameters and ends in a `%hop`. -/
noncomputable def anyEmptyHop (bl : TreapMap mugF Blob) : Bool :=
  (HoonMapKeys.keys bl).any fun o =>
    match HoonMap.get bl o with
    | some b => emptyHop b
    | none => false

theorem removeEmptyMiddleL_cases {fuel : Nat} {bl : TreapMap mugF Blob} {r : Bool × TreapMap mugF Blob}
    (h : removeEmptyMiddleL fuel bl = some r) :
    (anyEmptyHop bl = true ∧ middleLoopL bl (rdFoldH bl (HoonMapKeys.keys bl) Treap.empty) fuel = some r)
      ∨ (anyEmptyHop bl = false ∧ middleLoopL bl Treap.empty fuel = some r) := by
  have e : readersH bl = if anyEmptyHop bl then rdFoldH bl (HoonMapKeys.keys bl) Treap.empty else Treap.empty := rfl
  unfold removeEmptyMiddleL at h
  rw [e] at h
  cases ha : anyEmptyHop bl with
  | true => rw [ha] at h; exact Or.inl ⟨rfl, h⟩
  | false => rw [ha] at h; exact Or.inr ⟨rfl, h⟩

/-- `F`: the formula as the table names it (the row of a library bell with no entry has a name of its own, `rfl`). -/
theorem anyEmptyHop_l2 (lib : Lib) (bl : TreapMap mugF Blob) {bp bs bc F : Noun} (hF : F = by.any.battery)
    (hf : ∀ (b : Blob) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C b.toNoun bc)) bp = some (Tone.zero (flag (emptyHop b)))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.any.battery (C (C bp (C bs bc)) (C by.battery (C (HoonMap.toNoun Blob.toNoun bl) layer2))))
      F = some (Tone.zero (flag (anyEmptyHop bl))) :=
  by
  subst hF
  rw [anyByK_l2 lib Blob.toNoun emptyHop (m := bl) rfl (fun _ v _ gul tr => hf v gul tr) gul tr]
  refine congrArg (fun b => some (Tone.zero (flag b))) ?_
  unfold anyEmptyHop
  refine congrArg (List.any _) (funext fun o => ?_)
  cases HoonMap.get bl o <;> rfl

/-- The gate `|=(b=blob &(?=(^ par.b) ?=(~ body.b) ?=(%hop -.fin.b)))` that the arm hands to `+any:by` (no bell of its own
in the dump: its Nock is run here). -/
def emptyHopF : Noun :=
  (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

theorem emptyHopF_l2 (lib : Lib) (b : Blob) (bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C emptyHopF (C b.toNoun bc)) emptyHopF = some (Tone.zero (flag (emptyHop b))) := by
  apply minkR_of_nock lib gul tr
  obtain ⟨par, body, fin⟩ := b
  unfold emptyHopF
  cases par <;> cases body <;> cases fin <;>
    simp [nock_exec, Blob.toNoun, Termin.toNoun, listNoun, flag, emptyHop, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop,
      Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti]

theorem jugN_empty : jugN (Treap.empty : FinMap Nat (FinMap Nat Unit)) = A 0 := by
  exact State.toNoun_empty _

theorem repReaders_l2 (lib : Lib) (bl : TreapMap mugF Blob) {bp e bc ctx : Noun}
    (hf : ∀ (o : Nat) (b : Blob) (acc : FinMap Nat (FinMap Nat Unit)) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (C (A o) b.toNoun) (jugN acc)) bc)) bp = some (Tone.zero (jugN (rdBlockH o b acc))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e (A 0)) bc)) (C by.battery (C (HoonMap.toNoun Blob.toNoun bl) ctx))))
      by.rep.battery = some (Tone.zero (jugN (rdFoldH bl (HoonMapKeys.keys bl) Treap.empty))) := by
  refine repByK_l2 lib Blob.toNoun (fun s : FinMap Nat (FinMap Nat Unit) => jugN s)
    (fun k s => some (match HoonMap.get bl k with
      | some b => rdBlockH k b s
      | none => s)) (fun _ => True) (foldlM_pureL _ _ _) rfl jugN_empty.symm trivial (fun _ _ _ _ _ => trivial) ?_ gul tr
  intro k v hk s s' _ h gul tr
  rw [hk] at h
  rw [← Option.some.inj h]
  exact hf k v s gul tr

/-- `arm_of_den` where the store may keep the core's battery whole (one noun that it does not cut, `K.slotN`): in the table
of `+remove-empty-middle` the core of the arms `sock`, `cape` is such a one, in the table of `+alias` it is not. -/
theorem arm_of_denN {st : Store} (hS : st.OK) {k : K} {x : Noun} (hx : den st k x) (m n : Nat) (F : Noun)
    {p q : List Bool} (hp : axisPath m = some p) (hq : axisPath n = some q) (e : K.slotN st (p ++ q) k = some F) :
    ∃ y, slot? m x = some y ∧ slot? n y = some F := by
  have h := slotN_sound hS (p ++ q) k x F e hx
  rw [slotAtPath_append] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y, h1, h2⟩ := h
  exact ⟨y, by unfold slot?; rw [hp]; exact h1, by unfold slot?; rw [hq]; exact h2⟩

end Link
end Formalization

#print axioms Formalization.Link.removeEmptyMiddleL_cases
#print axioms Formalization.Link.emptyHopF_l2
#print axioms Formalization.Link.anyEmptyHop_l2
#print axioms Formalization.Link.repReaders_l2
#print axioms Formalization.Link.arm_of_denN
