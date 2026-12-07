import lemmas.Ska.DownParV

/-!
# `DPV` through `+insert-hop` (track C4)

`+insert-hop a o1 o2` (`insertHop`, Hoon line 6065) splices a region into the hop of the lazy entry
`a`: `a -> t` becomes `a -> o1 ... o2 -> t`, the body and end of `a` moved to `o2` (empty before:
reserved by `oo`), `a` left with no body and a hop to `o1` that passes nothing.  `+fork` calls it at
each fork and bond entry of the goal's tree, after the entry's two kids and their join `barg` (whose
parameters are the registers of the entry's sure need, a virtual parameter at `a`) are made.

The region facts (C2's, in the form the proof uses; EXECUTED at every call of the registered corpus,
`checks/Ska/DownParCondCheck.lean`):
* `F1` the `o1` region does not reach `a`;
* `F2` the `t` region reaches neither `a` nor `o2`;
* `F3` every jump that reaches `a` is safe at the `o1` region;
* `F4` every jump that reaches `o2` is safe at the `t` region.

* **`rfrom_agree`**: a path of blocks that agree with the old ones off a set `E` is an old path, or an
  old path to a label of `E` and a new path on; `rfrom_splice` its instance at `a` and `o2`.
* **`downParV_agree`**: blocks that agree with old ones off a set `E` keep `DPV` when the jumps at `E`
  are safe and every old jump into `E` is safe at what the new blocks reach from there (the form for
  any step that re-ends old blocks: `+insert-hop` here, `+soft-emit` next).
* **`downParV_hopSplice`**: the blocks after the splice keep `DPV` from `F1` to `F4`.
* **`downParV_insertHop`**: the same for the step `insertHop`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- The blocks after the splice of `+insert-hop a o1 o2`, `b` the block at `a`. -/
def spliceB (bl : Map Blob) (a o1 o2 : Nat) (b : Blob) : Map Blob :=
  HoonMap.put (HoonMap.put bl o2 ⟨[], b.body, b.fin⟩) a { b with body := [], fin := Termin.hop ⟨[], o1⟩ }

/-- No parameter or virtual parameter of the label `z` is `r`. -/
def OkAt (bl : Map Blob) (V : Nat → List Nat) (r z : Nat) : Prop :=
  r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par

theorem spliceB_get (bl : Map Blob) (a o1 o2 : Nat) (b : Blob) (z : Nat) :
    HoonMap.get (spliceB bl a o1 o2 b) z = if z = a then some { b with body := [], fin := Termin.hop ⟨[], o1⟩ }
      else if z = o2 then some ⟨[], b.body, b.fin⟩ else HoonMap.get bl z := by
  simp only [spliceB, HoonMap.get_put]

/-- A label keeps its parameters, or loses them all. -/
theorem okAt_splice {bl : Map Blob} {V : Nat → List Nat} {a o1 o2 r z : Nat} {b : Blob}
    (ha : HoonMap.get bl a = some b) (h : OkAt bl V r z) : OkAt (spliceB bl a o1 o2 b) V r z := by
  refine ⟨h.1, fun bz hbz => ?_⟩
  rw [spliceB_get] at hbz
  split at hbz
  · cases hbz; subst_vars; exact h.2 b ha
  · split at hbz
    · cases hbz; exact List.not_mem_nil
    · exact h.2 bz hbz

/-- **Paths of blocks that agree off a set `E` of labels**: an old path, or an old path to a label of
`E` and a new path on (the first label of `E` the path leaves by its new block). -/
theorem rfrom_agree {bl bl' : Map Blob} {E : Nat → Prop} (hag : ∀ x, ¬ E x → HoonMap.get bl' x = HoonMap.get bl x) :
    ∀ x z, RFrom bl' x z → RFrom bl x z ∨ ∃ w, E w ∧ RFrom bl x w ∧ RFrom bl' w z := by
  intro x z h
  induction h with
  | refl x => exact Or.inl (RFrom.refl _)
  | @step x z bx j hbx hj hr ih =>
    by_cases hx : E x
    · exact Or.inr ⟨x, hx, RFrom.refl _, RFrom.step hbx hj hr⟩
    rw [hag x hx] at hbx
    rcases ih with h1 | ⟨w, hw, h1, h2⟩
    · exact Or.inl (RFrom.step hbx hj h1)
    · exact Or.inr ⟨w, hw, RFrom.step hbx hj h1, h2⟩

/-- The splice agrees with the old blocks off `a` and `o2`. -/
theorem rfrom_splice {bl : Map Blob} {a o1 o2 : Nat} {b : Blob} {x z : Nat}
    (h : RFrom (spliceB bl a o1 o2 b) x z) :
    RFrom bl x z ∨ ∃ w, (w = a ∨ w = o2) ∧ RFrom bl x w ∧ RFrom (spliceB bl a o1 o2 b) w z :=
  rfrom_agree (fun x hx => by
    rw [spliceB_get, if_neg (fun e => hx (Or.inl e)), if_neg (fun e => hx (Or.inr e))]) x z h

theorem rfrom_splice_a {bl : Map Blob} {a o1 o2 z : Nat} {b : Blob}
    (h : RFrom (spliceB bl a o1 o2 b) a z) : z = a ∨ RFrom (spliceB bl a o1 o2 b) o1 z := by
  cases h with
  | refl => exact Or.inl rfl
  | step hb hj hr =>
    rw [spliceB_get, if_pos rfl] at hb; cases hb
    simp only [getJmps, List.mem_singleton] at hj; subst hj
    exact Or.inr hr

theorem rfrom_splice_o2 {bl : Map Blob} {a o1 o2 z : Nat} {b : Blob} {t : Jmp} (hbt : b.fin = Termin.hop t)
    (hao : a ≠ o2) (h : RFrom (spliceB bl a o1 o2 b) o2 z) : z = o2 ∨ RFrom (spliceB bl a o1 o2 b) t.there z := by
  cases h with
  | refl => exact Or.inl rfl
  | step hb hj hr =>
    rw [spliceB_get, if_neg (Ne.symm hao), if_pos rfl] at hb; cases hb
    simp only [hbt, getJmps, List.mem_singleton] at hj; subst hj
    exact Or.inr hr

/-- **`DPV` of blocks that agree with old ones off a set `E`**: the jumps of the blocks at `E` are safe,
and every old jump into `E` (by an old path) is safe at what the new blocks reach from there. -/
theorem downParV_agree {bl bl' : Map Blob} {V : Nat → List Nat} {E : Nat → Prop}
    (hd : DownParV bl V) (hag : ∀ x, ¬ E x → HoonMap.get bl' x = HoonMap.get bl x)
    (hA : ∀ y b' j, E y → HoonMap.get bl' y = some b' → j ∈ getJmps b'.fin → SafeV bl' V j)
    (hB : ∀ y b j r w z, ¬ E y → HoonMap.get bl y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      E w → RFrom bl j.there w → RFrom bl' w z → OkAt bl' V r z) :
    DownParV bl' V := by
  intro y b' j hb' hj r hr z hz
  by_cases hy : E y
  · exact hA y b' j hy hb' hj r hr z hz
  rw [hag y hy] at hb'
  rcases rfrom_agree hag _ _ hz with h1 | ⟨w, hw, h1, h2⟩
  · by_cases hzE : E z
    · exact hB y b' j r z z hy hb' hj hr hzE h1 (RFrom.refl _)
    · obtain ⟨n1, n2⟩ := hd y b' j hb' hj r hr z h1
      exact ⟨n1, fun bz hbz => n2 bz (by rw [← hag z hzE]; exact hbz)⟩
  · exact hB y b' j r w z hy hb' hj hr hw h1 h2

/-- **`+insert-hop`'s splice keeps `DPV`** from the region facts `F1` to `F4` (`downParV_agree` at `a`
and `o2`). -/
theorem downParV_hopSplice {bl : Map Blob} {V : Nat → List Nat} {a o1 o2 : Nat} {b : Blob} {t : Jmp}
    (hd : DownParV bl V) (hb : HoonMap.get bl a = some b) (hbt : b.fin = Termin.hop t)
    (ho2 : HoonMap.get bl o2 = Option.none)
    (F1 : ¬ RFrom bl o1 a) (F2a : ¬ RFrom bl t.there a) (F2b : ¬ RFrom bl t.there o2)
    (F3 : ∀ y by' j r, HoonMap.get bl y = some by' → j ∈ getJmps by'.fin → RFrom bl j.there a →
      some r ∈ j.args → ∀ z, RFrom bl o1 z → OkAt bl V r z)
    (F4 : ∀ y by' j r, HoonMap.get bl y = some by' → j ∈ getJmps by'.fin → RFrom bl j.there o2 →
      some r ∈ j.args → ∀ z, RFrom bl t.there z → OkAt bl V r z) :
    DownParV (spliceB bl a o1 o2 b) V := by
  have hao : a ≠ o2 := fun e => by rw [e, ho2] at hb; cases hb
  have hta : t ∈ getJmps b.fin := by simp [hbt, getJmps]
  -- the `t` region is old
  have Lt : ∀ z, RFrom (spliceB bl a o1 o2 b) t.there z → RFrom bl t.there z := fun z h => by
    rcases rfrom_splice h with h1 | ⟨w, rfl | rfl, h1, -⟩
    · exact h1
    · exact absurd h1 F2a
    · exact absurd h1 F2b
  -- the `o1` region is old, or goes on through `o2` to the `t` region
  have L1 : ∀ z, RFrom (spliceB bl a o1 o2 b) o1 z → RFrom bl o1 z ∨ (RFrom bl o1 o2 ∧ RFrom bl t.there z) :=
    fun z h => by
    rcases rfrom_splice h with h1 | ⟨w, rfl | rfl, h1, h2⟩
    · exact Or.inl h1
    · exact absurd h1 F1
    · rcases rfrom_splice_o2 hbt hao h2 with rfl | h3
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Lt z h3⟩
  refine downParV_agree (E := fun w => w = a ∨ w = o2) hd
    (fun x hx => by rw [spliceB_get, if_neg (fun e => hx (Or.inl e)), if_neg (fun e => hx (Or.inr e))])
    (fun y b' j hy hb' hj r hr z hz => ?_) (fun y by' j r w z _ hy hj hr hw h1 h2 => ?_)
  · rw [spliceB_get] at hb'
    rcases hy with rfl | rfl
    · rw [if_pos rfl] at hb'; cases hb'
      simp only [getJmps, List.mem_singleton] at hj; rw [hj] at hr
      simp at hr
    · rw [if_neg (Ne.symm hao), if_pos rfl] at hb'; cases hb'
      simp only [hbt, getJmps, List.mem_singleton] at hj; rw [hj] at hr hz
      exact okAt_splice hb (hd a b t hb hta r hr z (Lt z hz))
  · refine okAt_splice hb ?_
    rcases hw with rfl | rfl
    · rcases rfrom_splice_a h2 with rfl | h3
      · exact hd y by' j hy hj r hr _ h1
      · rcases L1 z h3 with h4 | ⟨-, h4⟩
        · exact F3 y by' j r hy hj h1 hr z h4
        · exact hd y by' j hy hj r hr z (h1.trans (RFrom.step hb hta h4))
    · rcases rfrom_splice_o2 hbt hao h2 with rfl | h3
      · exact hd y by' j hy hj r hr _ h1
      · exact F4 y by' j r hy hj h1 hr z (Lt z h3)

/-- **`+insert-hop` keeps `DPV`** from the region facts at the state it starts from. -/
theorem downParV_insertHop {g g' : Comp.Gen Map} {V : Nat → List Nat} {a o1 o2 : Nat} {u : Unit}
    (h : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) (hd : DownParV g.blocks V)
    (ho2 : HoonMap.get g.blocks o2 = Option.none)
    (hF : ∀ b t, HoonMap.get g.blocks a = some b → b.fin = Termin.hop t →
      ¬ RFrom g.blocks o1 a ∧ ¬ RFrom g.blocks t.there a ∧ ¬ RFrom g.blocks t.there o2 ∧
      (∀ y by' j r, HoonMap.get g.blocks y = some by' → j ∈ getJmps by'.fin → RFrom g.blocks j.there a →
        some r ∈ j.args → ∀ z, RFrom g.blocks o1 z → OkAt g.blocks V r z) ∧
      (∀ y by' j r, HoonMap.get g.blocks y = some by' → j ∈ getJmps by'.fin → RFrom g.blocks j.there o2 →
        some r ∈ j.args → ∀ z, RFrom g.blocks t.there z → OkAt g.blocks V r z)) :
    DownParV g'.blocks V := by
  unfold insertHop at h
  split at h
  · cases h; exact hd
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  cases hbt : b.fin
  case hop t =>
    simp only [hbt] at h
    split at h
    · cases h
    · cases h
      obtain ⟨F1, F2a, F2b, F3, F4⟩ := hF b t hb hbt
      have e := downParV_hopSplice hd hb hbt ho2 F1 F2a F2b F3 F4
      rw [spliceB, hbt] at e
      exact e
  all_goals simp [hbt] at h

#check @rfrom_agree
#check @rfrom_splice
#check @downParV_agree
#check @downParV_hopSplice
#check @downParV_insertHop

end Raw
end SkaModel
end Formalization
