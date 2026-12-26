import proofs.Total.Term

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (TERM) through the prelude of `+meet-lax`

`+insert-hop` is the one arm that moves the target of a block.  The prelude of `+meet-lax`
takes the lazy block `o`, which hops to `j`, and makes of it

    o  ->  oif  ->  o0, o1  ->  jn  ->  oin  ->  j

where `oif` is the `%brz` on the flag of the `%lax` need, `o0` and `o1` are the fork blocks of `+fork-need`, `jn`
is its join block and `oin` carries the old body of `o` and its old hop.  `+fork-need` writes `jn`, which hops to
`oin`, BEFORE `+insert-hop` makes `oin` a block: (TERM) does not hold in between, so the prelude is taken as one
step, with the six blocks written out (`TermB.insertHop`).

The rank: six times the old rank at an old label, and `6 * rank o - 5 .. 6 * rank o - 2` along the new chain,
which fits below `6 * rank o` and above `6 * rank j`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **(TERM) through the prelude of `+meet-lax`**: the six blocks that `+fork-need`, the `%brz` block and
`+insert-hop` write, in the order they are written. -/
theorem TermB.insertHop {bl : TM Blob} {bo o o0 o1 oin jn oif : Nat} (h : TermB bl bo) {b : Blob} {j : Jmp}
    (hb : HoonMap.get bl o = some b) (hf : b.fin = Termin.hop j)
    (e0 : o0 = bo) (e1 : o1 = bo + 1) (ein : oin = bo + 2) (ejn : jn = bo + 3) (eif : oif = bo + 4)
    {par : List Nat} {a0 a1 : List (Option Nat)} (p : Nat) (hp0 : a0 ≠ [] → par ≠ [])
    (hp1 : a1 ≠ [] → par ≠ []) :
    TermB (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put bl
      jn ⟨par, [], Termin.hop (jmp0 oin)⟩)
      o0 ⟨[], [], Termin.hop ⟨a0, jn⟩⟩)
      o1 ⟨[], [], Termin.hop ⟨a1, jn⟩⟩)
      oif ⟨[], [], Termin.brz p (jmp0 o0) (jmp0 o1)⟩)
      oin ⟨[], b.body, b.fin⟩)
      o { b with body := [], fin := Termin.hop ⟨[], oif⟩ }) (bo + 5) := by
  subst o0 o1 oin jn oif
  have ho := h.loc.lab o b hb
  have hpos := h.loc.pos
  have H := h.le (show bo ≤ bo + 5 by omega)
  have fr : ∀ k, bo ≤ k → HoonMap.get bl k = none := fun k hk => h.fresh hk
  have old : ∀ t, (HoonMap.get bl t).isSome = true → t < bo := fun t ht => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ht
    exact (h.loc.lab t x hx).2
  refine ⟨?_, ?_⟩
  · -- the local clauses, with the blocks put in an order where every target is there
    have L1 := H.loc.put_new (o := bo + 2) (b := ⟨[], b.body, b.fin⟩) (fr (bo + 2) (by omega)) (by omega) (by omega)
      (H.loc.fin o b hb)
    have g1 : (HoonMap.get (HoonMap.put bl (bo + 2) (⟨[], b.body, b.fin⟩ : Blob)) (bo + 2)).isSome = true := by
      rw [HoonMap.get_put, ite_eq_left rfl]; rfl
    have L2 := L1.put_new (o := bo + 3) (b := ⟨par, [], Termin.hop (jmp0 (bo + 2))⟩)
      (by rw [HoonMap.get_put, ite_eq_right (by omega)]; exact fr _ (by omega)) (by omega) (by omega)
      (FinOK.hop g1 rfl)
    have g2 : HoonMap.get (HoonMap.put (HoonMap.put bl (bo + 2) (⟨[], b.body, b.fin⟩ : Blob)) (bo + 3)
        (⟨par, [], Termin.hop (jmp0 (bo + 2))⟩ : Blob)) (bo + 3) = some ⟨par, [], Termin.hop (jmp0 (bo + 2))⟩ := by
      rw [HoonMap.get_put, ite_eq_left rfl]
    have L3 := L2.put_new (o := bo) (b := ⟨[], [], Termin.hop ⟨a0, bo + 3⟩⟩)
      (by rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]; exact fr _ (by omega))
      hpos (by omega) (FinOK.hopA g2 hp0)
    have L4 := L3.put_new (o := bo + 1) (b := ⟨[], [], Termin.hop ⟨a1, bo + 3⟩⟩)
      (by
        rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put,
          ite_eq_right (by omega)]
        exact fr _ (by omega))
      (by omega) (by omega)
      (FinOK.hopA (b' := ⟨par, [], Termin.hop (jmp0 (bo + 2))⟩)
        (by
          show HoonMap.get _ (bo + 3) = _
          rw [HoonMap.get_put, ite_eq_right (by omega)]; exact g2) hp1)
    have L5 := L4.put_new (o := bo + 4) (b := ⟨[], [], Termin.brz p (jmp0 bo) (jmp0 (bo + 1))⟩)
      (by
        rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put,
          ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]
        exact fr _ (by omega))
      (by omega) (by omega)
      (FinOK.two (z := jmp0 bo) (o := jmp0 (bo + 1)) rfl (fun _ _ _ _ e => by cases e)
        (by
          show (HoonMap.get _ bo).isSome = true
          rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]; rfl) rfl
        (by
          show (HoonMap.get _ (bo + 1)).isSome = true
          rw [HoonMap.get_put, ite_eq_left rfl]; rfl) rfl)
    have L6 := L5.put_old (o := o) (b0 := b) (b := { b with body := [], fin := Termin.hop ⟨[], bo + 4⟩ })
      (by
        rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put,
          ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]
        exact hb)
      (FinOK.hop (t := ⟨[], bo + 4⟩) (by
        show (HoonMap.get _ (bo + 4)).isSome = true
        rw [HoonMap.get_put, ite_eq_left rfl]; rfl) rfl) id
    refine L6.congr fun k => ?_
    simp only [HoonMap.get_put]
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  · -- the rank
    obtain ⟨rank, hr⟩ := h.acyc
    have hj : rank j.there < rank o := hr o b hb j.there (by rw [hf]; exact List.mem_singleton.2 rfl)
    have hjb : j.there < bo :=
      old _ ((h.loc.fin o b hb).tgt j.there (by rw [hf]; exact List.mem_singleton.2 rfl))
    let rank' : Nat → Nat := fun x =>
      if x = bo + 2 then 6 * rank o - 5 else if x = bo + 3 then 6 * rank o - 4
      else if x = bo then 6 * rank o - 3 else if x = bo + 1 then 6 * rank o - 3
      else if x = bo + 4 then 6 * rank o - 2 else 6 * rank x
    have rold : ∀ x, x < bo → rank' x = 6 * rank x := fun x hx => by
      show (if x = bo + 2 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have r2 : rank' (bo + 2) = 6 * rank o - 5 := by
      show (if bo + 2 = bo + 2 then _ else _) = _
      rw [ite_eq_left rfl]
    have r3 : rank' (bo + 3) = 6 * rank o - 4 := by
      show (if bo + 3 = bo + 2 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_left rfl]
    have r0 : rank' bo = 6 * rank o - 3 := by
      show (if bo = bo + 2 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have r1 : rank' (bo + 1) = 6 * rank o - 3 := by
      show (if bo + 1 = bo + 2 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have r4 : rank' (bo + 4) = 6 * rank o - 2 := by
      show (if bo + 4 = bo + 2 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨rank', fun k x hx t ht => ?_⟩
    rw [HoonMap.get_put] at hx
    by_cases c1 : k = o
    · rw [ite_eq_left c1] at hx; cases hx
      have et : t = bo + 4 := List.mem_singleton.1 ht
      rw [et, c1, r4, rold o ho.2]; omega
    rw [ite_eq_right c1, HoonMap.get_put] at hx
    by_cases c2 : k = bo + 2
    · rw [ite_eq_left c2] at hx; cases hx
      have ht' : t ∈ finTargets b.fin := ht
      rw [hf] at ht'
      have et : t = j.there := List.mem_singleton.1 ht'
      rw [et, c2, r2, rold _ hjb]; omega
    rw [ite_eq_right c2, HoonMap.get_put] at hx
    by_cases c3 : k = bo + 4
    · rw [ite_eq_left c3] at hx; cases hx
      have et : t = bo ∨ t = bo + 1 := by
        have ht' : t ∈ [bo, bo + 1] := ht
        simpa using ht'
      rcases et with et | et
      · rw [et, c3, r0, r4]; omega
      · rw [et, c3, r1, r4]; omega
    rw [ite_eq_right c3, HoonMap.get_put] at hx
    by_cases c4 : k = bo + 1
    · rw [ite_eq_left c4] at hx; cases hx
      have et : t = bo + 3 := List.mem_singleton.1 ht
      rw [et, c4, r3, r1]; omega
    rw [ite_eq_right c4, HoonMap.get_put] at hx
    by_cases c5 : k = bo
    · rw [ite_eq_left c5] at hx; cases hx
      have et : t = bo + 3 := List.mem_singleton.1 ht
      rw [et, c5, r3, r0]; omega
    rw [ite_eq_right c5, HoonMap.get_put] at hx
    by_cases c6 : k = bo + 3
    · rw [ite_eq_left c6] at hx; cases hx
      have et : t = bo + 2 := List.mem_singleton.1 ht
      rw [et, c6, r2, r3]; omega
    rw [ite_eq_right c6] at hx
    have hk := (h.loc.lab k x hx).2
    have htb := old t ((h.loc.fin k x hx).tgt t ht)
    have := hr k x hx t ht
    rw [rold t htb, rold k hk]; omega

end Formalization.SkaModel.Total
