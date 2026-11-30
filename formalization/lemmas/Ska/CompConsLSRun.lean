import lemmas.Ska.CompConsLS

/-!
# The cons under a flat lazy goal: `lokS_consP`

README Gaps 12.24.  The cons `[p q]` under `%next L th` with `L` flat:
`+split` of the sure need at the block `o` (`split`, the fork-free arm of
`CompSplit.lean`), then of every bond's need at its own block (`SplitBs`),
the tail, the head, `+copy` of the sure needs (`copy`) and the merge of the
bonds (`MergeBs`); `pairLS_ok` composes them.

* `splitL_flat`, `copyL_flat'`: `+split` and `+copy` of flat needs as the
  fork-free arm followed by the loop over the bonds.
* `splitAt_of_splitBs`: `SplitAt` at every goal entry, from `SplitBs`.
* `lokS_consP`: the cons whose parts are call-free and meet `LOKS` meets
  `LOKS` (no `+past`: both `+past`s are the identity for call-free parts).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`+split` of a flat need**: the fork-free arm on the sure need, then
the loop over the bonds. -/
theorem splitL_flat {L : Lazy S} (hL : Flat L) {th : Jmp} {g0 g'' : Gen Map} {hed tel : Lazy S} {o : Nat}
    (h : splitL ⟨L, th⟩ g0 = some ((hed, tel, o), g'')) :
    ∃ (sh st : Sure S) (gS : Gen Map) (bh bt : List (Nat × Lazy S)),
      Comp.split ⟨L.sure, th⟩ g0 = some ((sh, st, o), gS) ∧ SplitBs L.bond bh bt gS g'' ∧
      hed = mk sh [] (bh.filter fun e => !(lazyEmpty e.2)) ∧ tel = mk st [] (bt.filter fun e => !(lazyEmpty e.2)) := by
  unfold splitL at h
  obtain ⟨o', g1, h1, h⟩ := bind_some h
  rw [emit_apply] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨⟨hd, tl⟩, g2, h2, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  have eL : L = mk L.sure [] L.bond := by rw [← hL.1]; exact (eta L).symm
  rw [eL] at h2
  obtain ⟨sh, st, gS, bh, bt, hs, hb, he⟩ := splitLoop_flat hL.2 h2
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨sh, st, gS, bh, bt, ?_, hb, rfl, rfl⟩
  simp only [Comp.split, bind_apply, emit_apply, Option.bind_some, hs, pure_apply]

/-- **`+copy` of two flat needs**: the fork-free arm on the sure needs,
then the merge of the bonds. -/
theorem copyL_flat' {first : NextL S} {second : Lazy S} (hf1 : Flat first.laz) (hf2 : Flat second)
    {g g' : Gen Map} {nex : NextL S} (h : copyL first second g = some (nex, g')) :
    ∃ (n : Next S) (g3 : Gen Map) (r : List (Nat × Lazy S)),
      copy ⟨first.laz.sure, first.th⟩ second.sure g = some (n, g3) ∧
      MergeBs (index (Map := Map) (fun e : Nat × Lazy S => e.1) second.bond) first.laz.bond r g3 g' ∧
      nex = pairRes n r second.bond first.laz.bond := by
  obtain ⟨eth, hc⟩ := copyL_flat hf1 hf2 h
  obtain ⟨ned, ops, g1, g2, r, h1, h2, hM, el⟩ := copyLazyL_flat hf1.2 hf2.2 hc
  refine ⟨⟨⟨ned, HoonSet.uni first.laz.sure.lok second.sure.lok⟩, jmp0 g.bo⟩, g2, r, ?_, hM, ?_⟩
  · simp only [copy, copyLazy, bind_apply, emit_apply, Option.bind_some, h1, h2, pure_apply]
  · rcases nex with ⟨laz, th'⟩
    simp only at eth el
    subst eth el
    rfl

/-- **`SplitAt` at every goal entry**, from the loop of `+split` over flat
bonds. -/
theorem splitAt_of_splitBs {b bh bt : List (Nat × Lazy S)} (hf : FlatB b) {sh0 st0 : Sure S} {gS g'' : Gen Map}
    (hb : SplitBs b bh bt gS g'') (hd : gS.drop = false) (hn : (b.map Prod.fst).Nodup)
    (hblk : ∀ e ∈ b, ∃ B fin, HoonMap.get gS.blocks e.1 = some ⟨[], B, fin⟩)
    (hreg : ∀ e ∈ b, Distinct e.2.sure.ned ∧ ∀ x, NMem e.2.sure.ned x → x < gS.re)
    (hcl : ∀ e ∈ b, Clean e.2.sure.ned) :
    ∃ PB : Nat → List Pole, Pref gS g'' PB ∧ (∀ k, k ∉ b.map Prod.fst → PB k = []) ∧ FlatB bh ∧ FlatB bt ∧
      bh.map Prod.fst = b.map Prod.fst ∧ bt.map Prod.fst = b.map Prod.fst ∧
      ∀ e ∈ b, ∃ sh st, SplitAt (Map := Map) e (mk sh0 [] (bh.filter fun e => !(lazyEmpty e.2)))
        (mk st0 [] (bt.filter fun e => !(lazyEmpty e.2))) (PB e.1) gS.re g''.re sh st := by
  obtain ⟨eh, et, fh, ft, P, PP, Pout, Pin⟩ := hb.spec hd hn hblk
  have hnh : (bh.map Prod.fst).Nodup := by rw [eh]; exact hn
  have hnt : (bt.map Prod.fst).Nodup := by rw [et]; exact hn
  refine ⟨P, PP, Pout, fh, ft, eh, et, fun e he => ?_⟩
  obtain ⟨s, sh, st, g1, g2, es, mh, mt, l1, l2, dd, bb, sp, pp⟩ := Pin e he
  obtain ⟨B0, fin0, hb0⟩ := hblk e he
  obtain ⟨A, PA, M1, M2, CL, RA, RB, SD⟩ := splitSure_ok sp dd (bb B0 fin0 hb0)
  have hPA : P e.1 = A := pp A PA
  have ess : e.2.sure = s := by rw [es]; rfl
  obtain ⟨dsd, rsd⟩ := hreg e he
  rw [ess] at dsd rsd
  obtain ⟨Dh, Dt, Dht, F, Sm⟩ := SD dsd (fun y hy => by have := rsd y hy; omega)
  have prune : ∀ (bx : List (Nat × Lazy S)) (sx : Sure S), (bx.map Prod.fst).Nodup → (e.1, ofSure sx) ∈ bx →
      (e.1, ofSure sx) ∈ bx.filter (fun e => !(lazyEmpty e.2)) ∨
      (e.1 ∉ (bx.filter fun e => !(lazyEmpty e.2)).map Prod.fst ∧ sx.ned = Need.none ∧ HoonSet.small sx.lok = true) := by
    intro bx sx hnx hm
    cases hle : lazyEmpty (ofSure sx) with
    | false => exact Or.inl (List.mem_filter.mpr ⟨hm, by simp [hle]⟩)
    | true =>
      refine Or.inr ⟨fun hk => ?_, ?_, ?_⟩
      · obtain ⟨e', he', ee⟩ := List.mem_map.mp hk
        obtain ⟨he'1, he'2⟩ := List.mem_filter.mp he'
        have : e' = (e.1, ofSure sx) := eq_of_label hnx he'1 hm ee
        subst this
        simp [hle] at he'2
      · simp [lazyEmpty, ofSure] at hle; exact of_decide_eq_true hle.1
      · simp [lazyEmpty, ofSure] at hle; exact hle.2
  have regsA : RegsIn (fun x => NMem e.2.sure.ned x ∨ (gS.re ≤ x ∧ x < g''.re)) A := by
    have R1 := RA (fun x => x < g''.re → NMem s.ned x ∨ gS.re ≤ x) (fun x hx _ => Or.inl hx)
      (fun x hx _ => Or.inr (by omega))
    have R2 := RB (fun x hx => by have := rsd x hx; omega)
    intro p hp x hx
    have b2 : x < g2.re := R2 p hp x hx
    rcases R1 p hp x hx (by omega) with a | a
    · exact Or.inl (by rw [ess]; exact a)
    · exact Or.inr ⟨a, by omega⟩
  refine ⟨sh, st, ⟨hf e he, ?_, ?_, fun y hy => ?_, fun y hy => ?_, Dh, Dt, Dht, (CL (by rw [← ess]; exact hcl e he)).1,
    (CL (by rw [← ess]; exact hcl e he)).2, ?_, by rw [hPA]; exact regsA, ?_⟩⟩
  · exact prune bh sh hnh mh
  · exact prune bt st hnt mt
  · rw [ess]
    rcases M1 y hy with a | a
    · exact Or.inl a
    · exact Or.inr ⟨by omega, by omega⟩
  · rw [ess]
    rcases M2 y hy with a | a
    · exact Or.inl a
    · exact Or.inr ⟨by omega, by omega⟩
  · rw [ess]; exact F
  · intro lib σ O c gul st' t R a b ha hb'
    rw [hPA, ess]
    exact Sm lib σ O c gul st' t R a b ha hb'

/-! ## The sure part stays clean -/

theorem clean_splitLoop {l : Lazy S} {o : Nat} {g g' : Gen Map} {x : Lazy S × Lazy S}
    (h : splitLoop l o g = some (x, g')) (hc : Clean l.sure.ned) : Clean x.1.sure.ned ∧ Clean x.2.sure.ned := by
  rcases l with ⟨s, f, b⟩
  rw [splitLoop] at h
  obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
  have C1 : Clean sh.ned ∧ Clean st.ned := by
    simp only [splitSure] at h1
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨⟨⟨nh, nt⟩, g2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
    exact clean_splitNeed h3 hc
  cases hfb : (f.isEmpty && b.isEmpty)
  · simp only [fork_mk, bond_mk, hfb, Bool.false_eq_true, if_false] at h
    obtain ⟨_, _, _, h⟩ := bind_some h
    obtain ⟨_, _, _, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact C1
  · simp only [fork_mk, bond_mk, hfb, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact C1

theorem clean_copyLazyL {o : Nat} {a b l : Lazy S} {g g' : Gen Map} (h : copyLazyL o a b g = some (l, g'))
    (ha : Clean a.sure.ned) (hb : Clean b.sure.ned) : Clean l.sure.ned := by
  rcases a with ⟨s1, f1, b1⟩
  rw [copyLazyL] at h
  obtain ⟨⟨ned, ops⟩, g1, h1, h⟩ := bind_some h
  obtain ⟨_, _, _, h⟩ := bind_some h
  obtain ⟨_, _, _, h⟩ := bind_some h
  obtain ⟨_, _, _, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact clean_copyNeed _ _ _ _ _ _ h1 ha hb

end Comp
end SkaModel
end Formalization
