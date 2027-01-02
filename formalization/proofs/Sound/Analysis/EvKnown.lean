import proofs.Sound.Analysis.EvModel
import proofs.Sound.Analysis.SockNorm

/-!
# What the door `+ev` knows of a noun that reaches the call

The facts on one noun `y` that reaches the call (`RP`), about the sock `suk` and the provenance `src` of the call's
subject, at a path of it:

* `known_all`: a part that the sock knows whole is that noun on `y`, if `W` covers its provenance;
* `built_cell`: where `+built:ev` says yes, `y` has a cell;
* `hasAt`: where `+has:ev` says yes of an axis, the sock knows a cell at its parent;
* `distribute_inv`, `distribute_part`: what `distribute` covers, from the paths of a cape.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

/-! ## Paths -/

theorem isCellO_of_child : ∀ (q : List Bool) (o : Option Noun) (b : Bool) (ρ : List Bool) (z : Noun),
    slotO o (q ++ b :: ρ) = some z → IsCellO (slotO o q) := by
  intro q o b ρ z h
  rw [slotO_app] at h
  cases hq : slotO o q with
  | none => rw [hq] at h; cases h
  | some n =>
    rw [hq] at h
    cases n with
    | atom _ => cases b <;> cases h
    | cell _ _ => exact trivial

theorem isCellO_of_below {q ρ : List Bool} {o : Option Noun} (h : IsCellO (slotO o (q ++ ρ))) : IsCellO (slotO o q) := by
  cases ρ with
  | nil => simpa using h
  | cons b ρ =>
    cases e : slotO o (q ++ b :: ρ) with
    | none => rw [e] at h; exact absurd h id
    | some z => exact isCellO_of_child q o b ρ z e

theorem capeAt_yes_ne_cell (a b : Cape) : ∀ π, capeAt Cape.yes π ≠ Cape.cell a b
  | [] => by simp [capeAt]
  | _ :: _ => by simp [capeAt]

/-- Where the sock has a cell of capes, so has its cape. -/
theorem capeAt_of_sockAt {a b : Cape} {d : Noun} : ∀ (π : List Bool) (S : Sock),
    sockAt S π = Sock.mk (Cape.cell a b) d → capeAt S.capeD π = Cape.cell a b
  | [], S, h => by
    have h : S = _ := h
    subst h; rfl
  | x :: π, S, h => by
    have ih : capeAt (if x then So.tel S else So.hed S).capeD π = Cape.cell a b :=
      capeAt_of_sockAt π _ (by cases x <;> exact h)
    cases S with
    | void => cases x <;> exact absurd ih (by simp [So.hed, So.tel, Sock.capeD, capeAt_no])
    | mk c e =>
      cases c with
      | no => cases x <;> exact absurd ih (by simp [So.hed, So.tel, Sock.capeD, Sock.dunno, capeAt_no])
      | yes =>
        cases e with
        | atom _ => cases x <;> exact absurd ih (by simp [So.hed, So.tel, Sock.capeD, Sock.dunno, capeAt_no])
        | cell _ _ => cases x <;> exact absurd ih (capeAt_yes_ne_cell a b π)
      | cell _ _ =>
        cases e with
        | atom _ => cases x <;> exact absurd ih (by simp [So.hed, So.tel, Sock.capeD, Sock.dunno, capeAt_no])
        | cell _ _ => cases x <;> exact ih

/-- Where the sock of a noun knows something of a part, the noun has the part. -/
theorem data_of_sockAt {c' : Cape} {d' : Noun} (hc : c' ≠ Cape.no) : ∀ (π : List Bool) (c : Cape) (d : Noun),
    sockAt (Sock.mk c d) π = Sock.mk c' d' → slotAtPath d π = some d'
  | [], c, d, h => by cases h; cases d' <;> rfl
  | x :: π, c, d, h => by
    have hd : ∀ π, sockAt Sock.dunno π ≠ Sock.mk c' d' := fun π e => by
      rw [sockAt_dunno] at e; cases e; exact hc rfl
    cases c with
    | no => cases x <;> exact absurd h (hd π)
    | yes =>
      cases d with
      | atom _ => cases x <;> exact absurd h (hd π)
      | cell _ _ => cases x <;> exact data_of_sockAt hc π _ _ h
    | cell _ _ =>
      cases d with
      | atom _ => cases x <;> exact absurd h (hd π)
      | cell _ _ => cases x <;> exact data_of_sockAt hc π _ _ h

/-! ## `distribute` -/

/-- A path that `distribute` covers is that of an axis in the provenance of a part that the cape covers. -/
theorem distribute_inv : ∀ (s : Noun) (c : Cape) (q : List Bool), (distribute c s).Has q →
    ∃ π r a q', c.Has (π ++ r) ∧ springAt s π = A a ∧ a ≠ 0 ∧ axisPath a = some q' ∧ q = q' ++ r := by
  intro s
  induction s with
  | atom a =>
    intro c q h
    cases a with
    | zero => exact absurd h id
    | succ k =>
      unfold distribute at h
      by_cases hc : c = Cape.no
      · simp only [hc, ite_true] at h; exact absurd h id
      · simp only [hc, ite_false, Ca.pat, Nat.add_one_ne_zero, Option.getD_some] at h
        obtain ⟨q', hq'⟩ := axisPath_pos (k + 1) (by omega)
        obtain ⟨r, e, hr⟩ := (patLoop_has (k + 1) c q' (by omega) hq' q).1 h
        exact ⟨[], r, k + 1, q', hr, rfl, by omega, hq', e⟩
  | cell sh st ih1 ih2 =>
    intro c q h
    unfold distribute at h
    by_cases hc : c = Cape.no
    · simp only [hc, ite_true] at h; exact absurd h id
    · simp only [hc, ite_false] at h
      cases c with
      | no => exact absurd rfl hc
      | yes =>
        rcases (uni_has _ _ _).1 h with h | h
        · obtain ⟨π, r, a, q', _, h2⟩ := ih1 _ _ h; exact ⟨false :: π, r, a, q', trivial, h2⟩
        · obtain ⟨π, r, a, q', _, h2⟩ := ih2 _ _ h; exact ⟨true :: π, r, a, q', trivial, h2⟩
      | cell p t =>
        rcases (uni_has _ _ _).1 h with h | h
        · obtain ⟨π, r, a, q', h1, h2⟩ := ih1 _ _ h; exact ⟨false :: π, r, a, q', h1, h2⟩
        · obtain ⟨π, r, a, q', h1, h2⟩ := ih2 _ _ h; exact ⟨true :: π, r, a, q', h1, h2⟩

theorem distribute_mono {c c' : Cape} (h : ∀ q, c.Has q → c'.Has q) (s : Noun) (q : List Bool)
    (hq : (distribute c s).Has q) : (distribute c' s).Has q := by
  obtain ⟨π, r, a, q', h1, h2, h3, h4, rfl⟩ := distribute_inv s c q hq
  exact distribute_has s c' π r a q' (h _ h1) h2 h3 h4

/-- The use of a whole part is in the use of the noun, if the cape covers the part. -/
theorem distribute_part {c : Cape} {s : Noun} {p : List Bool} (h : ∀ r, c.Has (p ++ r)) (q : List Bool)
    (hq : (distribute Cape.yes (springAt s p)).Has q) : (distribute c s).Has q := by
  obtain ⟨π, r, a, q', _, h2, h3, h4, rfl⟩ := distribute_inv _ _ q hq
  exact distribute_has s c (p ++ π) r a q' (by rw [List.append_assoc]; exact h _) (by rw [springAt_app]; exact h2) h3 h4

/-! ## Parts that are known -/

theorem all_isNo : ∀ {c : Cape}, Ca.all c = true → c.isNo = false
  | Cape.yes, _ => rfl
  | Cape.no, h => by simp [Ca.all] at h
  | Cape.cell a b, h => by
    simp only [Ca.all, Bool.and_eq_true] at h
    simp [Cape.isNo, all_isNo h.1]

/-- A cell of capes that knows something and has an atom for its data fits nothing. -/
theorem fitsOpt_atom {a b : Cape} {k : Nat} {o : Option Noun} (hn : (Cape.cell a b).isNo = false)
    (h : FitsOpt (Sock.mk (Cape.cell a b) (A k)) o) : False := by
  cases o with
  | none => obtain ⟨_, _, e, h⟩ := h; cases e; rw [hn] at h; cases h
  | some n =>
    rcases h with h | ⟨_, _, _, _, e, _⟩
    · rw [show (a.isNo && b.isNo) = (Cape.cell a b).isNo from rfl, hn] at h; cases h
    · cases e

section
variable {x : Noun} {o : Option Noun} {bus S : Sock} {σ : Noun} {W : Cape}

/-- `known_part'` for every cape that knows all, as `[& &]`. -/
theorem known_all (hp : ProvO x S σ o) (hst : StatOK bus S σ) (hX : Fits (Ca.app W bus) x) (π0 : List Bool)
    (hW : ∀ q, (distribute Cape.yes (springAt σ π0)).Has q → W.Has q) :
    ∀ (c : Cape) (F : Noun) (ρ : List Bool), Ca.all c = true → sockAt S (π0 ++ ρ) = Sock.mk c F →
      slotO o (π0 ++ ρ) = some F := by
  intro c
  induction c with
  | no => intro F ρ h; simp [Ca.all] at h
  | yes => intro F ρ _ hs; exact known_part' hp hst hX π0 hW _ ρ F rfl hs
  | cell a b ih1 ih2 =>
    intro F ρ hall hs
    have hn := all_isNo hall
    cases F with
    | atom k =>
      exfalso
      cases e : springAt σ (π0 ++ ρ) with
      | cell _ _ =>
        have hc := hst.shape hp.nonvoid (π0 ++ ρ) (by rw [e]; rfl)
        rw [hs] at hc; exact hc
      | atom i =>
        by_cases hi : i = 0
        · subst hi
          have := hp.const _ e
          rw [hs] at this
          exact fitsOpt_atom hn this
        · obtain ⟨q, hq, hg⟩ := hst.stat hp.nonvoid _ i e hi
          have h1 : FitsOpt (sockAt (Ca.app W bus) q) (slotO (some x) q) := fitsOpt_sockAt q hX
          have e' : springAt (springAt σ π0) ρ = A i := by rw [← springAt_app]; exact e
          have h2 := fitsOpt_app_part q W bus _
            (fun r => hW _ (distribute_has (springAt σ π0) Cape.yes ρ r i q trivial e' hi hq)) h1
          have h3 := hg.fitsOpt _ h2
          rw [hs] at h3
          exact fitsOpt_atom hn h3
    | cell F1 F2 =>
      simp only [Ca.all, Bool.and_eq_true] at hall
      have a1 := ih1 F1 (ρ ++ [false]) hall.1 (by rw [← List.append_assoc, sockAt_app, hs]; rfl)
      have a2 := ih2 F2 (ρ ++ [true]) hall.2 (by rw [← List.append_assoc, sockAt_app, hs]; rfl)
      rw [← List.append_assoc, slotO_app] at a1 a2
      exact slotO_eq_cell a1 a2

/-- A part with no provenance of which the sock has a cell of capes is a cell. -/
theorem const_cell (hp : ProvO x S σ o) {π : List Bool} (e : springAt σ π = A 0) {a b : Cape} {d : Noun}
    (hs : sockAt S π = Sock.mk (Cape.cell a b) d) : IsCellO (slotO o π) := by
  cases hn : (Cape.cell a b).isNo with
  | true =>
    obtain ⟨ρ, hρ⟩ := isNo_dark a b hn
    refine isCellO_of_below (ρ := ρ) (hp.dark (π ++ ρ) ?_ ?_)
    · intro i hi
      rw [springAt_app, e, springAt_zero] at hi
      cases hi; rfl
    · rw [capeAt_app, capeAt_of_sockAt π S hs]; exact hρ
  | false =>
    have h := hp.const π e
    rw [hs] at h
    cases ho : slotO o π with
    | none =>
      rw [ho] at h
      obtain ⟨_, _, e, h⟩ := h; cases e; rw [hn] at h; cases h
    | some n =>
      rw [ho] at h
      rcases h with h | ⟨_, _, _, _, _, e, _⟩
      · rw [show (a.isNo && b.isNo) = (Cape.cell a b).isNo from rfl, hn] at h; cases h
      · rw [e]; exact trivial

/-- **The loop of `+built:ev`**: a part with the provenance `p`, under which the sock knows one with no provenance, is
there, and it is a cell if `p` is one. -/
theorem built_loop (hp : ProvO x S σ o) (hst : StatOK bus S σ) : ∀ (p : Noun) (c : Cape) (d : Noun) (q : List Bool),
    evBuiltLoop p c = true → springAt σ q = p → sockAt S q = Sock.mk c d →
      (∃ z, slotO o q = some z) ∧ (isCellN p = true → IsCellO (slotO o q)) := by
  intro p
  induction p with
  | atom i =>
    intro c d q h e hs
    refine ⟨?_, fun h => by cases h⟩
    cases c with
    | no => simp [evBuiltLoop] at h
    | yes =>
      simp only [evBuiltLoop, beq_iff_eq] at h; subst h
      have := hp.const q e
      rw [hs] at this
      exact ⟨d, fitsOpt_yes this⟩
    | cell a b =>
      simp only [evBuiltLoop, beq_iff_eq] at h; subst h
      have := const_cell hp e hs
      cases ho : slotO o q with
      | none => rw [ho] at this; exact absurd this id
      | some z => exact ⟨z, rfl⟩
  | cell l r ih1 ih2 =>
    intro c d q h e hs
    have hc := hst.shape hp.nonvoid q (by rw [e]; rfl)
    rw [hs] at hc
    have key : IsCellO (slotO o q) := by
      have sub : ∀ (b : Bool), (∃ z, slotO o (q ++ [b]) = some z) → IsCellO (slotO o q) :=
        fun b ⟨z, hz⟩ => isCellO_of_child q o b [] z hz
      cases d with
      | atom _ => cases c <;> first | (simp [evBuiltLoop] at h; done) | exact absurd hc id
      | cell d1 d2 =>
        cases c with
        | no => simp [evBuiltLoop] at h
        | yes =>
          simp only [evBuiltLoop, Bool.or_eq_true] at h
          rcases h with h | h
          · exact sub false (ih1 _ d1 (q ++ [false]) h (by rw [springAt_app, e]; rfl) (by rw [sockAt_app, hs]; rfl)).1
          · exact sub true (ih2 _ d2 (q ++ [true]) h (by rw [springAt_app, e]; rfl) (by rw [sockAt_app, hs]; rfl)).1
        | cell a b =>
          simp only [evBuiltLoop, Bool.or_eq_true] at h
          rcases h with h | h
          · exact sub false (ih1 _ d1 (q ++ [false]) h (by rw [springAt_app, e]; rfl) (by rw [sockAt_app, hs]; rfl)).1
          · exact sub true (ih2 _ d2 (q ++ [true]) h (by rw [springAt_app, e]; rfl) (by rw [sockAt_app, hs]; rfl)).1
    refine ⟨?_, fun _ => key⟩
    cases ho : slotO o q with
    | none => rw [ho] at key; exact absurd key id
    | some z => exact ⟨z, rfl⟩

end

theorem slot_springAt {σ : Noun} {a : Nat} {q : List Bool} (ha : a ≠ 0) (hq : axisPath a = some q) :
    Pi.slot σ a = springAt σ q := by
  have := springAt_slot a σ q [] (by omega) hq
  rw [List.append_nil] at this
  exact this

/-- **`+built:ev` says what it means.** -/
theorem built_cell {D : EvDoor} {x y : Noun} {bus : Sock} {a : Nat} {q : List Bool} (ha : a ≠ 0) (hq : axisPath a = some q)
    (hp : ProvR x D.suk D.src y) (hst : StatOK bus D.suk D.src) (h : D.built a = some true) :
    IsCellO (slotAtPath y q) := by
  unfold EvDoor.built at h
  rw [slot_springAt ha hq, pull_eq_sockAt (by omega) hq] at h
  split at h
  · cases h
  · rename_i l r e
    simp only [Option.map_some, Option.some.injEq] at h
    cases hs : sockAt D.suk q with
    | void => rw [hs] at h; cases h
    | mk c d =>
      rw [hs] at h
      exact (built_loop (provO_iff.mpr hp) hst _ c d q h e hs).2 rfl

/-! ## `+has:ev` -/

/-- The sock knows a cell at the axis `i`. -/
def ShyKnown (suk : Sock) (i : Nat) : Prop :=
  ∃ q c d1 d2, axisPath i = some q ∧ sockAt suk q = Sock.mk c (C d1 d2) ∧ c ≠ Cape.no

theorem hasCD_cell {c : Cape} {d : Noun} {a : Nat} (ha : 2 ≤ a) (h : evHasCD c d a = true) :
    c ≠ Cape.no ∧ ∃ d1 d2, d = C d1 d2 := by
  have h1 : (a == 1) = false := by simp; omega
  cases d with
  | atom k => cases c <;> simp [evHasCD, h1, slot?_cap ha] at h
  | cell d1 d2 =>
    cases c with
    | no => simp [evHasCD, h1] at h
    | yes => exact ⟨by simp, _, _, rfl⟩
    | cell _ _ => exact ⟨by simp, _, _, rfl⟩

theorem hasCD_parent (b : Bool) : ∀ (q : List Bool) (c : Cape) (d : Noun) (a : Nat), 2 ≤ a → axisPath a = some (q ++ [b]) →
    evHasCD c d a = true → ∃ c' d1 d2, sockAt (Sock.mk c d) q = Sock.mk c' (C d1 d2) ∧ c' ≠ Cape.no
  | [], c, d, a, ha, _, h => by
    obtain ⟨hc, d1, d2, rfl⟩ := hasCD_cell ha h
    exact ⟨c, d1, d2, rfl, hc⟩
  | x :: q, c, d, a, ha, hq, h => by
    obtain ⟨hc, d1, d2, rfl⟩ := hasCD_cell ha h
    rw [axisPath_cap a ha] at hq
    obtain ⟨q', hq', e⟩ := Option.map_eq_some_iff.1 hq
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨ex, rfl⟩ := e
    have hm : 2 ≤ mas a := by
      have h1 := mas_pos a ha
      rcases Nat.lt_or_ge (mas a) 2 with h | h
      · have : mas a = 1 := by omega
        rw [this, axisPath_one] at hq'
        simp at hq'
      · exact h
    have h1 : (a == 1) = false := by simp; omega
    have h1' : a ≠ 1 := by omega
    have key : ∃ c1 d3, sockAt (Sock.mk c (C d1 d2)) (x :: q) = sockAt (Sock.mk c1 d3) q ∧ evHasCD c1 d3 (mas a) = true := by
      rcases cap_cases a ha with hca | hca
      · have : x = false := by rw [← ex]; simp [hca]
        subst this
        cases c with
        | no => exact absurd rfl hc
        | yes =>
          refine ⟨Cape.yes, d1, rfl, ?_⟩
          simp only [evHasCD, h1, slot?_cap ha, hca, ite_true, Bool.false_or] at h
          simp [evHasCD, h]
        | cell ch ct =>
          refine ⟨ch, d1, rfl, ?_⟩
          simpa [evHasCD, h1', hca] using h
      · have : x = true := by rw [← ex]; simp [hca]
        subst this
        have hc2 : ¬ cap a = 2 := by omega
        cases c with
        | no => exact absurd rfl hc
        | yes =>
          refine ⟨Cape.yes, d2, rfl, ?_⟩
          simp only [evHasCD, h1, slot?_cap ha, hc2, ite_false, Bool.false_or] at h
          simp [evHasCD, h]
        | cell ch ct =>
          refine ⟨ct, d2, rfl, ?_⟩
          simpa [evHasCD, h1', hc2] using h
    obtain ⟨c1, d3, e1, h2⟩ := key
    rw [e1]
    exact hasCD_parent b q c1 d3 (mas a) hm hq' h2

/-- **Where the sock has an axis, it knows a cell at the parent.** -/
theorem has_parent {D : EvDoor} {a : Nat} (ha : 2 ≤ a) (h : D.has a = true) : ShyKnown D.suk (a / 2) := by
  obtain ⟨q, hq⟩ := axisPath_pos (a / 2) (by omega)
  have hq2 := axisPath_step a ha
  rw [hq] at hq2
  unfold EvDoor.has at h
  cases hs : D.suk with
  | void => rw [hs] at h; simp at h; omega
  | mk c d =>
    rw [hs] at h
    obtain ⟨c', d1, d2, e, hc⟩ := hasCD_parent _ q c d a ha hq2 h
    exact ⟨q, c', d1, d2, hq, e, hc⟩

end Ana
end SkaModel
end Formalization
