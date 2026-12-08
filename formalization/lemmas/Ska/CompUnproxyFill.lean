import lemmas.Ska.CompUnproxyRegs

/-!
# The registers the fill ops of `+coerce-lazy` mention

The second piece of the register facts that `finishLF_compDoneU` needs
(README, Gaps 12.2): the ops `+coerce-lazy` puts in front of a block mention
only the input registers, the registers of the lazy need taken there and
registers allocated in the coercion.

* `sureLoop_regs`: the ops of `sure-loop` from `ned` into `tgt` mention only
  registers of `ned`, of `tgt` and registers at or above the start's `re`.
* `Front.uniq`: the ops `Front` puts in front of a block that exists are
  unique, so the `A` of `sureLoop_regs` is the `A` of `sureLoop_spec`.
* `coerceLazy_regs`: the ops of one coercion mention only registers of the
  input need `ned`, of the lazy need `laz.ned` and fresh registers (the
  target of `+sure-require-look` is made of `laz.ned` and fresh registers,
  `SureOK.mem`).
* `coerceList_regs`, `coerceLazyL_regs`: the same at every label of a lazy
  tree, with the needs of all the entries there (track B20: the labels may
  repeat); `FillRegs.ofNodup` is the old form at one entry.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `sure-loop` at a `%none` part: `+kern-need` from the register of `.up`. -/
theorem sureNone_regs (P : Nat → Prop) {o : Nat} (up : Option (Nat × Nat)) (tgt : Need) (g g' : Gen Map) (u : Unit)
    (h : sureNone o up tgt g = some (u, g')) (hd : g.drop = false) (pu : ∀ r a, up = some (r, a) → P r)
    (ht : ∀ x, NMem tgt x → P x) (hg : ∀ x, g.re ≤ x → P x) : ∃ A, Front o g g' A ∧ RegsIn P A := by
  unfold sureNone at h
  by_cases e : tgt = Need.none
  · rw [if_pos e] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨[], Front.refl g, RegsIn.nil P⟩
  rw [if_neg e] at h
  match up, h, pu with
  | Option.none, h, _ => cases h
  | some (r, a), h, pu =>
    obtain ⟨ops, g1, h1, h2⟩ := bind_some h
    have RR := kernLoop_regs P (fromPath tgt a) r [] g g1 ops h1 (pu r a rfl)
      (fun x hx => ht x (nmem_fromPath tgt a x hx)) hg (RegsIn.nil P)
    obtain ⟨A, rfl, K⟩ := kernLoop_spec (fromPath tgt a) r [] g g1 ops h1
    obtain ⟨n, rfl⟩ := K.gen
    have F := (front_reg (o := o) g K.le).trans (front_addOps h2 hd)
    simp only [List.append_nil] at F RR
    exact ⟨A, F, RR⟩

/-- **The ops of `sure-loop` from `ned` into `tgt` mention only registers of
`ned`, of `tgt`, of `.up` and registers allocated in the loop.** -/
theorem sureLoop_regs (P : Nat → Prop) {o : Nat} : ∀ (up : Option (Nat × Nat)) (ned tgt : Need) (g g' : Gen Map) (u : Unit),
    sureLoop o up ned tgt g = some (u, g') → g.drop = false →
    (∀ x, NMem ned x → P x) → (∀ x, NMem tgt x → P x) → (∀ x, g.re ≤ x → P x) → (∀ r a, up = some (r, a) → P r) →
    ∃ A, Front o g g' A ∧ RegsIn P A := by
  intro up ned
  induction ned generalizing up with
  | none =>
    intro tgt g g' u h hd _ ht hg pu
    exact sureNone_regs P up tgt g g' u h hd pu ht hg
  | this r =>
    intro tgt g g' u h hd hn ht hg _
    simp only [sureLoop] at h
    obtain ⟨ops, g1, h1, h2⟩ := bind_some h
    have RR := kernLoop_regs P tgt r [] g g1 ops h1 (hn r rfl) ht hg (RegsIn.nil P)
    obtain ⟨A, rfl, K⟩ := kernLoop_spec tgt r [] g g1 ops h1
    obtain ⟨n, rfl⟩ := K.gen
    have F := (front_reg (o := o) g K.le).trans (front_addOps h2 hd)
    simp only [List.append_nil] at F RR
    exact ⟨A, F, RR⟩
  | pair p q ihp ihq =>
    intro tgt g g' u h hd hn ht hg pu
    have pu' : ∀ i r a, upDown up i = some (r, a) → P r := by
      intro i r a hu
      cases up with
      | none => cases hu
      | some u0 =>
        obtain ⟨r0, a0⟩ := u0
        simp only [upDown, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, -⟩ := hu
        exact pu r0 a0 rfl
    cases tgt with
    | none =>
      simp only [sureLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨[], Front.refl g, RegsIn.nil P⟩
    | this _ => simp only [sureLoop] at h; exact sureNone_regs P up _ g g' u h hd pu ht hg
    | both _ _ _ => simp only [sureLoop] at h; exact sureNone_regs P up _ g g' u h hd pu ht hg
    | pair tp tq =>
      simp only [sureLoop] at h
      obtain ⟨_, g1, h1, h2⟩ := bind_some h
      obtain ⟨Ap, Fp, Rp⟩ := ihp _ tp g g1 _ h1 hd (fun x hx => hn x (Or.inl hx)) (fun x hx => ht x (Or.inl hx)) hg
        (pu' 2)
      obtain ⟨Aq, Fq, Rq⟩ := ihq _ tq g1 g' _ h2 (Fp.drop.trans hd) (fun x hx => hn x (Or.inr hx))
        (fun x hx => ht x (Or.inr hx)) (fun x hx => hg x (Nat.le_trans Fp.le hx)) (pu' 3)
      exact ⟨Aq ++ Ap, Fp.trans Fq, Rq.append Rp⟩
  | both r h t ihh iht =>
    intro tgt g g' u hk hd hn ht hg _
    have pr : ∀ (i r' a : Nat), some (r, i) = some (r', a) → P r' := fun i r' a hu => by
      cases hu; exact hn r (Or.inl rfl)
    cases tgt with
    | none =>
      simp only [sureLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨_, rfl⟩ := hk
      exact ⟨[], Front.refl g, RegsIn.nil P⟩
    | this d =>
      simp only [sureLoop] at hk
      by_cases e : r = d
      · rw [if_pos e] at hk; cases hk
      rw [if_neg e] at hk
      refine ⟨[Pole.mov r d], front_addOps hk hd, RegsIn.cons (p := Pole.mov r d) (fun x hx => ?_) (RegsIn.nil P)⟩
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hn r (Or.inl rfl)
      · rw [hx]; exact ht d rfl
    | pair tp tq =>
      simp only [sureLoop] at hk
      obtain ⟨_, g1, h1, h2⟩ := bind_some hk
      obtain ⟨Ap, Fp, Rp⟩ := ihh _ tp g g1 _ h1 hd (fun x hx => hn x (Or.inr (Or.inl hx)))
        (fun x hx => ht x (Or.inl hx)) hg (pr 2)
      obtain ⟨Aq, Fq, Rq⟩ := iht _ tq g1 g' _ h2 (Fp.drop.trans hd) (fun x hx => hn x (Or.inr (Or.inr hx)))
        (fun x hx => ht x (Or.inr hx)) (fun x hx => hg x (Nat.le_trans Fp.le hx)) (pr 3)
      exact ⟨Aq ++ Ap, Fp.trans Fq, Rq.append Rp⟩
    | both d th tt =>
      simp only [sureLoop] at hk
      by_cases e : r = d
      · rw [if_pos e] at hk; cases hk
      rw [if_neg e] at hk
      obtain ⟨_, g1, h1, hk⟩ := bind_some hk
      have F0 := front_addOps h1 hd
      obtain ⟨_, g2, h2, h3⟩ := bind_some hk
      obtain ⟨Ah, Fh, Rh⟩ := ihh _ th _ g2 _ h2 (F0.drop.trans hd) (fun x hx => hn x (Or.inr (Or.inl hx)))
        (fun x hx => ht x (Or.inr (Or.inl hx))) (fun x hx => hg x (Nat.le_trans F0.le hx)) (pr 2)
      obtain ⟨At, Ft, Rt⟩ := iht _ tt g2 g' _ h3 (Fh.drop.trans (F0.drop.trans hd))
        (fun x hx => hn x (Or.inr (Or.inr hx))) (fun x hx => ht x (Or.inr (Or.inr hx)))
        (fun x hx => hg x (Nat.le_trans (Nat.le_trans F0.le Fh.le) hx)) (pr 3)
      refine ⟨At ++ (Ah ++ [Pole.mov r d]), (F0.trans Fh).trans Ft, Rt.append (Rh.append ?_)⟩
      refine RegsIn.cons (p := Pole.mov r d) (fun x hx => ?_) (RegsIn.nil P)
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hn r (Or.inl rfl)
      · rw [hx]; exact ht d (Or.inl rfl)

/-- **The ops in front of a block that exists are unique.** -/
theorem Front.uniq {o : Nat} {g g' : Gen Map} {A A' : List Pole} (F : Front o g g' A) (F' : Front o g g' A')
    {B : List Pole} {fin : Termin} (hb : HoonMap.get g.blocks o = some ⟨[], B, fin⟩) : A = A' := by
  have h1 := F.blk B fin hb
  rw [F'.blk B fin hb] at h1
  simp only [Option.some.injEq, Blob.mk.injEq, true_and] at h1
  exact (List.append_cancel_right h1.1).symm

/-- **The ops of one coercion mention only registers of the input need, of
the lazy need and fresh registers.** -/
theorem coerceLazy_regs {ned : Need} {o : Nat} {laz : Sure S} {less : Cape} {g g' : Gen Map}
    (h : coerceLazy ned o laz less g = some ((), g')) (hd : g.drop = false) :
    ∃ A, Front o g g' A ∧ RegsIn (fun x => NMem ned x ∨ NMem laz.ned x ∨ g.re ≤ x) A := by
  simp only [coerceLazy] at h
  obtain ⟨lok, g1, h1, h⟩ := bind_some h
  obtain ⟨l, _, e⟩ := Option.map_eq_some_iff.mp h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨tgt, g2, h2, h3⟩ := bind_some h
  have L := sureRequireLook_spec h2
  obtain ⟨k, rfl⟩ := L.gen
  obtain ⟨A, F, R⟩ := sureLoop_regs (fun x => NMem ned x ∨ NMem laz.ned x ∨ g.re ≤ x) Option.none ned tgt _ g' () h3 hd
    (fun x hx => Or.inl hx)
    (fun x hx => (L.mem x hx).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (by simp at h; omega))))
    (fun x hx => Or.inr (Or.inr (by have := L.le; simp at hx this; omega))) nofun
  have F' := (front_reg (o := o) g L.le).trans F
  simp only [List.append_nil] at F'
  exact ⟨A, F', R⟩

/-- The registers the fill ops at the label `o` mention, whose entries'
sure needs are `Ls` (track B20: per label, the labels may repeat). -/
def FillRegs (ned : Need) (lo : Nat) (g g' : Gen Map) (o : Nat) (Ls : List (Sure S)) : Prop :=
  ∀ B fin, HoonMap.get g.blocks o = some ⟨[], B, fin⟩ → ∃ A, HoonMap.get g'.blocks o = some ⟨[], A ++ B, fin⟩ ∧
    RegsIn (fun x => NMem ned x ∨ (∃ L ∈ Ls, NMem L.ned x) ∨ lo ≤ x) A

/-- **The fill ops of the coercion of a list of entries mention only the
input registers, the needs of the entries at their label and fresh
registers.** -/
theorem coerceList_regs (ned : Need) (less : Cape) : ∀ (es : List (Nat × Lazy S)) (g g' : Gen Map),
    coerceList ned less es g = some ((), g') → g.drop = false →
    g'.drop = g.drop ∧ g.re ≤ g'.re ∧
    (∀ o, o ∉ es.map Prod.fst → HoonMap.get g'.blocks o = HoonMap.get g.blocks o) ∧
    ∀ o, FillRegs ned g.re g g' o (atL es o)
  | [], g, g', h, _ => by
    simp only [coerceList, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun o B fin hb => ⟨[], by simpa using hb, fun _ h => by simp at h⟩⟩
  | (o, l) :: rest, g, g', h, hd => by
    simp only [coerceList] at h
    obtain ⟨u, g1, h1, h2⟩ := bind_some h
    obtain ⟨A, F, RA⟩ := coerceLazy_regs h1 hd
    have hd1 : g1.drop = false := F.drop.trans hd
    obtain ⟨IHdr, IHle, IHo, IHf⟩ := coerceList_regs ned less rest g1 g' h2 hd1
    refine ⟨IHdr.trans F.drop, Nat.le_trans F.le IHle, fun o' ho' => ?_, fun o' => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at ho'
      rw [IHo o' ho'.2, F.other o' ho'.1]
    · intro B fin hb
      by_cases eo : o' = o
      · subst eo
        obtain ⟨A', hb', R'⟩ := IHf o' (A ++ B) fin (F.blk B fin hb)
        refine ⟨A' ++ A, by simpa using hb', RegsIn.append (R'.mono fun x hx => ?_) (RA.mono fun x hx => ?_)⟩
        · rcases hx with hx | ⟨L, hL, hx⟩ | hx
          · exact Or.inl hx
          · refine Or.inr (Or.inl ⟨L, ?_, hx⟩)
            simp only [atL, List.filter_cons, decide_true, ↓reduceIte, List.map_cons]
            exact List.mem_cons_of_mem _ hL
          · exact Or.inr (Or.inr (Nat.le_trans F.le hx))
        · rcases hx with hx | hx | hx
          · exact Or.inl hx
          · refine Or.inr (Or.inl ⟨l.sure, ?_, hx⟩)
            simp only [atL, List.filter_cons, decide_true, ↓reduceIte, List.map_cons]
            exact List.mem_cons_self
          · exact Or.inr (Or.inr hx)
      · rw [atL_cons_ne (e := (o, l)) (Ne.symm eo)]
        rw [← F.other o' eo] at hb
        obtain ⟨A', hb', R'⟩ := IHf o' B fin hb
        exact ⟨A', hb', R'.mono fun x hx => hx.elim Or.inl fun hx => hx.elim (fun h => Or.inr (Or.inl h))
          fun h => Or.inr (Or.inr (Nat.le_trans F.le h))⟩

/-- **The fill ops of `+coerce-lazy` over a whole lazy tree**, at the label
of the `next` and at every entry's label. -/
theorem coerceLazyL_regs {ned : Need} {less : Cape} {o : Nat} {laz : Lazy S} {g g' : Gen Map}
    (h : coerceLazyL ned less o laz g = some ((), g')) (hd : g.drop = false) :
    ∀ o', FillRegs ned g.re g g' o' (atL ((o, laz) :: entries laz) o') := by
  rw [coerceLazyL_flat] at h
  have h' : (coerceList ned less ((o, laz) :: entries laz) : CM Map Unit) g = some ((), g') := by
    simp only [coerceList]; exact h
  exact (coerceList_regs ned less ((o, laz) :: entries laz) g g' h' hd).2.2.2

/-- **With the labels apart, the registers of one entry** (the old form of
`coerceLazyL_regs`). -/
theorem FillRegs.ofNodup {ned : Need} {lo : Nat} {o : Nat} {laz : Lazy S} {g g' : Gen Map}
    (F : ∀ o', FillRegs ned lo g g' o' (atL ((o, laz) :: entries laz) o'))
    (hnd : (o :: (entries laz).map Prod.fst).Nodup) (e : Nat × Lazy S) (he : e ∈ (o, laz) :: entries laz) :
    ∀ B fin, HoonMap.get g.blocks e.1 = some ⟨[], B, fin⟩ → ∃ A, HoonMap.get g'.blocks e.1 = some ⟨[], A ++ B, fin⟩ ∧
      RegsIn (fun x => NMem ned x ∨ NMem e.2.sure.ned x ∨ lo ≤ x) A := by
  intro B fin hb
  have := F e.1
  rw [atL_nodup (by simpa using hnd) he] at this
  obtain ⟨A, h1, h2⟩ := this B fin hb
  exact ⟨A, h1, h2.mono fun x hx => hx.elim Or.inl fun hx => hx.elim
    (fun ⟨L, hL, h⟩ => Or.inr (Or.inl (by rw [List.mem_singleton.mp hL] at h; exact h))) fun h => Or.inr (Or.inr h)⟩

end Comp
end SkaModel
end Formalization
