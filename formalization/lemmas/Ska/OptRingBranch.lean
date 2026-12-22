import lemmas.Ska.OptRingBase

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` and the rings: `+remove-useless-branching` and `+remove-empty-middle` (track O1)

`removeUselessBranching_re`: **the one pass that reads uniformity**.  `rubTwo` turns a two-way
end into a hop when "the two target blocks are equal nouns" (`nz = no`).  On a re-ringed map the
test is `reB rg nz = reB rg no`; it is the same test when the map is uniform (`mr_inj`: on a
uniform map two blocks with the same re-ringing are equal), and NOT otherwise: the pair
`OptRingCheck.nonUni` (a callee with a ring in one branch, none in the other).

`removeEmptyMiddle_re`: the pass reads the registers of every block (`readersOf`), the
parameters, whether a body is empty, whether an end is a hop; it changes jumps only.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Comp

variable {rg rg0 : Bell → Option Ring} {Map : Type → Type} [HoonMap Map]

/-! ## `+remove-useless-branching` -/

theorem rubTwo_re {bl bl' : Map Blob} (h : MR rg bl bl') (hu : MR rg0 bl bl) (fin : Termin) (z o : Jmp)
    (epi : List Pole) :
    rubTwo bl' (reT rg fin) z o (epi.map (reP rg)) =
      (rubTwo bl fin z o epi).map fun e => (e.1.map (reP rg), reT rg e.2) := by
  unfold rubTwo
  split
  · rw [h z.there, h o.there]
    cases hz : HoonMap.get bl z.there with
    | none => rfl
    | some nz =>
      cases ho : HoonMap.get bl o.there with
      | none => rfl
      | some no =>
        simp only [Option.map_some, Option.bind_some]
        by_cases e : nz = no
        · rw [if_pos e, if_pos (congrArg _ e)]; rfl
        · rw [if_neg e, if_neg fun e' => e (mr_inj hu hz ho e')]; rfl
  · rfl

theorem rubFin_re {bl bl' : Map Blob} (h : MR rg bl bl') (hu : MR rg0 bl bl) (fin : Termin) :
    rubFin bl' (reT rg fin) = (rubFin bl fin).map fun e => (e.1.map (reP rg), reT rg e.2) := by
  cases fin with
  | clq s z o => exact rubTwo_re h hu _ z o []
  | eqq l r z o => exact rubTwo_re h hu _ z o [Pole.equ l r]
  | brn s z o => exact rubTwo_re h hu _ z o [Pole.lob s]
  | brz s z o => exact rubTwo_re h hu _ z o []
  | jmp a v => cases hr : rg a <;> simp [reT, jmpR, hr, rubFin]
  | jmf a v n => cases hr : rg a <;> simp [reT, jmpR, hr, rubFin]
  | jsp a s => cases hr : rg a <;> simp [reT, jspR, hr, rubFin]
  | jsf a s n => cases hr : rg a <;> simp [reT, jspR, hr, rubFin]
  | _ => rfl

theorem rubTwo_fin {bl : Map Blob} {fin : Termin} {z o : Jmp} {epi : List Pole} {e : List Pole × Termin}
    (h : rubTwo bl fin z o epi = some e) : e.2 = fin ∨ ∃ j, e.2 = Termin.hop j := by
  unfold rubTwo at h
  split at h
  · obtain ⟨nz, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨no, -, rfl⟩ := Option.map_eq_some_iff.1 h
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · cases h

/-- The new end is the old one, or a hop where the old one was not. -/
theorem rubFin_fin {bl : Map Blob} {fin : Termin} {e : List Pole × Termin} (h : rubFin bl fin = some e) :
    e.2 = fin ∨ ((∃ j, e.2 = Termin.hop j) ∧ ∀ j, fin ≠ Termin.hop j) := by
  cases fin with
  | clq s z o => exact (rubTwo_fin h).imp_right fun x => ⟨x, fun _ => nofun⟩
  | eqq l r z o => exact (rubTwo_fin h).imp_right fun x => ⟨x, fun _ => nofun⟩
  | brn s z o => exact (rubTwo_fin h).imp_right fun x => ⟨x, fun _ => nofun⟩
  | brz s z o => exact (rubTwo_fin h).imp_right fun x => ⟨x, fun _ => nofun⟩
  | _ => simp only [rubFin, Option.some.injEq] at h; subst h; exact Or.inl rfl

theorem rub_flag {bl : Map Blob} {fin : Termin} {e : List Pole × Termin} (h : rubFin bl fin = some e) :
    decide (reT rg e.2 ≠ reT rg fin) = decide (e.2 ≠ fin) := by
  rcases rubFin_fin h with e1 | ⟨⟨j, ej⟩, hn⟩
  · rw [e1]; simp
  · have a1 : e.2 ≠ fin := fun x => hn j (x.symm.trans ej)
    have a2 : reT rg e.2 ≠ reT rg fin := fun x => hn j (reT_eq_hop.1 (x.symm.trans (by rw [ej]; rfl)))
    simp [a1, a2]

/-- **`+remove-useless-branching` commutes with re-ringing on a uniform map.** -/
theorem removeUselessBranching_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl')
    (hu : MR rg0 bl bl) {r : Bool × Map Blob} (hr : removeUselessBranching bl = some r) :
    ∃ bl2, removeUselessBranching bl' = some (r.1, bl2) ∧ MR rg r.2 bl2 := by
  unfold removeUselessBranching at hr ⊢
  rw [mr_keys KC h]
  obtain ⟨r', hr', h1, h2⟩ := foldl_bind_rel (fun (x x' : Bool × Map Blob) => x'.1 = x.1 ∧ MR rg x.2 x'.2)
    (fun o (r : Bool × Map Blob) => (HoonMap.get bl o).bind fun b => (rubFin bl b.fin).map
      fun (e : List Pole × Termin) => (r.1 || decide (e.2 ≠ b.fin), HoonMap.put r.2 o (rubBlob b e)))
    (fun o (r : Bool × Map Blob) => (HoonMap.get bl' o).bind fun b => (rubFin bl' b.fin).map
      fun (e : List Pole × Termin) => (r.1 || decide (e.2 ≠ b.fin), HoonMap.put r.2 o (rubBlob b e)))
    (fun o a a' a1 ha hs => by
      obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hs
      have e1 : rubFin bl' (reB rg b).fin = some (e.1.map (reP rg), reT rg e.2) := by
        rw [reB_fin, rubFin_re h hu, he]; rfl
      have e2 : rubBlob (reB rg b) (e.1.map (reP rg), reT rg e.2) = reB rg (rubBlob b e) := by
        simp only [rubBlob, reB, List.map_append]
      refine ⟨(a.1 || decide (e.2 ≠ b.fin), HoonMap.put a'.2 o (reB rg (rubBlob b e))), ?_, rfl, mr_put ha.2 o _⟩
      rw [h o, hb]
      show (rubFin bl' (reB rg b).fin).map _ = _
      rw [e1]
      show some (a'.1 || decide (reT rg e.2 ≠ reT rg b.fin),
        HoonMap.put a'.2 o (rubBlob (reB rg b) (e.1.map (reP rg), reT rg e.2))) = _
      rw [e2, rub_flag (rg := rg) he, ha.1])
    (MapKeys.keys bl) (false, HoonMap.empty) (false, HoonMap.empty) r ⟨rfl, mr_empty⟩ hr
  exact ⟨r'.2, by rw [← h1]; exact hr', h2⟩

/-! ## `+remove-empty-middle` -/

theorem flatRegs_re : ∀ l : List Pole, (l.map (reP rg)).flatMap poleRegs = l.flatMap poleRegs
  | [] => rfl
  | p :: l => by simp only [List.map_cons, List.flatMap_cons, poleRegs_reP, flatRegs_re l]

theorem blobRegs_re (b : Blob) : blobRegs (reB rg b) = blobRegs b := by
  simp only [blobRegs, reB_fin, reB_body, finRegs_reT, flatRegs_re]

theorem readersOf_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') :
    readersOf bl' = readersOf bl := by
  funext p
  unfold readersOf
  rw [mr_keys KC h]
  apply List.filter_congr
  intro o _
  rw [h o]
  cases HoonMap.get bl o with
  | none => rfl
  | some b => simp only [Option.map_some, blobRegs_re]

theorem rewriteJump_re {bl bl' : Map Blob} (h : MR rg bl bl') : ∀ (n : Nat) (j : Jmp),
    rewriteJump bl' n j = rewriteJump bl n j
  | 0, _ => rfl
  | n + 1, j => by
    simp only [rewriteJump, h j.there]
    cases hb : HoonMap.get bl j.there with
    | none => rfl
    | some nex =>
      obtain ⟨par, body, fin⟩ := nex
      cases fin with
      | hop t => simp [reB, reT, rewriteJump_re h n]
      | jmp a v => cases hr : rg a <;> simp [reB, reT, jmpR, hr]
      | jmf a v m => cases hr : rg a <;> simp [reB, reT, jmpR, hr]
      | jsp a s => cases hr : rg a <;> simp [reB, reT, jspR, hr]
      | jsf a s m => cases hr : rg a <;> simp [reB, reT, jspR, hr]
      | _ => simp [reB, reT]

theorem rewriteHop_re {bl bl' : Map Blob} (h : MR rg bl bl') (rd : Nat → List Nat) : ∀ (n : Nat) (j : Jmp),
    rewriteHop bl' rd n j = rewriteHop bl rd n j
  | 0, _ => rfl
  | n + 1, j => by
    simp only [rewriteHop, h j.there]
    cases hb : HoonMap.get bl j.there with
    | none => rfl
    | some nex =>
      obtain ⟨par, body, fin⟩ := nex
      cases fin with
      | hop t => simp [reB, reT, rewriteHop_re h rd n]
      | jmp a v => cases hr : rg a <;> simp [reB, reT, jmpR, hr]
      | jmf a v m => cases hr : rg a <;> simp [reB, reT, jmpR, hr]
      | jsp a s => cases hr : rg a <;> simp [reB, reT, jspR, hr]
      | jsf a s m => cases hr : rg a <;> simp [reB, reT, jspR, hr]
      | _ => simp [reB, reT]

theorem middleFin_re {bl bl' : Map Blob} (h : MR rg bl bl') (rd : Nat → List Nat) (fuel : Nat) (t : Termin) :
    middleFin bl' rd fuel (reT rg t) = (middleFin bl rd fuel t).map (reT rg) := by
  cases t with
  | clq s z o =>
    simp only [reT, middleFin, rewriteJump_re h]
    cases rewriteJump bl fuel z <;> cases rewriteJump bl fuel o <;> rfl
  | eqq l r z o =>
    simp only [reT, middleFin, rewriteJump_re h]
    cases rewriteJump bl fuel z <;> cases rewriteJump bl fuel o <;> rfl
  | brn s z o =>
    simp only [reT, middleFin, rewriteJump_re h]
    cases rewriteJump bl fuel z <;> cases rewriteJump bl fuel o <;> rfl
  | brz s z o =>
    simp only [reT, middleFin, rewriteJump_re h]
    cases rewriteJump bl fuel z <;> cases rewriteJump bl fuel o <;> rfl
  | hop t =>
    simp only [reT, middleFin, rewriteHop_re h]
    cases rewriteHop bl rd fuel t <;> rfl
  | jmp a v => cases hr : rg a <;> simp [reT, jmpR, hr, middleFin]
  | jmf a v n => cases hr : rg a <;> simp [reT, jmpR, hr, middleFin]
  | jsp a s => cases hr : rg a <;> simp [reT, jspR, hr, middleFin]
  | jsf a s n => cases hr : rg a <;> simp [reT, jspR, hr, middleFin]
  | _ => rfl

/-- The pass changes jumps only: the new end is re-ringed to the old one's exactly when it is the
old one. -/
theorem middle_flag {bl : Map Blob} {rd : Nat → List Nat} {fuel : Nat} {t f' : Termin}
    (hm : middleFin bl rd fuel t = some f') : decide (reT rg f' ≠ reT rg t) = decide (f' ≠ t) := by
  cases t with
  | clq s z o =>
    obtain ⟨z', -, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rfl
  | eqq l r z o =>
    obtain ⟨z', -, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rfl
  | brn s z o =>
    obtain ⟨z', -, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rfl
  | brz s z o =>
    obtain ⟨z', -, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rfl
  | hop t =>
    obtain ⟨j', -, rfl⟩ := Option.map_eq_some_iff.1 hm
    rfl
  | _ => simp only [middleFin, Option.some.injEq] at hm; subst hm; simp

/-- **`+remove-empty-middle` commutes with re-ringing.** -/
theorem removeEmptyMiddle_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl')
    (fuel : Nat) {r : Bool × Map Blob} (hr : removeEmptyMiddle fuel bl = some r) :
    ∃ bl2, removeEmptyMiddle fuel bl' = some (r.1, bl2) ∧ MR rg r.2 bl2 := by
  unfold removeEmptyMiddle at hr ⊢
  rw [mr_keys KC h, readersOf_re KC h]
  obtain ⟨r', hr', h1, h2⟩ := foldl_bind_rel (fun (x x' : Bool × Map Blob) => x'.1 = x.1 ∧ MR rg x.2 x'.2)
    (fun o (x : Bool × Map Blob) => (HoonMap.get bl o).bind fun b =>
      (middleFin bl (readersOf bl) fuel b.fin).map fun f' =>
        (x.1 || decide (f' ≠ b.fin), HoonMap.put x.2 o { b with fin := f' }))
    (fun o (x : Bool × Map Blob) => (HoonMap.get bl' o).bind fun b =>
      (middleFin bl' (readersOf bl) fuel b.fin).map fun f' =>
        (x.1 || decide (f' ≠ b.fin), HoonMap.put x.2 o { b with fin := f' }))
    (fun o a a' a1 ha hs => by
      obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨f', hf, rfl⟩ := Option.map_eq_some_iff.1 hs
      refine ⟨(a.1 || decide (f' ≠ b.fin), HoonMap.put a'.2 o (reB rg { b with fin := f' })), ?_, rfl,
        mr_put ha.2 o _⟩
      rw [h o, hb]
      show (middleFin bl' (readersOf bl) fuel (reT rg b.fin)).map _ = _
      rw [middleFin_re h, hf]
      show some (a'.1 || decide (reT rg f' ≠ reT rg b.fin), HoonMap.put a'.2 o (reB rg { b with fin := f' })) = _
      rw [middle_flag (rg := rg) hf, ha.1])
    (MapKeys.keys bl) (false, HoonMap.empty) (false, HoonMap.empty) r ⟨rfl, mr_empty⟩ hr
  exact ⟨r'.2, by rw [← h1]; exact hr', h2⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.removeUselessBranching_re
#check @Formalization.SkaModel.Opt.removeEmptyMiddle_re
