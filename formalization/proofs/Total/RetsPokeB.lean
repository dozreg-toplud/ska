import proofs.Total.ShapeGrow
import proofs.Sound.Backward.BwdGhostJ

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `rets.cache` and the table of shapes: they agree, the shapes cover the code, `rets.cache` only grows

`retsSt st` is `rets.cache` of a state, `shapeSt st` the table of shapes that code is compiled against.

* **`retsSt_le_shapeSt`**: an entry of `rets.cache` is the shape of its bell; `retsSt_agr`: the two tables agree;
* **`shapeSt_cover`**: every bell with code has a shape; `tabCover_shapeSt`: `TabCover` (`BwdGhostJ.lean`);
* `stepRets_isSome`: the compile step of a poke keeps the keys of `rets.cache`;
* **`retsSt_poke`**: a `%dire` and a `%full` poke keep every entry of `rets.cache`.  A key stays a key, and the entry
  behind the poke is the shape there, which is the shape before it (`shapeSt_poke`), which is the entry before it.
-/

namespace Formalization.SkaModel.Total

variable {gul : Nock.Noun}

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.QRet (StX)

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-! ## At one state -/

/-- **An entry of `rets.cache` is the shape of its bell.** -/
theorem retsSt_le_shapeSt {lib : Lib} {st : StX M H} (hI : InvX lib st) : RetsOf.le (retsSt st) (shapeSt st) := by
  intro b x hx
  have hT := sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn
  have hs := sccT_is hT
  rw [shapeSt_rk hI]
  exact shapeAt_of_entry (kidRank_rk hI.scan.invB hI.cover hs) (fun _ _ hm _ hc => retsKids_inl hm hc)
    (inl_rk hI.scan.invB hI.cover hs) (hI.rets _ hT)
    ((rget_eq_get _ _).trans ((tap_get_eq st.cache.rest.rets b).trans hx)) (Nat.lt_succ_of_le (rkOf_le _ b))

/-- **The two tables agree** (`agr` of `PokeSteps`). -/
theorem retsSt_agr {lib : Lib} {st : StX M H} (hI : InvX lib st) {b : Bell} {x y : Rets}
    (hx : retsSt st b = some x) (hy : shapeSt st b = some y) : x = y :=
  Option.some.inj ((retsSt_le_shapeSt hI b x hx).symm.trans hy)

/-- **Every bell with code has a shape.** -/
theorem shapeSt_cover {lib : Lib} {st : StX M H} (hI : InvX lib st) {b : Bell} {nm : Nomm}
    (hb : realOf st.long.code b = some nm) : ∃ x, shapeSt st b = some x := by
  have hT := sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn
  have hs := sccT_is hT
  rw [shapeSt_rk hI]
  exact Option.isSome_iff_exists.mp (shapeAt_isSome (kidRank_rk hI.scan.invB hI.cover hs)
    (fun _ _ hm _ hc => retsKids_inl hm hc) (inl_rk hI.scan.invB hI.cover hs) (hI.rets _ hT) ⟨nm, hb⟩
    (Nat.lt_succ_of_le (rkOf_le _ b)))

/-- **The table of shapes of the instance has every bell of the code table.**  The statement names no library, and the
joint invariant holds at every one, so any library does (`libRow`). -/
theorem tabCover_shapeSt : QRet.TabCover (M := M) (H := H) shapeSt :=
  fun _ hI _ _ hb =>
    haveI : Comp.LibAt libRow := ⟨⟩
    shapeSt_cover (hI libRow (A 0)).n.inv.inv.inv hb

/-! ## Over a poke -/

/-- **The compile step of a poke keeps the keys of `rets.cache`**: it leaves the table or writes over it. -/
theorem stepRets_isSome {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : StX M H} (hI : InvXD (M := M) (H := H) lib st) {b : Bell}
    {m : Bool} {p : Straight TM × StX M H} (h : compileStepF A opt st b m = some p) {a : Bell} {x : Rets}
    (hx : retsSt st a = some x) : ∃ y, retsSt p.2 a = some y := by
  unfold retsSt at hx ⊢
  rcases stepRets hA opt hI h with e | ⟨q, new, rs, -, -, e⟩
  · exact ⟨x, by rw [e]; exact hx⟩
  · rw [e, get_writeBack, hx]
    cases Drv.get rs a with
    | some y => exact ⟨y, rfl⟩
    | none => exact ⟨x, rfl⟩

/-- A `%dire` and a `%full` poke keep the keys of `rets.cache`: the scan of a `%full` writes no cache. -/
theorem retsSt_isSome (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool} {lib : Lib}
    {st st' : StX M H} {o : Ovum} {p : Prod TM} (hI : InvXD (M := M) (H := H) lib st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) {a : Bell} {x : Rets}
    (hx : retsSt st a = some x) : ∃ y, retsSt st' a = some y := by
  rcases ho with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · simp only [pokeSF] at hp
    obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepRets_isSome (stepArms_I A0 env fold frozen) _ hI hp1 hx
  · simp only [pokeSF] at hp
    obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
    have hI1 : InvXD lib ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H) := scanKeepsD _ hI hk
    split at hp
    · cases hp
      exact ⟨x, hx⟩
    · obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
      cases hp2
      exact stepRets_isSome (stepArms_I A0 env fold frozen) _ hI1 hp1 hx

/-- **`rets.cache` only grows over a `%dire` and a `%full` poke** (`direR`, `fullR` of `PokeSteps`). -/
theorem retsSt_poke (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st st' : StX M H} {o : Ovum} {p : Prod TM} (hI : QRet.InvM (gul := gul) libT st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    RetsOf.le (retsSt st) (retsSt st') := by
  intro a x hx
  obtain ⟨h, h', -⟩ := poke_invX A0 hsoft hW hWN hF hI ho hp
  have hs := shapeSt_poke A0 hsoft hW hWN hF hI ho hp a x (retsSt_le_shapeSt h a x hx)
  obtain ⟨y, hy⟩ := retsSt_isSome A0 hI.n.inv ho hp hx
  rw [hy, retsSt_agr h' hy hs]

end Formalization.SkaModel.Total
