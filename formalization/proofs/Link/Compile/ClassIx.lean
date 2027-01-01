import proofs.Link.Compile.ClassPre

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile of a class with several members, the invariants reading the members done

The folds of a class take the Nock's side between two member steps as predicates of the model's state
and the cache.  The invariants of `BodyInv.lean` (`IMX`, `ISX`, `IFX`) name the members a roll has been to, which
the model's state does not (`ClassPre.lean` says why: a member that a `%must` sweep skips leaves the state as it
was).  Here are the folds of a class that is NOT alone, with that list in the invariant:

* **`armGrowK_sweepLoop_ix`**: the sweep loop, `IS x0 pre` in the roll of a sweep behind the members `pre` of the
  DFS order; `g4` enters the roll at `[]`, `g5` / `g6` leave it at the whole order.
* **`armGrowK_many`**: the compile of a class that is not alone (Hoon 4374 to 4431): the two `%may` sweeps (`IM pre`),
  the loop, the final pass at `keep` `&` (`IF pre`).

Everything here is about functions and options, as in `GrowK.lean`: no Nock.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

section ClassIx

variable {κ : Type} {R : κ → List Bell → κ → Prop} {P : κ → Prop} {E : κ → Drv.Cache}
  {B : List Bell → κ → Drv.Cache → Prop} {T : Drv.Tab} {scc X order : List Bell}

/-- **The sweep loop, the invariant of a sweep's roll reading the members done.** -/
theorem armGrowK_sweepLoop_ix (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X)
    (hord : ∀ b ∈ order, b ∈ scc) (V : Drv.Cache) (top : Drv.Tbl NeedOrd)
    (IH : Drv.Tick → ESw → κ → Prop) (IS : ESw → List Bell → Drv.Tick × ESw → κ → Prop) (IE : ESw → κ → Prop)
    (hS : ∀ x0 p b q, order = p ++ b :: q → ∀ x y c, sweepOneE T scc top V x b = some y → P c → IS x0 p x c →
      ArmGrowK R P E B (fun C x => sweepOneE T scc top C x b) x c y (IS x0 (p ++ [b]) y))
    (g4 : ∀ st x c, P c → IH st x c → IS x [] (st, x) c)
    (g5 : ∀ x r c, P c → IS x order r c → r.1.any = false → IE x c)
    (g6 : ∀ x r c, P c → IS x order r c → r.1.any = true → IH { r.1 with any := false } r.2 c) :
    ∀ (k : Nat) (st : Drv.Tick) (x y : ESw) (c : κ), sweepLoopE T scc order top V k st x = some y → P c →
      IH st x c →
      ArmGrowK R P E B (fun C (p : Drv.Tick × ESw) => sweepLoopE T scc order top C k p.1 p.2) (st, x) c y (IE y)
  | 0, st, x, y, c, h, _, _ => by
    rw [sweepLoopE] at h
    cases h
  | k + 1, st, x, y, c, h, hP, hI => by
    rw [sweepLoopE] at h
    obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at hy
    have h1 := armGrowK_foldlM_ix L (fun C x b => sweepOneE T scc top C x b) V order (IS x) order [] rfl
      (fun b hb => sweepOneE_mono hsub (hord b hb)) (hS x) (st, x) r c hr hP (g4 st x c hP hI)
    have h2 : ∀ c1, P c1 → IS x order r c1 →
        ArmGrowK R P E B (fun C (r : Drv.Tick × ESw) =>
          if !r.1.any then some x else sweepLoopE T scc order top C k { r.1 with any := false } r.2)
          r c1 y (IE y) := by
      intro c1 hP1 hI1
      by_cases ha : (!r.1.any) = true
      · rw [ite_eq_left ha] at hy
        cases hy
        refine (armGrowK_const L (m := fun _ : Drv.Tick × ESw => some x) hP1 rfl
          (g5 x r c1 hP1 hI1 (by simpa using ha))).congr (fun e => ?_)
        try dsimp only
        rw [ite_eq_left ha]
      · rw [ite_eq_right ha] at hy
        have h3 := armGrowK_sweepLoop_ix L hsub hord V top IH IS IE hS g4 g5 g6 k { r.1 with any := false } r.2 y
          c1 hy hP1 (g6 x r c1 hP1 hI1 (by simpa using ha))
        refine (ArmGrowK.pre (g := r) (fun r : Drv.Tick × ESw => (({ r.1 with any := false }, r.2) :
          Drv.Tick × ESw)) h3).congr (fun e => ?_)
        try dsimp only
        rw [ite_eq_right ha]
    have h4 := armGrowK_bind L (monoK_foldlM (fun C x b => sweepOneE T scc top C x b) order
      (fun b hb => sweepOneE_mono hsub (hord b hb))) h1 h2
    refine h4.congr (fun e => ?_)
    try dsimp only
    rw [sweepLoopE]

/-- **The compile of a class that is not alone** (Hoon 4374 to 4431).  An arm's theorem for each member step,
where the restated function returns under the driving cache `V`, gives one for the compile of the class.  The Nock's
side: `IM pre` in the two `%may` sweeps behind the members `pre` of `order ++ order`, `IH` at the head of the sweep loop,
`IS top x0 pre` in the roll of the sweep that started at `x0`, `IF pre` in the roll of `final` at `keep` `&`,
`IEnd` at the end; `g2` to `g7` are the Nock's steps between them, which keep the cache. -/
theorem armGrowK_many (L : GrowLaws (CacheLe X) R E B) (hsub : ∀ b ∈ scc, b ∈ X)
    (hord : ∀ b ∈ order, b ∈ scc) (V : Drv.Cache) (fuel : Nat) (ha : ¬ Drv.alone T scc = true)
    (IM : List Bell → ESw → κ → Prop) (IH : Drv.Tbl NeedOrd → Drv.Tick → ESw → κ → Prop)
    (IS : Drv.Tbl NeedOrd → ESw → List Bell → Drv.Tick × ESw → κ → Prop) (IF : List Bell → EFin → κ → Prop)
    (IEnd : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd → κ → Prop)
    (hM : ∀ p b q, order ++ order = p ++ b :: q → ∀ x y c, mayOneE T scc V x b = some y → P c → IM p x c →
      ArmGrowK R P E B (fun C x => mayOneE T scc C x b) x c y (IM (p ++ [b]) y))
    (hS : ∀ top x0 p b q, order = p ++ b :: q → ∀ x y c, sweepOneE T scc top V x b = some y → P c →
      IS top x0 p x c → ArmGrowK R P E B (fun C x => sweepOneE T scc top C x b) x c y (IS top x0 (p ++ [b]) y))
    (hF : ∀ p b q, scc = p ++ b :: q → ∀ x y c, finalOneE T scc true V x b = some y → P c → IF p x c →
      ArmGrowK R P E B (fun C x => finalOneE T scc true C x b) x c y (IF (p ++ [b]) y))
    (g3 : ∀ m c, P c → IM (order ++ order) m c → IH m.1 ⟨false, 0, 0, [], []⟩ ([], m.2) c)
    (g4 : ∀ top st x c, P c → IH top st x c → IS top x [] (st, x) c)
    (g5 : ∀ top x r c, P c → IS top x order r c → r.1.any = false → IF [] (x.1, [], x.2) c)
    (g6 : ∀ top x r c, P c → IS top x order r c → r.1.any = true → IH top { r.1 with any := false } r.2 c)
    (g7 : ∀ y c, P c → IF scc y c → IEnd (y.2.1, y.2.2) c)
    (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd) (c : κ) (h : sccE T fuel scc order V = some r) (hP : P c)
    (h0 : IM [] ([], []) c) :
    ArmGrowK R P E B (fun C (_ : Unit) => sccE T fuel scc order C) () c r (IEnd r) := by
  unfold sccE at h
  rw [ite_eq_right ha] at h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp only at h
  have hMay := armGrowK_foldlM_ix L (fun C x b => mayOneE T scc C x b) V (order ++ order) IM (order ++ order) [] rfl
    (fun b hb => mayOneE_mono hsub (hord b ((List.mem_append.mp hb).elim id id))) hM ([], []) m c hm hP h0
  have hrest : ∀ c1, P c1 → IM (order ++ order) m c1 →
      ArmGrowK R P E B (fun C (m : ESw) =>
        (sweepLoopE T scc order m.1 C fuel ⟨false, 0, 0, [], []⟩ ([], m.2)).bind fun x =>
          finalE T scc true C x) m c1 r (IEnd r) := by
    intro c1 hP1 hI1
    have hLoop := armGrowK_sweepLoop_ix L hsub hord V m.1 (IH m.1) (IS m.1)
      (fun x c => IF [] (x.1, [], x.2) c) (hS m.1) (g4 m.1) (g5 m.1) (g6 m.1) fuel ⟨false, 0, 0, [], []⟩
      ([], m.2) x c1 hx hP1 (g3 m c1 hP1 hI1)
    have hb := armGrowK_bind L (sweepLoopE_mono hsub hord fuel) hLoop (fun c2 hP2 hI2 =>
      (armGrowK_final_ix L hsub V IF true hF x r c2 h hP2 hI2).run (run' := IEnd r)
        (fun c' hP' hc' => by
          obtain ⟨y, hy, e⟩ := hc'
          rw [e]
          exact g7 y c' hP' hy))
    exact (ArmGrowK.pre (g := m) (fun m : ESw => (((⟨false, 0, 0, [], []⟩ : Drv.Tick), ([], m.2)) :
      Drv.Tick × ESw)) hb).congr (fun e => rfl)
  have hall := armGrowK_bind L (monoK_foldlM (fun C x b => mayOneE T scc C x b) (order ++ order)
    (fun b hb => mayOneE_mono hsub (hord b ((List.mem_append.mp hb).elim id id)))) hMay hrest
  refine (ArmGrowK.pre (g := ()) (fun _ : Unit => (([], []) : ESw)) hall).congr (fun e => ?_)
  try dsimp only
  unfold sccE
  rw [ite_eq_right ha]

end ClassIx

end Formalization.Link
