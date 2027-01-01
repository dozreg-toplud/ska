import proofs.Sound.Optimizer.OptAliasLti
import proofs.Sound.Optimizer.OptRetsPasses

/-!
# No end is a `%dox` of no registers

`+alias` renames the registers of a `[%dox v n]` as `[(ren i.v.fin) (turn t.v.fin ren)]`: `v` is a `lest`, and on an
empty list the Nock crashes, where the model's `aliasFin` returns a value.  So the link model of `+alias` is the
model's pass on blocks with **`DoxNe`** only.  Every pass of the loop of `+optimize` keeps it (`hops_ends`,
`doxNe_rub`, `doxNe_mid`, `doxNe_shape`, `doxNe_alias`).  **`LinkOK`** is what the glue of the optimizer carries:
`Opt.NoLti` and `DoxNe`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt

variable {Map : Type → Type} [HoonMap Map]

/-- **No end is a `%dox` of no registers.** -/
def DoxNe (bl : Map Blob) : Prop := ∀ o b, HoonMap.get bl o = some b → ∀ n, b.fin ≠ Termin.dox [] n

/-- **What the links of the optimizer's arms ask of the blocks**: no `%lti`, no `%dox` of no registers. -/
def LinkOK (bl : Map Blob) : Prop := Opt.NoLti bl ∧ DoxNe bl

/-- `DoxNe` from the clause of products in parts: a `%dox` has as many registers as its shape, and a shape has one at
least. -/
theorem doxNe_of_retsWf {R : Shapes} {s : Rets} {bl : Map Blob} (h : RetsWf R s bl) : DoxNe bl := by
  intro o b hb n e
  have hs : ∀ r : Rets, 0 < r.size := fun r => by induction r <;> simp only [Rets.size] <;> omega
  have hf := (h o b hb).2
  rw [RetsFit, e] at hf
  simp only [retsFin, List.length_nil, Bool.and_eq_true, beq_iff_eq] at hf
  have := hs n
  omega

/-- A pass that keeps every end keeps `DoxNe`. -/
theorem doxNe_shape {bl bl' : Map Blob} (h : DoxNe bl) (hs : SameShape bl bl') : DoxNe bl' := by
  intro o b' hb' n
  obtain ⟨b, hb, -, hf⟩ := hs o b' hb'
  rw [hf]; exact h o b hb n

/-! ## `+remove-hops`: every end is the end of a block before -/

theorem hopChain_ends {P : Termin → Prop} {bl : Map Blob} {rev : Map (List Nat)}
    (hl : ∀ o b, HoonMap.get bl o = some b → P b.fin) :
    ∀ (n o : Nat) (bnew : Blob) (segs : List (List Pole)) (saw : List Nat) (r : Blob × List Nat),
    hopChain bl rev n o bnew segs saw = some r → P bnew.fin → P r.1.fin := by
  intro n
  induction n with
  | zero => intro o bnew segs saw r h; simp [hopChain] at h
  | succ n ih =>
    intro o bnew segs saw r h hf
    simp only [hopChain] at h
    split at h
    · split at h
      · cases h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; simpa [hopDone] using hf
        · obtain ⟨b1, hb1, h2⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨seg, -, h3⟩ := Option.bind_eq_some_iff.mp h2
          exact ih _ _ _ _ _ h3 (hl _ b1 hb1)
    · simp only [Option.some.injEq] at h; subst h; simpa [hopDone] using hf

theorem hops_ends {P : Termin → Prop} {fuel : Nat} {b : Map Blob} {rev : Map (List Nat)} {topo : List Nat} {ch : Bool}
    {b' : Map Blob} (hl : ∀ o m, HoonMap.get b o = some m → P m.fin)
    (h : removeHops fuel b rev topo = some (ch, b')) : ∀ o m, HoonMap.get b' o = some m → P m.fin := by
  unfold removeHops at h
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have key : ∀ (l : List Nat) (acc r : Map Blob × List Nat), (∀ o m, HoonMap.get acc.1 o = some m → P m.fin) →
      l.foldlM (hopsStep fuel b rev) acc = some r → ∀ o m, HoonMap.get r.1 o = some m → P m.fin := by
    intro l
    induction l with
    | nil => intro acc r ha h; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ha
    | cons o l ih =>
      intro acc r ha h
      simp only [List.foldlM_cons] at h
      cases e1 : hopsStep fuel b rev acc o with
      | none => rw [e1] at h; cases h
      | some a1 =>
        rw [e1] at h
        refine ih a1 r ?_ h
        unfold hopsStep at e1
        split at e1
        · simp only [Option.some.injEq] at e1; subst e1; exact ha
        · obtain ⟨b1, hb, h2⟩ := Option.bind_eq_some_iff.mp e1
          obtain ⟨rc, hrc, rfl⟩ := Option.map_eq_some_iff.mp h2
          intro k b2 hb2
          simp only [HoonMap.get_put] at hb2
          split at hb2
          · simp only [Option.some.injEq] at hb2; subst hb2
            exact hopChain_ends hl fuel o b1 [] acc.2 rc hrc (hl o b1 hb)
          · exact ha k b2 hb2
  exact key topo (HoonMap.empty, []) r (fun k b hb => by simp [HoonMap.get_empty] at hb) hr

/-! ## `+remove-useless-branching`, `+remove-empty-middle` -/

theorem doxNe_rub [MapKeys Map] {bl bl' : Map Blob} {ch : Bool} (h : DoxNe bl)
    (hr : removeUselessBranching bl = some (ch, bl')) : DoxNe bl' := by
  intro o m hm n
  obtain ⟨b, e, hb, he, rfl⟩ := (rub_blocks hr).back hm
  show e.2 ≠ _
  rcases rubFin_cases he with rfl | ⟨z, o', nz, -, -, -, -, h2, -⟩
  · exact h o b hb n
  · rw [h2]; exact fun e => by cases e

theorem doxNe_mid [MapKeys Map] {fuel : Nat} {bl bl' : Map Blob} {ch : Bool} (h : DoxNe bl)
    (hr : removeEmptyMiddle fuel bl = some (ch, bl')) : DoxNe bl' := by
  intro o m hm n
  obtain ⟨b, f', hb, hf', rfl⟩ := (mid_blocks hr).back hm
  have hb' := h o b hb n
  show f' ≠ _
  generalize b.fin = f at hf' hb'
  cases f <;> simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hf'
  all_goals first
    | (subst hf'; exact hb')
    | (obtain ⟨z', -, o', -, rfl⟩ := hf'; exact fun e => by cases e)
    | (obtain ⟨t', -, rfl⟩ := hf'; exact fun e => by cases e)

/-! ## `+alias` -/

/-- The end after `+alias` is a `%dox` of no registers only where the end before is. -/
theorem aliasFin_doxNe {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {t : Termin}
    {r : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o t = some r)
    (hf : ∀ n, t ≠ Termin.dox [] n) : ∀ n, r.1 ≠ Termin.dox [] n := by
  intro n
  cases t <;> simp only [aliasFin] at h <;>
    alias_go (cases h; first
      | (intro e; cases e; done)
      | (intro e; simp only [Termin.dox.injEq, List.map_eq_nil_iff] at e; exact hf n (by rw [e.1, e.2]))
      | (intro e; simp [aliasFold] at e))

theorem aliasWalk_doxNe {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} (hw : DoxNe bl) :
    ∀ (topo : List Nat) (g g' : AGen Map), aliasWalk pick nargs bl topo g = some g' → DoxNe g.new → DoxNe g'.new
  | [], g, g', h, hg => by
    simp only [aliasWalk, Option.some.injEq] at h
    subst h; exact hg
  | o :: topo, g, g', h, hg => by
    simp only [aliasWalk, Option.bind_eq_some_iff] at h
    obtain ⟨g1, h1, h⟩ := h
    refine aliasWalk_doxNe hw topo g1 g' h ?_
    unfold aliasBlock at h1
    simp only at h1
    split at h1
    · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact hg
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
      obtain ⟨info, -, imms, -, b, hb, edges, -, loc0, -, rb, hrb, rf, hrf, rfl⟩ := h1
      intro k b' hb'
      simp only [HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; exact aliasFin_doxNe hrf (hw o b hb)
      · exact hg k b' hb'

theorem doxNe_alias {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat}
    {ra : Bool × Map Blob} (hw : DoxNe bl) (h : aliasM pick nargs bl rev topo = some ra) : DoxNe ra.2 := by
  unfold aliasM at h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  exact aliasWalk_doxNe hw topo _ g hg (fun k b hb => by simp only [HoonMap.get_empty] at hb; cases hb)

end Link
end Formalization
