import lemmas.Ska.DownParVRun
import lemmas.Ska.DownParVPes
import lemmas.Ska.DownParVEmit

/-!
# The steps that keep the goal stack, at `DI` (track C9b: parts of `kuStepsGS_of`'s `hsame`)

`hsame` is a `KUStepsIS` at `DI Gs` for every stack: `neutral` (any step of the class `NC`), `forl`,
and the soft map's writes `ask`, `new`, `move`.

* `sameAt_back`: a block at an old label after a step that keeps the old labels was there before,
  with the same parameters and end.
* **`di_neutral`**: a step of `NC` keeps `DI` given `RG` after it.  `DPV` is `downParV_freshNJ` at
  `NC.fnj` (the old blocks keep their ends, the new ones pass nothing), `ArgLt` and `JFit` by the same
  frame, `AB` by `NC.np`.  `RG` is a hypothesis: `NC` says nothing about where a new block jumps (a
  hop to a label with parameters, or a cycle among new blocks, would break it), so the field
  `KUStepsI.neutral`, which admits any `NC` step whose `re` and `bo` grow, cannot keep a `DI` that
  holds `RG`.
* **`di_new`**: `+soft-new` (an entry with no `req`) keeps `DI`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A block at a label that kept its block (or its lack of one) was there before, with the same
parameters and end. -/
theorem sameAt_back {x : Nat} {bl bl' : Map Blob} (hs : SameAt x bl bl') {b : Blob} (hb : HoonMap.get bl' x = some b) :
    ∃ b0, HoonMap.get bl x = some b0 ∧ b.par = b0.par ∧ b.fin = b0.fin := by
  cases e : HoonMap.get bl x with
  | none => rw [hs.2 e] at hb; cases hb
  | some b0 =>
    obtain ⟨b', hb', hp, hf⟩ := hs.1 b0 e
    rw [hb] at hb'; cases hb'
    exact ⟨b0, rfl, hp, hf⟩

/-- `JFit` is kept where `bo` grows and every label below the old `bo` keeps its block (track C9e). -/
theorem jfit_sameAt {g g' : Comp.Gen Map} {j : Jmp} (h : JFit g j) (hbo : g.bo ≤ g'.bo)
    (hs : ∀ x, x < g.bo → SameAt x g.blocks g'.blocks) : JFit g' j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, Nat.lt_of_lt_of_le h2 hbo, fun b hb => ?_, fun hb => ?_⟩
  · obtain ⟨b0, hb0, hp, -⟩ := sameAt_back (hs _ h2) hb
    rw [hp]; exact h3 b0 hb0
  · refine h4 ?_
    cases e0 : HoonMap.get g.blocks j.there with
    | none => rfl
    | some b0 =>
      obtain ⟨b', hb', -⟩ := (hs _ h2).1 b0 e0
      rw [hb] at hb'; cases hb'

/-- **A neutral step keeps `DI`** at any stack, given `RG` after it (see the module note: `NC` does
not keep `RG`). -/
theorem di_neutral {Γ : Type} {Gs : List (GEl S Γ)} {α : Type} {m : CM Map α} (hm : NC m) {s : GenSf Map} {x : α}
    {g' : Comp.Gen Map} (e : m s.g = some (x, g')) (hre : s.g.re ≤ g'.re) (D : DI Gs s) (hrg : RG g') :
    DI Gs ⟨g', s.soft⟩ := by
  have hl := D.rg.lab
  obtain ⟨hbo, -, hs, hn⟩ := hm.fnj s.g x g' hl e
  have hj : JmpLt s.g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  exact {
    dpv := downParV_freshNJ hm.fnj e D.dpv hl hj
    rg := hrg
    ab := ab_of_le ((hm.np (PBR s.g.re) (pbr_nil s.g.re)).run s.g x g' D.ab trivial e).1 hre
    arg := fun k b j r hb hjm hr => by
      by_cases hk : k < s.g.bo
      · obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs k hk) hb
        rw [hf] at hjm
        exact Nat.lt_of_lt_of_le (D.arg k b0 j r hb0 hjm hr) hre
      · rw [hn k b hb (Nat.not_lt.mp hk) j hjm] at hr; cases hr
    vlt := fun z q hq => Nat.lt_of_lt_of_le (D.vlt z q hq) hre
    vbo := fun z q hz => D.vbo z q (Nat.le_trans hbo hz)
    fit := fun el hel laz th hg => jfit_sameAt (D.fit el hel laz th hg) hbo hs
    key := D.key.pres (rpres_sameAt fun k b hb => hs k (hl k b hb))
    el := fun e he => (D.el e he).fit fun _ h => jfit_sameAt h hbo hs }

/-- **`+soft-new` keeps `DI`**: an entry with no `req` adds no virtual parameter (and the one it may
replace loses its own). -/
theorem di_new {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {c : SoftCall} (hc : c.req = [])
    (hh : c.head = o) (D : DI Gs s) : DI Gs ⟨s.g, HoonMap.put s.soft o c⟩ := by
  have hv : ∀ z q, q ∈ softV (HoonMap.put s.soft o c) z → q ∈ softV s.soft z := fun z q hq => by
    obtain ⟨k, c', hk, hz, p, hp, hq⟩ := softV_mem.mp hq
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk; rw [hc] at hp; cases hp
    · exact softV_mem.mpr ⟨k, c', hk, hz, p, hp, hq⟩
  exact {
    dpv := D.dpv.mono fun z q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ (hv z q hq)
      · exact List.mem_append_right _ hq
    rg := D.rg
    ab := D.ab
    arg := D.arg
    vlt := fun z q hq => D.vlt z q (hq.imp_left (hv z q))
    vbo := fun z q hz => ⟨fun h => (D.vbo z q hz).1 (hv z q h), (D.vbo z q hz).2⟩
    fit := D.fit
    el := D.el
    key := fun k c' hk => by
      simp only [HoonMap.get_put] at hk
      split at hk
      · cases hk; subst hh; rename_i e; rw [e]; exact RFrom.refl _
      · exact D.key k c' hk }

/-- **`hsame` of `kuStepsGS_of` at `DI`** (track C9c): the steps that keep the stack, at the goal-stack
run's class `NCR` (its neutral steps keep `RG`) and flag `False` (`+forl`, `+soft-ask` and the move of
`+soft-bond` are asked at the stack-level fields `forl`, `collapse`, `kerf`, `lazyShut`, `mede`,
`softBond`, where the top goal is known). -/
theorem di_same {Γ : Type} (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (DI (Map := Map) Gs) (fun _ => []) (fun _ m => NCR m) False where
  neutral := fun hm hr s x s' p e D _ => by
    unfold liftS at e
    obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
    cases h'
    exact di_neutral hm.1 e' (hr s.g a g' p e').1 D (hm.2 s.g a g' D.rg e')
  forl := False.elim
  ask := False.elim
  new := fun _ _ _ hc hh D => di_new hc hh D
  move := False.elim
  pot := softPot_nil

/-- **`+forl` keeps `DI`** on the top goal (track C9c, `kuStepsGS_of`'s `hforl`): its join hops to a
label `ForlAt`, which `DI` makes `JFit` (the goal's target by `fit`, or a block with no parameter, at least
`1` by `Ranked`), so `RG` holds after (`hr_forl`); `DPV` by `downParV_forl`; the new jumps pass the two
fresh registers; `AB` by `kuStepsIS_ab`. -/
theorem di_forl {Γ : Type} {r o : Nat} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    (hn : NoA th) {s : GenSf Map} {x : Nat × Nat} {s' : GenSf Map} (ho : ForlAt o th s.g)
    (e : liftS (Comp.forl r o : CM Map (Nat × Nat)) s = some (x, s')) (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (gx : GXl s.g.re [r]) : DI ((CGoalL.next laz th, R, γ) :: Gs) s' := by
  have hab : AB s'.g := (kuStepsIS_ab (S := S)).forl trivial r o s x s' trivial e D.ab (gxd_of_gxl gx)
  unfold liftS at e
  obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
  cases h'
  have hjf : JFit s.g (jmp0 o) := by
    rcases ho with ho | ho | ⟨b, hb, hp⟩
    · obtain ⟨j1, j2, j3, j4⟩ := D.fit _ (List.mem_cons_self ..) laz th rfl
      rw [ho]
      exact ⟨j1, j2, fun b hb => by rw [← j3 b hb, hn]; rfl, fun _ => rfl⟩
    · rw [D.rg.drop] at ho; cases ho
    · obtain ⟨ρ, hρ⟩ := D.rg.rk.2.1
      exact ⟨(hρ o b hb).1, D.rg.lab o b hb, fun b' hb' => by
        change HoonMap.get s.g.blocks o = some b' at hb'; rw [hb] at hb'; cases hb'; simp [jmp0, hp],
        fun hn' => by change HoonMap.get s.g.blocks o = Option.none at hn'; rw [hb] at hn'; cases hn'⟩
  obtain ⟨hrg, ⟨hfr, -⟩, -⟩ := (hr_forl (T := fun _ => True) (A := fun _ => False) r o).run s.g a g' D.rg ⟨hjf, trivial⟩ e'
  have hr : r < s.g.re := gx.2 r (List.mem_singleton_self r)
  have hl := D.rg.lab
  have hj : JmpLt s.g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  have dpv := downParV_forl D.dpv hl hj (ab_iff.mp D.ab).2 (fun z p hp => D.vlt z p (List.mem_append.mp hp)) hr hjf.2.1 e'
  rw [forl_apply] at e'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e')
  have hd : s.g.drop = false := D.rg.drop
  exact {
    dpv := dpv
    rg := hrg
    ab := hab
    arg := fun y b j q hb hjm hq => by
      simp only [hd, Bool.false_eq_true, if_false, HoonMap.get_put] at hb
      show q < s.g.re + 2
      split at hb
      · cases hb; simp [getJmps, jmp0] at hjm; subst hjm; simp at hq; omega
      split at hb
      · cases hb; simp [getJmps] at hjm; subst hjm; simp at hq; omega
      split at hb
      · cases hb; simp [getJmps] at hjm; subst hjm; simp [jmp0] at hq
      · exact Nat.lt_of_lt_of_le (D.arg y b j q hb hjm hq) (by omega)
    vlt := fun z q hq => Nat.lt_of_lt_of_le (D.vlt z q hq) (by show s.g.re ≤ s.g.re + 2; omega)
    vbo := fun z q hz => D.vbo z q (by have : s.g.bo + 3 ≤ z := hz; omega)
    fit := fun el hel laz' th' hg => (D.fit el hel laz' th' hg).fr hfr
    el := fun e he => (D.el e he).fit fun _ h => h.fr hfr
    key := D.key.pres (rpres_of fun k b hb => ⟨b, by
      have := hl k b hb
      simp only [hd, Bool.false_eq_true, if_false, HoonMap.get_put]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hb, rfl⟩) }

#check @sameAt_back
#check @jfit_sameAt
#check @di_neutral
#check @di_new
#check @di_same
#check @di_forl
#print axioms di_forl
#print axioms di_neutral
#print axioms di_new
#print axioms di_same

end Raw
end SkaModel
end Formalization
