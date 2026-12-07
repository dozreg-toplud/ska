import lemmas.Ska.DownParVPes
import lemmas.Ska.DownParVHop
import lemmas.Ska.RunTotalDone

/-!
# `DPV` through `+soft-emit`: the steps (track C5)

`+soft-emit` (`softEmit`) runs on one state: it allocates registers (`re`), adds blocks at fresh labels
(`emit`) and re-ends a few existing ones (`emir` at `head`, `last`, `plain`, the epilogue).  `DS V g`
is the state fact kept along: `DPV` with the virtual parameters `V`, no jump back to its own block
(`NoCyc`), labels and jump targets below `bo`, parameters and jump arguments below `re`.

* `NoCyc`, `noCyc_of_rank`: no jump reaches its own block (from a rank).
* `DS`; **`DS.onlyRe`**: a step that only allocates registers; **`DS.emit`**: a new block whose jumps
  are safe in the old blocks; **`DS.emir`**: a re-ended block with no parameter whose new exits reach
  no new parameter but those reached from it already, the virtual parameters of its label, and a set
  `Q` of registers no jump into it passes.
* `Conf`, **`rfrom_conf`**: a region of labels `[L, U)` whose jumps go down inside it or to exits `X`.
* `Seg`: a run that only adds blocks (`Seg.trans`, `Seg.emit`, `Seg.onlyRe`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## No jump back to its own block -/

/-- **No jump reaches its own block.** -/
def NoCyc (bl : Map Blob) : Prop :=
  ∀ x b j, HoonMap.get bl x = some b → j ∈ getJmps b.fin → ¬ RFrom bl j.there x

theorem rfrom_rank {bl : Map Blob} {ρ : Nat → Nat} (hρ : DownRk ρ bl) {x z : Nat} (h : RFrom bl x z) : ρ z ≤ ρ x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hb hj _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt ((hρ _ _ hb).2 _ (by rw [← getJmps_eq]; exact hj)).2)

theorem noCyc_of_rank {bl : Map Blob} {ρ : Nat → Nat} (hρ : DownRk ρ bl) : NoCyc bl := fun x b j hb hj h =>
  Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (rfrom_rank hρ h) ((hρ _ _ hb).2 _ (by rw [← getJmps_eq]; exact hj)).2)

/-- A path that never passes a label `a` whose block changed is an old path. -/
theorem rfrom_avoid {bl bl' : Map Blob} {a : Nat} (hag : ∀ x, x ≠ a → HoonMap.get bl' x = HoonMap.get bl x) :
    ∀ t z, RFrom bl' t z → ¬ RFrom bl t a → RFrom bl t z := by
  intro t z h
  induction h with
  | refl => exact fun _ => RFrom.refl _
  | @step x z b j hb hj _ ih =>
    intro hn
    have hx : x ≠ a := fun e => hn (e ▸ RFrom.refl _)
    rw [hag x hx] at hb
    exact RFrom.step hb hj (ih fun h' => hn (RFrom.step hb hj h'))

/-- Paths from below `B` stay below `B` when every jump target is. -/
theorem rfrom_lt {g : Comp.Gen Map} (hj : JmpLt g) {x z : Nat} (h : RFrom g.blocks x z) (hx : x < g.bo) : z < g.bo := by
  induction h with
  | refl => exact hx
  | step hb hj' _ ih => exact ih (hj _ _ _ hb hj')

/-! ## The state fact -/

/-- **The state fact `+soft-emit` keeps**, at the virtual parameters `V`. -/
structure DS (V : Nat → List Nat) (g : Comp.Gen Map) : Prop where
  dpv : DownParV g.blocks V
  nc : NoCyc g.blocks
  lab : LabLt g
  jl : JmpLt g
  par : ∀ k b, HoonMap.get g.blocks k = some b → ∀ r ∈ b.par, r < g.re
  arg : ArgLt g.blocks g.re
  vlt : ∀ z, ∀ p ∈ V z, p < g.re
  drop : g.drop = false

theorem DS.onlyRe {V : Nat → List Nat} {g g' : Comp.Gen Map} (h : DS V g) (o : OnlyRe g g') : DS V g' := by
  obtain ⟨k, rfl, hk⟩ := o
  exact ⟨h.dpv, h.nc, h.lab, h.jl, fun k' b hb r hr => Nat.lt_of_lt_of_le (h.par k' b hb r hr) hk,
    fun y b j r hb hj hr => Nat.lt_of_lt_of_le (h.arg y b j r hb hj hr) hk,
    fun z p hp => Nat.lt_of_lt_of_le (h.vlt z p hp) hk, h.drop⟩

theorem DS.orm {V : Nat → List Nat} {α : Type} {m : CM Map α} {g g' : Comp.Gen Map} {x : α} (h : DS V g)
    (hm : ORM m) (e : m g = some (x, g')) : DS V g' := h.onlyRe (hm.q _ _ _ e)

theorem emit_eq {g g' : Comp.Gen Map} {b : Blob} {n : Nat} (e : (Comp.emit b : CM Map Nat) g = some (n, g'))
    (hd : g.drop = false) :
    n = g.bo ∧ g' = { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  rw [emit_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, by simp only [Gen.emitted, hd, Bool.false_eq_true, if_false]⟩

/-- **A new block keeps the state fact** when its jumps are safe in the old blocks. -/
theorem DS.emit {V : Nat → List Nat} {g g' : Comp.Gen Map} {b : Blob} {n : Nat} (h : DS V g)
    (e : (Comp.emit b : CM Map Nat) g = some (n, g'))
    (hjb : ∀ J ∈ getJmps b.fin, J.there < g.bo) (hp : ∀ r ∈ b.par, r < g.re)
    (ha : ∀ J ∈ getJmps b.fin, ∀ r, some r ∈ J.args → r < g.re)
    (hs : ∀ J ∈ getJmps b.fin, SafeV g.blocks V J) : DS V g' := by
  obtain ⟨rfl, rfl⟩ := emit_eq e h.drop
  have hag : ∀ x, x ≠ g.bo → HoonMap.get (HoonMap.put g.blocks g.bo b) x = HoonMap.get g.blocks x :=
    fun x hx => by rw [HoonMap.get_put, if_neg hx]
  -- paths from a label below `bo` are old and stay below it
  have old : ∀ t z, t < g.bo → RFrom (HoonMap.put g.blocks g.bo b) t z → RFrom g.blocks t z ∧ z ≠ g.bo := by
    intro t z ht hr
    have hn : ¬ RFrom g.blocks t g.bo := fun h' => Nat.lt_irrefl _ (rfrom_lt h.jl h' ht)
    have r1 := rfrom_avoid hag t z hr hn
    exact ⟨r1, fun e => hn (e ▸ r1)⟩
  have safe : ∀ J, J.there < g.bo → SafeV g.blocks V J → SafeV (HoonMap.put g.blocks g.bo b) V J :=
    fun J hJ hS r hr z hz => by
      obtain ⟨r1, r2⟩ := old _ _ hJ hz
      refine ⟨(hS r hr z r1).1, fun bz hbz => ?_⟩
      rw [hag z r2] at hbz; exact (hS r hr z r1).2 bz hbz
  refine ⟨fun y b' j hb' hj => ?_, fun x b' j hb' hj hr => ?_, fun k b' hb' => ?_, fun k b' j hb' hj => ?_,
    fun k b' hb' r hr => ?_, fun y b' j r hb' hj hr => ?_, h.vlt, h.drop⟩
  · by_cases hy : y = g.bo
    · subst hy; rw [HoonMap.get_put, if_pos rfl] at hb'; cases hb'
      exact safe j (hjb j hj) (hs j hj)
    · rw [hag y hy] at hb'; exact safe j (h.jl _ _ _ hb' hj) (h.dpv y b' j hb' hj)
  · by_cases hx : x = g.bo
    · subst hx; rw [HoonMap.get_put, if_pos rfl] at hb'; cases hb'
      exact (old _ _ (hjb j hj) hr).2 rfl
    · rw [hag x hx] at hb'
      exact h.nc x b' j hb' hj (old _ _ (h.jl _ _ _ hb' hj) hr).1
  · show k < g.bo + 1
    by_cases hk : k = g.bo
    · omega
    · rw [hag k hk] at hb'; exact Nat.lt_succ_of_lt (h.lab k b' hb')
  · show j.there < g.bo + 1
    by_cases hk : k = g.bo
    · subst hk; rw [HoonMap.get_put, if_pos rfl] at hb'; cases hb'; exact Nat.lt_succ_of_lt (hjb j hj)
    · rw [hag k hk] at hb'; exact Nat.lt_succ_of_lt (h.jl _ _ _ hb' hj)
  · by_cases hk : k = g.bo
    · subst hk; rw [HoonMap.get_put, if_pos rfl] at hb'; cases hb'; exact hp r hr
    · rw [hag k hk] at hb'; exact h.par k b' hb' r hr
  · by_cases hk : y = g.bo
    · subst hk; rw [HoonMap.get_put, if_pos rfl] at hb'; cases hb'; exact ha j hj r hr
    · rw [hag y hk] at hb'; exact h.arg y b' j r hb' hj hr

#check @DS.emit

/-- **A re-ended block keeps the state fact.**  The block `b'` put at `a` has no parameter and its
exits do not reach `a`.  Every register a new jump passes is safe at `a` and below the new exits; and
every label below the new exits is reached from `a` already, or has no virtual parameter and only
parameters among `a`'s virtual ones and a set `Q` that no jump into `a` passes. -/
theorem DS.emir {V : Nat → List Nat} {g g' : Comp.Gen Map} {a : Nat} {b' : Blob} {u : Unit} {Q : Nat → Prop}
    (h : DS V g) (e : (Comp.emir a b' : CM Map Unit) g = some (u, g')) (ha : a < g.bo) (hp : b'.par = [])
    (hjb : ∀ J ∈ getJmps b'.fin, J.there < g.bo)
    (har : ∀ J ∈ getJmps b'.fin, ∀ r, some r ∈ J.args → r < g.re)
    (hnc : ∀ J ∈ getJmps b'.fin, ¬ RFrom g.blocks J.there a)
    (hA : ∀ J ∈ getJmps b'.fin, ∀ r, some r ∈ J.args → r ∉ V a ∧
      ∀ J' ∈ getJmps b'.fin, ∀ z, RFrom g.blocks J'.there z → OkAt g.blocks V r z)
    (hC : ∀ J ∈ getJmps b'.fin, ∀ z, RFrom g.blocks J.there z → RFrom g.blocks a z ∨
      (V z = [] ∧ ∀ bz, HoonMap.get g.blocks z = some bz → ∀ p ∈ bz.par, p ∈ V a ∨ Q p))
    (hL : ∀ y by' j r, HoonMap.get g.blocks y = some by' → j ∈ getJmps by'.fin → RFrom g.blocks j.there a →
      some r ∈ j.args → ¬ Q r) : DS V g' := by
  simp only [Comp.emir, h.drop, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have hag : ∀ x, x ≠ a → HoonMap.get (HoonMap.put g.blocks a b') x = HoonMap.get g.blocks x :=
    fun x hx => by rw [HoonMap.get_put, if_neg hx]
  have ga : HoonMap.get (HoonMap.put g.blocks a b') a = some b' := by rw [HoonMap.get_put, if_pos rfl]
  -- below a new exit: old paths, away from `a`
  have ex : ∀ J ∈ getJmps b'.fin, ∀ z, RFrom (HoonMap.put g.blocks a b') J.there z →
      RFrom g.blocks J.there z ∧ z ≠ a := fun J hJ z hz => by
    have r1 := rfrom_avoid hag _ _ hz (hnc J hJ)
    exact ⟨r1, fun e => hnc J hJ (e ▸ r1)⟩
  have okp : ∀ r z, z ≠ a → OkAt g.blocks V r z → OkAt (HoonMap.put g.blocks a b') V r z :=
    fun r z hz ok => ⟨ok.1, fun bz hbz => by rw [hag z hz] at hbz; exact ok.2 bz hbz⟩
  refine ⟨downParV_agree (E := (· = a)) h.dpv hag (fun y b2 j hy hb2 hj r hr z hz => ?_)
    (fun y by' j r w z hy hb hj hr hw h1 h2 => ?_), fun x b2 j hb2 hj hr => ?_, fun k b2 hb2 => ?_,
    fun k b2 j hb2 hj => ?_, fun k b2 hb2 r hr => ?_, fun y b2 j r hb2 hj hr => ?_, h.vlt, by simp only [h.drop]⟩
  · subst hy; rw [ga] at hb2; cases hb2
    obtain ⟨r1, r2⟩ := ex j hj z hz
    exact okp r z r2 ((hA j hj r hr).2 j hj z r1)
  · subst hw
    cases h2 with
    | refl => exact ⟨(h.dpv y by' j hb hj r hr _ h1).1, fun bz hbz => by rw [ga] at hbz; cases hbz; rw [hp]; exact List.not_mem_nil⟩
    | step hb2 hj2 h3 =>
      rw [ga] at hb2; cases hb2
      obtain ⟨r1, r2⟩ := ex _ hj2 z h3
      refine okp r z r2 ?_
      rcases hC _ hj2 z r1 with h4 | ⟨hv, hpz⟩
      · exact h.dpv y by' j hb hj r hr z (h1.trans h4)
      · refine ⟨by rw [hv]; exact List.not_mem_nil, fun bz hbz hm => ?_⟩
        rcases hpz bz hbz r hm with h5 | h5
        · exact (h.dpv y by' j hb hj r hr _ h1).1 h5
        · exact hL y by' j r hb hj h1 hr h5
  · by_cases hx : x = a
    · subst hx; rw [ga] at hb2; cases hb2
      exact hnc j hj (rfrom_avoid hag _ _ hr (hnc j hj))
    · rw [hag x hx] at hb2
      rcases rfrom_agree (E := (· = a)) hag _ _ hr with h1 | ⟨w, rfl, h1, h2⟩
      · exact h.nc x b2 j hb2 hj h1
      · cases h2 with
        | refl => exact hx rfl
        | step hb3 hj3 h3 =>
          rw [ga] at hb3; cases hb3
          obtain ⟨r1, -⟩ := ex _ hj3 x h3
          exact hnc _ hj3 (r1.trans (RFrom.step hb2 hj h1))
  · by_cases hk : k = a
    · subst hk; exact ha
    · rw [hag k hk] at hb2; exact h.lab k b2 hb2
  · by_cases hk : k = a
    · subst hk; rw [ga] at hb2; cases hb2; exact hjb j hj
    · rw [hag k hk] at hb2; exact h.jl _ _ _ hb2 hj
  · by_cases hk : k = a
    · subst hk; rw [ga] at hb2; cases hb2; rw [hp] at hr; cases hr
    · rw [hag k hk] at hb2; exact h.par k b2 hb2 r hr
  · by_cases hk : y = a
    · subst hk; rw [ga] at hb2; cases hb2; exact har j hj r hr
    · rw [hag y hk] at hb2; exact h.arg y b2 j r hb2 hj hr

#check @DS.emir

/-! ## Regions that only add blocks -/

/-- **A region of labels from `L` whose jumps go down inside it or to an exit in `X`.** -/
def Conf (bl : Map Blob) (L : Nat) (X : Nat → Prop) : Prop :=
  ∀ k b, L ≤ k → HoonMap.get bl k = some b → ∀ J ∈ getJmps b.fin, (L ≤ J.there ∧ J.there < k) ∨ X J.there

/-- **Below a label of the region**: a label of the region, or below an exit. -/
theorem rfrom_conf {bl : Map Blob} {L : Nat} {X : Nat → Prop} (hc : Conf bl L X) {x z : Nat}
    (h : RFrom bl x z) (hx : L ≤ x) : L ≤ z ∨ ∃ e, X e ∧ RFrom bl e z := by
  induction h with
  | refl => exact Or.inl hx
  | @step x z b j hb hj hr ih =>
    rcases hc x b hx hb j hj with ⟨h1, -⟩ | h1
    · exact ih h1
    · exact Or.inr ⟨_, h1, hr⟩

/-- **A run that only adds blocks** from `g` to `g'`: the blocks below `g.bo` kept, each new block with
its parameters in `P` and its jumps down to an earlier new label or into `X`. -/
structure Seg (X P : Nat → Prop) (g g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  old : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k
  new : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → (∀ p ∈ b.par, P p) ∧
    ∀ J ∈ getJmps b.fin, (g.bo ≤ J.there ∧ J.there < k) ∨ X J.there

theorem Seg.conf {X P : Nat → Prop} {g g' : Comp.Gen Map} (h : Seg X P g g') : Conf g'.blocks g.bo X :=
  fun k b hk hb => (h.new k b hk hb).2

theorem Seg.onlyRe (X P : Nat → Prop) {g g' : Comp.Gen Map} (hl : LabLt g) (o : OnlyRe g g') : Seg X P g g' := by
  obtain ⟨k, rfl, hk⟩ := o
  exact ⟨Nat.le_refl _, hk, fun _ _ => rfl, fun k' b hk' hb => absurd (hl k' b hb) (Nat.not_lt.mpr hk')⟩

theorem Seg.orm (X P : Nat → Prop) {α : Type} {m : CM Map α} {g g' : Comp.Gen Map} {x : α} (hl : LabLt g)
    (hm : ORM m) (e : m g = some (x, g')) : Seg X P g g' := Seg.onlyRe X P hl (hm.q _ _ _ e)

theorem Seg.emit {X P : Nat → Prop} {g g' : Comp.Gen Map} {b : Blob} {n : Nat} (hl : LabLt g) (hd : g.drop = false)
    (e : (Comp.emit b : CM Map Nat) g = some (n, g')) (hp : ∀ p ∈ b.par, P p) (hx : ∀ J ∈ getJmps b.fin, X J.there) :
    Seg X P g g' := by
  obtain ⟨rfl, rfl⟩ := emit_eq e hd
  refine ⟨Nat.le_succ _, Nat.le_refl _, fun k hk => by
    show HoonMap.get (HoonMap.put g.blocks g.bo b) k = _; rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)],
    fun k b' hk hb' => ?_⟩
  change HoonMap.get (HoonMap.put g.blocks g.bo b) k = some b' at hb'
  rw [HoonMap.get_put] at hb'
  split at hb'
  · cases hb'; exact ⟨hp, fun J hJ => Or.inr (hx J hJ)⟩
  · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)

theorem Seg.trans {X1 X2 P : Nat → Prop} {g1 g2 g3 : Comp.Gen Map} (h1 : Seg X1 P g1 g2) (h2 : Seg X2 P g2 g3)
    (hx : ∀ t, X2 t → (g1.bo ≤ t ∧ t < g2.bo) ∨ X1 t) : Seg X1 P g1 g3 where
  bo := Nat.le_trans h1.bo h2.bo
  re := Nat.le_trans h1.re h2.re
  old := fun k hk => (h2.old k (Nat.lt_of_lt_of_le hk h1.bo)).trans (h1.old k hk)
  new := fun k b hk hb => by
    by_cases hk2 : g2.bo ≤ k
    · obtain ⟨p, j⟩ := h2.new k b hk2 hb
      refine ⟨p, fun J hJ => ?_⟩
      rcases j J hJ with ⟨a1, a2⟩ | a
      · exact Or.inl ⟨Nat.le_trans h1.bo a1, a2⟩
      · rcases hx _ a with ⟨a1, a2⟩ | a'
        · exact Or.inl ⟨a1, Nat.lt_of_lt_of_le a2 hk2⟩
        · exact Or.inr a'
    · rw [h2.old k (Nat.lt_of_not_le hk2)] at hb
      exact h1.new k b hk hb

theorem Seg.mono {X X' P P' : Nat → Prop} {g g' : Comp.Gen Map} (h : Seg X P g g') (hx : ∀ t, X t → X' t)
    (hp : ∀ p, P p → P' p) : Seg X' P' g g' :=
  ⟨h.bo, h.re, h.old, fun k b hk hb => ⟨fun p hp' => hp p ((h.new k b hk hb).1 p hp'),
    fun J hJ => ((h.new k b hk hb).2 J hJ).imp_right (hx _)⟩⟩

/-- A new block whose jumps pass nothing and go below `bo` keeps the state fact. -/
theorem DS.emit0 {V : Nat → List Nat} {g g' : Comp.Gen Map} {b : Blob} {n : Nat} (h : DS V g)
    (e : (Comp.emit b : CM Map Nat) g = some (n, g')) (hp : b.par = [])
    (hjb : ∀ J ∈ getJmps b.fin, J.there < g.bo ∧ J.args = []) : DS V g' :=
  h.emit e (fun J hJ => (hjb J hJ).1) (by rw [hp]; exact fun r hr => absurd hr List.not_mem_nil)
    (fun J hJ r hr => by rw [(hjb J hJ).2] at hr; exact absurd hr List.not_mem_nil)
    (fun J hJ => safeV_nil fun r hr => by rw [(hjb J hJ).2] at hr; exact List.not_mem_nil hr)

theorem emit_bo {g g' : Comp.Gen Map} {b : Blob} {n : Nat} (hd : g.drop = false)
    (e : (Comp.emit b : CM Map Nat) g = some (n, g')) : n = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.drop = false := by
  obtain ⟨rfl, rfl⟩ := emit_eq e hd; exact ⟨rfl, rfl, rfl, hd⟩

/-! ## `+mono-try-call` -/

/-- The last two blocks of a step of `+mono-try-call`: the fetch, then the cell test. -/
theorem ds_monoTwo {V : Nat → List Nat} {fail r oh : Nat} {body : List Pole} {g g' : Comp.Gen Map} {x : Nat}
    (h : DS V g) (e : ((do
      let os ← Comp.emit ⟨[], body, Termin.hop (jmp0 oh)⟩
      Comp.emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩) : CM Map Nat) g = some (x, g'))
    (hoh : oh < g.bo) (hf : fail < g.bo) :
    DS V g' ∧ Seg (fun t => t = oh ∨ t = fail) (fun _ => False) g g' ∧ g.bo ≤ x ∧ x < g'.bo := by
  obtain ⟨os, g5, e5, e6⟩ := bind_some e
  obtain ⟨rfl, b5, -, d5⟩ := emit_bo h.drop e5
  obtain ⟨rfl, b6, -, -⟩ := emit_bo d5 e6
  have D5 := h.emit0 e5 rfl fun J hJ => by
    simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact ⟨hoh, rfl⟩
  have j6 : ∀ J ∈ getJmps (Termin.clq r (jmp0 g.bo) (jmp0 fail)), J.there = g.bo ∧ J.args = [] ∨
      J.there = fail ∧ J.args = [] := fun J hJ => by
    simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  refine ⟨D5.emit0 e6 rfl fun J hJ => ?_, ?_, by omega, by omega⟩
  · rcases j6 J hJ with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by omega, b⟩
  · refine (Seg.emit (X := fun t => t = oh ∨ t = fail) h.lab h.drop e5 (fun p hp => absurd hp List.not_mem_nil)
      fun J hJ => ?_).trans (Seg.emit (X := fun t => t = g.bo ∨ t = fail) D5.lab D5.drop e6
      (fun p hp => absurd hp List.not_mem_nil) fun J hJ => ?_) fun t ht => ?_
    · simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact Or.inl rfl
    · rcases j6 J hJ with ⟨a, -⟩ | ⟨a, -⟩
      · exact Or.inl a
      · exact Or.inr a
    · rcases ht with rfl | rfl
      · exact Or.inl ⟨Nat.le_refl _, by omega⟩
      · exact Or.inr (Or.inr rfl)

/-- The common part of the two cell cases of `+mono-try-call`'s loop. -/
theorem ds_monoStep {V : Nat → List Nat} (fail : Nat) (hn tn : Need) (r o : Nat) {g g1 g2 g3 g4 g' : Comp.Gen Map}
    {rt rh ot oh x : Nat} (h : DS V g) (e1 : (re : CM Map Nat) g = some (rt, g1)) (e2 : (re : CM Map Nat) g1 = some (rh, g2))
    (e3 : (monoTryLoop fail tn rt o : CM Map Nat) g2 = some (ot, g3))
    (e4 : (monoTryLoop fail hn rh ot : CM Map Nat) g3 = some (oh, g4)) (ho : o < g.bo) (hf : fail < g.bo)
    (IT : ∀ (r o : Nat) {g g' : Comp.Gen Map} {x : Nat}, DS V g → (monoTryLoop fail tn r o : CM Map Nat) g = some (x, g') →
      o < g.bo → fail < g.bo →
      DS V g' ∧ Seg (fun t => t = o ∨ t = fail) (fun _ => False) g g' ∧ (x = o ∨ (g.bo ≤ x ∧ x < g'.bo)))
    (IH : ∀ (r o : Nat) {g g' : Comp.Gen Map} {x : Nat}, DS V g → (monoTryLoop fail hn r o : CM Map Nat) g = some (x, g') →
      o < g.bo → fail < g.bo →
      DS V g' ∧ Seg (fun t => t = o ∨ t = fail) (fun _ => False) g g' ∧ (x = o ∨ (g.bo ≤ x ∧ x < g'.bo)))
    (tail : DS V g4 → oh < g4.bo → fail < g4.bo →
      DS V g' ∧ Seg (fun t => t = oh ∨ t = fail) (fun _ => False) g4 g' ∧ g4.bo ≤ x ∧ x < g'.bo) :
    DS V g' ∧ Seg (fun t => t = o ∨ t = fail) (fun _ => False) g g' ∧ (x = o ∨ (g.bo ≤ x ∧ x < g'.bo)) := by
  have D2 := (h.orm ORM.re' e1).orm ORM.re' e2
  have S2 : Seg (fun t => t = o ∨ t = fail) (fun _ => False) g g2 :=
    (Seg.orm _ _ h.lab ORM.re' e1).trans (Seg.orm _ _ (h.orm ORM.re' e1).lab ORM.re' e2) fun t ht => Or.inr ht
  have b2' : g2.bo = g.bo := by
    obtain ⟨k1, rfl, -⟩ := ORM.re'.q _ _ _ e1; obtain ⟨k2, rfl, -⟩ := ORM.re'.q _ _ _ e2; rfl
  obtain ⟨D3, S3, x3⟩ := IT rt o D2 e3 (by omega) (by omega)
  have b3 := S3.bo
  have hot : ot < g3.bo := by rcases x3 with rfl | ⟨-, x3⟩ <;> omega
  obtain ⟨D4, S4, x4⟩ := IH rh ot D3 e4 hot (by omega)
  have b4 := S4.bo
  have hoh : oh < g4.bo := by rcases x4 with rfl | ⟨-, x4⟩ <;> omega
  obtain ⟨D6, S6, x6, x6'⟩ := tail D4 hoh (by omega)
  have b6 := S6.bo
  refine ⟨D6, ((S2.trans S3 fun t ht => Or.inr ht).trans S4 fun t ht => ?_).trans S6 fun t ht => ?_,
    Or.inr ⟨by omega, x6'⟩⟩
  · rcases ht with rfl | rfl
    · rcases x3 with rfl | ⟨a1, a2⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨by omega, a2⟩
    · exact Or.inr (Or.inr rfl)
  · rcases ht with rfl | rfl
    · rcases x4 with rfl | ⟨a1, a2⟩
      · rcases x3 with rfl | ⟨a1, a2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, a2⟩
    · exact Or.inr (Or.inr rfl)

/-- **`+mono-try-call`'s loop keeps the state fact and only adds blocks** with no parameter, whose
jumps pass nothing and leave only to `o` or `fail`; it answers `o` or a new label. -/
theorem ds_monoTryLoop {V : Nat → List Nat} (fail : Nat) : ∀ (ned : Need) (r o : Nat) {g g' : Comp.Gen Map}
    {x : Nat}, DS V g → (monoTryLoop fail ned r o : CM Map Nat) g = some (x, g') → o < g.bo → fail < g.bo →
    DS V g' ∧ Seg (fun t => t = o ∨ t = fail) (fun _ => False) g g' ∧ (x = o ∨ (g.bo ≤ x ∧ x < g'.bo))
  | Need.none, r, o, g, g', x, h, e, ho, hf => by
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, Seg.onlyRe _ _ h.lab (OnlyRe.refl _), Or.inl rfl⟩
  | Need.this rn, r, o, g, g', x, h, e, ho, hf => by
    simp only [monoTryLoop] at e
    split at e
    · cases e
    obtain ⟨rfl, b1, -, -⟩ := emit_bo h.drop e
    refine ⟨h.emit0 e rfl fun J hJ => ?_, Seg.emit h.lab h.drop e (fun p hp => absurd hp List.not_mem_nil)
      fun J hJ => ?_, Or.inr ⟨Nat.le_refl _, by omega⟩⟩
    all_goals simp only [getJmps, List.mem_singleton] at hJ; subst hJ
    · exact ⟨ho, rfl⟩
    · exact Or.inl rfl
  | Need.pair hn tn, r, o, g, g', x, h, e, ho, hf => by
    simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    exact ds_monoStep fail hn tn r o h e1 e2 e3 e4 ho hf (ds_monoTryLoop fail tn) (ds_monoTryLoop fail hn)
      fun D4 hoh hf4 => ds_monoTwo D4 e hoh hf4
  | Need.both rn hn tn, r, o, g, g', x, h, e, ho, hf => by
    simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    split at e
    · cases e
    exact ds_monoStep fail hn tn r o h e1 e2 e3 e4 ho hf (ds_monoTryLoop fail tn) (ds_monoTryLoop fail hn)
      fun D4 hoh hf4 => ds_monoTwo D4 e hoh hf4

#check @ds_monoTryLoop

/-- Paths from below `g.bo` in a state that agrees with `g` below `g.bo` but at `a` are old, when they
do not reach `a` in `g`. -/
theorem rfrom_oldLt {g : Comp.Gen Map} {bl' : Map Blob} {a : Nat} (hj : JmpLt g)
    (hag : ∀ x, x < g.bo → x ≠ a → HoonMap.get bl' x = HoonMap.get g.blocks x) :
    ∀ t z, RFrom bl' t z → t < g.bo → ¬ RFrom g.blocks t a → RFrom g.blocks t z := by
  intro t z h
  induction h with
  | refl => exact fun _ _ => RFrom.refl _
  | @step x z b j hb hj' _ ih =>
    intro hx hn
    have hxa : x ≠ a := fun e => hn (e ▸ RFrom.refl _)
    rw [hag x hx hxa] at hb
    exact RFrom.step hb hj' (ih (hj _ _ _ hb hj') fun h' => hn (RFrom.step hb hj' h'))

/-- Old paths that do not reach `a` are paths of a state that agrees below `g.bo` but at `a`. -/
theorem rfrom_lift {g : Comp.Gen Map} {bl' : Map Blob} {a : Nat} (hj : JmpLt g)
    (hag : ∀ x, x < g.bo → x ≠ a → HoonMap.get bl' x = HoonMap.get g.blocks x) :
    ∀ t z, RFrom g.blocks t z → t < g.bo → ¬ RFrom g.blocks t a → RFrom bl' t z := by
  intro t z h
  induction h with
  | refl => exact fun _ _ => RFrom.refl _
  | @step x z b j hb hj' _ ih =>
    intro hx hn
    have hxa : x ≠ a := fun e => hn (e ▸ RFrom.refl _)
    exact RFrom.step (by rw [hag x hx hxa]; exact hb) hj' (ih (hj _ _ _ hb hj') fun h' => hn (RFrom.step hb hj' h'))

/-- A path between two labels starts with a jump. -/
theorem rfrom_inv {bl : Map Blob} {x z : Nat} (h : RFrom bl x z) (hne : x ≠ z) :
    ∃ b j, HoonMap.get bl x = some b ∧ j ∈ getJmps b.fin ∧ RFrom bl j.there z := by
  cases h with
  | refl => exact absurd rfl hne
  | step hb hj hr => exact ⟨_, _, hb, hj, hr⟩

theorem re_eq {g g' : Comp.Gen Map} {r : Nat} (e : (re : CM Map Nat) g = some (r, g')) :
    r = g.re ∧ g' = { g with re := g.re + 1 } := by
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.symm⟩

/-! ## `+soft-try` and the loop of `flag` -/

/-- **`+soft-try` keeps the state fact and only adds blocks**: the merge (parameters the need's
registers and the flag `f`, then on to `nxt`), the good and bad sides (passing fresh registers, and
`pre`), and `+mono-try-call`.  `pre` must be safe below `nxt` and apart from the merge's parameters. -/
theorem ds_softTry {V : Nat → List Nat} {P : Nat → Prop} {src : Nat} {ned : Need} {pre f nxt : Nat}
    {g g' : Comp.Gen Map} {x : Nat} (h : DS V g) (e : (softTry src ned pre f nxt : CM Map Nat) g = some (x, g'))
    (hVn : ∀ z, g.bo ≤ z → V z = []) (hnxt : nxt < g.bo) (hP : ∀ p ∈ flattenNeed ned ++ [f], P p)
    (hpar : ∀ p ∈ flattenNeed ned ++ [f], p < g.re) (hpre : pre < g.re) (hpre' : pre ∉ flattenNeed ned ++ [f])
    (hok : ∀ z, RFrom g.blocks nxt z → OkAt g.blocks V pre z) :
    DS V g' ∧ Seg (· = nxt) P g g' ∧ g.bo ≤ x ∧ x < g'.bo := by
  unfold softTry at e
  obtain ⟨mg, g1, e1, e⟩ := bind_some e
  obtain ⟨tem, g2, e2, e⟩ := bind_some e
  obtain ⟨good, g3, e3, e⟩ := bind_some e
  obtain ⟨zero, g4, e4, e⟩ := bind_some e
  obtain ⟨one, g5, e5, e⟩ := bind_some e
  obtain ⟨bad, g6, e6, e7⟩ := bind_some e
  obtain ⟨rfl, b1, r1, d1⟩ := emit_bo h.drop e1
  have D1 := h.emit e1 (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact hnxt) hpar
    (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
    (fun J hJ => safeV_nil fun r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
  obtain ⟨⟨k2, rfl, hk2⟩, ht2⟩ := needOrdAllocRegs_ge _ _ _ _ e2
  have D2 := D1.onlyRe ⟨k2, rfl, hk2⟩
  obtain ⟨rfl, b3, r3, d3⟩ := emit_bo D2.drop e3
  have b3' : g3.bo = g1.bo + 1 := b3
  -- below the merge: the merge, or old labels below `nxt`
  have g1m : HoonMap.get g1.blocks g.bo = some ⟨flattenNeed ned ++ [f], [], Termin.hop (jmp0 nxt)⟩ := by
    obtain ⟨-, rfl⟩ := emit_eq e1 h.drop; rw [HoonMap.get_put, if_pos rfl]
  have g1o : ∀ k, k < g.bo → HoonMap.get g1.blocks k = HoonMap.get g.blocks k := fun k hk => by
    obtain ⟨-, rfl⟩ := emit_eq e1 h.drop; rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have belowM : ∀ z, RFrom g1.blocks g.bo z → z = g.bo ∨ RFrom g.blocks nxt z := fun z hz => by
    cases hz with
    | refl => exact Or.inl rfl
    | step hb hj hr =>
      rw [g1m] at hb; cases hb; simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact Or.inr (rfrom_oldLt (a := g.bo) h.jl (fun x hx _ => g1o x hx) _ _ hr hnxt
        fun h' => Nat.lt_irrefl _ (rfrom_lt h.jl h' hnxt))
  have D3 := D2.emit e3 (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show g.bo < g1.bo; omega)
    (fun r hr => absurd hr List.not_mem_nil)
    (fun J hJ r hr => by
      simp only [getJmps, List.mem_singleton] at hJ; subst hJ
      simp only [List.mem_append, List.mem_map, List.mem_singleton, Option.some.injEq] at hr
      rcases hr with ⟨y, hy, rfl⟩ | rfl
      · exact (ht2 y ((mem_flatten _ _).1 hy)).2
      · exact Nat.lt_of_lt_of_le hpre (r1 ▸ hk2))
    (fun J hJ => by
      simp only [getJmps, List.mem_singleton] at hJ; subst hJ
      intro r hr z hz
      simp only [List.mem_append, List.mem_map, List.mem_singleton, Option.some.injEq] at hr
      rcases hr with ⟨y, hy, rfl⟩ | rfl
      · have hy' := (ht2 y ((mem_flatten _ _).1 hy)).1
        exact ⟨fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hy' (by rw [r1] at *; exact h.vlt z _ hm)),
          fun bz hbz hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hy' (D1.par z bz hbz _ hm))⟩
      · rcases belowM z hz with rfl | h1
        · exact ⟨by rw [hVn _ (Nat.le_refl _)]; exact List.not_mem_nil, fun bz hbz => by rw [g1m] at hbz; cases hbz; exact hpre'⟩
        · have ok := hok z h1
          have hzl : z < g.bo := rfrom_lt h.jl h1 hnxt
          exact ⟨ok.1, fun bz hbz => by rw [g1o z hzl] at hbz; exact ok.2 bz hbz⟩)
  have E5 : g5.blocks = g3.blocks ∧ g5.bo = g3.bo ∧ g5.re = g3.re + 1 + 1 ∧ zero = g3.re ∧ one = g3.re + 1 := by
    obtain ⟨rfl, rfl⟩ := re_eq e4; obtain ⟨rfl, rfl⟩ := re_eq e5; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨E5b, E5o, E5r, rfl, rfl⟩ := E5
  have D5 : DS V g5 := (D3.orm ORM.re' e4).orm ORM.re' e5
  obtain ⟨rfl, b6, r6, d6⟩ := emit_bo D5.drop e6
  have D6 := D5.emit e6 (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show g.bo < g5.bo; omega)
    (fun r hr => absurd hr List.not_mem_nil)
    (fun J hJ r hr => by
      simp only [getJmps, List.mem_singleton] at hJ; subst hJ
      simp only [List.mem_append, List.mem_map, List.mem_singleton, Option.some.injEq] at hr
      rcases hr with ⟨y, -, rfl⟩ | rfl <;> omega)
    (fun J hJ => by
      simp only [getJmps, List.mem_singleton] at hJ; subst hJ
      intro r hr z hz
      have hge : g3.re ≤ r := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, Option.some.injEq] at hr
        rcases hr with ⟨y, -, rfl⟩ | rfl <;> omega
      exact ⟨fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge (D3.vlt z _ hm)),
        fun bz hbz hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge (D3.par z bz (E5b ▸ hbz) _ hm))⟩)
  have e7' : (monoTryLoop g5.bo tem src g1.bo : CM Map Nat) g6 = some (x, g') := e7
  obtain ⟨D7, S7, x7⟩ := ds_monoTryLoop g5.bo tem src g1.bo D6 e7' (by omega) (by omega)
  have b7 := S7.bo
  have one1 : ∀ J ∈ getJmps (Termin.hop (jmp0 nxt)), J.there = nxt := fun J hJ => by
    simp only [getJmps, List.mem_singleton] at hJ; subst hJ; rfl
  have S1 : Seg (· = nxt) P g g1 := Seg.emit h.lab h.drop e1 hP one1
  have S2 := S1.trans (Seg.onlyRe (· = nxt) P (g := g1) D1.lab ⟨k2, rfl, hk2⟩) fun t ht => Or.inr ht
  have S3 : Seg (· = nxt) P g g3 := S2.trans (Seg.emit (X := (· = g.bo)) D2.lab D2.drop e3
    (fun p hp => absurd hp List.not_mem_nil) fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; rfl)
    fun t ht => Or.inl ⟨by omega, by show t < g1.bo; omega⟩
  have S5 : Seg (· = nxt) P g g5 := (S3.trans (Seg.orm _ _ D3.lab ORM.re' e4) fun t ht => Or.inr ht).trans
    (Seg.orm _ _ (D3.orm ORM.re' e4).lab ORM.re' e5) fun t ht => Or.inr ht
  have S6 : Seg (· = nxt) P g g6 := S5.trans (Seg.emit (X := (· = g.bo)) D5.lab D5.drop e6
    (fun p hp => absurd hp List.not_mem_nil) fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; rfl)
    fun t ht => Or.inl ⟨by omega, by omega⟩
  refine ⟨D7, S6.trans (S7.mono (fun t ht => ht) fun p hp => hp.elim) fun t ht => ?_, ?_, ?_⟩
  · rcases ht with rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · rcases x7 with rfl | ⟨a1, -⟩ <;> omega
  · rcases x7 with rfl | ⟨-, a2⟩ <;> omega

#check @ds_softTry

/-- **The loop of `flag`**: each try's merge takes the flag of its try (above `f0`, falling along the
list), its good side passes the flag below it (`pre`), which no merge already made takes. -/
theorem ds_softFlagLoop {V : Nat → List Nat} {hd f0 : Nat} :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt cur : Nat) {g g' : Comp.Gen Map} {x : Nat × Nat},
    DS V g → (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) g = some (x, g') →
    (∀ z, g.bo ≤ z → V z = []) → (∀ t ∈ tops, ∀ p ∈ flattenNeed t.2.2, p ∈ V hd) → (∀ p ∈ V hd, p < f0) →
    fla.Pairwise (· > ·) → (∀ q ∈ fla, f0 < q ∧ q < g.re ∧ q < cur) → f0 < g.re → nxt < g.bo →
    (∀ q, f0 ≤ q → q < cur → ∀ z, RFrom g.blocks nxt z → OkAt g.blocks V q z) →
    DS V g' ∧ Seg (· = nxt) (fun p => p ∈ V hd ∨ f0 < p) g g' ∧ (x.1 = nxt ∨ (g.bo ≤ x.1 ∧ x.1 < g'.bo))
  | [], fla, nxt, cur, g, g', x, h, e, _, _, _, _, _, _, _, _ => by
    simp only [softFlagLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, Seg.onlyRe _ _ h.lab (OnlyRe.refl _), Or.inl rfl⟩
  | _ :: _, [], nxt, cur, g, g', x, h, e, _, _, _, _, _, _, _, _ => by
    simp only [softFlagLoop, crashM] at e; cases e
  | (q0, r, ned) :: tops, fl :: fla, nxt, cur, g, g', x, h, e, hVn, htr, hvh, hpw, hfl, hf0, hnxt, hok => by
    simp only [softFlagLoop] at e
    obtain ⟨n, g1, e1, e⟩ := bind_some e
    obtain ⟨⟨fir, f'⟩, g2, e2, e3⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl⟩ := e3
    obtain ⟨hfl0, hflr, hflc⟩ := hfl fl List.mem_cons_self
    have hpw' := List.pairwise_cons.mp hpw
    have hvn : ∀ p ∈ flattenNeed ned, p ∈ V hd := htr _ List.mem_cons_self
    suffices key : ∀ pre, f0 ≤ pre → pre < fl → (softTry r ned pre fl nxt : CM Map Nat) g = some (n, g1) →
        DS V g2 ∧ Seg (· = nxt) (fun p => p ∈ V hd ∨ f0 < p) g g2 ∧ ((fir, fl).1 = nxt ∨ (g.bo ≤ (fir, fl).1 ∧ (fir, fl).1 < g2.bo)) by
      cases fla with
      | nil => exact key f0 (Nat.le_refl _) hfl0 e1
      | cons p _ =>
        exact key p (Nat.le_of_lt (hfl p (List.mem_cons_of_mem _ List.mem_cons_self)).1) (hpw'.1 p List.mem_cons_self) e1
    intro pre hpre1 hpre2 e1
    have hpre : f0 ≤ pre ∧ pre < fl := ⟨hpre1, hpre2⟩
    obtain ⟨D1, S1, n1, n2⟩ := ds_softTry (P := fun p => p ∈ V hd ∨ p = fl) h e1 hVn hnxt
      (fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact Or.inl (hvn p hp)
        · exact Or.inr (List.mem_singleton.mp hp))
      (fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact Nat.lt_trans (hvh p (hvn p hp)) hf0
        · rw [List.mem_singleton.mp hp]; exact hflr)
      (by omega)
      (fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hvh _ (hvn _ hm)) hpre.1)
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hpre.2 (Nat.le_of_eq (List.mem_singleton.mp hm).symm)))
      (hok _ hpre.1 (by omega))
    have b1 := S1.bo
    obtain ⟨D2, S2, x2⟩ := ds_softFlagLoop tops fla n fl D1 e2 (fun z hz => hVn z (by omega))
      (fun t ht => htr t (List.mem_cons_of_mem _ ht)) hvh hpw'.2
      (fun q hq => ⟨(hfl q (List.mem_cons_of_mem _ hq)).1,
        Nat.lt_of_lt_of_le (hfl q (List.mem_cons_of_mem _ hq)).2.1 S1.re, hpw'.1 q hq⟩)
      (Nat.lt_of_lt_of_le hf0 S1.re) n2
      (fun q hq hqc z hz => by
        rcases rfrom_conf S1.conf hz n1 with hzl | ⟨_, rfl, hz'⟩
        · refine ⟨by rw [hVn z hzl]; exact List.not_mem_nil, fun bz hbz hm => ?_⟩
          rcases (S1.new z bz hzl hbz).1 q hm with hm' | rfl
          · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hvh q hm') hq)
          · exact Nat.lt_irrefl _ hqc
        · have r1 := rfrom_oldLt (a := g.bo) h.jl (fun x hx _ => S1.old x hx) _ _ hz' hnxt
            fun h' => Nat.lt_irrefl _ (rfrom_lt h.jl h' hnxt)
          have ok := hok q hq (by omega) z r1
          exact ⟨ok.1, fun bz hbz => by rw [S1.old z (rfrom_lt h.jl r1 hnxt)] at hbz; exact ok.2 bz hbz⟩)
    have b2 := S2.bo
    refine ⟨D2, (S1.mono (fun t ht => ht) fun p hp => hp.imp_right fun e => e ▸ hfl0).trans S2 fun t ht => ?_, ?_⟩
    · subst ht; exact Or.inl ⟨n1, n2⟩
    · rcases x2 with h2 | ⟨a1, a2⟩
      · exact Or.inr ⟨h2 ▸ n1, by simp only at h2 ⊢; omega⟩
      · exact Or.inr ⟨by omega, a2⟩

#check @ds_softFlagLoop

theorem reN_eq : ∀ (n : Nat) (g : Comp.Gen Map),
    (reN n : CM Map (List Nat)) g = some (List.range' g.re n, { g with re := g.re + n })
  | 0, g => by simp only [reN, pure_apply, List.range'_zero, Nat.add_zero]
  | n + 1, g => by
    simp only [reN, bind_apply, re_apply, Option.bind_some]
    rw [reN_eq n]
    simp only [Option.bind_some, pure_apply, List.range'_succ, Option.some.injEq, Prod.mk.injEq, true_and]
    congr 1; omega

/-- **`flag` keeps the state fact**: the tries' blocks (`ds_softFlagLoop`), then `head` re-ended to
set the first flag and go to the first try, then `last` to test the flag (on to its old exit, or to
`fail`).  `head` reaches `last` (C4's executed `hl`), and `fail` reaches neither `head` nor `last`,
only labels below `last` or with no parameter. -/
theorem ds_softFlag {V : Nat → List Nat} {s : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)}
    {ht lt : Jmp} {fail : Nat} {g g' : Comp.Gen Map} {f : Nat} (h : DS V g)
    (e : (softFlag s ops tries ht lt fail : CM Map Nat) g = some (f, g'))
    (hVn : ∀ z, g.bo ≤ z → V z = []) {hb : Blob} (hhb : HoonMap.get g.blocks s.head = some hb)
    (hbf : hb.fin = Termin.hop ht) {lb : Blob} (hlb : HoonMap.get g.blocks s.last = some lb)
    (hlf : lb.fin = Termin.hop lt) (hla : lt.args = []) (hne : s.head ≠ s.last)
    (hl : RFrom g.blocks s.head s.last) (htr : ∀ t ∈ tries, ∀ p ∈ flattenNeed t.2.2, p ∈ V s.head)
    (hf : fail < g.bo) (hFh : ¬ RFrom g.blocks fail s.head) (hFl : ¬ RFrom g.blocks fail s.last)
    (hF : ∀ z, RFrom g.blocks fail z → RFrom g.blocks s.last z ∨
      (V z = [] ∧ ∀ bz, HoonMap.get g.blocks z = some bz → bz.par = [])) : DS V g' := by
  unfold softFlag at e
  obtain ⟨f0, g1, e1, e⟩ := bind_some e
  obtain ⟨fla, g2, e2, e⟩ := bind_some e
  obtain ⟨⟨first, f'⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨u4, g4, e4, e⟩ := bind_some e
  obtain ⟨u5, g5, e5, e6⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨rfl, rfl⟩ := e6
  have E2 : g2.blocks = g.blocks ∧ g2.bo = g.bo ∧ f0 = g.re ∧ fla = List.range' (g.re + 1) tries.length ∧
      g2.re = g.re + 1 + tries.length := by
    obtain ⟨rfl, rfl⟩ := re_eq e1
    rw [reN_eq] at e2
    simp only [Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨E2b, E2o, rfl, rfl, E2r⟩ := E2
  have D2 : DS V g2 := (h.orm ORM.re' e1).orm (orm_reN _) e2
  have hhL : g.re ≤ g2.re := by omega
  have hht : ht.there < g.bo := h.jl _ _ _ hhb (by rw [hbf]; exact List.mem_singleton_self _)
  have hjh : ht ∈ getJmps hb.fin := by rw [hbf]; exact List.mem_singleton_self _
  have hjl : lt ∈ getJmps lb.fin := by rw [hlf]; exact List.mem_singleton_self _
  have hH : s.head < g.bo := h.lab _ _ hhb
  have hL : s.last < g.bo := h.lab _ _ hlb
  obtain ⟨D3, S3, x3⟩ := ds_softFlagLoop (hd := s.head) tries.reverse (List.range' (g.re + 1) tries.length).reverse
    ht.there g2.re D2 e3 (fun z hz => hVn z (by omega))
    (fun t ht' => htr t (List.mem_reverse.mp ht')) (fun p hp => h.vlt s.head p hp)
    (List.pairwise_reverse.mpr (by simpa using List.pairwise_lt_range' (s := g.re + 1) (n := tries.length)))
    (fun q hq => by
      rw [List.mem_reverse, List.mem_range'_1] at hq
      exact ⟨by omega, by omega, by omega⟩)
    (by omega) (by omega)
    (fun q hq _ z _ => ⟨fun hm => by have := h.vlt z q hm; omega,
      fun bz hbz hm => by rw [E2b] at hbz; have := h.par z bz hbz q hm; omega⟩)
  have b3 := S3.bo
  -- `g3` agrees with `g` below `g.bo`
  have o3 : ∀ x, x < g.bo → HoonMap.get g3.blocks x = HoonMap.get g.blocks x := fun x hx => by
    rw [S3.old x (by omega), E2b]
  have J3 : JmpLt g := h.jl
  have below : ∀ x z, (x = ht.there ∨ g.bo ≤ x) → RFrom g3.blocks x z → g.bo ≤ z ∨ RFrom g.blocks ht.there z := by
    intro x z hx hz
    have hx' : x = ht.there ∨ g2.bo ≤ x := by rw [E2o]; exact hx
    rcases hx' with rfl | hx'
    · exact Or.inr (rfrom_oldLt (a := g.bo) J3 (fun y hy _ => o3 y hy) _ _ hz hht
        fun h' => Nat.lt_irrefl _ (rfrom_lt J3 h' hht))
    · rcases rfrom_conf S3.conf hz hx' with h1 | ⟨_, rfl, h1⟩
      · exact Or.inl (by omega)
      · exact Or.inr (rfrom_oldLt (a := g.bo) J3 (fun y hy _ => o3 y hy) _ _ h1 hht
          fun h' => Nat.lt_irrefl _ (rfrom_lt J3 h' hht))
  have noHead : ∀ x, (x = ht.there ∨ g.bo ≤ x) → ¬ RFrom g3.blocks x s.head := fun x hx hr => by
    rcases below x _ hx hr with h1 | h1
    · omega
    · exact h.nc _ _ _ hhb hjh h1
  have hfirst : first = ht.there ∨ g.bo ≤ first := by
    rcases x3 with h1 | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr (by omega)
  have hj1 : ∀ J ∈ getJmps (Termin.hop (jmp0 first)), J = jmp0 first := fun J hJ => by
    simp only [getJmps, List.mem_singleton] at hJ; exact hJ
  have hfb : first < g3.bo := by
    rcases x3 with h2 | ⟨-, h2⟩
    · have h2' : first = ht.there := h2; omega
    · exact h2
  have D4 := D3.emir (Q := fun p => g.re ≤ p) e4 (by omega) rfl
    (fun J hJ => by rw [hj1 J hJ]; exact hfb)
    (fun J hJ r hr => by rw [hj1 J hJ] at hr; simp [jmp0] at hr)
    (fun J hJ => by rw [hj1 J hJ]; exact noHead _ hfirst)
    (fun J hJ r hr => by rw [hj1 J hJ] at hr; simp [jmp0] at hr)
    (fun J hJ z hz => by
      rw [hj1 J hJ] at hz
      rcases below _ z hfirst hz with h1 | h1
      · refine Or.inr ⟨hVn z h1, fun bz hbz p hp => ?_⟩
        rcases (S3.new z bz (by omega) hbz).1 p hp with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Nat.le_of_lt h2)
      · exact Or.inl (RFrom.step (by rw [o3 _ hH]; exact hhb) hjh
          (rfrom_lift (a := g.bo) J3 (fun y hy _ => o3 y hy) _ _ h1 hht
            fun h' => Nat.lt_irrefl _ (rfrom_lt J3 h' hht))))
    (fun y by' j r hy hj hr hr' => by
      by_cases hyl : y < g.bo
      · rw [o3 y hyl] at hy; have := h.arg y by' j r hy hj hr'; omega
      · rcases (S3.new y by' (by omega) hy).2 j hj with ⟨h1, -⟩ | h1
        · exact absurd hr (noHead _ (Or.inr (by omega)))
        · exact absurd hr (noHead _ (Or.inl h1)))
  obtain ⟨E4b, E4o, -⟩ := emir_eq D3.drop e4
  have o4 : ∀ x, x < g.bo → x ≠ s.head → HoonMap.get g4.blocks x = HoonMap.get g.blocks x := fun x hx hxh => by
    rw [E4b, HoonMap.get_put, if_neg hxh, o3 x hx]
  have g4l : HoonMap.get g4.blocks s.last = some lb := by rw [o4 _ hL (Ne.symm hne)]; exact hlb
  have nLH : ¬ RFrom g.blocks s.last s.head := fun hr => by
    obtain ⟨b', j', hb', hj', h1⟩ := rfrom_inv hl hne
    rw [hhb] at hb'; cases hb'
    rw [hbf] at hj'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
    exact h.nc _ _ _ hhb hjh (h1.trans hr)
  have hj2 : ∀ J ∈ getJmps (Termin.brz f' lt (jmp0 fail)), J = lt ∨ J = jmp0 fail := fun J hJ => by
    simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hJ; exact hJ
  have fold : ∀ z, RFrom g4.blocks fail z → RFrom g.blocks fail z :=
    fun z hz => rfrom_oldLt (a := s.head) J3 o4 _ _ hz hf hFh
  exact D4.emir (Q := fun _ => False) e5 (by rw [E4o]; omega) rfl
    (fun J hJ => by
      rw [E4o]
      rcases hj2 J hJ with rfl | rfl
      · have := J3 _ _ _ hlb hjl; omega
      · simp only [jmp0]; omega)
    (fun J hJ r hr => by
      rcases hj2 J hJ with rfl | rfl
      · rw [hla] at hr; cases hr
      · simp [jmp0] at hr)
    (fun J hJ => by
      rcases hj2 J hJ with rfl | rfl
      · exact D4.nc _ _ _ g4l hjl
      · exact fun hr => hFl (fold _ hr))
    (fun J hJ r hr => by
      rcases hj2 J hJ with rfl | rfl
      · rw [hla] at hr; cases hr
      · simp [jmp0] at hr)
    (fun J hJ z hz => by
      rcases hj2 J hJ with rfl | rfl
      · exact Or.inl (RFrom.step g4l hjl hz)
      · have r1 := fold z hz
        rcases hF z r1 with h1 | ⟨hv, hp⟩
        · exact Or.inl (rfrom_lift (a := s.head) J3 o4 _ _ h1 hL nLH)
        · refine Or.inr ⟨hv, fun bz hbz p hm => ?_⟩
          have hzh : z ≠ s.head := fun e => hFh (e ▸ r1)
          rw [o4 z (rfrom_lt J3 r1 hf) hzh, ] at hbz
          rw [hp bz hbz] at hm; exact absurd hm List.not_mem_nil)
    (fun _ _ _ _ _ _ _ _ h => h)

#check @ds_softFlag

/-- **A block re-ended with its own end and no parameter keeps the state fact** when its jumps pass
nothing (`+soft-emit`'s `head` with the tries' ops in front, at no tries and on the free path). -/
theorem DS.emirKeep {V : Nat → List Nat} {g g' : Comp.Gen Map} {a : Nat} {b : Blob} {body : List Pole} {u : Unit}
    (h : DS V g) (hb : HoonMap.get g.blocks a = some b) (hj : ∀ J ∈ getJmps b.fin, J.args = [])
    (e : (Comp.emir a ⟨[], body, b.fin⟩ : CM Map Unit) g = some (u, g')) : DS V g' :=
  h.emir (Q := fun _ => False) e (h.lab _ _ hb) rfl (fun J hJ => h.jl _ _ _ hb hJ)
    (fun J hJ r hr => by rw [hj J hJ] at hr; exact absurd hr List.not_mem_nil)
    (fun J hJ => h.nc _ _ _ hb hJ)
    (fun J hJ r hr => by rw [hj J hJ] at hr; exact absurd hr List.not_mem_nil)
    (fun J hJ z hz => Or.inl (RFrom.step hb hJ hz)) (fun _ _ _ _ _ _ _ _ h => h)

#check @DS.emirKeep
#print axioms ds_softFlag
#print axioms DS.emirKeep

end Raw
end SkaModel
end Formalization
