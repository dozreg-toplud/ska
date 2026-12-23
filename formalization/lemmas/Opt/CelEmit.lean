import lemmas.Total.SoftStepTail
import lemmas.Opt.CelCutStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The emitters of `+soft-emit` with tries keep the cell guard (track OPT, run two; (CEL), emitters (E3), (E4))

Behind its cuts, `+soft-emit` of a call with tries makes new blocks (`+soft-walk-emit`, `+soft-try`,
`+mono-try-call`, the blocks of the cold path) and rewrites four old ones (the head, `last`, `plain`, the epilogue
of a deferred `%mean`).  A new block with a `%hed` / `%tal` and no `%cel` in front is made right before the
`%clq` block that alone jumps to it.  This file carries the local form of the cell guard (`CelLocal`, on a view
through a fixed map `u` of registers) through every one of these steps.

* `Exposed u g t`: the block at `t` has the in-body guard (`GuardIn`): it relies on no jump into it.
* `CSt u ent g`: the state invariant: `CelLocal` of the view, labels below `bo-gen`, every jump goes to a block,
  the state emits code, the entry is below `bo-gen`.
* `Mono g g'`: `re-gen` grows and every block stays as it is (the steps that only emit).
* `emit_cel` (a block with the in-body guard whose jumps go to exposed blocks), `emit2_cel` (a block that splits
  the register `r` and the `%clq r` block behind it, which jumps to it by its yes edge), `emir_cel` (an old
  block keeps a prefix of its body; the ops behind pass the checker; its end is as before or jumps to exposed
  blocks), `re_cel`, `quiet_cel`.
* `monoTryLoop_cel`, `softWalkM_cel`, `softWalksM_cel`, `softTry_cel`, `softFlagLoop_cel`, `triesFold_cel`,
  `softFlag_cel`, `softEmitMean_cel`, **`softEmitRest_cel`**: the text of `+soft-emit` behind `+soft-cons`.

The registers: `u` is the identity from `R` up, and a register taken apart by a new block is, seen through `u`,
below `re-gen` when its block is made; so the fresh registers its `%hed` / `%tal` write differ from it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-! ## The view -/

theorem renView_some {bl : TM Blob} {u : Nat → Nat} {k : Nat} {b : Blob} (h : renView bl u k = some b) :
    ∃ b0, HoonMap.get bl k = some b0 ∧ b = renBlob u b0 := by
  unfold renView at h
  cases hb : HoonMap.get bl k with
  | none => rw [hb] at h; cases h
  | some b0 => rw [hb] at h; cases h; exact ⟨b0, rfl, rfl⟩

theorem renView_get {bl : TM Blob} {u : Nat → Nat} {k : Nat} {b0 : Blob} (h : HoonMap.get bl k = some b0) :
    renView bl u k = some (renBlob u b0) := by
  unfold renView; rw [h]; rfl

theorem renView_put (bl : TM Blob) (o : Nat) (c : Blob) (u : Nat → Nat) (k : Nat) :
    renView (HoonMap.put bl o c) u k = if k = o then some (renBlob u c) else renView bl u k := by
  unfold renView; rw [HoonMap.get_put]; split <;> rfl

/-! ## The state invariant -/

/-- The block at `t` relies on no jump into it: its body, seen through `u`, has the in-body guard. -/
def Exposed (u : Nat → Nat) (g : Comp.Gen TM) (t : Nat) : Prop :=
  ∃ b, HoonMap.get g.blocks t = some b ∧ GuardIn (b.body.map (renPole u))

/-- **The state invariant of the steps of `+soft-emit` behind its cuts.** -/
structure CSt (u : Nat → Nat) (ent : Nat) (g : Comp.Gen TM) : Prop where
  loc : CelLocal (renView g.blocks u) ent
  lab : ∀ o b, HoonMap.get g.blocks o = some b → o < g.bo
  tgt : ∀ o b j, HoonMap.get g.blocks o = some b → j ∈ getJmps b.fin → ∃ c, HoonMap.get g.blocks j.there = some c
  drop : g.drop = false
  ent : ent < g.bo

/-- `re-gen` grows and every block stays as it is. -/
structure Mono (g g' : Comp.Gen TM) : Prop where
  re : g.re ≤ g'.re
  stay : ∀ o b, HoonMap.get g.blocks o = some b → HoonMap.get g'.blocks o = some b

theorem Mono.refl (g : Comp.Gen TM) : Mono g g := ⟨Nat.le_refl _, fun _ _ h => h⟩

theorem Mono.trans {g g' g'' : Comp.Gen TM} (h : Mono g g') (h' : Mono g' g'') : Mono g g'' :=
  ⟨Nat.le_trans h.re h'.re, fun o b hb => h'.stay o b (h.stay o b hb)⟩

theorem Mono.exp {u : Nat → Nat} {g g' : Comp.Gen TM} (h : Mono g g') {t : Nat} (he : Exposed u g t) :
    Exposed u g' t := by
  obtain ⟨b, hb, hg⟩ := he
  exact ⟨b, h.stay t b hb, hg⟩

/-- The target of a jump from an end that is no `%clq` relies on no jump. -/
theorem CSt.exposed_of_jump {u : Nat → Nat} {ent : Nat} {g : Comp.Gen TM} (h : CSt u ent g) {o : Nat} {b : Blob}
    {j : Jmp} (hb : HoonMap.get g.blocks o = some b) (hj : j ∈ getJmps b.fin)
    (hn : ∀ s z w, b.fin ≠ Termin.clq s z w) : Exposed u g j.there := by
  obtain ⟨c, hc⟩ := h.tgt o b j hb hj
  refine ⟨c, hc, fun i p s hp hs => ?_⟩
  rcases h.loc j.there (renBlob u c) i p s (renView_get hc) hp hs with h1 | ⟨_, _, _, _, hy⟩
  · exact h1
  · obtain ⟨z, w, e, _⟩ := hy o (renBlob u b) (renJmp u j) (renView_get hb)
      (by show renJmp u j ∈ getJmps (renFin u b.fin)
          rw [getJmps_renFin]; exact List.mem_map.2 ⟨j, hj, rfl⟩) rfl
    exfalso
    have e' : renFin u b.fin = Termin.clq s z w := e
    cases hf : b.fin
    case clq s0 z0 w0 => exact hn _ _ _ hf
    all_goals (rw [hf] at e'; first | cases e' | (simp [renFin] at e'))

theorem hopJ {u : Nat → Nat} {g : Comp.Gen TM} {t : Jmp} (h : Exposed u g t.there) :
    ∀ j ∈ getJmps (Termin.hop t), Exposed u g j.there := fun j hj => by
  have hj' : j ∈ [t] := hj
  rw [List.mem_singleton.1 hj']; exact h

/-! ## The steps -/

/-- **`+emit` of a block with the in-body guard whose jumps go to exposed blocks.** -/
theorem emit_cel {u : Nat → Nat} {ent : Nat} {g g' : Comp.Gen TM} {c : Blob} {a : Nat} (h : CSt u ent g)
    (e : (emit c : CM TM Nat) g = some (a, g')) (hc : GuardIn (c.body.map (renPole u)))
    (hj : ∀ j ∈ getJmps c.fin, Exposed u g j.there) :
    CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a ∧ a = g.bo ∧ g'.re = g.re := by
  obtain ⟨ea, eg⟩ := emitC_at h.drop e
  subst ea; subst eg
  have hne : ∀ k b, HoonMap.get g.blocks k = some b → HoonMap.get (HoonMap.put g.blocks g.bo c) k = some b := by
    intro k b hb
    rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (h.lab k b hb))]; exact hb
  have hself : HoonMap.get (HoonMap.put g.blocks g.bo c) g.bo = some c := by rw [HoonMap.get_put, if_pos rfl]
  refine ⟨⟨?_, ?_, ?_, h.drop, Nat.lt_succ_of_lt h.ent⟩, ⟨Nat.le_refl _, hne⟩, ⟨c, hself, hc⟩, rfl, rfl⟩
  · show CelLocal (renView (HoonMap.put g.blocks g.bo c) u) ent
    refine celLocal_step h.loc ?_ ?_ ?_
    · intro k b hk
      obtain ⟨b0, hb0, rfl⟩ := renView_some hk
      exact ⟨renBlob u b0, (renBlob u b0).body, [], [], renView_get (hne k b0 hb0), (List.append_nil _).symm,
        (List.append_nil _).symm, fun x hx => hx, trivial⟩
    · intro k b' i p s hk hk' hp hs
      rw [renView_put] at hk'
      split at hk'
      · cases hk'; exact Or.inl (hc i p s hp hs)
      · rw [hk] at hk'; cases hk'
    · intro o' c' j hc' hj'
      rw [renView_put] at hc'
      split at hc'
      · cases hc'
        right
        intro c0 hc0
        have hj2 : j ∈ getJmps (renFin u c.fin) := hj'
        rw [getJmps_renFin] at hj2
        obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj2
        obtain ⟨b0, hb0, hg0⟩ := hj j0 hj0
        have hc0' : renView g.blocks u j0.there = some c0 := hc0
        rw [renView_get hb0] at hc0'; cases hc0'; exact hg0
      · exact Or.inl ⟨c', hc', rfl⟩
  · intro o b hb
    have hb' : HoonMap.get (HoonMap.put g.blocks g.bo c) o = some b := hb
    rw [HoonMap.get_put] at hb'
    split at hb'
    · rename_i e; rw [e]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.lab o b hb')
  · intro o b j hb hjm
    have hb' : HoonMap.get (HoonMap.put g.blocks g.bo c) o = some b := hb
    rw [HoonMap.get_put] at hb'
    split at hb'
    · cases hb'
      obtain ⟨b0, hb0, _⟩ := hj j hjm
      exact ⟨b0, hne _ _ hb0⟩
    · obtain ⟨c0, hc0⟩ := h.tgt o b j hb' hjm
      exact ⟨c0, hne _ _ hc0⟩

/-- **A block that takes the register `r` apart, and behind it the `%clq r` block that jumps to it by its yes
edge**: the pair of `+mono-try-call` and of `+soft-walk-emit`. -/
theorem emit2_cel {u : Nat → Nat} {ent : Nat} {g g1 g2 : Comp.Gen TM} {c : Blob} {a a2 r w : Nat} (h : CSt u ent g)
    (e1 : (emit c : CM TM Nat) g = some (a, g1))
    (e2 : (emit ⟨[], [], Termin.clq r (jmp0 a) (jmp0 w)⟩ : CM TM Nat) g1 = some (a2, g2))
    (hpar : c.par = []) (hs : SplitsIn (fun v => v = u r) (c.body.map (renPole u)))
    (hj : ∀ j ∈ getJmps c.fin, Exposed u g j.there) (hw : Exposed u g w) :
    CSt u ent g2 ∧ Mono g g2 ∧ Exposed u g2 a2 := by
  obtain ⟨ea, eg⟩ := emitC_at h.drop e1
  subst ea; subst eg
  obtain ⟨ea2, eg2⟩ := emitC_at (g := { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo c }) h.drop e2
  subst ea2; subst eg2
  have hget : ∀ k, HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1)
      ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) k =
      if k = g.bo + 1 then some ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩
      else if k = g.bo then some c else HoonMap.get g.blocks k := by
    intro k; rw [HoonMap.get_put, HoonMap.get_put]
  have hview : ∀ k, renView (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1)
      ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) u k =
      if k = g.bo + 1 then some (renBlob u ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩)
      else if k = g.bo then some (renBlob u c) else renView g.blocks u k := by
    intro k; rw [renView_put, renView_put]
  have hne : ∀ k b, HoonMap.get g.blocks k = some b → HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c)
      (g.bo + 1) ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) k = some b := by
    intro k b hb
    have := h.lab k b hb
    rw [hget, if_neg (by omega), if_neg (by omega)]; exact hb
  have hwlt : w < g.bo := by
    obtain ⟨bw, hbw, _⟩ := hw
    exact h.lab _ _ hbw
  have hfresh : renView g.blocks u g.bo = none := by
    unfold renView
    cases hb : HoonMap.get g.blocks g.bo with
    | none => rfl
    | some b => exact absurd (h.lab _ _ hb) (Nat.lt_irrefl _)
  have hfresh1 : renView g.blocks u (g.bo + 1) = none := by
    unfold renView
    cases hb : HoonMap.get g.blocks (g.bo + 1) with
    | none => rfl
    | some b => exact absurd (h.lab _ _ hb) (by omega)
  refine ⟨⟨?_, ?_, ?_, h.drop, by show ent < g.bo + 1 + 1; have := h.ent; omega⟩, ⟨Nat.le_refl _, hne⟩,
    ⟨⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩,
      by show HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1) _) (g.bo + 1) = _
         rw [hget, if_pos rfl], guardIn_nil⟩⟩
  · show CelLocal (renView (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1)
      ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) u) ent
    refine celLocal_step h.loc ?_ ?_ ?_
    · intro k b hk
      obtain ⟨b0, hb0, rfl⟩ := renView_some hk
      exact ⟨renBlob u b0, (renBlob u b0).body, [], [], renView_get (hne k b0 hb0), (List.append_nil _).symm,
        (List.append_nil _).symm, fun x hx => hx, trivial⟩
    · intro k b' i p s hk hk' hp hsp
      rw [hview] at hk'
      split at hk'
      · cases hk'
        have hp' : ([] : List Pole)[i]? = some p := hp
        simp at hp'
      · split at hk'
        · rename_i _ ek
          cases hk'
          have hp' : (c.body.map (renPole u))[i]? = some p := hp
          rcases splitsIn_guard hs hp' hsp with ⟨hC, hw'⟩ | h2
          · right
            have hC' : s = u r := hC
            refine ⟨by have := h.ent; omega, by have := h.ent; omega, ?_, hw', ?_⟩
            · show s ∉ c.par.map u
              rw [hpar]; exact List.not_mem_nil
            · intro o' c' j hc' hjm hjk
              rw [hview] at hc'
              split at hc'
              · cases hc'
                exact ⟨renJmp u (jmp0 g.bo), renJmp u (jmp0 w), by rw [hC']; rfl,
                  by show w ≠ k; omega⟩
              · split at hc'
                · cases hc'
                  have hj2 : j ∈ getJmps (renFin u c.fin) := hjm
                  rw [getJmps_renFin] at hj2
                  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj2
                  obtain ⟨b0, hb0, _⟩ := hj j0 hj0
                  have := h.lab _ _ hb0
                  have hjk' : j0.there = k := hjk
                  omega
                · obtain ⟨b0, hb0, rfl⟩ := renView_some hc'
                  have hj2 : j ∈ getJmps (renFin u b0.fin) := hjm
                  rw [getJmps_renFin] at hj2
                  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj2
                  obtain ⟨c0, hc0⟩ := h.tgt _ _ j0 hb0 hj0
                  have := h.lab _ _ hc0
                  have hjk' : j0.there = k := hjk
                  omega
          · exact Or.inl h2
        · rw [hk] at hk'; cases hk'
    · intro o' c' j hc' hj'
      rw [hview] at hc'
      split at hc'
      · cases hc'
        right
        intro c0 hc0
        have hj2 : j ∈ [renJmp u (jmp0 g.bo), renJmp u (jmp0 w)] := hj'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj2
        rcases hj2 with rfl | rfl
        · have hc0' : renView g.blocks u g.bo = some c0 := hc0
          rw [hfresh] at hc0'; cases hc0'
        · obtain ⟨b0, hb0, hg0⟩ := hw
          have hc0' : renView g.blocks u w = some c0 := hc0
          rw [renView_get hb0] at hc0'; cases hc0'; exact hg0
      · split at hc'
        · cases hc'
          right
          intro c0 hc0
          have hj2 : j ∈ getJmps (renFin u c.fin) := hj'
          rw [getJmps_renFin] at hj2
          obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj2
          obtain ⟨b0, hb0, hg0⟩ := hj j0 hj0
          have hc0' : renView g.blocks u j0.there = some c0 := hc0
          rw [renView_get hb0] at hc0'; cases hc0'; exact hg0
        · exact Or.inl ⟨c', hc', rfl⟩
  · intro o b hb
    have hb' : HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1)
      ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) o = some b := hb
    rw [hget] at hb'
    show o < g.bo + 1 + 1
    split at hb'
    · omega
    · split at hb'
      · omega
      · have := h.lab o b hb'; omega
  · intro o b j hb hjm
    have hb' : HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1)
      ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) o = some b := hb
    show ∃ c0, HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1)
      ⟨[], [], Termin.clq r (jmp0 g.bo) (jmp0 w)⟩) j.there = some c0
    rw [hget] at hb'
    split at hb'
    · cases hb'
      have hj2 : j ∈ [jmp0 g.bo, jmp0 w] := hjm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj2
      rcases hj2 with rfl | rfl
      · exact ⟨c, by
          show HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo c) (g.bo + 1) _) g.bo = some c
          rw [hget, if_neg (by omega), if_pos rfl]⟩
      · obtain ⟨b0, hb0, _⟩ := hw
        exact ⟨b0, hne _ _ hb0⟩
    · split at hb'
      · cases hb'
        obtain ⟨b0, hb0, _⟩ := hj j hjm
        exact ⟨b0, hne _ _ hb0⟩
      · obtain ⟨c0, hc0⟩ := h.tgt o b j hb' hjm
        exact ⟨c0, hne _ _ hc0⟩

/-- **`+emir` of an old block**: it keeps a prefix of its body and takes no new parameter, the ops behind the
prefix pass the checker from the set behind it, and its end is as before or jumps to exposed blocks. -/
theorem emir_cel {u : Nat → Nat} {ent : Nat} {g g' : Comp.Gen TM} {o : Nat} {c' b : Blob}
    {pre drop ops : List Pole} {x : Unit} (h : CSt u ent g)
    (e : (emir o c' : CM TM Unit) g = some (x, g'))
    (hb : HoonMap.get g.blocks o = some b) (eb : b.body = pre ++ drop) (ec : c'.body = pre ++ ops)
    (hpar : ∀ y, y ∈ c'.par → y ∈ b.par)
    (hops : SplitsIn (celAfter (fun _ => False) (pre.map (renPole u))) (ops.map (renPole u)))
    (hj : c'.fin = b.fin ∨ ∀ j ∈ getJmps c'.fin, Exposed u g j.there) :
    CSt u ent g' ∧ (∀ t, Exposed u g t → Exposed u g' t) ∧ g'.re = g.re ∧
      (∀ k, k ≠ o → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧ HoonMap.get g'.blocks o = some c' := by
  have eg := emirC_at h.drop e
  subst eg
  have hget : ∀ k, HoonMap.get (HoonMap.put g.blocks o c') k = if k = o then some c' else HoonMap.get g.blocks k :=
    fun k => HoonMap.get_put _ _ _ _
  have hex : ∀ k b0, HoonMap.get g.blocks k = some b0 → ∃ b1, HoonMap.get (HoonMap.put g.blocks o c') k = some b1 := by
    intro k b0 hb0
    rw [hget]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, hb0⟩
  have hexp : ∀ t, Exposed u g t → Exposed u { g with blocks := HoonMap.put g.blocks o c' } t := by
    rintro t ⟨b0, hb0, hg0⟩
    by_cases et : t = o
    · subst et
      rw [hb] at hb0
      cases hb0
      refine ⟨c', by show HoonMap.get (HoonMap.put g.blocks t c') t = _; rw [hget, if_pos rfl], ?_⟩
      rw [ec, List.map_append]
      rw [eb, List.map_append] at hg0
      exact guardIn_ext hg0 hops
    · exact ⟨b0, by show HoonMap.get (HoonMap.put g.blocks o c') t = _; rw [hget, if_neg et]; exact hb0, hg0⟩
  refine ⟨⟨?_, ?_, ?_, h.drop, h.ent⟩, hexp, rfl,
    fun k hk => by show HoonMap.get (HoonMap.put g.blocks o c') k = _; rw [hget, if_neg hk],
    by show HoonMap.get (HoonMap.put g.blocks o c') o = _; rw [hget, if_pos rfl]⟩
  · show CelLocal (renView (HoonMap.put g.blocks o c') u) ent
    refine celLocal_step h.loc ?_ ?_ ?_
    · intro k bk hk
      obtain ⟨b0, hb0, rfl⟩ := renView_some hk
      by_cases ek : k = o
      · subst ek
        rw [hb] at hb0
        cases hb0
        refine ⟨renBlob u c', pre.map (renPole u), drop.map (renPole u), ops.map (renPole u),
          by rw [renView_put, if_pos rfl], ?_, ?_, ?_, hops⟩
        · show b.body.map (renPole u) = _
          rw [eb, List.map_append]
        · show c'.body.map (renPole u) = _
          rw [ec, List.map_append]
        · intro y hy
          have hy' : y ∈ c'.par.map u := hy
          obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy'
          exact List.mem_map.2 ⟨y0, hpar y0 hy0, rfl⟩
      · exact ⟨renBlob u b0, (renBlob u b0).body, [], [], by rw [renView_put, if_neg ek]; exact renView_get hb0,
          (List.append_nil _).symm, (List.append_nil _).symm, fun y hy => hy, trivial⟩
    · intro k b' i p s hk hk' hp hs
      rw [renView_put] at hk'
      split at hk'
      · rename_i ek
        rw [ek, renView_get hb] at hk; cases hk
      · rw [hk] at hk'; cases hk'
    · intro o' c1 j hc1 hj1
      rw [renView_put] at hc1
      split at hc1
      · rename_i eo
        cases hc1
        rcases hj with hsame | hexpj
        · left
          exact ⟨renBlob u b, by rw [eo]; exact renView_get hb,
            by show renFin u c'.fin = renFin u b.fin; rw [hsame]⟩
        · right
          intro c0 hc0
          have hj2 : j ∈ getJmps (renFin u c'.fin) := hj1
          rw [getJmps_renFin] at hj2
          obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj2
          obtain ⟨b0, hb0, hg0⟩ := hexpj j0 hj0
          have hc0' : renView g.blocks u j0.there = some c0 := hc0
          rw [renView_get hb0] at hc0'; cases hc0'; exact hg0
      · exact Or.inl ⟨c1, hc1, rfl⟩
  · intro k bk hk
    have hk' : HoonMap.get (HoonMap.put g.blocks o c') k = some bk := hk
    rw [hget] at hk'
    split at hk'
    · rename_i ek; rw [ek]; exact h.lab o b hb
    · exact h.lab k bk hk'
  · intro k bk j hk hjm
    have hk' : HoonMap.get (HoonMap.put g.blocks o c') k = some bk := hk
    rw [hget] at hk'
    split at hk'
    · cases hk'
      rcases hj with hsame | hexpj
      · rw [hsame] at hjm
        obtain ⟨c0, hc0⟩ := h.tgt o b j hb hjm
        exact hex _ _ hc0
      · obtain ⟨b0, hb0, _⟩ := hexpj j hjm
        exact hex _ _ hb0
    · obtain ⟨c0, hc0⟩ := h.tgt k bk j hk' hjm
      exact hex _ _ hc0

/-- `+re`. -/
theorem re_cel {u : Nat → Nat} {ent : Nat} {g g' : Comp.Gen TM} {r : Nat} (e : (re : CM TM Nat) g = some (r, g'))
    (h : CSt u ent g) : CSt u ent g' ∧ Mono g g' ∧ r = g.re ∧ g'.re = g.re + 1 := by
  obtain ⟨e1, e2⟩ := reC_at e
  subst e1; subst e2
  exact ⟨⟨h.loc, h.lab, h.tgt, h.drop, h.ent⟩, ⟨Nat.le_succ _, fun _ _ hb => hb⟩, rfl, rfl⟩

/-- A step that writes no block, makes no label, keeps `drop` and lets `re-gen` grow. -/
def Quiet {α : Type} (m : CM TM α) : Prop :=
  ∀ g a g', m g = some (a, g') → g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re

theorem Quiet.pure {α : Type} (a : α) : Quiet (Pure.pure a : CM TM α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem Quiet.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : Quiet m) (hf : ∀ a, Quiet (f a)) :
    Quiet (m >>= f) := fun g b g' h => by
  obtain ⟨a, g1, e1, e2⟩ := bindC_some h
  obtain ⟨a1, a2, a3, a4⟩ := hm g a g1 e1
  obtain ⟨b1, b2, b3, b4⟩ := hf a g1 b g' e2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, Nat.le_trans a4 b4⟩

theorem Quiet.crash {α : Type} : Quiet (crashM : CM TM α) := fun g a g' h => by cases h

theorem Quiet.re : Quiet (re : CM TM Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Comp.Gen TM)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩

/-- One step of the walk over the text. -/
macro "quiet_step" : tactic => `(tactic| first
  | exact Quiet.pure _ | exact Quiet.crash | exact Quiet.re
  | assumption | refine Quiet.bind ?_ (fun _ => ?_) | split)

theorem Quiet.needOrdAllocRegs : ∀ n : NeedOrd, Quiet (needOrdAllocRegs n : CM TM Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact Quiet.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat quiet_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat quiet_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat quiet_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat quiet_step

theorem Quiet.reN : ∀ n : Nat, Quiet (reN n : CM TM (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact Quiet.pure _
  | succ n ih => unfold Comp.reN; repeat quiet_step

theorem quiet_cel {α : Type} {m : CM TM α} (hm : Quiet m) {u : Nat → Nat} {ent : Nat} {g g' : Comp.Gen TM} {a : α}
    (e : m g = some (a, g')) (h : CSt u ent g) : CSt u ent g' ∧ Mono g g' := by
  obtain ⟨hb, hbo, hd, hre⟩ := hm g a g' e
  refine ⟨⟨by rw [hb]; exact h.loc, fun o b hob => ?_, fun o b j hob hj => ?_, by rw [hd]; exact h.drop,
    by rw [hbo]; exact h.ent⟩, ⟨hre, fun o b hob => by rw [hb]; exact hob⟩⟩
  · rw [hb] at hob; rw [hbo]; exact h.lab o b hob
  · rw [hb] at hob ⊢; exact h.tgt o b j hob hj

/-! ## Small facts on bodies -/

theorem guardIn_one {p : Pole} (h : Glue.splitReg p = none) : GuardIn [p] :=
  guardIn_nosplit fun q hq => by rw [List.mem_singleton.1 hq]; exact h

/-- The body of a block that takes `s` apart and nothing else: `%hed`, `%tal`, then ops with no split. -/
theorem splits_ht {s dh dt : Nat} (h1 : dh ≠ s) (rest : List Pole) (hrest : ∀ p ∈ rest, Glue.splitReg p = none) :
    SplitsIn (fun v => v = s) (Pole.hed s dh :: Pole.tal s dt :: rest) :=
  ⟨fun s' hs' => by cases hs'; rfl,
    fun s' hs' => by cases hs'; exact Or.inr ⟨rfl, fun e => h1 (Option.some.inj e)⟩,
    splitsIn_nosplit hrest⟩

theorem splits_h {s dh : Nat} : SplitsIn (fun v => v = s) [Pole.hed s dh] :=
  ⟨fun s' hs' => by cases hs'; rfl, trivial⟩

theorem splits_t {s dt : Nat} : SplitsIn (fun v => v = s) [Pole.tal s dt] :=
  ⟨fun s' hs' => by cases hs'; rfl, trivial⟩

/-! ## The arms that only emit -/

theorem monoTryLoop_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) (fail : Nat) :
    ∀ (ned : Need) (r o : Nat) (g g' : Comp.Gen TM) (a : Nat),
    monoTryLoop fail ned r o g = some (a, g') → CSt u ent g → R ≤ g.re → u r < g.re →
    Exposed u g fail → Exposed u g o → CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' a h C hR hr hf ho
    unfold Comp.monoTryLoop at h
    have h' : some (o, g) = some (a, g') := h
    cases h'; exact ⟨C, Mono.refl _, ho⟩
  | lax _ _ _ _ => intro r o g g' a h; unfold Comp.monoTryLoop at h; cases h
  | this rn =>
    intro r o g g' a h C hR hr hf ho
    unfold Comp.monoTryLoop at h
    split at h
    · cases h
    · obtain ⟨C1, M1, E1, -, -⟩ := emit_cel C h (guardIn_one rfl) (hopJ ho)
      exact ⟨C1, M1, E1⟩
  | pair h t ihh iht =>
    intro r o g g' a hm C hR hr hf ho
    unfold Comp.monoTryLoop at hm
    obtain ⟨rt, g1, e1, hm⟩ := bindC_some hm
    obtain ⟨C1, M1, ert, er1⟩ := re_cel e1 C
    obtain ⟨rh, g2, e2, hm⟩ := bindC_some hm
    obtain ⟨C2, M2, erh, er2⟩ := re_cel e2 C1
    have M02 := M1.trans M2
    obtain ⟨ot, g3, e3, hm⟩ := bindC_some hm
    obtain ⟨C3, M3, E3⟩ := iht rt o g2 g3 ot e3 C2 (by omega) (by rw [hu rt (by omega)]; omega) (M02.exp hf)
      (M02.exp ho)
    obtain ⟨oh, g4, e4, hm⟩ := bindC_some hm
    have m3 := M3.re
    obtain ⟨C4, M4, E4⟩ := ihh rh ot g3 g4 oh e4 C3 (by omega) (by rw [hu rh (by omega)]; omega)
      (M3.exp (M02.exp hf)) E3
    obtain ⟨os, g5, e5, hm⟩ := bindC_some hm
    have M04 := (M02.trans M3).trans M4
    obtain ⟨C6, M6, E6⟩ := emit2_cel C4 e5 hm rfl
      (splits_ht (s := u r) (dh := u rh) (dt := u rt) (by rw [hu rh (by omega)]; omega) [] (fun _ hp => absurd hp List.not_mem_nil))
      (hopJ E4) (M04.exp hf)
    exact ⟨C6, M04.trans M6, E6⟩
  | both rn h t ihh iht =>
    intro r o g g' a hm C hR hr hf ho
    unfold Comp.monoTryLoop at hm
    obtain ⟨rt, g1, e1, hm⟩ := bindC_some hm
    obtain ⟨C1, M1, ert, er1⟩ := re_cel e1 C
    obtain ⟨rh, g2, e2, hm⟩ := bindC_some hm
    obtain ⟨C2, M2, erh, er2⟩ := re_cel e2 C1
    have M02 := M1.trans M2
    obtain ⟨ot, g3, e3, hm⟩ := bindC_some hm
    obtain ⟨C3, M3, E3⟩ := iht rt o g2 g3 ot e3 C2 (by omega) (by rw [hu rt (by omega)]; omega) (M02.exp hf)
      (M02.exp ho)
    obtain ⟨oh, g4, e4, hm⟩ := bindC_some hm
    have m3 := M3.re
    obtain ⟨C4, M4, E4⟩ := ihh rh ot g3 g4 oh e4 C3 (by omega) (by rw [hu rh (by omega)]; omega)
      (M3.exp (M02.exp hf)) E3
    split at hm
    · cases hm
    · obtain ⟨os, g5, e5, hm⟩ := bindC_some hm
      have M04 := (M02.trans M3).trans M4
      obtain ⟨C6, M6, E6⟩ := emit2_cel C4 e5 hm rfl
        (splits_ht (s := u r) (dh := u rh) (dt := u rt) (by rw [hu rh (by omega)]; omega) [Pole.mov (u r) (u rn)]
          (fun p hp => by rw [List.mem_singleton.1 hp]; rfl))
        (hopJ E4) (M04.exp hf)
      exact ⟨C6, M04.trans M6, E6⟩

theorem softWalkM_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) :
    ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat) (g g' : Comp.Gen TM) (a : Nat),
    Comp.softWalkM src ned k res nxt g = some (a, g') → CSt u ent g → R ≤ g.re → u src < g.re →
    Exposed u g nxt → CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a := by
  intro ned
  induction ned with
  | none =>
    intro src k res nxt g g' a h C hR hs hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨C, Mono.refl _, hn⟩
    · cases k with
      | void => cases h
      | mk c d =>
        obtain ⟨C1, M1, E1, -, -⟩ := emit_cel C h (guardIn_one rfl) (hopJ hn)
        exact ⟨C1, M1, E1⟩
  | lax _ _ _ _ =>
    intro src k res nxt g g' a h C hR hs hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨C, Mono.refl _, hn⟩
    · cases h
  | this r =>
    intro src k res nxt g g' a h C hR hs hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨C, Mono.refl _, hn⟩
    · cases h
  | both r h t _ _ =>
    intro src k res nxt g g' a h C hR hs hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨C, Mono.refl _, hn⟩
    · cases h
  | pair h t ihh iht =>
    intro src k res nxt g g' a hm C hR hs hn
    unfold Comp.softWalkM at hm
    split at hm
    · have h' : some (nxt, g) = some (a, g') := hm
      cases h'; exact ⟨C, Mono.refl _, hn⟩
    · obtain ⟨mer, g1, e1, hm⟩ := bindC_some hm
      obtain ⟨C1, M1, E1, -, r1⟩ := emit_cel C e1 guardIn_nil (hopJ hn)
      obtain ⟨atm, g2, e2, hm⟩ := bindC_some hm
      obtain ⟨C2, M2, E2, -, r2⟩ := emit_cel C1 e2 guardIn_nil (hopJ (t := ⟨[some src], mer⟩) E1)
      obtain ⟨rh, g3, e3, hm⟩ := bindC_some hm
      obtain ⟨C3, M3, erh, er3⟩ := re_cel e3 C2
      obtain ⟨rt, g4, e4, hm⟩ := bindC_some hm
      obtain ⟨C4, M4, ert, er4⟩ := re_cel e4 C3
      obtain ⟨ph, g5, e5, hm⟩ := bindC_some hm
      obtain ⟨C5, M5⟩ := quiet_cel (m := (if needHasNone h then re else Pure.pure rh : CM TM Nat))
        (by split <;> first | exact Quiet.re | exact Quiet.pure _) e5 C4
      obtain ⟨pt, g6, e6, hm⟩ := bindC_some hm
      obtain ⟨C6, M6⟩ := quiet_cel (m := (if needHasNone t then re else Pure.pure rt : CM TM Nat))
        (by split <;> first | exact Quiet.re | exact Quiet.pure _) e6 C5
      obtain ⟨c, g7, e7, hm⟩ := bindC_some hm
      obtain ⟨C7, M7, ec, er7⟩ := re_cel e7 C6
      have M27 := ((((M2.trans M3).trans M4).trans M5).trans M6).trans M7
      obtain ⟨con, g8, e8, hm⟩ := bindC_some hm
      obtain ⟨C8, M8, E8, -, r8⟩ := emit_cel C7 e8 (guardIn_one rfl) (hopJ (t := ⟨[some c], mer⟩) (M27.exp E1))
      have m5 := M5.re
      have m6 := M6.re
      obtain ⟨wt, g9, e9, hm⟩ := bindC_some hm
      obtain ⟨C9, M9, E9⟩ := iht rt (So.tel k) pt con g8 g9 wt e9 C8 (by omega) (by rw [hu rt (by omega)]; omega) E8
      have m9 := M9.re
      obtain ⟨wh, g10, e10, hm⟩ := bindC_some hm
      obtain ⟨C10, M10, E10⟩ := ihh rh (So.hed k) ph wt g9 g10 wh e10 C9 (by omega)
        (by rw [hu rh (by omega)]; omega) E9
      obtain ⟨cel, g11, e11, hm⟩ := bindC_some hm
      have M310 := (((M3.trans M4).trans M5).trans M6).trans M7 |>.trans M8 |>.trans M9 |>.trans M10
      have hne : u rh ≠ u src := by rw [hu rh (by omega)]; omega
      obtain ⟨C12, M12, E12⟩ := emit2_cel C10 e11 hm rfl
        (by
          show SplitsIn (fun v => v = u src) (((if h = Need.none then [] else [Pole.hed src rh]) ++
            (if t = Need.none then [] else [Pole.tal src rt])).map (renPole u))
          by_cases eh : h = Need.none <;> by_cases et : t = Need.none
          · rw [if_pos eh, if_pos et]; exact trivial
          · rw [if_pos eh, if_neg et]; exact splits_t
          · rw [if_neg eh, if_pos et]; exact splits_h
          · rw [if_neg eh, if_neg et]
            exact splits_ht hne [] (fun _ hp => absurd hp List.not_mem_nil))
        (hopJ E10) (M310.exp E2)
      exact ⟨C12, ((M1.trans M2).trans M310).trans M12, E12⟩

theorem softWalksM_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) :
    ∀ (wal : List SoftWalk) (nxt : Nat) (g g' : Comp.Gen TM) (a : Nat),
    softWalksM wal nxt g = some (a, g') → CSt u ent g → R ≤ g.re → (∀ j ∈ wal, u j.1 < g.re) →
    Exposed u g nxt → CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a := by
  intro wal
  induction wal with
  | nil =>
    intro nxt g g' a h C hR hw hn
    have h' : some (nxt, g) = some (a, g') := h
    cases h'; exact ⟨C, Mono.refl _, hn⟩
  | cons j wal ih =>
    intro nxt g g' a h C hR hw hn
    have h1 : (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal) :
        CM TM Nat) g = some (a, g') := h
    rw [List.foldrM_cons] at h1
    obtain ⟨n, g1, e1, h1⟩ := bindC_some h1
    obtain ⟨C1, M1, E1⟩ := ih _ _ _ _ e1 C hR (fun j' hj' => hw j' (List.mem_cons_of_mem _ hj')) hn
    obtain ⟨C2, M2, E2⟩ := softWalkM_cel hu _ _ _ _ _ _ _ _ h1 C1 (Nat.le_trans hR M1.re)
      (Nat.lt_of_lt_of_le (hw j List.mem_cons_self) M1.re) E1
    exact ⟨C2, M1.trans M2, E2⟩

theorem softTry_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) {src : Nat} {ned : Need}
    {pre f nxt : Nat} {g g' : Comp.Gen TM} {a : Nat} (h : softTry src ned pre f nxt g = some (a, g'))
    (C : CSt u ent g) (hR : R ≤ g.re) (hs : u src < g.re) (hn : Exposed u g nxt) :
    CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a := by
  unfold Comp.softTry at h
  obtain ⟨merge, g1, e1, h⟩ := bindC_some h
  obtain ⟨C1, M1, E1, -, -⟩ := emit_cel C e1 guardIn_nil (hopJ hn)
  obtain ⟨tem, g2, e2, h⟩ := bindC_some h
  obtain ⟨C2, M2⟩ := quiet_cel (Quiet.needOrdAllocRegs _) e2 C1
  obtain ⟨good, g3, e3, h⟩ := bindC_some h
  obtain ⟨C3, M3, E3, -, -⟩ := emit_cel C2 e3 guardIn_nil
    (hopJ (t := ⟨(flattenNeed tem).map some ++ [some pre], merge⟩) (M2.exp E1))
  obtain ⟨zer, g4, e4, h⟩ := bindC_some h
  obtain ⟨C4, M4, -, -⟩ := re_cel e4 C3
  obtain ⟨one, g5, e5, h⟩ := bindC_some h
  obtain ⟨C5, M5, -, -⟩ := re_cel e5 C4
  obtain ⟨bad, g6, e6, h⟩ := bindC_some h
  have M25 := ((M2.trans M3).trans M4).trans M5
  obtain ⟨C6, M6, E6, -, -⟩ := emit_cel C5 e6
    (guardIn_nosplit (fun p hp => by
      have hp' : p ∈ [Pole.imm (A 0) (u zer), Pole.imm (A 1) (u one)] := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> rfl))
    (hopJ (t := ⟨(flattenNeed ned).map (fun _ => some zer) ++ [some one], merge⟩) (M25.exp E1))
  have M06 := (M1.trans M25).trans M6
  obtain ⟨C7, M7, E7⟩ := monoTryLoop_cel hu _ _ _ _ _ _ _ h C6 (Nat.le_trans hR M06.re)
    (Nat.lt_of_lt_of_le hs M06.re) E6 (M6.exp (M5.exp (M4.exp E3)))
  exact ⟨C7, M06.trans M7, E7⟩

theorem softFlagLoop_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat) (g g' : Comp.Gen TM) (a : Nat × Nat),
    softFlagLoop f0 tops fla nxt g = some (a, g') → CSt u ent g → R ≤ g.re → (∀ t ∈ tops, u t.2.1 < g.re) →
    Exposed u g nxt → CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a.1 := by
  intro tops
  induction tops with
  | nil =>
    intro fla nxt g g' a h C hR ht hn
    unfold Comp.softFlagLoop at h
    have h' : some ((nxt, f0), g) = some (a, g') := h
    cases h'; exact ⟨C, Mono.refl _, hn⟩
  | cons q tops ih =>
    intro fla nxt g g' a h C hR ht hn
    obtain ⟨q1, r, ned⟩ := q
    cases fla with
    | nil => unfold Comp.softFlagLoop at h; cases h
    | cons fl fla =>
      unfold Comp.softFlagLoop at h
      obtain ⟨n, g1, e1, h⟩ := bindC_some h
      obtain ⟨C1, M1, E1⟩ := softTry_cel hu e1 C hR (ht (q1, r, ned) List.mem_cons_self) hn
      obtain ⟨x, g2, e2, h⟩ := bindC_some h
      obtain ⟨C2, M2, E2⟩ := ih _ _ _ _ _ e2 C1 (Nat.le_trans hR M1.re)
        (fun t' ht' => Nat.lt_of_lt_of_le (ht t' (List.mem_cons_of_mem _ ht')) M1.re) E1
      obtain ⟨fir, f'⟩ := x
      have h' : some ((fir, fl), g2) = some (a, g') := h
      cases h'
      exact ⟨C2, M1.trans M2, E2⟩

/-- The tries of the path with no flag (the fold of `+mono-try-call`). -/
theorem triesFold_cel {u : Nat → Nat} {ent R : Nat} (hu : ∀ v, R ≤ v → u v = v) (fail : Nat)
    (f : Nat → (Nat × Nat × Need) → CM TM Nat) (hf : ∀ nxt x, f nxt x = monoTryCall x.2.2 nxt x.2.1 fail) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat) (g g' : Comp.Gen TM) (a : Nat),
    (tries.foldlM f nxt : CM TM Nat) g = some (a, g') → CSt u ent g → R ≤ g.re →
    (∀ t ∈ tries, u t.2.1 < g.re) → Exposed u g fail → Exposed u g nxt →
    CSt u ent g' ∧ Mono g g' ∧ Exposed u g' a := by
  intro tries
  induction tries with
  | nil =>
    intro nxt g g' a h C hR ht hfl hn
    have h' : some (nxt, g) = some (a, g') := h
    cases h'; exact ⟨C, Mono.refl _, hn⟩
  | cons x tries ih =>
    intro nxt g g' a h C hR ht hfl hn
    rw [List.foldlM_cons] at h
    obtain ⟨n, g1, e1, h⟩ := bindC_some h
    rw [hf] at e1
    obtain ⟨C1, M1, E1⟩ := monoTryLoop_cel hu _ _ _ _ _ _ _ e1 C hR (ht x List.mem_cons_self) hfl hn
    obtain ⟨C2, M2, E2⟩ := ih _ _ _ _ h C1 (Nat.le_trans hR M1.re)
      (fun t' ht' => Nat.lt_of_lt_of_le (ht t' (List.mem_cons_of_mem _ ht')) M1.re) (M1.exp hfl) E1
    exact ⟨C2, M1.trans M2, E2⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.emit_cel
#check @Formalization.SkaModel.Opt.emit2_cel
#check @Formalization.SkaModel.Opt.emir_cel
#print axioms Formalization.SkaModel.Opt.emit_cel
#print axioms Formalization.SkaModel.Opt.emit2_cel
#print axioms Formalization.SkaModel.Opt.emir_cel
#print axioms Formalization.SkaModel.Opt.softWalksM_cel
#print axioms Formalization.SkaModel.Opt.softFlagLoop_cel
#print axioms Formalization.SkaModel.Opt.triesFold_cel
