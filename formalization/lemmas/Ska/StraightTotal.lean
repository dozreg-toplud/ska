import lemmas.Ska.CompStraight
import lemmas.Ska.CompStraightMap

/-!
# `+to-straight` returns: the block statement (track T, README Gaps 34)

`+to-straight` of the whole-subject code (`toStraightF cond blocks [%this sub] o`) is its renaming
path with each proxy register renamed as its definition (`toStraightF_run`: the inputs are the run
`[sub]`), so `+rer` and `+rewrite-input` are total and the only arm that can fail is `+chase`, on
the map `bs` that has the entry block moved from `o` to `0`.  Here that is ONE statement about the
blocks, with no state and no run:

* `finTs fin`: where a terminator leads (its jumps, and the block of `%bom [~ x]`).
* `Byp bl o t`: block `o` is one that `+chase` passes in hop mode (no parameter, no op, a `%hop`
  to `t`).  `NotHop bl o`: block `o` is there and does not end in a `%hop`.
* `ChaseOK bs`: no `%lti`; every jump's block is there; a jump with arguments meets a block with
  parameters; the chains of passed blocks end (`Acc`).
* **`chase_isSome`**, `chaseFin_isSome`, `keepBlock_isSome`, `renameBlocks_isSome`,
  **`toStraightF_isSome`**: under `ChaseOK` of the moved map, `+to-straight` returns.
* `LB bl`, **`acc_of_lb`**: a certificate of "the chains end" in the LABELS, with no rank: a
  passed block hops down, or up to a block that does not continue, or up to one that hops below
  the source, or up to one that hops down to one whose hop is below the source or meets a block
  that is not a `%hop` (the kids `o0`, `o1` of `+fork`, the join, the block `+insert-hop` filled).
  Checked on the real compiler before and after each of 8,024 runs (`tools/hoon/bgcheck.py`).
* **`chaseOK_moved`**: `ChaseOK` of the moved map from the same clauses of the blocks themselves,
  when no jump leads to `0` or to the entry.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- Where a terminator leads: its jumps, and the block of `%bom [~ x]` (`+chase-fin` chases it as
a jump with no argument). -/
def finTs : Termin → List Jmp
  | Termin.bom (some x) => [⟨[], x⟩]
  | t => finJumps t

/-- Block `o` is one `+chase` passes in hop mode: no parameter, no op, a `%hop` to `t`. -/
def Byp (bl : Map Blob) (o t : Nat) : Prop :=
  ∃ j : Jmp, HoonMap.get bl o = some ⟨[], [], Termin.hop j⟩ ∧ j.there = t

/-- Block `o` is there and does not end in a `%hop` (so `+chase` stops at it, and no arm of
`+comp` re-points it). -/
def NotHop (bl : Map Blob) (o : Nat) : Prop :=
  ∃ b, HoonMap.get bl o = some b ∧ ∀ t, b.fin ≠ Termin.hop t

theorem Byp.inj {bl : Map Blob} {o t t' : Nat} (h : Byp bl o t) (h' : Byp bl o t') : t = t' := by
  obtain ⟨j, e, rfl⟩ := h
  obtain ⟨j', e', rfl⟩ := h'
  rw [e] at e'
  cases e'; rfl

theorem NotHop.not_byp {bl : Map Blob} {o t : Nat} (h : NotHop bl o) : ¬ Byp bl o t := fun ⟨j, e, _⟩ => by
  obtain ⟨b, eb, hb⟩ := h
  rw [e] at eb
  cases eb
  exact hb j rfl

/-- **What `+chase` asks of the map it reads.** -/
structure ChaseOK (bs : Map Blob) : Prop where
  lti : ∀ o b, HoonMap.get bs o = some b → ∀ n s z o', b.fin ≠ Termin.lti n s z o'
  pres : ∀ o b, HoonMap.get bs o = some b → ∀ j ∈ finTs b.fin, (HoonMap.get bs j.there).isSome = true
  arg : ∀ o b, HoonMap.get bs o = some b → ∀ j ∈ finTs b.fin, j.args ≠ [] →
    ∃ b', HoonMap.get bs j.there = some b' ∧ b'.par ≠ []
  ends : ∀ x, Acc (fun t o => Byp bs o t) x

/-- **`+chase` returns** from a jump whose block is there and, if the jump has arguments, has
parameters, when the same holds of every jump of the map and the chain of passed blocks ends. -/
theorem chase_isSome {bs : Map Blob}
    (hp : ∀ o b, HoonMap.get bs o = some b → ∀ j ∈ finTs b.fin, (HoonMap.get bs j.there).isSome = true)
    (ha : ∀ o b, HoonMap.get bs o = some b → ∀ j ∈ finTs b.fin, j.args ≠ [] →
      ∃ b', HoonMap.get bs j.there = some b' ∧ b'.par ≠ []) :
    ∀ x, Acc (fun t o => Byp bs o t) x → ∀ (br : Bool) (j : Jmp), j.there = x →
      (HoonMap.get bs x).isSome = true → (j.args ≠ [] → ∃ b', HoonMap.get bs x = some b' ∧ b'.par ≠ []) →
      (chase bs br j).isSome = true := by
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro br j hj hb hargs
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp hb
    rw [chase, hj, eb]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i t heq
      by_cases hby : bypassable br b = true
      · rw [if_pos hby]
        obtain ⟨t', rfl⟩ := bypassable_shape hby
        cases heq
        have hj0 : j.args = [] := Classical.byContradiction fun hne => by
          obtain ⟨b', e', hp'⟩ := hargs hne
          rw [eb] at e'
          cases e'
          exact hp' rfl
        rw [if_pos hj0]
        have ht : t ∈ finTs (Termin.hop t) := by simp [finTs, finJumps]
        exact ih t.there ⟨t, eb, rfl⟩ br t rfl (hp x _ eb t ht) (ha x _ eb t ht)
      · rw [if_neg hby]; rfl
    · rfl

/-- `+chase` returns from every jump of a block of a good map. -/
theorem ChaseOK.chase {bs : Map Blob} (h : ChaseOK bs) {o : Nat} {b : Blob} (eb : HoonMap.get bs o = some b)
    (br : Bool) {j : Jmp} (hj : j ∈ finTs b.fin) : ∃ j', chase bs br j = some j' :=
  Option.isSome_iff_exists.mp
    (chase_isSome h.pres h.arg j.there (h.ends _) br j rfl (h.pres o b eb j hj) (h.arg o b eb j hj))

/-- **`+chase-fin` returns** on the end of a block of a good map. -/
theorem chaseFin_isSome {bs : Map Blob} (h : ChaseOK bs) (ren : Nat → Nat) {o : Nat} {b : Blob}
    (eb : HoonMap.get bs o = some b) : (chaseFin bs ren b.fin).isSome = true := by
  have C := fun (br : Bool) (j : Jmp) (hj : j ∈ finTs b.fin) => h.chase eb br hj
  have L := h.lti o b eb
  cases hf : b.fin with
  | clq s z o' =>
    rw [hf] at C
    obtain ⟨z', hz⟩ := C true z (by simp [finTs, finJumps])
    obtain ⟨o'', ho⟩ := C true o' (by simp [finTs, finJumps])
    simp [chaseFin, hz, ho]
  | eqq l r z o' =>
    rw [hf] at C
    obtain ⟨z', hz⟩ := C true z (by simp [finTs, finJumps])
    obtain ⟨o'', ho⟩ := C true o' (by simp [finTs, finJumps])
    simp [chaseFin, hz, ho]
  | brn s z o' =>
    rw [hf] at C
    obtain ⟨z', hz⟩ := C true z (by simp [finTs, finJumps])
    obtain ⟨o'', ho⟩ := C true o' (by simp [finTs, finJumps])
    simp [chaseFin, hz, ho]
  | brz s z o' =>
    rw [hf] at C
    obtain ⟨z', hz⟩ := C true z (by simp [finTs, finJumps])
    obtain ⟨o'', ho⟩ := C true o' (by simp [finTs, finJumps])
    simp [chaseFin, hz, ho]
  | hop t =>
    rw [hf] at C
    obtain ⟨t', ht⟩ := C false t (by simp [finTs, finJumps])
    simp [chaseFin, ht]
  | bom x =>
    cases x with
    | none => rfl
    | some x =>
      rw [hf] at C
      obtain ⟨j', hj⟩ := C true ⟨[], x⟩ (by simp [finTs])
      simp [chaseFin, hj]
  | lti n s z o' => exact absurd hf (L n s z o')
  | jmp a v => rfl
  | jmf a v n => rfl
  | jsp a s => rfl
  | jsf a s n => rfl
  | don s => rfl

theorem keepBlock_isSome {bs : Map Blob} (h : ChaseOK bs) (ren : Nat → Nat) (k : Nat) {b : Blob}
    (eb : HoonMap.get bs k = some b) : (keepBlock bs ren k b).isSome = true := by
  unfold keepBlock
  split
  · rfl
  · rw [Option.isSome_map]
    exact chaseFin_isSome h ren eb

/-- **The fold of the renaming path returns** on a good map. -/
theorem renameBlocks_isSome [HoonMapKeys Map] {bs : Map Blob} (h : ChaseOK bs) (ren : Nat → Nat) :
    (renameBlocks bs ren).isSome = true := by
  unfold renameBlocks
  have H : ∀ (ks : List Nat) (acc : Option (Map Blob)), (∀ k ∈ ks, (HoonMap.get bs k).isSome = true) →
      acc.isSome = true →
      (ks.foldl (fun acc k => acc.bind fun new =>
        (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
          match kb with
          | Option.none => new
          | some b1 => HoonMap.put new k b1) acc).isSome = true := by
    intro ks
    induction ks with
    | nil => intro acc _ ha; exact ha
    | cons k ks ih =>
      intro acc hk ha
      rw [List.foldl_cons]
      refine ih _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) ?_
      obtain ⟨new, rfl⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp (hk k List.mem_cons_self)
      obtain ⟨kb, ek⟩ := Option.isSome_iff_exists.mp (keepBlock_isSome h ren k eb)
      simp [eb, ek]
  exact H _ _ (fun k hk => (HoonMapKeys.mem_keys bs k).mp hk) rfl

/-- **`+to-straight` of the whole-subject code returns** when its entry block is there and the map
with the entry moved to `0` is good. -/
theorem toStraightF_isSome [HoonMapKeys Map] (cond : Map (Nat × List Nat)) {blocks : Map Blob} {sub o : Nat}
    {start : Blob} (hs : HoonMap.get blocks o = some start)
    (h : ChaseOK (HoonMap.put (HoonMap.del blocks o) 0 start)) :
    (toStraightF cond blocks (Need.this sub) o).isSome = true := by
  rw [toStraightF_run cond blocks o (by simp [flattenNeed, isRun]), hs]
  simp only [Option.bind_some, Option.isSome_map]
  exact renameBlocks_isSome h _

/-! ## The chains end: a certificate in the labels -/

/-- **The passed blocks hop down, but for the shapes `+fork` makes**: a passed block never hops to
itself, and when it hops up, to `y`, then `y` does not continue, or hops below the source, or hops
down to a block `z` that does not continue or whose hop is below the source or meets a block that
is not a `%hop`.  (`o0`, `o1` hop up to the join, the join hops down to the block `+insert-hop`
filled, that one below `o0`; a lazy block that `+insert-hop` re-pointed hops up to a `%brz`.) -/
def LB (bl : Map Blob) : Prop :=
  ∀ x y, Byp bl x y → y ≠ x ∧ (x < y → ∀ z, Byp bl y z → z < x ∨ (z < y ∧ ∀ u, Byp bl z u → u < x ∨ NotHop bl u))

/-- **Under `LB` every chain of passed blocks ends.** -/
theorem acc_of_lb {bl : Map Blob} (h : LB bl) : ∀ x, Acc (fun t o => Byp bl o t) x := by
  have H : ∀ n x, x < n → Acc (fun t o => Byp bl o t) x := by
    intro n
    induction n with
    | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx
      refine Acc.intro x fun y hy => ?_
      obtain ⟨ne, up⟩ := h x y hy
      by_cases lt : y < x
      · exact ih y (by omega)
      · refine Acc.intro y fun z hz => ?_
        rcases up (by omega) z hz with zl | ⟨_, hu⟩
        · exact ih z (by omega)
        · refine Acc.intro z fun u hu' => ?_
          rcases hu u hu' with ul | nh
          · exact ih u (by omega)
          · exact Acc.intro u fun v hv => absurd hv nh.not_byp
  exact fun x => H (x + 1) x (Nat.lt_succ_self _)

/-! ## The map with the entry moved to `0` -/

/-- **`ChaseOK` of the map `+to-straight` reads** (the entry block moved from `o` to `0`), from the
clauses of the blocks themselves: no `%lti`, every jump's block is there and is neither `0` nor the
entry, a jump with arguments meets a block with parameters, the chains end. -/
theorem chaseOK_moved {blocks : Map Blob} {o : Nat} {start : Blob} (hs : HoonMap.get blocks o = some start)
    (lti : ∀ k b, HoonMap.get blocks k = some b → ∀ n s z o', b.fin ≠ Termin.lti n s z o')
    (pres : ∀ k b, HoonMap.get blocks k = some b → ∀ j ∈ finTs b.fin,
      j.there ≠ 0 ∧ j.there ≠ o ∧ (HoonMap.get blocks j.there).isSome = true)
    (arg : ∀ k b, HoonMap.get blocks k = some b → ∀ j ∈ finTs b.fin, j.args ≠ [] →
      ∃ b', HoonMap.get blocks j.there = some b' ∧ b'.par ≠ [])
    (ends : ∀ x, Acc (fun t k => Byp blocks k t) x) :
    ChaseOK (HoonMap.put (HoonMap.del blocks o) 0 start) := by
  -- a block of the moved map is a block of the old one, at `o` if it is at `0`
  have src : ∀ k b, HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) k = some b →
      HoonMap.get blocks (if k = 0 then o else k) = some b := fun k b hk => by
    rw [HoonMap.get_put] at hk
    by_cases k0 : k = 0
    · rw [if_pos k0] at hk ⊢
      cases hk; exact hs
    · rw [if_neg k0, HoonMap.get_del] at hk
      rw [if_neg k0]
      by_cases ko : k = o
      · rw [if_pos ko] at hk; cases hk
      · rw [if_neg ko] at hk; exact hk
  -- a block of the old map that is neither at `0` nor at `o` is in the moved one
  have dst : ∀ t, t ≠ 0 → t ≠ o →
      HoonMap.get (HoonMap.put (HoonMap.del blocks o) 0 start) t = HoonMap.get blocks t := fun t t0 to => by
    rw [HoonMap.get_put, if_neg t0, HoonMap.get_del, if_neg to]
  refine ⟨fun k b hk => lti _ b (src k b hk), fun k b hk j hj => ?_, fun k b hk j hj hne => ?_, ?_⟩
  · obtain ⟨j0, jo, jp⟩ := pres _ b (src k b hk) j hj
    rw [dst _ j0 jo]; exact jp
  · obtain ⟨j0, jo, -⟩ := pres _ b (src k b hk) j hj
    rw [dst _ j0 jo]
    exact arg _ b (src k b hk) j hj hne
  · have A : ∀ y, Acc (fun t k => Byp blocks k t) y → ∀ x, (if x = 0 then o else x) = y →
        Acc (fun t k => Byp (HoonMap.put (HoonMap.del blocks o) 0 start) k t) x := by
      intro y hy
      induction hy with
      | intro y _ ih =>
        intro x hx
        refine Acc.intro x fun t ht => ?_
        obtain ⟨j, ej, rfl⟩ := ht
        have e0 := src x _ ej
        rw [hx] at e0
        obtain ⟨j0, -, -⟩ := pres _ _ e0 j (by simp [finTs, finJumps])
        exact ih j.there ⟨j, e0, rfl⟩ j.there (by rw [if_neg j0])
    exact fun x => A _ (ends _) x rfl

end Comp
end SkaModel
end Formalization
