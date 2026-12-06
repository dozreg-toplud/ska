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
  **`toStraightF_isSome`**: under `ChaseOK` of the moved map, `+to-straight` returns.  Track W15:
  at EVERY need, the map path too (`RTot`: `rer_tot`, `rewriteInputGo_tot`, `rewriteOp_tot`,
  `rewriteArgs_tot`, `rewriteBlob_tot`, `mapBlocks_isSome`).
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

/-! ## The map path answers

`+rer` answers at every state (it numbers a register it meets the first time), so `+rewrite-input`,
`+rewrite-par`, `+rewrite-body` and `+rewrite-args` do; `+rewrite-fin` answers where `+chase` does,
so the fold of the map path answers on a good map, at every need. -/

/-- **A step of the map path that answers at every state.** -/
def RTot {α : Type} (x : RM Map α) : Prop := ∀ st, ∃ a st', x st = some (a, st')

theorem RTot.pure {α : Type} (a : α) : RTot (Map := Map) (Pure.pure a) := fun st => ⟨a, st, rfl⟩

theorem RTot.bind {α β : Type} {x : RM Map α} {f : α → RM Map β} (hx : RTot x) (hf : ∀ a, RTot (f a)) :
    RTot (x >>= f) := fun st => by
  obtain ⟨a, st1, e⟩ := hx st
  obtain ⟨b, st2, e2⟩ := hf a st1
  exact ⟨b, st2, by rw [bindR_apply, e]; exact e2⟩

theorem RTot.lift {α : Type} {x : Option α} (h : x.isSome = true) : RTot (Map := Map) (liftR x) := fun st => by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp h
  exact ⟨a, st, rfl⟩

theorem RTot.mapM {α β : Type} {f : α → RM Map β} (hf : ∀ a, RTot (f a)) : ∀ l : List α, RTot (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact RTot.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun _ => (RTot.mapM hf l).bind fun _ => RTot.pure _

/-- **`+rer` answers at every state.** -/
theorem rer_tot (cond : Map (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (r : Nat) :
    RTot (rer cond proxies run ren r) := fun st => by
  unfold rer
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · split <;> exact ⟨_, _, rfl⟩

section MapTot
variable {rr : Nat → RM Map Nat} (hr : ∀ r, RTot (rr r))
include hr

theorem rewriteInputGo_tot : ∀ ned : Need, RTot (rewriteInputGo rr ned)
  | Need.none => RTot.pure _
  | Need.this r => (hr r).bind fun _ => RTot.pure _
  | Need.pair p q =>
    (rewriteInputGo_tot p).bind fun _ => (rewriteInputGo_tot q).bind fun _ => RTot.pure _
  | Need.both r h t =>
    (hr r).bind fun _ => (rewriteInputGo_tot h).bind fun _ => (rewriteInputGo_tot t).bind fun _ => RTot.pure _

theorem rewriteOp_tot (p : Pole) : RTot (rewriteOp rr p) := by
  have hp := fun (v : List Nat) => RTot.mapM hr v
  cases p <;> simp only [rewriteOp, rewritePar] <;>
    repeat (first
      | exact RTot.pure _
      | refine RTot.bind (hr _) fun _ => ?_
      | refine RTot.bind (hp _) fun _ => ?_)

theorem rewriteArgs_tot (j : Jmp) : RTot (rewriteArgs rr j) := by
  unfold rewriteArgs
  split
  · exact RTot.pure _
  · refine RTot.bind (RTot.mapM (fun a => ?_) _) fun _ => RTot.pure _
    cases a with
    | none => exact RTot.pure _
    | some r => exact (hr r).bind fun _ => RTot.pure _

/-- **`+rewrite-blob` answers on a block of a good map.** -/
theorem rewriteBlob_tot {bs : Map Blob} (h : ChaseOK bs) {o : Nat} {b : Blob} (eb : HoonMap.get bs o = some b) :
    RTot (rewriteBlob rr bs b) := by
  have C := fun (br : Bool) (j : Jmp) (hj : j ∈ finTs b.fin) =>
    Option.isSome_iff_exists.mpr (h.chase eb br hj)
  have L := h.lti o b eb
  have J : ∀ (br : Bool) (j : Jmp), j ∈ finTs b.fin →
      RTot (liftR (Map := Map) (chase bs br j) >>= fun j => rewriteArgs rr j) := fun br j hj =>
    (RTot.lift (C br j hj)).bind fun _ => rewriteArgs_tot hr _
  refine (RTot.mapM hr _).bind fun _ => (RTot.mapM (rewriteOp_tot hr) _).bind fun _ => ?_
  refine RTot.bind ?_ fun _ => RTot.pure _
  simp only [rewriteFin, rewriteJump, rewriteHop]
  cases hf : b.fin with
  | clq s z o' =>
    rw [hf] at J
    exact (hr s).bind fun _ => (J true z (by simp [finTs, finJumps])).bind fun _ =>
      (J true o' (by simp [finTs, finJumps])).bind fun _ => RTot.pure _
  | eqq l r z o' =>
    rw [hf] at J
    exact (hr l).bind fun _ => (hr r).bind fun _ => (J true z (by simp [finTs, finJumps])).bind fun _ =>
      (J true o' (by simp [finTs, finJumps])).bind fun _ => RTot.pure _
  | brn s z o' =>
    rw [hf] at J
    exact (hr s).bind fun _ => (J true z (by simp [finTs, finJumps])).bind fun _ =>
      (J true o' (by simp [finTs, finJumps])).bind fun _ => RTot.pure _
  | brz s z o' =>
    rw [hf] at J
    exact (hr s).bind fun _ => (J true z (by simp [finTs, finJumps])).bind fun _ =>
      (J true o' (by simp [finTs, finJumps])).bind fun _ => RTot.pure _
  | hop t =>
    rw [hf] at J
    exact (J false t (by simp [finTs, finJumps])).bind fun _ => RTot.pure _
  | jmp a v => exact (RTot.mapM hr v).bind fun _ => RTot.pure _
  | jmf a v n => exact (RTot.mapM hr v).bind fun _ => RTot.pure _
  | jsp a s => exact (hr s).bind fun _ => RTot.pure _
  | jsf a s n => exact (hr s).bind fun _ => RTot.pure _
  | don s => exact (hr s).bind fun _ => RTot.pure _
  | bom x =>
    cases x with
    | none => exact RTot.pure _
    | some x =>
      rw [hf] at C
      exact (RTot.lift (C true ⟨[], x⟩ (by simp [finTs]))).bind fun _ => RTot.pure _
  | lti n s z o' => exact absurd hf (L n s z o')

/-- **The fold of the map path answers** on a good map, from every state. -/
theorem mapBlocks_isSome [HoonMapKeys Map] {bs : Map Blob} (h : ChaseOK bs) (st0 : Nat × Map Nat) :
    (mapBlocks rr bs st0).isSome = true := by
  unfold mapBlocks
  rw [Option.isSome_map]
  have H : ∀ (ks : List Nat) (acc : Option (Map Blob × (Nat × Map Nat))),
      (∀ k ∈ ks, (HoonMap.get bs k).isSome = true) → acc.isSome = true →
      (ks.foldl (fun acc k => acc.bind fun (new, st) =>
        (HoonMap.get bs k).bind fun b =>
          if k ≠ 0 ∧ bypassable true b then some (new, st) else
          (rewriteBlob rr bs b st).map fun (b1, st1) => (HoonMap.put new k b1, st1)) acc).isSome = true := by
    intro ks
    induction ks with
    | nil => intro acc _ ha; exact ha
    | cons k ks ih =>
      intro acc hk ha
      rw [List.foldl_cons]
      refine ih _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) ?_
      obtain ⟨⟨new, st⟩, rfl⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp (hk k List.mem_cons_self)
      obtain ⟨b1, st1, e1⟩ := rewriteBlob_tot hr h eb st
      simp only [Option.bind_some, eb]
      split
      · rfl
      · rw [e1]; rfl
  exact H _ _ (fun k hk => (HoonMapKeys.mem_keys bs k).mp hk) rfl

end MapTot

/-- **`+to-straight` returns, at every need**, when its entry block is there and the map with the
entry moved to `0` is good: the renaming path (`renameBlocks_isSome`) or the map path
(`mapBlocks_isSome`; `+rer` and `+rewrite-input` answer at every state).  Track W15: generalized in
place from the need `[%this sub]` to every need. -/
theorem toStraightF_isSome [HoonMapKeys Map] (cond : Map (Nat × List Nat)) {blocks : Map Blob} {ned : Need} {o : Nat}
    {start : Blob} (hs : HoonMap.get blocks o = some start)
    (h : ChaseOK (HoonMap.put (HoonMap.del blocks o) 0 start)) :
    (toStraightF cond blocks ned o).isSome = true := by
  unfold toStraightF
  simp only [hs, Option.bind_some]
  have hr := rer_tot (Map := Map) cond (hasProxies cond)
    (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
    (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)
  obtain ⟨input, st, e⟩ := rewriteInputGo_tot hr ned (0, HoonMap.empty)
  rw [rewriteInput, if_pos rfl, e]
  simp only [Option.bind_some]
  split
  · rw [Option.isSome_map]; exact renameBlocks_isSome h _
  · rw [Option.isSome_map]; exact mapBlocks_isSome hr h st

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
