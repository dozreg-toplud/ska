import lemmas.Glue.EntryPoisThread

/-!
# The run invariant of the static poison annotation on the state (track H14, 2026-12-09)

H13 7.1: the run invariant of `PoisCtxKerf` is a static annotation `PoisCtx` of the unproxied view
`renView g.blocks (vmap g.cond)` carried with the state facts `poisCtx_sectThread` asks.  Here:

* **`CondSt g`**: `cond`'s keys and definitions below `re`, no definition a key (`hck`, `hlt`, `hdk` of
  `poisCtx_sectThread` / `sectThread_desc`), every register of a block below `re` (the view of the old blocks
  does not see a new proxy).  `condSt_of_IL`: it is a part of track D's precondition of a run `Raw.IL` (so of
  every run's post `Raw.JL`).  **`CondKeep c c'`**: `cond` keeps the entries of the older `c` (`hW` of
  `poisCtx_sectThread` is `CondKeep cW g.cond`, `hW_of_keep`: the no branch's proxies kept over the yes branch).
* **`PoisSt g Rq ctx gd`**: `CondSt g` and `PoisCtx` of the view with the requirement `Rq`.
* The steps of `runLCH` lifted (H13 7.2, as `KPA`): `poisSt_gen0`, `poisSt_re` (`+re`), `poisSt_proxy` (`+proxy`: a
  fresh key, the view unchanged, `vmap_put_fresh`; the proxy reads as its definition), `poisSt_emit` (`+emit` at
  the fresh label `bo`: `poisCtx_emit`), `poisSt_addOps` (`+add-ops`: `poisBlk_addOps` on the view,
  `poisCtx_upd_same`); `+sect`: `sectThread_descSt` (`hlt` from the state), `condSt_sect`, `condKeep_sect` (the
  frame: a `+sect` re-points only proxies made since its `condBefore`), `CondSt.sel_lt` / `CondSt.sel_nokey`
  (`hlt` / `hdk`), `hW_of_keep`; `PoisSt.sect` (with `poisCtx_sectThread`'s output).
* **The top `+kerf`** (`poisSt_kerf`): the hop block at `bo` (`poisBlk_hop0`), then `+kern`'s walk (`walkLazy_inv`;
  each entry `poisSt_kernGate`: `+sure-require-look`, the proxy, `+kern-need`, `+add-ops`), from the invariant at
  the end of the run with no facts at the result's entry and no facts and no guards at its lazy entries (these and
  the structural facts are its hypotheses, NOT executed); then `PoisCtxKerf`'s annotation is `PoisSt.ann` at
  `rqAt o noF` (`PoisCtx.rq_mono`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path Comp Raw
open SccLoop (upd upd_same upd_ne)

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `cond`'s state facts -/

/-- **The state facts of the run invariant**: every key of `cond` and its definition below `re`, no definition a
key (the unproxying is one step), every register of a block below `re`. -/
structure CondSt (g : Comp.Gen Map) : Prop where
  key : ∀ k v, HoonMap.get g.cond k = some v → k < g.re
  df : ∀ k v, HoonMap.get g.cond k = some v → v.1 < g.re
  dk : ∀ k v, HoonMap.get g.cond k = some v → HoonMap.get g.cond v.1 = Option.none
  regs : ∀ k b, HoonMap.get g.blocks k = some b → BlobIn (· < g.re) b

/-- **`cond` keeps the entries of the older `c`.** -/
def CondKeep (c c' : Map (Nat × List Nat)) : Prop := ∀ k v, HoonMap.get c k = some v → HoonMap.get c' k = some v

theorem CondKeep.refl (c : Map (Nat × List Nat)) : CondKeep c c := fun _ _ e => e

theorem CondKeep.trans {c1 c2 c3 : Map (Nat × List Nat)} (a : CondKeep c1 c2) (b : CondKeep c2 c3) :
    CondKeep c1 c3 := fun k v e => b k v (a k v e)

theorem condSt_gen0 : CondSt (gen0 : Comp.Gen Map) where
  key := fun k v h => by simp [gen0, HoonMap.get_empty] at h
  df := fun k v h => by simp [gen0, HoonMap.get_empty] at h
  dk := fun k v h => by simp [gen0, HoonMap.get_empty] at h
  regs := fun k b h => by simp [gen0, HoonMap.get_empty] at h

/-- **`CondSt` from track D's precondition of a run** (`Raw.IL`; so at the end of every run, `Raw.JL`). -/
theorem condSt_of_IL {S : Type} [HoonSet S] {K : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map}
    (h : Raw.IL K goal g) : CondSt g where
  key := fun k v e => (h.cond k v e).1
  df := fun k v e => (h.cond k v e).2.2.2.1
  dk := fun k v e => (h.cond k v e).2.2.2.2
  regs := h.regs

/-- **A step that keeps `cond`** and grows `re`, its blocks below the new `re`. -/
theorem CondSt.step {g g' : Comp.Gen Map} (h : CondSt g) (hc : g'.cond = g.cond) (hr : g.re ≤ g'.re)
    (hb : ∀ k b, HoonMap.get g'.blocks k = some b → BlobIn (· < g'.re) b) : CondSt g' where
  key := fun k v e => by rw [hc] at e; exact Nat.lt_of_lt_of_le (h.key k v e) hr
  df := fun k v e => by rw [hc] at e; exact Nat.lt_of_lt_of_le (h.df k v e) hr
  dk := fun k v e => by rw [hc] at e ⊢; exact h.dk k v e
  regs := hb

theorem CondSt.fresh {g : Comp.Gen Map} (h : CondSt g) : HoonMap.get g.cond g.re = Option.none := by
  cases e : HoonMap.get g.cond g.re with
  | none => rfl
  | some v => exact absurd (h.key _ v e) (Nat.lt_irrefl _)

/-! ## `+proxy` -/

/-- **What `+proxy` does**: the register `re`, `re` one more, the blocks unchanged, `cond` unchanged (when
dropping) or the fresh key put. -/
theorem proxy_out {g g' : Comp.Gen Map} {r o p : Nat} (e : proxy r o g = some (p, g')) :
    p = g.re ∧ g'.re = g.re + 1 ∧ g'.blocks = g.blocks ∧
      ((g.drop = true ∧ g'.cond = g.cond) ∨ (g.drop = false ∧ ∃ tag, g'.cond = HoonMap.put g.cond g.re (r, tag))) := by
  unfold proxy at e
  simp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl, Or.inl ⟨by assumption, rfl⟩⟩
  · obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact ⟨rfl, rfl, rfl, Or.inr ⟨Bool.eq_false_iff.mpr ‹_›, tag, rfl⟩⟩

/-- A fresh key put in `cond` keeps the view of every other register. -/
theorem vmap_put_fresh {c : Map (Nat × List Nat)} {p x : Nat} {v : Nat × List Nat}
    (hp : HoonMap.get c p = Option.none) (hx : x ≠ p) : vmap (HoonMap.put c p v) x = vmap c x := by
  have e1 : hasProxies (HoonMap.put c p v) = true :=
    hasProxies_of_get (k := p) (v := v) (by rw [HoonMap.get_put, if_pos rfl])
  unfold vmap
  rw [e1, if_pos rfl]
  cases hc : hasProxies c with
  | true => simp only [if_true]; unfold unproxy; rw [HoonMap.get_put, if_neg hx]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have hn : HoonMap.get c x = Option.none := by
      cases e : HoonMap.get c x with
      | none => rfl
      | some w => rw [hasProxies_of_get e] at hc; cases hc
    unfold unproxy; rw [HoonMap.get_put, if_neg hx, hn]

/-- The view is the same under two maps that agree on the registers of the blocks. -/
theorem renView_congr {bs : Map Blob} {f f' : Nat → Nat} {P : Nat → Prop}
    (hb : ∀ k b, HoonMap.get bs k = some b → BlobIn P b) (hf : ∀ x, P x → f x = f' x) :
    renView bs f = renView bs f' := funext fun k => by
  unfold renView
  cases e : HoonMap.get bs k with
  | none => rfl
  | some b => simp only [Option.map_some]; rw [renBlob_congr hf (hb k b e)]

theorem condSt_proxy {g g' : Comp.Gen Map} {r o p : Nat} (h : CondSt g) (e : proxy r o g = some (p, g'))
    (hr : r < g.re) (hn : HoonMap.get g.cond r = Option.none) : CondSt g' ∧ CondKeep g.cond g'.cond := by
  obtain ⟨-, hre, hbl, hc⟩ := proxy_out e
  have hb : ∀ k b, HoonMap.get g'.blocks k = some b → BlobIn (· < g'.re) b := fun k b hk => by
    rw [hbl] at hk; rw [hre]; exact (h.regs k b hk).mono fun _ hx => Nat.lt_succ_of_lt hx
  rcases hc with ⟨-, hc⟩ | ⟨-, tag, hc⟩
  · exact ⟨h.step hc (by rw [hre]; exact Nat.le_succ _) hb, by rw [hc]; exact CondKeep.refl _⟩
  have hk : ∀ k v, HoonMap.get g.cond k = some v → k ≠ g.re := fun k v e' ek => by
    subst ek; exact absurd (h.key _ v e') (Nat.lt_irrefl _)
  refine ⟨⟨fun k v e' => ?_, fun k v e' => ?_, fun k v e' => ?_, hb⟩, fun k v e' => ?_⟩
  · rw [hc, HoonMap.get_put] at e'; rw [hre]
    split at e'
    · rename_i ek; rw [ek]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.key k v e')
  · rw [hc, HoonMap.get_put] at e'; rw [hre]
    split at e'
    · cases e'; exact Nat.lt_succ_of_lt hr
    · exact Nat.lt_succ_of_lt (h.df k v e')
  · rw [hc, HoonMap.get_put] at e' ⊢
    split at e'
    · cases e'; rw [if_neg (Nat.ne_of_lt hr)]; exact hn
    · rw [if_neg (Nat.ne_of_lt (h.df k v e'))]; exact h.dk k v e'
  · rw [hc, HoonMap.get_put, if_neg (hk k v e')]; exact e'

/-! ## The invariant -/

/-- **The run invariant** (track H14): the state facts and the static annotation of the unproxied view with the
requirement `Rq`, facts `ctx`, guards `gd`. -/
structure PoisSt (g : Comp.Gen Map) (Rq : Nat → Option BrFacts) (ctx : Nat → BrFacts)
    (gd : Nat → Nat → Nat → Bool → Prop) : Prop where
  st : CondSt g
  ann : PoisCtx (renView g.blocks (vmap g.cond)) Rq ctx gd

theorem upd_eta {V : Type} (f : Nat → V) (n : Nat) : upd f n (f n) = f := funext fun k => by
  unfold upd; split
  · rename_i e; rw [e]
  · rfl

variable {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}

/-- **The start**: no blocks, any requirement, no facts, no guards. -/
theorem poisSt_gen0 (Rq : Nat → Option BrFacts) :
    PoisSt (gen0 : Comp.Gen Map) Rq (fun _ => noF) (fun _ => noG) where
  st := condSt_gen0
  ann := ⟨fun o F _ t v h => (nomatch h), fun o b h => by simp [renView, gen0, HoonMap.get_empty] at h⟩

/-- **`+re`.** -/
theorem poisSt_re {g g' : Comp.Gen Map} {x : Nat} (h : PoisSt g Rq ctx gd)
    (e : (Comp.re : CM Map Nat) g = some (x, g')) :
    PoisSt g' Rq ctx gd ∧ x = g.re ∧ g'.re = g.re + 1 ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond := by
  rw [re_apply] at e; cases e
  exact ⟨⟨h.st.step rfl (Nat.le_succ _) fun k b hb => (h.st.regs k b hb).mono fun _ hx => Nat.lt_succ_of_lt hx,
    h.ann⟩, rfl, rfl, rfl, rfl⟩

/-- **`+proxy`** of a register below `re` that is no key: the view is unchanged (the new key is above every
register of a block), `cond` keeps its entries, and when not dropping the proxy reads as `r`. -/
theorem poisSt_proxy {g g' : Comp.Gen Map} {r o p : Nat} (h : PoisSt g Rq ctx gd) (e : proxy r o g = some (p, g'))
    (hr : r < g.re) (hn : HoonMap.get g.cond r = Option.none) :
    PoisSt g' Rq ctx gd ∧ CondKeep g.cond g'.cond ∧ p = g.re ∧ g'.re = g.re + 1 ∧ g'.blocks = g.blocks ∧
      (g.drop = false → vmap g'.cond p = r) := by
  obtain ⟨C', K'⟩ := condSt_proxy h.st e hr hn
  obtain ⟨hp, hre, hbl, hc⟩ := proxy_out e
  have hv : renView g'.blocks (vmap g'.cond) = renView g.blocks (vmap g.cond) := by
    rw [hbl]
    rcases hc with ⟨-, hc⟩ | ⟨-, tag, hc⟩
    · rw [hc]
    · rw [hc]
      exact renView_congr h.st.regs fun x hx => vmap_put_fresh h.st.fresh (Nat.ne_of_lt hx)
  refine ⟨⟨C', by rw [hv]; exact h.ann⟩, K', hp, hre, hbl, fun hd => ?_⟩
  rcases hc with ⟨hd', -⟩ | ⟨-, tag, hc⟩
  · rw [hd] at hd'; cases hd'
  · rw [hc, hp]; exact vmap_key (tag := tag) (by rw [HoonMap.get_put, if_pos rfl])

/-- **`+emit`** of a block below `re`, at the label `bo` that no block jumps to (nor the new one): the new
block meets its conditions on the old view with facts `Fn`, guards `Gn`, and is required `R` (at least `Fn`). -/
theorem poisSt_emit {g g' : Comp.Gen Map} {b : Blob} {o : Nat} {Fn : BrFacts} {Gn : Nat → Nat → Bool → Prop}
    {R : Option BrFacts} (h : PoisSt g Rq ctx gd) (e : (emit b : CM Map Nat) g = some (o, g')) (hd : g.drop = false)
    (hreg : BlobIn (· < g.re) b)
    (hfresh : ∀ k b', HoonMap.get g.blocks k = some b' → ∀ j bo, (j, bo) ∈ edgeOuts b'.fin → j.there ≠ g.bo)
    (hself : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ g.bo)
    (hb : PoisBlk (renView g.blocks (vmap g.cond)) ctx gd Fn Gn (renBlob (vmap g.cond) b))
    (hR : ∀ F, R = some F → FactLe Fn F) :
    o = g.bo ∧ PoisSt g' (upd Rq g.bo R) (upd ctx g.bo Fn) (upd gd g.bo Gn) := by
  rw [emit_apply] at e; cases e
  have hbl : (g.emitted b).blocks = HoonMap.put g.blocks g.bo b := by simp [Gen.emitted, hd]
  have hc : (g.emitted b).cond = g.cond := rfl
  have hre : (g.emitted b).re = g.re := rfl
  refine ⟨rfl, ⟨h.st.step hc (Nat.le_of_eq hre.symm) fun k b' hk => ?_, ?_⟩⟩
  · rw [hbl, HoonMap.get_put] at hk; rw [hre]
    split at hk
    · cases hk; exact hreg
    · exact h.st.regs k b' hk
  rw [hbl, hc, renView_put]
  refine poisCtx_emit h.ann (fun k b' hk j bo hj => ?_) (fun j bo hj => ?_) hb hR
  · unfold renView at hk
    obtain ⟨b0, hk0, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨j0, bo0, hj0, rfl, -⟩ := edgeOuts_renFin hj
    exact hfresh k b0 hk0 j0 bo0 hj0
  · obtain ⟨j0, bo0, hj0, rfl, -⟩ := edgeOuts_renFin hj
    exact hself j0 bo0 hj0

/-- **`+add-ops`** of ops below `re` in front of the block `o`: the ops of the view neither read, move nor write a
register `o` guards, and write no register its facts or its guards' facts tell (`poisBlk_addOps`). -/
theorem poisSt_addOps {g g' : Comp.Gen Map} {o : Nat} {ops : List Pole} {u : Unit} (h : PoisSt g Rq ctx gd)
    (e : addOps o ops g = some (u, g')) (hreg : RegsIn (· < g.re) ops)
    (hq : ∀ q t v, gd o q t v → ∀ p ∈ ops.map (renPole (vmap g.cond)),
      aliasDst p ≠ some q ∧ movSrc p ≠ some q ∧ q ∉ poleReads (A 1) p)
    (hw : ∀ p ∈ ops.map (renPole (vmap g.cond)), ∀ d, aliasDst p = some d →
      ctx o d = Option.none ∧ ∀ q t v, gd o q t v → t ≠ d) :
    PoisSt g' Rq ctx gd := by
  unfold addOps at e
  split at e
  · cases e; exact h
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  refine ⟨h.st.step rfl (Nat.le_refl _) fun k b' hk => ?_, ?_⟩
  · simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk
      have := h.st.regs o b hb
      exact ⟨this.1, hreg.append this.2.1, this.2.2⟩
    · exact h.st.regs k b' hk
  simp only
  rw [renView_put]
  have h0 : renView g.blocks (vmap g.cond) o = some (renBlob (vmap g.cond) b) := by
    simp only [renView, hb, Option.map_some]
  have ev : renBlob (vmap g.cond) { b with body := ops ++ b.body } =
      ⟨b.par.map (vmap g.cond), ops.map (renPole (vmap g.cond)) ++ b.body.map (renPole (vmap g.cond)),
        renFin (vmap g.cond) b.fin⟩ := by simp [renBlob]
  have B := poisBlk_addOps (h.ann.blk o _ h0) hq hw
  have := poisCtx_upd_same h.ann h0 (b := renBlob (vmap g.cond) { b with body := ops ++ b.body }) (by rw [ev]; rfl)
    (fun _ _ e => e) (fun _ _ _ e => e) (by
      rw [upd_eta, upd_eta, ev]
      refine B.mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt hj hbt => ?_
      by_cases jo : j.there = o
      · rw [jo, upd_same] at hbt; cases hbt
        exact ⟨⟨renBlob (vmap g.cond) b, by rw [jo]; exact h0, rfl⟩, fun _ _ e => e, fun _ _ _ e _ => e⟩
      · rw [upd_ne _ _ jo] at hbt
        exact ⟨⟨bt, hbt, rfl⟩, fun _ _ e => e, fun _ _ _ e _ => e⟩)
  rwa [upd_eta, upd_eta] at this

/-! ## `+sect` -/

/-- **`hW` of `poisCtx_sectThread`** from the frame of the yes branch: the no branch's proxies are kept. -/
theorem hW_of_keep {cB cW c : Map (Nat × List Nat)} (h : CondKeep cW c) :
    ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get c k = some v := fun k v e => h k v (get_difM e).1

/-- **`hlt` of `sectThread_desc`**: a threaded definition is below `re`. -/
theorem CondSt.sel_lt {g : Comp.Gen Map} (h : CondSt g) {rid : Nat} {cB cW : Map (Nat × List Nat)}
    (hK : CondKeep cW g.cond) {k df : Nat} {tag : List Nat} (hs : SectSel g.cond rid cB cW k df tag) : df < g.re :=
  h.df k _ (sectSel_cond (hW_of_keep hK) hs)

/-- **`hdk` of `poisCtx_sectThread`**: a threaded definition is no key. -/
theorem CondSt.sel_nokey {g : Comp.Gen Map} (h : CondSt g) {rid : Nat} {cB cW : Map (Nat × List Nat)}
    (hK : CondKeep cW g.cond) {k df : Nat} {tag : List Nat} (hs : SectSel g.cond rid cB cW k df tag) :
    HoonMap.get g.cond df = Option.none :=
  h.dk k _ (sectSel_cond (hW_of_keep hK) hs)

/-- **`sectThread_desc` on the state**: its `hlt` from `CondSt` and the frame of the yes branch. -/
theorem sectThread_descSt {g g' : Comp.Gen Map} {rid o0e o1e : Nat} {cB cW : Map (Nat × List Nat)} {u : Unit}
    (hC : CondSt g) (hK : CondKeep cW g.cond) (h : sectThread rid o0e o1e cB cW g = some (u, g'))
    (hc : ∀ b0 t0, HoonMap.get g.blocks o0e = some b0 → b0.fin = Termin.hop t0 →
      o0e ≠ t0.there ∧ o1e ≠ t0.there ∧ o0e ≠ o1e) :
    ∃ b0 b1 bt a0 a1 jn ths, SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths :=
  sectThread_desc h (fun _ _ _ hs => hC.sel_lt hK hs) hc

section Sect
variable {g g' : Comp.Gen Map} {rid o0e o1e : Nat} {cB cW : Map (Nat × List Nat)} {b0 b1 bt : Blob}
  {a0 a1 : List (Option Nat)} {jn : Nat} {ths : List SectTh}

theorem mem_thX {b : Bool} {x : Nat} (h : some x ∈ thX b ths) : ∃ t ∈ ths, x = t.2.1 := by
  unfold thX at h
  obtain ⟨t, ht, e⟩ := List.mem_map.mp h
  split at e
  · cases e; exact ⟨t, ht, rfl⟩
  · cases e

/-- **The frame of `+sect`**: it re-points only proxies made since `condBefore`, so `cond` keeps every entry
older than that. -/
theorem condKeep_sect (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths) {c0 : Map (Nat × List Nat)}
    (h0 : CondKeep c0 cB) (h1 : CondKeep cB cW) (h2 : CondKeep cW g.cond) : CondKeep c0 g'.cond := fun k v e => by
  rcases d.cond k with e' | ⟨tag, t, -, hs, -⟩
  · rw [e']; exact h2 k v (h1 k v (h0 k v e))
  · exfalso
    rcases hs.1 with e2 | e2
    · have a := (get_difM e2).2; rw [h1 k v (h0 k v e)] at a; cases a
    · have a := (get_difM e2).2; rw [h0 k v e] at a; cases a

/-- **The state facts after `+sect`**: the keys are the same, the new definitions are the fresh parameters (no
key), the new arguments the old definitions (below `re`). -/
theorem condSt_sect (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths) (hC : CondSt g)
    (hK : CondKeep cW g.cond) : CondSt g' := by
  have hW := hW_of_keep (cB := cB) hK
  have hle := d.le
  -- a register `g'.cond` holds as a key or a definition is a key of `g.cond` or fresh
  have noKey : ∀ x, g.re ≤ x → HoonMap.get g'.cond x = Option.none := fun x hx => by
    rcases d.cond x with e | ⟨tag, t, -, hs, -⟩
    · rw [e]; cases e' : HoonMap.get g.cond x with
      | none => rfl
      | some w => exact absurd (hC.key x w e') (Nat.not_lt.mpr hx)
    · exact absurd (hC.key x _ (sectSel_cond hW hs)) (Nat.not_lt.mpr hx)
  have hend : ∀ (b : Blob) (a : List (Option Nat)) (y : Bool), HoonMap.get g.blocks (if y then o0e else o1e) = some b →
      b.fin = Termin.hop ⟨a, jn⟩ → BlobIn (· < g'.re) { b with fin := Termin.hop ⟨thX y ths ++ a, jn⟩ } :=
    fun b a y hb hf => by
      have B := (hC.regs _ b hb).mono fun _ hx => Nat.lt_of_lt_of_le hx hle
      refine ⟨B.1, B.2.1, fun x hx => ?_⟩
      have hB2 := B.2.2; rw [hf] at hB2
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := mem_thX hx
        exact Nat.lt_of_lt_of_le (d.rng t ht).1 hle
      · exact hB2 x hx
  refine ⟨fun k v e => ?_, fun k v e => ?_, fun k v e => ?_, fun k b hk => ?_⟩
  · rcases d.cond k with e' | ⟨tag, t, -, hs, -⟩
    · rw [e'] at e; exact Nat.lt_of_lt_of_le (hC.key k v e) hle
    · exact Nat.lt_of_lt_of_le (hC.key k _ (sectSel_cond hW hs)) hle
  · rcases d.cond k with e' | ⟨tag, t, ht, -, e'⟩
    · rw [e'] at e; exact Nat.lt_of_lt_of_le (hC.df k v e) hle
    · rw [e'] at e; cases e; exact (d.rng t ht).2.2
  · rcases d.cond k with e' | ⟨tag, t, ht, -, e'⟩
    · rw [e'] at e
      rcases d.cond v.1 with e2 | ⟨tag2, t2, -, hs2, -⟩
      · rw [e2]; exact hC.dk k v e
      · have := hC.dk k v e; rw [sectSel_cond hW hs2] at this; cases this
    · rw [e'] at e; cases e; exact noKey _ (d.rng t ht).2.1
  · rw [d.blocks k] at hk
    split at hk
    · cases hk; exact hend b1 a1 false d.hb1 d.hf1
    split at hk
    · cases hk; exact hend b0 a0 true d.hb0 d.hf0
    split at hk
    · cases hk
      have B := (hC.regs _ bt d.hbt).mono fun _ hx => Nat.lt_of_lt_of_le hx hle
      refine ⟨fun x hx => ?_, B.2.1, B.2.2⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        exact (d.rng t ht).2.2
      · exact B.1 x hx
    · exact (hC.regs k b hk).mono fun _ hx => Nat.lt_of_lt_of_le hx hle

/-- **The invariant after `+sect`**: the state facts (`condSt_sect`) with the annotation `poisCtx_sectThread`
gives (its `hW`, `hck`, `hdk` are `hW_of_keep hK`, `hC.key`, `hC.sel_nokey hK`). -/
theorem PoisSt.sect (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths) (hC : CondSt g)
    (hK : CondKeep cW g.cond) {Rq' : Nat → Option BrFacts} {ctx' : Nat → BrFacts}
    {gd' : Nat → Nat → Nat → Bool → Prop} (hP : PoisCtx (renView g'.blocks (vmap g'.cond)) Rq' ctx' gd') :
    PoisSt g' Rq' ctx' gd' :=
  ⟨condSt_sect d hC hK, hP⟩

end Sect

/-! ## The top `+kerf` -/

/-- **A step that only grows `re`** (`+sure-require-look`, `+kern-need`). -/
theorem PoisSt.reTo {g : Comp.Gen Map} {n : Nat} (h : PoisSt g Rq ctx gd) (hn : g.re ≤ n) :
    PoisSt { g with re := n } Rq ctx gd :=
  ⟨h.st.step rfl hn fun k b hb => (h.st.regs k b hb).mono fun _ hx => Nat.lt_of_lt_of_le hx hn, h.ann⟩

theorem addOps_out {g g' : Comp.Gen Map} {o : Nat} {ops : List Pole} {u : Unit} (e : addOps o ops g = some (u, g')) :
    g'.re = g.re ∧ g'.cond = g.cond := by
  unfold addOps at e
  split at e
  · cases e; exact ⟨rfl, rfl⟩
  · obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e; cases e; exact ⟨rfl, rfl⟩

section Kerf
variable {S : Type} [HoonSet S]

/-- **One entry of `+kern`'s walk** (`r` the register `+kern` took, `o` the block of `+kerf`): the invariant, `r`
below `re` and no key, at an entry with no facts and no guards whose need's registers are below `re`. -/
theorem poisSt_kernGate {o r oL : Nat} {sur : Sure S} {g g' : Comp.Gen Map} {R0 : Nat}
    (h : PoisSt g Rq ctx gd) (hr : r < g.re) (hrn : HoonMap.get g.cond r = Option.none)
    (hN : ∀ x, NMem sur.ned x → x < R0) (hR0 : R0 ≤ g.re)
    (hc : ∀ t, ctx oL t = Option.none) (hg : ∀ q t v, ¬ gd oL q t v)
    (e : (do
      let ned ← sureRequireLook sur
      if ned = Need.none then pure () else do
      let src ← (if oL = o then pure r else proxy r oL : CM Map Nat)
      if Lazy.noSoft oL then fun _ => Option.none else do
      let ops ← kernNeed src ned
      addOps oL ops : CM Map Unit) g = some ((), g')) :
    PoisSt g' Rq ctx gd ∧ r < g'.re ∧ HoonMap.get g'.cond r = Option.none ∧ g.re ≤ g'.re := by
  obtain ⟨ned, a1, e1, e⟩ := bind_some e
  have S1 := sureRequireLook_spec e1
  obtain ⟨k1, rfl⟩ := S1.gen
  have le1 : g.re ≤ k1 := S1.le
  have P1 := h.reTo le1
  split at e
  · cases e; exact ⟨P1, Nat.lt_of_lt_of_le hr le1, hrn, le1⟩
  obtain ⟨src, a2, e2, e⟩ := bind_some e
  -- after the source: the invariant, `r` kept, the source below `re`
  have A2 : PoisSt a2 Rq ctx gd ∧ r < a2.re ∧ HoonMap.get a2.cond r = Option.none ∧ k1 ≤ a2.re ∧ src < a2.re := by
    split at e2
    · cases e2; exact ⟨P1, Nat.lt_of_lt_of_le hr le1, hrn, Nat.le_refl _, Nat.lt_of_lt_of_le hr le1⟩
    · have hr1 : r < k1 := Nat.lt_of_lt_of_le hr le1
      obtain ⟨P2, -, hp, hre, -, -⟩ := poisSt_proxy P1 e2 hr1 hrn
      obtain ⟨-, -, -, hc2⟩ := proxy_out e2
      refine ⟨P2, by rw [hre]; exact Nat.lt_succ_of_lt hr1, ?_, by rw [hre]; exact Nat.le_succ _,
        by rw [hp, hre]; exact Nat.lt_succ_self _⟩
      rcases hc2 with ⟨-, hc2⟩ | ⟨-, tag, hc2⟩
      · rw [hc2]; exact hrn
      · rw [hc2, HoonMap.get_put, if_neg (Nat.ne_of_lt hr1)]; exact hrn
  obtain ⟨P2, hr2, hrn2, le2, hs2⟩ := A2
  simp only [Lazy.noSoft, Bool.false_eq_true, if_false] at e
  obtain ⟨ops, a3, e3, e⟩ := bind_some e
  obtain ⟨A, eA, K3⟩ := kernLoop_spec _ _ _ _ _ _ e3
  obtain ⟨k3, rfl⟩ := K3.gen
  have le3 : a2.re ≤ k3 := K3.le
  have P3 := P2.reTo le3
  have hreg : RegsIn (· < k3) ops :=
    kernLoop_lt (· < k3) ned src [] a2 _ ops e3 (Nat.lt_of_lt_of_le hs2 le3)
      (fun x hx => by
        rcases S1.mem x hx with hx | ⟨-, hx⟩
        · exact Nat.lt_of_lt_of_le (hN x hx) (Nat.le_trans hR0 (Nat.le_trans le1 (Nat.le_trans le2 le3)))
        · exact Nat.lt_of_lt_of_le hx (Nat.le_trans le2 le3))
      (fun x _ hx => hx) (RegsIn.nil _)
  have P4 := poisSt_addOps P3 e hreg (fun q t v hq => absurd hq (hg q t v)) fun p _ d _ => ⟨hc d, fun q t v hq => absurd hq (hg q t v)⟩
  obtain ⟨er, ec⟩ := addOps_out e
  refine ⟨P4, ?_, ?_, ?_⟩
  · rw [er]; exact Nat.lt_of_lt_of_le hr2 le3
  · rw [ec]; exact hrn2
  · rw [er]; exact Nat.le_trans le1 (Nat.le_trans le2 le3)

/-- **The top `+kerf`** on the invariant: the hop block at the fresh label `bo` (no facts, no guards, required no
facts) to the result's entry `th` (no arguments, no parameters, no facts), then `+kern`'s walk, whose entries (the
lazy blocks of the result) have no facts and no guards and need registers below `re`. -/
theorem poisSt_kerf {nex : NextL S} {g1 g2 : Comp.Gen Map} {o sub : Nat} (h : PoisSt g1 Rq ctx gd)
    (e : kerf nex g1 = some ((o, sub), g2)) (hd : g1.drop = false)
    (hfresh : ∀ k b, HoonMap.get g1.blocks k = some b → ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ g1.bo)
    (hth : nex.th.there ≠ g1.bo) (hargs : nex.th.args = [])
    (hpar : ∀ bt, HoonMap.get g1.blocks nex.th.there = some bt → bt.par = [])
    (hcth : ∀ t, ctx nex.th.there t = Option.none)
    (hN : ∀ e ∈ (g1.bo, nex.laz) :: entries nex.laz, ∀ x, NMem e.2.sure.ned x → x < g1.re)
    (hE : ∀ e ∈ entries nex.laz, (∀ t, ctx e.1 t = Option.none) ∧ ∀ q t v, ¬ gd e.1 q t v) :
    o = g1.bo ∧ PoisSt g2 (upd Rq g1.bo (some noF)) (upd ctx g1.bo noF) (upd gd g1.bo noG) := by
  unfold kerf at e
  obtain ⟨o', ga, ea, e⟩ := bind_some e
  obtain ⟨r, gb, eb, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  have eth : nex.th = Comp.jmp0 nex.th.there := by
    cases ht : nex.th with
    | mk args there => rw [ht] at hargs; simp only at hargs; subst hargs; rfl
  have hb : PoisBlk (renView g1.blocks (vmap g1.cond)) ctx gd noF noG
      (renBlob (vmap g1.cond) ⟨[], [], Termin.hop nex.th⟩) := by
    rw [eth]
    refine poisBlk_hop0 (par := []) (fun bt hbt => ?_)
      (fun t v hv => by have hv' : ctx nex.th.there t = some v := hv; rw [hcth] at hv'; cases hv')
      fun _ _ _ hq => False.elim hq
    unfold renView at hbt
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hbt
    simp only [renBlob, hpar b0 hb0, List.map_nil]
  obtain ⟨rfl, Pa⟩ := poisSt_emit (R := some noF) h ea hd
    ⟨fun _ hx => absurd hx List.not_mem_nil, RegsIn.nil _, by rw [eth]; exact jmpIn_jmp0 _ _⟩ hfresh
    (fun j bo hj => by
      simp only [edgeOuts, getJmps, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hj
      rw [hj.1]; exact hth) hb (fun F eF => by cases eF; exact fun _ _ e => e)
  refine ⟨rfl, ?_⟩
  have hga : ga = g1.emitted ⟨[], [], Termin.hop nex.th⟩ := by rw [emit_apply] at ea; cases ea; rfl
  unfold kern at eb
  obtain ⟨r0, gc, ec, eb⟩ := bind_some eb
  obtain ⟨Pc, rfl, hrc, hbc, hcc⟩ := poisSt_re Pa ec
  obtain ⟨g', gg, eg, eb⟩ := bind_some eb
  cases eg
  have hdc : gc.drop = false := by
    have : gc.drop = ga.drop := by rw [re_apply] at ec; cases ec; rfl
    rw [this, hga]; exact hd
  rw [hdc] at eb
  simp only [Bool.false_eq_true, if_false] at eb
  obtain ⟨u, gw, ew, eb⟩ := bind_some eb
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at eb
  obtain ⟨-, rfl⟩ := eb
  have hre_a : ga.re = g1.re := by rw [hga]; rfl
  have hcond_a : ga.cond = g1.cond := by rw [hga]; rfl
  refine (walkLazy_inv (W := fun g => PoisSt g (upd Rq g1.bo (some noF)) (upd ctx g1.bo noF) (upd gd g1.bo noG) ∧
      ga.re < g.re ∧ HoonMap.get g.cond ga.re = Option.none ∧ ga.re + 1 ≤ g.re)
    (fun e he a b W ef => ?_) ⟨Pc, by rw [hrc]; exact Nat.lt_succ_self _,
      by rw [hcc, hcond_a, hre_a]; exact h.st.fresh, Nat.le_of_eq hrc.symm⟩ ew).1
  obtain ⟨Pw, hrw, hrnw, lew⟩ := W
  have hNe : ∀ x, NMem e.2.sure.ned x → x < g1.re := by
    rcases List.mem_cons.mp he with he | he
    · subst he; exact hN _ List.mem_cons_self
    · exact hN e (List.mem_cons_of_mem _ he)
  have hEe : (∀ t, upd ctx g1.bo noF e.1 t = Option.none) ∧ ∀ q t v, ¬ upd gd g1.bo noG e.1 q t v := by
    by_cases eo : e.1 = g1.bo
    · rw [eo, upd_same, upd_same]; exact ⟨fun _ => rfl, fun _ _ _ hq => hq⟩
    · rw [upd_ne _ _ eo, upd_ne _ _ eo]
      rcases List.mem_cons.mp he with he | he
      · subst he; exact absurd rfl eo
      · exact hE e he
  obtain ⟨P', hr', hrn', le'⟩ := poisSt_kernGate (o := g1.bo) Pw hrw hrnw hNe
    (by rw [← hre_a]; exact Nat.le_trans (Nat.le_succ _) lew) hEe.1 hEe.2 ef
  exact ⟨P', hr', hrn', Nat.le_trans lew le'⟩

/-- **`PoisCtxKerf`'s annotation** from the invariant after `poisSt_kerf` (its view is `vmap`'s, the requirement `rqAt o
noF` is weaker). -/
theorem PoisSt.kerfAnn {g : Comp.Gen Map} {o : Nat} (h : PoisSt g (upd Rq o (some noF)) ctx gd) :
    PoisCtx (renView g.blocks (fun r => if hasProxies g.cond then unproxy g.cond r else r)) (rqAt o noF) ctx gd :=
  h.ann.rq_mono fun k F e => by
    unfold rqAt at e
    split at e
    · rename_i ek; cases e; subst ek; exact ⟨noF, upd_same _ _ _, fun _ _ e => e⟩
    · cases e

end Kerf

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.CondSt
open Formalization SkaModel Glue in
#check @Glue.CondKeep
open Formalization SkaModel Glue in
#check @Glue.CondKeep.refl
open Formalization SkaModel Glue in
#check @Glue.CondKeep.trans
open Formalization SkaModel Glue in
#check @Glue.condSt_gen0
open Formalization SkaModel Glue in
#check @Glue.condSt_of_IL
open Formalization SkaModel Glue in
#check @Glue.CondSt.step
open Formalization SkaModel Glue in
#check @Glue.CondSt.fresh
open Formalization SkaModel Glue in
#check @Glue.proxy_out
open Formalization SkaModel Glue in
#check @Glue.vmap_put_fresh
open Formalization SkaModel Glue in
#check @Glue.renView_congr
open Formalization SkaModel Glue in
#check @Glue.condSt_proxy
open Formalization SkaModel Glue in
#check @Glue.PoisSt
open Formalization SkaModel Glue in
#check @Glue.upd_eta
open Formalization SkaModel Glue in
#check @Glue.poisSt_gen0
open Formalization SkaModel Glue in
#check @Glue.poisSt_re
open Formalization SkaModel Glue in
#check @Glue.poisSt_proxy
open Formalization SkaModel Glue in
#check @Glue.poisSt_emit
open Formalization SkaModel Glue in
#check @Glue.poisSt_addOps
open Formalization SkaModel Glue in
#check @Glue.hW_of_keep
open Formalization SkaModel Glue in
#check @Glue.CondSt.sel_lt
open Formalization SkaModel Glue in
#check @Glue.CondSt.sel_nokey
open Formalization SkaModel Glue in
#check @Glue.sectThread_descSt
open Formalization SkaModel Glue in
#check @Glue.mem_thX
open Formalization SkaModel Glue in
#check @Glue.condKeep_sect
open Formalization SkaModel Glue in
#check @Glue.condSt_sect
open Formalization SkaModel Glue in
#check @Glue.PoisSt.sect
open Formalization SkaModel Glue in
#check @Glue.PoisSt.reTo
open Formalization SkaModel Glue in
#check @Glue.addOps_out
open Formalization SkaModel Glue in
#check @Glue.poisSt_kernGate
open Formalization SkaModel Glue in
#check @Glue.poisSt_kerf
open Formalization SkaModel Glue in
#check @Glue.PoisSt.kerfAnn
open Formalization SkaModel Glue in
#print axioms Glue.poisSt_kerf
open Formalization SkaModel Glue in
#print axioms Glue.condSt_sect
open Formalization SkaModel Glue in
#print axioms Glue.poisSt_proxy
open Formalization SkaModel Glue in
#print axioms Glue.poisSt_addOps
