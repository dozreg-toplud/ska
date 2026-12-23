import lemmas.Total.InstanceX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile of the instance keeps `CacheOK` of the cache of the driver (track TOT, run twenty-six)

The two static premises of the walk (`SoftRet`, `MemberQ`: `done_stat`, `DrvFinal.lean`) are supplied from the
finish track's `Drv.CacheOK` of the cache a compile is run on, so the clause must be in the BASE invariant of the
instance (`InvX.cok`, `InstanceXRet.lean`).  Here: the lemmas that keep it, moved down from `StartCache.lean`
(`cacheOf`, `cacheOK_prune`, `demandRun_cacheOK`, `writeBack_p`, `unaryArmX_sure`), and the whole clause across
`+compile-unary` of the instance (`unaryArmX_cok`).  `+compile-scc`: `sccArmX_cok` (`SccArm.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The cache of the driver, read off the state**: `nary.cache` and `sure.cache` as association lists (what
`unaryArmX` and `sccArmX` hand to the driver). -/
def cacheOf (c : PokeM.Cache M TM (CRX M)) : Drv.Cache := ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩

/-! ## The driver, the cut and the write-back -/

/-- The cut `pruneC` keeps `CacheOK`. -/
theorem cacheOK_prune {c0 c : Drv.Cache} (keep : List Bell) (h : Drv.CacheOK c) :
    Drv.CacheOK (pruneC c0 c keep) where
  nary := fun b s hb => by
    unfold pruneC at hb
    rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))] at hb
    split at hb
    · exact h.nary b s hb
    · cases hb
  sure := fun b s hb => by
    unfold pruneC at hb
    rw [get_filter_key (fun b => (Drv.get c0.sure b).isSome || decide (b ∈ keep))] at hb
    split at hb
    · exact h.sure b s hb
    · cases hb

/-- **`+compile-unary` with the cut keeps `CacheOK`.** -/
theorem demandRun_cacheOK {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell}
    {func : Bell} {c : Drv.Cache} {u : Straight TM × Drv.Cache × List Drv.Ev} (hc : Drv.CacheOK c)
    (h : demandRun T n pl cands scc order func c = some u) : Drv.CacheOK u.2.1 := by
  unfold demandRun at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.mp h
  have h3 := compileAllD_fst T n pl c []
  rw [hq] at h3
  have hall : Drv.compileAll T n pl c [] = some q.1 := h3.symm
  obtain ⟨hc1, hl1⟩ := Drv.compileAll_ok pl c [] q.1.1 q.1.2 hc (fun _ h => by cases h) hall
  obtain ⟨hc2, -⟩ := Drv.compileUnary_ok hc1 hl1 hu0
  exact cacheOK_prune _ hc2

/-- The write-back of a table into a map, entry by entry. -/
theorem writeBack_p {α : Type} {P : Bell → α → Prop} {m : M Bell α} {l : Drv.Tbl α}
    (hm : ∀ k s, Treap.get m k = some s → P k s) (hl : ∀ k s, Drv.get l k = some s → P k s) :
    ∀ k s, Treap.get (writeBack l m) k = some s → P k s := by
  intro k s hk
  unfold writeBack at hk
  rw [get_foldr_put] at hk
  cases hg : Drv.get l k with
  | some v =>
    rw [hg] at hk
    cases hk
    exact hl k _ hg
  | none =>
    rw [hg] at hk
    exact hm k s hk

/-- **`+compile-unary` of the instance keeps "no `%lax` in `sure.cache`"**, from a cache with `CacheOK`. -/
theorem unaryArmX_sure {fS : SccFuel M} {fU : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {func : Bell} {c : PokeM.Cache M TM (CRX M)} {h : H} (hc : Drv.CacheOK (cacheOf c))
    (hs : ∀ b nd, Treap.get c.rest.sure b = some nd → ordNoLax nd = true)
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX fS fU func scc L j h c = some u) :
    ∀ b nd, Treap.get u.2.rest.sure b = some nd → ordNoLax nd = true := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw
  exact writeBack_p hs (demandRun_cacheOK hc hw).sure


theorem tbl_mem_some {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), (k, v) ∈ l → ∃ v', Drv.get l k = some v'
  | [], _, _, h => by cases h
  | (a, w) :: l, k, v, h => by
    show ∃ v', (if a = k then some w else Drv.get l k) = some v'
    by_cases e : a = k
    · exact ⟨w, by rw [if_pos e]⟩
    · rw [if_neg e]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl e
      · exact tbl_mem_some l k v h

/-- An entry of a map is an entry of its list. -/
theorem tap_get {α : Type} {m : M Bell α} {k : Bell} {v : α} (h : Treap.get m k = some v) :
    Drv.get (Treap.tap m) k = some v := by
  obtain ⟨v', hv'⟩ := tbl_mem_some _ k v ((Treap.mem_tap _ k v).mpr h)
  have h2 := (Treap.mem_tap _ k v').mp (tbl_get_mem _ k v' hv')
  rw [h] at h2
  cases h2
  exact hv'

/-- **`+compile-unary` of the instance keeps `CacheOK` of the cache of the driver.** -/
theorem unaryArmX_cok {fS : SccFuel M} {fU : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {func : Bell} {c : PokeM.Cache M TM (CRX M)} {h : H} (hc : Drv.CacheOK (cacheOf c))
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX fS fU func scc L j h c = some u) : Drv.CacheOK (cacheOf u.2) := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw
  have hd := demandRun_cacheOK hc hw
  refine ⟨fun k s hk => ?_, fun k nd hk => ?_⟩
  · exact writeBack_p (P := fun b (s : Straight TM) => ordNoLax s.need = true ∧ b.less ≠ Sock.void)
      (fun k s hg => hc.nary k s (tap_get hg)) hd.nary k s ((Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk))
  · exact writeBack_p (P := fun _ (nd : NeedOrd) => ordNoLax nd = true)
      (fun k s hg => hc.sure k s (tap_get hg)) hd.sure k nd ((Treap.mem_tap _ k nd).mp (tbl_get_mem _ k nd hk))

/-- `CacheOK` of the empty cache of the state. -/
theorem cacheOK_emptyX : Drv.CacheOK (⟨Treap.tap (Treap.empty : M Bell (Straight TM)),
    Treap.tap (Treap.empty : M Bell NeedOrd)⟩ : Drv.Cache) where
  nary := fun k s hk => by
    have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    simp [Treap.get_empty] at h1
  sure := fun k s hk => by
    have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    simp [Treap.get_empty] at h1

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.unaryArmX_cok
