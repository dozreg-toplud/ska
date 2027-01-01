import proofs.Total.InstanceX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile of the instance keeps `CacheOK` of the cache of the driver

The two static premises of the walk (`SoftRet`, `MemberQ`: `done_stat`, `DrvFinal.lean`) are supplied from
`Drv.CacheOK` of the cache a compile is run on, so the clause must be in the BASE invariant of the instance
(`InvX.cok`, `InstanceXRet.lean`).  Here: the lemmas that keep it, moved down from `StartCache.lean` (`cacheOf`,
`cacheOK_prune`, `demandRun_cacheOK`, `writeBack_p`, `unaryArmX_sure`), and the whole clause across `+compile-unary`
of the instance (`unaryArmX_cok`).  `+compile-scc`: `sccArmX_cok` (`SccArm.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The cache read off the state**: `nary.cache`, `sure.cache` and `rets.cache` as association lists. -/
def cacheOf (c : PokeM.Cache M TM (CRX M)) : Drv.Cache :=
  ⟨Treap.tap c.nary, Treap.tap c.rest.sure, Treap.tap c.rest.rets⟩

/-- The cache the arms hand to the driver (`cacheX`, `InstanceX.lean`) has `nary.cache` and `sure.cache` of the
cache read off the state. -/
theorem cacheX_naryOf (fS : SccFuel M) (L : LongB M) (j : JX M R) (scc : M Bell Unit)
    (c : PokeM.Cache M TM (CRX M)) : (cacheX fS L j scc c).nary = (cacheOf c).nary := rfl

theorem cacheX_sureOf (fS : SccFuel M) (L : LongB M) (j : JX M R) (scc : M Bell Unit)
    (c : PokeM.Cache M TM (CRX M)) : (cacheX fS L j scc c).sure = (cacheOf c).sure := rfl

/-- `CacheOK` reads `nary.cache` and `sure.cache` only: the cache the arms hand to the driver (`cacheX`: the cache
of the state with the table of shapes `retsX`) has it when the cache of the state has. -/
theorem cacheX_cok {fS : SccFuel M} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} (h : Drv.CacheOK (cacheOf c)) : Drv.CacheOK (cacheX fS L j scc c) :=
  ⟨h.nary, h.sure⟩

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
  obtain ⟨rt, w, rs, -, hw, -, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw
  exact writeBack_p hs (demandRun_cacheOK (cacheX_cok hc) hw).sure


theorem tbl_mem_some {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), (k, v) ∈ l → ∃ v', Drv.get l k = some v'
  | [], _, _, h => by cases h
  | (a, w) :: l, k, v, h => by
    show ∃ v', (if a = k then some w else Drv.get l k) = some v'
    by_cases e : a = k
    · exact ⟨w, by rw [ite_eq_left e]⟩
    · rw [ite_eq_right e]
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
  obtain ⟨rt, w, rs, -, hw, -, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw
  have hd := demandRun_cacheOK (cacheX_cok hc) hw
  refine ⟨fun k s hk => ?_, fun k nd hk => ?_⟩
  · exact writeBack_p (P := fun b (s : Straight TM) => ordNoLax s.need = true ∧ b.less ≠ Sock.void)
      (fun k s hg => hc.nary k s (tap_get hg)) hd.nary k s ((Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk))
  · exact writeBack_p (P := fun _ (nd : NeedOrd) => ordNoLax nd = true)
      (fun k s hg => hc.sure k s (tap_get hg)) hd.sure k nd ((Treap.mem_tap _ k nd).mp (tbl_get_mem _ k nd hk))

/-- An entry of a map is an entry of its list, and the other way. -/
theorem tap_get_eq {α : Type} (m : M Bell α) (k : Bell) : Drv.get (Treap.tap m) k = Treap.get m k := by
  cases hg : Treap.get m k with
  | some v => exact tap_get hg
  | none =>
    cases h2 : Drv.get (Treap.tap m) k with
    | none => rfl
    | some v =>
      have h3 := (Treap.mem_tap _ k v).mp (tbl_get_mem _ k v h2)
      rw [hg] at h3
      cases h3

/-- **The write-back of a table that has every entry of the map**: the list of the map behind it reads as the
table.  (`rets.cache` behind `+rets-scc`: the table `+rets-scc` leaves has every entry it started from.) -/
theorem writeBack_ext_get {α : Type} {l : Drv.Tbl α} {m : M Bell α}
    (he : ∀ b v, Drv.get (Treap.tap m) b = some v → Drv.get l b = some v) (b : Bell) :
    Drv.get (Treap.tap (writeBack l m)) b = Drv.get l b := by
  rw [tap_get_eq]
  unfold writeBack
  rw [get_foldr_put]
  cases hl : Drv.get l b with
  | some v => rfl
  | none =>
    cases hm : Treap.get m b with
    | none => rfl
    | some v =>
      have h3 := he b v (tap_get hm)
      rw [hl] at h3
      cases h3

/-- `CacheOK` of the empty cache of the state, with any table of shapes. -/
theorem cacheOK_emptyX {rt : RTbl} : Drv.CacheOK (⟨Treap.tap (Treap.empty : M Bell (Straight TM)),
    Treap.tap (Treap.empty : M Bell NeedOrd), rt⟩ : Drv.Cache) where
  nary := fun k s hk => by
    have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    simp [Treap.get_empty] at h1
  sure := fun k s hk => by
    have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    simp [Treap.get_empty] at h1

end Formalization.SkaModel.Total
