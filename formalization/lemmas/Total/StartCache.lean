import lemmas.Fin.FinShapeStart
import lemmas.Total.DireRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cache at the start of a poke: `CacheOK` (track TOT, run twenty-one, task 3)

FIN's `naryOK_of_run_start` (`lemmas/Fin/FinShapeStart.lean`) takes four premises on the cache `c0` that a run of
the driver starts from.  At the instance of the totality track `c0` is `cacheOf st.cache`, the two tables of the
state as association lists.  This file discharges the first, `hc0 : CacheOK c0`, at every state of the full
model-level reach.

* **`InvXS`**: `InvXD`, and no entry of `sure.cache` holds a `%lax`;
* **`cacheOK_of`**: under it `Drv.CacheOK (cacheOf st.cache)`: no need of `nary.cache` holds a `%lax` (a strictly
  normal need holds none), a bell of `nary.cache` has a sock (it has code), and the clause on `sure.cache`;
* **`stepKeepsS`**, **`direKeepsS`**, **`fullKeepsS`**, **`fastKeepsS`**: the compile step and the three pokes keep
  `InvXS`: the run of the driver by FIN's `compileAll_ok`, `compileUnary_ok`, the cut `pruneC` and the write-back
  by their definitions;
* **`reachI_invS`**, **`startCacheOK`**: every state of the full model-level reach has it.

Premises of the instance theorems: those of `haltsI` (`env.registerFast = registerFastN`, (SOFT-RET), `WalkPre`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The cache of the driver, read off the state**: `nary.cache` and `sure.cache` as association lists (what
`unaryArmX` and `sccArmX` hand to the driver). -/
def cacheOf (c : PokeM.Cache M TM (CRX M)) : Drv.Cache := ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩

/-- A strictly normal need holds no `%lax`. -/
theorem ordNoLax_of_snorm : ∀ n : NeedOrd, SNormO n → ordNoLax n = true
  | NeedOrd.pair p q, h => by
    simp only [ordNoLax, Bool.and_eq_true]
    exact ⟨ordNoLax_of_snorm p h.2.1, ordNoLax_of_snorm q h.2.2⟩
  | NeedOrd.both p q, h => by
    simp only [ordNoLax, Bool.and_eq_true]
    exact ⟨ordNoLax_of_snorm p h.2.1, ordNoLax_of_snorm q h.2.2⟩
  | NeedOrd.this, _ => rfl
  | NeedOrd.none, _ => rfl
  | NeedOrd.lax _ _, h => h.elim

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

/-- **`+compile-scc` with the cut keeps `CacheOK`.** -/
theorem demandScc_cacheOK {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (hc : Drv.CacheOK c)
    (h : demandScc T n pl roots c = some u) : Drv.CacheOK u.1 := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have h3 := compileAllD_fst T n pl c []
  rw [hq] at h3
  have hall : Drv.compileAll T n pl c [] = some q.1 := h3.symm
  obtain ⟨hc1, -⟩ := Drv.compileAll_ok pl c [] q.1.1 q.1.2 hc (fun _ h => by cases h) hall
  exact cacheOK_prune _ hc1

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

/-- **`+compile-scc` of the instance keeps "no `%lax` in `sure.cache`"**, from a cache with `CacheOK`. -/
theorem sccArmX_sure {fS : SccFuel M} {fC : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} {h : H} (hc : Drv.CacheOK (cacheOf c))
    (hs : ∀ b nd, Treap.get c.rest.sure b = some nd → ordNoLax nd = true)
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)} (hu : sccArmX fS fC scc L j h c = some u) :
    ∀ b nd, Treap.get u.2.rest.sure b = some nd → ordNoLax nd = true := by
  unfold sccArmX at hu
  cases hh : (tapKeys scc).head? with
  | none =>
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact hs
  | some func =>
    simp only [hh] at hu
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw
    exact writeBack_p hs (demandScc_cacheOK hc hw).sure

/-! ## The invariant -/

/-- **The invariant with `CacheOK` of the cache of the driver**: `InvXD`, and no entry of `sure.cache` holds a
`%lax`. -/
structure InvXS (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvXD lib RG st
  sure : ∀ b nd, Treap.get st.cache.rest.sure b = some nd → ordNoLax nd = true

/-- **`InvXS` holds of the empty state**, with registrations in `RG`. -/
theorem invXS_empty (lib : Lib) {RG : R → Prop} {reg : R} (hR : RG reg) (hot : H) :
    InvXS lib RG (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty⟩⟩⟩ : CSt M TM (JX M R) H (CRX M)) where
  inv := invXD_empty lib hR hot
  sure := fun b s h => by simp [Treap.get_empty] at h

/-- **FIN's `CacheOK` of the cache of the driver at a state with `InvXS`**: the premise `hc0` of
`naryOK_of_run_start`. -/
theorem cacheOK_of {lib : Lib} {RG : R → Prop} {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXS (M := M) (H := H) lib RG st) : Drv.CacheOK (cacheOf st.cache) where
  nary := fun k s hk => by
    have hg : Treap.get st.cache.nary k = some s := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    refine ⟨ordNoLax_of_snorm _ (hI.inv.inv.inv.nary k s hk), ?_⟩
    obtain ⟨e, he⟩ := hI.inv.naryK k s hg
    have hnb : realOf st.long.code k = some e.nomm := by
      unfold realOf
      rw [he]
      rfl
    exact hI.inv.inv.inv.scan.invB.bellNV k e.nomm hnb
  sure := fun k nd hk => hI.sure k nd ((Treap.mem_tap _ k nd).mp (tbl_get_mem _ k nd hk))

/-! ## The compile step and the pokes -/

/-- **The compile step of a poke keeps `InvXS` when it returns.** -/
theorem stepKeepsS {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXS (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    InvXS lib RG p.2 := by
  refine ⟨stepKeepsD hA hsoft ho opt hI.inv h, ?_⟩
  have hc0 := cacheOK_of hI
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show ∀ b' nd, Treap.get p0.2.rest.sure b' = some nd → ordNoLax nd = true
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hI.sure
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      exact unaryArmX_sure (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hc0 hI.sure hu
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hI.sure
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      exact sccArmX_sure (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hc0 hI.sure hu

/-- **A `%dire` poke keeps `InvXS` when it returns.** -/
theorem direKeepsS {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXS (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvXS lib RG st' := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepKeepsS hA hsoft ho opt hI hp1

/-- **A `%full` poke keeps `InvXS` when it returns.** -/
theorem fullKeepsS (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hfast : FastOK env RG) (hX : RegsOK RG X) (hsoft : SoftRetX M R lib sccFuelX)
    (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXS (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hA : StepArms (armsXC A0 env jet fold frozen X)) : InvXS lib RG st' := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hI1 : InvXS lib RG ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    ⟨scanKeepsD A0 hfast hX hI.inv hk, hI.sure⟩
  split at hp
  · cases hp
    exact hI1
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepKeepsS hA hsoft ho opt hI1 hp1

/-- **A `%fast` poke keeps `InvXS lib RGN` when it returns**: the cache is kept or dropped. -/
theorem fastKeepsS (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXS (M := M) (H := H) lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXS lib RGN st' := by
  have h0 := fastKeepsD Ar hA opt hI.inv hp
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  refine ⟨h0, fun b s hb => ?_⟩
  have hb' : Treap.get q.2.rest.sure b = some s := hb
  rcases hc with e | e
  · rw [e] at hb'
    exact hI.sure b s hb'
  · rw [e] at hb'
    simp [dropCache, Treap.get_empty] at hb'

/-! ## The instance, and the full model-level reach -/

/-- **The two pokes that the interpreter issues keep `InvXS lib RGN`** on the instance. -/
theorem pokeKeepsSI (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvXS (M := M) (H := H) lib RGN) where
  dire := fun _ _ _ _ _ hI hp =>
    direKeepsS (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) opt hI hp
  full := fun _ _ _ _ _ hI hp =>
    fullKeepsS _ (fastOK_N hrf) regsOK_N hsoft (optInvX_of_walkPre hW hsoft) opt hI hp
      (stepArms_I A0 env fold frozen)

/-- **Every state of the full model-level reach has `InvXS lib RGN`.** -/
theorem reachI_invS (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) : InvXS lib RGN st :=
  reachI_keeps lib (pokeKeepsSI A0 hrf hsoft hW _)
    (fun _ _ _ _ _ hI hp => fastKeepsS (armsI A0 env fold frozen) rfl _ hI hp)
    (invXS_empty lib (rgN_empty (A 0)) hot) h

/-- **The premise `hc0` of FIN's `naryOK_of_run_start` at the instance**: the cache that a poke hands to the
driver has `CacheOK`, at every state of the full model-level reach. -/
theorem startCacheOK (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) :
    Drv.CacheOK (cacheOf st.cache) :=
  cacheOK_of (reachI_invS A0 hrf hsoft hW hot h)

/-- **`NaryOK` of the start cache at the instance** (the field `nary` of FIN's `ListStat`): the needs of the cache
that a poke hands to the driver are strictly normal, at every state of the full model-level reach.  It is the
clause `nary` of `InvX`. -/
theorem startNaryOK (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) :
    NaryOK (cacheOf st.cache).nary :=
  (reachI_invS A0 hrf hsoft hW hot h).inv.inv.inv.nary

end Formalization.SkaModel.Total
