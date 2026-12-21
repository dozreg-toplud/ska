import lemmas.Total.SccOfSpec
import lemmas.Ska.RegsKeep

/-!
# `FullAnswers` of the instance with nothing chosen but fuel, and its invariant (track TOT, run sixteen)

`armsX` (`InstanceX.lean`) at its fuels: `anaFuel`, `bakeFuel` (the scan), `sccFuelX` (`+scc-of`), `unaFuelX` (the
sweeps of the driver: a fuel past which the result does not move, chosen classically) is `armsXC`.

* `inlinedM_mono`, **`withInl_const`**: the model of `+inlined` at the depth "number of bells of the code table"
  (what `tabX` computes) is the one at the rank `rkOf` (what the proofs of run fourteen and fifteen use);
* **`unaryRunX_stable`**: on a state of the scan the driver returns, past a bound its result does not depend on
  the fuel, and the `nary` it leaves has strictly normal needs; (T-FLAG) is `FlagsOK` of the flags of the state,
  (T-RANK), (S-CLASS), (T-SCC-CODE) are `sccX_is` (`SccOfSpec.lean`);
* `skaPokeB_memo_rg`: the scan keeps "a memo with no callees" and `RG` of the registrations
  (`memoNoCallees_skaPoke`, `allRG` of the old layer);
* **`InvX`**, the invariant: `ScanInv` (`InvB`, a memo with no callees, registrations in `RG`), (CALLS-COVER),
  (CALLS-IN), `FlagsOK`, `SccsOK` of `sccs.cache`, `NaryOK` of `nary.cache`.  `invX_empty`: it holds of the empty
  state;
* **`fullAnswersX`**: `FullAnswers (pokeS (armsXC ..)) (InvX lib RG)`;
* **`fullKeepsX`**: a `%full` poke keeps `InvX`, every clause.

Premises: `env.he = heSock` and `FastOK env RG` (on `Env`), and (SOFT-RET) on the tables of the instance
(`SoftRetX`, the other track's debt).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## `+inlined` at a depth past the rank -/

theorem inlWalk_mono (T : Drv.Tab) (S : Bell → List Bell × List Bell) {rec rec' : Bell → Option Nomm}
    (hr : ∀ c m, rec c = some m → rec' c = some m) :
    ∀ (nm r : Nomm), inlWalk T S rec nm = some r → inlWalk T S rec' nm = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | n0 a => exact fun r h => h
  | n1 x => exact fun r h => h
  | n2 p q info ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p', hp, q', hq, h⟩ := h
    refine ⟨p', ihp p' hp, q', ihq q' hq, ?_⟩
    cases info with
    | none => exact h
    | some ck =>
      obtain ⟨c, k⟩ := ck
      dsimp only at h ⊢
      split at h
      · rename_i ht
        rw [if_pos ht]
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [hr c m hm]
        rfl
      · rename_i ht
        rw [if_neg ht]
        exact h
  | n3 p ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ih a ha, rfl⟩
  | n4 p ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ih a ha, rfl⟩
  | n5 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | n6 p q r ihp ihq ihr =>
    intro r' h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, e, ihr e he, rfl⟩
  | n7 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | n10 ax v q ihv ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihv a ha, d, ihq d hd, rfl⟩
  | n11s tag q body ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ih a ha, rfl⟩
  | n11d tag h q body ihh ihq =>
    intro r h'
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h' ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h'
    exact ⟨a, ihh a ha, d, ihq d hd, rfl⟩
  | n12 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | mean p b q body key ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩

/-- **More depth does not move `+inlined`.** -/
theorem inlinedM_mono (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    ∀ (n k : Nat) (b : Bell) (r : Nomm), inlinedM T S n b = some r → inlinedM T S (n + k) b = some r
  | 0, _, _, _, h => by cases h
  | n + 1, k, b, r, h => by
    rw [Nat.add_right_comm]
    simp only [inlinedM, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m, hm, hw⟩ := h
    exact ⟨m, hm, inlWalk_mono T S (fun c m' hc => inlinedM_mono T S n k c m' hc) m r hw⟩

theorem rkOf_le (code : M Bell (VarEntry M)) (b : Bell) : rkOf code b ≤ (Treap.tap code).length := by
  unfold rkOf
  exact List.length_filter_le _ _

/-- **The table at a constant depth past the ranks is the table at the rank.** -/
theorem withInl_const {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Noun)
    {N : Nat} (hN : (Treap.tap L.code).length ≤ N) :
    withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (fun _ => N) =
      withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code) := by
  have hi : InlOK (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) :=
    { cls := fun b k hk => sccIs_cls hs b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  have key : ∀ b, inlinedM (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (N + 1) b =
      inlinedM (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code b + 1) b := by
    intro b
    cases hc : (scanTab L fl cole).code b with
    | none => simp [inlinedM, hc]
    | some m =>
      obtain ⟨r, hr, -⟩ := inlinedM_ret (rk := rkOf L.code) (scan_a10 hI) (fun b => sccIs_self hs b)
        (downU_scan hcov hs fl cole) hi (rkOf L.code b + 1) b ⟨m, hc⟩ (Nat.lt_succ_self _)
      have hle := rkOf_le L.code b
      have e : N + 1 = (rkOf L.code b + 1) + (N - rkOf L.code b) := by omega
      rw [hr, e]
      exact inlinedM_mono _ _ _ _ _ _ hr
  unfold withInl
  congr 1
  funext b
  exact key b

/-! ## The driver on a state of the scan -/

/-- **(SOFT-RET) on the tables of the instance** (the other track's debt): the return of `+soft-done` at every
`%done` compile of a member, for the SCC of every bell with code, on a state where the invariants hold. -/
def SoftRetX (M : Type → Type → Type) [Treap M] (R : Type) (lib : Lib) (fS : SccFuel M) : Prop :=
  ∀ (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit), InvB lib L →
    CallsCover L.code → CallsIn L.code → FlagsOK L.code j.flags → SccsOK L.code sccs →
    ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX fS L j sccs scc) (sccX fS L sccs scc b)

/-- **The driver on the whole plan returns, and past a bound its results do not depend on the fuel**; the `nary`
it leaves has strictly normal needs. -/
theorem unaryRunP_parts {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX fS L j sccs scc) (sccX fS L sccs scc b))
    (c0 : Drv.Cache) (hc : NaryOK c0.nary) :
    ∃ fuel r u, NaryOK u.2.1.nary ∧ ∀ k,
      Drv.compileAll (tabX fS L j sccs scc) (fuel + k)
          (planU (tabX fS L j sccs scc) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r ∧
        Drv.compileUnary (tabX fS L j sccs scc) (fuel + k) (tapKeys scc) (ordX fS L j sccs scc func).2 func
          r.1 r.2 = some u := by
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX fS L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX j b = some pu := by
    intro b m hb
    obtain ⟨en, hen, -⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨p, hp⟩ := hfl b en hen
    exact ⟨p.1, by simp [flagX, hp]⟩
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, r, u, hn, hr⟩ := compileUnaryScan_stable hI hcov (fl := flagX j)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : tapKeys scc = sccX fS L sccs scc func := by simp [sccX, hfm]
  refine ⟨fuel, r, u, hn, fun k => ?_⟩
  have e1 := (hr k).1
  have e2 := (hr k).2
  unfold ordX tab0X
  rw [e, ef]
  exact ⟨e1, e2⟩

/-- **The driver returns, and past a bound its result does not depend on the fuel**; the `nary` it leaves has
strictly normal needs.  The run is `demandRun` (`Demand.lean`): of the plan it keeps the SCCs that were asked. -/
theorem unaryRunX_stable {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX fS L j sccs scc) (sccX fS L sccs scc b))
    (c0 : Drv.Cache) (hc : NaryOK c0.nary) :
    ∃ fuel u, NaryOK u.2.1.nary ∧ ∀ k, unaryRunX fS L j sccs scc func c0 (fuel + k) = some u := by
  obtain ⟨N0, r, u, hn, hr⟩ := unaryRunP_parts hfS hI hcov hin hfl hfunc hS hscc hsoft c0 hc
  obtain ⟨N, keep, hd⟩ := demandRun_stable
    (cands := asksU (tabX fS L j sccs scc) (ordX fS L j sccs scc) func ++
      asksOf (tabX fS L j sccs scc) (ordX fS L j sccs scc func)) hr
  exact ⟨N, _, naryOK_prune keep hn, hd⟩

/-- The fuel `n` of the sweeps is enough: the driver returns at `n`, and more fuel changes nothing. -/
def UnaryFuelX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (func : Bell) (c0 : Drv.Cache) (n : Nat) : Prop :=
  (unaryRunX fS L j sccs scc func c0 n).isSome = true ∧
    ∀ k, unaryRunX fS L j sccs scc func c0 (n + k) = unaryRunX fS L j sccs scc func c0 n

/-- **The fuel of the sweeps of the driver**: one that is enough (`UnaryFuelX`), when there is one. -/
noncomputable def unaFuelX (fS : SccFuel M) : UnaFuel M R := fun func scc L j c =>
  fuelOf (UnaryFuelX fS L j c.sccs scc func ⟨Treap.tap c.nary, Treap.tap c.rest⟩)

/-- **`+compile-unary` of the instance returns** on a state of the scan, at the fuel `unaFuelX`; the `nary.cache`
it leaves has strictly normal needs; it does not write `sccs.cache` nor `mono.cache`. -/
theorem unaryArmX_spec {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {scc : M Bell Unit} {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm)
    (c : PokeM.Cache M TM (M Bell NeedOrd)) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX fS L j c.sccs scc) (sccX fS L c.sccs scc b))
    (hc : NaryOK (Treap.tap c.nary)) (h : H) :
    ∃ u, unaryArmX fS (unaFuelX fS) func scc L j h c = some u ∧ NaryOK (Treap.tap u.2.nary) ∧
      u.2.sccs = c.sccs ∧ u.2.mono = c.mono := by
  obtain ⟨fuel, u, hn, hrun⟩ := unaryRunX_stable hfS hI hcov hin hfl hfunc hS hscc hsoft
    ⟨Treap.tap c.nary, Treap.tap c.rest⟩ hc
  have hP : ∃ n, UnaryFuelX fS L j c.sccs scc func ⟨Treap.tap c.nary, Treap.tap c.rest⟩ n :=
    ⟨fuel + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have hu : unaryRunX fS L j c.sccs scc func ⟨Treap.tap c.nary, Treap.tap c.rest⟩
      (fuelOf (UnaryFuelX fS L j c.sccs scc func ⟨Treap.tap c.nary, Treap.tap c.rest⟩)) = some u := by
    rw [← hsp.2 fuel, Nat.add_comm]
    exact hrun _
  unfold unaryArmX unaFuelX
  simp only [hu, Option.map_some]
  exact ⟨_, rfl, naryOK_write hc hn, rfl, rfl⟩

/-! ## The scan keeps the memo with no callees and `RG` -/

theorem skaPoke_rg {env : Env R} {RG : R → Prop} (hF : FastKeep env RG) {n : Nat} {root : Ident} {memo : Memo M}
    {reg : R} {r : Callgraph M × M Bell (FDatum M) × Memo M × FDatum M × R} (hr : RG reg)
    (h : skaPoke env n root memo reg = some r) : RG r.2.2.2.2 := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨gr, hg, pr, -, rd', -, rfl⟩ := h
  unfold skaCallgraph at hg
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hg
  exact (allRG (M := M) env memo hF n).2.2.1 root (SkaState.init reg) hr p hp

/-- **`+ska-poke` keeps a memo with no callees and registrations in `RG`** (task 4). -/
theorem skaPokeB_memo_rg {env : Env R} {RG : R → Prop} (hF : FastKeep env RG)
    {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat}
    {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell} (hM : MemoNoCallees L.memo) (hR : RG reg)
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    MemoNoCallees L'.memo ∧ RG reg' := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact ⟨memoNoCallees_skaPoke hM hsk, skaPoke_rg hF hR hsk⟩

/-! ## The instance at its fuels, the invariant, `FullAnswers` -/

/-- **The instance at its fuels**: `armsX` with `anaFuel`, `bakeFuel`, `sccFuelX`, `unaFuelX`. -/
noncomputable abbrev armsXC (A0 : Arms M TM (JX M R) H (M Bell NeedOrd)) (env : Env R)
    (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (newOf : R → Noun) :
    Arms M TM (JX M R) H (M Bell NeedOrd) :=
  armsX A0 env jet fold frozen (anaFuel env JX.reg) bakeFuel newOf sccFuelX (unaFuelX sccFuelX)

/-- **The invariant of the instance**, clause by clause; every clause holds of the empty state (`invX_empty`) and
is kept by a `%full` poke (`fullKeepsX`). -/
structure InvX (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (M Bell NeedOrd)) : Prop where
  scan : ScanInv lib JX.reg RG st
  cover : CallsCover st.long.code
  callsIn : CallsIn st.long.code
  flags : FlagsOK st.long.code st.jets.flags
  sccs : SccsOK st.long.code st.cache.sccs
  nary : NaryOK (Treap.tap st.cache.nary)

/-- **`InvX` holds of the empty state**, with registrations in `RG`. -/
theorem invX_empty (lib : Lib) {RG : R → Prop} {reg : R} (hR : RG reg) (hot : H) :
    InvX lib RG (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, Treap.empty⟩⟩ : CSt M TM (JX M R) H (M Bell NeedOrd)) where
  scan := ⟨InvB.init lib, memoNoCallees_empty, hR⟩
  cover := callsCover_empty
  callsIn := callsIn_empty
  flags := flagsOK_empty _
  sccs := sccsOK_empty _
  nary := fun k s hk => by
    have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    simp [Treap.get_empty] at h1

/-- **Every `%full` poke returns** on the instance with nothing chosen but fuel, from every state where `InvX`
holds. -/
theorem fullAnswersX (A0 : Arms M TM (JX M R) H (M Bell NeedOrd)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {newOf : R → Noun}
    {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG)
    (hsoft : SoftRetX M R lib sccFuelX) :
    FullAnswers (pokeS (armsXC A0 env jet fold frozen newOf)) (InvX (M := M) (H := H) lib RG) := by
  intro st s f1 f2 hI
  obtain ⟨r, hk⟩ := scanArmX_ret jet fold frozen newOf hhe hfast hI.scan.invB hI.scan.memo hI.scan.rg hI.cover
    hI.flags s (C f1 f2) st.hot
  obtain ⟨hB, hcov, hin, hfl, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hI.scan.invB hI.cover hI.callsIn hI.flags hk
  have hS := sccsOK_scan hI.sccs hold
  have hk' : (armsXC A0 env jet fold frozen newOf).skaPoke s (C f1 f2) st.long st.jets st.hot = some r := hk
  simp only [pokeS, hk', Option.bind_some]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨q, hq⟩ := sccFuelX_ok r.1 r.2.1 st.cache.sccs
    have hbc : ∃ e, Treap.get r.2.1.code r.1 = some e := by
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hnb
      exact ⟨e, he⟩
    obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hS hin hbc hq
    obtain ⟨p, hp⟩ := compileStep_mono_some (armsXC A0 env jet fold frozen newOf)
      ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (M Bell NeedOrd)) r.1 q hq (fun _ => by
        obtain ⟨u, hu, -⟩ := unaryArmX_spec sccFuelX_ok hB hcov hin hfl hnb
          ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (M Bell NeedOrd)) hS' hcls
          (fun b hb => hsoft _ _ _ _ hB hcov hin hfl hS' b hb) hI.nary st.hot
        exact ⟨u, hu⟩)
    exact ⟨_, by rw [hp]; rfl⟩

/-- **A `%full` poke keeps the invariant**, every clause. -/
theorem fullKeepsX (A0 : Arms M TM (JX M R) H (M Bell NeedOrd)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {newOf : R → Noun}
    {RG : R → Prop} (hfast : FastOK env RG) (hsoft : SoftRetX M R lib sccFuelX)
    {st : CSt M TM (JX M R) H (M Bell NeedOrd)} {s f : Noun} (hI : InvX (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (M Bell NeedOrd)}
    (hp : pokeS (armsXC A0 env jet fold frozen newOf) st (Ovum.full s f) = some (out, st')) :
    InvX lib RG st' := by
  simp only [pokeS] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hk' : scanArmX env jet fold frozen (anaFuel env JX.reg) bakeFuel newOf s f st.long st.jets st.hot
      = some r := hk
  obtain ⟨hB, hcov, hin, hfl, ⟨nb, hnb⟩, hold, -, hsk⟩ :=
    scanArmX_keeps hI.scan.invB hI.cover hI.callsIn hI.flags hk'
  have hS := sccsOK_scan hI.sccs hold
  obtain ⟨hM, hR⟩ := skaPokeB_memo_rg hfast.1 hI.scan.memo hI.scan.rg hsk
  split at hp
  · cases hp
    exact ⟨⟨hB, hM, hR⟩, hcov, hin, hfl, hS, hI.nary⟩
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    simp only [compileStep] at hp1
    obtain ⟨q, hq, hp1⟩ := Option.bind_eq_some_iff.mp hp1
    obtain ⟨p0, hp0, hp1⟩ := Option.map_eq_some_iff.mp hp1
    cases hp1
    have hq' : sccArmF (sccFuelX r.1 r.2.1 st.cache.sccs) r.1 r.2.1 st.cache.sccs = some q := hq
    have hbc : ∃ e, Treap.get r.2.1.code r.1 = some e := by
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hnb
      exact ⟨e, he⟩
    obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hS hin hbc hq'
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact ⟨⟨hB, hM, hR⟩, hcov, hin, hfl, hS', hI.nary⟩
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      obtain ⟨u', hu', hn, hs, -⟩ := unaryArmX_spec sccFuelX_ok hB hcov hin hfl hnb
        ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (M Bell NeedOrd)) hS' hcls
        (fun b hb => hsoft _ _ _ _ hB hcov hin hfl hS' b hb) hI.nary st.hot
      have hu2 : unaryArmX sccFuelX (unaFuelX sccFuelX) r.1 q.1 r.2.1 r.2.2.1 st.hot
          ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (M Bell NeedOrd)) = some u := hu
      have e := Option.some.inj (hu'.symm.trans hu2)
      subst e
      exact ⟨⟨hB, hM, hR⟩, hcov, hin, hfl, by
        show SccsOK r.2.1.code u'.2.sccs
        rw [hs]
        exact hS', hn⟩

end Formalization.SkaModel.Total
