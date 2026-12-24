import lemmas.Total.InstanceXRet
import lemmas.Ska.AnaFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Past its bounds the instance does not depend on its fuels (track TOT, run sixteen, task 1 (c))

The four fuels of `armsX` are parameters: `fuel` (the analysis), `bf` (the worklist of `+bake-graph`), `fS` (the
trap of `+scc-of` that builds `sub`), `fU` (the sweeps of the driver).  The bounds are `anaFuel`, `bakeFuel`,
`sccFuelX`, `unaFuelX sccFuelX`: the fuels of `armsXC`.

* `skaPokeB_fuel`, `scanArmX_fuel`: more fuel of the analysis and of the worklist gives the same scan
  (`skaPoke_fuel_le`, `bakeLoop_mono` of the old layer);
* `scoSub_mono`, `sccArmF_fuel`: more fuel gives the same `+scc-of`;
* `sccX_fuel`, `unaryArmX_fuel`: with fuels past the bounds, the SCCs the driver takes, its table and its result
  are those at the bounds (`unaryRunX_stable`: past a bound the driver gives one result);
* **`fullPoke_fuelX`**: from a state where `InvX` holds, a `%full` poke of `armsX` at ANY fuels past the bounds
  gives what `armsXC` gives: the same product and the same state.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The scan -/

theorem bakeGraph_fuel {E : BEnv M} {n n' : Nat} {bg : M Bell (VarEntry M) × M Bell (M Bell Unit)} (hn : n ≤ n')
    (h : bakeGraph E n = some bg) : bakeGraph E n' = some bg := by
  unfold bakeGraph at h ⊢
  obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
  have h1 := bakeLoop_mono E n (n' - n) _ _ _ _ hst
  rw [show n + (n' - n) = n' by omega] at h1
  rw [h1]
  exact h

theorem skaPokeB_fuel {env : Env R} {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {n n' : Nat} {bf bf' : BEnv M → Nat} {root : Ident} {L : LongB M} {reg : R} {r : Bell × LongB M × R}
    (hn : n ≤ n') (hb : ∀ E, bf E ≤ bf' E) (h : skaPokeB env jet fold frozen n bf root L reg = some r) :
    skaPokeB env jet fold frozen n' bf' root L reg = some r := by
  unfold skaPokeB at h ⊢
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  rw [skaPoke_fuel_le env hn root L.memo reg a ha]
  obtain ⟨bg, hbg, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Option.bind_some]
  rw [bakeGraph_fuel (hb _) hbg]
  rfl

/-- **More fuel gives the same scan.** -/
theorem scanArmX_fuel {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel fuel' : Noun → Noun → LongB M → JX M R → Nat} {bf bf' : BEnv M → Nat}
    {X : RegsX R} {s f : Noun} {L : LongB M} {j : JX M R} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hn : fuel s f L j ≤ fuel' s f L j) (hb : ∀ E, bf E ≤ bf' E)
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    scanArmX env jet fold frozen fuel' bf' X s f L j hot = some r := by
  cases f with
  | atom a => rw [scanArmX_atom] at h; cases h
  | cell f₁ f₂ =>
    rw [scanArmX_cell] at h ⊢
    unfold scanX at h ⊢
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [skaPokeB_fuel hn hb ha]
    exact h

/-! ## `+scc-of` -/

theorem scoSub_mono (CA SC : Noun) : ∀ (n k : Nat) (q : List Noun) (sub r : Noun),
    scoSub CA SC n q sub = some r → scoSub CA SC (n + k) q sub = some r
  | 0, _, _, _, _, h => by simp [scoSub] at h
  | n + 1, k, [], sub, r, h => by
    rw [Nat.add_right_comm]
    simpa [scoSub] using h
  | n + 1, k, x :: q, sub, r, h => by
    rw [Nat.add_right_comm]
    rw [scoSub] at h ⊢
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ho]
    simp only [Option.bind_some]
    split at h
    · rename_i hne
      rw [if_pos hne]
      exact scoSub_mono CA SC n k q sub r h
    · rename_i hne
      rw [if_neg hne]
      obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨sub', hsub, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hcs]
      simp only [Option.bind_some]
      rw [hsub]
      exact scoSub_mono CA SC n k _ sub' r h

/-- **More fuel gives the same `+scc-of`.** -/
theorem sccArmF_fuel {n n' : Nat} (hn : n ≤ n') {b : Bell} {L : LongB M} {sccs : M Bell (M Bell Unit)}
    {q : M Bell Unit × M Bell (M Bell Unit)} (h : sccArmF n b L sccs = some q) : sccArmF n' b L sccs = some q := by
  unfold sccArmF at h ⊢
  cases hg : Treap.get sccs b with
  | some s =>
    simp only [hg] at h ⊢
    exact h
  | none =>
    simp only [hg] at h ⊢
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    have hr' : scoMiss b.toNoun (callsN L.code) (sccsN sccs) n' = some r := by
      unfold scoMiss at hr ⊢
      obtain ⟨SUB, hsub, hr⟩ := Option.bind_eq_some_iff.mp hr
      have h1 := scoSub_mono _ _ n (n' - n) _ _ _ hsub
      rw [show n + (n' - n) = n' by omega] at h1
      rw [h1]
      exact hr
    rw [hr']
    exact h

/-- With a fuel of `+scc-of` past `sccFuelX`, the SCCs the driver takes are those at `sccFuelX`. -/
theorem sccX_fuel {fS : SccFuel M} (h3 : ∀ b (L : LongB M) sccs, sccFuelX b L sccs ≤ fS b L sccs) (L : LongB M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) : sccX fS L sccs scc = sccX sccFuelX L sccs scc := by
  funext b
  unfold sccX sccRead
  obtain ⟨q, hq⟩ := sccFuelX_ok b L sccs
  rw [hq, sccArmF_fuel (h3 b L sccs) hq]

/-! ## `+compile-unary` -/

/-- **With fuels past the bounds, `+compile-unary` of the instance is the one at the bounds**, on a state of the
scan. -/
theorem unaryArmX_fuel {lib : Lib} {fS : SccFuel M} {fU : UnaFuel M R}
    (h3 : ∀ b (L : LongB M) sccs, sccFuelX b L sccs ≤ fS b L sccs)
    (h4 : ∀ func scc L j c, unaFuelX (R := R) sccFuelX func scc L j c ≤ fU func scc L j c)
    {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {scc : M Bell Unit} {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm)
    (c : PokeM.Cache M TM (CRX M)) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (tabX0 sccFuelX L j c.sccs scc) (sccX sccFuelX L c.sccs scc b))
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩) (h : H) :
    unaryArmX fS fU func scc L j h c = unaryArmX sccFuelX (unaFuelX sccFuelX) func scc L j h c := by
  have hT : ∀ inl, tabX fS L j c.sccs scc inl = tabX sccFuelX L j c.sccs scc inl := by
    intro inl
    unfold tabX tabX0 ordX
    rw [sccX_fuel h3]
  have hO : ordX fS L j c.sccs scc = ordX sccFuelX L j c.sccs scc := by
    unfold ordX
    rw [sccX_fuel h3]
  have hX : ∀ c0 n, unaryRunX fS L j c.sccs scc c.rest.inl func c0 n =
      unaryRunX sccFuelX L j c.sccs scc c.rest.inl func c0 n := by
    intro c0 n
    unfold unaryRunX
    rw [hT, hO]
  obtain ⟨fuel, u, -, hrun⟩ := unaryRunX_stable sccFuelX_ok hI hcov hin hfl hfunc hS hscc hsoft hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco
  have hP : ∃ n, UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func
      ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ n :=
    ⟨fuel + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have e0 : unaFuelX sccFuelX func scc L j c =
      fuelOf (UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func
        ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩) := rfl
  have e : fU func scc L j c = unaFuelX sccFuelX func scc L j c +
      (fU func scc L j c - unaFuelX sccFuelX func scc L j c) := by
    have := h4 func scc L j c
    omega
  unfold unaryArmX
  rw [hX, hT, hO, e, e0, hsp.2]

/-! ## The poke -/

/-- Two instances of the poke model give one `%full` poke when their scans, their `+scc-of` at the root and their
`+compile-unary` at the root agree, and they have one `jetRoot` and one `+optimize`. -/
theorem pokeS_full_congr {J CR : Type} (A B : Arms M TM J H CR) (st : CSt M TM J H CR) (s f : Noun)
    (r : Bell × LongB M × J × Noun)
    (hA : A.skaPoke s f st.long st.jets st.hot = some r) (hB : B.skaPoke s f st.long st.jets st.hot = some r)
    (hj : A.jetRoot = B.jetRoot) (ho : A.optimize = B.optimize)
    (hs : A.sccOf r.1 r.2.1 st.cache.sccs = B.sccOf r.1 r.2.1 st.cache.sccs)
    (hu : ∀ q, B.sccOf r.1 r.2.1 st.cache.sccs = some q → Treap.get st.cache.mono r.1 = none →
      A.compileUnary r.1 q.1 r.2.1 r.2.2.1 st.hot { st.cache with sccs := q.2 } =
        B.compileUnary r.1 q.1 r.2.1 r.2.2.1 st.hot { st.cache with sccs := q.2 }) :
    pokeS A st (Ovum.full s f) = pokeS B st (Ovum.full s f) := by
  simp only [pokeS, hA, hB, Option.bind_some]
  rw [hj]
  cases B.jetRoot r.2.2.1 st.hot r.1 with
  | some out => rfl
  | none =>
    dsimp only
    congr 1
    simp only [compileStep]
    rw [hs]
    cases hq : B.sccOf r.1 r.2.1 st.cache.sccs with
    | none => rfl
    | some q =>
      simp only [Option.bind_some, if_true, compiledMono]
      cases hm : Treap.get st.cache.mono r.1 with
      | some s0 => simp only [ho]
      | none =>
        simp only []
        rw [hu q hq hm, ho]

/-- **Past its bounds the instance does not depend on its fuels**: from a state where `InvX` holds, a `%full`
poke of `armsX` at fuels past `anaFuel`, `bakeFuel`, `sccFuelX`, `unaFuelX sccFuelX` is the poke of `armsXC`. -/
theorem fullPoke_fuelX (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG) (hX : RegsOK RG X)
    (hsoft : SoftRetX M R lib sccFuelX)
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {fS : SccFuel M} {fU : UnaFuel M R}
    (h1 : ∀ s f L j, anaFuel env (regX X) s f L j ≤ fuel s f L j) (h2 : ∀ E : BEnv M, bakeFuel E ≤ bf E)
    (h3 : ∀ b (L : LongB M) sccs, sccFuelX b L sccs ≤ fS b L sccs)
    (h4 : ∀ func scc L j c, unaFuelX (R := R) sccFuelX func scc L j c ≤ fU func scc L j c)
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvX (M := M) (H := H) lib RG st) (s f : Noun) :
    pokeS (armsX A0 env jet fold frozen fuel bf X fS fU) st (Ovum.full s f) =
      pokeS (armsXC A0 env jet fold frozen X) st (Ovum.full s f) := by
  have hf : (∃ a, f = Noun.atom a) ∨ ∃ a b, f = C a b := by
    cases f with
    | atom a => exact Or.inl ⟨a, rfl⟩
    | cell a b => exact Or.inr ⟨a, b, rfl⟩
  rcases hf with ⟨a, rfl⟩ | hf
  · -- an atom formula: neither scan arm returns (`scanArmX_atom`)
    have e1 : (armsX A0 env jet fold frozen fuel bf X fS fU).skaPoke s (Noun.atom a) st.long st.jets st.hot = none := rfl
    have e2 : (armsXC A0 env jet fold frozen X).skaPoke s (Noun.atom a) st.long st.jets st.hot = none := rfl
    simp only [pokeS, e1, e2, Option.bind_none]
  obtain ⟨r, hk⟩ := scanArmX_ret jet fold frozen X hhe hfast hX hI.scan.invB hI.scan.memo hI.scan.rg hI.cover
    hI.flags hI.tidy s f st.hot hf
  obtain ⟨hB, hcov, hin, hfl, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hI.scan.invB hI.cover hI.callsIn hI.flags hk
  have hS := sccsOK_scan hI.sccs hold
  have hinl : InlInv r.2.1 r.2.2.1 st.cache.rest.inl :=
    inlInv_scan hI.scan.invB hI.callsIn hB hcov hold hI.inl
  have hbc : ∃ e, Treap.get r.2.1.code r.1 = some e := by
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hnb
    exact ⟨e, he⟩
  refine pokeS_full_congr _ _ st s f r (scanArmX_fuel (h1 s f st.long st.jets) h2 hk) hk rfl rfl ?_ ?_
  · obtain ⟨q, hq⟩ := sccFuelX_ok r.1 r.2.1 st.cache.sccs
    show sccArmF (fS r.1 r.2.1 st.cache.sccs) r.1 r.2.1 st.cache.sccs =
      sccArmF (sccFuelX r.1 r.2.1 st.cache.sccs) r.1 r.2.1 st.cache.sccs
    rw [hq, sccArmF_fuel (h3 r.1 r.2.1 st.cache.sccs) hq]
  · intro q hq _
    have hq' : sccArmF (sccFuelX r.1 r.2.1 st.cache.sccs) r.1 r.2.1 st.cache.sccs = some q := hq
    obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hS hin hbc hq'
    exact unaryArmX_fuel h3 h4 hB hcov hin hfl hnb
      ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) hS' hcls
      (fun b hb => hsoft _ _ _ _ hB hcov hin hfl hS' b hb) hinl hI.nary hI.cok st.hot

end Formalization.SkaModel.Total
