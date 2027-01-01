import proofs.Total.DirePoke

/-!
# (NARY-RETS): a bell with a straight in `nary.cache` has an entry in `rets.cache`

The fact, of a state `st` (`NaryRets st`):
`∀ b, (Treap.get st.cache.nary b).isSome = true → (Treap.get st.cache.rest.rets b).isSome = true`.

`+compile-scc-in` runs `+rets-scc` at an SCC exactly when it compiles it (Hoon 4120), so the entries of `rets.cache`
of the members are written in the same step as their straights.  In the model the two arms write `nary.cache` back
from the table of the driver (`writeBack`) and `rets.cache` from `+rets-scc` at the SCCs of the bells compiled
(`retsBack` at `newBells`).

* `retsBack_has`: the table `retsBack` gives has an entry at every bell it was asked for (`drvRets_has`).
* `naryRets_writeBack`: the fact behind the two write-backs, when the table of shapes has every bell compiled.
* `unaryArmX_naryRets`, `sccArmX_naryRets`: the two arms of the instance keep the fact.
* **`stepNaryRets`**: the compile step of a poke keeps `NaryRets` (the skeleton of `stepRets`, `DirePoke.lean`).
* **`stepNary_key`**: behind a compile step by arguments (`%dire b false`) the bell asked has a straight in
  `nary.cache`: the old one at a hit, at a miss the one `+compile-scc` hands back (`sccArmX_keys`).  An SCC with no
  member is no exception: the map handed back is empty then, and the step does not return.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **(NARY-RETS)** of a state: every bell with a straight in `nary.cache` has an entry in `rets.cache`. -/
def NaryRets (st : CSt M TM (JX M R) H (CRX M)) : Prop :=
  ∀ b, (Treap.get st.cache.nary b).isSome = true → (Treap.get st.cache.rest.rets b).isSome = true

/-- **The table that `retsBack` gives has an entry at every bell of `new`**: `+rets-scc` at the SCC of a bell with
code leaves an entry for the bell. -/
theorem retsBack_has {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    {inl : M Bell Nomm} (hinl : InlInv L j inl) {rets : M Bell Rets} (hg : RetsGoodX L j rets) {new : List Bell}
    (hnew : ∀ b, b ∈ new → ∃ m, realOf L.code b = some m) {rs : RTbl}
    (h : retsBack fS L j sccs scc inl new rets = some rs) {b : Bell} (hb : b ∈ new) :
    ∃ v, Drv.get rs b = some v := by
  have hT := sccX_sccT hfS hS hin hscc
  have hs : SccIs L.code (sccX fS L sccs scc) := sccT_is hT
  have hg' := hg _ hT
  unfold retsBack ordX at h
  rw [tabX_scan hfS hI hcov hin hS hscc hinl] at h
  unfold tab0X at h hg'
  have hK := kidRank_scan (held := fun b => Treap.gut j.held b (Cape.no, Cape.no)) hI hcov hs (flagX L)
    (fun b => Treap.get j.cole b)
  exact (drvRets_has hK hnew hg' h hb).1

/-- **The fact behind the two write-backs**: `nary.cache` gets the table `l` of the driver, `rets.cache` a table
`rs` that has every bell compiled (`newBells l nary`: a bell of `l` with no straight before). -/
theorem naryRets_writeBack {nary : M Bell (Straight TM)} {rets : M Bell Rets} {l : Drv.Tbl (Straight TM)}
    {rs : RTbl} (hN : ∀ b, (Treap.get nary b).isSome = true → (Treap.get rets b).isSome = true)
    (hrs : ∀ b, b ∈ newBells l nary → ∃ v, Drv.get rs b = some v) :
    ∀ b, (Treap.get (writeBack l nary) b).isSome = true → (Treap.get (writeBack rs rets) b).isSome = true := by
  intro b hb
  unfold writeBack at hb ⊢
  rw [get_foldr_put] at hb ⊢
  cases hn : Treap.get nary b with
  | some s =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hN b (by rw [hn]; rfl))
    rw [hv]
    cases Drv.get rs b <;> rfl
  | none =>
    rw [hn] at hb
    cases hl : Drv.get l b with
    | none =>
      rw [hl] at hb
      cases hb
    | some s =>
      have hh : Treap.has nary b = false := by
        cases hh : Treap.has nary b with
        | false => rfl
        | true =>
          obtain ⟨v, hv⟩ := (has_iff nary b).mp hh
          rw [hn] at hv
          cases hv
      have hmem : b ∈ newBells l nary := by
        unfold newBells
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(b, s), tbl_get_mem l b s hl, rfl⟩, by rw [hh]; rfl⟩
      obtain ⟨v, hv⟩ := hrs b hmem
      rw [hv]
      rfl

/-- **`+compile-unary` of the instance keeps the fact.** -/
theorem unaryArmX_naryRets {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {fU : UnaFuel M R} {L : LongB M}
    {j : JX M R} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit} {func b0 : Bell} {h : H} (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b0 x ∧ CReach L.code x b0)
    (hinl : InlInv L j c.rest.inl) (hg : RetsGoodX L j c.rest.rets)
    (hN : ∀ b, (Treap.get c.nary b).isSome = true → (Treap.get c.rest.rets b).isSome = true)
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX fS fU func scc L j h c = some u) :
    ∀ b, (Treap.get u.2.nary b).isSome = true → (Treap.get u.2.rest.rets b).isSome = true := by
  obtain ⟨rt, w, rs, -, hw, hrs, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw
  have hT := sccX_sccT hfS hS hin hscc
  have hk := (demandRun_keys hw).1
  exact naryRets_writeBack hN fun b hb =>
    retsBack_has hfS hI hcov hin hS hscc hinl hg (newBells_code hinl hT hk) hrs hb

/-- **`+compile-scc` of the instance keeps the fact.** -/
theorem sccArmX_naryRets {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {fC : UnaFuel M R} {L : LongB M}
    {j : JX M R} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit} {b0 : Bell} {h : H} (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b0 x ∧ CReach L.code x b0)
    (hinl : InlInv L j c.rest.inl) (hg : RetsGoodX L j c.rest.rets)
    (hN : ∀ b, (Treap.get c.nary b).isSome = true → (Treap.get c.rest.rets b).isSome = true)
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)} (hu : sccArmX fS fC scc L j h c = some u) :
    ∀ b, (Treap.get u.2.nary b).isSome = true → (Treap.get u.2.rest.rets b).isSome = true := by
  cases hh : (tapKeys scc).head? with
  | none =>
    unfold sccArmX at hu
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact hN
  | some func =>
    obtain ⟨rt, w, rs, -, hw, hrs, rfl⟩ := (sccArmX_some hh).mp hu
    unfold sccRunX at hw
    have hT := sccX_sccT hfS hS hin hscc
    have hk := demandScc_keys hw
    exact naryRets_writeBack hN fun b hb =>
      retsBack_has hfS hI hcov hin hS hscc hinl hg (newBells_code hinl hT hk) hrs hb

/-- **The compile step of a poke keeps the fact**: a hit of `mono.cache` or of `nary.cache` leaves the two caches
as they were; a compile writes the straights of the bells compiled and, from `+rets-scc` at their SCCs, their
entries of `rets.cache`. -/
theorem stepNaryRets {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st)
    (hN : NaryRets st) {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M R) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : NaryRets p.2 := by
  unfold NaryRets at hN ⊢
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hB := hJ.scan.invB
  -- the set that `+scc-of` hands back is the class of the bell, code or no code
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  -- the bell has code: by the key clauses at a hit, by the compile at a miss
  have hbc : ∃ e, Treap.get st.long.code b = some e := by
    cases m with
    | true =>
      simp only [ite_true] at hp0
      unfold compiledMono at hp0
      split at hp0
      · rename_i s0 hs0
        exact hI.monoK b s0 hs0
      · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hp0
        rw [hA.unary] at hu
        exact (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hp0
      unfold compiledNary at hp0
      split at hp0
      · rename_i s0 hs0
        exact hI.naryK b s0 hs0
      · rename_i hmiss
        obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
        obtain ⟨s0, hs0, -⟩ := Option.map_eq_some_iff.mp hp0
        rw [hA.scc] at hu
        obtain ⟨k1, k2⟩ :=
          sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hN
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      exact unaryArmX_naryRets (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) sccFuelX_ok hB
        hJ.cover hJ.callsIn hS' hcls hinl1 hJ.rets hN hu
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hN
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, -, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      exact sccArmX_naryRets (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) sccFuelX_ok hB
        hJ.cover hJ.callsIn hS' hcls hinl1 hJ.rets hN hu

/-- **Behind a compile step by arguments the bell asked has a straight in `nary.cache`**: the old one at a hit; at
a miss the step returns only when the map `+compile-scc` hands back has the bell, and an entry of that map is an
entry of the `nary.cache` it leaves. -/
theorem stepNary_key {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st) {b : Bell}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b false = some p) :
    (Treap.get p.2.cache.nary b).isSome = true := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  simp only [Bool.false_eq_true, ite_false] at hp0
  unfold compiledNary at hp0
  split at hp0
  · rename_i s0 hs0
    cases hp0
    have hs1 : Treap.get st.cache.nary b = some s0 := hs0
    show (Treap.get st.cache.nary b).isSome = true
    rw [hs1]
    rfl
  · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
    obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
    cases e
    rw [hA.scc] at hu
    have hk := (sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).2
      b s0 hs0
    show (Treap.get u.2.nary b).isSome = true
    rw [hk]
    rfl

end Formalization.SkaModel.Total
