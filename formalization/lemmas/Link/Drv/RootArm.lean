import lemmas.Link.Drv.NockInst
import lemmas.Link.Drv.InlOrder
import lemmas.Link.Drv.InlinedN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of `+compile-scc-in` returns the product of the model's arm (track DRV, run three)

`closingX_drv` (`NockInst.lean`) ends with a Nock cache `c'` that READS as the model's end cache `cm` on
`nary.cache` and `sure.cache`, and with the relation `Q c c'`.  At `Q := StepQ` (`InlOrder.lean`: `mono.cache` as
it was, `inl.cache` = `+inlined` entered at the bells with a new straight) the cache `c'` IS the cache of the
model's arm `sccArmX` (`lemmas/Total/SccArm.lean` 149), field by field:

* `sccs`: kept (the type `KX` of the induction);
* `mono`: kept (`StepQ`);
* `nary`, `sure`: the write-back of the model's tables into the maps of the start.  The read of the write-back is
  the model's entry, or else the start's (`get_writeBack`); the model's run keeps every entry of the start
  (`demandScc_keeps`: `CacheLe` of the plan, and the cut `pruneC` keeps the bells of the start), so it is the
  model's read, which is the Nock's (`Reads`); a treap is its reads (`Treap.ext`);
* `inl`: the model enters `+inlined` at `newBells` in the order of the driver's table, the Nock at the same bells
  in the order of the compiles (`StepQ`); the two maps are one (`inlRoots_order`), the model's fuel sufficing by
  `inlWriteX_faithful` at bells that have `T.inl` (`demandScc_new_inl`);
* the map handed back: the members' straights (`SccMapOf` against `readMembers`).

`armEnd_eq` is that equality; **`closingX_arm`** is `closingX_drv` restated on the model's arm: under `BodyLink`
at `Q := StepQ`, the Nock of `+compile-scc-in` returns `[u.1 u.2]` for `sccArmX .. = some u`.  It is the form the
poke's chain reads (`+compile-scc`, Hoon 3447, is this under `road-pure`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

section Model

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The run of `+compile-scc` keeps the keys of the start cache**: a bell with no straight (no sure need) in the
cache the run leaves has none in the cache of the start. -/
theorem demandScc_keeps {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {b : Bell}
    {c0 cm : Drv.Cache} {log : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk) (hN : rk b ≤ N)
    (hw : WholeS S c0) (hd : SureDom c0)
    (hm : demandScc T n (plan T S N b) (S b).1 c0 = some (cm, log)) (k : Bell) :
    (Drv.get cm.nary k = Option.none → Drv.get c0.nary k = Option.none) ∧
      (Drv.get cm.sure k = Option.none → Drv.get c0.sure k = Option.none) := by
  unfold demandScc at hm
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨⟨U, lgU⟩, E⟩ := q
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  have hU : Drv.compileAll T n (plan T S N b) c0 [] = some (U, lgU) := by
    have := compileAllD_fst T n (plan T S N b) c0 []
    rw [hq] at this
    exact this.symm
  obtain ⟨-, hle⟩ := b1Ctx_plan hS hr hN hw hd hU
  constructor
  · intro h
    cases h0 : Drv.get c0.nary k with
    | none => rfl
    | some s =>
      have h1 : Drv.get (U.nary.filter fun p => (Drv.get c0.nary p.1).isSome ||
          decide (p.1 ∈ wanted E (S b).1)) k = Option.none := h
      rw [get_filter_key (fun y => (Drv.get c0.nary y).isSome || decide (y ∈ wanted E (S b).1)) U.nary k] at h1
      simp [h0, hle.1 k s h0] at h1
  · intro h
    cases h0 : Drv.get c0.sure k with
    | none => rfl
    | some s =>
      have hn : (Drv.get c0.nary k).isSome = true := hd k (by rw [h0]; rfl)
      have h1 : Drv.get (U.sure.filter fun p => (Drv.get c0.sure p.1).isSome ||
          decide (p.1 ∈ wanted E (S b).1)) k = Option.none := h
      rw [get_filter_key (fun y => (Drv.get c0.sure y).isSome || decide (y ∈ wanted E (S b).1)) U.sure k] at h1
      simp [h0, hle.2 k (Or.inl hn)] at h1

/-- An entry of the fold of `readMembers` is at a bell of the list, or was in the map. -/
theorem get_foldl_read_mem {α : Type} (t : Drv.Tbl α) : ∀ (l : List Bell) (acc : M Bell α) (k : Bell) (s : α),
    Treap.get (l.foldl (fun acc b => match Drv.get t b with
      | some s => Treap.put acc b s
      | none => acc) acc) k = some s → k ∈ l ∨ Treap.get acc k = some s
  | [], _, _, _, h => Or.inr h
  | b :: l, acc, k, s, h => by
    rw [List.foldl_cons] at h
    rcases get_foldl_read_mem t l _ k s h with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · cases hb : Drv.get t b with
      | none =>
        simp only [hb] at h1
        exact Or.inr h1
      | some v =>
        simp only [hb, Treap.get_put] at h1
        by_cases e : k = b
        · exact Or.inl (List.mem_cons.mpr (Or.inl e))
        · rw [if_neg e] at h1
          exact Or.inr h1

/-- The read of `readMembers`: the table's entry at a bell of the list, nothing elsewhere. -/
theorem get_readMembers {α : Type} (t : Drv.Tbl α) (l : List Bell) (k : Bell) :
    Treap.get (readMembers (M := M) t l) k = if k ∈ l then Drv.get t k else Option.none := by
  cases h2 : Treap.get (readMembers (M := M) t l) k with
  | none =>
    by_cases hk : k ∈ l
    · rw [if_pos hk]
      cases h : Drv.get t k with
      | none => rfl
      | some s =>
        have := get_foldl_read_some (M := M) t l Treap.empty k s (Or.inl hk) h
        unfold readMembers at h2
        rw [h2] at this
        cases this
    · rw [if_neg hk]
  | some s =>
    have h3 := readMembers_get h2
    rcases get_foldl_read_mem t l _ k s h2 with h1 | h1
    · rw [if_pos h1, h3]
    · simp [Treap.get_empty] at h1

/-- No entry at a bell, on the test of `newBells`. -/
theorem not_has_iff {α : Type} (m : M Bell α) (b : Bell) :
    (!(Treap.has m b)) = true ↔ Treap.get m b = Option.none := by
  constructor
  · intro h
    cases h3 : Treap.get m b with
    | none => rfl
    | some s =>
      have := (Treap.has_iff m b).mpr ⟨s, h3⟩
      rw [this] at h
      simp at h
  · intro h
    cases hh : Treap.has m b with
    | false => rfl
    | true =>
      obtain ⟨v, hv⟩ := (Treap.has_iff m b).mp hh
      rw [h] at hv
      cases hv

/-- The bells of `newBells`: a straight in the table, none in the map. -/
theorem mem_newBells (l : Drv.Tbl (Straight TM)) (nary : M Bell (Straight TM)) (b : Bell) :
    b ∈ newBells l nary ↔ (Drv.get l b ≠ Option.none ∧ Treap.get nary b = Option.none) := by
  unfold newBells
  rw [List.mem_filter, not_has_iff]
  constructor
  · rintro ⟨g1, g2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp g1
    refine ⟨fun h0 => ?_, g2⟩
    have := get_isSome_of_mem _ p hp
    rw [h0] at this
    cases this
  · rintro ⟨g1, g2⟩
    cases h : Drv.get l b with
    | none => exact absurd h g1
    | some s => exact ⟨List.mem_map.mpr ⟨(b, s), tbl_get_mem _ _ _ h, rfl⟩, g2⟩

/-- **The Nock's end cache is the cache of the model's arm.**  A cache `c'` that keeps `sccs`, reads as the
model's end cache `cm` and stands in `StepQ` to the start `c` is `sccArmX`'s cache, and a map `m` of the members'
straights of `c'` is `sccArmX`'s map. -/
theorem armEnd_eq {lib : Lib} {L : LongB M} {j : JX M R} {c c' : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {func : Bell} {n : Nat} {cm : Drv.Cache} {log : List Drv.Ev} {m : M Bell (Straight TM)} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hfm : func ∈ tapKeys scc)
    (hm : sccRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheOf c) n = some (cm, log))
    (hs : c'.sccs = c.sccs)
    (hmo : ∀ a, Treap.get m a = if a ∈ tapKeys scc then Treap.get c'.nary a else Option.none)
    (hRd : Reads (cacheOf c') cm)
    (hq : StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
      ((Treap.tap L.code).length + 1) c c') :
    m = readMembers cm.nary (tapKeys scc) ∧
      c' = { c with
        nary := writeBack cm.nary c.nary
        rest :=
          { sure := writeBack cm.sure c.rest.sure
            inl := inlWrite (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
              ((Treap.tap L.code).length + 1) (newBells cm.nary c.nary) c.rest.inl } } := by
  have hs' : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have hT : SccT L.code (sccX sccFuelX L c.sccs scc) := sccX_sccT sccFuelX_ok hS hin hscc
  have ef : (ordX sccFuelX L j c.sccs scc func).1 = tapKeys scc := by
    show sccX sccFuelX L c.sccs scc func = tapKeys scc
    simp [sccX, hfm]
  have hm' : demandScc (tabX sccFuelX L j c.sccs scc c.rest.inl) n
      (plan (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length func)
      (ordX sccFuelX L j c.sccs scc func).1 (cacheOf c) = some (cm, log) := by
    rw [ef]
    exact hm
  have hcl : ClsS (ordX sccFuelX L j c.sccs scc) := clsS_sccOrd hs' _
  have hrk : AskRank (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code) :=
    askRankX hI hcov hin hS hscc hinl
  have hwS : WholeS (ordX sccFuelX L j c.sccs scc) (cacheOf c) := wholeS_sccOrd hs' _ _ hw
  have hk := demandScc_keeps hcl hrk (rkOf_le L.code func) hwS hd hm'
  have rn : ∀ k, Treap.get c'.nary k = Drv.get cm.nary k := fun k =>
    (get_tap c'.nary k).symm.trans (hRd k).1
  have rs : ∀ k, Treap.get c'.rest.sure k = Drv.get cm.sure k := fun k =>
    (get_tap c'.rest.sure k).symm.trans (hRd k).2
  have enary : c'.nary = writeBack cm.nary c.nary := Treap.ext _ _ fun k => by
    rw [get_writeBack, rn k]
    have h2 := (hk k).1
    cases h : Drv.get cm.nary k with
    | none =>
      have h3 : Treap.get c.nary k = Option.none := (get_tap c.nary k).symm.trans (h2 h)
      rw [h3]
      rfl
    | some s => rfl
  have esure : c'.rest.sure = writeBack cm.sure c.rest.sure := Treap.ext _ _ fun k => by
    rw [get_writeBack, rs k]
    have h2 := (hk k).2
    cases h : Drv.get cm.sure k with
    | none =>
      have h3 : Treap.get c.rest.sure k = Option.none := (get_tap c.rest.sure k).symm.trans (h2 h)
      rw [h3]
      rfl
    | some s => rfl
  have em : m = readMembers cm.nary (tapKeys scc) := Treap.ext _ _ fun k => by
    rw [hmo k, get_readMembers, rn k]
  obtain ⟨emono, bs, hbs, hf⟩ := hq
  have hmem : ∀ b, b ∈ bs ↔ b ∈ newBells cm.nary c.nary := fun b => by
    rw [hbs b, mem_newBells, rn b]
  have hnew : ∀ b, b ∈ newBells cm.nary c.nary →
      ((tabX sccFuelX L j c.sccs scc c.rest.inl).inl b).isSome = true := by
    intro b hb
    obtain ⟨g1, g2⟩ := (mem_newBells _ _ _).mp hb
    refine demandScc_new_inl hcl hrk (rkOf_le L.code func) hwS hd hm' ?_ ((get_tap c.nary b).trans g2)
    cases h : Drv.get cm.nary b with
    | none => exact absurd h g1
    | some s => rfl
  have einl : c'.rest.inl = inlWrite (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
      ((Treap.tap L.code).length + 1) (newBells cm.nary c.nary) c.rest.inl :=
    inlRoots_order hmem hf (inlWriteX_faithful hinl hT (newBells cm.nary c.nary) hnew)
  refine ⟨em, ?_⟩
  obtain ⟨mono', nary', sccs', sure', inl'⟩ := c'
  dsimp only at emono hs enary esure einl
  rw [emono, hs, enary, esure, einl]

end Model

/-- **The Nock of `+compile-scc-in` returns the product of the model's arm `sccArmX`**, at table `Drv`, under
`BodyLink` at `Q := StepQ` (the one hypothesis on the Nock's side).  `func` is the head of the set's members, as
the model's arm takes it; `hkey` is the root's entry in `sccs.cache` (paid by `sccArmF_key` at the poke's step). -/
theorem closingX_arm {R H : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func : Bell} {fC : UnaFuel FinMap R} {h : H}
    {u : FinMap Bell (Straight TM) × CacheX} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hh : (tapKeys scc).head? = some func)
    (hu : sccArmX sccFuelX fC scc L j h c = some u)
    (hkey : Treap.get c.sccs func = some scc)
    {callsN outC lsN jhN : Noun}
    (hDso : den st scc_of_hit_ctxK outC) (hDin : den st compile_scc_in_hit_ctxK outC)
    (hl2o : slot? 65535 outC = some layer2)
    (HBody : ∀ U, B1Ctx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheOf c) U func → CacheLe [] (cacheOf c) U →
      BodyLink (coX c.sccs) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheOf c) U
        func (InlJ (tabX sccFuelX L j c.sccs scc c.rest.inl) c.sccs)
        (NSccX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (st.env «s6/compile-scc-in/$».row.f) lsN jhN outC c.sccs)
        (NLeafX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (st.env «s6/comp/$/callee-compiled/$».row.f)
          (den st callee_compiled_ctxK) callsN outC lsN jhN c.sccs)) :
    ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C (st.env «s6/compile-scc-in/$».row.f)
        (C (C (FinMap.setNoun scc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) (st.env «s6/compile-scc-in/$».row.f) =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun u.1) (Frame.cacheNoun u.2))) := by
  have hfm : func ∈ tapKeys scc := List.mem_of_mem_head? hh
  unfold sccArmX at hu
  simp only [hh] at hu
  obtain ⟨⟨cm, log⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨c', m, hs, hmo, hRd, hq, hr⟩ := closingX_drv hI hcov hin hS hscc hinl hw hd hfm hm hkey
    (Q := StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
      ((Treap.tap L.code).length + 1)) (StepQ.refl _ _ _)
    (J := InlJ (tabX sccFuelX L j c.sccs scc c.rest.inl) c.sccs)
    (inlTab_tabX sccFuelX L j c.sccs scc c.rest.inl) hDso hDin hl2o HBody
  obtain ⟨em, ec⟩ := armEnd_eq hI hcov hin hS hscc hinl hw hd hfm hm hs hmo hRd hq
  subst em
  subst ec
  exact hr

end Formalization.Link

#print axioms Formalization.Link.demandScc_keeps
#print axioms Formalization.Link.armEnd_eq
#print axioms Formalization.Link.closingX_arm
