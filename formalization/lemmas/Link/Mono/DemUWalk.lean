import lemmas.Link.Mono.Walk
import lemmas.Link.Drv.RootArm
import lemmas.Link.Drv.InlKeys

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # From the Nock's walk by subject to TOT's `DemU`, and the end cache (track MONO, run one; model only)

* **`demL_reads`**: a chain of compiles on demand at no open class starts as well from a cache that reads the
  same.
* **`compileUnary_hit`**: under a cache that has the class, `Drv.compileUnary` is the walk by subject at the needs
  of the straights of the members.
* **`demU_of_walk`**: TOT's derivation `DemU` (`Total/DemBridgeU.lean`) from what the Nock's side gives: a
  derivation `Dem` of the class of `func` (U1), the chain `RDem` of the walk's asks (U2, U3), and the two halves
  of the growing form of the walk at the end cache: the walk returns there (U5), and it returns under no cache
  excluded behind the asks (U4).
* **`prune_keeps`**, **`armEndU_eq`**: the Nock's end cache IS the cache of the model's arm `unaryArmX`, field by
  field (the twin of DRV's `armEnd_eq`, `Drv/RootArm.lean`, at the cut `pruneC` of the plan's cache by subject).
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

/-- A chain of compiles on demand at no open class, from a cache that reads the same. -/
theorem demL_reads {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c c' cn : Drv.Cache} {ks : List Bell}
    (hL : DemL T S [] c ks cn) (hn : ∀ b, Drv.get c'.nary b = Drv.get c.nary b)
    (hs : ∀ b, Drv.get c'.sure b = Drv.get c.sure b) : ∃ cn', DemL T S [] c' ks cn' ∧ Reads cn' cn := by
  cases hL with
  | nil => exact ⟨c', DemL.nil, fun b => ⟨hn b, hs b⟩⟩
  | cons hk hkX hsb hD hsb' hsure hL' =>
    exact ⟨cn, DemL.cons (by rw [hn]; exact hk) hkX
      ⟨fun b => (hsb.1 b).trans (hn b).symm, fun b hb => (hsb.2 b hb).trans (hs b).symm⟩ hD hsb'
      (fun _ h => nomatch h) hL', fun _ => ⟨rfl, rfl⟩⟩

/-- **Under a cache that has the class, `Drv.compileUnary` is the walk by subject** at the needs `ml` of the
members' straights; the cache is handed back. -/
theorem compileUnary_hit {T : Drv.Tab} {n : Nat} {X O : List Bell} {func : Bell} {nm : Nomm} (hnm : T.code func = some nm)
    {ml : Drv.Tbl NeedOrd} {C : Drv.Cache}
    (hml : ∀ b ∈ X, ∃ s, Drv.get C.nary b = some s ∧ Drv.get ml b = some s.need) (lg : List Drv.Ev) :
    ∃ lg', Drv.compileUnary T n X O func C lg =
      (unaryDone (Drv.envOf T X ml [] C) (sndOf T.code) nm).map fun s => (s, C, lg') := by
  have hall : (X.all fun b => (Drv.get C.nary b).isSome) = true :=
    List.all_eq_true.mpr fun b hb => by
      obtain ⟨s, hs, -⟩ := hml b hb
      rw [hs]; rfl
  have e : Drv.envOf T X ((X.filterMap fun b => (Drv.get C.nary b).map fun s => (b, s)).map
      fun e => (e.1, e.2.need)) [] C = Drv.envOf T X ml [] C := by
    refine envOf_congr (fun b hb => ?_) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨s, hs, hm⟩ := hml b hb
    rw [get_needs, get_filterMap_in C.nary X b hb, hs, hm]
    rfl
  unfold Drv.compileUnary
  unfold Drv.compileScc
  rw [if_pos hall]
  simp only [Option.bind_some]
  rw [hnm]
  simp only [Option.bind_some]
  rw [e]
  exact ⟨_, rfl⟩

/-- **TOT's `DemU` from the Nock's walk by subject.**  `e1` is what the model reads of the Nock's cache behind
`+compile-scc-in` of the class of `func`, `e2` of the cache behind the walk. -/
theorem demU_of_walk {T : Drv.Tab} {S : Bell → List Bell × List Bell} {func : Bell} {nm : Nomm}
    (hnm : T.code func = some nm) {c0 D1 e1 e2 : Drv.Cache} (hD1 : Dem T S c0 (S func) D1) (hRd : Reads e1 D1)
    {asks : List Bell} (hR : RDem T S [] e1 asks e2) (hA : ∀ k ∈ asks, k ∈ asksU T S func)
    {ml : Drv.Tbl NeedOrd}
    (hml : ∀ b ∈ (S func).1, ∃ s, Drv.get e2.nary b = some s ∧ Drv.get ml b = some s.need) {sm : Straight TM}
    (h5 : unaryDone (Drv.envOf T (S func).1 ml [] e2) (sndOf T.code) nm = some sm)
    (h4 : ∀ x, BGen [] (CacheLe []) id needN asks e2 x →
      unaryDone (Drv.envOf T (S func).1 ml [] x) (sndOf T.code) nm = Option.none) :
    ∃ cn, DemU T S c0 func sm cn ∧ Reads e2 cn := by
  obtain ⟨hL, -, -⟩ := hR
  obtain ⟨cn, hLn, hRn⟩ := demL_reads hL (fun b => ((hRd b).1).symm) (fun b => ((hRd b).2).symm)
  have hmln : ∀ b ∈ (S func).1, ∃ s, Drv.get cn.nary b = some s ∧ Drv.get ml b = some s.need := fun b hb => by
    obtain ⟨s, hs, hm⟩ := hml b hb
    exact ⟨s, ((hRn b).1).trans hs, hm⟩
  obtain ⟨lg5, h5'⟩ := compileUnary_hit (n := 0) (O := (S func).2) hnm hmln []
  have e5 : Drv.envOf T (S func).1 ml [] cn = Drv.envOf T (S func).1 ml [] e2 :=
    envOf_congr (fun _ _ => rfl) (fun b => (hRn b).1) (fun b => (hRn b).2)
  rw [e5, h5] at h5'
  refine ⟨cn, DemU.mk asks 0 [] (sm, cn, lg5) hD1 hLn hA ?_ h5', fun b => ⟨((hRn b).1).symm, ((hRn b).2).symm⟩⟩
  intro k hk c2 log2 hle2 hk2
  obtain ⟨-, -, -, -, hkn⟩ := asksU_mem (hA k hk)
  have hml2 : ∀ b ∈ (S func).1, ∃ s, Drv.get c2.nary b = some s ∧ Drv.get ml b = some s.need := fun b hb => by
    obtain ⟨s, hs, hm⟩ := hmln b hb
    refine ⟨s, hle2.1 b s ?_, hm⟩
    have hne : b ≠ k := fun e => hkn (e ▸ hb)
    rw [delKey_nary_ne cn hne]
    exact hs
  obtain ⟨lg4, h4'⟩ := compileUnary_hit (n := 0) (O := (S func).2) hnm hml2 log2
  rw [h4', h4 c2 ⟨k, hk, cn, (CacheLe.refl [] e2).reads (fun _ => rfl) (fun _ => rfl) (fun b => (hRn b).1)
    (fun b => (hRn b).2), hle2, by unfold needN; rw [hk2]; rfl⟩]
  rfl

section Model

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The cut of a cache above the start keeps the keys of the start**: a bell with no straight (no sure need) in
the cut has none in the cache of the start. -/
theorem prune_keeps {c0 U : Drv.Cache} (W : List Bell) (hle : CacheLe [] c0 U) (hd : SureDom c0) (k : Bell) :
    (Drv.get (pruneC c0 U W).nary k = Option.none → Drv.get c0.nary k = Option.none) ∧
      (Drv.get (pruneC c0 U W).sure k = Option.none → Drv.get c0.sure k = Option.none) := by
  constructor
  · intro h
    cases h0 : Drv.get c0.nary k with
    | none => rfl
    | some s =>
      have h1 : Drv.get (U.nary.filter fun p => (Drv.get c0.nary p.1).isSome || decide (p.1 ∈ W)) k =
          Option.none := h
      rw [get_filter_key (fun y => (Drv.get c0.nary y).isSome || decide (y ∈ W)) U.nary k] at h1
      simp [h0, hle.1 k s h0] at h1
  · intro h
    cases h0 : Drv.get c0.sure k with
    | none => rfl
    | some s =>
      have hn : (Drv.get c0.nary k).isSome = true := hd k (by rw [h0]; rfl)
      have h1 : Drv.get (U.sure.filter fun p => (Drv.get c0.sure p.1).isSome || decide (p.1 ∈ W)) k =
          Option.none := h
      rw [get_filter_key (fun y => (Drv.get c0.sure y).isSome || decide (y ∈ W)) U.sure k] at h1
      simp [h0, hle.2 k (Or.inl hn)] at h1

/-- **The Nock's end cache is the cache of the model's arm `unaryArmX`.**  `cm` is the cut of the plan's cache
`U` that the model's run leaves; a cache `c'` that keeps `sccs`, reads as `cm` and stands in `StepQ` to the start
`c` is the arm's cache, and a map `m` of the members' straights of `c'` is the arm's map. -/
theorem armEndU_eq {L : LongB M} {j : JX M R} {c c' : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {cm U : Drv.Cache} {W : List Bell} {m : M Bell (Straight TM)}
    (hinl : InlInv L j c.rest.inl) (hT : SccT L.code (sccX sccFuelX L c.sccs scc))
    (hcl : ClsS (ordX sccFuelX L j c.sccs scc))
    (hI : PlanInv (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheOf c) U)
    (hle : CacheLe [] (cacheOf c) U) (hd : SureDom (cacheOf c)) (hcm : cm = pruneC (cacheOf c) U W)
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
  have hk : ∀ k, (Drv.get cm.nary k = Option.none → Drv.get (cacheOf c).nary k = Option.none) ∧
      (Drv.get cm.sure k = Option.none → Drv.get (cacheOf c).sure k = Option.none) := fun k => by
    rw [hcm]
    exact prune_keeps W hle hd k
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
    have hx' : (Drv.get (U.nary.filter fun p => (Drv.get (cacheOf c).nary p.1).isSome ||
        decide (p.1 ∈ W)) b).isSome = true := by
      have h1 : (Drv.get cm.nary b).isSome = true := by
        cases h : Drv.get cm.nary b with
        | none => exact absurd h g1
        | some s => rfl
      rw [hcm] at h1
      exact h1
    rw [get_filter_key (fun y => (Drv.get (cacheOf c).nary y).isSome || decide (y ∈ W)) U.nary b] at hx'
    have hUx : (Drv.get U.nary b).isSome = true := by
      split at hx'
      · exact hx'
      · cases hx'
    exact plan_new_inl hcl hI hUx ((get_tap c.nary b).trans g2)
  have einl : c'.rest.inl = inlWrite (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
      ((Treap.tap L.code).length + 1) (newBells cm.nary c.nary) c.rest.inl :=
    inlRoots_order hmem hf (inlWriteX_faithful hinl hT (newBells cm.nary c.nary) hnew)
  refine ⟨em, ?_⟩
  obtain ⟨mono', nary', sccs', sure', inl'⟩ := c'
  dsimp only at emono hs enary esure einl
  rw [emono, hs, enary, esure, einl]

end Model

end Formalization.Link

#print axioms Formalization.Link.demL_reads
#print axioms Formalization.Link.compileUnary_hit
#print axioms Formalization.Link.demU_of_walk
#print axioms Formalization.Link.prune_keeps
#print axioms Formalization.Link.armEndU_eq
