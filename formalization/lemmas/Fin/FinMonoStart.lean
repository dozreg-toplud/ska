import lemmas.Fin.FinShapeStart
import lemmas.Fin.FinQRetPure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `MonoOK` of the code by subject behind a run from a start cache (track FIN, run eighteen)

`monoOK_of_run` (`lemmas/Fin/FinEnvSrc.lean`) is stated for a run from the EMPTY cache and leaves (PURE),
(SURE-READ) and (NEED-TAB) at the compile by subject as premises.  The pokes of the instance run the driver from
the cache of the state.  Here the form from a start cache, with no premise at the compile:

* `compileScc_fin`: behind `+compile-scc-in`, every member of the SCC has its straight in the table handed back,
  and that straight is its entry of `nary.cache` behind;
* `compileUnary_tab`: (NEED-TAB) at the compile by subject: its environment answers the need of the cache behind
  `+compile-unary` at EVERY bell (a table with no hot jet);
* `monoOK_of_unary_start`: the code by subject that `+compile-unary` builds behind a run from a start cache is
  `MonoOK` of the nomm of `func` in the code table, at the needs of the cache behind;
* `monoOK_of_unary_tabP`: the same on the table read off a state of the pokes (`tabX`), from `InvP`.

It is this track's part of the clause (M) of `GhostKeeps` (`lemmas/Fin/FinGapC.lean`): with the totality track's
unfolding of its `unaryArmX` to `Drv.compileUnary (tabX ..)` it gives `MonoBorn` of the entry a poke writes into
`mono.cache`, at the needs of the run's cache (which the ghost table behind the poke holds).  At the section gate.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- The table of the entries of a list of bells: a bell of the list has its entry. -/
theorem get_filterMap_mem {α : Type} (m : Tbl α) : ∀ (l : List Bell) (b : Bell), b ∈ l →
    get (l.filterMap fun b => (get m b).map fun s => (b, s)) b = get m b
  | [], _, h => by cases h
  | k :: l, b, h => by
    by_cases hk : k = b
    · subst hk
      cases hg : get m k with
      | none =>
        simp only [List.filterMap_cons, hg, Option.map_none]
        rcases List.mem_cons.mp h with _ | h'
        · cases hf : get (l.filterMap fun b => (get m b).map fun s => (b, s)) k with
          | none => rfl
          | some s => rw [get_filterMap m l k s hf] at hg; cases hg
        · rw [get_filterMap_mem m l k h', hg]
      | some s => simp only [List.filterMap_cons, hg, Option.map_some, get, if_true]
    · have h' : b ∈ l := by
        rcases List.mem_cons.mp h with e | h'
        · exact absurd e.symm hk
        · exact h'
      cases hg : get m k with
      | none =>
        simp only [List.filterMap_cons, hg, Option.map_none]
        exact get_filterMap_mem m l b h'
      | some s =>
        simp only [List.filterMap_cons, hg, Option.map_some, get, if_neg hk]
        exact get_filterMap_mem m l b h'

/-- **Behind `+compile-scc-in`**, every member of the SCC has its straight in the table handed back, and it is
its entry of `nary.cache` behind. -/
theorem compileScc_fin {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    ∀ a ∈ scc, ∃ s, get fin a = some s ∧ get c'.nary a = some s := by
  have key : ∀ (c0 : Cache), c'.nary = fin ++ c0.nary → (∀ a ∈ scc, (get fin a).isSome = true) →
      ∀ a ∈ scc, ∃ s, get fin a = some s ∧ get c'.nary a = some s := by
    intro c0 h1 h3 a ha
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h3 a ha)
    refine ⟨s, hs, ?_⟩
    rw [h1, get_append, hs]
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro a ha
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall a ha)
    exact ⟨s, by rw [get_filterMap_mem c.nary scc a ha, hs], hs⟩
  · rw [if_neg hall] at h
    by_cases hal : alone T scc = true
    · rw [if_pos hal] at h
      obtain ⟨h1, -, h3, -⟩ := final_parts h
      exact key _ h1 h3
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      obtain ⟨h1, -, h3, -⟩ := final_parts hf
      exact key _ h1 h3

/-- **(NEED-TAB) at the compile by subject**, on a table with no hot jet: the environment of the compile answers
the need of the cache behind `+compile-scc-in` at every bell. -/
theorem compileUnary_tab {T : Tab} (hhot : ∀ a, T.hot a = Option.none) {fuel : Nat} {scc order : List Bell}
    {c : Cache} {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    ∀ a nd, (envOf T scc (fin.map fun e => (e.1, e.2.need)) [] c').need a = some nd → tabNeed c' a = some nd := by
  intro a nd ha
  have ha' : needOf T scc (fin.map fun e => (e.1, e.2.need)) [] c' a = some nd := ha
  unfold needOf at ha'
  rw [hhot a] at ha'
  simp only at ha'
  by_cases hm : a ∈ scc
  · rw [if_pos hm] at ha'
    obtain ⟨s, hs, hs'⟩ := compileScc_fin h a hm
    rw [get_map (fun s : Straight TM => s.need) fin a, hs] at ha'
    simp only [Option.map_some, Option.getD_some, Option.some.injEq] at ha'
    unfold tabNeed
    rw [hs', ← ha']
    rfl
  · rw [if_neg hm] at ha'
    exact ha'

/-- **`MonoOK` of the code by subject that `+compile-unary` builds behind a run of the driver from a start
cache**, at the needs of the cache behind: no premise at the compile ((ENV) is `env_of_unary_start`, (NEED-TAB) is
`compileUnary_tab`). -/
theorem monoOK_of_unary_start {T : Tab} (H : RdHyp (gul := gul) T) (htb : Total.TabOK T) (hhot : ∀ a, T.hot a = Option.none)
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Ev} {scc order : List Bell}
    {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Ev}
    (hsame : ∀ so ∈ l ++ [(scc, order)], ∀ b ∈ so.1, b ∈ so.2) (hls : ListStat T (l ++ [(scc, order)]) c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) T c0) (h : compileAll T fuel l c0 [] = some (c, log))
    (hu : compileUnary T fuel scc order func c log = some (s, c', log')) :
    ∃ nm, T.code func = some nm ∧ MonoOK (gul := gul) (tabNeed c') T.code nm s := by
  have hen := env_of_unary_start H htb hsame hls hc0 hr0 h hu
  unfold compileUnary at hu
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨⟨fin, c1, log1⟩, h1, nm, hnm, hu⟩ := hu
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨s', hs', rfl, rfl, rfl⟩ := hu
  exact ⟨nm, hnm, _, sndOf T.code, compileUnary_tab hhot h1, (hen _ List.mem_cons_self).1, hs'⟩

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`MonoOK` of the code by subject behind a run of the driver on the table read off a state of the pokes, from
a start cache**: `monoOK_of_unary_start` with the statics of the table from the invariant. -/
theorem monoOK_of_unary_tabP {L : LongB M} {j : JX M R} (hP : InvP (gul := gul) L j) {fS : SccFuel M}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc))
    {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache} {log : List Drv.Ev}
    {sc order : List Bell} {func : Bell} {s : Straight TM} {c' : Cache} {log' : List Drv.Ev}
    (hsame : ∀ so ∈ l ++ [(sc, order)], ∀ b ∈ so.1, b ∈ so.2)
    (hls : ListStat (tabX fS L j sccs scc inl) (l ++ [(sc, order)]) c0)
    (hc0 : CacheOK c0) (hr0 : ReadOK (gul := gul) (tabX fS L j sccs scc inl) c0)
    (h : compileAll (tabX fS L j sccs scc inl) fuel l c0 [] = some (c, log))
    (hu : compileUnary (tabX fS L j sccs scc inl) fuel sc order func c log = some (s, c', log')) :
    ∃ nm, (tabX fS L j sccs scc inl).code func = some nm ∧
      MonoOK (gul := gul) (tabNeed c') (tabX fS L j sccs scc inl).code nm s :=
  monoOK_of_unary_start (rdHyp_tabP hP hi hT) (tabOK_tabX hP.invK.invB hP.flags fS sccs scc inl)
    (tabX_hot fS L j sccs scc inl) hsame hls hc0 hr0 h hu

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.Drv.compileScc_fin
#print axioms Formalization.SkaModel.RunSpec.Drv.compileUnary_tab
#print axioms Formalization.SkaModel.RunSpec.Drv.monoOK_of_unary_start
#print axioms Formalization.SkaModel.QRet.monoOK_of_unary_tabP
