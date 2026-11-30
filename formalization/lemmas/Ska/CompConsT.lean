import lemmas.Ska.CompLazyGoal
import lemmas.Ska.CompConsGH
import lemmas.Ska.CompCallParent

/-!
# The cons with the call in its tail

README Gaps 12.19.  The cons `[p d]` whose tail `d` calls (it is hinted) and
whose head `p` is call-free.  The run (`runLC` on a cons): `+split`, then
`+past` behind the tail parks the head's need `hed` in a bond behind a new
block `[hop o]` at the label `b` after the split (or does nothing when `hed`
asks nothing), the tail runs for `%next tel (jmp0 b)`, then the head runs for
`%next (mk bunt [] [(b, hed)]) th'` into the tail's code, then `+copy`.  At
run time the head runs first, then the call, then the bond block (the ops
the head put in front of it fill `hed` for the head's product from the
registers the head computed, `D s`, which the call keeps), then the `con`
block.

The raw blocks (`tools/hoon/lazydump.hoon`, case `%bnc`, subject
`[[4 0 1] 5]`, product `[6 6]`), which `finishLUC` meets (`#guard` below):
`0w0 mov v0 va, cel va, hed va vc, mov vc v6, tal va vb, mov vb v9, hop 8`;
`0w1 don v1`; `0w2 con v2 v3 v1, hop 1`; `0w3 mov v7 v2, hop 2` (the bond
block); `0w4 mov v4 v3, hop 3`; `0w5 nok v5 v6 v4, hop 4` (the call);
`0w7 inc v9 v7, hop 5` (the head); `0w8 mov v9 v5, hop 7` (the copy).
The case `%bnd` (`[[0 1] [2 [0 3] [0 2]]]`) is the `#guard` of
`CompCallParent.lean`: `0w3 mov v0 v2, hop 2`, the bond kept by the head and
filled by the final pass.

* `minkF_consT`, `mink_consT_bwd`, `mink_consT_crash`: `+mink` on a cell
  formula whose head is a pure part.
* `consNT_ok`: the composition (`RunOKGC` of the cons under a fork-free
  `%next`, both `sem` clauses), from the head's `RunOKL` and the tail's
  `RunOKGC`.
* `entNew_consH`, `entNew_consT` (README Gaps 12.20): the cons whose head
  calls and the cons whose tail calls begin at the block of `+copy`
  (`copyL_th`), from the second conjunct of `consGH_runN` and `consT_runN`,
  so `EntNew` holds of every nomm of `FragC`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

#guard monoOutC envR (Nomm.cons (Nomm.n4 (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none)) 10 ==
  some (NeedOrd.this, 1, [(0, bk [Pole.mov 0 10, Pole.cel 10, Pole.hed 10 12, Pole.mov 12 6, Pole.tal 10 11,
      Pole.mov 11 9] (hp 8)),
    (1, bk [] (Termin.don 1)), (2, bk [Pole.con 2 3 1] (hp 1)), (3, bk [Pole.mov 7 2] (hp 2)),
    (4, bk [Pole.mov 4 3] (hp 3)), (5, bk [Pole.nok 5 6 4] (hp 4)), (6, none),
    (7, bk [Pole.inc 9 7] (hp 5)), (8, bk [Pole.mov 9 5] (hp 7)), (9, none)])

/-! ## `+mink` on a cons whose head is pure -/

/-! ## The composition -/

/-! ## What the cons asks of its parts -/

/-- **What the cons whose tail calls asks of its head**: every run of the
head under the goal that `+past` makes behind the call (`mk bunt [] [(b,
hed)]`, the bond block `b` a `[hop jb]`), from a state with the hypotheses
of `OKNV` and the entry's registers allocated and no keys of `cond`, returns
a clean sure need and meets `RunOKL` for some `D` and `W`. -/
structure BondOK (lib : Lib) (nm : Nomm) : Prop where
  clean : ∀ {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} {hed : Sure S} {b : Nat} {th : Jmp},
    runL nm (CGoalL.next (mk Sure.bunt [] [(b, ofSure hed)]) th) region g0 = some (nex, g1) →
    Clean nex.laz.sure.ned
  run : ∀ {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} {hed : Sure S} {b : Nat} {th jb : Jmp},
    sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → b ≠ th.there → b < g0.bo →
    HoonMap.get g0.blocks b = some ⟨[], [], Termin.hop jb⟩ → Distinct hed.ned →
    (∀ x, NMem hed.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    runL nm (CGoalL.next (mk Sure.bunt [] [(b, ofSure hed)]) th) region g0 = some (nex, g1) →
    ∃ D W, RunOKL (Map := Map) lib nm (mk Sure.bunt [] [(b, ofSure hed)]) th D W g0 g1 nex

/-- **What the cons whose tail calls asks of its tail**: the code of every
run under a fork-free `%next` begins at a block the run made, so the head's
goal jumps elsewhere than the bond block of `+past`. -/
def EntNew (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {sur : Sure S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    GJ g0.bo (CGoal.next sur th) → th.args = [] → GoalOK g0 (CGoal.next sur th) → Clean sur.ned →
    sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    (∀ r, NMem sur.ned r → HoonMap.get g0.cond r = Option.none) →
    runLC env sup nm (CGoalL.next (ofSure sur) th) region g0 = some (nex, g1) → g0.bo ≤ nex.th.there

theorem entries_bond1 (b : Nat) (hed : Sure S) :
    entries (mk (Sure.bunt : Sure S) [] [(b, ofSure hed)]) = [(b, ofSure hed)] := by
  simp [entries, bondEntries, forkEntries, entries_ofSure]

/-! ## Heads -/

theorem runL_n01_next (laz : Lazy S) (th : Jmp) (region : List Nat) (g : Gen Map) :
    (runL (Nomm.n0 1) (CGoalL.next laz th) region g : Option (NextL S × Gen Map)) = some (⟨laz, th⟩, g) := by
  unfold runL
  simp only [show (1 : Nat) ≠ 0 by omega, if_false, if_true, simpleNextL, bind_apply, pure_apply,
    Option.bind_some]

/-- **`[0 1]` under `%next L th`**: the goal itself, every entry kept with
its need, `D = none`. -/
theorem runOKL_n01 (lib : Lib) {L : Lazy S} {th : Jmp} {g : Gen Map}
    (h1 : 1 ≤ th.there) (h2 : th.there < g.bo) (hd : Distinct L.sure.ned)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned) (hnd : ((entries L).map Prod.fst).Nodup)
    (hemp : ∀ e ∈ entries L, ∃ th', HoonMap.get g.blocks e.1 = some ⟨[], [], Termin.hop th'⟩)
    (hnc : ∀ r, NMem L.sure.ned r → HoonMap.get g.cond r = Option.none)
    (hec : ∀ e ∈ entries L, ∀ r, NMem e.2.sure.ned r → HoonMap.get g.cond r = Option.none) (W : Noun → Noun) :
    RunOKL (Map := Map) lib (Nomm.n0 1) L th (fun _ => Need.none) W g g ⟨L, th⟩ := by
  have ev : ∀ s, pureEval (Nomm.n0 1) s = some s := fun s => by simp [pureEval, slot?_one]
  refine ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ _ => rfl, GrowU.refl g, CondFresh.refl g, h1, h2, Or.inr rfl,
    fun r hr => Or.inl hr, hd, fun e he => ⟨hed e he, fun r hr => Or.inl ⟨e, he, hr⟩⟩,
    fun e he => ⟨Or.inl (List.mem_map_of_mem he), hemp e he⟩, hnd, by simp [sixCount],
    fun _ _ hr => hr.elim, fun s hs => Or.inr ⟨s, ev s, hs⟩, hnc, hec, fun e he => ?_, ?_⟩
  · refine ⟨[], fun B fin hb => by simpa using hb, fun cf _ => Or.inl ⟨e.2, he, ?_⟩⟩
    intro lib σ O c gul st t ned A s0 s v _ hev hfill
    rw [ev s] at hev
    cases hev
    simp only [List.map_nil, List.append_nil]
    exact hfill.pair Need.none (fun _ h => h.elim) (W s)
  · intro cf _ c ned σ O st t gul s0 s _ _ regs hh _
    show GoalSemD lib O c gul st _ regs t th L.sure th Need.none (W s) (pureEval (Nomm.n0 1) s)
    rw [ev s]
    exact ⟨fun _ => ⟨regs, hh.1, trivial, fun _ _ => rfl, rfl⟩, fun nf => absurd (fitsS_of_holdsS hh) nf⟩

/-! ## Tails -/

/-! ## The cons from its run -/

end Comp
end SkaModel
end Formalization
