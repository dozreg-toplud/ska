import lemmas.Ska.CompHintSur
import lemmas.Ska.CompHintRegKeepEx

/-!
# `[7 p q]` with a kept `p`: the dumped `d13` (README Gaps 24.19)

* `d13` `[7 [11 [%spot [1 0]] [[0 2] [0 3]]] [4 [0 2]]]`: the spot is the
  `p` of the `%7`, under the need of `[4 [0 2]]` (a cell whose head goes to
  a register), which `+sound` of the cons meets; `contract_d13`
  (`finishLUCH_contractSurSeven`, `surGBT_n11dKept` over the cons).
* `runLCH_n4n0_done`: the result of `[4 [0 a]]` under `%done` is the flat
  `+from` of `a` over a register.
* `regGBT_sevenS`: `[7 p q]` under `%next (lazy-from-reg r)` with `p` in
  `SurGBT`, `q` in `RegFT`, so `[spot [7 [spot k] q]]` nests.
* `outReasonSur`, the table of the 39 at the top (`#guard`: 18 in).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

def exD13K : Nomm := Nomm.n11d tagSpot (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 3)) (C (slot 2) (slot 3))
def exD13KF : Noun := n3 (A 11) (C (A tagSpot) (quote (A 0))) (C (slot 2) (slot 3))
def exD13 : Nomm := Nomm.n7 exD13K (Nomm.n4 (Nomm.n0 2))
def exD13F : Noun := n3 (A 7) exD13KF (n2 (A 4) (slot 2))

#guard dumped "d13" == some (exD13.toNoun, exD13F)
#guard (finishLUCH (S := LS) (Map := FM) envH sndH exD13).isSome
#guard sndH (Nomm.cons (Nomm.n0 2) (Nomm.n0 3)) (NeedOrd.pair NeedOrd.this NeedOrd.none)

section
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem setRun_emptyS (f : Nat → Nat) : setRun f (HoonSet.empty : S) = HoonSet.empty := by
  simp [setRun, toList_emptyR]

/-- **The run of `[4 [0 a]]` under `%done`**: its need is `+from` of `a`
over the register of the operand, flat, the lock empty. -/
theorem runLCH_n4n0_done {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {region : List Nat}
    {g0 g1 : Gen Map} {nx : NextL S} {a : Nat} (ha : 2 ≤ a)
    (hr : runLCH (S := S) (Map := Map) env snd true sup (Nomm.n4 (Nomm.n0 a)) CGoalL.done region g0 = some (nx, g1)) :
    ∃ r, nx.laz = ofSure ⟨fromPath (Need.this r) a, HoonSet.empty⟩ := by
  have a0 : a ≠ 0 := by omega
  have a1 : a ≠ 1 := by omega
  simp only [runLCH, a0, a1, if_false, bind_apply, Option.bind_some, re_apply, emit_apply, simpleNextL, pure_apply, fromL, ofSure,
    lazyReg, List.isEmpty_nil, Bool.and_self, if_true, fromSure] at hr
  simp only [reduceCtorEq, if_false, Option.map_some, pure_apply, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -⟩ := hr
  exact ⟨g0.re + 1, by simp only [setRun_emptyS]⟩

theorem fromPath_two (r : Nat) : fromPath (Need.this r) 2 = Need.pair (Need.this r) Need.none := by
  rw [fromPath]; simp only [show ¬ (2 ≤ 1) by omega, dite_false, show cap 2 = 2 by simp [cap], if_true,
    show mas 2 = 1 by simp [mas]]
  rw [fromPath]; simp

/-! ## The table of the 39 at the top -/

/-- `outReasonOps` with `d13` in (`contract_d13`; the only dumped `%7`
whose `p` is kept and whose `+sound` holds, `d12`'s fails). -/
def outReasonSur (nm : Nomm) : Option String :=
  if nm.toNoun == exD13.toNoun then Option.none else outReasonOps nm

def reasonsSur : List (String × Option String) :=
  HintData.all.map fun (n, j) => (n, ((parts j).bind fun (nmN, _, _, _) => nommOf 300 nmN).bind outReasonSur)

#guard (reasonsSur.filter fun r => r.2.isNone).map Prod.fst ==
  ["s01", "s02", "s03", "s05", "s06", "d01", "d02", "d03", "d06", "d08", "d09", "d10", "d13", "d14", "d19", "d21",
    "d23", "m01"]

end

end Comp
end SkaModel
end Formalization
