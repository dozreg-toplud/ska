import lemmas.Ska.DownParVCond
import lemmas.Ska.DownParVFork

/-!
# The run clause of `+sect`'s branch runs, with its virtual alternative (track U6, 2026-12-08)

`RunCond` (C4's `runCondB`, `Ska/DownParVCond.lean`) asks every entry of `cond` a sub-run puts, whose tag
does not hold the region's head `rid`, to have its definition DEFINED in a block the sub-run made that the
goal's target and the entries of its tree do not reach.  As a run fact of `runLCS2` it is FALSE (track U6,
`checks/Ska/SectCountCheck.lean`, bit `64`: 24 of `MeanForkCheck`'s 396 witnesses, e.g. index 100, a `%6`
with a `%6` branch in the trap of a `%mean` whose bond is soft): a branch run reads, through a proxy of a
lazy block outside the region (tag `[]`), the ROOT register of its result's tree, a virtual parameter at
the result's target that no block defines yet.

* **`RunCondV`**: `RunCond` with that alternative: the definition is defined in such a block OR is a
  register of a node of the result's tree (`TW (treeEs nex.laz nex.th.there)`) at such a label.  EXECUTED
  (bit `2048`): it holds at every sub-run of both sides (346 unary runs, 897 n-ary runs).  Track U10: the
  clause "the goal's target does not reach the label" is gone; `condSite_of_runsV` derives it for branch 0
  from the entries clause (`noReach_old`: the target is old, the run keeps the ends off its entries).
* `RunCond.toV`: the old clause is the instance without the alternative.
* **`condSite_of_runsV`**: `condSite_of_runs` over `RunCondV`, where the virtual parameters `V` hold the
  two results' trees (at `+sect` they are the first two elements of the stack).  A new lemma beside
  `condSite_of_runs` (C9m's file this session): the old one is its instance through `RunCond.toV` with no
  tree in `V`; replace it at the next calculus merge.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **The run clause of a sub-run with its virtual alternative** (track U6): a sub-run from `s` to `s'` for
the goal `%next laz th` with the result `nex`, in the region `rid :: _`, that does not drop, puts no entry
of `cond` (new or changed) whose tag does not hold `rid` unless its definition is defined in a block the
sub-run made (a label `o` in `[s.bo, s'.bo)`), or is a register of the result's tree at such a label `o`,
where no entry of the goal's tree reaches `o`.  Track U10: without U6's clause "nor the goal's target": at a
run with `RG` and its post's `Keep` it follows (`noReach_old`, the target is old), so the open premise asks
less; bit `2048` of `checks/Ska/SectCountCheck.lean` EXECUTES the clause with it.  Track CU2 (CU1's finding: the
clause above is FALSE at an adversarial `snd`, `checks/Ska/SectCondDead.lean`): with the registers `Rq` of the req
needs of the end's soft map (`some X`; at the default `none` the clause is the old one), one more alternative, the
definition is an ORPHAN: a register the sub-run made (`s.re ≤ df < s'.re`), defined in no block, a register of no
node of the result's tree and of no req need (`+collapse-lazy-atom` dropped it at a sure crash, and a proxy of an
inner `%6` keeps it).  With the stack below the run, whose registers are below `s.re`, this is `Orph`
(`Ska/DFEndStep.lean`, the first alternative of DF1's `DFOrph`) of the whole stack. -/
def RunCondV [HoonMapKeys Map] {S : Type} [HoonSet S] (s s' : Comp.Gen Map) (laz : Lazy S)
    (rid : Nat) (nex : NextL S) (Rq : Option (List Nat) := Option.none) : Prop :=
  s'.drop = false → ∀ k df tag, HoonMap.get s'.cond k = some (df, tag) → HoonMap.get s.cond k ≠ some (df, tag) →
    tag.any (· == rid) = false →
    (∃ o, s.bo ≤ o ∧ o < s'.bo ∧ (∀ e ∈ Labs (entries laz), ¬ RFrom s'.blocks e o) ∧
      ((∃ i, DefSite s'.blocks df (o, i)) ∨ TW (treeEs nex.laz nex.th.there) o df)) ∨
    (∃ X, Rq = some X ∧ s.re ≤ df ∧ df < s'.re ∧ ¬ Defd s'.blocks df ∧ df ∉ sarR nex.laz ∧ df ∉ X)

/-- **`RunCondV` at fewer req registers** (track CU2): the orphan alternative asks its register out of `X`; registers
of `Y` the run made (from the start's `re` on) are registers of `X`. -/
theorem RunCondV.rq [HoonMapKeys Map] {S : Type} [HoonSet S] {s s' : Comp.Gen Map} {laz : Lazy S} {rid : Nat} {nex : NextL S} {X Y : List Nat}
    (h : RunCondV s s' laz rid nex (some X)) (hY : ∀ y ∈ Y, s.re ≤ y → y ∈ X) : RunCondV s s' laz rid nex (some Y) :=
  fun hd k df tag h1 h2 h3 => (h hd k df tag h1 h2 h3).imp id fun ⟨X', hX, a, b, c, d, e⟩ =>
    ⟨Y, rfl, a, b, c, d, fun hm => e (by cases hX; exact hY df hm a)⟩

/-- **The registers of a tree are those of its nodes** (track CU2): `sarR` is what `TW` reads of `treeEs` at some
label. -/
theorem tw_sarR {S : Type} [HoonSet S] {l : Lazy S} {t q : Nat} : (∃ z, TW (treeEs l t) z q) ↔ q ∈ sarR l := by
  unfold sarR
  constructor
  · rintro ⟨z, e, he, -, h2⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_append_left _ h2
    · exact List.mem_append_right _ (mem_regsL.mpr ⟨e, he, (mem_flatten _ _).mp h2⟩)
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact ⟨t, _, List.mem_cons_self .., rfl, h⟩
    · obtain ⟨e, he, hn⟩ := mem_regsL.mp h
      exact ⟨e.1, e, List.mem_cons_of_mem _ he, rfl, (mem_flatten _ _).mpr hn⟩

/-- `RunCond` is `RunCondV` without the alternatives. -/
theorem RunCond.toV [HoonMapKeys Map] {S : Type} [HoonSet S] {s s' : Comp.Gen Map} {laz : Lazy S} {th : Jmp}
    {rid : Nat} (h : RunCond s s' laz th rid) (nex : NextL S) : RunCondV s s' laz rid nex :=
  fun hd k df tag h1 h2 h3 => by
    obtain ⟨o, i, a, b, c, -, e⟩ := h hd k df tag h1 h2 h3
    exact Or.inl ⟨o, a, b, e, Or.inl ⟨i, c⟩⟩

/-- **`CondSite` from the run clause of the two branches** over `RunCondV` (track U6; C8's
`condSite_of_runs` with the virtual alternative): a definition branch 0 put that is a register of its
result's tree at `o` is in `V o` (`hV0`), likewise for branch 1 (`hV1`); `o` is off the join's target `t`
as a defined `o` is (branch 0: `th0` hops to `t`; branch 1: `noReach_old`, `noReach_frame`).  Track U11: `o` at or above
any bound `b` below branch 1's start (`hbb`; `diSectCond_at` takes the arm's start).  Track CU2: with the orphan
alternative: an orphan of branch 0's run is a virtual parameter of no label (`hO0`: the virtual parameters made
since its start are its result's or a req need's); an orphan of branch 1's run stays one through branch 0's run
(`hO1`: the frame of that run's count at the definitions and the req needs). -/
theorem condSite_of_runsV [HoonMapKeys Map] {S : Type} [HoonSet S] {s1 s0 g : Comp.Gen Map}
    {laz1 laz0 : Lazy S} {th0 : Jmp} {nex1 nex0 : NextL S} {V : Nat → List Nat} {rid t b : Nat}
    {Rq1 Rq0 : Option (List Nat)} (hbb : b ≤ s1.bo)
    (c1 : RunCondV s1 s0 laz1 rid nex1 Rq1) (c0 : RunCondV s0 g laz0 rid nex0 Rq0)
    (hV1 : ∀ z r, TW (treeEs nex1.laz nex1.th.there) z r → r ∈ V z)
    (hV0 : ∀ z r, TW (treeEs nex0.laz nex0.th.there) z r → r ∈ V z)
    (hO1 : ∀ X y, Rq1 = some X → s1.re ≤ y → y < s0.re → ¬ Defd s0.blocks y → y ∉ sarR nex1.laz → y ∉ X →
      y < g.re ∧ ¬ Defd g.blocks y ∧ ∀ z, y ∉ V z)
    (hO0 : ∀ X y, Rq0 = some X → s0.re ≤ y → y < g.re → ¬ Defd g.blocks y → y ∉ sarR nex0.laz → y ∉ X →
      ∀ z, y ∉ V z)
    (r1 : RG s1) (r0 : RG s0) (hd : g.drop = false)
    (k1 : Keep (fun x => x ∈ Labs (entries laz1)) s1 s0)
    (f0 : Fr (fun y => y = th0.there ∨ TE s0 (entries laz0) y) s0 g)
    (k0 : Keep (fun x => x ∈ Labs (entries laz0)) s0 g)
    (b0 : BodyKeep (fun x => x ∈ Labs (entries laz0)) s0 g) (hb : s1.bo ≤ s0.bo)
    (he0 : ∀ e ∈ Labs (entries laz0), e < s1.bo) (ht0 : th0.there < s1.bo) (ht : t < s1.bo)
    (hj0 : ∃ b a, HoonMap.get g.blocks th0.there = some b ∧ b.fin = Termin.hop ⟨a, t⟩) :
    CondSite g V rid t s1.cond s0.cond b := by
  intro k df tag hk htag
  rcases hk with hk | hk
  · -- made by branch 0
    obtain ⟨hg, hw⟩ := get_difM hk
    rcases c0 hd k df tag hg (by rw [hw]; exact fun h => by cases h) htag with
      ⟨o, ho0, -, hne0, hs⟩ | ⟨X, hX, h1, h2, h3, h4, h5⟩
    case inr => exact Or.inr ⟨h2, h3, hO0 X df hX h1 h2 h3 h4 h5⟩
    refine Or.inl ⟨o, by omega, fun hr => noReach_old r0 k0 ho0 hne0 th0.there ?_ (by omega), ?_⟩
    · obtain ⟨b, a, hb0, hf⟩ := hj0
      exact RFrom.step (j := ⟨a, t⟩) hb0 (by rw [hf]; simp [getJmps]) hr
    · rcases hs with hds | hv
      · exact Or.inr hds
      · exact Or.inl (hV0 o df hv)
  · -- made by branch 1
    obtain ⟨hg, hw⟩ := get_difM hk
    rcases c1 r0.drop k df tag hg (by rw [hw]; exact fun h => by cases h) htag with
      ⟨o, ho1, ho0, hne, hs⟩ | ⟨X, hX, h1, h2, h3, h4, h5⟩
    case inr => exact Or.inr (hO1 X df hX h1 h2 h3 h4 h5)
    have A := noReach_old r1 k1 ho1 hne
    have B := noReach_frame (o := o) r0 f0 (fun y hy hy0 hr => by
      rcases hy with rfl | ⟨e, he, be, hbe, j, hj, rfl⟩
      · exact A _ hr ht0
      · exact A e (RFrom.step hbe (by rw [getJmps_eq]; exact hj) hr) (he0 e he)) ho0
    have hoE : ¬ o ∈ Labs (entries laz0) := fun h => by have := he0 o h; omega
    refine Or.inl ⟨o, by omega, fun hr => A t ((B t hr).1 (by omega)) ht, ?_⟩
    rcases hs with ⟨i, hds⟩ | hv
    · refine Or.inr ?_
      cases i with
      | none =>
        obtain ⟨bo, hbo, hp⟩ := hds
        obtain ⟨b', hb', hp', -⟩ := (k0 o ho0 hoE).1 bo hbo
        exact ⟨Option.none, b', hb', by rw [hp']; exact hp⟩
      | some i =>
        obtain ⟨bo, op, hbo, hop, hdst⟩ := hds
        obtain ⟨b', pre, hb', hbody⟩ := b0 o bo ho0 hoE hbo
        refine ⟨some (pre.length + i), b', op, hb', ?_, hdst⟩
        rw [hbody, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hop
    · exact Or.inl (hV1 o df hv)

#check @RunCondV
#check @tw_sarR
#check @RunCondV.rq
#check @RunCond.toV
#check @condSite_of_runsV

end Raw
end SkaModel
end Formalization
