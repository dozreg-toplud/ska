import lemmas.Fin.FinEnvRead

/-!
# (WAY-SUM): the corrected statement of L2, and what follows from it at once (track FIN, run ten)

L2 as the brief of run ten worded it ("the laze of `runShape` is the erasure of the lazy need of `runModel`", entry
by entry) is FALSE: `+soft-into` takes the recipient piece of a soft entry apart into entries of their own, where
`+laze-into` keeps one piece (row E1, section 61.1 of the report; smallest witness there).

The statement that the rows support is by a FUNCTION that both sides already have: **`+ways-to-inter1`**
(`waysToI1`), the tree of forks in which the entries of one way are united and the identifiers of the forks and of
the entries are gone.  `+laze-to-inter1` (`lazeToI1`) and `+lazy-to-inter1` (`l2i`) are that one function on the
entries of a `laze` and on the erased entries of a lazy need.

* `sumS`, `sumL`: the way-sum of a `laze` and of a lazy need;
* `WaySum l laz`: the sure parts are equal and `sumS l = sumL laz`.

What is PROVED here is only what follows from `WaySum` by unfolding: the collapse of the two is one shape
(`collapse_of_sum`: `+laze-collapse` and `+shape-collapse` are one function behind the tree), and the `+sure-of` of
the two is one (`sur_of_sum`).  `sureOfDone_of_sim` is CONDITIONAL: `SureOfDone T` from `SureOfSweep T` under the
law `SimSum T` ("in one environment the final compile and the `%must` sweep compile end in lazy needs of one
way-sum"), which is EXECUTED (rows E1, E6), NOT PROVED.  It is a hypothesis of that theorem, not a result.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- The way-sum of a `laze`: `+laze-to-inter1`. -/
def sumS (l : Laze LS) : Option (I1 LS) := lazeToI1 l

/-- The way-sum of a lazy need: `+lazy-to-inter1` (the registers forgotten). -/
def sumL (laz : Lazy LS) : Option (I1 LS) := l2i laz

/-- **(WAY-SUM)**: a `laze` and a lazy need with equal sure parts and one way-sum. -/
def WaySum (l : Laze LS) (laz : Lazy LS) : Prop :=
  l.sure.ned = needToOrd laz.sure.ned ∧ l.sure.lok = laz.sure.lok ∧ sumS l = sumL laz

/-- **L3, the collapse**: `+laze-collapse` of the one is `+shape-collapse` of the other. -/
theorem collapse_of_sum {l : Laze LS} {laz : Lazy LS} (h : WaySum l laz) (less : Cape) :
    lazeCollapseT l less = shapeColT laz less := by
  have h3 : lazeToI1 l = l2i laz := h.2.2
  unfold lazeCollapseT shapeColT lazeCollapse shapeCol
  rw [h3]

/-- **L3, `+sure-of`**: it reads the sure part alone. -/
theorem sureOf_of_sum {l : Laze LS} {laz : Lazy LS} (h : WaySum l laz) (cape : Cape) :
    sureOfS l.sure.ned l.sure.lok cape = sureOfS (needToOrd laz.sure.ned) laz.sure.lok cape := by
  rw [h.1, h.2.1]

theorem memberRes_surEq {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm (Sock.mk cape dat) = some (r, st)) :
    sureOfS (needToOrd r.laz.sure.ned) r.laz.sure.lok cape = some r.sur := by
  unfold memberRes at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨nex, g1⟩, -, ⟨⟨nedF, laz, o⟩, g2⟩, -, bak, -, sur, hs, rfl, -⟩ := h
  exact hs

theorem sweepRes_surEq {senv : ShapeEnv} {must : Bool} {nm : Nomm} {cape : Cape} {dat : Noun} {r : SweepRes}
    (h : sweepRes senv must nm (Sock.mk cape dat) = some r) :
    sureOfS r.l.sure.ned r.l.sure.lok cape = some r.sur := by
  unfold sweepRes at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨l, st⟩, -, col, -, shape, -, sur, hs, rfl⟩ := h
  exact hs

/-- The `.sur` of a sweep compile and of a final compile whose lazy needs have one way-sum is one. -/
theorem sur_of_sum {senv : ShapeEnv} {must : Bool} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {less : Sock} {rs : SweepRes} {r : MemRes LS} {st : GenSf TM} (h1 : sweepRes senv must nm less = some rs)
    (h2 : memberRes env snd nm less = some (r, st)) (h : WaySum rs.l r.laz) : rs.sur = r.sur := by
  cases less with
  | void => cases h1
  | mk cape dat =>
    have a := sweepRes_surEq h1
    have b := memberRes_surEq h2
    rw [sureOf_of_sum h cape, b] at a
    exact (Option.some.inj a).symm

/-- **The law (SHAPE-SIM) in its way-sum form, STATED** (executed in rows E1 and E6, not proved): in the
environment of a final compile, the `%must` sweep compile returns and its `laze` has the way-sum of the lazy need
of the final compile. -/
def SimSum (T : Tab) : Prop :=
  ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm) (r : MemRes LS) (st : GenSf TM),
    T.inl b = some nm → StOK scc ml [] c →
    memberRes (envOf T scc ml [] c) (sndOf T.code) nm b.less = some (r, st) →
    ∃ rs, sweepRes (senvOf T scc ml [] c) true nm b.less = some rs ∧ WaySum rs.l r.laz

/-- **CONDITIONAL: `SureOfDone T` from `SureOfSweep T` under `SimSum T`.** -/
theorem sureOfDone_of_sim {T : Tab} (hsim : SimSum T) (hsw : SureOfSweep T) : SureOfDone T := by
  intro scc ml c b nm r st hinl hst hrd hen hsr hm
  obtain ⟨rs, hrs, hw⟩ := hsim scc ml c b nm r st hinl hst hm
  have e := sur_of_sum hrs hm hw
  rw [← e]
  exact hsw scc ml [] c b nm true rs hinl hst hrd hen hsr hrs

end Drv
end Formalization.SkaModel.RunSpec
