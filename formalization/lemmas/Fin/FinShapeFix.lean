import lemmas.Fin.FinShapeBake
import lemmas.Fin.FinShapeCong
import lemmas.Total.PesNorm
import lemmas.Total.DrvStatic
import lemmas.Fin.FinShapeTop
import lemmas.Fin.FinShapeSimDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-FIX) from (SHAPE-SIM): the final pass of a recursive SCC finds the shapes of the sweeps (track FIN, run ten)

NOT CONDITIONAL on a law of `+run-shape` any more (run fourteen): (SHAPE-SIM) is taken at the state the sweeps
ended in from `simAt_member` (`FinShapeSimDrv.lean`), under the totality track's statics of the table and of the
SCC (`Total.TabOK`, `Total.Members`, `Total.OrderOK`; the `map-local` the sweeps leave is strictly normal by
`sweeps_stat`, `FinEnvStat.lean`).  The rest that the brief names for (NEED-FIX) is used as before: (LOOP-FIX),
(ENV-CONG) of `+run-shape`, (MSG-IDEM), (MSG-REFL) (through `sweep_fixed`), and L3 (`shape_of_sum`).

`sureOfDone_of_stat`: (SURE-OF) of `+run` at the driver's final compiles (`SureOfDone T`, restated over `DrvAt`)
is a THEOREM: (SHAPE-SIM) at that compile and (SURE-OF) of `+run-shape`.  `env_of_run_stat`: (ENV) at every
compile of a run of the driver with no hypothesis among `RdHyp`, `SureOfDone`, `SureOfSweep`, (SHAPE-SIM).

**`final_fixed`**: when the sweep loop ended in `x` and the final pass (with `keep`) returns, every straight it
made has the need that `map-local` held for its bell when the sweeps ended, and the pass left `map-local` and
`sure.cache` reading as they were.  So a member compiled early in the final pass read, for a member compiled
later, the need that member's straight then got: (NEED-TAB) at the members of a recursive SCC.

How: the environment of a compile of the final pass is the SAME environment as that of the state the sweeps
ended in (`envOf_ext`: `envOf` reads the tables through `get` only), so no congruence of the `+run` model is
needed here.  In it the final compile's shape is the shape of the `%must` sweep compile (`simAt_member`, `shape_of_sum`),
which meets the shape of `map-local` to itself (`sweep_fixed`); the straight gets that shape (`memberDone_need`:
`+to-straight` of the block, or of the product of `+coerce-soft` at a pessimized shape), and `.sur` is kept as it
was found (`keptSur` at `%done` with `keep`).
-/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- `envOf` reads `map-local` and `sure.cache` through `get` only. -/
theorem envOf_ext {T : Tab} {scc : List Bell} {top ml ml' : Tbl NeedOrd} {c c' : Cache}
    (h1 : ∀ k, get ml k = get ml' k) (h2 : ∀ k, get c.sure k = get c'.sure k) (h3 : c.nary = c'.nary) :
    envOf T scc ml top c = envOf T scc ml' top c' := by
  have e1 : needOf T scc ml top c = needOf T scc ml' top c' := by
    funext b; unfold needOf; rw [h1 b, h3]
  have e2 : sureOf T c = sureOf T c' := by
    funext b; unfold sureOf; rw [h2 b]
  unfold envOf
  rw [e1, e2]

theorem senvOf_ext {T : Tab} {scc : List Bell} {top ml ml' : Tbl NeedOrd} {c c' : Cache}
    (h1 : ∀ k, get ml k = get ml' k) (h2 : ∀ k, get c.sure k = get c'.sure k) (h3 : c.nary = c'.nary) :
    senvOf T scc ml top c = senvOf T scc ml' top c' := by
  have e1 : needOf T scc ml top c = needOf T scc ml' top c' := by
    funext b; unfold needOf; rw [h1 b, h3]
  have e2 : (fun b => (get c.sure b).getD NeedOrd.none) = fun b => (get c'.sure b).getD NeedOrd.none := by
    funext b; rw [h2 b]
  unfold senvOf
  rw [e1, e2]

theorem memberRes_needNew {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm less = some (r, st)) :
    r.needNew = needToOrd r.bak.1 := by
  unfold memberRes at h
  cases less with
  | void => cases h
  | mk cape k =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨nex, g1⟩, -, ⟨⟨nedF, laz, o⟩, g2⟩, -, bak, -, sur, -, rfl, -⟩ := h
    rfl

/-- **The need of the straight of a final compile that had a previous shape** is the MSG of its shape with the
previous one, and `.sur` is `keptSur`. -/
theorem memberDone_need {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was : Option NeedOrd} {p topB : NeedOrd} {out : MemOut TM} {cape : Cape} {dat : Noun}
    (hl : b.less = Sock.mk cape dat) (h : memberDone env snd b nm keep was (some p) topB = some out) :
    ∃ r st np, memberRes env snd nm b.less = some (r, st) ∧ msgOrdKept r.needNew p cape = some np ∧
      out.str.need = np ∧ out.sur = keptSur true keep was r.sur := by
  unfold memberDone at h
  rw [hl] at h ⊢
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, st⟩, hr, np, hnp, s, hf, rfl⟩ := h
  refine ⟨r, st, np, hr, hnp, ?_, rfl⟩
  show s.need = np
  unfold finishS at hf
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨x1, -, g3, -, x3, -, hf⟩ := hf
  unfold finPes at hf
  by_cases e : np = r.needNew
  · rw [if_pos e] at hf
    have h1 : s.need = needToOrd r.bak.1 := Total.toStraightF_need hf
    rw [h1, e, memberRes_needNew hr]
  · rw [if_neg e] at hf
    simp only [Option.map_some, Option.bind_eq_some_iff] at hf
    obtain ⟨⟨⟨nd, first⟩, g'⟩, hc, hs⟩ := hf
    have h1 : s.need = needToOrd nd := Total.toStraightF_need hs
    rw [h1]
    exact Total.coerceSoftM_shape hc

/-- The invariant of the final pass against the state `(ml0, c0)` the sweeps ended in. -/
def FinFix (ml0 : Tbl NeedOrd) (c0 : Cache) (x : FinSt) : Prop :=
  (∀ k, get x.1 k = get ml0 k) ∧ (∀ k, get x.2.2.1.sure k = get c0.sure k) ∧ x.2.2.1.nary = c0.nary ∧
  ∀ b s, get x.2.1 b = some s → get ml0 b = some s.need

/-- **(NEED-FIX)**, under the totality track's statics of the table and of the SCC. -/
theorem final_fixed {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hT : HotOK T) (htb : Total.TabOK T) (hmb : Total.Members T order) {c0 : Cache}
    (hoo : Total.OrderOK T scc order c0.nary) (hxn : MlN x.1) (hxc : x.2.1.nary = c0.nary)
    (hord : ∀ b ∈ order, b ∈ scc) (hso : ∀ b ∈ scc, b ∈ order)
    (hcov : ∀ b ∈ order, ∀ nm, T.inl b = some nm → ∀ c ∈ callsOf nm, c ∈ scc → c ∈ T.calls b)
    (hst : StOK scc x.1 [] x.2.1)
    (hloop : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x)
    {y : FinSt} (hfin : scc.foldlM (finalOne T scc true) (x.1, [], x.2.1, x.2.2) = some y) :
    FinFix x.1 x.2.1 y := by
  refine foldlM_inv_mem (finalOne T scc true) (FinFix x.1 x.2.1) scc _ y ?_
    ⟨fun _ => rfl, fun _ => rfl, rfl, fun b s h => by cases h⟩ hfin
  intro z b z' hb ⟨j1, j2, j3, j4⟩ hz
  have hbo := hso b hb
  unfold finalOne at hz
  simp only [Option.map_eq_some_iff] at hz
  obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hz
  unfold doneMember at hd
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hd
  obtain ⟨nm, hinl, o', hm, rfl, rfl, rfl⟩ := hd
  -- the environment is that of the state the sweeps ended in
  rw [envOf_ext (T := T) (scc := scc) (top := []) j1 j2 j3] at hm
  -- the sweep side
  obtain ⟨nm', r0, np, cape, dat, hinl', hl, hr0, hg, hk⟩ := sweep_fixed hord hso hcov hloop b hbo
  rw [hinl] at hinl'
  cases hinl'
  obtain ⟨e, -, -, -, -, -, -, ⟨os, _, _, -, -, hsur⟩, -⟩ := sweepLoop_fixed hord hloop b hbo
  rw [j1 b, hg, j2 b, hsur] at hm
  obtain ⟨r, st, np', hres, hnp, hneed, hsu⟩ := memberDone_need hl hm
  obtain ⟨rs, hrs, hw⟩ := simAt_member hT htb hmb hoo hbo hxn hxc hst hinl hres
  rw [hr0] at hrs
  cases hrs
  have hshape : r0.shape = r.needNew := shape_of_sum hr0 hres hw
  rw [← hshape, hk] at hnp
  cases hnp
  have hsur' : o'.sur = os.sur := by rw [hsu]; rfl
  refine ⟨fun k => ?_, fun k => ?_, j3, fun b' s hs => ?_⟩
  · show get (put z.1 b o'.str.need) k = _
    rw [get_put]
    by_cases hbk : b = k
    · rw [if_pos hbk, hneed, ← hbk, hg]
    · rw [if_neg hbk]; exact j1 k
  · show get (put z.2.2.1.sure b o'.sur) k = _
    rw [get_put]
    by_cases hbk : b = k
    · rw [if_pos hbk, hsur', ← hbk, hsur]
    · rw [if_neg hbk]; exact j2 k
  · change get (put z.2.1 b o'.str) b' = some s at hs
    rw [get_put] at hs
    by_cases hbk : b = b'
    · rw [if_pos hbk] at hs
      cases hs
      rw [← hbk, hg, hneed]
    · rw [if_neg hbk] at hs
      exact j4 b' s hs

/-- **(NEED-FIX) on `final`**: every straight of the final pass of a recursive SCC has the need that `map-local`
held for its bell when the sweeps ended. -/
theorem final_need {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hT : HotOK T) (htb : Total.TabOK T) (hmb : Total.Members T order) {c0 : Cache}
    (hoo : Total.OrderOK T scc order c0.nary) (hxn : MlN x.1) (hxc : x.2.1.nary = c0.nary)
    (hord : ∀ b ∈ order, b ∈ scc) (hso : ∀ b ∈ scc, b ∈ order)
    (hcov : ∀ b ∈ order, ∀ nm, T.inl b = some nm → ∀ c ∈ callsOf nm, c ∈ scc → c ∈ T.calls b)
    (hst : StOK scc x.1 [] x.2.1)
    (hloop : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x)
    {out : Tbl (Straight TM) × Cache × List Ev} (hfin : final T scc true x.1 x.2.1 x.2.2 = some out) :
    ∀ b s, get out.1 b = some s → get x.1 b = some s.need := by
  unfold final at hfin
  simp only [Option.map_eq_some_iff] at hfin
  obtain ⟨⟨y1, y2, y3, y4⟩, hy, rfl⟩ := hfin
  exact (final_fixed hT htb hmb hoo hxn hxc hord hso hcov hst hloop hy).2.2.2

/-- `callsOf` of (ENV-CONG) is `callB` of the totality track, so the premise `hcov` of `sweep_fixed` and
`final_fixed` is in the words of its (CALLS-COVER). -/
theorem callsOf_eq : ∀ nm : Nomm, callsOf nm = Total.callB nm := by
  intro nm
  induction nm with
  | n2 p q o ihp ihq =>
    cases o with
    | none => simp only [callsOf, Total.callB, ihp, ihq]
    | some x => obtain ⟨b, y⟩ := x; simp only [callsOf, Total.callB, ihp, ihq]
  | _ => simp only [callsOf, Total.callB, *]

/-- **(SURE-OF) of `+run` at the driver's final compiles is a theorem**: `SureOfDone T` (restated over `DrvAt`,
`FinEnvRead.lean`) from (SHAPE-SIM) at the compile (`simAt_member`: the `%must` sweep compile returns there with
the same way-sum, so with the same `+sure-of`, `sur_of_sum`) and (SURE-OF) of `+run-shape`. -/
theorem sureOfDone_of_stat {T : Tab} (hT : HotOK T) (htb : Total.TabOK T) (hsw : SureOfSweep (gul := gul) T) :
    SureOfDone (gul := gul) T := by
  intro scc ml c b nm r st hinl hst hrd hen hsr hd hm
  obtain ⟨order, c0, hmb, hoo, hb, hml, hc⟩ := hd
  obtain ⟨rs, hrs, hw⟩ := simAt_member hT htb hmb hoo hb hml hc hst hinl hm
  have e := sur_of_sum hrs hm hw
  rw [← e]
  exact hsw scc ml [] c b nm true rs hinl hst hrd hen hsr hrs

/-- **`env_of_run` with no hypothesis on `+run-shape` or `+run`**: (ENV) at every compile of a run of the driver
from the empty cache.  Hypotheses: `HotOK`, `CodeOK`, (CAPE-NORM), the flags of the SCC loop, (INLINE), and the
totality track's statics: `Total.TabOK T`, (L-SAME), (T-MEMBER) of every SCC of the list, (L-ORDER) of the list.
(Until run fourteen: `env_of_run_sim`, with `SimSum T`.) -/
theorem env_of_run_stat {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2)
    (hmb : ∀ so, so ∈ l → Total.Members T so.2) (hord : Total.ListOrder T l (fun _ => False))
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  env_of_run_shape (gul := gul) hT hc hn hl hf hi (sureOfDone_of_stat hT htb (sureOfSweep_of hc hn hi)) htb hsame hmb hord h

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms final_fixed
#print axioms final_need
#print axioms sureOfDone_of_stat
#print axioms env_of_run_stat
end Axioms
