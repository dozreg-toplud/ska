import lemmas.Compiler.CompShapeColNorm
import lemmas.Compiler.CompStraightRunIn

/-!
# The one-bell top with the real bake and no hypothesis on the bake

README Gaps 9.  `+to-straight` is linked on every input need
(`tsAny_holds`, `CompStraightRunIn.lean`: the renaming path, the map path
with proxies, and the map path with `run` `|` through the state `[re-gen
m]`), so the chain of `CompSccSixBake.lean` holds with `TsAny` and without
the residual of `+bake-need` being a run (`fin_gate_ts_B_any` to
`cu_gate_scc_one_six_q_B_any`, written there since track M36; until then
`tools/gen/bakeany.py` copied them here from the `_B` chain).  The top
**`cu_gate_scc_one_six_bake_all`** assumes the state nouns, `SixOk`,
`NoSelfCall` and `NoAx0` (`_fol_all` is the same statement since track N9).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The one-bell top on `SixOk` with the real bake**, nothing assumed on
`+shape-collapse`, on the bake or on `+to-straight`: the n-ary entry is
`finishLFB env nm (scOrdR p.1 cape) (Sock.mk cape DATA)`. -/
theorem cu_gate_scc_one_six_bake_all (cape : Cape) (DATA FOL CODE JETS CALLS JH NARY MONO SCCS INL SURE : Noun)
    (hnary : getF mugF (C (C cape.toNoun DATA) FOL) NARY = some (A 0)) (hnmap : IsMap mugF NARY)
    (hsmap : IsMap mugF SURE) (hcalls : NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS)
    (nm : Nomm) (INL' : Noun) (hinl : InlOK (C (C cape.toNoun DATA) FOL) CODE INL nm INL')
    (env : CallEnv) (hn : SixOk nm = true) (hax : Bake.NoAx0 nm)
    (FUNC V : Noun) (n : Nomm) (hn' : SixOk n = true) (hax' : Bake.NoAx0 n)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun) :
    nock (C cuGB (C (cuSam FUNC (setOne (C (C cape.toNoun DATA) FOL)) CODE (C JETS CALLS) JH
        (cacheN NARY MONO SCCS INL SURE)) compK)) cuGB
      = (runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF))).bind fun p =>
          (finishLFB (S := CSet) (Map := TreapMap mugF) env nm (scOrdR p.1 cape) (Sock.mk cape DATA)).bind fun st =>
            (putF mugF (C (C cape.toNoun DATA) FOL) st.toNoun NARY).bind fun NARYU =>
              (putF mugF (C (C cape.toNoun DATA) FOL) (sccSur p.1 cape).toNoun SURE).bind fun SURE' =>
                (finishLUC (S := CSet) (Map := TreapMap mugF) env n).map fun st' =>
                  C (C st'.toNoun (C (C (C (C cape.toNoun DATA) FOL) st.toNoun) (C (A 0) (A 0))))
                    (cacheN NARYU MONO SCCS INL' SURE') :=
  cu_gate_scc_one_six_q_B_any (fun _ => True) tsAny_holds cape DATA FOL CODE JETS CALLS JH NARY MONO SCCS INL SURE
    hnary hnmap hsmap hcalls nm INL' hinl env hn hax (fun nex => scOrdR nex cape)
    (scAt_R env hn hax cape (normRun_six env hn)) (fun _ _ _ => trivial) FUNC V n hn' hax'
    (fun _ _ _ _ _ _ => trivial) hgot hv

/-- `cu_gate_scc_one_six_bake_all` under its old name (it took `FolMade`, which is false of the
table's entries, and read only `NoAx0` of it: LEDGER 10.3 F10; since track N9 the statements are
equal). -/
theorem cu_gate_scc_one_six_bake_fol_all (cape : Cape)
    (DATA FOL CODE JETS CALLS JH NARY MONO SCCS INL SURE : Noun)
    (hnary : getF mugF (C (C cape.toNoun DATA) FOL) NARY = some (A 0)) (hnmap : IsMap mugF NARY)
    (hsmap : IsMap mugF SURE) (hcalls : NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS)
    (nm : Nomm) (INL' : Noun) (hinl : InlOK (C (C cape.toNoun DATA) FOL) CODE INL nm INL')
    (env : CallEnv) (hn : SixOk nm = true) (hf : Bake.NoAx0 nm)
    (FUNC V : Noun) (n : Nomm) (hn' : SixOk n = true) (hf' : Bake.NoAx0 n)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun) :
    nock (C cuGB (C (cuSam FUNC (setOne (C (C cape.toNoun DATA) FOL)) CODE (C JETS CALLS) JH
        (cacheN NARY MONO SCCS INL SURE)) compK)) cuGB
      = (runLC env Option.none nm (CGoalL.done : CGoalL CSet) [] (gen0 : Gen (TreapMap mugF))).bind fun p =>
          (finishLFB (S := CSet) (Map := TreapMap mugF) env nm (scOrdR p.1 cape) (Sock.mk cape DATA)).bind fun st =>
            (putF mugF (C (C cape.toNoun DATA) FOL) st.toNoun NARY).bind fun NARYU =>
              (putF mugF (C (C cape.toNoun DATA) FOL) (sccSur p.1 cape).toNoun SURE).bind fun SURE' =>
                (finishLUC (S := CSet) (Map := TreapMap mugF) env n).map fun st' =>
                  C (C st'.toNoun (C (C (C (C cape.toNoun DATA) FOL) st.toNoun) (C (A 0) (A 0))))
                    (cacheN NARYU MONO SCCS INL' SURE') :=
  cu_gate_scc_one_six_bake_all cape DATA FOL CODE JETS CALLS JH NARY MONO SCCS INL SURE hnary hnmap hsmap hcalls nm
    INL' hinl env hn hf FUNC V n hn' hf' hgot hv

/-- `%m01` of `tools/hoon/bakedump.hoon`: `[[0 2] [0 6] [0 7]]` on the bell
`[[| [& |]] [0 7 0]]` (the middle of the subject known, `7`). -/
def m01Nomm : Nomm := Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))

/-- The cape `[| [& |]]`. -/
def capeM01 : Cape := Cape.cell Cape.no (Cape.cell Cape.yes Cape.no)

/- The model's final pass of `m01Nomm` (over `LS`, `FM`, in the environment
of the dumps): the `ord` is `[%this [%this %this]]`, the registers `[5 6 7]`;
`+bake-need` bakes the middle one and leaves `[5 7]`, not a run, so
`+to-straight` takes the map path with `run` `|` (`tsr_at`). -/
#guard ((runLC (S := LS) (Map := FM) envR Option.none m01Nomm (CGoalL.done : CGoalL LS) [] gen0).bind fun p =>
    (shapeCol 64 p.1.laz capeM01).bind fun ord => (needOrdAllocRegs ord p.2).map fun q =>
      let b := bakeNeed q.1 (Sock.mk capeM01 (C (A 0) (C (A 7) (A 0))))
      (ord, b.2.length, flattenNeed q.1, flattenNeed b.1, isRun (flattenNeed b.1) ((flattenNeed b.1).headD 0) 0))
  = some (NeedOrd.pair NeedOrd.this (NeedOrd.pair NeedOrd.this NeedOrd.this), 1, [5, 6, 7], [5, 7], false)

/- The n-ary entry of the model with the bake succeeds there with two
arguments. -/
#guard ((runLC (S := LS) (Map := FM) envR Option.none m01Nomm (CGoalL.done : CGoalL LS) [] gen0).bind fun p =>
    (finishLFB (S := LS) (Map := FM) envR m01Nomm ((shapeCol 64 p.1.laz capeM01).getD NeedOrd.none)
      (Sock.mk capeM01 (C (A 0) (C (A 7) (A 0))))).map fun st => st.nargs) = some 2

/-- **The top with the real bake on `%m01`** (a known middle, whose residual
is not a run): `m01Nomm` as the SCC's nomm and as the code's nomm, with no
hypothesis but the state nouns. -/
example (FOL CODE JETS CALLS JH NARY MONO SCCS INL SURE : Noun)
    (hnary : getF mugF (C (C capeM01.toNoun (C (A 0) (C (A 7) (A 0)))) FOL) NARY = some (A 0))
    (hnmap : IsMap mugF NARY) (hsmap : IsMap mugF SURE)
    (hcalls : NoSelfCall (C (C capeM01.toNoun (C (A 0) (C (A 7) (A 0)))) FOL) CALLS) (INL' : Noun)
    (hinl : InlOK (C (C capeM01.toNoun (C (A 0) (C (A 7) (A 0)))) FOL) CODE INL m01Nomm INL') (env : CallEnv)
    (FUNC V : Noun) (hgot : getF mugF FUNC CODE = some (C (A 0) V))
    (hv : slot? 2 V = some m01Nomm.toNoun) :=
  cu_gate_scc_one_six_bake_all capeM01 (C (A 0) (C (A 7) (A 0))) FOL CODE JETS CALLS JH NARY MONO SCCS INL SURE
    hnary hnmap hsmap hcalls _ INL' hinl env rfl (by simp [m01Nomm, Bake.NoAx0]) FUNC V m01Nomm rfl
    (by simp [m01Nomm, Bake.NoAx0]) hgot hv

end Compiler
end Formalization
