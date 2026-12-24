import lemmas.Opt.FlatMid
import lemmas.Total.FinishWire
import lemmas.Total.NaryWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The poison certificate of a compile by arguments, from the steps of the finish (track OPT, run one)

The finish of `member` behind the walk is `+collapse-shape`, `+coerce-lazy`, `+soft-done`, the load of the baked
registers, `+coerce-soft` (at a pessimized shape only) and `+to-straight` (`Total.finishS_parts`).  `FlatMid`
(`FlatMid.lean`) is the flat poison certificate of a mid-state, over the totality track's view `midView`.

* **`flatMid_of_some`**: a state none of whose jumps passes `~` has `FlatMid` at the empty set, at any view.
* **`coerce_some`**, **`coerceFlat`** (theorems): no jump passes `~` behind `+collapse-shape` and `+coerce-lazy`,
  so `FlatMid` there at the empty set, from the clause `some` of `PreOptN` (no jump passes `~` at the end of the
  walk): `+collapse-shape` only allocates registers (`OnlyRe`) and
  `+coerce-lazy` makes no block and keeps every end (`Total.FinS.coerceLazyLS`).
* **`RumOK V R`**: the clause of `+soft-done`, per block of the view.  `R` is the set of the registers `rum` (the
  parameter of the join of a deferred `%mean`, `softEmitMean`).  One clause per EDGE: (`none_arg`) an argument `~`
  goes into a parameter of `R`.  Four clauses per BLOCK, each about the block alone: (`no_arg`) no jump of the
  block passes a register of `R`; (`no_mov`) no `%mov` of the block has its source in `R`; (`no_read`), (`no_fin`)
  no op and no end of the block really reads a register of `R` (`Path.poleReads`, `Path.finReads`: the keyed
  `%hde` that pops the frame of `rum` is no real read, see below).
* **`poisFlatV_of_rum`**: `RumOK V R → PoisFlatV V R`; so `FlatMid` behind `+soft-done` (`flatMid_of_rum`).
* `SoftRum` (NAMED, NOT PROVED; the fold over the blocks `+soft-emit` emits is the totality track's, with its
  `SoftMid`): behind `+soft-done` the view has `RumOK` at some `R`.  Stated at the states the compile reaches,
  with the hypotheses of `SoftMid` and the start fact of the fold, "no jump passes `~`" in front of `+soft-done`
  (`coerce_some`).
* `PesFlat` (NAMED, NOT PROVED): `+coerce-soft` keeps `FlatMid`, with the hypotheses of `PesMid`.
* **`memberQ_pois`**: under `WalkPreN`, the totality track's three open steps (`CoerceMid`, `SoftMid`, `PesMid`,
  which give `MidN` at each state) and the two statements above, every compile by arguments gives a straight with
  a poison certificate: `MemberQ fun _ s => ∃ W, Glue.PoisAnn (HoonMap.get s.blocks) W`, the form the totality
  track's `NaryWire.lean` carries through the driver for any predicate.

**Why the keyed `%hde` is no read.**  The executor's step of an op is `Comp.localPole`
(`lemmas/Run/Model/Ska/Interp.lean`); at `Pole.hde n _ _` it is `popTrace` of the trace alone, the register is not
looked up (`read` is not called), while `%hdp` reads its register.  `Path.poleReads` lists the registers whose
`read` an op does (`Path.execPole_poison`: a register of `poleReads` that holds nothing makes the op crash), and
the consumer of the certificate, `Glue.entryOK_ofK` (`lemmas/Glue/EntryPathD.lean`), is proved against that
executor with `poleReads` as written.

Executed (2026-12-23, 25 sets, 2425 members, on `midL`): `OPT flatMid` 0 false behind `+coerce-lazy` (with the
request ops), behind `+soft-done` and at the state `+to-straight` takes; `Z` empty at all behind `+coerce-lazy`,
non-empty at 127 behind `+soft-done`; the control (a keyed `%hde` read as a read) false at exactly those 127.
The rows of `RumOK` per block: see the report of the track.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-- **A state none of whose jumps passes `~` has the flat certificate at the empty set**, at any view. -/
theorem flatMid_of_some {g : Comp.Gen TM}
    (h : ∀ k b j, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args)
    (o : Nat) (giv : List Nat) (pre : Nat → List Pole) : FlatMid g o giv pre := by
  refine ⟨fun _ => False, ?_, fun _ _ _ _ _ _ _ _ _ hz => hz, fun _ _ _ _ _ _ _ hz => hz, fun _ _ _ _ _ hz => hz⟩
  intro o1 b j bt a hb hj hbt ha hz
  rcases hz with h0 | ⟨_, _, hf⟩
  · have hn : Option.none ∈ j.args := h0 ▸ (List.of_mem_zip ha).2
    unfold midView at hb
    by_cases k0 : o1 = 0
    · rw [if_pos k0] at hb
      cases hb
      simp only [getJmps, List.mem_singleton] at hj
      subst hj
      cases hn
    · rw [if_neg k0] at hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hj1 : j ∈ (getJmps c.fin).map (renJmp (unproxy g.cond)) := by rw [← getJmps_renFin]; exact hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj1
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (show Option.none ∈ j0.args.map (Option.map (unproxy g.cond)) from hn)
      cases x with
      | none => exact h o1 c j0 hc hj0 hx
      | some y => cases e
  · exact hf

/-- **`+collapse-shape` and `+coerce-lazy` keep "no jump passes `~`"**, the clause `some` of `PreOptN`. -/
theorem coerce_some {nex : NextL LS} {s1 : GenSf TM} {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hP : PreOptN nex s1) (hre : OnlyRe s1.g g2)
    (h3 : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3)) :
    ∀ k b j, HoonMap.get s3.g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args := by
  intro k b j hb hj
  have hk := (FinS.coerceLazyLS nedF cape nex.th.there nex.laz _ () s3 h3) k
  obtain ⟨n, -, rfl⟩ := hre
  rw [hb] at hk
  have hk' : some b.fin = (HoonMap.get s1.g.blocks k).map (·.fin) := hk
  cases hb1 : HoonMap.get s1.g.blocks k with
  | none => rw [hb1] at hk'; cases hk'
  | some b1 =>
    rw [hb1] at hk'
    have e : b.fin = b1.fin := Option.some.inj hk'
    exact hP.some k b1 j hb1 (e ▸ hj)

/-- **`FlatMid` behind `+coerce-lazy`**, at the empty set and at any view (the request ops too). -/
theorem coerceFlat {nex : NextL LS} {s1 : GenSf TM} {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hP : PreOptN nex s1) (hre : OnlyRe s1.g g2)
    (h3 : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3))
    (o : Nat) (giv : List Nat) (pre : Nat → List Pole) : FlatMid s3.g o giv pre :=
  flatMid_of_some (coerce_some hP hre h3) o giv pre

/-- **The clause of `+soft-done`, per block of the view**: `R` holds the registers `rum`. -/
structure RumOK (V : Nat → Option Blob) (R : Nat → Prop) : Prop where
  /-- (per edge) an argument `~` goes into a parameter of `R` -/
  none_arg : ∀ o b j bt a, V o = some b → j ∈ getJmps b.fin → V j.there = some bt → a ∈ bt.par.zip j.args →
    a.2 = Option.none → R a.1
  /-- (per block) no jump of the block passes a register of `R` -/
  no_arg : ∀ o b j r, V o = some b → j ∈ getJmps b.fin → some r ∈ j.args → ¬ R r
  /-- (per block) no `%mov` of the block has its source in `R` -/
  no_mov : ∀ o b q s, V o = some b → q ∈ b.body → movSrc q = some s → ¬ R s
  /-- (per block) no op of the block really reads a register of `R` -/
  no_read : ∀ o b p r, V o = some b → p ∈ b.body → r ∈ poleReads (A 1) p → ¬ R r
  /-- (per block) the end of the block really reads no register of `R` -/
  no_fin : ∀ o b r, V o = some b → r ∈ finReads b.fin → ¬ R r

/-- **The clause per block gives the flat certificate**, at the same set. -/
theorem poisFlatV_of_rum {V : Nat → Option Blob} {R : Nat → Prop} (h : RumOK V R) : PoisFlatV V R where
  pass := fun o b j bt a hb hj hbt ha hz => by
    rcases hz with h0 | ⟨r, hr, hR⟩
    · exact h.none_arg o b j bt a hb hj hbt ha h0
    · exact absurd hR (h.no_arg o b j r hb hj (hr ▸ (List.of_mem_zip ha).2))
  mov := fun o b q s d hb hq hs _ hz => absurd hz (h.no_mov o b q s hb hq hs)
  body := h.no_read
  fin := h.no_fin

theorem flatMid_of_rum {g : Comp.Gen TM} {o : Nat} {giv : List Nat} {pre : Nat → List Pole} {R : Nat → Prop}
    (h : RumOK (midView g o giv pre) R) : FlatMid g o giv pre := ⟨R, poisFlatV_of_rum h⟩

/-- **`+soft-done` gives the clause per block** (NAMED, NOT PROVED: the fold over the blocks `+soft-emit` emits
is the totality track's, with its `SoftMid`, whose hypotheses these are). -/
def SoftRum : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM) (g3 : Comp.Gen TM),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    MidN s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) →
    (∀ k b j, HoonMap.get s3.g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args) →
    softDone softEmit TreapMap.tap s3 = some g3 →
    ∃ R : Nat → Prop, RumOK (midView g3 nex.th.there (flattenNeed nedF) (fun _ => [])) R

/-- **`+coerce-soft` keeps `FlatMid`** (NAMED, NOT PROVED; the hypotheses of the totality track's `PesMid`). -/
def PesFlat : Prop :=
  ∀ (g4 g5 : Comp.Gen TM) (o first : Nat) (ned nd : Need) (b : Bell) (rin : Option Noun) (np : NeedOrd),
    MidN g4 o (flattenNeed ned) (fun _ => []) → StraightPre g4 o →
    (∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo) →
    FlatMid g4 o (flattenNeed ned) (fun _ => []) →
    coerceSoftM b rin np ned o g4 = some ((nd, first), g5) →
    FlatMid g5 first (flattenNeed nd) (fun _ => [])

/-- **Every compile by arguments gives a straight with a poison certificate**, from "the walk gives `PreOptN`",
the totality track's three open steps and the two statements above. -/
theorem memberQ_pois (hW : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSR : SoftRum)
    (hPF : PesFlat) : MemberQ (fun _ s => ∃ W, PoisAnn (HoonMap.get s.blocks) W) := by
  intro env code b nm keep was prev out hes hno hso hh hc hx hprev hmem
  obtain ⟨nex0, s10, hw⟩ := memberDone_walk hmem
  have hpre := hW env code nm nex0 s10 hes hno hso hh hc hx hw
  cases hbl : b.less with
  | void =>
    unfold memberDone at hmem
    rw [hbl] at hmem
    cases hmem
  | mk cape dat =>
    obtain ⟨nex', s1', nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
      memberRes_ret hso hh hc hx cape dat
    rw [hw] at hrun
    cases hrun
    obtain ⟨pes, hfin, hpes⟩ := memberDone_str hbl hres hmem
    obtain ⟨s3, g3, g4, h3, hs, h4, h5⟩ := finishS_parts hfin
    have M3 := hC env code nm nex0 s10 cape nedF g2 s3 hes hno hso hh hc hx hw hpre hcol h3
    have M4 := hS env code nm nex0 s10 cape nedF g2 s3 g3 hes hno hso hh hc hx hw hpre hcol h3 M3 hs
    have M5 := bakeMid g3 g4 nex0.th.there nedF (Sock.mk cape dat) bak M4 hbak h4
    obtain ⟨R, hR⟩ := hSR env code nm nex0 s10 cape nedF g2 s3 g3 hes hno hso hh hc hx hw hpre hcol h3 M3
      (coerce_some hpre ho h3) hs
    have F4 : FlatMid g3 nex0.th.there (flattenNeed nedF) (fun _ => []) := flatMid_of_rum hR
    obtain ⟨be, hbe, -⟩ := M4.ent
    have F5 : FlatMid g4 nex0.th.there (flattenNeed bak.1) (fun _ => []) := flatMid_bake M4.live hbe h4 F4
    have sp3 : StraightPre g3 nex0.th.there := tailStraight_ofS hso hh hc hx hres h3 hs
    have sp4 : StraightPre g4 nex0.th.there := sp3.keep (addOps_gkeep h4)
    cases pes with
    | none => exact flatMid_straight sp4 M5 F5 h5
    | some np =>
      obtain ⟨p, hpp, hk⟩ := hpes np rfl
      have lab3 := pesLab_of hso hh hc hx hres h3 hs
      have lab4 : ∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo := by
        intro k bl hb4
        obtain ⟨b0, hb0, -⟩ := (addOps_gkeep h4).old k bl hb4
        rw [(addOps_bo_re h4).1]
        exact lab3 k b0 hb0
      have hWp : PesW np bak.1 := msgOrdKept_pesW bak.1 p cape np (bakeNeed_norm hbak) (hprev p hpp) hk
      obtain ⟨o5, g5, e5, sp5, -⟩ := coerceSoftM_pes sp4 lab4 hWp nb (fun x hx => (M5.given.2.1 x hx).2) b
        (by rw [hbl]; intro e; cases e) (env.ring b)
      obtain ⟨nd5, first⟩ := o5
      have h5' : (coerceSoftM b (env.ring b) np bak.1 nex0.th.there g4).bind (fun (x : (Need × Nat) × Comp.Gen TM) =>
          toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some out.str := h5
      rw [e5] at h5'
      have M6 := hP g4 g5 nex0.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 e5
      exact flatMid_straight sp5 M6 (hPF g4 g5 nex0.th.there first bak.1 nd5 b (env.ring b) np M5 sp4 lab4 F5 e5) h5'

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.coerceFlat
#check @Formalization.SkaModel.Opt.poisFlatV_of_rum
#check @Formalization.SkaModel.Opt.memberQ_pois
#print axioms Formalization.SkaModel.Opt.flatMid_of_some
#print axioms Formalization.SkaModel.Opt.coerce_some
#print axioms Formalization.SkaModel.Opt.coerceFlat
#print axioms Formalization.SkaModel.Opt.poisFlatV_of_rum
#print axioms Formalization.SkaModel.Opt.memberQ_pois
