import lemmas.Total.PreOptN
import lemmas.Total.PreStraight

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The steps behind the walk of the compile by arguments, one statement each (track TOT, run twenty-two, task 1)

`FinishOpt` (`PreOptN.lean`) says that the seven steps between the walk at mono `|` and the straight of `member`
take `PreOptN` to `OptOK`.  This file cuts it at the states between the steps.

**`MidN g o giv pre`**: the state `g` behind a step, entered at its block `o` with the registers `giv` given from
outside (the registers of the entry need at that step), read through the view `midView g o giv pre`: a block 0
that fills the given registers and hops to `o`, and every block of `g` with the ops `pre k` BEHIND its body
(the requests of the soft calls that are not emitted yet, `reqOps`, at the end of the head block of their call,
where `+soft-emit` puts its cuts: restated in run twenty-three; nothing behind `+soft-done`), proxies read as
their bases.  Its clauses are those of `PreOptN` on the blocks, the given registers (distinct, no proxies, below
`re-gen`, defined by no block), "the state is not dropping" (`live`, added after the first rows: `BakeMid` is
false on a dropping state, where `+add-ops` does nothing), and the four path clauses of the view.

The states and their statements, in the Hoon's order (`member`, Hoon 3551 to 3608):

| behind | state | entered at | given | `pre` | statement |
|---|---|---|---|---|---|
| `+collapse-shape`, `+coerce-lazy` | `s3` | `there.then.nex` | `ned-final` | `reqOps s3.soft` | `CoerceMid` |
| `+soft-done` | `g3` | the same | `ned-final` | none | `SoftMid` |
| the load of the baked registers | `g4` | the same | `ned.bak` | none | `BakeMid` |
| `+coerce-soft` (a pessimized shape) | `g5` | its first block | its entry need | none | `PesMid` |
| `+to-straight` | the straight | | | | `StraightN` |

`finishOpt_of_steps` (`FinishWire.lean`): `CoerceMid`, `SoftMid` and `PesMid` give `FinishOpt` (`BakeMid` and
`StraightN` are theorems: `BakeMid.lean`, `StraightMap.lean`).  The statements are at the oracle `sndOf code`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)

/-! ## The view of a state behind the walk -/

/-- **The view of the state `g` entered at `o` with `giv` given**: block 0 fills the given registers and hops to
`o`; a block of `g` has the ops `pre k` behind its body, proxies read as their bases. -/
def midView (g : Comp.Gen TM) (o : Nat) (giv : List Nat) (pre : Nat → List Pole) : BG := fun k =>
  if k = 0 then some ⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩
  else (HoonMap.get g.blocks k).map fun b =>
    ⟨b.par.map (unproxy g.cond), (b.body ++ pre k).map (renPole (unproxy g.cond)), renFin (unproxy g.cond) b.fin⟩

/-- **What a step behind the walk hands to the next one.** -/
structure MidN (g : Comp.Gen TM) (o : Nat) (giv : List Nat) (pre : Nat → List Pole) : Prop where
  /-- (local) the parameters of a block are distinct -/
  par : ∀ k b, HoonMap.get g.blocks k = some b → b.par.Nodup
  /-- (local) a two-way end passes no argument -/
  two : ∀ k b j, HoonMap.get g.blocks k = some b → twoWay b.fin = true → j ∈ getJmps b.fin → j.args = []
  /-- (local) a jump passes as many arguments as its target has parameters -/
  arity : ∀ k b j b2, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin →
    HoonMap.get g.blocks j.there = some b2 → j.args.length = b2.par.length
  /-- (local) a proxy register is only read, and the base of a proxy is no proxy -/
  proxy : (∀ k b, HoonMap.get g.blocks k = some b → ∀ r ∈ blockDefs b, HoonMap.get g.cond r = none) ∧
    ∀ k e, HoonMap.get g.cond k = some e → HoonMap.get g.cond e.1 = none
  /-- the given registers are distinct, no proxies, below `re-gen`, and no block defines one -/
  given : giv.Nodup ∧ (∀ r ∈ giv, HoonMap.get g.cond r = none ∧ r < g.re) ∧
    ∀ r ∈ giv, ∀ k b, HoonMap.get g.blocks k = some b → r ∉ blockDefs b
  /-- the entry block is a block without parameters -/
  ent : ∃ b, HoonMap.get g.blocks o = some b ∧ b.par = []
  /-- (local) the registers of the blocks and of `cond` are below `re-gen` -/
  regs : (∀ k b, HoonMap.get g.blocks k = some b → ∀ x ∈ b.par ++ blockDefs b, x < g.re) ∧
    (∀ k b, HoonMap.get g.blocks k = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ finRegs b.fin, x < g.re) ∧
    ∀ k e, HoonMap.get g.cond k = some e → k < g.re ∧ e.1 < g.re
  /-- the state is not dropping (`mode.gen` is `%run` at the `%done` compile, Hoon line 3531): `+add-ops` and
  `+soft-done` do nothing in a dropping state, so the statements of the steps are false without it -/
  live : g.drop = false
  /-- (local; run twenty-three) no jump passes a register that an op of `pre` defines (a register of the need of
  a request that is not emitted yet) -/
  args : ∀ k b j r, HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    ∀ k', unproxy g.cond r ∉ (pre k').filterMap aliasDst
  /-- (local; run twenty-three, rows first) no op of `pre` defines a given register: the registers of the need of
  a request that is not emitted yet are not of the entry need -/
  gpre : ∀ r ∈ giv, ∀ k, r ∉ (pre k).filterMap aliasDst
  /-- (paths) single assignment of the view, entered at its block 0, nothing given from outside -/
  view : GInv (fun _ => False) (midView g o giv pre) 0
  /-- (paths; run twenty-four, rows first) the source of a request that is not met yet is no parameter of a block
  at or below the head block of its call.  The cold path of `+soft-emit` passes the source as an argument of a
  jump (`atm` to `mer`), and `GInv.down` speaks of every block, reached from the entry or not. -/
  psrc : ∀ k op r z bz, op ∈ pre k → r ∈ aliasReads (renPole (unproxy g.cond) op) →
    GFrom (midView g o giv pre) k z → midView g o giv pre z = some bz → r ∉ bz.par
  /-- (local; run twenty-four, rows first) the source of a request that is not met yet is no register of the need
  of a request (of any open call): the jump of the cold path that passes the source keeps `args` -/
  rsrc : ∀ k k' op r, op ∈ pre k → r ∈ aliasReads op → unproxy g.cond r ∉ (pre k').filterMap aliasDst

/-- Reach in a graph whose blocks have the ends of the blocks of another is reach in the other. -/
theorem gFrom_same {G G' : BG} (h : ∀ k b', G' k = some b' → ∃ b0, G k = some b0 ∧ b0.fin = b'.fin) {x z : Nat}
    (hf : GFrom G' x z) : GFrom G x z := by
  induction hf with
  | refl x => exact GFrom.refl x
  | step hb hj _ ih =>
    obtain ⟨b0, hb0, hfin⟩ := h _ _ hb
    exact GFrom.step hb0 (by rw [hfin]; exact hj) ih

/-- The view of a state whose blocks have the ends and the parameters of the blocks of another state, at the same
proxies: its blocks have the ends and the parameters of the blocks of the other view. -/
theorem midView_same {g g' : Comp.Gen TM} {o : Nat} {giv : List Nat} {pre pre' : Nat → List Pole}
    (hc : g'.cond = g.cond)
    (hold : ∀ k b, HoonMap.get g'.blocks k = some b →
      ∃ b0, HoonMap.get g.blocks k = some b0 ∧ b0.fin = b.fin ∧ b0.par = b.par) :
    ∀ k b', midView g' o giv pre' k = some b' →
      ∃ b0, midView g o giv pre k = some b0 ∧ b0.fin = b'.fin ∧ b0.par = b'.par := by
  intro k b' hb'
  unfold midView at hb' ⊢
  by_cases h0 : k = 0
  · rw [if_pos h0] at hb' ⊢
    cases hb'
    exact ⟨_, rfl, rfl, rfl⟩
  · rw [if_neg h0] at hb' ⊢
    cases hg : HoonMap.get g'.blocks k with
    | none => rw [hg] at hb'; cases hb'
    | some b =>
      rw [hg] at hb'
      obtain ⟨b0, hb0, hfin, hpar⟩ := hold k b hg
      rw [hb0]
      cases hb'
      exact ⟨_, rfl, by show renFin _ _ = renFin _ _; rw [hfin, hc], by show List.map _ _ = List.map _ _; rw [hpar, hc]⟩

/-! ## The statements of the steps -/

/-- **`+collapse-shape` and `+coerce-lazy`**: `PreOptN` of what the walk hands back gives `MidN` behind
`+coerce-lazy`, entered at the block of `then.nex` with the registers of `ned-final` given and the requests of
the soft calls met at their head blocks. -/
def CoerceMid : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    MidN s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft)

/-- **`+soft-done`**: the soft calls emitted, the requests are met by their code. -/
def SoftMid : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM) (g3 : Comp.Gen TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    MidN s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) →
    softDone softEmit TreapMap.tap s3 = some g3 →
    MidN g3 nex.th.there (flattenNeed nedF) (fun _ => [])

/-- **The load of the baked registers**: the registers that `+bake-need` takes out of the entry need are loaded
at the entry block. -/
def BakeMid : Prop :=
  ∀ (g3 g4 : Comp.Gen TM) (o : Nat) (nedF : Need) (less : Sock) (bak : Need × List (Nat × Noun)),
    MidN g3 o (flattenNeed nedF) (fun _ => []) → bakeNeed nedF less = some bak →
    addOps o (bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4) →
    MidN g4 o (flattenNeed bak.1) (fun _ => [])

/-- **`+coerce-soft`** at a pessimized shape: the tries in front of the entry block. -/
def PesMid : Prop :=
  ∀ (g4 g5 : Comp.Gen TM) (o first : Nat) (ned nd : Need) (b : Bell) (rin : Option Noun) (np : NeedOrd),
    MidN g4 o (flattenNeed ned) (fun _ => []) → StraightPre g4 o →
    (∀ k bl, HoonMap.get g4.blocks k = some bl → k < g4.bo) →
    coerceSoftM b rin np ned o g4 = some ((nd, first), g5) →
    MidN g5 first (flattenNeed nd) (fun _ => [])

/-- **`+to-straight`** of an entry need that is any need. -/
def StraightN : Prop :=
  ∀ (g : Comp.Gen TM) (o : Nat) (ned : Need) (str : Straight TM),
    StraightPre g o → MidN g o (flattenNeed ned) (fun _ => []) →
    toStraightF g.cond g.blocks ned o = some str → OptOK str

end Formalization.SkaModel.Total
