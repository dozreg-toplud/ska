import lemmas.Total.OptWire
import lemmas.Total.UnaryRet
import lemmas.Glue.Entry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `PreOpt`: what the walk of `+compile-unary` hands to `+kerf` and `+to-straight` (track TOT, run twenty, 2 a)

(OPT-INV) (`OptInvX`, `OptWire.lean`) asks the input invariant `OptOK` of `+optimize` of the STRAIGHT that
`+compile-unary` returns, that is of the walk `runModel true ..`, then `+kerf`, then `+to-straight`.  This file
states the part of it that is a fact about the walk alone, on the pair `(nex, s)` that the walk hands back:

* **`PreOpt nex s`**: ONE predicate, a conjunction.  Its clauses of the first group are local to an emit site
  (`par`, `two`, `arity`, `proxy`, and since run twenty-one `regs`); `need` is a clause on the need handed back; the clauses of `view` are on
  paths and say single assignment of **the view** of `(nex, s)`.
* **The view** `preView nex s` is a block graph as a function of the label: the blocks of `s` with every proxy
  register read as its base (`unproxy cond.gen`); a block 0 that fills the registers of the sure need with
  immediates and hops to `then.nex`; and at the block of each entry of the need, the fill of the registers of that
  entry in front of the body.  It is the code of the walk "with the need met": `+kerf` puts ops with the same old
  destinations at the same places (rows `pre-kerf` of harness `t20/pre`).
* `GInv In G e`: the four path clauses (`down`, `first`, `once`, `reads`) of a function graph `G` entered at `e`,
  with the registers in `In` given from outside; at `In := (· < n)` they are `DownPar`, `DefFirst`, `DefOnceR` and
  `ReadsIn n` of `lemmas/Total/OptCarry` with `HoonMap.get bl` read as `G` and the entry `0` as `e` (`gInv_map`
  below is that reading, proved).  `GLoc G`: the clauses that are no path clauses.

What `StOK` (`lemmas/RunS/RunHop.lean`), `TermOK` (`lemmas/Total/Term.lean`) and the bundle `RunPost`
(`lemmas/Total/RetRun.lean`) already give is NOT a clause of `PreOpt`: no block at label 0, every jump target a
block, no `%lti`, the falling rank, `then.nex` a block with no argument, the entries of the need at blocks, the
registers of the need below `re-gen`.

The clause of `OptOK` that each clause serves is in the table of section 23 of the report
(`reports-2026-12-10/track-TOT.md`).  Executed: harness `t20/pre` (rows `pre-local`, `pre-view`), on every unary
compile of the D rows, with controls.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Block graphs as functions -/

/-- A block graph as a function of the label. -/
abbrev BG := Nat → Option Blob

/-- `z` is reached from `x` along jumps. -/
inductive GFrom (G : BG) : Nat → Nat → Prop
  | refl (x : Nat) : GFrom G x x
  | step {x z : Nat} {b : Blob} {j : Jmp} : G x = some b → j ∈ getJmps b.fin → GFrom G j.there z → GFrom G x z

/-- A path of blocks from `e` along jumps, the last block first. -/
inductive GPath (G : BG) (e : Nat) : List Nat → Prop
  | start : GPath G e [e]
  | step {p : List Nat} {o : Nat} {b : Blob} {j : Jmp} :
      GPath G e (o :: p) → G o = some b → j ∈ getJmps b.fin → GPath G e (j.there :: o :: p)

/-- Some block defines `r` (as a parameter or by an op). -/
def GDefd (G : BG) (r : Nat) : Prop := ∃ o b, G o = some b ∧ r ∈ blockDefs b

/-- A place that defines `r`: a parameter of block `o` (`(o, none)`) or its op `i` (`(o, some i)`). -/
def GDefSite (G : BG) (r : Nat) : Nat × Option Nat → Prop
  | (o, none) => ∃ b, G o = some b ∧ r ∈ b.par
  | (o, some i) => ∃ b op, G o = some b ∧ b.body[i]? = some op ∧ aliasDst op = some r

/-- **The four path clauses** of a graph entered at `e`, with the registers in `In` given from outside. -/
structure GInv (In : Nat → Prop) (G : BG) (e : Nat) : Prop where
  /-- (`DownPar`) no jump passes a register that is a parameter of a block at or below its target -/
  down : ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args →
    ∀ z bz, GFrom G j.there z → G z = some bz → r ∉ bz.par
  /-- (`DefFirst`) on every path from `e`, a register with a definition is read only behind a definition of it:
  a parameter of the block, an earlier op of the block, or a block earlier on the path -/
  first : ∀ o p b, GPath G e (o :: p) → G o = some b → ∀ i r, ReadAt b i r → GDefd G r →
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ ∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b'
  /-- (`DefOnceR`) the blocks reached from `e` define a register at one place -/
  once : ∀ r s s', GFrom G e s.1 → GDefSite G r s → GFrom G e s'.1 → GDefSite G r s' → s = s'
  /-- (`ReadsIn`) a register read in a block reached from `e` has a definition or is given -/
  reads : ∀ o b i r, GFrom G e o → G o = some b → ReadAt b i r → GDefd G r ∨ In r

/-- **The clauses of a graph that are no path clauses**: distinct parameters, no argument at a two-way end, the
arity of the jumps, no `%lti`, every jump target a block, a rank that falls along the jumps. -/
structure GLoc (G : BG) : Prop where
  par : ∀ o b, G o = some b → b.par.Nodup
  two : ∀ o b j, G o = some b → twoWay b.fin = true → j ∈ getJmps b.fin → j.args = []
  arity : ∀ o b j b2, G o = some b → j ∈ getJmps b.fin → G j.there = some b2 → j.args.length = b2.par.length
  nolti : ∀ o b, G o = some b → ∀ n s z o', b.fin ≠ Termin.lti n s z o'
  closed : ∀ o b j, G o = some b → j ∈ getJmps b.fin → (G j.there).isSome = true
  rank : ∃ ρ : Nat → Nat, ∀ o b j, G o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o

/-! ## The view -/

/-- The fill of a list of registers: an immediate into each. -/
def fillOps (l : List Nat) : List Pole := l.map fun x => Pole.imm (A 0) x

/-- The registers of the entries of the need at block `k`. -/
def entRegs (nex : NextL LS) (k : Nat) : List Nat :=
  (nex.laz.ents.filter fun e => e.o == k).flatMap fun e => flattenNeed e.sure.ned

/-- All the registers of the need: of its sure part, then of its entries. -/
def needRegs (nex : NextL LS) : List Nat :=
  flattenNeed nex.laz.sure.ned ++ nex.laz.ents.flatMap fun e => flattenNeed e.sure.ned

/-- **The view of `(nex, s)`**: the code of the walk with the need met (see the head of the file). -/
def preView (nex : NextL LS) (s : GenSf TM) : BG := fun k =>
  if k = 0 then some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩
  else (HoonMap.get s.g.blocks k).map fun b =>
    ⟨b.par.map (unproxy s.g.cond), fillOps (entRegs nex k) ++ b.body.map (renPole (unproxy s.g.cond)),
      renFin (unproxy s.g.cond) b.fin⟩

/-! ## `PreOpt` -/

/-- **What the walk of `+compile-unary` hands to `+kerf` and `+to-straight`** beyond what `StOK`, `TermOK` and
`RunPost` say. -/
structure PreOpt (nex : NextL LS) (s : GenSf TM) : Prop where
  /-- (local) the parameters of a block are distinct -/
  par : ∀ o b, HoonMap.get s.g.blocks o = some b → b.par.Nodup
  /-- (local) a two-way end passes no argument -/
  two : ∀ o b j, HoonMap.get s.g.blocks o = some b → twoWay b.fin = true → j ∈ getJmps b.fin → j.args = []
  /-- (local to the emit site of the jump: its target is there already) a jump passes as many arguments as its
  target has parameters -/
  arity : ∀ o b j b2, HoonMap.get s.g.blocks o = some b → j ∈ getJmps b.fin →
    HoonMap.get s.g.blocks j.there = some b2 → j.args.length = b2.par.length
  /-- (local) a proxy register is only read: no parameter and no destination of an op is one; and the base of a
  proxy is no proxy -/
  proxy : (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get s.g.cond e.1 = none
  /-- (the need handed back) its registers are distinct and none is a proxy (`nodup`, `ncond` of `Post`,
  `lemmas/RunS/RunLaw.lean`) -/
  need : (needRegs nex).Nodup ∧ ∀ r ∈ needRegs nex, HoonMap.get s.g.cond r = none
  /-- (the jump handed back) `then.nex` passes as many arguments as its target has parameters: the arity of the
  hop that `+kerf` emits -/
  th : ∀ b, HoonMap.get s.g.blocks nex.th.there = some b → nex.th.args.length = b.par.length
  /-- (local; run twenty-one) the registers of the blocks and of `cond` are below `re-gen`: the clauses `defs`,
  `uses` and `cond` of `StOK` (`lemmas/RunS/RunHop.lean`), in their form.  The step of `+kerf` needs it: the
  registers that `+kerf` takes are new to the code of the walk -/
  regs : (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ blockDefs b, x < s.g.re) ∧
    (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ finRegs b.fin, x < s.g.re) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re
  /-- (paths) single assignment of the view, entered at its block 0, nothing given from outside -/
  view : GInv (fun _ => False) (preView nex s) 0
  /-- (NEED-ONCE; the need handed back; run twenty-five, rows first) no block has a register of the need handed
  back as a parameter or as the destination of an op, reached from the entry or not: `Once` of the walk's
  invariant (`lemmas/RunS/RunLaw.lean`).  `view.once` says it of the blocks reached from block 0 only, and only
  for an entry of the need at a reached block -/
  nodef : ∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b
  /-- (CEL; local; run twenty-six, the ruling of 2026-12-23; rows of track OPT first: 0 false at 1253 end states)
  seen through `unproxy`, a `%hed` / `%tal` of a register is behind a `%cel` of it in its own body with no write
  of it between (`+kern-need`), or its block (not 0, not the entry) does not take the register as a parameter,
  writes it at no op before, and every jump into the block is the yes edge of a `%clq` of the register
  (`+mono-try-call`).  The text is track OPT's `Opt.CelLocalW s.g nex.th.there (entRegs nex)`
  (`lemmas/Opt/CelWalk.lean`, which sits above this file), word for word.  The conjunct `r ∉ entRegs nex o` of the
  second case (track OPT, 2026-12-23, ruled; rows first: `OPT celEnt` 0 false at 1253 end states, 14 of them with
  both such a split and an entry; read off `monoTryLoop`: the block of the `%hed` / `%tal` is the label of no
  entry of the need) is what lets the case pass the front that `+kern` puts before the block -/
  cel : ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    (∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) ∨
    (o ≠ 0 ∧ o ≠ nex.th.there ∧ r ∉ b.par.map (unproxy s.g.cond) ∧ r ∉ entRegs nex o ∧
      (∀ l, l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) ∧
      ∀ o' b' j, HoonMap.get s.g.blocks o' = Option.some b' → j ∈ getJmps b'.fin → j.there = o →
        ∃ s1 z w, b'.fin = Termin.clq s1 z w ∧ unproxy s.g.cond s1 = r ∧ w.there ≠ o)
  /-- (POIS-W; local; run twenty-five, from track OPT's probe, rows first) no jump of a block passes `~`: the walk
  passes registers only (at `+sect`: `sect_plain` of the walk's track); the one `~` of the code is made later, by
  `+soft-emit` at the join of a deferred `%mean`.  LAST field: its name shadows `Option.some` behind it -/
  some : ∀ o b j, HoonMap.get s.g.blocks o = Option.some b → j ∈ getJmps b.fin → Option.none ∉ j.args

/-- **"The walk gives `PreOpt`"**, the ONE statement left of (OPT-INV) for the track of the walk (RN1): under the
statics with which the walk at mono `&` is proved to return (`runBodyM_ret`), what it hands back has `PreOpt`.
Run twenty-six: at the oracle `sndOf code` of a code table, with the two static premises of FIN's `SoftPre'` in
front (`EnvStat` of the environment, strictly normal socks of the callees; `compileUnary_opt` supplies both). -/
def WalkPre : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOpt nex s1

/-! ## The path clauses of a map are those of its function -/

section
variable {bl : TM Blob}

theorem gFrom_map {x z : Nat} : GFrom (HoonMap.get bl) x z ↔ Opt.RFrom bl x z := by
  constructor
  · intro h
    induction h with
    | refl x => exact Opt.RFrom.refl x
    | step hb hj _ ih => exact Opt.RFrom.step hb hj ih
  · intro h
    induction h with
    | refl x => exact GFrom.refl x
    | step hb hj _ ih => exact GFrom.step hb hj ih

theorem gPath_map {p : List Nat} : GPath (HoonMap.get bl) 0 p ↔ TotOpt.Opt.BPath bl p := by
  constructor
  · intro h
    induction h with
    | start => exact TotOpt.Opt.BPath.start
    | step _ hb hj ih => exact TotOpt.Opt.BPath.step ih hb hj
  · intro h
    induction h with
    | start => exact GPath.start
    | step _ hb hj ih => exact GPath.step ih hb hj

theorem reach_gFrom {o : Nat} : Opt.Reach bl o ↔ GFrom (HoonMap.get bl) 0 o := by
  have tr : ∀ {x y z : Nat}, GFrom (HoonMap.get bl) x y → GFrom (HoonMap.get bl) y z →
      GFrom (HoonMap.get bl) x z := by
    intro x y z h h'
    induction h with
    | refl => exact h'
    | step hb hj _ ih => exact GFrom.step hb hj (ih h')
  constructor
  · intro h
    induction h with
    | zero => exact GFrom.refl 0
    | jump _ hb hj ih => exact tr ih (GFrom.step hb hj (GFrom.refl _))
  · intro h
    have gen : ∀ {x z : Nat}, GFrom (HoonMap.get bl) x z → Opt.Reach bl x → Opt.Reach bl z := by
      intro x z h
      induction h with
      | refl => exact id
      | step hb hj _ ih => exact fun hx => ih (Opt.Reach.jump hx hb hj)
    exact gen h Opt.Reach.zero

/-- **The four path clauses of a map**, from those of its function: `DownPar`, `DefFirst`, `DefOnceR` and
`ReadsIn n`. -/
theorem gInv_map {n : Nat} (h : GInv (· < n) (HoonMap.get bl) 0) :
    Opt.DownPar bl ∧ TotOpt.Opt.DefFirst bl ∧ TotOpt.Opt.DefOnceR bl ∧ TotOpt.ReadsIn n bl := by
  have hd : ∀ r, r ∈ TotOpt.Opt.allDefs bl → GDefd (HoonMap.get bl) r := fun r hr =>
    TotOpt.Raw.defd_iff.mp (TotOpt.Raw.mem_allDefs.mp hr)
  have hd' : ∀ r, GDefd (HoonMap.get bl) r → r ∈ TotOpt.Opt.allDefs bl := fun r hr =>
    TotOpt.Raw.mem_allDefs.mpr (TotOpt.Raw.defd_iff.mpr hr)
  refine ⟨fun y b j hb hj r hr z bz hz hbz => h.down y b j hb hj r hr z bz (gFrom_map.mpr hz) hbz,
    fun o p b hp hb i r hr hdef => h.first o p b (gPath_map.mpr hp) hb i r hr (hd r hdef),
    fun r s s' hs hsd hs' hsd' => ?_, fun o b i r ho hb hr => ?_⟩
  · refine h.once r s s' (reach_gFrom.mp hs) ?_ (reach_gFrom.mp hs') ?_
    · obtain ⟨o, i⟩ := s
      cases i <;> exact hsd
    · obtain ⟨o, i⟩ := s'
      cases i <;> exact hsd'
  · exact (h.reads o b i r (reach_gFrom.mp ho) hb hr).imp (hd' r) id

/-- **The other clauses of a map**, from those of its function: `StInv` at the labels of the map, distinct
parameters, no `%lti`. -/
theorem gLoc_map (h : GLoc (HoonMap.get bl)) (h0 : (HoonMap.get bl 0).isSome = true) :
    (∃ ρ, TotOpt.StInv ρ (Opt.MapKeys.keys bl) bl) ∧ Opt.ParNodup bl ∧ TotOpt.Opt.NoLti bl := by
  obtain ⟨ρ, hρ⟩ := h.rank
  exact ⟨⟨ρ, ⟨hρ, h.closed, h.arity, h0, h.two, fun o ho => (Opt.MapKeys.mem_keys bl o).mpr ho⟩⟩, h.par, h.nolti⟩

/-- **`OptOK` of a straight** whose blocks, read as a function, have the clauses, with its arguments given. -/
theorem optOK_of_g {s : Straight TM} (hL : GLoc (HoonMap.get s.blocks))
    (h0 : (HoonMap.get s.blocks 0).isSome = true) (hI : GInv (· < s.nargs) (HoonMap.get s.blocks) 0)
    (hcnt : Comp.countArgs s.need = some s.nargs) : OptOK s := by
  obtain ⟨⟨ρ, hS⟩, hpar, hnl⟩ := gLoc_map hL h0
  obtain ⟨hdown, hfirst, honce, hreads⟩ := gInv_map hI
  exact optOK_of_reads hS (TotOpt.Opt.totInv_iff.mpr
    ⟨hpar, Opt.downPar_passOK hdown, hS.acyclic, hdown, hfirst, hnl, honce⟩) hreads hcnt

end

end Formalization.SkaModel.Total
