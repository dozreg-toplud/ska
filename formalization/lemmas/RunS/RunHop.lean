import lemmas.RunS.RunShapeDef
import lemmas.RunS.RunEntDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of an emitted hop block (track RN1, 2026-12-10)

`=^  o  gen  (emit ~ ~ %hop t)` is the first line of `+copy` (Hoon line 6329), of `+kerf` (5080), of `+split`
and `+into`, and the two blocks `yes` and `nuh` of the `%6` case under `%done` and `%pick` (4263, 4264) are made
by it.

* `StOK s`: the state emits code (`mode.gen` is `%run`, Hoon line 4415), every label and every jump target of
  its blocks is below `bo-gen`, the blocks do not jump in a circle, and the registers of the blocks and of `cond`
  are below `re-gen`.  The premise `stateOK` of the laws of `lemmas/Run` has the labels and the registers only;
  (RUN) is false without the rest (report of track RN1, section 4).
* `emitS`: the state after `+emit` of a block.
* `Run_emit_hop`: the run from the new block `o` is the requests at `o`, honoured on the store, then the run of
  the old state from the target, with the requests at `o` gone: a request at `o` that cannot be honoured is a
  crash with the trace of the world.
* `StOK_emit`: `StOK` after `+emit`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- Two nodes of the subject of a callee are apart: one of them is no node (0: no part of the noun is the
callee's), or none of the two holds the other. -/
def NApart (a b : Nat) : Prop := a = 0 ∨ b = 0 ∨ (¬ under a b ∧ ¬ under b a)

theorem NApart.symm {a b : Nat} (h : NApart a b) : NApart b a := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- **(NODES)**, the place face of (PIECE) (SPEC-SOFT section 4; OURS, decided by the coordinator on 2026-12-16):
two live soft labels of one call name parts of the callee's subject of which none holds the other.  So two
failing tries of two entries of one call are never at the same node (`nodes_tries` of `RunSoftRun.lean`), and
`RunS`, which reads the tries by node, does not depend on the order of the requests at the labels of a call.
A clause of `SoftDom`, so of `StOK`, since 2026-12-16 (Fable 5.2); proved at every arm that names a label:
`+soft-bond` (line 5257: the first label of a new call), `+soft-from` (5330: the same node under a new name),
`+soft-split` (5356) and `+soft-into` (5372: the places that `+soft-rel`, line 5292, gives the pieces of one
label are apart and inside the place of the label); the arms that retire a label (`+kern`, `+lerf`, `+mede`,
`+collapse-lazy-atom` at a soft entry) keep it.  Executed first: harness H18, row `stNodes`. -/
def NodesOK (sofp : TM SoftPart) : Prop :=
  ∀ l1 l2 p1 p2, HoonMap.get sofp l1 = some p1 → HoonMap.get sofp l2 = some p2 → l1 ≠ l2 → p1.o = p2.o →
    NApart p1.node p2.node

/-- (NODES) of fewer labels. -/
theorem NodesOK.sub {M M' : TM SoftPart} (h : NodesOK M)
    (hs : ∀ l p, HoonMap.get M' l = some p → HoonMap.get M l = some p) : NodesOK M' :=
  fun l1 l2 p1 p2 h1 h2 hne ho => h l1 l2 p1 p2 (hs l1 p1 h1) (hs l2 p2 h2) hne ho

/-- (NODES) after a label is retired (`+soft-end`, Hoon line 5283). -/
theorem NodesOK.del {M : TM SoftPart} (h : NodesOK M) (l : Nat) : NodesOK (HoonMap.del M l) :=
  h.sub (fun x p hx => by
    rw [HoonMap.get_del] at hx
    split at hx
    · cases hx
    · exact hx)

/-- (NODES) after a label is named (`+soft-name`, Hoon line 5274) for a part that is apart from the parts of the
other labels of its call. -/
theorem NodesOK.put {M : TM SoftPart} (h : NodesOK M) (n : Nat) (q : SoftPart)
    (hq : ∀ l p, l ≠ n → HoonMap.get M l = some p → p.o = q.o → NApart q.node p.node) :
    NodesOK (HoonMap.put M n q) := by
  intro l1 l2 p1 p2 h1 h2 hne ho
  rw [HoonMap.get_put] at h1 h2
  by_cases e1 : l1 = n
  · rw [if_pos e1] at h1
    have e2 : l2 ≠ n := fun e => hne (e1.trans e.symm)
    rw [if_neg e2] at h2
    cases h1
    exact hq l2 p2 e2 h2 ho.symm
  · rw [if_neg e1] at h1
    by_cases e2 : l2 = n
    · rw [if_pos e2] at h2
      cases h2
      exact (hq l1 p1 e1 h1 ho).symm
    · rw [if_neg e2] at h2
      exact h l1 l2 p1 p2 h1 h2 hne ho

/-- (NODES) with no label alive. -/
theorem NodesOK.ofNone {M : TM SoftPart} (h : ∀ l, HoonMap.get M l = none) : NodesOK M :=
  fun l1 _ p1 _ h1 _ _ _ => by rw [h l1] at h1; cases h1

/-- An op that cannot crash on defined operands and calls nothing (`pureOp38` of harness H38, row
`eSubjPure`).  (Here since the thirty-fifth Fable run, for the clause `bpure` of `CallShape`; it was in
`RunSoftCover.lean`.) -/
def pureOp : Pole → Bool
  | Pole.imm _ _ => true
  | Pole.mov _ _ => true
  | Pole.con _ _ _ => true
  | _ => false

theorem pureOp_ren (u : Nat → Nat) (p : Pole) : pureOp (renPole u p) = pureOp p := by cases p <;> rfl

/-- The call op of `plain` of a call (kind 0), as `+soft-bond` and `+soft-emit` write it: the callee on the
registers `v` of its need, the product into `d`.  (Here since the thirtieth Fable run, for the clause `plain0` of
`CallShape`; it was in `RunSoftEmitFree0.lean`.) -/
def softCallP (c : SoftCall) (v : List Nat) (d : Nat) : Pole :=
  match c.key with
  | some k => Pole.cam c.b v d k
  | Option.none => callOpR c.b c.rin Option.none Option.none v d

/-- The sure need holds no `%lax` (`+sure-of` makes none).  The same function as `ordNoLax` of `RunDirect.lean`,
which is above this file; here since the twenty-first Fable run, as a clause of `CallShape`. -/
def sureNoLax : NeedOrd → Bool
  | NeedOrd.pair h t => sureNoLax h && sureNoLax t
  | NeedOrd.both h t => sureNoLax h && sureNoLax t
  | NeedOrd.lax _ _ => false
  | NeedOrd.none => true
  | NeedOrd.this => true

/-- **(SHAPE)** of one open soft call (track RN1, Fable 5.2, 2026-12-17; decided by the coordinator after the
sixteenth run: the shape clauses that (SOFT-EMIT) reads become a state invariant).  `+soft-bond` (Hoon lines 5257
to 5268) emits `last`, the block of the bond and the head, each `[~ ~ %hop ~ next]`, and tags the block of the bond
alone; `+add-ops` changes the body of a block only; `+insert-hop` cuts a tagged block that is no block of a bond.
So, of the record `c` at the block `o` of its bond:

* `head`: the head is `[~ * %hop ~ o]` (what `+soft-emit`, line 5436, asserts with `?>`);
* `bond`: the block of the bond is `[~ * %hop ~ last]`;
* `last`: `last` is `[~ * %hop ~ plain]`;
* `htag`, `ltag`: the head and `last` have no tag (so `+insert-hop`, which cuts a tagged block, cuts neither);
* `nodup`, `nprox`: no register is twice in the callee's need, and none of them is a proxy;
* `nolax`, `bell` (twenty-first Fable run, decided by the coordinator after the twentieth): the sure need of the
  record holds no `%lax` ((SUR-NOLAX): `sur` is `+callee-sure` of the bell, made by `+sure-of`, or `[%none ~]`),
  and the sock of the callee is not `%void`.  Facts of the record alone, set where the call is born
  (`StOK_bornS`), from `EnvOK.surNoLax`, `EnvOK.bell` and the premise of the `%mean` case.  Executed first:
  harness H37, rows `eSurNoLax`, `eSurBell`: 74,930 open calls, 0 false.

Executed first in this form: harness H34, rows `eShHead`, `eShBond`, `eShLast`, `eShHeadNoTag`, `eShLastNoTag`,
`eShNedNodup`, `eShNedNoProxy`: 59,627 states with an open call, 0 false.  NOT in the invariant: that the body of
`last` is empty (row `eShLastBody`, 0 false; it needs, at every `+add-ops`, that the block is no `last`), and the
clauses about the recorded requests and about who names the registers (`eReqNodup`, `eNoProxy` of the requests,
`eSrc`, `eSrcBond`, `eUseX`): they are facts of the needs in flight, not of the state alone. -/
structure CallShape (g : Gen TM) (o : Nat) (c : SoftCall) : Prop where
  head : ∃ b, HoonMap.get g.blocks c.head = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 o)
  bond : ∃ b, HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 c.last)
  last : ∃ b, HoonMap.get g.blocks c.last = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 c.plain)
  htag : HoonMap.get g.tags c.head = none
  ltag : HoonMap.get g.tags c.last = none
  nodup : (flattenNeed c.ned).Nodup
  nprox : ∀ r ∈ flattenNeed c.ned, HoonMap.get g.cond r = none
  nolax : sureNoLax c.sur = true
  bell : c.b.less ≠ Sock.void
  /-- (PLAIN0), since the thirtieth Fable run (R3 of the finish track's `RunLeaves`): `plain` of a call of kind 0
  is exactly the block of the call op on the registers of the callee's need that hops to `out`: no op is ever put
  in front of it.  Executed: harness H53, row `sPlain0` (98,810 open calls of kind 0 at 587,713 sub-runs, 0
  false). -/
  plain0 : c.kin = 0 → HoonMap.get g.blocks c.plain =
    some ⟨[], [softCallP c (flattenNeed c.ned) c.pro], Termin.hop (jmp0 c.out)⟩
  /-- (KIN), since the thirty-fifth Fable run (2026-12-21): the kind of a record is 0 (a call), 1 (a tail call)
  or 2 (a deferred `%mean`).  Executed: harness H74, row `sKin`. -/
  kin : c.kin ≤ 2
  /-- (POS), since the thirty-fifth Fable run: `+soft-bond` emits `last`, the block of the bond and the head
  right behind the block of the call, so `plain`, `last`, the block of the bond and the head are four labels in
  a row.  Executed: harness H74, row `sPos`. -/
  pos : c.plain + 2 = o ∧ c.last + 1 = o ∧ c.head = o + 1
  /-- (K2-AUX), since the thirty-fifth Fable run: a deferred `%mean` records its epilogue, a label below its
  `plain` (`+emit` gave it before the hinted formula was compiled).  Executed: harness H74, rows `sK2Aux`,
  `sOwnLNodup`. -/
  aux2 : c.kin = 2 → ∃ ep body, c.aux = some (ep, body) ∧ ep < c.plain
  /-- (PRO-NP), since the thirty-fifth Fable run: the product of a call is no proxy.  Executed: harness H74, row
  `sProNP`. -/
  pronp : c.kin = 0 → HoonMap.get g.cond c.pro = none
  /-- (PLAIN2), since the thirty-fifth Fable run: `plain` of a deferred `%mean` (the prologue block) hops to
  where the call goes on; it has no tag (`+meet-lax` cuts only a tagged block), so it keeps its terminator.
  Executed: harness H74, row `sK2PlainHop`. -/
  plain2 : c.kin = 2 → ∃ b, HoonMap.get g.blocks c.plain = some b ∧ b.fin = Termin.hop (jmp0 c.out)
  ptag : c.kin = 2 → HoonMap.get g.tags c.plain = none
  /-- (BOND-PURE), since the thirty-fifth Fable run: the body of the block of the bond holds only `%imm`,
  `%mov` and `%con` (the ops that `+soft-bond`, `+coerce-lazy` and `+lax-open` put there; every other step
  puts its ops in front of a block that is no block of a bond).  Executed: harness H74, row `sBondPure`. -/
  bpure : ∀ b, HoonMap.get g.blocks o = some b → ∀ p ∈ b.body, pureOp p = true
  /-- (PLAIN1), since the fortieth Fable run (2026-12-22), asked by the totality track: `plain` of a tail call
  (kind 1) is exactly the block that `+soft-bond` was handed: no parameter, no op, and the jump to the callee
  on the registers of the callee's need (`jumpOpR`, no pessimized call).  Nothing is ever put in front of it:
  `plain` of an open call is the target of no goal ((OWN)).  Executed by the totality track: 19 sets, at the
  states behind `+coerce-lazy` and behind each `+soft-emit`, every open call of kind 1, 0 false. -/
  plain1 : c.kin = 1 → HoonMap.get g.blocks c.plain =
    some ⟨[], [], jumpOpR c.b c.rin Option.none (flattenNeed c.ned)⟩
  /-- (PLAIN2X), since the fortieth Fable run (2026-12-22), asked by the totality track for the `%mean` step of
  `+soft-emit`: `plain` of a deferred `%mean` (kind 2) is exactly the prologue block that `$` emitted and
  `+soft-new` recorded (Hoon lines 4329 and 4337 to 4340): no parameter, the one op `[%hmp b v body]` on the
  registers of the callee's need, and the hop to where the call goes on.  Nothing is ever put in front of it, as
  at kinds 0 and 1 ((OWN)).  The prologue of a constant, `[%hcp n body]`, is never `plain` of an open call:
  there the need is `[%none ~]`, `+sound` of it is `&` in the Hoon, and for a general `snd` the model run fails
  at `+soft-bond` of an empty need (`softBond_empty`).  Executed by the totality track: 19 sets, 0 false. -/
  plain2x : c.kin = 2 → ∀ ep body, c.aux = some (ep, body) → HoonMap.get g.blocks c.plain =
    some ⟨[], [Pole.hmp c.b (flattenNeed c.ned) body], Termin.hop (jmp0 c.out)⟩
  /-- (LAST-EMPTY), since the forty-first Fable run (2026-12-22), for the return of `+soft-emit` (`hopOf e.last
  false` asserts it): the block `last` of an open call is exactly the block that `+soft-bond` emitted, no
  parameter, no op, the hop to `plain`.  No op is ever put in front of it: `last` of an open call is the target
  of no goal ((OWN)).  It contains the clause `last`.  Executed: harness H34 and later, row `eShLastBody`
  (562,740 open calls on the recorded sets of H79, 0 false). -/
  lastE : HoonMap.get g.blocks c.last = some ⟨[], [], Termin.hop (jmp0 c.plain)⟩
  /-- (NED-NOLAX-2), since the forty-third Fable run (2026-12-23), for the return of `+soft-emit` (`RetPre.nolax`;
  until the finish track's run twenty-three the field `nolax2` of its `RetGap`, a structure that is gone): the need in the record of a deferred `%mean` holds no
  `%lax`.  At the kinds 0 and 1 the need is the callee's need of the table (`EnvStat.nolax`); at the kind 2 it is
  the need that the walk of the hinted formula handed back, which `$` records only when it holds no `%lax`. -/
  nolax2 : c.kin = 2 → noLax c.ned = true
  /-- (EPI-SHAPE), since the forty-fifth Fable run (2026-12-23), for the return of `+soft-emit` (the facts of the
  epilogue in `RetPre.k2`; until the finish track's run twenty-three the field `epi` of its `RetGap`, word for word): the epilogue of a deferred `%mean` is a block without
  parameters that ends in a hop, and its last op is the `%hme` that `$` put there when it emitted the block
  (`[~ [%hme ..]~ %hop nex]`).  Every later step puts its ops IN FRONT of an old block (`+add-ops`), and
  `+insert-hop`, the one writer that does not, cuts a tagged block (`etag`).  Executed: harness H83, rows
  `sEpiPar`, `sEpiHop`, `sEpiHme` (27,014 states with a record of kind 2 on the recorded sets, 400 on e4, 47,520
  on e5, 0 false). -/
  epi : c.kin = 2 → ∀ ep body, c.aux = some (ep, body) →
    ∃ b : Blob, HoonMap.get g.blocks ep = some b ∧ b.par = [] ∧ hopJmp b.fin ≠ Option.none ∧
      b.body.getLast?.map Pole.isHme = some true
  /-- (EPI-TAG), since the forty-fifth Fable run: the epilogue of a deferred `%mean` has no tag (`+emit` gave its
  label and `$` tags none), so `+meet-lax` never cuts it.  Executed: harness H83, row `sEpiTag`, 0 false. -/
  etag : c.kin = 2 → ∀ ep body, c.aux = some (ep, body) → HoonMap.get g.tags ep = none

/-- A block keeps (EPI-SHAPE) when ops are put in front of it. -/
theorem epi_front {b : Blob} (K : List Pole) (hp : b.par = []) (hf : hopJmp b.fin ≠ Option.none)
    (hl : b.body.getLast?.map Pole.isHme = some true) :
    (⟨b.par, K ++ b.body, b.fin⟩ : Blob).par = [] ∧ hopJmp (⟨b.par, K ++ b.body, b.fin⟩ : Blob).fin ≠ Option.none ∧
      (⟨b.par, K ++ b.body, b.fin⟩ : Blob).body.getLast?.map Pole.isHme = some true := by
  refine ⟨hp, hf, ?_⟩
  show (K ++ b.body).getLast?.map Pole.isHme = some true
  rw [List.getLast?_append]
  cases h : b.body.getLast? with
  | none => rw [h] at hl; cases hl
  | some x => rw [h] at hl; exact hl

theorem isHme_ren (u : Nat → Nat) (p : Pole) : Pole.isHme (renPole u p) = Pole.isHme p := by cases p <;> rfl

/-- (EPI-SHAPE) of a block, read off its view through `unproxy`: no parameter, ops, then one op that is a `%hme`
(before the renaming or behind it), and a hop. -/
theorem epi_of_unp {g : Gen TM} {o : Nat} {K : List Pole} {p : Pole} {t : Jmp}
    (h : HoonMap.get (unpM g) o = some ⟨[], K ++ [p], Termin.hop t⟩) (hp : Pole.isHme p = true) :
    ∃ b : Blob, HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ hopJmp b.fin ≠ Option.none ∧
      b.body.getLast?.map Pole.isHme = some true := by
  rw [get_unpM] at h
  cases hb : HoonMap.get g.blocks o with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    have h' : renBlob (unproxy g.cond) b = ⟨[], K ++ [p], Termin.hop t⟩ := Option.some.inj h
    have e1 : b.par.map (unproxy g.cond) = [] := congrArg Blob.par h'
    have e2 : b.body.map (renPole (unproxy g.cond)) = K ++ [p] := congrArg Blob.body h'
    have e3 : renFin (unproxy g.cond) b.fin = Termin.hop t := congrArg Blob.fin h'
    refine ⟨b, rfl, List.map_eq_nil_iff.1 e1, ?_, ?_⟩
    · cases hf : b.fin <;> rw [hf] at e3 <;> simp [renFin] at e3 <;> simp [hopJmp]
    · have e4 := congrArg List.getLast? e2
      rw [List.getLast?_map, List.getLast?_append] at e4
      cases hl : b.body.getLast? with
      | none => rw [hl] at e4; simp at e4
      | some y =>
        rw [hl] at e4
        simp at e4
        show some (Pole.isHme y) = some true
        rw [← isHme_ren (unproxy g.cond) y, e4]; exact congrArg some hp

/-- (SHAPE): every open soft call has the shape `CallShape`.  A clause of `SoftDom`, so of `StOK`. -/
def SoftShape (s : GenSf TM) : Prop := ∀ o c, HoonMap.get s.soft o = some c → CallShape s.g o c

/-- (SHAPE) of a state whose calls are old ones with the same `head`, `last`, `plain` and need, where the three
blocks of an old call keep `par` and `fin`, the head and `last` get no tag, and no register of a callee's need
is made a proxy.  Since the twenty-first Fable run the old calls keep `sur` and `b` too. -/
theorem SoftShape.mono {s s' : GenSf TM} (h : SoftShape s)
    (hs : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.head = c.head ∧
      c'.last = c.last ∧ c'.plain = c.plain ∧ c'.ned = c.ned ∧ c'.sur = c.sur ∧ c'.b = c.b ∧
      c'.kin = c.kin ∧ c'.key = c.key ∧ c'.rin = c.rin ∧ c'.pro = c.pro ∧ c'.out = c.out ∧ c'.aux = c.aux)
    (hb : ∀ o c, HoonMap.get s.soft o = some c → ∀ x, x = c.head ∨ x = o ∨ x = c.last ∨ (c.kin = 2 ∧ x = c.plain) →
      ∀ b, HoonMap.get s.g.blocks x = some b →
        ∃ b', HoonMap.get s'.g.blocks x = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin)
    (ht : ∀ o c, HoonMap.get s.soft o = some c → ∀ x, x = c.head ∨ x = c.last ∨ (c.kin = 2 ∧ x = c.plain) →
      HoonMap.get s.g.tags x = none → HoonMap.get s'.g.tags x = none)
    (hc : ∀ o c, HoonMap.get s.soft o = some c → ∀ r, r ∈ flattenNeed c.ned ∨ (c.kin = 0 ∧ r = c.pro) →
      HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none)
    (hp : ∀ o c, HoonMap.get s.soft o = some c → ∀ b, HoonMap.get s.g.blocks c.plain = some b →
      HoonMap.get s'.g.blocks c.plain = some b)
    (hq : ∀ o c, HoonMap.get s.soft o = some c → ∀ b', HoonMap.get s'.g.blocks o = some b' → ∀ p ∈ b'.body,
      pureOp p = true ∨ ∃ b, HoonMap.get s.g.blocks o = some b ∧ p ∈ b.body)
    (hl : ∀ o c, HoonMap.get s.soft o = some c → ∀ b, HoonMap.get s.g.blocks c.last = some b →
      HoonMap.get s'.g.blocks c.last = some b)
    (he : ∀ o c, HoonMap.get s.soft o = some c → c.kin = 2 → ∀ ep body, c.aux = some (ep, body) →
      ∀ b, HoonMap.get s.g.blocks ep = some b → HoonMap.get s.g.tags ep = none →
        (∃ K, HoonMap.get s'.g.blocks ep = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
          HoonMap.get s'.g.tags ep = none) : SoftShape s' := by
  intro o c' hc'
  obtain ⟨c, hc0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hs o c' hc'
  have H := h o c hc0
  obtain ⟨b1, g1, p1, f1⟩ := H.head
  obtain ⟨b2, g2, p2, f2⟩ := H.bond
  obtain ⟨b3, g3, p3, f3⟩ := H.last
  obtain ⟨b1', g1', p1', f1'⟩ := hb o c hc0 c.head (Or.inl rfl) b1 g1
  obtain ⟨b2', g2', p2', f2'⟩ := hb o c hc0 o (Or.inr (Or.inl rfl)) b2 g2
  obtain ⟨b3', g3', p3', f3'⟩ := hb o c hc0 c.last (Or.inr (Or.inr (Or.inl rfl))) b3 g3
  refine ⟨⟨b1', by rw [e1]; exact g1', p1'.trans p1, f1'.trans f1⟩,
    ⟨b2', g2', p2'.trans p2, by rw [e2]; exact f2'.trans f2⟩,
    ⟨b3', by rw [e2]; exact g3', p3'.trans p3, by rw [e3]; exact f3'.trans f3⟩,
    by rw [e1]; exact ht o c hc0 _ (Or.inl rfl) H.htag,
    by rw [e2]; exact ht o c hc0 _ (Or.inr (Or.inl rfl)) H.ltag,
    by rw [e4]; exact H.nodup,
    fun r hr => hc o c hc0 r (Or.inl (by rw [← e4]; exact hr)) (H.nprox r (by rw [← e4]; exact hr)),
    by rw [e5]; exact H.nolax, by rw [e6]; exact H.bell, fun hk => ?_, by rw [e7]; exact H.kin,
    by rw [e1, e2, e3]; exact H.pos, fun hk => by rw [e12, e3]; exact H.aux2 (by rw [← e7]; exact hk),
    fun hk => by
      have hk0 : c.kin = 0 := by rw [← e7]; exact hk
      rw [e10]; exact hc o c hc0 _ (Or.inr ⟨hk0, rfl⟩) (H.pronp hk0),
    fun hk => by
      have hk2 : c.kin = 2 := by rw [← e7]; exact hk
      obtain ⟨b, g, f⟩ := H.plain2 hk2
      obtain ⟨b', g', _, f'⟩ := hb o c hc0 c.plain (Or.inr (Or.inr (Or.inr ⟨hk2, rfl⟩))) b g
      exact ⟨b', by rw [e3]; exact g', by rw [e11]; exact f'.trans f⟩,
    fun hk => by
      have hk2 : c.kin = 2 := by rw [← e7]; exact hk
      rw [e3]; exact ht o c hc0 _ (Or.inr (Or.inr ⟨hk2, rfl⟩)) (H.ptag hk2),
    fun b' hb' p hp' => by
      rcases hq o c hc0 b' hb' p hp' with h1 | ⟨b, hb0, hpb⟩
      · exact h1
      · exact H.bpure b hb0 p hpb,
    fun hk => by
      have hk1 : c.kin = 1 := by rw [← e7]; exact hk
      have hP := hp o c hc0 _ (H.plain1 hk1)
      rw [e3, e6, e9, e4]; exact hP,
    fun hk ep body ha => by
      have hk2 : c.kin = 2 := by rw [← e7]; exact hk
      have hP := hp o c hc0 _ (H.plain2x hk2 ep body (by rw [← e12]; exact ha))
      rw [e3, e6, e4, e11]; exact hP,
    by rw [e2, e3]; exact hl o c hc0 _ H.lastE,
    fun hk => by rw [e4]; exact H.nolax2 (by rw [← e7]; exact hk),
    fun hk ep body ha => by
      have hk2 : c.kin = 2 := by rw [← e7]; exact hk
      have ha' : c.aux = some (ep, body) := by rw [← e12]; exact ha
      obtain ⟨b, g, p, f, l⟩ := H.epi hk2 ep body ha'
      obtain ⟨⟨K, g'⟩, _⟩ := he o c hc0 hk2 ep body ha' b g (H.etag hk2 ep body ha')
      exact ⟨_, g', epi_front K p f l⟩,
    fun hk ep body ha => by
      have hk2 : c.kin = 2 := by rw [← e7]; exact hk
      have ha' : c.aux = some (ep, body) := by rw [← e12]; exact ha
      obtain ⟨b, g, _⟩ := H.epi hk2 ep body ha'
      exact (he o c hc0 hk2 ep body ha' b g (H.etag hk2 ep body ha')).2⟩
  have hk0 : c.kin = 0 := by rw [← e7]; exact hk
  have hP := hp o c hc0 _ (H.plain0 hk0)
  have eP : softCallP c' (flattenNeed c'.ned) c'.pro = softCallP c (flattenNeed c.ned) c.pro := by
    simp only [softCallP, e8, e6, e9, e4, e10]
  rw [e3, eP, e11]; exact hP

/-- (SHAPE) of a state with the same soft calls whose old blocks keep `par` and `fin` and get no tag, and where
no old register is made a proxy. -/
theorem SoftShape.blocks {s s' : GenSf TM} (h : SoftShape s) (hso : s'.soft = s.soft)
    (hb : ∀ x b, HoonMap.get s.g.blocks x = some b →
      ∃ K, HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩)
    (ht : ∀ x b, HoonMap.get s.g.blocks x = some b → HoonMap.get s.g.tags x = none →
      HoonMap.get s'.g.tags x = none)
    {N : Nat} (hr : ∀ o c, HoonMap.get s.soft o = some c →
      (∀ r ∈ flattenNeed c.ned, r < N) ∧ (c.kin = 0 → c.pro < N))
    (hc : ∀ r, r < N → HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none)
    (hp : ∀ o c, HoonMap.get s.soft o = some c → ∀ b, HoonMap.get s.g.blocks c.plain = some b →
      HoonMap.get s'.g.blocks c.plain = some b)
    (hq : ∀ o c, HoonMap.get s.soft o = some c → ∀ b', HoonMap.get s'.g.blocks o = some b' → ∀ p ∈ b'.body,
      pureOp p = true ∨ ∃ b, HoonMap.get s.g.blocks o = some b ∧ p ∈ b.body)
    (hl : ∀ o c, HoonMap.get s.soft o = some c → ∀ b, HoonMap.get s.g.blocks c.last = some b →
      HoonMap.get s'.g.blocks c.last = some b) : SoftShape s' :=
  h.mono (fun o c' hc' => ⟨c', by rw [← hso]; exact hc', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun o c hc x _ b hx => by obtain ⟨K, hK⟩ := hb x b hx; exact ⟨_, hK, rfl, rfl⟩)
    (fun o c hc x hx => by
      rcases hx with rfl | rfl | ⟨hk2, rfl⟩
      · obtain ⟨b, g, _⟩ := (h o c hc).head; exact ht _ b g
      · obtain ⟨b, g, _⟩ := (h o c hc).last; exact ht _ b g
      · obtain ⟨b, g, _⟩ := (h o c hc).plain2 hk2; exact ht _ b g)
    (fun o c hc0 r hr' => hc r (by
      rcases hr' with hr' | ⟨hk, rfl⟩
      · exact (hr o c hc0).1 r hr'
      · exact (hr o c hc0).2 hk)) hp hq hl
    (fun o c _ _ ep _ _ b hx hn => ⟨hb ep b hx, ht ep b hx hn⟩)

/-- (SHAPE) of a state with the same blocks, tags and soft calls, where no old register is made a proxy. -/
theorem SoftShape.same {s s' : GenSf TM} (h : SoftShape s) (hg : s'.g.blocks = s.g.blocks)
    (ht : s'.g.tags = s.g.tags) (hso : s'.soft = s.soft)
    {N : Nat} (hr : ∀ o c, HoonMap.get s.soft o = some c →
      (∀ r ∈ flattenNeed c.ned, r < N) ∧ (c.kin = 0 → c.pro < N))
    (hc : ∀ r, r < N → HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none) : SoftShape s' :=
  h.blocks hso (fun x b hx => ⟨[], by rw [hg]; exact hx⟩) (fun x b _ hx => by rw [ht]; exact hx) hr hc
    (fun o c _ b hb => by rw [hg]; exact hb)
    (fun o c _ b' hb' p hp' => Or.inr ⟨b', by rw [← hg]; exact hb', hp'⟩)
    (fun o c _ b hb => by rw [hg]; exact hb)

/-- (SHAPE) of a state with the same `Gen` part whose calls are old ones with the same `head`, `last`, `plain`
and need (`+soft-ask` records a request; `+soft-end` retires a label). -/
theorem SoftShape.soft {s s' : GenSf TM} (h : SoftShape s) (hg : s'.g = s.g)
    (hs : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.head = c.head ∧
      c'.last = c.last ∧ c'.plain = c.plain ∧ c'.ned = c.ned ∧ c'.sur = c.sur ∧ c'.b = c.b ∧
      c'.kin = c.kin ∧ c'.key = c.key ∧ c'.rin = c.rin ∧ c'.pro = c.pro ∧ c'.out = c.out ∧ c'.aux = c.aux) :
    SoftShape s' :=
  h.mono hs (fun o c hc x _ b hx => ⟨b, by rw [hg]; exact hx, rfl, rfl⟩)
    (fun o c hc x _ hx => by rw [hg]; exact hx) (fun o c hc r _ hx => by rw [hg]; exact hx)
    (fun o c _ b hb => by rw [hg]; exact hb)
    (fun o c _ b' hb' p hp' => Or.inr ⟨b', by rw [← hg]; exact hb', hp'⟩)
    (fun o c _ b hb => by rw [hg]; exact hb)
    (fun o c _ _ ep _ _ b hx hn => ⟨⟨[], by rw [hg]; exact hx⟩, by rw [hg]; exact hn⟩)

/-- With no soft call open (SHAPE) says nothing. -/
theorem SoftShape.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : SoftShape s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- The label `x` is a label of the open call `c` at `o`: its head, the block of its bond, its `last`, its
`plain`, or the epilogue of a deferred `%mean` (`ownL` of `RunSoftHyb.lean` as a predicate). -/
def OwnLab (o : Nat) (c : SoftCall) (x : Nat) : Prop :=
  x = c.head ∨ x = o ∨ x = c.last ∨ x = c.plain ∨ (c.kin = 2 ∧ ∃ body, c.aux = some (x, body))

/-- **(DOM)** of SPEC-SOFT section 4, a state invariant of the soft arms (accepted by the coordinator on
2026-12-16), a field of `StOK` since the fold of 2026-12-16 (Fable 5.2).  `+soft-bond` (Hoon lines 5257 to 5268)
emits `last`, the block of the bond `o` and the head `h`, each a hop to the next, each fresh, rekeys the call at
`o` with `head` `h`, and only then names the label of the call (`+soft-name o 1 1`).

* `pred` (clauses (a) and (b)): a block that jumps to the block of the bond of an open call is the head of that
  call, and no block of a bond.  Executed: harness H9, row `stPred`.
* `out` (clause (c)): where a call or a deferred `%mean` goes on is no block of a bond.  Executed: row `stOutNB`.
* `lab` (track RN1, Opus 5.5): the head of a call that a live label names is not the block of its bond, and no
  block of a bond.  A call before `+soft-bond` has `head` its own key (`+soft-new`, line 5251), but no label
  names it.  PROVED where the call is born (`StOK_bornS`), no premise.
* `tag` (Fable 5.2, the fold): a block with a tag jumps to no block of a bond.  It is what keeps `pred` when
  `+meet-lax` cuts a tagged block in two (`StOK_cut`: the new block that holds the old terminator would else be
  a second block that jumps to the bond).  `+soft-bond` tags the block of the bond (line 5264), which hops to
  `last`, and does not tag the head.  PROVED at every `+set-tag`, no premise.

Stated over `blocks.gen` (the jump targets of a block do not depend on `cond.gen`); `SoftDom.predU` is `pred`
over the open code. -/
structure SoftDom (s : GenSf TM) : Prop where
  pred : ∀ x b, HoonMap.get s.g.blocks x = some b → ∀ t ∈ finTargets b.fin, ∀ c,
    HoonMap.get s.soft t = some c → c.head = x ∧ HoonMap.get s.soft x = none
  out : ∀ o c, HoonMap.get s.soft o = some c → c.kin ≠ 1 → HoonMap.get s.soft c.out = none
  lab : ∀ l sp c, HoonMap.get s.sofp l = some sp → HoonMap.get s.soft sp.o = some c →
    c.head ≠ sp.o ∧ HoonMap.get s.soft c.head = none
  tag : ∀ x b, HoonMap.get s.g.blocks x = some b → (HoonMap.get s.g.tags x).isSome = true →
    ∀ t ∈ finTargets b.fin, HoonMap.get s.soft t = none
  /-- the head of a call that a live label names is a label below `bo-gen` (Hoon line 5263: `+emit` gave it).
  Kept so that `lab` holds on when a later call is born: the block of the new bond is at or above the old
  `bo-gen`, so it is no old head. -/
  hlt : ∀ l sp c, HoonMap.get s.sofp l = some sp → HoonMap.get s.soft sp.o = some c → c.head < s.g.bo
  /-- (NODES), since 2026-12-16 (Fable 5.2): two labels of one call name parts of which none holds the other -/
  nodes : NodesOK s.sofp
  /-- (SHAPE), since 2026-12-17 (Fable 5.2): the head, the block of the bond and `last` of every open call are
  hops, the head and `last` have no tag, the callee's need names no register twice and no proxy -/
  shape : SoftShape s
  /-- (PLAIN-NB), since the thirtieth Fable run: `plain` of an open call is no block of a bond (`+soft-bond`
  rekeys the call from its `plain` block to the block of the bond, two labels on).  It is what keeps (PLAIN0) when
  ops are put in front of the block of a bond.  Executed: harness H54, row `sPlainNB` (196,968 open calls, 0
  false). -/
  plainNB : ∀ o c, HoonMap.get s.soft o = some c → HoonMap.get s.soft c.plain = none
  /-- (OWN-APART), since the thirty-fifth Fable run (2026-12-21): the labels of two open calls are apart (the
  hypothesis `hd` of `preR_of`).  The four blocks of a call are new when it is born; the epilogue of a deferred
  `%mean` is an old label, which the birth takes from no open call.  Executed: harness H74, row `sOwnLApart`. -/
  apart : ∀ o c o' c', HoonMap.get s.soft o = some c → HoonMap.get s.soft o' = some c' → o ≠ o' →
    ∀ x, OwnLab o c x → ¬ OwnLab o' c' x

/-- (LAST-NB): `last` of an open call is no block of a bond ((POS) for its own bond, (OWN-APART) for another). -/
theorem SoftDom.lastNB {s : GenSf TM} (h : SoftDom s) (o : Nat) (c : SoftCall)
    (hc : HoonMap.get s.soft o = some c) : HoonMap.get s.soft c.last = none := by
  cases h2 : HoonMap.get s.soft c.last with
  | none => rfl
  | some c2 =>
    by_cases e : o = c.last
    · have := (h.shape o c hc).pos; omega
    · exact absurd (Or.inr (Or.inl rfl)) (h.apart o c c.last c2 hc h2 e c.last (Or.inr (Or.inr (Or.inl rfl))))

/-- **(DOM) of a later state**: every block is an old block with the same jump targets, tagged only if it was,
or jumps to no block of a bond; every open call is an old one with the same `head`, `out` and kind; no block of a bond is new; every
label names a call that an old label names. -/
theorem SoftDom.mono {s s' : GenSf TM} (h : SoftDom s) (hbo : s.g.bo ≤ s'.g.bo)
    (hb : ∀ x b', HoonMap.get s'.g.blocks x = some b' →
      (∃ b, HoonMap.get s.g.blocks x = some b ∧ finTargets b'.fin = finTargets b.fin ∧
          ((HoonMap.get s'.g.tags x).isSome = true → (HoonMap.get s.g.tags x).isSome = true)) ∨
        ∀ t ∈ finTargets b'.fin, HoonMap.get s.soft t = none)
    (hs : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c'.head = c.head ∧ c'.out = c.out ∧ c'.kin = c.kin ∧
        c'.plain = c.plain ∧ c'.last = c.last ∧ c'.aux = c.aux)
    (hn : ∀ o, HoonMap.get s.soft o = none → HoonMap.get s'.soft o = none)
    (hp : ∀ l sp', HoonMap.get s'.sofp l = some sp' → ∃ l0 sp, HoonMap.get s.sofp l0 = some sp ∧ sp.o = sp'.o)
    (hN : NodesOK s'.sofp) (hS : SoftShape s') :
    SoftDom s' := by
  refine ⟨fun x b' hb' t ht c' hc' => ?_, fun o c' hc' hk => ?_, fun l sp' c' hl hc' => ?_,
    fun x b' hb' htg t ht => ?_, fun l sp' c' hl hc' => ?_, hN, hS, fun o c' hc' => (by
      obtain ⟨c, hc, _, _, _, e4, _⟩ := hs o c' hc'
      rw [e4]; exact hn _ (h.plainNB o c hc)), fun o c1 o' c2 h1 h2 hne x hx hx' => (by
      obtain ⟨c, hc, e1, _, e3, e4, e5, e6⟩ := hs o c1 h1
      obtain ⟨d, hd, f1, _, f3, f4, f5, f6⟩ := hs o' c2 h2
      refine h.apart o c o' d hc hd hne x ?_ ?_
      · unfold OwnLab at hx ⊢; rw [e1, e3, e4, e5, e6] at hx; exact hx
      · unfold OwnLab at hx' ⊢; rw [f1, f3, f4, f5, f6] at hx'; exact hx')⟩
  · obtain ⟨c, hc, e1, _, _⟩ := hs t c' hc'
    rcases hb x b' hb' with ⟨b, hb0, e, _⟩ | hno
    · rw [e] at ht
      obtain ⟨d1, d2⟩ := h.pred x b hb0 t ht c hc
      exact ⟨e1.trans d1, hn x d2⟩
    · rw [hno t ht] at hc; cases hc
  · obtain ⟨c, hc, _, e2, e3, _⟩ := hs o c' hc'
    rw [e2]
    exact hn _ (h.out o c hc (by rw [← e3]; exact hk))
  · obtain ⟨l0, sp, hl0, e⟩ := hp l sp' hl
    obtain ⟨c, hc, e1, _, _⟩ := hs sp'.o c' hc'
    obtain ⟨d1, d2⟩ := h.lab l0 sp c hl0 (by rw [e]; exact hc)
    rw [e1, ← e]
    exact ⟨d1, hn _ d2⟩
  · rcases hb x b' hb' with ⟨b, hb0, e, h0⟩ | hno
    · rw [e] at ht
      exact hn t (h.tag x b hb0 (h0 htg) t ht)
    · exact hn t (hno t ht)
  · obtain ⟨l0, sp, hl0, e⟩ := hp l sp' hl
    obtain ⟨c, hc, e1, _, _⟩ := hs sp'.o c' hc'
    rw [e1]
    exact Nat.lt_of_lt_of_le (h.hlt l0 sp c hl0 (by rw [e]; exact hc)) hbo

/-- (DOM) of a state with the same soft calls and labels whose blocks have the old jump targets or are new and
jump to no block of a bond. -/
theorem SoftDom.blocks {s s' : GenSf TM} (h : SoftDom s) (hbo : s.g.bo ≤ s'.g.bo) (hso : s'.soft = s.soft)
    (hsp : s'.sofp = s.sofp)
    (hb : ∀ x b', HoonMap.get s'.g.blocks x = some b' →
      (∃ b, HoonMap.get s.g.blocks x = some b ∧ finTargets b'.fin = finTargets b.fin ∧
          ((HoonMap.get s'.g.tags x).isSome = true → (HoonMap.get s.g.tags x).isSome = true)) ∨
        ∀ t ∈ finTargets b'.fin, HoonMap.get s.soft t = none) (hS : SoftShape s') : SoftDom s' :=
  h.mono hbo hb (fun o c hc => ⟨c, by rw [← hso]; exact hc, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun o ho => by rw [hso]; exact ho)
    (fun l sp hl => ⟨l, sp, by rw [← hsp]; exact hl, rfl⟩) (by rw [hsp]; exact h.nodes) hS

/-- (DOM) of a state with the same blocks, tags, soft calls and labels. -/
theorem SoftDom.same {s s' : GenSf TM} (h : SoftDom s) (hbo : s.g.bo ≤ s'.g.bo) (hg : s'.g.blocks = s.g.blocks)
    (ht : s'.g.tags = s.g.tags) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    {N : Nat} (hr : ∀ o c, HoonMap.get s.soft o = some c →
      (∀ r ∈ flattenNeed c.ned, r < N) ∧ (c.kin = 0 → c.pro < N))
    (hc : ∀ r, r < N → HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none) : SoftDom s' :=
  h.blocks hbo hso hsp (fun x b' hb' => Or.inl ⟨b', by rw [← hg]; exact hb', rfl, by rw [ht]; exact id⟩)
    (h.shape.same hg ht hso hr hc)

/-- (DOM) after `+set-tag` of a label whose block, if it is one, jumps to no block of a bond. -/
theorem SoftDom.tagged {s : GenSf TM} (h : SoftDom s) (o : Nat) (region : List Nat)
    (ho : ∀ b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, HoonMap.get s.soft t = none)
    (hl : ∀ k c, HoonMap.get s.soft k = some c → c.last ≠ o ∧ c.plain < o) :
    SoftDom ⟨{ s.g with tags := HoonMap.put s.g.tags o region }, s.soft, s.sofp⟩ :=
  h.blocks (Nat.le_refl _) rfl rfl (fun x b' hb' => by
    by_cases hx : x = o
    · subst hx; exact Or.inr (ho b' hb')
    · refine Or.inl ⟨b', hb', rfl, fun htg => ?_⟩
      have htg' : (HoonMap.get (HoonMap.put s.g.tags o region) x).isSome = true := htg
      rw [HoonMap.get_put, if_neg hx] at htg'
      exact htg') (by
    intro k c hc
    have H := h.shape k c hc
    refine ⟨H.head, H.bond, H.last, ?_, ?_, H.nodup, H.nprox, H.nolax, H.bell, H.plain0, H.kin, H.pos, H.aux2,
      H.pronp, H.plain2, fun hk => ?_, H.bpure, H.plain1, H.plain2x, H.lastE, H.nolax2, H.epi,
      fun hk ep body ha => ?_⟩
    rotate_left 2
    · show HoonMap.get (HoonMap.put s.g.tags o region) c.plain = none
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hl k c hc).2)]
      exact H.ptag hk
    · show HoonMap.get (HoonMap.put s.g.tags o region) ep = none
      obtain ⟨ep', body', ha', hlt⟩ := H.aux2 hk
      rw [ha] at ha'; cases ha'
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (Nat.lt_trans hlt (hl k c hc).2))]
      exact H.etag hk ep body ha
    · show HoonMap.get (HoonMap.put s.g.tags o region) c.head = none
      rw [HoonMap.get_put]
      split
      · rename_i e
        obtain ⟨b, g, _, f⟩ := H.head
        rw [e] at g
        have := ho b g k (by rw [f]; simp [finTargets, jmp0])
        rw [hc] at this; cases this
      · exact H.htag
    · show HoonMap.get (HoonMap.put s.g.tags o region) c.last = none
      rw [HoonMap.get_put, if_neg (hl k c hc).1]
      exact H.ltag)

/-- With no soft call open (DOM) says nothing. -/
theorem SoftDom.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none)
    (hl : ∀ l, HoonMap.get s.sofp l = none) : SoftDom s := by
  refine ⟨fun _ _ _ t _ c hc => ?_, fun o c hc => ?_, fun _ sp c _ hc => ?_, fun _ _ _ _ t _ => h t,
    fun _ sp c _ hc => ?_, NodesOK.ofNone hl, SoftShape.ofNone h, fun o c hc => (by rw [h o] at hc; cases hc),
    fun o c _ _ hc => (by rw [h o] at hc; cases hc)⟩
  · rw [h t] at hc; cases hc
  · rw [h o] at hc; cases hc
  · rw [h sp.o] at hc; cases hc
  · rw [h sp.o] at hc; cases hc

/-- The open soft calls of a well formed state (`softOK` of `RunSoft.lean`, as a Prop). -/
structure SoftInv (s : GenSf TM) : Prop where
  /-- the block of the bond of an open soft call is a block -/
  key : ∀ o e, HoonMap.get s.soft o = some e → (HoonMap.get s.g.blocks o).isSome = true
  /-- where a call or a deferred `%mean` goes on is below `bo-gen` -/
  out : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → e.out < s.g.bo
  /-- the registers of the callee's need, and `pro` of a call, are below `re-gen` -/
  regs : ∀ o e, HoonMap.get s.soft o = some e →
    (∀ r ∈ flattenNeed e.ned, r < s.g.re) ∧ (e.kin = 0 → e.pro < s.g.re)
  /-- a recorded request reads a register below `re-gen`, and its need names registers below `re-gen` -/
  req : ∀ o e, HoonMap.get s.soft o = some e → ∀ x ∈ e.req, x.1 < s.g.re ∧ ∀ r ∈ flattenNeed x.2.1, r < s.g.re
  /-- a soft label is below `bo-gen` and is not a block -/
  lab : ∀ l p, HoonMap.get s.sofp l = some p → l < s.g.bo ∧ HoonMap.get s.g.blocks l = none
  /-- (EPI-LT), since 2026-12-21 (Fable 5.2, run 34): the epilogue of an open deferred `%mean` is below
  `bo-gen` (`+emit` gave it before the call was opened).  Executed: harness H56, row `sEpiLt`. -/
  epi : ∀ o e, HoonMap.get s.soft o = some e → e.kin = 2 → ∀ ep body, e.aux = some (ep, body) → ep < s.g.bo

/-- The state emits code; every label and every jump target of its blocks is below `bo-gen`; the blocks do not
jump in a circle, and a soft call goes on (`out`) below the block of its bond; every register that a block defines
or takes as a parameter and every proxy is below `re-gen`; a soft label names an open call; the open soft calls
are well placed (`SoftInv`). -/
structure StOK (s : GenSf TM) : Prop where
  nodrop : s.g.drop = false
  lab : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo
  acyc : ∃ rank : Nat → Nat,
    (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) ∧
    ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → rank e.out < rank o
  defs : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re
  cond : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re
  uses : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re
  sofp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true
  /-- (TAGL, since 2026-12-16) every tag is at a label below `bo-gen`: `+set-tag` is called on labels that `+oo`
  or `+emit` gave.  So a label that `+oo` gives next has no tag (`+soft-name` makes a soft label so, and a tag at
  an entry of a need is read only where the entry is at a block). -/
  tagl : ∀ o t, HoonMap.get s.g.tags o = some t → o < s.g.bo
  /-- (DOM), since the fold of 2026-12-16 (Fable 5.2): proved at every step of the compiler, no premise -/
  dom : SoftDom s
  soft : SoftInv s
  /-- (ZERO), since 2026-12-24 (Fable 5.2, track V, ruling of the coordinator 01:38): `bo-gen` is not 0 and no
  block is at the label 0.  The label 0 is reserved for the entry point (`bo-gen=_`@uwoo`1` in the bunt of
  `line-short`, `desk/lib/nock-compilation.hoon`); `+oo` and `+emit` give labels from `bo-gen` up, and a block is
  written only at a label that one of them gave.  The view of the static law hides the label 0 (`noZero`), so a
  law about the view of a block needs the block not to be there. -/
  zero : 0 < s.g.bo ∧ HoonMap.get s.g.blocks 0 = none

/-- `StOK` without (DOM): what the steps inside `+soft-new` and `+soft-bond` keep.  Between the two the record
of the call is at the block of the call, which `last` jumps to, so (DOM) does not hold there; it holds again when
`+soft-bond` is done (`StOK_bornS`). -/
structure StOKw (s : GenSf TM) : Prop where
  nodrop : s.g.drop = false
  lab : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo
  acyc : ∃ rank : Nat → Nat,
    (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) ∧
    ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → rank e.out < rank o
  defs : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re
  cond : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re
  uses : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re
  sofp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true
  tagl : ∀ o t, HoonMap.get s.g.tags o = some t → o < s.g.bo
  soft : SoftInv s
  /-- (ZERO), as in `StOK` -/
  zero : 0 < s.g.bo ∧ HoonMap.get s.g.blocks 0 = none

theorem StOK.w {s : GenSf TM} (h : StOK s) : StOKw s :=
  ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses, h.sofp, h.tagl, h.soft, h.zero⟩

theorem StOKw.ok {s : GenSf TM} (h : StOKw s) (hd : SoftDom s) : StOK s :=
  ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses, h.sofp, h.tagl, hd, h.soft, h.zero⟩

/-- `bo-gen` of a well formed state is not 0 (ZERO). -/
theorem StOK.bo_pos {s : GenSf TM} (h : StOK s) : 0 < s.g.bo := h.zero.1

/-- No block of a well formed state is at the label 0 (ZERO). -/
theorem StOK.blk_ne_zero {s : GenSf TM} (h : StOK s) {o : Nat} {b : Blob} (hb : HoonMap.get s.g.blocks o = some b) :
    o ≠ 0 := by
  intro e
  rw [e, h.zero.2] at hb
  cases hb

theorem StOKw.bo_pos {s : GenSf TM} (h : StOKw s) : 0 < s.g.bo := h.zero.1

theorem StOKw.blk_ne_zero {s : GenSf TM} (h : StOKw s) {o : Nat} {b : Blob}
    (hb : HoonMap.get s.g.blocks o = some b) : o ≠ 0 := by
  intro e
  rw [e, h.zero.2] at hb
  cases hb

/-- (ZERO) across a step: `bo-gen` does not fall, and a block of the new state is at a label of an old block or
at a label from the old `bo-gen` up.  Every step of the compiler is of this kind: it writes at a label that `+oo`
or `+emit` gave. -/
theorem zero_keep {bo bo' : Nat} {bl bl' : TM Blob} (h : 0 < bo ∧ HoonMap.get bl 0 = none) (hbo : bo ≤ bo')
    (hbl : ∀ o b, HoonMap.get bl' o = some b → (HoonMap.get bl o).isSome = true ∨ bo ≤ o) :
    0 < bo' ∧ HoonMap.get bl' 0 = none := by
  refine ⟨Nat.lt_of_lt_of_le h.1 hbo, ?_⟩
  cases hb : HoonMap.get bl' 0 with
  | none => rfl
  | some b =>
    rcases hbl 0 b hb with h0 | h0
    · rw [h.2] at h0; cases h0
    · exact absurd h.1 (Nat.not_lt.2 h0)

/-- (ZERO) behind a `put` at a label that is not 0. -/
theorem zero_put {bo bo' : Nat} {bl : TM Blob} (h : 0 < bo ∧ HoonMap.get bl 0 = none) (hbo : bo ≤ bo') {o : Nat}
    (ho : o ≠ 0) (b : Blob) : 0 < bo' ∧ HoonMap.get (HoonMap.put bl o b) 0 = none :=
  ⟨Nat.lt_of_lt_of_le h.1 hbo, by rw [HoonMap.get_put, if_neg (fun e => ho e.symm)]; exact h.2⟩

/-- The block of the bond of an open soft call is below `bo-gen`. -/
theorem StOKw.key_lt {s : GenSf TM} (h : StOKw s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e) :
    o < s.g.bo := by
  have := h.soft.key o e he
  cases hb : HoonMap.get s.g.blocks o with
  | none => rw [hb] at this; cases this
  | some b => exact (h.lab o b hb).1

/-- The block of the bond of an open soft call is below `bo-gen`. -/
theorem StOK.key_lt {s : GenSf TM} (h : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e) :
    o < s.g.bo := by
  have := h.soft.key o e he
  cases hb : HoonMap.get s.g.blocks o with
  | none => rw [hb] at this; cases this
  | some b => exact (h.lab o b hb).1

/-- At and above `bo-gen` no soft call has the block of its bond. -/
theorem StOK.soft_none {s : GenSf TM} (h : StOK s) {o : Nat} (ho : s.g.bo ≤ o) : HoonMap.get s.soft o = none := by
  cases he : HoonMap.get s.soft o with
  | none => rfl
  | some e => exact absurd (h.key_lt he) (Nat.not_lt.2 ho)

/-- `last` of an open soft call is a block, so below `bo-gen` ((SHAPE)). -/
theorem StOK.last_lt {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c) :
    c.last < s.g.bo := by
  obtain ⟨b, g, _⟩ := (h.dom.shape o c hc).last
  exact (h.lab _ b g).1

/-- The head of an open soft call is a block, so below `bo-gen` ((SHAPE)). -/
theorem StOK.head_lt {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c) :
    c.head < s.g.bo := by
  obtain ⟨b, g, _⟩ := (h.dom.shape o c hc).head
  exact (h.lab _ b g).1

/-- The registers of the callee's need of an open call are below `re-gen`. -/
theorem StOK.ned_lt {s : GenSf TM} (h : StOK s) (o : Nat) (c : SoftCall) (hc : HoonMap.get s.soft o = some c) :
    ∀ r ∈ flattenNeed c.ned, r < s.g.re := (h.soft.regs o c hc).1

/-- `SoftInv` of a state with the same soft calls and labels, counters that did not fall, the old blocks still
blocks and no label a block. -/
theorem SoftInv.mono {s s' : GenSf TM} (h : SoftInv s) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    (hbo : s.g.bo ≤ s'.g.bo) (hre : s.g.re ≤ s'.g.re)
    (hk : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → (HoonMap.get s'.g.blocks o).isSome = true)
    (hl : ∀ l, l < s.g.bo → HoonMap.get s.g.blocks l = none → HoonMap.get s'.g.blocks l = none) : SoftInv s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun o e he hk2 ep body ha =>
    Nat.lt_of_lt_of_le (h.epi o e (by rw [← hso]; exact he) hk2 ep body ha) hbo⟩
  · intro o e he; rw [hso] at he; exact hk o (h.key o e he)
  · intro o e he hk1; rw [hso] at he; exact Nat.lt_of_lt_of_le (h.out o e he hk1) hbo
  · intro o e he; rw [hso] at he
    exact ⟨fun r hr => Nat.lt_of_lt_of_le ((h.regs o e he).1 r hr) hre,
      fun hk0 => Nat.lt_of_lt_of_le ((h.regs o e he).2 hk0) hre⟩
  · intro o e he x hx; rw [hso] at he
    exact ⟨Nat.lt_of_lt_of_le (h.req o e he x hx).1 hre,
      fun r hr => Nat.lt_of_lt_of_le ((h.req o e he x hx).2 r hr) hre⟩
  · intro l p hp; rw [hsp] at hp
    exact ⟨Nat.lt_of_lt_of_le (h.lab l p hp).1 hbo, hl l (h.lab l p hp).1 (h.lab l p hp).2⟩

/-- With no soft call open no soft label is alive: a label names a part of an open call. -/
theorem StOK.noLabel {s : GenSf TM} (h : StOK s) (hsf : softFree s = true) : NoLabel s := by
  intro o
  cases hg : HoonMap.get s.sofp o with
  | none => rfl
  | some p =>
    have := h.sofp o p hg
    rw [get_soft_of_softFree hsf] at this
    cases this

/-- The state after `+emit` of the block `b` (in a state that emits code). -/
def emitS (s : GenSf TM) (b : Blob) : GenSf TM :=
  ⟨{ s.g with bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b }, s.soft, s.sofp⟩

/-- `+emit` in a state that emits code. -/
theorem emit_eq (s : GenSf TM) (b : Blob) (h : s.g.drop = false) :
    liftS (emit b) s = some (s.g.bo, emitS s b) := by
  simp [liftS, emit, oo, emir, emitS, h, bind, StateT.bind, pure, StateT.pure]

theorem finTargets_renFin (u : Nat → Nat) (f : Termin) : finTargets (renFin u f) = finTargets f := by
  cases f <;> rfl

/-- The open code below `bo-gen` is closed under its jumps, and keeps its labels below `bo-gen`. -/
theorem unpM_closed {s : GenSf TM} (h : StOK s) (o : Nat) (b : Blob) (ho : o < s.g.bo)
    (hb : HoonMap.get (unpM s.g) o = some b) : ∀ t ∈ finTargets b.fin, t < s.g.bo := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    simp only [renBlob, finTargets_renFin]
    exact (h.lab o b0 hg).2

/-- The open code of the state after `+emit` is the old one below `bo-gen`. -/
theorem get_unpM_emitS (s : GenSf TM) (b : Blob) (o : Nat) :
    HoonMap.get (unpM (emitS s b).g) o =
      if o = s.g.bo then some (renBlob (unproxy s.g.cond) b) else HoonMap.get (unpM s.g) o := by
  rw [get_unpM, get_unpM]
  simp only [emitS, HoonMap.get_put]
  split <;> rfl

theorem softFree_emitS (s : GenSf TM) (b : Blob) : softFree (emitS s b) = softFree s := rfl

theorem le_sum_map (f : Nat → Nat) : ∀ (l : List Nat) (t : Nat), t ∈ l → f t ≤ (l.map f).sum
  | [], _, h => by cases h
  | a :: l, t, h => by
    simp only [List.map_cons, List.sum_cons]
    cases h with
    | head => omega
    | tail _ h => have := le_sum_map f l t h; omega

/-- `StOKw` after `+emit` of a block whose jumps go below `bo-gen` and whose registers are below `re-gen`. -/
theorem StOKw_emit {s : GenSf TM} (h : StOKw s) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (hd : ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re) : StOKw (emitS s b) := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  refine ⟨h.nodrop, ?lab, ⟨fun x => if x = s.g.bo then ((finTargets b.fin).map rank).sum + 1 else rank x, ?rk, ?rkS⟩,
    ?defs, h.cond, ?uses, h.sofp, fun o t ht => Nat.lt_succ_of_lt (h.tagl o t ht), ?soft,
    zero_put h.zero (Nat.le_succ _) (Nat.ne_of_gt h.zero.1) b⟩
  case soft =>
    refine h.soft.mono rfl rfl (Nat.le_succ _) (Nat.le_refl _) (fun o ho => ?_) (fun l hl hn => ?_)
    · simp only [emitS, HoonMap.get_put]
      split
      · rfl
      · exact ho
    · simp only [emitS, HoonMap.get_put, Nat.ne_of_lt hl, if_false]
      exact hn
  case rkS =>
    intro o e he hk
    have he' : HoonMap.get s.soft o = some e := he
    have h1 : o ≠ s.g.bo := Nat.ne_of_lt (h.key_lt he')
    have h2 : e.out ≠ s.g.bo := Nat.ne_of_lt (h.soft.out o e he' hk)
    simp only [h1, h2, if_false]
    exact hrankS o e he' hk
  case uses =>
    intro o b' hg
    simp only [emitS, HoonMap.get_put] at hg
    split at hg
    · simp only [Option.some.injEq] at hg
      rw [← hg]; exact hu
    · exact h.uses o b' hg
  case lab =>
    intro o b' hg
    simp only [emitS, HoonMap.get_put] at hg
    show o < s.g.bo + 1 ∧ ∀ t ∈ finTargets b'.fin, t < s.g.bo + 1
    split at hg
    · rename_i ho
      simp only [Option.some.injEq] at hg
      rw [← hg]
      exact ⟨by omega, fun t ht => by have := hb t ht; omega⟩
    · have := h.lab o b' hg
      exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
  case rk =>
    intro o b' hg t ht
    simp only [emitS, HoonMap.get_put] at hg
    split at hg
    · rename_i ho
      simp only [Option.some.injEq] at hg
      subst hg
      have h1 : t ≠ s.g.bo := Nat.ne_of_lt (hb t ht)
      have h2 := le_sum_map rank _ t ht
      simp only [h1, ho, if_true, if_false]
      omega
    · rename_i ho
      have h1 : t ≠ s.g.bo := Nat.ne_of_lt ((h.lab o b' hg).2 t ht)
      simp only [h1, ho, if_false]
      exact hrank o b' hg t ht
  case defs =>
    intro o b' hg
    simp only [emitS, HoonMap.get_put] at hg
    split at hg
    · simp only [Option.some.injEq] at hg
      rw [← hg]; exact hd
    · exact h.defs o b' hg

/-- (SHAPE) after `+emit`: the new block is at `bo-gen`, above every old block. -/
theorem SoftShape.emit {s : GenSf TM} (h : SoftShape s)
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo) (b : Blob) : SoftShape (emitS s b) :=
  h.mono (s' := emitS s b) (fun o c' hc' => ⟨c', hc', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun o c hc x _ b0 hx => ⟨b0, by
      show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) x = some b0
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hl x b0 hx))]; exact hx, rfl, rfl⟩)
    (fun o c hc x _ hx => hx) (fun o c hc r _ hx => hx)
    (fun o c hc b0 hx => by
      show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) c.plain = some b0
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hl _ b0 hx))]; exact hx)
    (fun o c hc b' hb' p hp' => by
      obtain ⟨b2, g2, _⟩ := (h o c hc).bond
      have hb2 : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) o = some b' := hb'
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hl o b2 g2))] at hb2
      exact Or.inr ⟨b', hb2, hp'⟩)
    (fun o c hc b0 hx => by
      show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) c.last = some b0
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hl _ b0 hx))]; exact hx)
    (fun o c _ _ ep _ _ b0 hx hn => ⟨⟨[], by
      show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) ep = some b0
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hl _ b0 hx))]; exact hx⟩, hn⟩)

/-- `StOK` after `+emit` of a block whose jumps go below `bo-gen`, to no block of a bond, and whose registers are
below `re-gen`. -/
theorem StOK_emit {s : GenSf TM} (h : StOK s) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (hd : ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re)
    (hnb : ∀ t ∈ finTargets b.fin, HoonMap.get s.soft t = none) : StOK (emitS s b) := by
  refine (StOKw_emit h.w b hb hd hu).ok (h.dom.blocks (Nat.le_succ _) rfl rfl (fun x b' hg => ?_)
    (h.dom.shape.emit (fun o b0 hb0 => (h.lab o b0 hb0).1) b))
  simp only [emitS, HoonMap.get_put] at hg
  split at hg
  · simp only [Option.some.injEq] at hg
    rw [← hg]; exact Or.inr hnb
  · exact Or.inl ⟨b', hg, rfl, id⟩

/-! ## The hooks of a state (Phase E) -/

/-- At a block that is not the block of the bond of an open soft call the hook does nothing. -/
theorem softX_inert {O : Oracle σ} {scry : Noun} {s : GenSf TM} {rq : List Req} {o : Nat}
    (h : HoonMap.get s.soft o = none) : (softX O scry s rq).Inert o := by
  constructor
  · intro m; simp only [softX, h]
  · intro st m tr; simp only [softX, h]

/-- Where the step after the body of the block of a bond goes on: a call or a deferred `%mean`, from `out`. -/
theorem softJump_target {O : Oracle σ} {scry : Noun} {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall}
    {st : σ} {m : Regs} {tr : Trace} {st' : σ} {m' : Regs} {tr' : Trace} {j' : Jmp}
    (h : softJump O scry s rq o e st m tr = some (some (.inr (st', m', tr', j')))) :
    e.kin ≠ 1 ∧ j' = jmp0 e.out := by
  unfold softJump at h
  cases h1 : takenAt s rq o e m with
  | none => rw [h1] at h; cases h
  | some ts =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : cutAll e.sur e.b.less ts with
    | none => rw [h2] at h; cases h
    | some c =>
      rw [h2] at h
      simp only [Option.bind_some] at h
      split at h
      · cases h
      · cases h3 : subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) m e.ned 1 (softKno e) with
        | none => rw [h3] at h; cases h
        | some S =>
          rw [h3] at h
          simp only [Option.bind_some] at h
          by_cases hk1 : e.kin = 1
          · rw [if_pos hk1] at h
            cases hc : O.call st e.b true [S] tr scry with
            | none => rw [hc] at h; cases h
            | some r => rw [hc] at h; cases h
          · rw [if_neg hk1] at h
            refine ⟨hk1, ?_⟩
            by_cases hk0 : e.kin = 0
            · rw [if_pos hk0] at h
              cases hc : O.call st e.b true [S] tr scry with
              | none => rw [hc] at h; cases h
              | some r =>
                rw [hc] at h
                simp only [Option.bind_some] at h
                cases ha : afterCall r.2 m tr e.pro r.1 with
                | none => rw [ha] at h; cases h
                | some x =>
                  rw [ha] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  split at h
                  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
                    exact h.2.2.2.symm
                  · cases h
            · rw [if_neg hk0] at h
              by_cases hk2 : e.kin = 2
              · rw [if_pos hk2] at h
                simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
                exact h.2.2.2.symm
              · rw [if_neg hk2] at h; cases h

/-- The hook of a well formed state sends the run to a block below `bo-gen` that is below the block of the bond
in the rank. -/
theorem softX_target {s : GenSf TM} (hok : StOK s) (rank : Nat → Nat)
    (hrankS : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → rank e.out < rank o)
    {O : Oracle σ} {scry : Noun} {rq : List Req} {o : Nat} {st : σ} {m : Regs} {tr : Trace} {st' : σ} {m' : Regs}
    {tr' : Trace} {j' : Jmp}
    (h : (softX O scry s rq).jump o st m tr = some (some (.inr (st', m', tr', j')))) :
    j'.there < s.g.bo ∧ rank j'.there < rank o := by
  simp only [softX] at h
  cases he : HoonMap.get s.soft o with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨hk, rfl⟩ := softJump_target h
    exact ⟨hok.soft.out o e he hk, hrankS o e he hk⟩

/-- The hook of a well formed state keeps the run below `bo-gen`. -/
theorem softX_closed {s : GenSf TM} (hok : StOK s) (O : Oracle σ) (scry : Noun) (rq : List Req) :
    (softX O scry s rq).Closed (fun x => x < s.g.bo) := by
  obtain ⟨rank, _, hrankS⟩ := hok.acyc
  intro o _ st m tr st' m' tr' j' h
  exact (softX_target hok rank hrankS h).1

/-- The requests at the soft labels of the call `o`, each with its place: `none` when one holds a `%lax`. -/
def pend (s : GenSf TM) (rq : List Req) (o : Nat) : Option (List Taken) := (rq.filter (atBond s o)).mapM (takePend s)

theorem takenAt_eq (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (m : Regs) :
    takenAt s rq o e m = (e.req.reverse.mapM (takeRec (unproxy s.g.cond) m)).bind fun a =>
      (pend s rq o).map fun b => a ++ b := rfl

theorem mapM_congr_mem {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_congr_mem (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases hy
  | a :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [ha, hl] at h; cases h
      | some bs =>
        rw [ha, hl] at h
        simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_mem hl y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- **The hooks of two states under two request lists do the same at the block `o`**: the same soft call, the
same registers behind the sources of its recorded requests, the same requests at its labels. -/
def HSame (s' s : GenSf TM) (rq' rq : List Req) (o : Nat) : Prop :=
  HoonMap.get s'.soft o = HoonMap.get s.soft o ∧
  ∀ e, HoonMap.get s.soft o = some e →
    (∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1) ∧ pend s' rq' o = pend s rq o

theorem HSame.same {s' s : GenSf TM} {rq' rq : List Req} {o : Nat} (h : HSame s' s rq' rq o) (O : Oracle σ)
    (scry : Noun) : Hook.Same (softX O scry s' rq') (softX O scry s rq) o := by
  have key : ∀ e, HoonMap.get s.soft o = some e → ∀ m, takenAt s' rq' o e m = takenAt s rq o e m := by
    intro e he m
    obtain ⟨hu, hp⟩ := h.2 e he
    rw [takenAt_eq, takenAt_eq, hp]
    congr 1
    refine mapM_congr_mem (fun x hx => ?_)
    unfold takeRec
    rw [hu x (List.mem_reverse.1 hx)]
  constructor
  · intro m
    simp only [softX, h.1]
    cases he : HoonMap.get s.soft o with
    | none => rfl
    | some e => simp only [softFill, key e he m]
  · intro st m tr
    simp only [softX, h.1]
    cases he : HoonMap.get s.soft o with
    | none => rfl
    | some e => simp only [softJump, key e he m]

theorem HSame.refl (s : GenSf TM) (rq : List Req) (o : Nat) : HSame s s rq rq o := ⟨rfl, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩

/-- No soft call has the block of its bond at `o` in either state. -/
theorem HSame.of_none {s' s : GenSf TM} {rq' rq : List Req} {o : Nat} (h' : HoonMap.get s'.soft o = none)
    (h : HoonMap.get s.soft o = none) : HSame s' s rq' rq o :=
  ⟨h'.trans h.symm, fun e he => by rw [h] at he; cases he⟩

/-- The requests that are at no soft label of the call `o` do not count. -/
theorem pend_filter (s : GenSf TM) (rq : List Req) (o : Nat) :
    pend s rq o = pend s (rq.filter (atBond s o)) o := by
  unfold pend; rw [List.filter_filter]; simp

/-- Two states with the same soft labels read the requests at them the same. -/
theorem pend_sofp {s' s : GenSf TM} (h : s'.sofp = s.sofp) (rq : List Req) (o : Nat) : pend s' rq o = pend s rq o := by
  unfold pend
  have h1 : atBond s' o = atBond s o := by funext q; simp only [atBond, h]
  have h2 : takePend s' = takePend s := by funext q; simp only [takePend, h]
  rw [h1, h2]

/-- The requests at soft labels. -/
def labs (s : GenSf TM) (rq : List Req) : List Req := rq.filter fun q => (HoonMap.get s.sofp q.o).isSome

theorem labs_append (s : GenSf TM) (a b : List Req) : labs s (a ++ b) = labs s a ++ labs s b := by
  simp [labs]

theorem labs_nil_of {s : GenSf TM} {rq : List Req} (h : ∀ q ∈ rq, HoonMap.get s.sofp q.o = none) : labs s rq = [] := by
  unfold labs
  exact List.filter_eq_nil_iff.2 fun q hq => by rw [h q hq]; simp

/-- Only the requests at soft labels count. -/
theorem pend_labs (s : GenSf TM) (rq : List Req) (o : Nat) : pend s rq o = pend s (labs s rq) o := by
  unfold pend labs
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun q _ => ?_
  simp only [atBond]
  cases HoonMap.get s.sofp q.o <;> simp

theorem pend_of_labs {s : GenSf TM} {rq' rq : List Req} (h : labs s rq' = labs s rq) (o : Nat) :
    pend s rq' o = pend s rq o := by
  rw [pend_labs s rq', pend_labs s rq, h]

/-- A request without its form. -/
def unform (q : Req) : Nat × Sure LS × Noun := (q.o, q.sur, q.v)

/-- The requests at soft labels, without their forms: the need of a request at a soft label holds no `%lax`
part, so its form says nothing. -/
def labsU (s : GenSf TM) (rq : List Req) : List (Nat × Sure LS × Noun) := (labs s rq).map unform

theorem labsU_append (s : GenSf TM) (a b : List Req) : labsU s (a ++ b) = labsU s a ++ labsU s b := by
  simp [labsU, labs_append]

theorem labsU_of_labs {s : GenSf TM} {a b : List Req} (h : labs s a = labs s b) : labsU s a = labsU s b := by
  unfold labsU; rw [h]

theorem labsU_nil_of {s : GenSf TM} {rq : List Req} (h : ∀ q ∈ rq, HoonMap.get s.sofp q.o = none) :
    labsU s rq = [] := by
  unfold labsU; rw [labs_nil_of h]; rfl

theorem mapM_filter_map {α β γ : Type} (A : β → Bool) (T : β → Option γ) (u : α → β) :
    ∀ L : List α, (L.filter (fun q => A (u q))).mapM (fun q => T (u q)) = ((L.map u).filter A).mapM T
  | [] => rfl
  | q :: L => by
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases h : A (u q) = true
    · rw [if_pos h, if_pos h, List.mapM_cons, List.mapM_cons, mapM_filter_map A T u L]
    · rw [if_neg h, if_neg h, mapM_filter_map A T u L]

/-- Only the block, the need and the noun of a request at a soft label count. -/
theorem pend_of_labsU {s : GenSf TM} {rq' rq : List Req} (h : labsU s rq' = labsU s rq) (o : Nat) :
    pend s rq' o = pend s rq o := by
  have key : ∀ L : List Req, pend s L o =
      (((labs s L).map unform).filter (fun x : Nat × Sure LS × Noun =>
        match HoonMap.get s.sofp x.1 with
        | some p => p.o == o
        | Option.none => false)).mapM (fun x : Nat × Sure LS × Noun =>
          (HoonMap.get s.sofp x.1).bind fun p =>
            if noLax x.2.1.ned then some (⟨x.2.2, x.2.1.ned, HoonSet.toList x.2.1.lok, p.node, p.pre⟩ : Taken)
            else Option.none) := by
    intro L
    rw [pend_labs, ← mapM_filter_map]
    rfl
  rw [key, key]
  show ((labsU s rq').filter _).mapM _ = ((labsU s rq).filter _).mapM _
  rw [h]

/-- **The hooks of a later state are the hooks of the state** at a block of the state, when the soft calls and
the proxies of the state stay and the requests at the labels of each call are the same. -/
theorem HSame.of_old {s' s : GenSf TM} {rq' rq : List Req} (hok : StOK s) {o : Nat}
    (hso : HoonMap.get s'.soft o = HoonMap.get s.soft o)
    (hc : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hp : ∀ e, HoonMap.get s.soft o = some e → pend s' rq' o = pend s rq o) : HSame s' s rq' rq o := by
  refine ⟨hso, fun e he => ⟨fun x hx => ?_, hp e he⟩⟩
  unfold unproxy
  rw [hc x.1 (hok.soft.req o e he x hx).1]

/-- The hooks of a state with the soft calls, soft labels and proxies of another, under requests that are the
same at the soft labels. -/
theorem HSame.of_labs {s' s : GenSf TM} {rq' rq : List Req} (h1 : s'.soft = s.soft) (h2 : s'.sofp = s.sofp)
    (h3 : s'.g.cond = s.g.cond) (hl : labs s rq' = labs s rq) (o : Nat) : HSame s' s rq' rq o :=
  ⟨by rw [h1], fun _ _ => ⟨fun _ _ => by rw [h3], by rw [pend_sofp h2, pend_of_labs hl]⟩⟩

theorem HSame.of_labsU {s' s : GenSf TM} {rq' rq : List Req} (h1 : s'.soft = s.soft) (h2 : s'.sofp = s.sofp)
    (h3 : s'.g.cond = s.g.cond) (hl : labsU s rq' = labsU s rq) (o : Nat) : HSame s' s rq' rq o :=
  ⟨by rw [h1], fun _ _ => ⟨fun _ _ => by rw [h3], by rw [pend_sofp h2, pend_of_labsU hl]⟩⟩

/-- A noun that is taken apart for a request at a soft label has the need of that request. -/
theorem pend_regs {s : GenSf TM} {rq : List Req} {o : Nat} {ts : List Taken} (h : pend s rq o = some ts) :
    ∀ t ∈ ts, ∃ q ∈ labs s rq, t.ned = q.sur.ned := by
  intro t ht
  unfold pend at h
  obtain ⟨q, hq, hf⟩ := mapM_mem h t ht
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  unfold takePend at hf
  cases hp : HoonMap.get s.sofp q.o with
  | none => rw [hp] at hf; cases hf
  | some p =>
    rw [hp] at hf
    simp only [Option.bind_some] at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact ⟨q, List.mem_filter.2 ⟨hq1, by rw [hp]; rfl⟩, rfl⟩
    · cases hf

/-- The hooks of a state read its soft calls, its soft labels and its proxies only. -/
theorem softX_congr (O : Oracle σ) (scry : Noun) {s' s : GenSf TM} (h1 : s'.soft = s.soft) (h2 : s'.sofp = s.sofp)
    (h3 : s'.g.cond = s.g.cond) (rq : List Req) : softX O scry s' rq = softX O scry s rq := by
  have h1' : atBond s' = atBond s := by funext o q; simp only [atBond, h2]
  have h2' : takePend s' = takePend s := by funext q; simp only [takePend, h2]
  simp only [softX, softFill, softJump, takenAt, h1, h3, h1', h2']

theorem RunS_eq (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) :
    RunS (gul := gul) w s t rq = (runSoft w.O (unpM s.g) (softX w.O gul s (rq ++ w.frames)) (rq ++ w.frames) gul w.st
      w.store w.trace t).map (·.1) := rfl

/-- **The law of an emitted hop block.**  The run from the new block is the requests at it, honoured on the
store, then the run of the old state from the target of the hop. -/
theorem RunS_emit_hop (s : GenSf TM) (t : Jmp) (hok : StOK s) (ht : t.there < s.g.bo)
    (w : World σ) (rq : List Req) :
    RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop t⟩) (jmp0 s.g.bo) rq =
      match ((rq ++ w.frames).filter (·.o == s.g.bo)).foldlM fillReq w.store with
      | Option.none => some (Tone.two w.trace)
      | some regs2 => RunS (gul := gul) { w with store := regs2 } s (renJmp (unproxy s.g.cond) t) rq := by
  have hXe : softX w.O gul (emitS s ⟨[], [], Termin.hop t⟩) (rq ++ w.frames) = softX w.O gul s (rq ++ w.frames) :=
    softX_congr _ _ rfl rfl rfl _
  rw [RunS_eq, hXe, runSoft_eq]
  have hget : HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop t⟩).g) (jmp0 s.g.bo).there =
      some ⟨[], [], Termin.hop (renJmp (unproxy s.g.cond) t)⟩ := by
    rw [get_unpM_emitS]; simp [jmp0, renBlob, renFin]
  rw [hget]
  simp only [Option.bind_some]
  rw [stepX_inert (softX_inert (hok.soft_none (Nat.le_refl _)))]
  have hstep : blockStep w.O gul ⟨[], [], Termin.hop (renJmp (unproxy s.g.cond) t)⟩
      ((rq ++ w.frames).filter (·.o == (jmp0 s.g.bo).there)) w.st w.store w.trace (jmp0 s.g.bo) =
      match ((rq ++ w.frames).filter (·.o == s.g.bo)).foldlM fillReq w.store with
      | Option.none => some (.inl (Tone.two w.trace, w.st))
      | some regs2 => some (.inr (w.st, regs2, w.trace, renJmp (unproxy s.g.cond) t)) := by
    simp only [blockStep, jmp0, evalPass, evalPassLoop, List.all_nil, if_true, Option.bind_some]
    cases List.foldlM fillReq w.store ((rq ++ w.frames).filter (·.o == s.g.bo)) with
    | none => rfl
    | some regs2 => rfl
  rw [hstep]
  cases hf : List.foldlM fillReq w.store ((rq ++ w.frames).filter (·.o == s.g.bo)) with
  | none => rfl
  | some regs2 =>
    simp only [Option.bind_some, runCont]
    rw [RunS_eq]
    congr 1
    exact runSoft_frame (fun o => o < s.g.bo)
      (fun o ho => by rw [get_unpM_emitS]; simp [Nat.ne_of_lt ho])
      (fun _ _ _ => rfl)
      (fun o _ => Hook.Same.refl _ o)
      (fun o b ho hb => unpM_closed hok o b ho hb)
      (softX_closed hok _ _ _)
      w.st regs2 w.trace _ ht

/-! ## (JUMPS): the jump targets of a state (2026-12-17, Fable 5.2, the repair of the law for F-K and F-L)

`+collapse-lazy-atom` puts ops in front of the goal's target (Hoon lines 6021 and 6029), so the frame of a call
excuses that block when the sure need of the goal holds a `%lax`.  The fork then needs to know that the code of
its no-branch never jumps to the target of its yes-branch (SPEC-CASES 8.10).  The clause: a call makes no jump to
an old block that was no jump target before, except to the targets of its goal.  Executed: harness H24, rows
`nJmp`, `pJmp`. -/

/-- `t` is no jump target of the state: no terminator of a block names it, and no open soft call of kind other
than 1 goes on from it (`out`).  The two clauses are those of `StOK.acyc`. -/
structure NoJmp (s : GenSf TM) (t : Nat) : Prop where
  blk : ∀ o b, HoonMap.get s.g.blocks o = some b → t ∉ finTargets b.fin
  out : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → e.out ≠ t

/-- The block `x` is reached from the block `a` in the open code: by the jumps of the terminators and, from the
block of the bond of an open call that is no tail call, by its `out` (the soft jump). -/
inductive Reach (s : GenSf TM) (a : Nat) : Nat → Prop
  | refl : Reach s a a
  | jmp {x : Nat} {b : Blob} {j : Jmp} : Reach s a x → HoonMap.get (unpM s.g) x = some b → j ∈ Opt.getJmps b.fin →
      Reach s a j.there
  | soft {x : Nat} {c : SoftCall} : Reach s a x → HoonMap.get s.soft x = some c → c.kin ≠ 1 → Reach s a c.out

/-- The block `t` is reached from the block `x` without passing the block `o` (the edges of `Reach`). -/
inductive Before (s : GenSf TM) (o t : Nat) : Nat → Prop
  | refl : Before s o t t
  | jmp {x : Nat} {b : Blob} {j : Jmp} : x ≠ o → HoonMap.get (unpM s.g) x = some b → j ∈ Opt.getJmps b.fin →
      Before s o t j.there → Before s o t x
  | soft {x : Nat} {c : SoftCall} : x ≠ o → HoonMap.get s.soft x = some c → c.kin ≠ 1 → Before s o t c.out →
      Before s o t x

/-- **(JUMPS)** from `s` to `s'` with the excused targets `T`: an old block that is not in `T` and is no jump
target of `s` is none of `s'`. -/
def Jmps (s s' : GenSf TM) (T : Nat → Prop) : Prop := ∀ t, t < s.g.bo → ¬ T t → NoJmp s t → NoJmp s' t

/-- No target is excused. -/
def NoT : Nat → Prop := fun _ => False

/-- A block at or above `bo-gen` is no jump target. -/
theorem NoJmp.of_ge {s : GenSf TM} (h : StOK s) {t : Nat} (ht : s.g.bo ≤ t) : NoJmp s t :=
  ⟨fun o b hb hm => by have := (h.lab o b hb).2 t hm; omega,
   fun o e he hk hm => by have := h.soft.out o e he hk; omega⟩

/-- The open code has the jump targets of the blocks. -/
theorem NoJmp.opn {s : GenSf TM} {t : Nat} (h : NoJmp s t) {o : Nat} {b : Blob}
    (hb : HoonMap.get (unpM s.g) o = some b) : t ∉ finTargets b.fin := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    simp only [renBlob, finTargets_renFin]
    exact h.blk o b0 hg

/-- `NoJmp` of a state whose blocks have old jump targets or do not jump to `t`, and whose soft calls go on where
old ones do or not from `t`. -/
theorem NoJmp.mono {s s' : GenSf TM} {t : Nat} (h : NoJmp s t)
    (hb : ∀ o b', HoonMap.get s'.g.blocks o = some b' →
      (∃ o0 b, HoonMap.get s.g.blocks o0 = some b ∧ finTargets b'.fin = finTargets b.fin) ∨ t ∉ finTargets b'.fin)
    (hs : ∀ o c', HoonMap.get s'.soft o = some c' → c'.kin ≠ 1 →
      (∃ o0 c, HoonMap.get s.soft o0 = some c ∧ c'.out = c.out ∧ c'.kin = c.kin) ∨ c'.out ≠ t) : NoJmp s' t := by
  refine ⟨fun o b' hb' => ?_, fun o c' hc' hk => ?_⟩
  · rcases hb o b' hb' with ⟨o0, b, hb0, e⟩ | hn
    · rw [e]; exact h.blk o0 b hb0
    · exact hn
  · rcases hs o c' hc' hk with ⟨o0, c, hc, e1, e2⟩ | hn
    · rw [e1]; exact h.out o0 c hc (by rw [← e2]; exact hk)
    · exact hn

/-- The same over the open code. -/
theorem NoJmp.monoU {s s' : GenSf TM} {t : Nat} (h : NoJmp s t)
    (hb : ∀ o b', HoonMap.get (unpM s'.g) o = some b' →
      (∃ o0 b, HoonMap.get (unpM s.g) o0 = some b ∧ finTargets b'.fin = finTargets b.fin) ∨ t ∉ finTargets b'.fin)
    (hs : ∀ o c', HoonMap.get s'.soft o = some c' → c'.kin ≠ 1 →
      (∃ o0 c, HoonMap.get s.soft o0 = some c ∧ c'.out = c.out ∧ c'.kin = c.kin) ∨ c'.out ≠ t) : NoJmp s' t := by
  refine h.mono (fun o b' hb' => ?_) hs
  have hu : HoonMap.get (unpM s'.g) o = some (renBlob (unproxy s'.g.cond) b') := by rw [get_unpM, hb']; rfl
  rcases hb o _ hu with ⟨o0, b, hb0, e⟩ | hn
  · rw [get_unpM] at hb0
    cases hg : HoonMap.get s.g.blocks o0 with
    | none => rw [hg] at hb0; cases hb0
    | some b0 =>
      rw [hg] at hb0
      simp only [Option.map_some, Option.some.injEq] at hb0
      refine Or.inl ⟨o0, b0, hg, ?_⟩
      rw [← hb0] at e
      simpa only [renBlob, finTargets_renFin] using e
  · exact Or.inr (by simpa only [renBlob, finTargets_renFin] using hn)

/-- The same soft calls. -/
theorem NoJmp.soft_eq {s s' : GenSf TM} (hso : s'.soft = s.soft) (o : Nat) (c' : SoftCall)
    (hc : HoonMap.get s'.soft o = some c') (_ : c'.kin ≠ 1) (t : Nat) :
    (∃ o0 c, HoonMap.get s.soft o0 = some c ∧ c'.out = c.out ∧ c'.kin = c.kin) ∨ c'.out ≠ t :=
  Or.inl ⟨o, c', by rw [← hso]; exact hc, rfl, rfl⟩

/-- The same blocks and soft calls. -/
theorem NoJmp.same {s s' : GenSf TM} {t : Nat} (h : NoJmp s t) (hg : s'.g.blocks = s.g.blocks)
    (hso : s'.soft = s.soft) : NoJmp s' t :=
  ⟨fun o b hb => h.blk o b (by rw [← hg]; exact hb), fun o e he => h.out o e (by rw [← hso]; exact he)⟩

/-- After `+emit` of a block that does not jump to `t`. -/
theorem NoJmp.emit {s : GenSf TM} {t : Nat} (h : NoJmp s t) (b : Blob) (hb : t ∉ finTargets b.fin) :
    NoJmp (emitS s b) t := by
  refine ⟨fun o b' hg => ?_, h.out⟩
  simp only [emitS, HoonMap.get_put] at hg
  split at hg
  · simp only [Option.some.injEq] at hg
    rw [← hg]; exact hb
  · exact h.blk o b' hg

theorem Jmps.refl (s : GenSf TM) (T : Nat → Prop) : Jmps s s T := fun _ _ _ h => h

theorem Jmps.trans {s s' s'' : GenSf TM} {T T' : Nat → Prop} (h1 : Jmps s s' T) (h2 : Jmps s' s'' T')
    (hbo : s.g.bo ≤ s'.g.bo) (hT : ∀ t, t < s.g.bo → T' t → T t) : Jmps s s'' T :=
  fun t ht hn h => h2 t (by omega) (fun h' => hn (hT t ht h')) (h1 t ht hn h)

theorem Jmps.wide {s s' : GenSf TM} {T T' : Nat → Prop} (h : Jmps s s' T) (hT : ∀ t, t < s.g.bo → T t → T' t) :
    Jmps s s' T' := fun t ht hn => h t ht (fun h' => hn (hT t ht h'))

/-- From an earlier base state with the same blocks and soft calls. -/
theorem Jmps.base {sa sa' sb : GenSf TM} {T : Nat → Prop} (h : Jmps sa' sb T) (hbo : sa.g.bo ≤ sa'.g.bo)
    (hg : sa'.g.blocks = sa.g.blocks) (hs : sa'.soft = sa.soft) : Jmps sa sb T :=
  fun t ht hn hj => h t (by omega) hn (hj.same hg hs)

/-- The same blocks and soft calls. -/
theorem Jmps.same {s s' : GenSf TM} {T : Nat → Prop} (hg : s'.g.blocks = s.g.blocks) (hso : s'.soft = s.soft) :
    Jmps s s' T := fun _ _ _ h => h.same hg hso

/-- `+emit` of a block that jumps to excused targets only. -/
theorem Jmps.emit (s : GenSf TM) {T : Nat → Prop} (b : Blob) (hb : ∀ t ∈ finTargets b.fin, s.g.bo ≤ t ∨ T t) :
    Jmps s (emitS s b) T :=
  fun t ht hn h => h.emit b (fun hm => by
    rcases hb t hm with h' | h'
    · omega
    · exact hn h')

/-- `+emit` from a state that has the blocks and the soft calls of `sa`. -/
theorem Jmps.emitOf {sa s : GenSf TM} {T : Nat → Prop} (hg : s.g.blocks = sa.g.blocks) (hso : s.soft = sa.soft)
    (hbo : sa.g.bo ≤ s.g.bo) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, sa.g.bo ≤ t ∨ T t) :
    Jmps sa (emitS s b) T :=
  fun t ht hn h => (h.same hg hso).emit b (fun hm => by
    rcases hb t hm with h' | h'
    · omega
    · exact hn h')

/-- (JUMPS) over the open code: every block of the state after has the jump targets of a block before, or jumps
to new blocks and excused targets only; the same of the soft calls. -/
theorem Jmps.ofU {s s' : GenSf TM} {T : Nat → Prop}
    (hb : ∀ o b', HoonMap.get (unpM s'.g) o = some b' →
      (∃ o0 b, HoonMap.get (unpM s.g) o0 = some b ∧ finTargets b'.fin = finTargets b.fin) ∨
        ∀ t ∈ finTargets b'.fin, s.g.bo ≤ t ∨ T t)
    (hs : ∀ o c', HoonMap.get s'.soft o = some c' → c'.kin ≠ 1 →
      (∃ o0 c, HoonMap.get s.soft o0 = some c ∧ c'.out = c.out ∧ c'.kin = c.kin) ∨ s.g.bo ≤ c'.out ∨ T c'.out) :
    Jmps s s' T := by
  intro t ht hn h
  refine h.monoU (fun o b' hb' => (hb o b' hb').imp id (fun h' hm => ?_))
    (fun o c' hc' hk => (hs o c' hc' hk).imp id (fun h' e => ?_))
  · rcases h' t hm with h2 | h2
    · omega
    · exact hn h2
  · rcases h' with h2 | h2
    · omega
    · exact hn (e ▸ h2)

/-- (JUMPS) over the open code when the old blocks keep their jump targets and the soft calls are the same. -/
theorem Jmps.ofKeep {s s' : GenSf TM} {T : Nat → Prop} (hso : s'.soft = s.soft)
    (hb : ∀ o b', HoonMap.get (unpM s'.g) o = some b' →
      (∃ o0 b, HoonMap.get (unpM s.g) o0 = some b ∧ finTargets b'.fin = finTargets b.fin) ∨
        ∀ t ∈ finTargets b'.fin, s.g.bo ≤ t ∨ T t) : Jmps s s' T :=
  Jmps.ofU hb (fun o c' hc' _ => Or.inl ⟨o, c', by rw [← hso]; exact hc', rfl, rfl⟩)

/-- A block with ops put in front has the same jump targets. -/
theorem Jmps.prepU {s s' : GenSf TM} {T : Nat → Prop} (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩) : Jmps s s' T :=
  Jmps.ofKeep hso (fun o b' hb' => by
    rw [hb o] at hb'
    cases hg : HoonMap.get (unpM s.g) o with
    | none => rw [hg] at hb'; cases hb'
    | some b =>
      rw [hg] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb'
      exact Or.inl ⟨o, b, hg, by rw [← hb']⟩)

/-- A block with ops put in front has the same jump targets: `NoJmp` of every label holds on (thirtieth run). -/
theorem NoJmp.prepU {s s' : GenSf TM} {t : Nat} (h : NoJmp s t) (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩) : NoJmp s' t :=
  h.monoU (fun o b' hb' => by
    rw [hb o] at hb'
    cases hg : HoonMap.get (unpM s.g) o with
    | none => rw [hg] at hb'; cases hb'
    | some b =>
      rw [hg] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb'
      exact Or.inl ⟨o, b, hg, by rw [← hb']⟩) (fun o c' hc' hk => NoJmp.soft_eq hso o c' hc' hk t)

/-- After `+emit` from a state that has the blocks and the soft calls of `sa`. -/
theorem NoJmp.emitOf {sa s : GenSf TM} {t : Nat} (h : NoJmp sa t) (hg : s.g.blocks = sa.g.blocks)
    (hso : s.soft = sa.soft) (b : Blob) (hb : t ∉ finTargets b.fin) : NoJmp (emitS s b) t :=
  (h.same hg hso).emit b hb

/-! ## (OWN): the blocks that an open call owns take no entry of a need in flight (2026-12-20, Fable 5.2)

`+soft-bond` puts `last` between the block of the bond and the block of the call (`plain`).  Both belong to the
call: `+soft-emit` rewrites them.  A need in flight puts ops in front of the blocks of its entries, and in front
of the target when its sure part holds a `%lax`; were such a block `plain` of an open call, the call's block
would no longer be the one op of the call (R3 of the finish track).  The clause is stated by identity, not by
the order of the labels.  Executed: harness H53, rows `sGoalTOwn`, `sGoalEOwn`, `sNexTOwn`, `sNexEOwn`. -/

/-- `plain` of an open soft call is below `bo-gen`: `last` hops to it ((SHAPE)). -/
theorem StOK.plain_lt {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c) :
    c.plain < s.g.bo := by
  obtain ⟨b, g, _, f⟩ := (h.dom.shape o c hc).last
  exact (h.lab _ b g).2 _ (by rw [f]; simp [finTargets, jmp0])

/-- A label of an open call is below `bo-gen` ((SHAPE), (EPI-LT)). -/
theorem StOK.ownLab_lt {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c)
    {x : Nat} (hx : OwnLab o c x) : x < s.g.bo := by
  rcases hx with e | e | e | e | ⟨hk, body, ha⟩
  · rw [e]; exact h.head_lt hc
  · rw [e]; exact h.key_lt hc
  · rw [e]; exact h.last_lt hc
  · rw [e]; exact h.plain_lt hc
  · exact h.soft.epi o c hc hk x body ha

/-- **(OWN)**: the label `o` is neither `last` nor `plain` of an open soft call. -/
def Own (s : GenSf TM) (o : Nat) : Prop :=
  ∀ x c, HoonMap.get s.soft x = some c → o ≠ c.last ∧ o ≠ c.plain ∧
    ∀ ep body, c.kin = 2 → c.aux = some (ep, body) → o ≠ ep

/-- A label at or above `bo-gen` belongs to no call. -/
theorem Own.of_ge {s : GenSf TM} (h : StOK s) {o : Nat} (ho : s.g.bo ≤ o) : Own s o := fun x c hc => by
  have h1 := h.last_lt hc
  have h2 := h.plain_lt hc
  exact ⟨by omega, by omega, fun ep body hk ha => by have := h.soft.epi x c hc hk ep body ha; omega⟩

/-! ### (REQ-NODES): the nodes of the recorded requests (since 2026-12-21, run 33)

The fact (N) behind (TRIES-ANY-RE) as a clause of the state, carried by the frame of (OWN) like (REQ-SHAPE): the
nodes of the recorded requests of an open call are apart, and ((LAB-REQ)) the node of a soft label is apart from
the node of every recorded request of its call.  A gate that records at a label retires the label.  Executed
first: harness H57 and H64, rows `s7ReqNodes` (629,850 recorded requests) and `s7LabReq` (77,403), 0 false. -/

/-- (REQ-NODES) of a state. -/
def ReqN (s : GenSf TM) : Prop :=
  (∀ o c, HoonMap.get s.soft o = some c → c.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1) ∧
  ∀ l p, HoonMap.get s.sofp l = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    ∀ x ∈ c.req, NApart p.node x.2.2.1

/-- Every soft label of the later state names the call of a label of the earlier state, at a node that is apart
from whatever the node of that label is apart from (the same label; the same node under a new name, `+soft-from`;
a piece, `+soft-split`, `+soft-into`). -/
def LabSub (s s' : GenSf TM) : Prop :=
  ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
    ∀ m, NApart p.node m → NApart p'.node m

theorem LabSub.of_eq {s s' : GenSf TM} (h : s'.sofp = s.sofp) : LabSub s s' :=
  fun l' p' hl => ⟨l', p', by rw [← h]; exact hl, rfl, fun _ hm => hm⟩

theorem LabSub.of_sub {s s' : GenSf TM} (h : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p) :
    LabSub s s' :=
  fun l' p' hl => ⟨l', p', h l' p' hl, rfl, fun _ hm => hm⟩

theorem LabSub.trans {s s' s'' : GenSf TM} (h1 : LabSub s s') (h2 : LabSub s' s'') : LabSub s s'' :=
  fun l'' p'' hl => by
    obtain ⟨l', p', hl', e1, f1⟩ := h2 l'' p'' hl
    obtain ⟨l, p, hl0, e2, f2⟩ := h1 l' p' hl'
    exact ⟨l, p, hl0, e1.trans e2, fun m hm => f1 m (f2 m hm)⟩

/-- (REQ-NODES) behind a step that keeps the open calls. -/
theorem ReqN.sub {s s' : GenSf TM} (h : ReqN s) (hso : s'.soft = s.soft) (hL : LabSub s s') : ReqN s' := by
  refine ⟨fun o c hc => h.1 o c (by rw [← hso]; exact hc), fun l' p' hl c hc x hx => ?_⟩
  obtain ⟨l, p, hl0, e, f⟩ := hL l' p' hl
  exact f _ (h.2 l p hl0 c (by rw [← e, ← hso]; exact hc) x hx)

/-- A state with no soft call open has (REQ-NODES). -/
theorem ReqN.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : ReqN s :=
  ⟨fun o c hc => (by rw [h o] at hc; cases hc), fun _ p _ c hc => (by rw [h p.o] at hc; cases hc)⟩

/-- **(REQ-NODES) behind a walk that records**: the labels `Lo` are retired, the call `o` gets the records
`R o` in front of its requests; the nodes of the records at a call are apart, and a node apart from the node of
every label of `Lo` of the call is apart from the node of every record at it. -/
theorem ReqN.walk {s s' : GenSf TM} {Lo : List Nat} {R : Nat → List (Nat × Need × Nat × Nat)} (h : ReqN s)
    (hsofp : ∀ l, HoonMap.get s'.sofp l = if l ∈ Lo then none else HoonMap.get s.sofp l)
    (hsoft : ∀ o, HoonMap.get s'.soft o = (HoonMap.get s.soft o).map fun e => { e with req := R o ++ e.req })
    (hN : NodesOK s.sofp)
    (hrnd : ∀ o, (R o).Pairwise (fun a b => NApart a.2.2.1 b.2.2.1) ∧
      ∀ m, (∀ l ∈ Lo, ∀ p, HoonMap.get s.sofp l = some p → p.o = o → NApart p.node m) →
        ∀ x ∈ R o, NApart x.2.2.1 m) : ReqN s' := by
  obtain ⟨hP, hLb⟩ := h
  refine ⟨fun o c' hc' => ?_, fun l p' hl c' hc' x hx => ?_⟩
  · rw [hsoft] at hc'
    obtain ⟨c, hc0, rfl⟩ := Option.map_eq_some_iff.1 hc'
    obtain ⟨a, b⟩ := hrnd o
    exact List.pairwise_append.2 ⟨a, hP o c hc0, fun x hx y hy =>
      b y.2.2.1 (fun l _ p hp ho => hLb l p hp c (by rw [ho]; exact hc0) y hy) x hx⟩
  · rw [hsofp] at hl
    by_cases hin : l ∈ Lo
    · rw [if_pos hin] at hl; cases hl
    · rw [if_neg hin] at hl
      rw [hsoft] at hc'
      obtain ⟨c, hc0, rfl⟩ := Option.map_eq_some_iff.1 hc'
      rcases List.mem_append.1 hx with hx | hx
      · exact NApart.symm ((hrnd p'.o).2 p'.node (fun l0 hl0 p hp ho =>
          hN l0 l p p' hp hl (fun e => hin (by rw [← e]; exact hl0)) ho) x hx)
      · exact hLb l p' hl c hc0 x hx

/-! ### (BOND-POS): the block of the bond by position (since 2026-12-21, runs 33 and 34)

The state clause behind fact (F) of the recorded requests (`ReqFree`): its theory is in `RunBondPos.lean`.  The
definition is here because the frame of (OWN) carries it (thirty-fourth run), with the default of the carrier:
a step that keeps the open calls, makes no soft label and leaves the open code of every block of a bond as it
was (`BFr`) keeps (BOND-POS) (`BondPos.frame`). -/

/-- **(BOND-POS)**: no op of the body of the block of the bond of an open call names a register that stands
strictly below the top of the callee's need at the node of a recorded request of the call (first half), or at
the node of a soft label of the call (second half).  A node 0 is no part of the callee's subject and is left
out.  Since the thirty-fourth run it reads the block in the OPEN code (`unpM`, the proxies read through), which
is what the frames of the law and the gate of `+lerf` speak of; a register of the callee's need is no proxy
(`CallShape.nprox`), so the raw block has the same fact (`BondPos.raw`).  Executed on the raw blocks: harness
H66, rows `s7BondPosR`, `s7BondPosL`. -/
def BondPos (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get (unpM s.g) o = some bO →
    ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op,
      (∀ q ∈ c.req, q.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 q.2.2.1 y) ∧
      ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y

/-- **The frame of the bonds**: the open code of the block of the bond of every call open before the step is
the same behind it. -/
def BFr (s s' : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o

theorem BFr.refl (s : GenSf TM) : BFr s s := fun _ _ _ => rfl

/-- The open code is the same at every label. -/
theorem BFr.of_all {s s' : GenSf TM} (h : ∀ o, HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o) : BFr s s' :=
  fun o _ _ => h o

theorem BFr.of_eq {s s' : GenSf TM} (h : unpM s'.g = unpM s.g) : BFr s s' := fun o _ _ => by rw [h]

/-- The open code below the old `bo-gen` is the same (the block of a bond is below `bo-gen`). -/
theorem BFr.of_lt {s s' : GenSf TM} (hok : StOK s)
    (h : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o) : BFr s s' :=
  fun o _ hc => h o (hok.key_lt hc)

theorem BFr.trans {s s' s'' : GenSf TM} (h1 : BFr s s') (h2 : BFr s' s'') (hso : s'.soft = s.soft) : BFr s s'' :=
  fun o c hc => (h2 o c (by rw [hso]; exact hc)).trans (h1 o c hc)

/-- **(BOND-POS) behind a step that keeps the open calls, makes no soft label and changes the open code of no
block of a bond.** -/
theorem BondPos.frame {s s' : GenSf TM} (hB : BondPos s) (hso : s'.soft = s.soft)
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p) (hbf : BFr s s') :
    BondPos s' := by
  intro o c hc bO hbO op hop y hy
  rw [hso] at hc
  rw [hbf o c hc] at hbO
  obtain ⟨h1, h2⟩ := hB o c hc bO hbO op hop y hy
  exact ⟨h1, fun l p hl => h2 l p (hsp l p hl)⟩

/-- A state with no soft call open has (BOND-POS). -/
theorem BondPos.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : BondPos s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- The node `n` is inside the node `a`, or is no node (0). -/
def Sub (a n : Nat) : Prop := n = 0 ∨ (a ≠ 0 ∧ under a n)

/-- **The pure facts about nodes and needs that the gates of (BOND-POS) use**, as ONE hypothesis of the gates.
They are theorems (`bAlg` of `RunBondAlg.lean` proves the structure); their proofs are in files that the laws
do not import (`RunMedeSoft.lean`, `RunSoftGate.lean`, `RunEntStep.lean`), so a gate that a law cites takes them
as an argument and `run_bondPos` hands them in.  No top takes it. -/
structure BAlg : Prop where
  refl : ∀ a, under a a
  one : ∀ n, 1 ≤ n → under 1 n
  up : ∀ (cn : Need) (a n m y : Nat), 1 ≤ a → under a n → under n m → BelowAt cn a m y → BelowAt cn a n y
  nmem : ∀ (cn : Need) (a node y : Nat), y ∉ flattenNeed cn → ¬ BelowAt cn a node y
  apart : ∀ (cn : Need) (n k y : Nat), (flattenNeed cn).Nodup → RegAt cn 1 n y → k ≠ 0 → NApart n k →
    ¬ BelowAt cn 1 k y
  below : ∀ (cn : Need) (node : Nat) (e : Need) (pre y : Nat), node ≠ 0 → pre ≠ 0 → ShapeE cn node e pre →
    BelowAt cn 1 node y → y ∈ flattenNeed e
  sub : ∀ a b n, NApart a b → Sub a n → NApart n b

theorem BAlg.subRefl (al : BAlg) (a : Nat) : Sub a a := by
  by_cases h : a = 0
  · exact Or.inl h
  · exact Or.inr ⟨h, al.refl a⟩

/-- **What a step owes to (BOND-POS)** (the frame that the gates of a soft call are to pay; used by no law
yet).  A step keeps (BOND-POS) when (1) every open call behind it is the open call at the same block before it,
with the same callee's need, and each of its recorded requests is an old one or is at a node at or under the
node of an old soft label of the call (`Sub`); (2) every soft label behind it names the call of an old soft
label, at a node at or under the node of that label; (3) the body of the block of the bond of every open call
is the old body with ops in front, and each of these ops names only registers that stand strictly below the top
at no node of a recorded request and of a soft label of the call in the state behind. -/
theorem BondPos.step {s s' : GenSf TM} (h : BondPos s) (al : BAlg)
    (hso : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.ned = c.ned ∧
      ∀ q ∈ c'.req, q ∈ c.req ∨ ∃ l p, HoonMap.get s.sofp l = some p ∧ p.o = o ∧ Sub p.node q.2.2.1)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node)
    (hbl : ∀ o c', HoonMap.get s'.soft o = some c' → ∀ b', HoonMap.get (unpM s'.g) o = some b' →
      ∃ b K, HoonMap.get (unpM s.g) o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op,
          (∀ q ∈ c'.req, q.2.2.1 ≠ 0 → ¬ BelowAt c'.ned 1 q.2.2.1 y) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c'.ned 1 p.node y) :
    BondPos s' := by
  intro o c' hc' b' hb' op hop y hy
  obtain ⟨c, hc, hned, hreq⟩ := hso o c' hc'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  rw [hbody] at hop
  rcases List.mem_append.1 hop with hop | hop
  · exact hK op hop y hy
  · have h0 := h o c hc b hb op hop y hy
    have up : ∀ (l : Nat) (p : SoftPart) (m : Nat), HoonMap.get s.sofp l = some p → p.o = o → Sub p.node m →
        m ≠ 0 → ¬ BelowAt c.ned 1 m y := by
      intro l p m hp hpo hsub hm hbel
      rcases hsub with e | ⟨hp0, hu⟩
      · exact hm e
      · exact h0.2 l p hp hpo hp0
          (al.up c.ned 1 p.node m y (Nat.le_refl 1) (al.one _ (by omega)) hu hbel)
    refine ⟨fun q hq hq0 hbel => ?_, fun l' p' hp' ho' hn0 hbel => ?_⟩
    · rw [hned] at hbel
      rcases hreq q hq with hq' | ⟨l, p, hp, hpo, hsub⟩
      · exact h0.1 q hq' hq0 hbel
      · exact up l p _ hp hpo hsub hq0 hbel
    · rw [hned] at hbel
      obtain ⟨l, p, hp, hpo, hsub⟩ := hsp l' p' hp'
      exact up l p _ hp (by rw [← hpo]; exact ho') hsub hn0 hbel

/-- The open code of an old block is the same behind an `+emit`. -/
theorem BFr.emit {s : GenSf TM} (hok : StOK s) (b : Blob) : BFr s (emitS s b) :=
  BFr.of_lt hok (fun o ho => by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt ho)])

/-- The registers of the needs of the recorded requests of a call, oldest record first. -/
def recRegs (c : SoftCall) : List Nat := c.req.reverse.flatMap fun q => flattenNeed q.2.1

/-- **(REC-W)** (thirty-ninth run; the lemmas in `RunRecW.lean`): the registers of the records of an open call
are distinct, and no op of the block of its bond writes one (in the open code). -/
def RecW (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → (recRegs c).Nodup ∧
    ∀ b, HoonMap.get (unpM s.g) o = some b → ∀ r ∈ recRegs c, r ∉ b.body.filterMap Opt.aliasDst

theorem RecW.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : RecW s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- **(REC-W) behind a step that keeps the open calls and the open code of the blocks of their bonds.** -/
theorem RecW.frame {s s' : GenSf TM} (h : RecW s) (hso : s'.soft = s.soft) (hbf : BFr s s') : RecW s' := by
  intro o c hc
  rw [hso] at hc
  obtain ⟨h1, h2⟩ := h o c hc
  refine ⟨h1, fun b hb => ?_⟩
  rw [hbf o c hc] at hb
  exact h2 b hb

/-- **The half (BOND-POS) of the frame** (the statement of `BK` until the fortieth run): the step keeps
(BOND-POS), given (REQ-NODES) with (LAB-REQ) before it and the pure facts `BAlg` (theorems, `bAlg`). -/
def BKP (s s' : GenSf TM) : Prop := BAlg → ReqN s → BondPos s → BondPos s'

theorem BKP.refl (s : GenSf TM) : BKP s s := fun _ _ h => h

/-- A step that keeps the open calls, makes no soft label and changes the open code of no block of a bond. -/
theorem BKP.frame {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbf : BFr s s')
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p) : BKP s s' :=
  fun _ _ hB => hB.frame hso hsp hbf

theorem BKP.frameEq {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbf : BFr s s') (hsp : s'.sofp = s.sofp) :
    BKP s s' :=
  BKP.frame hso hbf (fun l p h => by rw [hsp] at h; exact h)

/-- **The frame of (BOND-POS) and (REC-W)**, which the frame of (OWN) carries (since the thirty-fourth run for
(BOND-POS), since the fortieth for (REC-W)): the step keeps the two, given (REQ-NODES) with (LAB-REQ) before it
and the pure facts `BAlg` (theorems, `bAlg`).  A site pays the two halves apart (`BK.mk`). -/
def BK (s s' : GenSf TM) : Prop := BAlg → ReqN s → BondPos s ∧ RecW s → BondPos s' ∧ RecW s'

theorem BK.mk {s s' : GenSf TM} (h1 : BKP s s') (h2 : RecW s → RecW s') : BK s s' :=
  fun al hR hB => ⟨h1 al hR hB.1, h2 hB.2⟩

theorem BK.refl (s : GenSf TM) : BK s s := fun _ _ h => h

/-- A step that keeps the open calls, makes no soft label and changes the open code of no block of a bond. -/
theorem BK.frame {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbf : BFr s s')
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p) : BK s s' :=
  BK.mk (BKP.frame hso hbf hsp) (fun h => h.frame hso hbf)

theorem BK.frameEq {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbf : BFr s s') (hsp : s'.sofp = s.sofp) :
    BK s s' :=
  BK.frame hso hbf (fun l p h => by rw [hsp] at h; exact h)

/-- **(REQ-NORM)** of a state: every recorded request of every open call has a normal need. -/
def ReqNorm (s : GenSf TM) : Prop := ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, NormT q.2.1

/-- Every call of the later state is a call of the earlier one with the same `last` and `plain`: (OWN) of every
label is kept (the steps that open no call). -/
def OwnAll (s s' : GenSf TM) : Prop :=
  (∀ x c', HoonMap.get s'.soft x = some c' → ∃ x0 c, HoonMap.get s.soft x0 = some c ∧ c'.last = c.last ∧
    c'.plain = c.plain ∧ c'.ned = c.ned ∧ (∀ q ∈ c'.req, q ∈ c.req ∨ (ReqSh c' q ∧ NormT q.2.1)) ∧ c'.kin = c.kin ∧
    c'.aux = c.aux) ∧ (ReqN s → ReqN s') ∧ BK s s'

theorem Own.all {s s' : GenSf TM} {o : Nat} (h : Own s o) (hA : OwnAll s s') : Own s' o := fun x c' hc' => by
  obtain ⟨x0, c, hc, e1, e2, _, _, e5, e6⟩ := hA.1 x c' hc'
  rw [e1, e2, e5, e6]
  exact h x0 c hc

theorem OwnAll.refl (s : GenSf TM) : OwnAll s s :=
  ⟨fun x c hc => ⟨x, c, hc, rfl, rfl, rfl, fun _ h => Or.inl h, rfl, rfl⟩, fun h => h, BK.refl s⟩

/-- The steps that keep the open calls; the soft labels are the same unless said otherwise (`LabSub`). -/
theorem OwnAll.same {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbk : BK s s')
    (hsp : LabSub s s' := by exact LabSub.of_eq rfl) : OwnAll s s' :=
  ⟨fun x c hc => ⟨x, c, by rw [← hso]; exact hc, rfl, rfl, rfl, fun _ h => Or.inl h, rfl, rfl⟩,
    fun h => h.sub hso hsp, hbk⟩

/-- The steps that keep the open calls and the soft labels, and change the open code of no block of a bond. -/
theorem OwnAll.sameF {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbf : BFr s s')
    (hsp : s'.sofp = s.sofp := by rfl) : OwnAll s s' :=
  OwnAll.same hso (BK.frameEq hso hbf hsp) (LabSub.of_eq hsp)

theorem OwnAll.trans {s s' s'' : GenSf TM} (h1 : OwnAll s s') (h2 : OwnAll s' s'') : OwnAll s s'' :=
  ⟨fun x c'' hc'' => by
    obtain ⟨x1, c', hc', e1, e2, e3, e4, e5, e6⟩ := h2.1 x c'' hc''
    obtain ⟨x0, c, hc, d1, d2, d3, d4, d5, d6⟩ := h1.1 x1 c' hc'
    refine ⟨x0, c, hc, e1.trans d1, e2.trans d2, e3.trans d3, fun q hq => ?_, e5.trans d5, e6.trans d6⟩
    rcases e4 q hq with h | h
    · rcases d4 q h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1.ned e3.symm, h'.2⟩
    · exact Or.inr h, fun h => h2.2.1 (h1.2.1 h), fun al h hB => h2.2.2 al (h1.2.1 h) (h1.2.2 al h hB)⟩

/-- **(REQ-SHAPE) is kept by a step that opens no call** and records only requests of the shape. -/
theorem OwnAll.reqSh {s s' : GenSf TM} (h : OwnAll s s') (hR : ReqShAll s) : ReqShAll s' := fun x c' hc' q hq => by
  obtain ⟨x0, c, hc, _, _, e3, e4, _⟩ := h.1 x c' hc'
  rcases e4 q hq with h' | h'
  · exact (hR x0 c hc q h').ned e3.symm
  · exact h'.1

/-- (REQ-NORM) of a state with the same soft calls. -/
theorem ReqNorm.same {s s' : GenSf TM} (h : ReqNorm s) (hso : s'.soft = s.soft) : ReqNorm s' :=
  fun o c hc => h o c (by rw [← hso]; exact hc)

/-- **(REQ-NORM) is kept by a step that opens no call** and records only requests with a normal need (since
2026-12-23, run 44). -/
theorem OwnAll.reqNorm {s s' : GenSf TM} (h : OwnAll s s') (hR : ReqNorm s) : ReqNorm s' := fun x c' hc' q hq => by
  obtain ⟨x0, c, hc, _, _, _, e4, _⟩ := h.1 x c' hc'
  rcases e4 q hq with h' | h'
  · exact hR x0 c hc q h'
  · exact h'.2

theorem Own.same {s s' : GenSf TM} {o : Nat} (h : Own s o) (hso : s'.soft = s.soft) : Own s' o :=
  fun x c hc => h x c (by rw [← hso]; exact hc)

/-- **The frame of (OWN)**: an old label that belongs to no call of the state before belongs to none of the
state after (a call that the step opens has `last` and `plain` at new blocks). -/
def Owns (s s' : GenSf TM) : Prop :=
  (∀ o, o < s.g.bo → Own s o → Own s' o) ∧ ((ReqShAll s → ReqShAll s') ∧ (ReqNorm s → ReqNorm s')) ∧ (ReqN s → ReqN s') ∧ BK s s'

theorem Owns.refl (s : GenSf TM) : Owns s s := ⟨fun _ _ h => h, ⟨fun h => h, fun h => h⟩, fun h => h, BK.refl s⟩

theorem OwnAll.owns {s s' : GenSf TM} (h : OwnAll s s') : Owns s s' :=
  ⟨fun _ _ ho => ho.all h, ⟨h.reqSh, h.reqNorm⟩, h.2.1, h.2.2⟩

theorem Owns.same {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbk : BK s s')
    (hsp : LabSub s s' := by exact LabSub.of_eq rfl) : Owns s s' := (OwnAll.same hso hbk hsp).owns

theorem Owns.sameF {s s' : GenSf TM} (hso : s'.soft = s.soft) (hbf : BFr s s')
    (hsp : s'.sofp = s.sofp := by rfl) : Owns s s' := (OwnAll.sameF hso hbf hsp).owns

theorem Owns.trans {s s' s'' : GenSf TM} (h1 : Owns s s') (h2 : Owns s' s'') (hbo : s.g.bo ≤ s'.g.bo) :
    Owns s s'' :=
  ⟨fun o ho h => h2.1 o (Nat.lt_of_lt_of_le ho hbo) (h1.1 o ho h),
    ⟨fun h => h2.2.1.1 (h1.2.1.1 h), fun h => h2.2.1.2 (h1.2.1.2 h)⟩,
    fun h => h2.2.2.1 (h1.2.2.1 h), fun al h hB => h2.2.2.2 al (h1.2.2.1 h) (h1.2.2.2 al h hB)⟩

/-- **The frame of (OWN) but for the labels `ex`** (since 2026-12-21, run 34): what the birth of a deferred
`%mean` keeps.  Its epilogue is an OLD block of the state in which the call is born (`+emit` gave it before the
hinted formula was compiled), so the label of the epilogue is the one old label that the birth takes. -/
def OwnsX (ex : Nat → Prop) (s s' : GenSf TM) : Prop :=
  (∀ o, o < s.g.bo → ¬ ex o → Own s o → Own s' o) ∧ ((ReqShAll s → ReqShAll s') ∧ (ReqNorm s → ReqNorm s')) ∧ (ReqN s → ReqN s') ∧ BK s s'

theorem Owns.toX {s s' : GenSf TM} (h : Owns s s') (ex : Nat → Prop) : OwnsX ex s s' :=
  ⟨fun o ho _ ha => h.1 o ho ha, h.2.1, h.2.2.1, h.2.2.2⟩

theorem OwnsX.owns {ex : Nat → Prop} {s s' : GenSf TM} (h : OwnsX ex s s') (hex : ∀ o, o < s.g.bo → ¬ ex o) :
    Owns s s' :=
  ⟨fun o ho ha => h.1 o ho (hex o ho) ha, h.2.1, h.2.2.1, h.2.2.2⟩

/-- A frame from `s`, then a frame but for `ex` from a later state: a frame from `s` when no label of `ex` is
old for `s`. -/
theorem Owns.transX {ex : Nat → Prop} {s s' s'' : GenSf TM} (h1 : Owns s s') (h2 : OwnsX ex s' s'')
    (hbo : s.g.bo ≤ s'.g.bo) (hex : ∀ o, o < s.g.bo → ¬ ex o) : Owns s s'' :=
  ⟨fun o ho h => h2.1 o (Nat.lt_of_lt_of_le ho hbo) (hex o ho) (h1.1 o ho h),
    ⟨fun h => h2.2.1.1 (h1.2.1.1 h), fun h => h2.2.1.2 (h1.2.1.2 h)⟩,
    fun h => h2.2.2.1 (h1.2.2.1 h), fun al h hB => h2.2.2.2 al (h1.2.2.1 h) (h1.2.2.2 al h hB)⟩

/-- From an earlier base state with the same soft calls. -/
theorem Owns.base {sa sa' sb : GenSf TM} (h : Owns sa' sb) (hbo : sa.g.bo ≤ sa'.g.bo) (hs : sa'.soft = sa.soft)
    (hbk : BK sa sa') (hsp : LabSub sa sa' := by exact LabSub.of_eq rfl) :
    Owns sa sb :=
  ⟨fun o ho ha => h.1 o (Nat.lt_of_lt_of_le ho hbo) (ha.same hs),
    ⟨fun hR => h.2.1.1 (hR.same hs), fun hR => h.2.1.2 (hR.same hs)⟩,
    fun hR => h.2.2.1 (hR.sub hs hsp), fun al hR hB => h.2.2.2 al (hR.sub hs hsp) (hbk al hR hB)⟩

/-- To a later state with the same soft calls. -/
theorem Owns.after {sa sb sb' : GenSf TM} (h : Owns sa sb) (hs : sb'.soft = sb.soft) (hbk : BK sb sb')
    (hsp : LabSub sb sb' := by exact LabSub.of_eq rfl) : Owns sa sb' :=
  ⟨fun o ho ha => (h.1 o ho ha).same hs, ⟨fun hR => (h.2.1.1 hR).same hs, fun hR => (h.2.1.2 hR).same hs⟩,
    fun hR => (h.2.2.1 hR).sub hs hsp,
    fun al hR hB => hbk al (h.2.2.1 hR) (h.2.2.2 al hR hB)⟩

/-- The label `x` is no block of a bond and neither the `plain` block (of any kind, since (PLAIN2X) of the
fortieth run) nor the block `last` ((LAST-EMPTY), forty-first run) of an open call: ops may go in front of its
block. -/
def Bare (s : GenSf TM) (x : Nat) : Prop :=
  HoonMap.get s.soft x = none ∧ ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ x ∧ c.last ≠ x

/-- A new label is bare. -/
theorem Bare.of_ge {s : GenSf TM} (h : StOK s) {x : Nat} (hx : s.g.bo ≤ x) : Bare s x :=
  ⟨h.soft_none hx, fun o c hc => by have := h.plain_lt hc; have := h.last_lt hc; omega⟩

/-- A label that belongs to no call and is no block of a bond is bare. -/
theorem Own.bare {s : GenSf TM} {x : Nat} (h : Own s x) (hn : HoonMap.get s.soft x = none) : Bare s x :=
  ⟨hn, fun o c hc => ⟨fun e => (h o c hc).2.1 e.symm, fun e => (h o c hc).1 e.symm⟩⟩

/-- **No op of `K` goes in front of the `plain` block of an open call**: what `StOK_prep` asks of the ops it
puts in front of blocks, for the clauses (PLAIN0), (PLAIN1) and (PLAIN2X) of `CallShape` (kind 1 and kind 2
since the fortieth run). -/
def NoPl (s : GenSf TM) (K : Nat → List Pole) : Prop :=
  (∀ o c, HoonMap.get s.soft o = some c → K c.plain = [] ∧ K c.last = []) ∧
  ∀ o c, HoonMap.get s.soft o = some c → ∀ p ∈ K o, pureOp p = true

theorem NoPl.nil (s : GenSf TM) : NoPl s (fun _ => []) := ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ hp => nomatch hp⟩

/-- Ops in front of one block, which is no block of a bond and no `plain` of a call. -/
theorem NoPl.at1 {s : GenSf TM} {x : Nat} {K : List Pole} (hb : HoonMap.get s.soft x = none)
    (hpl : ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ x ∧ c.last ≠ x) :
    NoPl s (fun y => if y = x then K else []) :=
  ⟨fun o c hc => ⟨if_neg (hpl o c hc).1, if_neg (hpl o c hc).2⟩, fun o c hc p hp => by
    by_cases e : o = x
    · rw [e, hb] at hc; cases hc
    · have hp' : p ∈ (if o = x then K else []) := hp
      rw [if_neg e] at hp'; cases hp'⟩

/-- `plain` of an open call is the head of no open call: the head hops to the block of a bond; `plain` of a call
or of a deferred `%mean` hops to where the call goes on, which is no block of a bond, and `plain` of a tail call
jumps to the callee ((PLAIN1), fortieth run). -/
theorem StOK.plain_ne_head {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall}
    (hc : HoonMap.get s.soft o = some c) {o2 : Nat} {c2 : SoftCall}
    (h2 : HoonMap.get s.soft o2 = some c2) : c2.head ≠ c.plain := by
  intro e
  obtain ⟨b, hb, _, hf⟩ := (h.dom.shape o2 c2 h2).head
  by_cases hk0 : c.kin = 0
  · have hp := (h.dom.shape o c hc).plain0 hk0
    rw [e, hp] at hb
    cases hb
    have e2 : c.out = o2 := congrArg Jmp.there (Termin.hop.inj hf)
    have h3 := h.dom.out o c hc (by rw [hk0]; decide)
    rw [e2, h2] at h3; cases h3
  by_cases hk2 : c.kin = 2
  · -- a deferred `%mean`: its `plain` hops to where the call goes on
    obtain ⟨bp, hp, hfp⟩ := (h.dom.shape o c hc).plain2 hk2
    rw [e, hp] at hb
    cases hb
    have e2 : c.out = o2 := congrArg Jmp.there (Termin.hop.inj (hfp.symm.trans hf))
    have h3 := h.dom.out o c hc (by rw [hk2]; decide)
    rw [e2, h2] at h3; cases h3
  · -- a tail call: its `plain` jumps to the callee, the head hops
    have hk1 : c.kin = 1 := by have := (h.dom.shape o c hc).kin; omega
    have hp := (h.dom.shape o c hc).plain1 hk1
    rw [e, hp] at hb
    cases hb
    have hf' : jumpOpR c.b c.rin Option.none (flattenNeed c.ned) = Termin.hop (jmp0 o2) := hf
    cases hr : c.rin <;> rw [hr] at hf' <;> simp [jumpOpR] at hf'

/-- Ops in front of one block, which is no block of a bond: none, or the block is no `plain` of a call. -/
theorem NoPl.at1Or {s : GenSf TM} {x : Nat} {K : List Pole} (hb : HoonMap.get s.soft x = none)
    (hpl : K = [] ∨ ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ x ∧ c.last ≠ x) :
    NoPl s (fun y => if y = x then K else []) := by
  rcases hpl with rfl | hpl
  · exact ⟨fun o c _ => ⟨by show (if c.plain = x then [] else []) = []; split <;> rfl,
      by show (if c.last = x then [] else []) = []; split <;> rfl⟩, fun o c hc p hp => by
      have hp' : p ∈ (if o = x then ([] : List Pole) else []) := hp
      split at hp' <;> cases hp'⟩
  · exact NoPl.at1 hb hpl

/-- Ops in front of blocks that belong to no call (`Own`). -/
theorem NoPl.of_own {s : GenSf TM} {K : Nat → List Pole} (h : ∀ x, K x ≠ [] → Own s x)
    (hp : ∀ o c, HoonMap.get s.soft o = some c → ∀ p ∈ K o, pureOp p = true) : NoPl s K :=
  ⟨fun o c hc => ⟨(by
    cases hK : K c.plain with
    | nil => rfl
    | cons a l => exact absurd rfl ((h _ (by rw [hK]; exact List.cons_ne_nil _ _) o c hc).2.1)), (by
    cases hK : K c.last with
    | nil => rfl
    | cons a l => exact absurd rfl ((h _ (by rw [hK]; exact List.cons_ne_nil _ _) o c hc).1))⟩, hp⟩

/-- Ops in front of blocks of bonds only ((PLAIN-NB): `plain` of an open call is no block of a bond). -/
theorem NoPl.of_bond {s : GenSf TM} (hok : StOK s) {K : Nat → List Pole}
    (h : ∀ x, K x ≠ [] → (HoonMap.get s.soft x).isSome = true)
    (hp : ∀ o c, HoonMap.get s.soft o = some c → ∀ p ∈ K o, pureOp p = true) : NoPl s K :=
  ⟨fun o c hc => ⟨(by
    cases hK : K c.plain with
    | nil => rfl
    | cons a l =>
      have h1 := h _ (by rw [hK]; exact List.cons_ne_nil _ _)
      rw [hok.dom.plainNB o c hc] at h1; cases h1), (by
    cases hK : K c.last with
    | nil => rfl
    | cons a l =>
      have h1 := h _ (by rw [hK]; exact List.cons_ne_nil _ _)
      rw [hok.dom.lastNB o c hc] at h1; cases h1)⟩, hp⟩

/-- Ops in front of blocks each of which belongs to no call or is the block of a bond. -/
theorem NoPl.of_either {s : GenSf TM} (hok : StOK s) {K : Nat → List Pole}
    (h : ∀ x, K x ≠ [] → Own s x ∨ (HoonMap.get s.soft x).isSome = true)
    (hp : ∀ o c, HoonMap.get s.soft o = some c → ∀ p ∈ K o, pureOp p = true) : NoPl s K :=
  ⟨fun o c hc => ⟨(by
    cases hK : K c.plain with
    | nil => rfl
    | cons a l =>
      rcases h _ (by rw [hK]; exact List.cons_ne_nil _ _) with h1 | h1
      · exact absurd rfl ((h1 o c hc).2.1)
      · rw [hok.dom.plainNB o c hc] at h1; cases h1), (by
    cases hK : K c.last with
    | nil => rfl
    | cons a l =>
      rcases h _ (by rw [hK]; exact List.cons_ne_nil _ _) with h1 | h1
      · exact absurd rfl ((h1 o c hc).1)
      · rw [hok.dom.lastNB o c hc] at h1; cases h1)⟩, hp⟩

/-! ## (ONCE) and (DEFS): what the open code of a state writes (2026-12-17, Fable 5.2, finding F-M)

`+collapse-lazy-atom` hands back an OLD register `r` of the goal's sure need, and the block of an entry of the need
reads it later (through a proxy).  The law honours the entry's request with the noun itself, so it is true only
when nothing writes `r` on the way (SPEC-CASES 8.12).  A register is written by a block of the open code (a
parameter or the destination of an op), by the return of the callee of an open soft call of kind 0 (`pro`), or on
entry to the block of the bond of an open soft call, where the nouns of its recorded requests are taken apart
into the registers of their needs.  The clauses: (ONCE) nothing of the state writes a register of the goal's need;
(DEFS) a register that the state after a call writes is written by the state before, is new, or is a register of
the goal's need.  Executed: harness H28, rows `nOnceGW`, `nOnceW`, `nDefsW`, `pOnceW`, `pDefsW`. -/

theorem defs_renBlob (u : Nat → Nat) (b : Blob) :
    (renBlob u b).par ++ Opt.blockDefs (renBlob u b) = (b.par ++ Opt.blockDefs b).map u := by
  have h : ∀ l : List Pole, (l.map (renPole u)).filterMap Opt.aliasDst = (l.filterMap Opt.aliasDst).map u := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      have hp : Opt.aliasDst (renPole u p) = (Opt.aliasDst p).map u := by cases p <;> rfl
      simp only [List.map_cons, List.filterMap_cons, hp]
      cases Opt.aliasDst p <;> simp [ih]
  simp only [renBlob, Opt.blockDefs, List.map_append, h]

/-- A register at or above `re-gen` stands for itself; one below stands for one below. -/
theorem unproxy_ge {s : GenSf TM} (h : StOK s) {d : Nat} (hd : s.g.re ≤ d) : unproxy s.g.cond d = d := by
  unfold unproxy
  cases e : HoonMap.get s.g.cond d with
  | none => rfl
  | some v => have := (h.cond d v e).1; omega

theorem unproxy_lt' {s : GenSf TM} (h : StOK s) {x : Nat} (hx : x < s.g.re) : unproxy s.g.cond x < s.g.re := by
  unfold unproxy
  cases e : HoonMap.get s.g.cond x with
  | none => exact hx
  | some v => exact (h.cond x v e).2

/-- Nothing of the state writes the register `x`: no block of the open code defines it, it is the `pro` of no
open soft call of kind 0, and no recorded request of an open soft call names it in its need. -/
structure NoDef (s : GenSf TM) (x : Nat) : Prop where
  blk : ∀ o b, HoonMap.get (unpM s.g) o = some b → x ∉ b.par ++ Opt.blockDefs b
  pro : ∀ o c, HoonMap.get s.soft o = some c → c.kin = 0 → c.pro ≠ x
  req : ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, x ∉ flattenNeed q.2.1

/-- **(DEFS)** from `s` to `s'` with the excused registers `R`: an old register that is not in `R` and that
nothing of `s` writes is written by nothing of `s'`. -/
def Defs (s s' : GenSf TM) (R : Nat → Prop) : Prop := ∀ x, x < s.g.re → ¬ R x → NoDef s x → NoDef s' x

/-- The raw blocks: no block defines a register that stands for `x`. -/
theorem NoDef.blk_raw {s : GenSf TM} {x : Nat} (h : NoDef s x) {o : Nat} {b : Blob}
    (hb : HoonMap.get s.g.blocks o = some b) : ∀ d ∈ b.par ++ Opt.blockDefs b, unproxy s.g.cond d ≠ x := by
  intro d hd e
  have hu : HoonMap.get (unpM s.g) o = some (renBlob (unproxy s.g.cond) b) := by rw [get_unpM, hb]; rfl
  refine h.blk o _ hu ?_
  rw [defs_renBlob]
  exact e ▸ List.mem_map_of_mem hd

/-- From the raw blocks. -/
theorem NoDef.of_raw {s : GenSf TM} {x : Nat}
    (hb : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ d ∈ b.par ++ Opt.blockDefs b, unproxy s.g.cond d ≠ x)
    (hp : ∀ o c, HoonMap.get s.soft o = some c → c.kin = 0 → c.pro ≠ x)
    (hr : ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, x ∉ flattenNeed q.2.1) : NoDef s x := by
  refine ⟨fun o b hu hx => ?_, hp, hr⟩
  rw [get_unpM] at hu
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hu; cases hu
  | some b0 =>
    rw [hg] at hu
    simp only [Option.map_some, Option.some.injEq] at hu
    rw [← hu, defs_renBlob] at hx
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hx
    exact hb o b0 hg d hd e

/-- Nothing writes a register at or above `re-gen`. -/
theorem NoDef.of_ge {s : GenSf TM} (h : StOK s) {x : Nat} (hx : s.g.re ≤ x) : NoDef s x :=
  NoDef.of_raw (fun o b hb d hd e => by
      have h1 := h.defs o b hb d hd
      have h2 := unproxy_lt' h h1
      omega)
    (fun o c hc hk e => by have := (h.soft.regs o c hc).2 hk; omega)
    (fun o c hc q hq hm => by have := (h.soft.req o c hc q hq).2 x hm; omega)

/-- The same open code and soft calls. -/
theorem NoDef.sameU {s s' : GenSf TM} {x : Nat} (h : NoDef s x)
    (hg : ∀ o, HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o) (hso : s'.soft = s.soft) : NoDef s' x :=
  ⟨fun o b hb => h.blk o b (by rw [← hg]; exact hb), fun o c hc => h.pro o c (by rw [← hso]; exact hc),
    fun o c hc => h.req o c (by rw [← hso]; exact hc)⟩

/-- The same blocks, proxies and soft calls. -/
theorem NoDef.same {s s' : GenSf TM} {x : Nat} (h : NoDef s x) (hg : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) : NoDef s' x :=
  h.sameU (fun o => by rw [get_unpM, get_unpM, hg, hc]) hso

/-- After `+emit` of a block that defines no register that stands for `x`. -/
theorem NoDef.emit {s : GenSf TM} {x : Nat} (h : NoDef s x) (b : Blob)
    (hb : ∀ d ∈ b.par ++ Opt.blockDefs b, unproxy s.g.cond d ≠ x) : NoDef (emitS s b) x := by
  refine ⟨fun o b' hg => ?_, h.pro, h.req⟩
  rw [get_unpM_emitS] at hg
  split at hg
  · simp only [Option.some.injEq] at hg
    rw [← hg, defs_renBlob]
    intro hm
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
    exact hb d hd e
  · exact h.blk o b' hg

/-- A register at or above `re-gen` of `sa`, after `+emit` of a block that does not define it, from a state with
the blocks, proxies and soft calls of `sa`. -/
theorem NoDef.emitOf {sa s : GenSf TM} (hok : StOK sa) {x : Nat} (hx : sa.g.re ≤ x)
    (hg : s.g.blocks = sa.g.blocks) (hc : s.g.cond = sa.g.cond) (hso : s.soft = sa.soft) (b : Blob)
    (hb : x ∉ b.par ++ Opt.blockDefs b) : NoDef (emitS s b) x := by
  refine ((NoDef.of_ge hok hx).same hg hc hso).emit b (fun d hd e => ?_)
  rw [hc] at e
  by_cases hd' : sa.g.re ≤ d
  · rw [unproxy_ge hok hd'] at e
    exact hb (e ▸ hd)
  · have := unproxy_lt' hok (Nat.lt_of_not_le hd')
    omega

theorem Defs.refl (s : GenSf TM) (R : Nat → Prop) : Defs s s R := fun _ _ _ h => h

theorem Defs.trans {s s' s'' : GenSf TM} {R R' : Nat → Prop} (h1 : Defs s s' R) (h2 : Defs s' s'' R')
    (hre : s.g.re ≤ s'.g.re) (hR : ∀ x, x < s.g.re → R' x → R x) : Defs s s'' R :=
  fun x hx hn h => h2 x (by omega) (fun h' => hn (hR x hx h')) (h1 x hx hn h)

theorem Defs.wide {s s' : GenSf TM} {R R' : Nat → Prop} (h : Defs s s' R) (hR : ∀ x, x < s.g.re → R x → R' x) :
    Defs s s' R' := fun x hx hn => h x hx (fun h' => hn (hR x hx h'))

/-- From an earlier base state with the same blocks, proxies and soft calls. -/
theorem Defs.base {sa sa' sb : GenSf TM} {R : Nat → Prop} (h : Defs sa' sb R) (hre : sa.g.re ≤ sa'.g.re)
    (hg : sa'.g.blocks = sa.g.blocks) (hc : sa'.g.cond = sa.g.cond) (hs : sa'.soft = sa.soft) : Defs sa sb R :=
  fun x hx hn hj => h x (by omega) hn (hj.same hg hc hs)

/-- The same blocks, proxies and soft calls. -/
theorem Defs.same {s s' : GenSf TM} {R : Nat → Prop} (hg : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond)
    (hso : s'.soft = s.soft) : Defs s s' R := fun _ _ _ h => h.same hg hc hso

/-- The same open code and soft calls. -/
theorem Defs.sameU {s s' : GenSf TM} {R : Nat → Prop}
    (hg : ∀ o, HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o) (hso : s'.soft = s.soft) : Defs s s' R :=
  fun _ _ _ h => h.sameU hg hso

/-- `+emit` of a block that defines new registers and excused registers that are no proxies. -/
theorem Defs.emit {s : GenSf TM} (hok : StOK s) {R : Nat → Prop} (b : Blob)
    (hb : ∀ d ∈ b.par ++ Opt.blockDefs b, s.g.re ≤ d ∨ (HoonMap.get s.g.cond d = none ∧ R d)) :
    Defs s (emitS s b) R :=
  fun x hx hn h => h.emit b (fun d hd e => by
    rcases hb d hd with h' | ⟨h1, h2⟩
    · rw [unproxy_ge hok h'] at e; omega
    · have : unproxy s.g.cond d = d := by unfold unproxy; rw [h1]
      rw [this] at e; exact hn (e ▸ h2))

/-- `+emit` from a state that has the blocks, the proxies and the soft calls of `sa`. -/
theorem Defs.emitOf {sa s : GenSf TM} (hok : StOK sa) {R : Nat → Prop} (hg : s.g.blocks = sa.g.blocks)
    (hc : s.g.cond = sa.g.cond) (hso : s.soft = sa.soft) (b : Blob)
    (hb : ∀ d ∈ b.par ++ Opt.blockDefs b, sa.g.re ≤ d ∨ (HoonMap.get sa.g.cond d = none ∧ R d)) :
    Defs sa (emitS s b) R :=
  fun x hx hn h => (h.same hg hc hso).emit b (fun d hd e => by
    rw [hc] at e
    rcases hb d hd with h' | ⟨h1, h2⟩
    · rw [unproxy_ge hok h'] at e; omega
    · have : unproxy sa.g.cond d = d := by unfold unproxy; rw [h1]
      rw [this] at e; exact hn (e ▸ h2))

/-- (DEFS) over the open code: every register that a block of the state after defines is defined by a block
before, is new or is excused; the same of the `pro` of the soft calls of kind 0 and of the registers of the
recorded requests. -/
theorem Defs.ofU {s s' : GenSf TM} {R : Nat → Prop}
    (hb : ∀ o b', HoonMap.get (unpM s'.g) o = some b' → ∀ x ∈ b'.par ++ Opt.blockDefs b', s.g.re ≤ x ∨ R x ∨
      ∃ o0 b, HoonMap.get (unpM s.g) o0 = some b ∧ x ∈ b.par ++ Opt.blockDefs b)
    (hp : ∀ o c', HoonMap.get s'.soft o = some c' → c'.kin = 0 → s.g.re ≤ c'.pro ∨ R c'.pro ∨
      ∃ o0 c, HoonMap.get s.soft o0 = some c ∧ c.kin = 0 ∧ c.pro = c'.pro)
    (hr : ∀ o c', HoonMap.get s'.soft o = some c' → ∀ q ∈ c'.req, ∀ x ∈ flattenNeed q.2.1, s.g.re ≤ x ∨ R x ∨
      ∃ o0 c, HoonMap.get s.soft o0 = some c ∧ ∃ q0 ∈ c.req, x ∈ flattenNeed q0.2.1) : Defs s s' R := by
  intro x hx hn h
  refine ⟨fun o b' hb' hm => ?_, fun o c' hc' hk e => ?_, fun o c' hc' q hq hm => ?_⟩
  · rcases hb o b' hb' x hm with h1 | h1 | ⟨o0, b, hb0, h1⟩
    · omega
    · exact hn h1
    · exact h.blk o0 b hb0 h1
  · rcases hp o c' hc' hk with h1 | h1 | ⟨o0, c, hc, hk0, h1⟩
    · omega
    · exact hn (e ▸ h1)
    · exact h.pro o0 c hc hk0 (h1.trans e)
  · rcases hr o c' hc' q hq x hm with h1 | h1 | ⟨o0, c, hc, q0, hq0, h1⟩
    · omega
    · exact hn h1
    · exact h.req o0 c hc q0 hq0 h1

/-- (DEFS) when the soft calls are the same. -/
theorem Defs.ofKeep {s s' : GenSf TM} {R : Nat → Prop} (hso : s'.soft = s.soft)
    (hb : ∀ o b', HoonMap.get (unpM s'.g) o = some b' → ∀ x ∈ b'.par ++ Opt.blockDefs b', s.g.re ≤ x ∨ R x ∨
      ∃ o0 b, HoonMap.get (unpM s.g) o0 = some b ∧ x ∈ b.par ++ Opt.blockDefs b) : Defs s s' R :=
  Defs.ofU hb (fun o c' hc' hk => Or.inr (Or.inr ⟨o, c', by rw [← hso]; exact hc', hk, rfl⟩))
    (fun o c' hc' q hq x hx => Or.inr (Or.inr ⟨o, c', by rw [← hso]; exact hc', q, hq, hx⟩))

/-- The defs of a block with ops in front. -/
theorem mem_defs_prep {b : Blob} {K : List Pole} {x : Nat}
    (h : x ∈ b.par ++ Opt.blockDefs (⟨b.par, K ++ b.body, b.fin⟩ : Blob)) :
    x ∈ b.par ++ Opt.blockDefs b ∨ ∃ p ∈ K, Opt.aliasDst p = some x := by
  simp only [Opt.blockDefs, List.filterMap_append, List.mem_append, List.mem_filterMap] at h ⊢
  rcases h with h | h | ⟨p, hp, e⟩ | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨p, hp, e⟩
  · exact Or.inl (Or.inr (Or.inr h))

/-- Ops put in front of the blocks of the open code: (DEFS) of the blocks when every op defines a new register
or an excused one. -/
theorem Defs.prepB {s s' : GenSf TM} {R : Nat → Prop} (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, ∀ p ∈ K o, ∀ d, Opt.aliasDst p = some d → s.g.re ≤ d ∨ R d) :
    ∀ o b', HoonMap.get (unpM s'.g) o = some b' → ∀ x ∈ b'.par ++ Opt.blockDefs b', s.g.re ≤ x ∨ R x ∨
      ∃ o0 b, HoonMap.get (unpM s.g) o0 = some b ∧ x ∈ b.par ++ Opt.blockDefs b := by
  intro o b' hb' x hx
  rw [hb o] at hb'
  cases hg : HoonMap.get (unpM s.g) o with
  | none => rw [hg] at hb'; cases hb'
  | some b =>
    rw [hg] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    rw [← hb'] at hx
    rcases mem_defs_prep (b := b) (K := K o) hx with h | ⟨p, hp, e⟩
    · exact Or.inr (Or.inr ⟨o, b, hg, h⟩)
    · exact (hK o p hp x e).elim Or.inl (fun h => Or.inr (Or.inl h))

/-- Ops put in front of the blocks, the soft calls the same. -/
theorem Defs.prepU {s s' : GenSf TM} {R : Nat → Prop} (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, ∀ p ∈ K o, ∀ d, Opt.aliasDst p = some d → s.g.re ≤ d ∨ R d) : Defs s s' R :=
  Defs.ofKeep hso (Defs.prepB K hb hK)

/-- A register that nothing writes, after ops that do not define it are put in front of the blocks. -/
theorem NoDef.prepU {s s' : GenSf TM} {x : Nat} (h : NoDef s x) (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, ∀ p ∈ K o, ∀ d, Opt.aliasDst p = some d → d ≠ x) : NoDef s' x := by
  refine ⟨fun o b' hb' hx => ?_, fun o c hc => h.pro o c (by rw [← hso]; exact hc),
    fun o c hc => h.req o c (by rw [← hso]; exact hc)⟩
  rw [hb o] at hb'
  cases hg : HoonMap.get (unpM s.g) o with
  | none => rw [hg] at hb'; cases hb'
  | some b =>
    rw [hg] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    rw [← hb'] at hx
    rcases mem_defs_prep (b := b) (K := K o) hx with h1 | ⟨p, hp, e⟩
    · exact h.blk o b hg h1
    · exact hK o p hp x e rfl

end Formalization.SkaModel.RunSpec
