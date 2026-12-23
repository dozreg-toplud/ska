import lemmas.Fin.FinProgTop
import lemmas.Run.Model.Ska.MemberSweep
import lemmas.Ska.EvalFin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The driver of `+compile-scc-in` and the environment it hands to a compile (track FIN, run eight, 2026-12-20)

Plan items C and E.  The per-function laws take `EnvOK env snd code` and `SureRead env code` of an environment
that is a parameter.  This file defines the environment that the compiler builds, `Drv.envOf`, as a function of
the driver's state, and a model of the driver that runs the linked models of one member compile (`memberSweep`,
`memberDone`, `unaryDone`) in it.

**There was no model of the driver on the tree that builds.**  `lemmas/Run/Model/Ska` has the compile of ONE
member (`Member.lean`, `MemberSweep.lean`, checked on records whose environment is the dump's views); the files
`SccLoopSoft*.lean` there are the soft calls of `+run`, not the SCC loop.  The loop of `+compile-scc-in` (Hoon
3461 to 3763 of `desk/lib/nock-compilation.hoon`) is modelled HERE, read against the Hoon, executed in the
harness of the track (part 18), NOT checked against a dump of the real driver.

What is modelled, with the Hoon lines:

* `needOf`: `+callee-need` (4575 to 4586) with `+callee-compiled` (4590 to 4598) on a cache that has the callee:
  the need of a hot jet; of a member of the SCC, its straight in `map-local`, else `top`, else `[%none ~]`; of a
  bell outside, its straight in `nary.cache`.
* `sureOf`: `b-sur` (4016 to 4018): `[%none ~]` at a hot jet, else `+callee-sure` (4570, `sure.cache`).
* `envOf`: the `CallEnv` of `+run` in `comp scc long-ska jets-hot map-local top b` (3506, 3430).
* `sweepMember`, `doneMember`: `member` (3494 to 3638) at `%may` / `%must` and at `%done`.
* `final` (3647 to 3655), the `%may` sweep (3716 to 3722), `sweepOne` / `sweepLoop` (3723 to 3763),
  `compileScc` (3469 to 3487, 3656, 3756), `compileUnary` (3416 to 3446).

What is NOT modelled (each is a distance to the real driver, none is hidden in a hypothesis):

* (INLINE) `+inlined` (3324) is not modelled: `member` compiles `(inlined b ..)` (3507), which is the parameter
  `Tab.inl` here (the entry of `inl.cache`); `+compile-unary` compiles the nomm of the code table (3440),
  `Tab.code`.  The per-function laws are about the nomm of the code table: they apply to the bells where the
  two are the same nomm (report, section 51).
* (ORDER) the Hoon compiles the SCC of a callee outside the SCC ON DEMAND, inside `+run` of the caller (4594 to
  4598).  The model takes the SCCs in a list, callees first; a callee that is not in the cache yet has no need
  (`none`) and the model's compile does not return.
* The order of the members (`~(tap in scc)`, the DFS postorder, 3676 to 3697) is a parameter (`scc`, `order`).
  The laws below hold for every order.
* `shape-check` is not defined in the Hoon (2817), so its two asserts are not there.

**`sofTestS`**: the test `sof` (4020 to 4026) with a crash of `+need-soft` or of `+hinted` read as `&` (the
call is soft).  `sofTest` (`SoundFar.lean`) reads it as `|`, and with that reading `EnvOK.sof` is FALSE of every
environment (`FinEnvC.lean`, `not_envOK_sofTest`).  The two agree wherever the Hoon does not crash. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- A map of the driver by bell, as a list: the first entry of a bell is its value. -/
abbrev Tbl (α : Type) := List (Bell × α)

/-- `~(get by m)`. -/
def get {α : Type} : Tbl α → Bell → Option α
  | [], _ => Option.none
  | (k, v) :: l, b => if k = b then some v else get l b

/-- `~(put by m)`. -/
def put {α : Type} (l : Tbl α) (b : Bell) (v : α) : Tbl α := (b, v) :: l

/-- **What the driver reads of `long-ska` and of `jets-hot`.**  `code`, `flag`: the nomm and `pure` of an entry
of `code.long-ska`; `inl`: the nomm that `member` compiles, `(inlined b ..)`; `cole`: `call.cole.jets.long-ska`; `hot`: the need of the hot jet of the bell's ring,
`(biff rin ~(get by jets-hot))`; `calls`: `calls.long-ska`. -/
structure Tab where
  code : Bell → Option Nomm
  inl : Bell → Option Nomm
  flag : Bell → Option Bool
  cole : Bell → Option Noun
  hot : Bell → Option NeedOrd
  calls : Bell → List Bell

/-- `comp-cache` as the driver reads it: `nary.cache` and `sure.cache`. -/
structure Cache where
  nary : Tbl (Straight TM)
  sure : Tbl NeedOrd

/-- **`+callee-need`** (Hoon 4575). -/
def needOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) (b : Bell) : Option NeedOrd :=
  match T.hot b with
  | some nd => some nd
  | Option.none =>
    if b ∈ scc then some ((get ml b).getD ((get top b).getD NeedOrd.none))
    else (get c.nary b).map (·.need)

/-- **`b-sur`** (Hoon 4016): `[%none ~]` at a hot jet, else `+callee-sure`. -/
def sureOf (T : Tab) (c : Cache) (b : Bell) : NeedOrd :=
  if (T.hot b).isSome then NeedOrd.none else (get c.sure b).getD NeedOrd.none

/-- **`sof`** (Hoon 4020 to 4026), a crash of `+need-soft` or of `+hinted` read as `&`. -/
def sofTestS (snd : Nomm → NeedOrd → Bool) (cod : Bell → Option Bool) (sure : Bell → NeedOrd) :
    Nomm → Nomm → Nomm → Bell → NeedOrd → Bool :=
  fun m p q c nd => !(snd m nd) && (orB (needSoft nd (sure c) c.less) (orB (hinted cod p) (hinted cod q))).getD true

/-- **`(mean-konst b)`** on the driver's table (round of 2026-12-22, Hoon 4603; track RN1): `+eval-finalized` of
the bell on `code.long-ska` (`PokeF.meanKonstF`: the nomm `T.code`, the flags `T.flag`).  `none`: it crashes;
`some none`: no constant. -/
def konstOf (T : Tab) (b : Bell) : Option (Option Noun) := PokeF.meanKonstF T.code T.flag b

/-- `?^ (mean-konst b)` on the driver's table: whether `+mean-konst` gives a constant; `none` where it crashes. -/
def konS (T : Tab) (b : Bell) : Option Bool := (konstOf T b).map Option.isSome

/-- **The environment of a compile**: what `+run` reads of the door `comp scc long-ska jets-hot map-local top b`
and of `cache.gen`. -/
def envOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) : CallEnv where
  need := needOf T scc ml top c
  sure := sureOf T c
  pure := fun b => (T.flag b).getD false
  ring := T.cole
  cod := T.flag
  sof := sofTestS (sndOf T.code) T.flag (sureOf T c)
  konst := fun b => (konstOf T b).getD Option.none

/-- The same for `+run-shape`. -/
def senvOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) : ShapeEnv where
  need := needOf T scc ml top c
  sure := fun b => (get c.sure b).getD NeedOrd.none
  jet := fun b => (T.hot b).isSome
  pure := T.flag
  cod := T.code
  konst := konS T

/-- The kind of a compile. -/
inductive Kind
  | may | must | done | unary
  deriving DecidableEq, Repr

/-- **One compile that the driver runs**: the state it is run in. -/
structure Ev where
  scc : List Bell
  ml : Tbl NeedOrd
  top : Tbl NeedOrd
  c : Cache
  b : Bell
  kind : Kind
  keep : Bool

/-- The environment of a compile that the driver ran. -/
def Ev.env (T : Tab) (e : Ev) : CallEnv := envOf T e.scc e.ml e.top e.c

/-- **`member` in a sweep** (`mode` `%may`: `must` false, `top` empty; `%must`: `must` true). -/
def sweepMember (T : Tab) (scc : List Bell) (must keep : Bool) (top : Tbl NeedOrd) (b : Bell) (ml : Tbl NeedOrd)
    (c : Cache) : Option (SweepOut × Tbl NeedOrd × Cache) :=
  (T.inl b).bind fun nm =>
    (memberSweep (senvOf T scc ml top c) b nm must keep (get c.sure b) (get ml b)
      ((get top b).getD NeedOrd.none)).map fun o =>
      (o, put ml b o.need, { c with sure := put c.sure b o.sur })

/-- **`member` at `%done`** (`top` is empty in the final pass, Hoon 3654). -/
def doneMember (T : Tab) (scc : List Bell) (keep : Bool) (b : Bell) (ml : Tbl NeedOrd) (c : Cache) :
    Option (MemOut TM × Tbl NeedOrd × Cache) :=
  (T.inl b).bind fun nm =>
    (memberDone (envOf T scc ml [] c) (sndOf T.code) b nm keep (get c.sure b) (get ml b) NeedOrd.none).map fun o =>
      (o, put ml b o.str.need, { c with sure := put c.sure b o.sur })

/-- The state of the final pass: `map-local` (the needs), the straights made, the cache, the compiles run. -/
abbrev FinSt := Tbl NeedOrd × Tbl (Straight TM) × Cache × List Ev

/-- One member of the final pass. -/
def finalOne (T : Tab) (scc : List Bell) (keep : Bool) (x : FinSt) (b : Bell) : Option FinSt :=
  (doneMember T scc keep b x.1 x.2.2.1).map fun (o, ml', c') =>
    (ml', put x.2.1 b o.str, c', ⟨scc, x.1, [], x.2.2.1, b, Kind.done, keep⟩ :: x.2.2.2)

/-- **`final`** (Hoon 3647): every member compiled for real; the straights go into `nary.cache`. -/
def final (T : Tab) (scc : List Bell) (keep : Bool) (ml : Tbl NeedOrd) (c : Cache) (log : List Ev) :
    Option (Tbl (Straight TM) × Cache × List Ev) :=
  (scc.foldlM (finalOne T scc keep) (ml, [], c, log)).map fun (_, fin, c', log') =>
    (fin, { c' with nary := fin ++ c'.nary }, log')

/-- The state of a sweep: `map-local`, the cache, the compiles run. -/
abbrev SwSt := Tbl NeedOrd × Cache × List Ev

/-- One member of the `%may` sweep (Hoon 3716 to 3720). -/
def mayOne (T : Tab) (scc : List Bell) (x : SwSt) (b : Bell) : Option SwSt :=
  (sweepMember T scc false false [] b x.1 x.2.1).map fun (_, ml', c') =>
    (ml', c', ⟨scc, x.1, [], x.2.1, b, Kind.may, false⟩ :: x.2.2)

/-- `.st` of the sweep loop (Hoon 3723). -/
structure Tick where
  any : Bool
  tick : Nat
  ned : Nat
  ran : Tbl Nat
  chg : Tbl Nat

/-- The callees of a member in the SCC (`kids`, Hoon 3480). -/
def kids (T : Tab) (scc : List Bell) (b : Bell) : List Bell := (T.calls b).filter fun k => decide (k ∈ scc)

/-- One member of a `%must` sweep (Hoon 3730 to 3754). -/
def sweepOne (T : Tab) (scc : List Bell) (top : Tbl NeedOrd) (x : Tick × SwSt) (b : Bell) : Option (Tick × SwSt) :=
  let st := x.1
  let dirty : Bool := match get st.ran b with
    | Option.none => true
    | some r => (kids T scc b).any fun k => decide (r ≤ (get st.chg k).getD 0)
  if !dirty then some x else
  let t := st.tick + 1
  let free : Bool := match get st.ran b with
    | Option.none => true
    | some l => decide (l ≤ st.ned)
  (sweepMember T scc true (!free) top b x.2.1 x.2.2.1).map fun (o, ml', c') =>
    let nee : Bool := match get x.2.1 b with
      | Option.none => true
      | some n => n != o.need
    (⟨true, t, if nee then t else st.ned, put st.ran b t, if o.chg then put st.chg b t else st.chg⟩,
      ml', c', ⟨scc, x.2.1, top, x.2.2.1, b, Kind.must, !free⟩ :: x.2.2.2)

/-- **The sweep loop** (Hoon 3726 to 3763), `k` sweeps at most; it hands the state of the sweep that found
nothing to do to the final pass. -/
def sweepLoop (T : Tab) (scc order : List Bell) (top : Tbl NeedOrd) : Nat → Tick → SwSt → Option SwSt
  | 0, _, _ => Option.none
  | k + 1, st, x =>
    (order.foldlM (sweepOne T scc top) (st, x)).bind fun r =>
      if !r.1.any then some x else sweepLoop T scc order top k { r.1 with any := false } r.2

/-- `done` of `+compile-scc-in` (Hoon 3487): a function alone in its SCC that does not call itself. -/
def alone (T : Tab) (scc : List Bell) : Bool :=
  match scc with
  | [b] => !((kids T scc b).contains b)
  | _ => false

/-- **`+compile-scc-in`** (Hoon 3461): `scc` in the order of `~(tap in scc)`, `order` the DFS postorder,
`fuel` sweeps at most. -/
def compileScc (T : Tab) (fuel : Nat) (scc order : List Bell) (c : Cache) (log : List Ev) :
    Option (Tbl (Straight TM) × Cache × List Ev) :=
  if scc.all (fun b => (get c.nary b).isSome) then
    some (scc.filterMap (fun b => (get c.nary b).map fun s => (b, s)), c, log)
  else if alone T scc then final T scc false [] c log
  else
    (order.foldlM (mayOne T scc) ([], c, log)).bind fun m =>
      (sweepLoop T scc order m.1 fuel ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2)).bind fun x =>
        final T scc true x.1 x.2.1 x.2.2

/-- The SCCs of a table in the order they are compiled (callees first), each with its two orders. -/
def compileAll (T : Tab) (fuel : Nat) : List (List Bell × List Bell) → Cache → List Ev → Option (Cache × List Ev)
  | [], c, log => some (c, log)
  | (scc, order) :: l, c, log =>
    (compileScc T fuel scc order c log).bind fun r => compileAll T fuel l r.2.1 r.2.2

/-- **`+compile-unary`** (Hoon 3416): the SCC by arguments first, then the code by subject of `func` against the
straights of its SCC. -/
def compileUnary (T : Tab) (fuel : Nat) (scc order : List Bell) (func : Bell) (c : Cache) (log : List Ev) :
    Option (Straight TM × Cache × List Ev) :=
  (compileScc T fuel scc order c log).bind fun r =>
    (T.code func).bind fun nm =>
      let ml : Tbl NeedOrd := r.1.map fun e => (e.1, e.2.need)
      (unaryDone (envOf T scc ml [] r.2.1) (sndOf T.code) nm).map fun s =>
        (s, r.2.1, ⟨scc, ml, [], r.2.1, func, Kind.unary, false⟩ :: r.2.2)

/-! ## The statics of the table -/

/-- **What the laws take of the jets that are hot** (an input of the compile, `jets-hot`): the need of a hot jet
holds no `%lax`, and the sock of its bell is not `%void`. -/
structure HotOK (T : Tab) : Prop where
  nolax : ∀ b nd, T.hot b = some nd → ordNoLax nd = true
  bell : ∀ b nd, T.hot b = some nd → b.less ≠ Sock.void

/-- **(SURE-READ) of one entry of `sure.cache`**: the body of `SureRead` at one bell and one sure need. -/
def SureReadAt (code : Bell → Option Nomm) (b : Bell) (sur : NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ z a, sureAt z sur b.less = some true →
    slot? z x = some (Noun.atom a) → ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.two t

end Drv
end Formalization.SkaModel.RunSpec
