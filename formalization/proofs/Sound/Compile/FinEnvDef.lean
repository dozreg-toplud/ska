import proofs.Sound.Compile.FinProgTop
import proofs.Sound.Compile.FinEnvTab
import proofs.Model.Ska.MemberSweep
import proofs.Sound.Analysis.EvalFin
import proofs.Model.Ska.Rets

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The driver of `+compile-scc-in` and the environment it hands to a compile

Plan items C and E.  The per-function laws take `EnvOK env snd code` and `SureRead env code` of an environment
that is a parameter.  This file defines the environment that the compiler builds, `Drv.envOf`, as a function of
the driver's state, and a model of the driver that runs the linked models of one member compile (`memberSweep`,
`memberDone`, `unaryDone`) in it.

**There was no model of the driver on the tree that builds.**  `proofs/Model/Ska` has the compile of ONE member
(`Member.lean`, `MemberSweep.lean`, checked on records whose environment is the dump's views); the files
`SccLoopSoft*.lean` there are the soft calls of `+run`, not the SCC loop.  The loop of `+compile-scc-in` (Hoon 4108 to
4431 of `desk/lib/nock-compilation.hoon`) is modelled HERE, read against the Hoon.

What is modelled, with the Hoon lines:

* `needOf`: `+callee-need` (4661 to 4672) with `+callee-compiled` (4676 to 4684) on a cache that has the callee:
  the need of a hot jet; of a member of the SCC, its straight in `map-local`, else `top`, else `[%none ~]`; of a
  bell outside, its straight in `nary.cache`.
* `sureOf`: `b-sur` (4102 to 4104): `[%none ~]` at a hot jet, else `+callee-sure` (4656, `sure.cache`).
* `envOf`: the `CallEnv` of `+run` in `comp scc long-ska jets-hot map-local top b` (3592, 3516).
* `sweepMember`, `doneMember`: `member` (3580 to 3725) at `%may` / `%must` and at `%done`.
* `final`, the two `%may` sweeps (`mayOne`, `mayPut`), `sweepOne` / `sweepLoop`,
  `compileScc` (3555 to 3573, 3742, 3842), `compileUnary` (3502 to 3532).

What is NOT modelled (each is a distance to the real driver, none is hidden in a hypothesis):

* `+inlined` is not in the environment: `member` compiles `(inlined b ..)`, which is the parameter
  `Tab.inl` here (the entry of `inl.cache`); `+compile-unary` compiles the nomm of the code table,
  `Tab.code`.  The per-function laws are about the nomm of the code table: they apply to the bells where the
  two are the same nomm.
* (ORDER) the Hoon compiles the SCC of a callee outside the SCC ON DEMAND, inside `+run` of the caller (5407 to
  4684).  The model takes the SCCs in a list, callees first; a callee that is not in the cache yet has no need
  (`none`) and the model's compile does not return.
* The order of the members (`~(tap in scc)`, the DFS postorder, 3762 to 3783) is a parameter (`scc`, `order`).
  The laws below hold for every order.
* `shape-check` is not defined in the Hoon (3091), so its two asserts are not there.

**`sofTestS`**: the test `sof` (4106 to 4112) with a crash of `+need-soft` or of `+hinted` read as `&` (the
call is soft).  Were it read as `|`, the field `EnvOK.sof` would fail where one of them crashes. -/

-- The tables of the driver (`Tbl`, `get`, `put`, `Tab`, `Cache`, `mineOf`) and the cover of `rets.cache`
-- (`RetsCover`, `RetsCoverU`, `RetsCoverAll`) are in `FinEnvTab.lean`, which does not import the laws of `+run`.

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- **`+callee-need`** (Hoon 5388). -/
def needOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) (b : Bell) : Option NeedOrd :=
  match T.hot b with
  | some nd => some nd
  | Option.none =>
    if b ∈ scc then some ((get ml b).getD ((get top b).getD NeedOrd.none))
    else (get c.nary b).map (·.need)

/-- **`b-sur`** (Hoon 4688): `[%none ~]` at a hot jet, else `+callee-sure`. -/
def sureOf (T : Tab) (c : Cache) (b : Bell) : NeedOrd :=
  if (T.hot b).isSome then NeedOrd.none else (get c.sure b).getD NeedOrd.none

/-- **`sof`** (Hoon 4691 to 4697), a crash of `+need-soft` or of `+hinted` read as `&`. -/
def sofTestS (cod : Bell → Option Bool) (sure : Bell → NeedOrd) :
    Sock → Nomm → Nomm → Bell → NeedOrd → Bool :=
  fun a p q c nd => !(cellSound a nd) && (orB (needSoft nd (sure c) c.less) (orB (hinted cod p) (hinted cod q))).getD true

/-- **`(mean-konst b)`** on the driver's table: `+eval-finalized` of the bell on `code.long-ska`
(`PokeF.meanKonstF`: the nomm `T.code`, the flags `T.flag`).  `none`: it crashes; `some none`: no constant. -/
def konstOf (T : Tab) (b : Bell) : Option (Option Noun) := PokeF.meanKonstF T.code T.flag b

/-- `?^ (mean-konst b)` on the driver's table: whether `+mean-konst` gives a constant; `none` where it crashes. -/
def konS (T : Tab) (b : Bell) : Option Bool := (konstOf T b).map Option.isSome

/-- **The environment of a compile**: what `+run` reads of the door `comp scc long-ska jets-hot map-local top b`
and of `cache.gen`.  `mine` is `~` here, the value of `gen0`; `member` sets it from `rets.cache`
(`=.  mine.gen  (~(got by rets.cache) b)`), which the driver does: `sweepMember` and `doneMember` read the entry
(`mineOf`) and compile in `(envOf ..).withMine r`.  `+compile-unary` compiles in `envOf ..` as it is. -/
def envOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) : CallEnv where
  need := needOf T scc ml top c
  sure := sureOf T c
  pure := fun b => (T.flag b).getD false
  ring := T.cole
  cod := T.flag
  sof := sofTestS T.flag (sureOf T c)
  konst := fun b => (konstOf T b).getD Option.none
  rets := get c.rets
  mine := Rets.one

/-- The same for `+run-shape`. -/
def senvOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) : ShapeEnv where
  need := needOf T scc ml top c
  sure := fun b => (get c.sure b).getD NeedOrd.none
  jet := fun b => (T.hot b).isSome
  pure := T.flag
  cod := T.code
  konst := konS T
  rets := get c.rets
  mine := Rets.one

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

/-- `mine.gen` of a compile that the driver ran: the entry of the bell in `rets.cache` for a member (`mineOf`; the
compile did not return where there is none), `~` for the function of the whole subject. -/
def Ev.mine (e : Ev) : Rets :=
  match e.kind with
  | Kind.unary => Rets.one
  | _ => (mineOf e.c e.b).getD Rets.one

/-- The environment of a compile that the driver ran. -/
def Ev.env (T : Tab) (e : Ev) : CallEnv := (envOf T e.scc e.ml e.top e.c).withMine e.mine

/-- **`member` in a sweep** (`mode` `%may`: `must` false, `map-local` empty; `%must`: `must` true).  The `hel` of
its `$lore` and the `fre` of `+held-out` are the entry of the bell in `held.long-ska` (`T.held b`).  `r` is
`(~(got by rets.cache) b)`, the `mine.gen` of this compile. -/
def sweepMember (T : Tab) (scc : List Bell) (must keep : Bool) (top : Tbl NeedOrd) (b : Bell) (ml : Tbl NeedOrd)
    (c : Cache) : Option (SweepOut × Tbl NeedOrd × Cache) :=
  (T.inl b).bind fun nm =>
    (mineOf c b).bind fun r =>
      (memberSweep ((senvOf T scc ml top c).withMine r) b nm (T.held b).1 (T.held b).2 must keep (get c.sure b)
        (get ml b) ((get top b).getD NeedOrd.none)).map fun o =>
        (o, put ml b o.need, { c with sure := put c.sure b o.sur })

/-- **`member` at `%done`** (`top` is empty in the final pass, Hoon 4307).  `r` is `(~(got by rets.cache) b)`. -/
def doneMember (T : Tab) (scc : List Bell) (keep : Bool) (b : Bell) (ml : Tbl NeedOrd) (c : Cache) :
    Option (MemOut TM × Tbl NeedOrd × Cache) :=
  (T.inl b).bind fun nm =>
    (mineOf c b).bind fun r =>
      (memberDone ((envOf T scc ml [] c).withMine r) (sndOf T.code) b nm (T.held b).1 (T.held b).2 keep
        (get c.sure b) (get ml b) NeedOrd.none).map fun o =>
        (o, put ml b o.str.need, { c with sure := put c.sure b o.sur })

/-- The state of the final pass: `map-local` (the needs), the straights made, the cache, the compiles run. -/
abbrev FinSt := Tbl NeedOrd × Tbl (Straight TM) × Cache × List Ev

/-- One member of the final pass. -/
def finalOne (T : Tab) (scc : List Bell) (keep : Bool) (x : FinSt) (b : Bell) : Option FinSt :=
  (doneMember T scc keep b x.1 x.2.2.1).map fun (o, ml', c') =>
    (ml', put x.2.1 b o.str, c', ⟨scc, x.1, [], x.2.2.1, b, Kind.done, keep⟩ :: x.2.2.2)

/-- **`final`** (Hoon 4300): every member compiled for real; the straights go into `nary.cache`. -/
def final (T : Tab) (scc : List Bell) (keep : Bool) (ml : Tbl NeedOrd) (c : Cache) (log : List Ev) :
    Option (Tbl (Straight TM) × Cache × List Ev) :=
  (scc.foldlM (finalOne T scc keep) (ml, [], c, log)).map fun (_, fin, c', log') =>
    (fin, { c' with nary := fin ++ c'.nary }, log')

/-- The state of a sweep: `map-local` (in a `%may` sweep: `top`), the cache, the compiles run. -/
abbrev SwSt := Tbl NeedOrd × Cache × List Ev

/-- What a `%may` sweep puts into `top` for a member: its new need, united with the one `top` had
(`?~  old=(~(get by top) b)  new  (uni-need-ord u.old new)`). -/
def mayPut (top : Tbl NeedOrd) (b : Bell) (new : NeedOrd) : NeedOrd :=
  match get top b with
  | Option.none => new
  | some old => uniOrd old new

/-- One member of a `%may` sweep (the gate of the `roll` in `sweep`): `(member b %may | ~ top c)`, compiled
against an empty `map-local` and the `top` so far.  The first component of the state is `top`. -/
def mayOne (T : Tab) (scc : List Bell) (x : SwSt) (b : Bell) : Option SwSt :=
  (sweepMember T scc false false x.1 b [] x.2.1).map fun (o, _, c') =>
    (put x.1 b (mayPut x.1 b o.need), c', ⟨scc, [], x.1, x.2.1, b, Kind.may, false⟩ :: x.2.2)

/-- `.st` of the sweep loop (Hoon 4392). -/
structure Tick where
  any : Bool
  tick : Nat
  ned : Nat
  ran : Tbl Nat
  chg : Tbl Nat

/-- The callees of a member in the SCC (`kids`, Hoon 4129). -/
def kids (T : Tab) (scc : List Bell) (b : Bell) : List Bell := (T.calls b).filter fun k => decide (k ∈ scc)

/-- One member of a `%must` sweep (Hoon 4399 to 4423). -/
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

/-- **The sweep loop** (Hoon 4395 to 4432), `k` sweeps at most; it hands the state of the sweep that found
nothing to do to the final pass. -/
def sweepLoop (T : Tab) (scc order : List Bell) (top : Tbl NeedOrd) : Nat → Tick → SwSt → Option SwSt
  | 0, _, _ => Option.none
  | k + 1, st, x =>
    (order.foldlM (sweepOne T scc top) (st, x)).bind fun r =>
      if !r.1.any then some x else sweepLoop T scc order top k { r.1 with any := false } r.2

/-- `done` of `+compile-scc-in` (Hoon 4136): a function alone in its SCC that does not call itself. -/
def alone (T : Tab) (scc : List Bell) : Bool :=
  match scc with
  | [b] => !((kids T scc b).contains b)
  | _ => false

/-- **`+compile-scc-in`** (Hoon 4109): `scc` in the order of `~(tap in scc)`, `order` the DFS postorder,
`fuel` sweeps at most.  The `%may` sweep runs twice (`(sweep one cache)` after `(sweep ~ cache)`): the second
roll over `order` starts from the `top` and the cache of the first, so the two are one fold over
`order ++ order` (`List.foldlM_append`). -/
def compileScc (T : Tab) (fuel : Nat) (scc order : List Bell) (c : Cache) (log : List Ev) :
    Option (Tbl (Straight TM) × Cache × List Ev) :=
  if scc.all (fun b => (get c.nary b).isSome) then
    some (scc.filterMap (fun b => (get c.nary b).map fun s => (b, s)), c, log)
  else if alone T scc then final T scc false [] c log
  else
    ((order ++ order).foldlM (mayOne T scc) ([], c, log)).bind fun m =>
      (sweepLoop T scc order m.1 fuel ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2)).bind fun x =>
        final T scc true x.1 x.2.1 x.2.2

/-- The SCCs of a table in the order they are compiled (callees first), each with its two orders. -/
def compileAll (T : Tab) (fuel : Nat) : List (List Bell × List Bell) → Cache → List Ev → Option (Cache × List Ev)
  | [], c, log => some (c, log)
  | (scc, order) :: l, c, log =>
    (compileScc T fuel scc order c log).bind fun r => compileAll T fuel l r.2.1 r.2.2

/-- **`+compile-unary`** (Hoon 4064): the SCC by arguments first, then the code by subject of `func` against the
straights of its SCC. -/
def compileUnary (T : Tab) (fuel : Nat) (scc order : List Bell) (func : Bell) (c : Cache) (log : List Ev) :
    Option (Straight TM × Cache × List Ev) :=
  (compileScc T fuel scc order c log).bind fun r =>
    (T.code func).bind fun nm =>
      let ml : Tbl NeedOrd := r.1.map fun e => (e.1, e.2.need)
      (unaryDone (envOf T scc ml [] r.2.1) (sndOf T.code) nm).map fun s =>
        (s, r.2.1, ⟨scc, ml, [], r.2.1, func, Kind.unary, false⟩ :: r.2.2)

/-! ## `mine.gen` at the driver

`member` returns only where `rets.cache` has the bell, and it compiles in the environment whose `mine` is that
entry.  The statics of `envOf ..` and `senvOf ..` do not read `mine`; one lemma per predicate carries it over
to the environment `withMine r`: `proofs/Sound/Run/RunMine.lean` (`EnvOK`, `EnvStat`), `proofs/Total/CalledMine.lean`
(`Called`, `CalledM`, `ShOK`, `CalledS`), `proofs/Sound/Compile/FinMine.lean` (`ShEnv`),
`proofs/Sound/Backward/BwdMine.lean` (`ShEnvT`). -/

/-- **`member` in a sweep, taken apart**: the inlined nomm, the entry of `rets.cache`, the compile. -/
theorem sweepMember_some {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {x : SweepOut × Tbl NeedOrd × Cache} :
    sweepMember T scc must keep top b ml c = some x ↔
      ∃ nm r o, T.inl b = some nm ∧ mineOf c b = some r ∧
        memberSweep ((senvOf T scc ml top c).withMine r) b nm (T.held b).1 (T.held b).2 must keep (get c.sure b)
          (get ml b) ((get top b).getD NeedOrd.none) = some o ∧
        x = (o, put ml b o.need, { c with sure := put c.sure b o.sur }) := by
  unfold sweepMember
  constructor
  · intro h
    obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.mp h
    exact ⟨nm, r, o, hnm, hr, ho, h.symm⟩
  · rintro ⟨nm, r, o, hnm, hr, ho, rfl⟩
    simp [hnm, hr, ho]

/-- **`member` at `%done`, taken apart.** -/
theorem doneMember_some {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {x : MemOut TM × Tbl NeedOrd × Cache} :
    doneMember T scc keep b ml c = some x ↔
      ∃ nm r o, T.inl b = some nm ∧ mineOf c b = some r ∧
        memberDone ((envOf T scc ml [] c).withMine r) (sndOf T.code) b nm (T.held b).1 (T.held b).2 keep
          (get c.sure b) (get ml b) NeedOrd.none = some o ∧
        x = (o, put ml b o.str.need, { c with sure := put c.sure b o.sur }) := by
  unfold doneMember
  constructor
  · intro h
    obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.mp h
    exact ⟨nm, r, o, hnm, hr, ho, h.symm⟩
  · rintro ⟨nm, r, o, hnm, hr, ho, rfl⟩
    simp [hnm, hr, ho]

/-- A member compile that returned found its bell in `rets.cache`. -/
theorem sweepMember_mine {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {x : SweepOut × Tbl NeedOrd × Cache}
    (h : sweepMember T scc must keep top b ml c = some x) : ∃ r, mineOf c b = some r := by
  obtain ⟨_, r, _, _, hr, _⟩ := sweepMember_some.mp h
  exact ⟨r, hr⟩

theorem doneMember_mine {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {x : MemOut TM × Tbl NeedOrd × Cache} (h : doneMember T scc keep b ml c = some x) :
    ∃ r, mineOf c b = some r := by
  obtain ⟨_, r, _, _, hr, _⟩ := doneMember_some.mp h
  exact ⟨r, hr⟩

/-- A member compile changes `sure.cache` only. -/
theorem sweepMember_rets {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {x : SweepOut × Tbl NeedOrd × Cache}
    (h : sweepMember T scc must keep top b ml c = some x) : x.2.2.rets = c.rets := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := sweepMember_some.mp h
  rfl

theorem doneMember_rets {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {x : MemOut TM × Tbl NeedOrd × Cache} (h : doneMember T scc keep b ml c = some x) : x.2.2.rets = c.rets := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := doneMember_some.mp h
  rfl

/-- The environment of a member compile that the driver ran, when `rets.cache` has the bell. -/
theorem Ev.env_member {T : Tab} {e : Ev} {r : Rets} (hk : e.kind ≠ Kind.unary) (hr : mineOf e.c e.b = some r) :
    e.env T = (envOf T e.scc e.ml e.top e.c).withMine r := by
  unfold Ev.env Ev.mine
  cases hkk : e.kind <;> simp_all

/-- The environment of the compile of the function of the whole subject: `envOf ..` as it is. -/
theorem Ev.env_unary {T : Tab} {e : Ev} (hk : e.kind = Kind.unary) :
    e.env T = envOf T e.scc e.ml e.top e.c := by
  unfold Ev.env Ev.mine
  rw [hk]
  rfl

@[simp] theorem Ev.env_need (T : Tab) (e : Ev) : (e.env T).need = needOf T e.scc e.ml e.top e.c := rfl
@[simp] theorem Ev.env_sure (T : Tab) (e : Ev) : (e.env T).sure = sureOf T e.c := rfl
@[simp] theorem Ev.env_pure (T : Tab) (e : Ev) : (e.env T).pure = fun b => (T.flag b).getD false := rfl
@[simp] theorem Ev.env_ring (T : Tab) (e : Ev) : (e.env T).ring = T.cole := rfl
@[simp] theorem Ev.env_cod (T : Tab) (e : Ev) : (e.env T).cod = T.flag := rfl
@[simp] theorem Ev.env_sof (T : Tab) (e : Ev) : (e.env T).sof = sofTestS T.flag (sureOf T e.c) := rfl
@[simp] theorem Ev.env_konst (T : Tab) (e : Ev) :
    (e.env T).konst = fun b => (konstOf T b).getD Option.none := rfl
@[simp] theorem Ev.env_rets (T : Tab) (e : Ev) : (e.env T).rets = get e.c.rets := rfl
@[simp] theorem Ev.env_mine (T : Tab) (e : Ev) : (e.env T).mine = e.mine := rfl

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
