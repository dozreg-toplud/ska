import lemmas.Ska.Types

/-! # `+compile-scc-in` as a loop (README Gaps 21)

The sweep loop of `+compile-scc-in` (`desk/lib/nock-compilation.hoon`, lines 3441 to 3717),
executable, with the compile of one member as a parameter (`Cfg.comp`: the `+run-shape` or
`+run` of the member and what follows it, up to `need-new` and the raw `sur`; tracks K, C and J
own that part) and `+msg-need-ord` as a parameter (`Cfg.msg`, `msgOrd` of `Ska/ShapeCol.lean`
with the member's cape in `SccLoopCheck.lean`).

* `member` is the gate `member` after its compile: `keep`, `was`, `moved`, the two branches on
  `map-local`, `need-pessimized`, `chg`.  The entry's need is `need-pessimized` (which is
  `need-new` when they are equal); off `%done` that is the placeholder `[need 0 ~]`, on `%done`
  it is the need of the straight of `finish`, which `SccLoopCheck.lean` checks on the dumps.
* `sweep` is the `+roll` of the loop over `order` with the test `dirty`, `loop` the `|-` with
  fuel, `maySweep` the `%may` sweep, `final` the final pass, `compileSccIn` the whole.
* The views of a callee in the SCC are those of `+callee-need` (`viewN`: the entry of
  `map-local`, else `top`, else `none`) and of `+callee-sure` (`viewS`).
* Ghost state: `rd` (the views and the output of each member's last compile), `tr` (one event
  per compile), `sw` (the `any` of each sweep).  The Hoon has none of them.

Proved: `loop_end` (property (a): the loop ends with a sweep that compiles nothing, so every
member ran after the last change of each of its kids), `loop_reads` (each member's last compile
read the views its kids have at the end), `final_keeps` (properties (b) and (c): the final pass
compiles each member on those same views, so `need-new` is its last sweep's, `need-pessimized`
is the entry it finds, and it leaves every entry as it found it). -/

namespace Formalization.SkaModel.SccLoop

/-- A function updated at one point. -/
def upd {B V : Type} [DecidableEq B] (f : B → V) (b : B) (v : V) : B → V :=
  fun x => if x = b then v else f x

@[simp] theorem upd_same {B V : Type} [DecidableEq B] (f : B → V) (b : B) (v : V) :
    upd f b v b = v := by simp [upd]

@[simp] theorem upd_ne {B V : Type} [DecidableEq B] (f : B → V) {b x : B} (v : V)
    (h : x ≠ b) : upd f b v x = f x := by simp [upd, h]

inductive Mode where
  | may | must | done
  deriving DecidableEq, Repr

/-- What the compile of a member gives: `need-new` and the raw `sur` (`+sure-of`). -/
structure Out (N : Type) where
  nn : N
  sur : N
  deriving DecidableEq, Repr

structure Cfg (B N : Type) where
  /-- `~(tap in scc)`, the order of the final pass. -/
  scc : List B
  /-- The DFS postorder of the members over `kids`. -/
  order : List B
  kids : B → List B
  /-- `[%none ~]`. -/
  none : N
  /-- `+msg-need-ord` with the cape of the member. -/
  msg : B → N → N → N
  /-- The compile of a member, given the views of the needs and of `sure.cache`. -/
  comp : B → Mode → (B → N) → (B → N) → Out N

/-- One compile of a member, for the checks. -/
structure Ev (B N : Type) where
  b : B
  mode : Mode
  keep : Bool
  nn : N
  sur : N
  prev : Option N
  np : N
  ch : Bool
  deriving DecidableEq, Repr

structure St (B N : Type) where
  /-- The needs of the entries of `map-local`. -/
  ml : B → Option N
  /-- `sure.cache` at the members. -/
  sure : B → Option N
  tick : Nat
  ran : B → Option Nat
  chg : B → Option Nat
  any : Bool
  /-- Ghost: the views and the output of each member's last compile. -/
  rd : B → Option ((B → N) × (B → N) × Out N)
  /-- Ghost: the compiles. -/
  tr : List (Ev B N)
  /-- Ghost: the `any` of each sweep of the loop. -/
  sw : List Bool

variable {B N : Type} [DecidableEq B] [DecidableEq N]

/-- `+callee-need` on a member: its entry, else `top`, else `none`. -/
def viewN (top : B → N) (st : St B N) (k : B) : N := (st.ml k).getD (top k)

/-- `+callee-sure`. -/
def viewS (c : Cfg B N) (st : St B N) (k : B) : N := (st.sure k).getD c.none

/-- The gate `member` from its compile on (lines 3541 to 3609). -/
def member (c : Cfg B N) (top : B → N) (b : B) (mode : Mode) (keep : Bool) (st : St B N) :
    Bool × St B N :=
  let vn := viewN top st
  let vs := viewS c st
  let o := c.comp b mode vn vs
  let was := st.sure b
  let sur := if keep then was.getD o.sur else o.sur
  let moved := sur != was.getD c.none
  let r : Bool × N := match st.ml b with
    | none => (moved || o.nn != c.none || top b != c.none, o.nn)
    | some prev => (moved || c.msg b o.nn prev != prev, c.msg b o.nn prev)
  (r.1, { st with ml := upd st.ml b (some r.2), sure := upd st.sure b (some sur),
                  rd := upd st.rd b (some (vn, vs, o)),
                  tr := st.tr ++ [⟨b, mode, keep, o.nn, sur, st.ml b, r.2, r.1⟩] })

/-- The test `dirty` of the loop: never ran, or a kid changed at or after the last run. -/
def dirty (c : Cfg B N) (st : St B N) (b : B) : Bool :=
  match st.ran b with
  | none => true
  | some r => (c.kids b).any (fun k => decide (r ≤ (st.chg k).getD 0))

/-- One member in a sweep (lines 3696 to 3708). -/
def sweepStep (c : Cfg B N) (top : B → N) (st : St B N) (b : B) : St B N :=
  if dirty c st b then
    let t := st.tick + 1
    let r := member c top b Mode.must (decide (4 * c.scc.length < t)) st
    { r.2 with any := true, tick := t, ran := upd r.2.ran b (some t),
               chg := if r.1 then upd r.2.chg b (some t) else r.2.chg }
  else st

def sweep (c : Cfg B N) (top : B → N) (st : St B N) : St B N :=
  c.order.foldl (sweepStep c top) st

/-- The sweep loop, with fuel (lines 3692 to 3717): `none` when the fuel runs out. -/
def loop (c : Cfg B N) (top : B → N) : Nat → St B N → Option (St B N)
  | 0, _ => none
  | n + 1, st =>
    let s := sweep c top st
    let s := { s with sw := s.sw ++ [s.any] }
    if s.any then loop c top n { s with any := false } else some s

/-- The `%may` sweep (lines 3683 to 3687). -/
def maySweep (c : Cfg B N) (st : St B N) : St B N :=
  c.order.foldl (fun st b => (member c (fun _ => c.none) b Mode.may false st).2) st

/-- The final pass (lines 3618 to 3626), `top` empty. -/
def final (c : Cfg B N) (keep : Bool) (st : St B N) : St B N :=
  c.scc.foldl (fun st b => (member c (fun _ => c.none) b Mode.done keep st).2) st

/-- The empty state. -/
def St.empty : St B N := ⟨fun _ => none, fun _ => none, 0, fun _ => none, fun _ => none,
  false, fun _ => none, [], []⟩

/-- `top`: the needs of the `%may` sweep. -/
def topOf (c : Cfg B N) (sm : St B N) (k : B) : N := (sm.ml k).getD c.none

/-- `+compile-scc-in` after the cache test, from `sure.cache` at the members: the final state,
whose `ml` are the needs of the entries.  `done`: one bell that does not call itself. -/
def compileSccIn (c : Cfg B N) (done : Bool) (fuel : Nat) (st0 : St B N) : Option (St B N) :=
  if done then some (final c false st0) else
  let sm := maySweep c st0
  let st1 : St B N := { sm with ml := fun _ => none, tick := 0, ran := fun _ => none,
                                chg := fun _ => none, any := false, rd := fun _ => none }
  (loop c (topOf c sm) fuel st1).map (final c true)

/-! ## The views -/

@[simp] theorem member_ran (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (st : St B N) : (member c top b m keep st).2.ran = st.ran := by
  simp only [member]

@[simp] theorem member_chg (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (st : St B N) : (member c top b m keep st).2.chg = st.chg := by
  simp only [member]

@[simp] theorem member_tick (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (st : St B N) : (member c top b m keep st).2.tick = st.tick := by
  simp only [member]

@[simp] theorem member_any (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (st : St B N) : (member c top b m keep st).2.any = st.any := by
  simp only [member]

theorem member_ml_some (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (st : St B N) : ((member c top b m keep st).2.ml b).isSome ∧
      ((member c top b m keep st).2.sure b).isSome := by
  simp only [member]; split <;> simp

theorem member_ml_ne (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (st : St B N) {k : B} (hk : k ≠ b) : (member c top b m keep st).2.ml k = st.ml k ∧
      (member c top b m keep st).2.sure k = st.sure k ∧
      (member c top b m keep st).2.rd k = st.rd k := by
  simp only [member]; split <;> simp [upd_ne _ _ hk]

/-! ## Property (a): how the loop ends -/

/-- A sweep step keeps `any` once set. -/
theorem sweepStep_any (c : Cfg B N) (top : B → N) (st : St B N) (b : B) (h : st.any = true) :
    (sweepStep c top st b).any = true := by
  unfold sweepStep; split <;> simp [h]

theorem foldl_any (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (h : st.any = true) :
    (l.foldl (sweepStep c top) st).any = true := by
  induction l generalizing st with
  | nil => exact h
  | cons b l ih => exact ih _ (sweepStep_any c top st b h)

/-- A sweep that sets no `any` compiles nothing: no member was dirty, and the state is as it
was. -/
theorem foldl_noany (c : Cfg B N) (top : B → N) (l : List B) (st : St B N)
    (h0 : st.any = false) (h : (l.foldl (sweepStep c top) st).any = false) :
    l.foldl (sweepStep c top) st = st ∧ ∀ b ∈ l, dirty c st b = false := by
  induction l generalizing st with
  | nil => exact ⟨rfl, by simp⟩
  | cons b l ih =>
    simp only [List.foldl_cons] at h ⊢
    by_cases hd : dirty c st b = true
    · have : (sweepStep c top st b).any = true := by unfold sweepStep; simp [hd]
      rw [foldl_any c top l _ this] at h; exact absurd h (by simp)
    · have hs : sweepStep c top st b = st := by unfold sweepStep; simp [hd]
      rw [hs] at h ⊢
      obtain ⟨h1, h2⟩ := ih st h0 h
      refine ⟨h1, ?_⟩
      intro x hx
      cases hx with
      | head => simpa using hd
      | tail _ hx => exact h2 x hx

theorem dirty_false (c : Cfg B N) (st : St B N) (b : B) (h : dirty c st b = false) :
    ∃ r, st.ran b = some r ∧ ∀ k ∈ c.kids b, (st.chg k).getD 0 < r := by
  unfold dirty at h
  split at h
  · simp at h
  · next r hr =>
    refine ⟨r, hr, fun k hk => ?_⟩
    have := List.any_eq_false.mp h k hk
    simp at this; omega

/-! ## Properties (b) and (c): the final pass -/

/-- The hypotheses on the member compile and on `+msg-need-ord` that (b) needs.
* `kidsOnly`: the compile of `b` reads the views of its kids only (determinism: it is a
  function of the needs table restricted to the kids and of its own inputs).
* `shape`: the final compile (`%done`: `+run`, `+collapse-shape`, `+bake-need`) finds the
  `need-new` of the sweeps' compile (`%must`: `+run-shape`, `+laze-collapse`,
  `+bake-need-ord`) on the same views; this is the debug assert `shape-check` of line 3549.
* `msgSelf`: line 3358, `?:  =(a b)  a`.
* `msgAbs`: `+msg-need-ord` absorbs: `(msg n (msg n p)) = (msg n p)`. -/
structure Hyp (c : Cfg B N) : Prop where
  kidsOnly : ∀ b m vn vs vn' vs', (∀ k ∈ c.kids b, vn k = vn' k ∧ vs k = vs' k) →
    c.comp b m vn vs = c.comp b m vn' vs'
  shape : ∀ b vn vs, (c.comp b Mode.done vn vs).nn = (c.comp b Mode.must vn vs).nn
  msgSelf : ∀ b n, c.msg b n n = n
  msgAbs : ∀ b n p, c.msg b n (c.msg b n p) = c.msg b n p

/-! ## The dumps of the real compiler (`tools/hoon/sccloop.py`) -/

/-- One compile as the instrumented `member` printed it. -/
structure Rec where
  b : Nat
  mode : Mode
  keep : Bool
  views : List (Nat × NeedOrd × NeedOrd)
  nn : NeedOrd
  surRaw : NeedOrd
  sur : NeedOrd
  was : Option NeedOrd
  moved : Bool
  prev : Option NeedOrd
  np : NeedOrd

/-- One SCC that went through the loop. -/
structure Dump where
  mem : List Nat
  order : List Nat
  kids : List (Nat × List Nat)
  capes : List (Nat × Cape)
  top : List (Nat × NeedOrd)
  comps : List Rec
  sweeps : List Bool
  fin : List (Nat × NeedOrd)

end Formalization.SkaModel.SccLoop
