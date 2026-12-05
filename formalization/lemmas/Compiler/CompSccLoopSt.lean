import lemmas.Compiler.CompSccLoopParts
import lemmas.Compiler.CompSccLoopGate
import lemmas.Hoon.MapFolds
import lemmas.Hoon.UniBy
import lemmas.Ska.SccLoop

/-! # The nouns of the loop of `+compile-scc-in` and the model state (README Gaps 21.11)

The relation `StN` between a model state of `Ska/SccLoop.lean` (bells are nouns, `B = Noun`) and
the nouns the trap of the sweeps carries:

* `st = [any tick ned ran chg]`: `any` a loobean, `tick` and `ned` atoms, `ran` and `chg` treaps
  of bells to ticks under `mugF` that hold the model's `ran`, `chg` (`TickMap`, for every key);
* `map-local` and `cache` (the `ML`, `CA` of the trap core `LoopP.core`): any relation `R` of
  the model's `ml` and `sure` to them, a parameter.  What is assumed of it is exactly what the
  member gate hypothesis `MemGate` says: a member run on nouns that `R` relates to the model's
  `ml`, `sure` returns the model's `chg` and nouns that `R` relates to the model's new `ml`,
  `sure`.  The cache threads (each run's product cache is the next run's input); `R` may carry
  any invariant of it (for the reading of Gaps 21.10: the cache extends the one the loop started
  with, with fresh entries only outside the SCC).  Since the pill of 2b315ccb the sweep itself
  reads `map-local` (`nee`: the need of the member's entry before and after its compile), so one
  more thing is asked of `R`: `MlRead`, the entry of `map-local` at a bell shows the model's need.

The ghost fields of `St` (`rd`, `tr`, `sw`) have no noun. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.SccLoop

/-- The fixed nouns of the loop: `done`, `kids`, the sample of `+compile-scc-in` with the cache it
was called with (`CA0`, which `member` and `final` keep in their context), `top`, `may` and
`order`. -/
structure LoopP where
  DN : Noun
  KIDS : Noun
  SCC : Noun
  LONG : Noun
  JH : Noun
  CA0 : Noun
  TOP : Noun
  MAY : Noun
  ORD : Noun

namespace LoopP

/-- The context of `member` and `final`. -/
def ctx (p : LoopP) : Noun := csiCtx p.DN p.KIDS p.SCC p.LONG p.JH p.CA0

/-- The gate `member`. -/
def mg (p : LoopP) : Noun := C memBody (C memBunt p.ctx)

/-- The subject of `final`. -/
def sm (p : LoopP) : Noun := csiSM p.DN p.KIDS p.SCC p.LONG p.JH p.CA0

/-- The gate `final`. -/
def fg (p : LoopP) : Noun := C fBody (C fBunt p.sm)

/-- The subject of `csiFix`, with `map-local` `ML` (axis 62) and `cache` `CA` (axis 2039). -/
def subj (p : LoopP) (ML CA : Noun) : Noun :=
  C p.fg (C p.mg (C p.DN (C p.KIDS (C ML (C csiBody (C (csiSam p.SCC p.LONG p.JH CA) compK))))))

/-- The trap core of the sweeps: `counter`, `st`, then `[top may order subject]`; `map-local` at
axis 4094, `cache` at axis `0x1fff7`. -/
def core (p : LoopP) (CNT ST ML CA : Noun) : Noun :=
  csfCore CNT ST (C p.TOP (C p.MAY (C p.ORD (p.subj ML CA))))

end LoopP

/-- A tick of `ran` or `chg` as `+get:by` gives it. -/
def tickOpt : Option Nat → Noun
  | none => A 0
  | some t => C (A 0) (A t)

/-- A treap of bells to ticks that holds `f` (at every key). -/
def TickMap (f : Noun → Option Nat) (M : Noun) : Prop :=
  IsMap mugF M ∧ ∀ k v, Get M k v ↔ ∃ t, f k = some t ∧ v = A t

variable {N : Type} [DecidableEq N]

/-- **`StN`**: the noun `st = [any tick ned ran chg]` of a model state. -/
def StN (st : St Noun N) (ST : Noun) : Prop :=
  ∃ RAN CHG, ST = C (loob st.any) (C (A st.tick) (C (A st.ned) (C RAN CHG))) ∧ TickMap st.ran RAN ∧
    TickMap st.chg CHG

/-- What `+get:by` of `map-local` at `b` gives for the model's entry `o`: `~`, or a unit of an
entry whose head (`need`) is the noun `enc n` of the need. -/
def MlAt (enc : N → Noun) (o : Option N) (b ML : Noun) : Prop :=
  match o with
  | none => getF mugF b ML = some (A 0)
  | some n => ∃ t, getF mugF b ML = some (C (A 0) (C (enc n) t))

/-- **`R` shows the needs of `map-local`**: under some injective reading `enc` of the needs as
nouns, `+get:by` of `map-local` at every bell gives the model's entry (`MlAt`).  The sweep's
`nee` (`!=(need.u.s need:(~(got by ray.r) b))`) compares the two nouns. -/
def MlRead (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop) : Prop :=
  ∃ enc : N → Noun, (∀ a b, enc a = enc b → a = b) ∧
    ∀ ml sure ML CA, R ml sure ML CA → ∀ b, MlAt enc (ml b) b ML

/-- `MlRead` of a relation that implies one with `MlRead`. -/
theorem MlRead.mono {R R' : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop} (h : MlRead R)
    (hi : ∀ ml sure ML CA, R' ml sure ML CA → R ml sure ML CA) : MlRead R' := by
  obtain ⟨enc, henc, hr⟩ := h
  exact ⟨enc, henc, fun ml sure ML CA h' => hr ml sure ML CA (hi ml sure ML CA h')⟩

/-- **The member gate, as the one hypothesis about `+run`** (the shape of `hm` of
`csi_final_one`, for every member, `keep` and state): on the sample `[b MODE keep ML TOP CA]`,
with `R` relating the state's `ml`, `sure` to `ML`, `CA`, the gate returns `[chg ray cache]`
with `chg` the model's (`member c top b mode keep st`), and `R` relates the model's new `ml`,
`sure` to `ray`, `cache`. -/
def MemGate (c : Cfg Noun N) (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (ctx : Noun) (top : Noun → N) (TOP : Noun) (mode : Mode) (MODE : Noun) : Prop :=
  ∀ (st : St Noun N) (keep : Bool) (b ML CA : Noun), b ∈ c.scc → R st.ml st.sure ML CA →
    ∃ ML' CA', nock (C memBody (C (memSam b MODE (loob keep) ML TOP CA) ctx)) memBody
        = some (C (loob (member c top b mode keep st).1) (C ML' CA')) ∧
      R (member c top b mode keep st).2.ml (member c top b mode keep st).2.sure ML' CA'

/-- **The member gate at ONE `keep`, asked at the states of `D` only** (track K55): `MemGate` is
the instance at every `keep` and `D := fun _ => True` (`MemGate.at`).  The final pass of the loop
runs `member b %done &` at the states the model's pass goes through and at no other, so the gates
of the loop (`fin_fold`, `fin_scc_gate`, `trap_loop`, `csf_fix_loop`, `csi_gate_loop` and the gates
above) take their `%done` hypothesis in this form, with a `D` that holds at every state of the
model's final pass (their `hD`).  What it buys: a fact of the final pass alone (the entries of
`sure` are the final ones, `Glue.final_pass_sure`) is a premise of the `%done` leaf. -/
def MemGateAt (D : St Noun N → Prop) (c : Cfg Noun N)
    (R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop)
    (ctx : Noun) (top : Noun → N) (TOP : Noun) (mode : Mode) (MODE : Noun) (keep : Bool) : Prop :=
  ∀ (st : St Noun N) (b ML CA : Noun), b ∈ c.scc → D st → R st.ml st.sure ML CA →
    ∃ ML' CA', nock (C memBody (C (memSam b MODE (loob keep) ML TOP CA) ctx)) memBody
        = some (C (loob (member c top b mode keep st).1) (C ML' CA')) ∧
      R (member c top b mode keep st).2.ml (member c top b mode keep st).2.sure ML' CA'

/-- `MemGate` is `MemGateAt` at every `keep` and every state. -/
theorem MemGate.at {c : Cfg Noun N} {R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop}
    {ctx : Noun} {top : Noun → N} {TOP : Noun} {mode : Mode} {MODE : Noun}
    (h : MemGate c R ctx top TOP mode MODE) (keep : Bool) :
    MemGateAt (fun _ => True) c R ctx top TOP mode MODE keep :=
  fun st b ML CA hb _ hR => h st keep b ML CA hb hR

/-- `MemGate` from `MemGateAt` at every `keep` and every state. -/
theorem MemGate.ofAt {c : Cfg Noun N} {R : (Noun → Option N) → (Noun → Option N) → Noun → Noun → Prop}
    {ctx : Noun} {top : Noun → N} {TOP : Noun} {mode : Mode} {MODE : Noun}
    (h : ∀ keep, MemGateAt (fun _ => True) c R ctx top TOP mode MODE keep) : MemGate c R ctx top TOP mode MODE :=
  fun st keep b ML CA hb hR => h keep st b ML CA hb trivial hR

/-! ### The states of the sweeps (track K56) -/

/-- **The states of the `%may` sweep** from `st0`: after any prefix of `order`.  The `%may` gate of
the loop (`may_roll`) is asked at these states only. -/
def MaySt (c : Cfg Noun N) (st0 s : St Noun N) : Prop :=
  ∃ pre post, c.order = pre ++ post ∧
    s = pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.may false st).2) st0

/-- The state the loop starts its next sweep from, when the sweep from `st` changed something. -/
def nextSt (c : Cfg Noun N) (top : Noun → N) (st : St Noun N) : St Noun N :=
  { ({ sweep c top st with sw := (sweep c top st).sw ++ [(sweep c top st).any] } : St Noun N) with any := false }

/-- `SweepFrom c top st s`: the loop that starts a sweep at `st` starts a sweep at `s` (now or
after some sweeps that changed something). -/
inductive SweepFrom (c : Cfg Noun N) (top : Noun → N) : St Noun N → St Noun N → Prop
  | here (st : St Noun N) : SweepFrom c top st st
  | next {st st2 s : St Noun N} : (sweep c top st).any = true → st2 = nextSt c top st → SweepFrom c top st2 s →
      SweepFrom c top st s

/-- The state the `%must` loop starts from (lines 3707 to 3711): the `%may` state with an empty
`map-local` and the counters of the loop reset. -/
def loopStart (c : Cfg Noun N) (st0 : St Noun N) : St Noun N :=
  { maySweep c st0 with ml := fun _ => none, tick := 0, ned := 0, ran := fun _ => none,
                        chg := fun _ => none, any := false, rd := fun _ => none }

/-- **The states of the `%must` sweeps** of the loop from `st0`: after any prefix of `order` in a
sweep the loop starts.  The `%must` gate of the loop (`trap_loop`) is asked at these states only. -/
def MustSt (c : Cfg Noun N) (st0 s : St Noun N) : Prop :=
  ∃ st', SweepFrom c (topOf c (maySweep c st0)) (loopStart c st0) st' ∧ ∃ pre post, c.order = pre ++ post ∧
    s = pre.foldl (sweepStep c (topOf c (maySweep c st0))) st'

/-- `kids` holds `c.kids` at the members: `(~(get ju kids) b)` is a set whose members are the
kids of `b`. -/
def KidsN (c : Cfg Noun N) (KIDS : Noun) : Prop :=
  ∀ b ∈ c.scc, ∃ out, getF mugF b KIDS = some out ∧ Tree (unUnit out) ∧
    ∀ k, k ∈ preorder (unUnit out) ↔ k ∈ c.kids b

/-- `scc` is a set whose `+tap` is `c.scc` (so `~(wyt in scc)` is its length). -/
def SccN (c : Cfg Noun N) (SCC : Noun) : Prop :=
  Tree SCC ∧ tapList SCC = c.scc ∧ (preorder SCC).length = c.scc.length

/-- The print of `csfRec`, `(print-comp 0 |.(leaf+"[fixpoint-compilation {(scow %ud counter)}]"))`,
returns a gate that gives back its sample.  `print-comp` (lines 107 to 110) is `!@  comp-verb
same  %*($ slog pri pri, a ~[$:print])`, and line 100 (`=/  comp-verb  ~`) is commented out, so
`comp-verb` is NOT defined.  `!@  wing  a  b` is `a` when the wing is absent (`+mint` of
`hoon.hoon`: `?.((feel p.gen) $(gen q.gen) $(gen r.gen))`), so the pill's `print-comp` is `same`:
its battery `print_comp.battery` is `[9 97710 [0 511]]`, the pull of the arm `same` (README Gaps
21.14; an earlier reading took the `+slog` branch).  What this needs: `same` gives back its
sample.  (Were `comp-verb` defined, the `+slog` branch would also need `+scow %ud` on an atom to
return a tape and the `%slog` hint, whose clue is a cell that returns, to return its body,
`nock_op11_cell`.) -/
def PrintId (p : LoopP) : Prop :=
  ∀ (k : Nat) (ST ML CA RES : Noun), ∃ BAT SAM CTX,
    nock (C RES (p.core (A k) ST ML CA)) csfRecPrint = some (C BAT (C SAM CTX)) ∧
      ∀ x, nock (C BAT (C x CTX)) BAT = some x

/-! ## The empty state -/

theorem tickMap_empty : TickMap (fun _ => none) (A 0) :=
  ⟨IsMap.nil, fun k v => by simp [get_nil]⟩

theorem stN_st0 (st : St Noun N) (h0 : st.any = false) (ht : st.tick = 0) (hn : st.ned = 0)
    (hr : st.ran = fun _ => none) (hc : st.chg = fun _ => none) : StN st csfSt0 :=
  ⟨A 0, A 0, by simp [csfSt0, csfOrdBunt, h0, ht, hn, loob], hr ▸ tickMap_empty, hc ▸ tickMap_empty⟩

/-- `+get:by` on a `TickMap`. -/
theorem tickMap_get {f : Noun → Option Nat} {M : Noun} (h : TickMap f M) (k : Noun) :
    getF mugF k M = some (tickOpt (f k)) := by
  rcases e : f k with _ | t
  · exact getF_none h.1 (fun v hv => by obtain ⟨t, ht, _⟩ := (h.2 k v).1 hv; simp [e] at ht)
  · exact getF_some h.1 ((h.2 k (A t)).2 ⟨t, e, rfl⟩)

/-- `+put:by` on a `TickMap`. -/
theorem tickMap_put {f : Noun → Option Nat} {M : Noun} (h : TickMap f M) (k : Noun) (t : Nat) :
    ∃ M', putF mugF k (A t) M = some M' ∧ TickMap (upd f k (some t)) M' := by
  obtain ⟨out, hput, hmap, hget⟩ := putF_spec mugF M k (A t) h.1
  refine ⟨out, hput, hmap, fun k' v' => ?_⟩
  rw [hget, h.2]
  by_cases e : k' = k
  · subst e; simp [upd, eq_comm]
  · simp [upd, e]

end Compiler
end Formalization
