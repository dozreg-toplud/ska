import proofs.Sound.Interpreter.Interp
import proofs.Model.Ska.Contract
import proofs.Model.Ska.RtlBehind

/-!
# The contract between the compiler and the interpreter

What the code that the compiler returns must do, for the interpreter to agree
with `+mink`.  It is stated about the code alone: a function's code is run by
`execEntry` against an arbitrary `Oracle` that answers its calls, and the
contract says that the run agrees with `+mink` on the function's formula
whenever the oracle agrees with `+mink` on the calls.  The interpreter's own
oracle is one such oracle (`Theorems.lean`), so the contract for every piece
of code the compiler returns is all that the interpreter needs.

## The pieces

* `Fits sock n`: the noun `n` is one of the nouns the sock describes.  A bell
  `[less fol]` is compiled for the subjects that fit `less`.
* `split need n`: the arguments of a function whose subject shape is `need`,
  on the subject `n`.  The registers of a `need-ordered` are its leaves in
  preorder, the whole of a `%both` before its parts (`+flatten-need`,
  `+need-ord-alloc-regs`).
* `Needs`: what the compiler says the subject shape of each bell is, as a
  partial map.  A call `%cal a v` passes the values of `v` as the split of the
  callee's subject by the callee's need, which the caller was compiled with.
* `FrameRel N fi fm`: the frame `fi` of an interpreter trace stands for the
  frame `fm` of a `+mink` trace.  Frames that both push are equal; the
  interpreter's `[%meaf a vals]` stands for `[%mean trap]` when `vals` is the
  split of a noun that fits `a` and has the `+mack` of `trap`; `[%meac n]`
  stands for `[%mean trap]` when the trap computes `n`.  `ToneRel` lifts it to tones.
* `RetsOf`: the shape each bell returns its product in, as `rets.cache` has it, a partial map.  Code
  that calls `a` with `%cal` or `%caf` was compiled against the entry of `a`, and `+eval-blob` reads the
  entry in the state after the call (`Oracle.rets`): the contract asks that the table the code was
  compiled against is in every state of the run, as it asks of the needs.
* `OracleFwdAt`, `OracleBwd`, `OracleSteps`: an oracle answers calls as
  `+mink` runs them, in the two directions, and its answers keep an invariant;
  the forward one answers the calls by subject `k` fuel ahead (`OracleFwd` at
  `k = 0`).
* `ContractFwdAt`, `ContractBwd`, `SlackContract`: the contract of a piece of code on a subject and of a bell's code,
  at the slack `k` (one definition).  `BellContractAt` (what `Sound` asks) is `SlackContract` at `0` for code by subject
  and at `1` for n-ary code (its fall calls its own bell by subject at the fuel of
  the whole run).
* `Sound`: every answer of the compiler satisfies the contract.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Arguments -/


/-- The subject shape of each bell, as the compiler answers `%dire` with it
(for `mono`, whether there is an answer at all). -/
abbrev Needs := Bell → Bool → Option NeedOrd

/-- `N'` answers whatever `N` answers, the same way. -/
def Needs.le (N N' : Needs) : Prop := ∀ b m x, N b m = some x → N' b m = some x

instance : LE Needs := ⟨Needs.le⟩

theorem Needs.le_refl (N : Needs) : N ≤ N := fun _ _ _ h => h

theorem Needs.le_trans {N N' N'' : Needs} (h : N ≤ N') (h' : N' ≤ N'') : N ≤ N'' :=
  fun b m x hx => h' b m x (h b m x hx)

/-- The shape each bell returns its product in, as `rets.cache` has it (`get`): `none` for a bell without an
entry, `some Rets.one` for `~` (one register; a hot bell has it). -/
abbrev RetsOf := Bell → Option Rets

/-- `P'` has every entry of `P`. -/
def RetsOf.le (P P' : RetsOf) : Prop := ∀ b x, P b = some x → P' b = some x

instance : LE RetsOf := ⟨RetsOf.le⟩

theorem RetsOf.le_refl (P : RetsOf) : P ≤ P := fun _ _ h => h

theorem RetsOf.le_trans {P P' P'' : RetsOf} (h : P ≤ P') (h' : P' ≤ P'') : P ≤ P'' :=
  fun b x hx => h' b x (h b x hx)

/-- The table as `+eval-blob` reads it, `(~(gut by rets.cache) a ~)`. -/
def RetsOf.gut (P : RetsOf) : Shapes := fun a => (P a).getD Rets.one

theorem RetsOf.gut_le {P P' : RetsOf} (h : P ≤ P') {a : Bell} {x : Rets} (ha : P a = some x) :
    P'.gut a = P.gut a := by
  simp [RetsOf.gut, ha, h a x ha]

/-- The argument values of a call of `b` on the subject `s`: the subject
itself for a call by subject (`mono`), else its split by the callee's need.
`none` if the compiler has no answer for the callee. -/
def argsFor (N : Needs) (b : Bell) (mono : Bool) (s : Noun) : Option (List Noun) :=
  (N b mono).bind fun nd => if mono then some [s] else split nd s

/-! ## Lists in step -/

inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

namespace Forall2

theorem imp {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {as bs}, Forall2 R as bs → Forall2 R' as bs
  | _, _, nil => nil
  | _, _, cons hab rest => cons (h _ _ hab) (imp h rest)

theorem length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as bs}, Forall2 R as bs → as.length = bs.length
  | _, _, nil => rfl
  | _, _, cons _ rest => by simp [length_eq rest]

theorem append {α β : Type} {R : α → β → Prop} :
    ∀ {as bs cs ds}, Forall2 R as bs → Forall2 R cs ds → Forall2 R (as ++ cs) (bs ++ ds)
  | _, _, _, _, nil, h => h
  | _, _, _, _, cons hab rest, h => cons hab (append rest h)

theorem take {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {as bs}, Forall2 R as bs → Forall2 R (as.take n) (bs.take n)
  | 0, _, _, _ => by simp; exact nil
  | _ + 1, _, _, nil => nil
  | n + 1, _, _, cons hab rest => cons hab (take n rest)

theorem drop {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {as bs}, Forall2 R as bs → Forall2 R (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, nil => nil
  | n + 1, _, _, cons _ rest => drop n rest

theorem reverse {α β : Type} {R : α → β → Prop} :
    ∀ {as bs}, Forall2 R as bs → Forall2 R as.reverse bs.reverse
  | _, _, nil => nil
  | _, _, cons hab rest => by
    simp only [List.reverse_cons]
    exact append (reverse rest) (cons hab nil)

end Forall2

theorem skip_forall2 (lib : Lib) {α β : Type} {R : α → β → Prop} {la : Noun → α} {lb : Noun → β}
    (hl : ∀ m, R (la m) (lb m)) {as : List α} {bs : List β} (h : Forall2 R as bs) :
    Forall2 R (skip lib la as) (skip lib lb bs) := by
  have hlen := h.length_eq
  unfold skip
  rw [hlen]
  split
  · exact Forall2.append (Forall2.take 512 h)
      (Forall2.cons (hl _) (Forall2.drop _ h))
  · exact h

/-! ## Traces -/

/-- `+mack` of a trap: `+mink` on the trap with its head as the formula and
no scry gate returns `[%0 n]`. -/
def MackRel (lib : Lib) (trap n : Noun) : Prop :=
  ∃ h t, trap = C h t ∧ Mink lib (A 0) [] trap h (Tone.zero n)

/-- `+mack` of two traps agree: both are cells; where one returns `[%0 n]`
so does the other; where one returns at all so does the other.  `+mack` is
`+mink` on the trap with its head as the formula, no scry gate (`A 0`) and
an empty trace, as `+rend` runs it (`rendF`, `Mink.lean`).  So `+rend` makes
the same tank of both, or of neither: `MackSame.rend` below. -/
def MackSame (lib : Lib) (trap' trap : Noun) : Prop :=
  ∃ h' t' h t, trap' = C h' t' ∧ trap = C h t ∧
    (∀ n, Mink lib (A 0) [] (C h' t') h' (Tone.zero n) ↔ Mink lib (A 0) [] (C h t) h (Tone.zero n)) ∧
    ((∃ r, Mink lib (A 0) [] (C h' t') h' r) ↔ ∃ r, Mink lib (A 0) [] (C h t) h r)

/-- `+rend` of a `%mean` frame whose `+mack` agrees with that of another: the tank of the other. -/
theorem rend_of_mack (lib : Lib) {h' t' h t : Noun}
    (hz : ∀ n, Mink lib (A 0) [] (C h' t') h' (Tone.zero n) → Mink lib (A 0) [] (C h t) h (Tone.zero n))
    (hz' : ∀ n, Mink lib (A 0) [] (C h t) h (Tone.zero n) → Mink lib (A 0) [] (C h' t') h' (Tone.zero n))
    (hr : (∃ r, Mink lib (A 0) [] (C h' t') h' r) → ∃ r, Mink lib (A 0) [] (C h t) h r)
    {k : Nat} {z : Noun} (h1 : rendF lib k (Tag.mean, C h' t') = some z) :
    ∃ k', rendF lib k' (Tag.mean, C h t) = some z := by
  simp only [rendF, ite_true] at h1
  cases hm : minkF lib (A 0) k [] (C h' t') h' with
  | none => rw [hm] at h1; simp at h1
  | some r =>
    rw [hm] at h1
    by_cases hzr : ∃ v, r = Tone.zero v
    · obtain ⟨v, rfl⟩ := hzr
      simp only [Option.some.injEq] at h1
      obtain ⟨k', hk'⟩ := hz v ⟨k, hm⟩
      exact ⟨k', by simp only [rendF, ite_true, hk', h1]⟩
    · have h1' : leafHash = z := by
        cases r with
        | zero v => exact absurd ⟨v, rfl⟩ hzr
        | one v => simpa using h1
        | two tr => simpa using h1
      obtain ⟨r2, k', hk'⟩ := hr ⟨r, k, hm⟩
      refine ⟨k', ?_⟩
      simp only [rendF, ite_true, hk']
      cases r2 with
      | zero v2 => exact absurd ⟨v2, (Mink.det (hz' v2 ⟨k', hk'⟩) ⟨k, hm⟩).symm⟩ hzr
      | one _ => exact congrArg some h1'
      | two _ => exact congrArg some h1'

/-- Two `%mean` frames whose traps have the same `+mack` render alike. -/
theorem MackSame.rend {lib : Lib} {trap' trap : Noun} (hm : MackSame lib trap' trap) (z : Noun) :
    (∃ k, rendF lib k (Tag.mean, trap') = some z) ↔ ∃ k, rendF lib k (Tag.mean, trap) = some z := by
  obtain ⟨h', t', h, t, rfl, rfl, hz, hr⟩ := hm
  exact ⟨fun ⟨k, hk⟩ => rend_of_mack lib (fun n => (hz n).1) (fun n => (hz n).2) hr.1 hk,
    fun ⟨k, hk⟩ => rend_of_mack lib (fun n => (hz n).2) (fun n => (hz n).1) hr.2 hk⟩

theorem MackSame.symm {lib : Lib} {a b : Noun} (h : MackSame lib a b) : MackSame lib b a := by
  obtain ⟨h', t', h, t, e1, e2, hz, hr⟩ := h
  exact ⟨h, t, h', t', e2, e1, fun n => (hz n).symm, hr.symm⟩

theorem MackSame.trans {lib : Lib} {a b c : Noun} (h1 : MackSame lib a b) (h2 : MackSame lib b c) :
    MackSame lib a c := by
  obtain ⟨ha, ta, hb, tb, e1, e2, hz, hr⟩ := h1
  obtain ⟨hb', tb', hc, tc, e3, e4, hz', hr'⟩ := h2
  subst e1 e4
  rw [e2] at e3
  cases e3
  exact ⟨ha, ta, hc, tc, rfl, rfl, fun n => (hz n).trans (hz' n), hr.trans hr'⟩

/-- The frame `fi` of an interpreter trace stands for the frame `fm` of a
`+mink` trace: both render to the same tank. -/
inductive FrameRel (lib : Lib) (N : Needs) : Frame → Frame → Prop where
  /-- A frame of a dynamic hint that `+mink` keeps, pushed by `%hdp` or by a
  failed scry. -/
  | same {tag : Nat} {d : Noun} : stopTag tag = true → FrameRel lib N (tag, d) (tag, d)
  /-- A deferred `%mean`: the arm `a` of the trap, on the split of a trap
  `[h t]` that fits `a` and has `a`'s formula as its head; the trap of
  `+mink` is any noun with the `+mack` of `[h t]` (`MackSame`; `[h t]`
  itself is one, `MackSame.refl`).  The only reader of the content of a frame
  is the renderer, so the trap is seen through `+mack` here as it is at
  `meac` and `mear`.  The bell is one that `+poke` takes (`+validate-bell`). -/
  | meaf {a : Bell} {vals : List Noun} {h t trap : Noun} {nd : NeedOrd} :
      Bell.ofNoun? a.toNoun = some a → Fits a.less (C h t) → a.fol = h →
      N a false = some nd → split nd (C h t) = some vals → MackSame lib (C h t) trap →
      FrameRel lib N (Tag.meaf, C a.toNoun (listNoun id vals)) (Tag.mean, trap)
  /-- A constant `%mean`: the product of the trap. -/
  | meac {n trap : Noun} : MackRel lib trap n → FrameRel lib N (Tag.meac, n) (Tag.mean, trap)
  /-- A `%mean` whose trap the code REBUILT: a plain `%mean` frame on both
  sides, the traps not the same noun.  Produced on the cold path of a soft
  call whose callee is the arm of a deferred `%mean` (`+soft-emit`:
  `[%hdp %mean rub body]`, `rub` the trap rebuilt by `+soft-cons` from the
  arguments and the data of the bell's sock).  The premise is (NEED-DET) of
  the arm's bell on the rebuilt subject (`Reb`), a fact of the analysis. -/
  | mear {trap' trap : Noun} : MackSame lib trap' trap →
      FrameRel lib N (Tag.mean, trap') (Tag.mean, trap)

/-- The tone `ti` of the interpreter stands for the tone `tm` of `+mink`. -/
inductive ToneRel (lib : Lib) (N : Needs) : Tone → Tone → Prop where
  | zero (p : Noun) : ToneRel lib N (Tone.zero p) (Tone.zero p)
  | one (p : Noun) : ToneRel lib N (Tone.one p) (Tone.one p)
  | two {ti tm : Trace} : Forall2 (FrameRel lib N) ti tm → ToneRel lib N (Tone.two ti) (Tone.two tm)

theorem FrameRel.mono {lib : Lib} {N N' : Needs} (hN : N ≤ N') {fi fm : Frame}
    (h : FrameRel lib N fi fm) : FrameRel lib N' fi fm := by
  cases h with
  | same ht => exact FrameRel.same ht
  | meaf hv hf hfol hn hs hm => exact FrameRel.meaf hv hf hfol (hN _ _ _ hn) hs hm
  | meac hm => exact FrameRel.meac hm
  | mear hm => exact FrameRel.mear hm

theorem ToneRel.mono {lib : Lib} {N N' : Needs} (hN : N ≤ N') {ti tm : Tone}
    (h : ToneRel lib N ti tm) : ToneRel lib N' ti tm := by
  cases h with
  | zero p => exact ToneRel.zero p
  | one p => exact ToneRel.one p
  | two hl => exact ToneRel.two (hl.imp fun _ _ => FrameRel.mono hN)

theorem ToneRel.zero_right {lib : Lib} {N : Needs} {ti : Tone} {p : Noun}
    (h : ToneRel lib N ti (Tone.zero p)) : ti = Tone.zero p := by
  cases h; rfl

/-! ## Oracles -/

section
variable {σ : Type}

/-- The answers of `O` from states where `Inv` holds lead to states where it
holds, and the needs only grow. -/
structure OracleSteps (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) : Prop where
  call : ∀ st b m vals t gul ton st', Inv st → O.call st b m vals t gul = some (ton, st') →
    Inv st' ∧ ν st ≤ ν st'
  nok : ∀ st u f gul ton st', Inv st → O.nok st u f gul = some (ton, st') →
    Inv st' ∧ ν st ≤ ν st'

/-- **The shapes of `O` behind a call are those of the table `P`**: behind a call by arguments that `O`
answered from a state where `Inv` holds, the state it left has `P`'s shape for the bell, where `P` has one.
This is all that `+eval-blob` reads of `rets.cache`: the entry of the callee, in the state after the call.

Nothing is asked at other states and other bells, and neither inclusion of the two tables holds: the table a
function is compiled against has shapes for bells that are compiled later or never (the compiler's state has no
entry for them yet), and the state gets entries for bells that the table of an earlier poke does not have. -/
def OracleRets (Inv : σ → Prop) (O : Oracle σ) (P : RetsOf) : Prop :=
  ∀ st b vals t gul ton st', Inv st → O.call st b false vals t gul = some (ton, st') →
    ∀ ret, P b = some ret → O.rets st' b = some ret

theorem OracleRets.weaken {Inv Inv' : σ → Prop} {O : Oracle σ} {P P' : RetsOf} (h : OracleRets Inv O P)
    (hI : ∀ x, Inv' x → Inv x) (hP : P' ≤ P) : OracleRets Inv' O P' :=
  fun st b vals t gul ton st' hst hc ret hr => h st b vals t gul ton st' (hI _ hst) hc ret (hP b ret hr)

/-- What the code reads behind a call of `a` that has an entry in `P`: the shape of `P`. -/
theorem OracleRets.gut {Inv : σ → Prop} {O : Oracle σ} {P : RetsOf} (h : OracleRets Inv O P) {st st' : σ}
    {b : Bell} {vals : List Noun} {t : Trace} {gul : Noun} {ton : Tone} (hst : Inv st)
    (hc : O.call st b false vals t gul = some (ton, st')) {ret : Rets} (hr : P b = some ret) :
    (O.rets st' b).getD Rets.one = P.gut b := by
  simp [RetsOf.gut, hr, h st b vals t gul ton st' hst hc ret hr]

/-- **`O` answers, as `+mink` does, the calls by subject `k` fuel ahead**: every call of n-ary code (`m = false`) that `+mink` runs with less than
`n` fuel, and every call by subject (`m = true`) and every indirect call that it runs with less than
`n + k`, from states where `Inv` holds.  A call of `b` stands for a run of `b`'s formula on a subject
that fits `b` and whose split the argument values are; the trace passed stands for the trace of
`+mink`.  The bound of a call is `n + m.toNat * k`: at `k = 0` it is `n` by `rfl` (`OracleFwd`).

**The bare disjunct of `nok`**: an indirect call of a formula under `%bare` is answered
below `n + 1` at every slack.  Such a call is handed to `+mink` by `+eval-top` whatever the fuel,
and a bell whose formula is under `%bare` at its root has the code `%nok x b.fol` (`fol-loop`, Hoon 2942 to
2761), which asks the oracle at the fuel of the whole run: without the disjunct the forward contract of such a
bell by subject (slack `0`) is false.  At a slack `1 ≤ k` the disjunct adds nothing. -/
structure OracleFwdAt (lib : Lib) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n k : Nat) :
    Prop where
  call : ∀ st b m vals ti tm gul s j r, Inv st → j < n + m.toNat * k → Fits b.less s →
    argsFor (ν st) b m s = some vals → Forall2 (FrameRel lib (ν st)) ti tm →
    minkF lib gul j tm s b.fol = some r →
    ∃ ton st', O.call st b m vals ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r
  nok : ∀ st u f gul j r, Inv st → (j < n + k ∨ (isBare f = true ∧ j < n + 1)) →
    minkF lib gul j [] u f = some r →
    ∃ ton st', O.nok st u f gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

/-- `O` answers, as `+mink` does, every call and every indirect call that `+mink` runs with less
than `n` fuel, from states where `Inv` holds: `OracleFwdAt` at slack `0`. -/
abbrev OracleFwd (lib : Lib) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) : Prop :=
  OracleFwdAt lib Inv ν O n 0

/-- **Weakening an oracle's bounds**: fewer states, a smaller `n`, a smaller `n + k`. -/
theorem OracleFwdAt.weaken {lib : Lib} {Inv Inv' : σ → Prop} {ν : σ → Needs} {O : Oracle σ}
    {n k n' k' : Nat} (h : OracleFwdAt lib Inv ν O n k) (hI : ∀ x, Inv' x → Inv x)
    (hn : n' ≤ n) (hk : n' + k' ≤ n + k) : OracleFwdAt lib Inv' ν O n' k' where
  call := fun st b m vals ti tm gul s j r hst hj =>
    h.call st b m vals ti tm gul s j r (hI _ hst) (by
      cases m <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul,
        Nat.add_zero] at hj ⊢ <;> omega)
  nok := fun st u f gul j r hst hj => h.nok st u f gul j r (hI _ hst) (by
    rcases hj with hj | ⟨hb, hj⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hb, by omega⟩)

/-- What `O` answers, `+mink` returns, from states where `Inv` holds. -/
structure OracleBwd (lib : Lib) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) : Prop where
  call : ∀ st b m vals ti gul ton st', Inv st → O.call st b m vals ti gul = some (ton, st') →
    ∀ s tm, Fits b.less s → argsFor (ν st) b m s = some vals →
      Forall2 (FrameRel lib (ν st)) ti tm →
      ∃ r, Mink lib gul tm s b.fol r ∧ ToneRel lib (ν st') ton r
  nok : ∀ st u f gul ton st', Inv st → O.nok st u f gul = some (ton, st') →
    ∃ r, Mink lib gul [] u f r ∧ ToneRel lib (ν st') ton r

end

/-! ## The contract -/

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The forward half of the contract** of the code `c` on the subject `s` and the formula `f`,
entered with the argument values `args`, **the calls by subject `k` fuel ahead**.  `N` and `P` are what
the code was compiled against: the needs of its callees and the shapes they return their products in.

For every oracle that answers the n-ary calls below `n` and the calls by subject and the indirect
calls below `n + k` as `+mink` does (`OracleFwdAt`), whose states behind a call have the shapes of `P`
(`OracleRets`), and from every state where its invariant holds and the needs include `N`: if `+mink` returns `r` on `[s f]` with `n` fuel from the trace `tm`, then
the code, entered with a trace `ti` that stands for `tm`, returns a tone that stands for `r`.  The
slack is `0` for code by subject and every class (`ContractFwd`); it is `1` for n-ary code, whose
fall (`+coerce-soft`, a pessimized straight on a subject that fails a try) conses the subject back
and calls THE BELL ITSELF by subject with no Nock step in between. -/
def ContractFwdAt (lib : Lib) (N : Needs) (P : RetsOf) (k : Nat) (s f : Noun) (args : List Noun)
    (c : Straight Map) : Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) (gul : Noun)
    (ti tm : Trace) (r : Tone),
    (∀ st, Inv st → N ≤ ν st) → OracleRets Inv O P →
    OracleSteps Inv ν O → OracleFwdAt lib Inv ν O n k →
    minkF lib gul n tm s f = some r →
    ∀ st, Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    ∃ ton st', execEntry lib O st c args ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

/-- The forward half of the contract: `ContractFwdAt` at slack `0` (the oracle answers the calls
below `n`, `OracleFwd`). -/
abbrev ContractFwd (lib : Lib) (N : Needs) (P : RetsOf) (s f : Noun) (args : List Noun)
    (c : Straight Map) : Prop :=
  ContractFwdAt lib N P 0 s f args c

/-- The backward half: for every oracle whose answers `+mink` returns, what
the code returns, `+mink` returns. -/
def ContractBwd (lib : Lib) (N : Needs) (P : RetsOf) (s f : Noun) (args : List Noun)
    (c : Straight Map) : Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (gul : Noun) (ti tm : Trace),
    (∀ st, Inv st → N ≤ ν st) → OracleRets Inv O P →
    OracleSteps Inv ν O → OracleBwd lib Inv ν O →
    ∀ st ton st', Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    execEntry lib O st c args ti gul = some (ton, st') →
    ∃ r, Mink lib gul tm s f r ∧ ToneRel lib (ν st') ton r

/-- **The contract of the code `c` that the compiler returns for the bell `b`, at slack `k`** (one definition): both
halves, on every subject that fits the bell, with the subject whole as the argument of a function by subject, else
split by the code's need; the forward half with the calls by subject `k` fuel ahead.  `BellContractAt` (what `Sound` asks)
is the instance at `slackOf mono`. -/
def SlackContract (lib : Lib) (N : Needs) (P : RetsOf) (k : Nat) (b : Bell) (mono : Bool)
    (c : Straight Map) : Prop :=
  ∀ s, Fits b.less s → ∀ args, (if mono then some [s] else split c.need s) = some args →
    ContractFwdAt lib N P k s b.fol args c ∧ ContractBwd lib N P s b.fol args c

/-- The slack of a bell's code: one fuel for n-ary code (its fall calls the bell by subject), none
for code by subject. -/
def slackOf (mono : Bool) : Nat := if mono then 0 else 1

/-- **The bell contract with the fall**: `SlackContract` at `slackOf mono`.  What `Sound`
asks of the code the compiler answers `%dire` with. -/
abbrev BellContractAt (lib : Lib) (N : Needs) (P : RetsOf) (b : Bell) (mono : Bool)
    (c : Straight Map) : Prop :=
  SlackContract lib N P (slackOf mono) b mono c

variable {σ : Type}

/-- The needs that the compiler in the state `st` answers `%dire` with. -/
def needOf (poke : σ → Ovum → Option (Prod Map × σ)) (st : σ) : Needs := fun b m =>
  match poke st (Ovum.dire b m) with
  | some (Prod.ir _ c _, _) => some c.need
  | _ => none

omit [HoonMap Map] in
theorem needOf_some {poke : σ → Ovum → Option (Prod Map × σ)} {st : σ} {b : Bell} {m : Bool}
    {nd : NeedOrd} (h : needOf poke st b m = some nd) :
    ∃ b' c new st', poke st (Ovum.dire b m) = some (Prod.ir b' c new, st') ∧ c.need = nd := by
  unfold needOf at h
  split at h
  · rename_i b' c new st' heq
    exact ⟨b', c, new, st', heq, Option.some.inj h⟩
  · simp at h

omit [HoonMap Map] in
theorem needOf_of_poke {poke : σ → Ovum → Option (Prod Map × σ)} {st st' : σ} {b b' : Bell}
    {m : Bool} {c : Straight Map} {new : Noun}
    (h : poke st (Ovum.dire b m) = some (Prod.ir b' c new, st')) :
    needOf poke st b m = some c.need := by
  simp [needOf, h]

/-- The compiler keeps the invariant `InvC`: a poke from a state where it
holds leads to one where it holds, and the needs it answers with only grow
(what is compiled holds), and so do the shapes.  There are two tables of shapes.  `rets` reads `rets.cache` of
a state: a `%dire` or `%full` poke keeps every entry (`direR`, `fullR`), and a `%dire` by arguments that
answered leaves an entry for its bell (`direK`).  `tab` is the table that code is compiled against: the shape of
every bell that has code in the state, also of one that `rets.cache` has no entry for yet.  It only grows over
a `%dire` and a `%full` poke (`direT`, `fullT`), and an entry of `rets.cache` is the entry of `tab` (`agr`). -/
structure PokeSteps (poke : σ → Ovum → Option (Prod Map × σ)) (rets tab : σ → RetsOf) (InvC : σ → Prop) :
    Prop where
  dire : ∀ st b m p st', InvC st → poke st (Ovum.dire b m) = some (p, st') →
    InvC st' ∧ needOf poke st ≤ needOf poke st'
  full : ∀ st s f p st', InvC st → poke st (Ovum.full s f) = some (p, st') →
    InvC st' ∧ needOf poke st ≤ needOf poke st'
  direR : ∀ st b m p st', InvC st → poke st (Ovum.dire b m) = some (p, st') →
    RetsOf.le (rets st) (rets st')
  fullR : ∀ st s f p st', InvC st → poke st (Ovum.full s f) = some (p, st') →
    RetsOf.le (rets st) (rets st')
  direT : ∀ st b m p st', InvC st → poke st (Ovum.dire b m) = some (p, st') →
    RetsOf.le (tab st) (tab st')
  fullT : ∀ st s f p st', InvC st → poke st (Ovum.full s f) = some (p, st') →
    RetsOf.le (tab st) (tab st')
  agr : ∀ st, InvC st → ∀ b x y, rets st b = some x → tab st b = some y → x = y
  direK : ∀ st b p st', InvC st → poke st (Ovum.dire b false) = some (p, st') → ∃ x, rets st' b = some x

/-- **The contract.**  From a state where `InvC` holds, the compiler answers
`%dire` with code that satisfies the contract of its bell against the needs
and the table of shapes `tab` of the state it leaves, and `%full s f` with code of one argument, the whole
subject, that satisfies the contract on `s` and `f`.  The `%dire` contract is
`BellContractAt`: n-ary code may call its bell by subject at the
fuel of the whole run (the fall of `+coerce-soft`). -/
structure Sound (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets tab : σ → RetsOf)
    (InvC : σ → Prop) : Prop extends PokeSteps poke rets tab InvC where
  dire_code : ∀ st b m p st', InvC st → poke st (Ovum.dire b m) = some (p, st') →
    ∃ b' c new, p = Prod.ir b' c new ∧ BellContractAt lib (needOf poke st') (tab st') b m c
  full_code : ∀ st s f p st', InvC st → poke st (Ovum.full s f) = some (p, st') →
    ∃ b c new, p = Prod.ir b c new ∧ c.nargs = 1 ∧ c.need = NeedOrd.this ∧
      ContractFwd lib (needOf poke st') (tab st') s f [s] c ∧
      ContractBwd lib (needOf poke st') (tab st') s f [s] c

/-- `%full` returns on every subject and every formula that is a cell, from
states where `InvC` holds: the model's `Halts`. -/
def FullAnswers (poke : σ → Ovum → Option (Prod Map × σ)) (InvC : σ → Prop) : Prop :=
  ∀ st s f₁ f₂, InvC st → ∃ r, poke st (Ovum.full s (C f₁ f₂)) = some r

end

end SkaModel
end Formalization
