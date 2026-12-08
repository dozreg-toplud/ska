import lemmas.Ska.Statements
import lemmas.Glue.SoftContractPess

/-!
# The contract framework with a call by subject at the same fuel (track S5; a DESIGN, beside the top)

Track S4 (`Glue/SoftContractPess.lean`) found that `softPess` is false as formalized wherever a
pessimized straight with tries meets a subject that fails a try: the fall of `+coerce-soft` calls
THE BELL ITSELF BY SUBJECT, with no Nock step before, while `ContractFwd` at fuel `n` grants an
oracle that answers only the calls `+mink` answers with less than `n` fuel.  This file states the
framework change that makes such code meet its contract, BESIDE `Ska/Contract.lean` (which is not
edited), and proves that the interpreter still answers what `+mink` computes under it.

* `OracleFwdAt lib Inv ν O nN nS`: `OracleFwd` with TWO fuels, `nN` for the calls of n-ary code
  (`m = false`), `nS` for the calls by subject (`m = true`) and the indirect calls.  `OracleFwd` at
  `n` is the instance `nN = nS = n` (`oracleFwdAt_iff`).
* `ContractFwdAt lib N k s f args c`: `ContractFwd` whose oracle answers the calls by subject with
  `k` more fuel: below `n + k`.  `ContractFwd` is the instance `k = 0` (`contractFwdAt_zero_iff`);
  every `ContractFwd` gives `ContractFwdAt` at every `k` (`ContractFwd.toAt`).
* `BellContractAt lib N b m c`: `BellContract` with `ContractFwdAt` at `k = 1` for n-ary code
  (`m = false`) and `k = 0` (the old contract, `bellContractAt_true_iff`) for code by subject.
* `SoundAt`: `Sound` with `BellContractAt` in `dire_code` (`full_code` is code by subject: as
  before).  `Sound.toAt`: every `Sound` is one.
* **`interp_fwd_at`**: under `SoundAt` and `FullAnswers`, the interpreter's oracle with `L` levels
  meets `OracleFwdAt` at `L / 2` and `(L + 1) / 2`: TWO LEVELS PER FUEL, a call by subject one half
  level ahead of the n-ary calls.  The step needs that code by subject (`m = true`, `%full`) asks
  nothing at the same fuel (`k = 0`): the whole-subject code of a bell is its body, compiled whole,
  and calls nothing before a Nock step.  **`interp_fwd_of_at`**: `OracleFwd` at `k` of the
  interpreter with `2 * k` levels, the form `interp_fwd` gives at `k` levels.
* `meek_of_soundAt`: `meek` from `SoundAt` (the level `2 * (n + 1)` for `n` fuel); the rest of
  `Ska/Statements.lean` goes the same way (see the report of track S5, section 7).
* **`bellContractAt_fall`**: the code of S4's witness (a straight whose atom-side fall conses the
  subject back and calls its bell by subject, on the bell of `[0 6]` that knows nothing; S4's
  `not_bellContract_fall` shows that it fails `BellContract`) MEETS `BellContractAt`, given that the
  needs know the bell's code by subject (`N b true ≠ none`: the code calls it).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

section
variable {σ : Type}

/-- **`OracleFwd` with two fuels**: `O` answers, as `+mink` does, every call of n-ary code that
`+mink` runs with less than `nN` fuel, and every call by subject and every indirect call that it
runs with less than `nS` fuel, from states where `Inv` holds. -/
structure OracleFwdAt (lib : Lib) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (nN nS : Nat) :
    Prop where
  call : ∀ st b m vals ti tm gul s j r, Inv st → j < (if m then nS else nN) → Fits b.less s →
    argsFor (ν st) b m s = some vals → Forall2 (FrameRel lib (ν st)) ti tm →
    minkF lib gul j tm s b.fol = some r →
    ∃ ton st', O.call st b m vals ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r
  nok : ∀ st u f gul j r, Inv st → j < nS → minkF lib gul j [] u f = some r →
    ∃ ton st', O.nok st u f gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

theorem OracleFwdAt.weaken {lib : Lib} {Inv Inv' : σ → Prop} {ν : σ → Needs} {O : Oracle σ}
    {nN nS nN' nS' : Nat} (h : OracleFwdAt lib Inv ν O nN nS) (hI : ∀ x, Inv' x → Inv x)
    (hN : nN' ≤ nN) (hS : nS' ≤ nS) : OracleFwdAt lib Inv' ν O nN' nS' where
  call := fun st b m vals ti tm gul s j r hst hj =>
    h.call st b m vals ti tm gul s j r (hI _ hst) (by cases m <;> simp at hj ⊢ <;> omega)
  nok := fun st u f gul j r hst hj => h.nok st u f gul j r (hI _ hst) (by omega)

/-- **`OracleFwd` at `n` is `OracleFwdAt` at `n` and `n`.** -/
theorem oracleFwdAt_iff {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n : Nat} :
    OracleFwdAt lib Inv ν O n n ↔ OracleFwd lib Inv ν O n :=
  ⟨fun h => ⟨fun st b m vals ti tm gul s j r hst hj => h.call st b m vals ti tm gul s j r hst
      (by cases m <;> simpa using hj), h.nok⟩,
   fun h => ⟨fun st b m vals ti tm gul s j r hst hj => h.call st b m vals ti tm gul s j r hst
      (by cases m <;> simpa using hj), h.nok⟩⟩

/-- `OracleFwdAt` at `nN` and `nS ≥ nN` gives `OracleFwd` at `nN`. -/
theorem OracleFwdAt.toFwd {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {nN nS : Nat}
    (h : OracleFwdAt lib Inv ν O nN nS) (hle : nN ≤ nS) : OracleFwd lib Inv ν O nN :=
  oracleFwdAt_iff.1 (h.weaken (fun _ hx => hx) (Nat.le_refl _) hle)

end

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The forward contract, the calls by subject `k` fuel ahead**: as `ContractFwd`, under every
oracle that answers the n-ary calls below `n` and the calls by subject and indirect calls below
`n + k`.  At `k = 1` the code may call by subject on a subject that `+mink` runs with `n` fuel:
the fall of `+coerce-soft`, the bell itself on the same subject. -/
def ContractFwdAt (lib : Lib) (N : Needs) (k : Nat) (s f : Noun) (args : List Noun) (c : Straight Map) :
    Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) (gul : Noun)
    (ti tm : Trace) (r : Tone),
    (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → OracleFwdAt lib Inv ν O n (n + k) →
    minkF lib gul n tm s f = some r →
    ∀ st, Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    ∃ ton st', execEntry lib O st c args ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

/-- **Every `ContractFwd` is a `ContractFwdAt`, at every `k`**: an oracle that answers more is
still one that answers the calls below `n`. -/
theorem ContractFwd.toAt {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight Map}
    (h : ContractFwd lib N s f args c) (k : Nat) : ContractFwdAt lib N k s f args c :=
  fun σ Inv ν O n gul ti tm r hN hS hF => h σ Inv ν O n gul ti tm r hN hS (hF.toFwd (Nat.le_add_right _ _))

/-- **`ContractFwd` is `ContractFwdAt` at `0`.** -/
theorem contractFwdAt_zero_iff {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight Map} :
    ContractFwdAt lib N 0 s f args c ↔ ContractFwd lib N s f args c :=
  ⟨fun h σ Inv ν O n gul ti tm r hN hS hF => h σ Inv ν O n gul ti tm r hN hS (oracleFwdAt_iff.2 hF),
   fun h => ContractFwd.toAt h 0⟩

/-- The slack of a bell's code: one fuel for n-ary code (its fall calls the bell by subject), none
for code by subject. -/
def slackOf (mono : Bool) : Nat := if mono then 0 else 1

/-- **The bell contract with the fall**: `BellContract` with `ContractFwdAt` at `slackOf mono`. -/
def BellContractAt (lib : Lib) (N : Needs) (b : Bell) (mono : Bool) (c : Straight Map) : Prop :=
  ∀ s, Fits b.less s → ∀ args, (if mono then some [s] else split c.need s) = some args →
    ContractFwdAt lib N (slackOf mono) s b.fol args c ∧ ContractBwd lib N s b.fol args c

/-- **Every `BellContract` is a `BellContractAt`.** -/
theorem BellContract.toAt {lib : Lib} {N : Needs} {b : Bell} {mono : Bool} {c : Straight Map}
    (h : BellContract lib N b mono c) : BellContractAt lib N b mono c :=
  fun s hs args ha => ⟨ContractFwd.toAt (h s hs args ha).1 _, (h s hs args ha).2⟩

/-- **Code by subject: `BellContractAt` is `BellContract`.** -/
theorem bellContractAt_true_iff {lib : Lib} {N : Needs} {b : Bell} {c : Straight Map} :
    BellContractAt lib N b true c ↔ BellContract lib N b true c :=
  ⟨fun h s hs args ha => ⟨contractFwdAt_zero_iff.1 (h s hs args ha).1, (h s hs args ha).2⟩,
   BellContract.toAt⟩

variable {σ : Type}

/-- **`Sound` with the fall**: `dire_code` asks `BellContractAt`; `full_code` (code by subject of
one argument) as before. -/
structure SoundAt (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (InvC : σ → Prop) :
    Prop extends PokeSteps poke InvC where
  dire_code : ∀ st b m p st', InvC st → poke st (Ovum.dire b m) = some (p, st') →
    ∃ b' c new, p = Prod.ir b' c new ∧ BellContractAt lib (needOf poke st') b m c
  full_code : ∀ st s f p st', InvC st → poke st (Ovum.full s f) = some (p, st') →
    ∃ b c new, p = Prod.ir b c new ∧ c.nargs = 1 ∧ c.need = NeedOrd.this ∧
      ContractFwd lib (needOf poke st') s f [s] c ∧ ContractBwd lib (needOf poke st') s f [s] c

/-- **Every `Sound` is a `SoundAt`**: the change only weakens what the top asks. -/
theorem Sound.toAt {lib : Lib} {poke : σ → Ovum → Option (Prod Map × σ)} {InvC : σ → Prop}
    (h : Sound lib poke InvC) : SoundAt lib poke InvC where
  toPokeSteps := h.toPokeSteps
  dire_code := fun st b m p st' hI hp => by
    obtain ⟨b', c, new, he, hc⟩ := h.dire_code st b m p st' hI hp
    exact ⟨b', c, new, he, BellContract.toAt hc⟩
  full_code := h.full_code

/-- **The interpreter answers what `+mink` computes, two levels per fuel.**  With `L` levels of
calls, it answers the n-ary calls that `+mink` runs with less than `L / 2` fuel, and the calls by
subject and the indirect calls that it runs with less than `(L + 1) / 2`.  A call by subject at
`j` runs code by subject, which asks the oracle at `j` and `j`; an n-ary call at `j` runs n-ary code,
which asks it at `j` and `j + 1` (its fall): both are met one level down. -/
theorem interp_fwd_at (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {InvC : σ → Prop}
    (hS : SoundAt lib poke InvC) (hF : FullAnswers poke InvC) :
    ∀ L, OracleFwdAt lib InvC (needOf poke) (interp lib poke L) (L / 2) ((L + 1) / 2) := by
  intro L
  induction L with
  | zero => exact ⟨fun _ _ m _ _ _ _ _ _ _ _ hj => by cases m <;> simp at hj,
                   fun _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ L ih =>
    have hsteps := interp_steps lib hS.toPokeSteps L
    constructor
    · intro st b m vals ti tm gul s j r hI hj hfit hargs htr hmink
      obtain ⟨nd, hnd, hvals⟩ := argsFor_some hargs
      obtain ⟨b', c, new, st1, hp, hneed⟩ := needOf_some hnd
      obtain ⟨b'', c', new', hpeq, hbc⟩ := hS.dire_code _ _ _ _ _ hI hp
      cases hpeq
      obtain ⟨hI1, hle1⟩ := hS.dire _ _ _ _ _ hI hp
      rw [← hneed] at hvals
      obtain ⟨hfwd, -⟩ := hbc s hfit vals hvals
      have hF' : OracleFwdAt lib (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x) (needOf poke)
          (interp lib poke L) j (j + slackOf m) :=
        ih.weaken (fun _ hx => hx.1) (by cases m <;> simp [slackOf] at hj ⊢ <;> omega)
          (by cases m <;> simp [slackOf] at hj ⊢ <;> omega)
      obtain ⟨ton, st', hrun, hrel⟩ :=
        hfwd σ (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x) (needOf poke)
          (interp lib poke L) j gul ti tm r (fun _ hx => hx.2) (hsteps.from _) hF' hmink st1
          ⟨hI1, Needs.le_refl _⟩ (htr.imp fun _ _ => FrameRel.mono hle1)
      refine ⟨ton, st', ?_, hrel⟩
      simp only [interp, callBody, hp, Option.bind_some]
      exact hrun
    · intro st u f gul j r hI hj hmink
      cases f with
      | atom a =>
        rw [minkF_atom lib gul j [] u a hmink]
        exact ⟨Tone.two [], st, rfl, ToneRel.two Forall2.nil⟩
      | cell f₁ f₂ =>
        cases hb : isBare (C f₁ f₂) with
        | true =>
          have hm := minkF_le lib gul (show j ≤ L by omega) _ _ _ _ hmink
          refine ⟨r, st, ?_, toneRel_mink_self lib _ hmink⟩
          simp [interp, topBody, hb, hm]
        | false =>
        obtain ⟨⟨p, st1⟩, hp⟩ := hF st u f₁ f₂ hI
        obtain ⟨b, c, new, hpeq, hn, hneed, hfwd, -⟩ := hS.full_code _ _ _ _ _ hI hp
        cases hpeq
        obtain ⟨hI1, -⟩ := hS.full _ _ _ _ _ hI hp
        obtain ⟨ton, st', hrun, hrel⟩ :=
          hfwd σ (fun x => InvC x ∧ needOf poke st1 ≤ needOf poke x) (needOf poke)
            (interp lib poke L) j gul [] [] r (fun _ hx => hx.2) (hsteps.from _)
            ((ih.weaken (fun _ hx => hx.1) (show j ≤ L / 2 by omega) (show j ≤ (L + 1) / 2 by omega)).toFwd
              (Nat.le_refl _))
            hmink st1 ⟨hI1, Needs.le_refl _⟩ Forall2.nil
        refine ⟨ton, st', ?_, hrel⟩
        simp only [interp]
        rw [topBody_cell hb hp hn hneed]
        exact hrun

/-- **`OracleFwd` at `k` of the interpreter with `2 * k` levels**: what `interp_fwd` gives at `k`
levels under `Sound`, under `SoundAt` at twice the levels. -/
theorem interp_fwd_of_at (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {InvC : σ → Prop}
    (hS : SoundAt lib poke InvC) (hF : FullAnswers poke InvC) (k : Nat) :
    OracleFwd lib InvC (needOf poke) (interp lib poke (2 * k)) k := by
  have h := interp_fwd_at lib hS hF (2 * k)
  have e1 : 2 * k / 2 = k := by omega
  have e2 : (2 * k + 1) / 2 = k := by omega
  rw [e1, e2] at h
  exact oracleFwdAt_iff.1 h

/-- **`meek` from `SoundAt`**: the level is `2 * (n + 1)` for `n` fuel of `+mink`; `EvalTop` asks
for some level. -/
theorem meek_of_soundAt (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {InvC : σ → Prop}
    (hS : SoundAt lib poke InvC) (hF : FullAnswers poke InvC) {st : σ} {s f p gul : Noun}
    (hI : InvC st) (h : Eval s f p) :
    ∃ st', EvalTop lib poke st s f gul (Tone.zero p) st' := by
  obtain ⟨n, hn⟩ := mink_of_evalH lib gul (Eval.toEvalH h)
  obtain ⟨ton, st', hrun, hrel⟩ :=
    (interp_fwd_of_at lib hS hF (n + 1)).nok st s f gul n _ hI (Nat.lt_succ_self _) (hn [])
  rw [hrel.zero_right] at hrun
  exact ⟨st', 2 * (n + 1), hrun⟩

end

/-! ## S4's witness meets the new contract -/

section
variable {Map : Type → Type} [HoonMap Map]

/-- **A run that is its bell's call by subject meets the new forward contract at slack `1`**: the
positive mirror of S4's `not_contractFwd_of_selfCall`.  If the run of `c` on `args` is, under every
oracle, the oracle's answer to `b` by subject on `[s']`, where `s'` fits `b` and `+mink` computes on
`[s' b.fol]` what it computes on `[s b.fol]` with the same fuel, and the needs know `b` by subject,
then `ContractFwdAt` at `1` holds: the oracle answers the call at the fuel of the whole.  At the fall
of `+coerce-soft`, `s'` is `+soft-cons` of the registers: `s` where the pessimized need reads it,
the bell's knowledge elsewhere. -/
theorem contractFwdAt_of_selfCall {lib : Lib} {N : Needs} {c : Straight Map} {s s' : Noun}
    {args : List Noun} {b : Bell} {nd : NeedOrd}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = O.call st b true [s'] t gul)
    (hfit : Fits b.less s') (hN : N b true = some nd)
    (hmk : ∀ gul n tm r, minkF lib gul n tm s b.fol = some r → minkF lib gul n tm s' b.fol = some r) :
    ContractFwdAt lib N 1 s b.fol args c := by
  intro σ Inv ν O n gul ti tm r hNi _ hF hm st hI htr
  rw [hrun]
  exact hF.call st b true [s'] ti tm gul s' n r hI (by simp) hfit
    (by simp [argsFor, hNi st hI b true nd hN]) htr (hmk gul n tm r hm)

/-- **The backward half at such a run**: what the oracle answers, `+mink` returns on `[s' b.fol]`,
hence on `[s b.fol]` when it returns there what it returns on `[s' b.fol]`. -/
theorem contractBwd_of_selfCall {lib : Lib} {N : Needs} {c : Straight Map} {s s' : Noun}
    {args : List Noun} {b : Bell} {nd : NeedOrd}
    (hrun : ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = O.call st b true [s'] t gul)
    (hfit : Fits b.less s') (hN : N b true = some nd)
    (hmk : ∀ gul tm r, Mink lib gul tm s' b.fol r → Mink lib gul tm s b.fol r) :
    ContractBwd lib N s b.fol args c := by
  intro σ Inv ν O gul ti tm hNi _ hB st ton st' hI htr he
  rw [hrun] at he
  obtain ⟨r, hr, hrel⟩ := hB.call st b true [s'] ti gul ton st' hI he s' tm hfit
    (by simp [argsFor, hNi st hI b true nd hN]) htr
  exact ⟨r, hmk gul tm r hr, hrel⟩

/-- **The run of the cell side** of S4's pessimized finish of `[0 6]` (`pesS`): block `0` finds a
cell in register `0` and goes to `4`, which takes it apart (`hed 0 6`, `tal 0 5`); `3` and `1` move
the head to the end.  Entered with `[[p q]]`, the code returns `p`. -/
theorem execEntry_cellSide {lib : Lib} {σ : Type} (O : Oracle σ) (st : σ) {c : Straight Map}
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h4 : HoonMap.get c.blocks 4 = some ⟨[], [Pole.hed 0 6, Pole.tal 0 5], Termin.hop ⟨[], 3⟩⟩)
    (h3 : HoonMap.get c.blocks 3 = some ⟨[], [Pole.mov 6 2], Termin.hop ⟨[], 1⟩⟩)
    (h1 : HoonMap.get c.blocks 1 = some ⟨[], [Pole.mov 2 1], Termin.don 1⟩)
    (p q : Noun) (t : Trace) (gul : Noun) :
    execEntry lib O st c [C p q] t gul = some (Tone.zero p, st) := by
  simp only [execEntry, h0, Option.bind_some]
  repeat (rw [execBlob]; simp [read, regsOf, regsFrom, HoonMap.get_put, execPole, localPole, store, move,
    h1, h3, h4])

theorem axisPath_six : axisPath 6 = some [true, false] := by decide

theorem minkF_slot6_cell {lib : Lib} {gul : Noun} (n : Nat) (t : Trace) (x p q : Noun) :
    minkF lib gul (n + 1) t (C x (C p q)) (C (A 0) (A 6)) = some (Tone.zero p) := by
  simp [minkF, minkStep, slot?, axisPath_six, slotAtPath]

theorem minkF_slot6_atom {lib : Lib} {gul : Noun} (n : Nat) (t : Trace) (x : Noun) (a : Nat) :
    minkF lib gul (n + 1) t (C x (A a)) (C (A 0) (A 6)) = some (Tone.two t) := by
  simp [minkF, minkStep, slot?, axisPath_six, slotAtPath]

/-- **S4's witness MEETS `BellContractAt`** (it fails `BellContract`: `not_bellContract_fall`).  A
straight with S4's fall (block `2`: the constant head `0`, the subject consed back, `b` called by
subject) and the cell side of `execEntry_cellSide`, at the need `[~ this]`, of a bell that knows
nothing and whose formula is `[0 6]`: on `[x y]` with `y` a cell the code returns the head of `y`;
with `y` an atom it is the oracle's answer to `b` by subject on `[0 y]`, which `+mink` crashes with
fuel `1`, as it crashes `[x y]`; the oracle of `ContractFwdAt` at slack `1` answers it at every fuel
`n ≥ 1` (the needs know `b` by subject: `N b true = some nd`). -/
theorem bellContractAt_fall {lib : Lib} {N : Needs} {c : Straight Map} {b : Bell} {d : Noun} {nd : NeedOrd}
    (hl : b.less = Sock.mk Cape.no d) (hf : b.fol = C (A 0) (A 6))
    (hn : c.need = NeedOrd.pair NeedOrd.none NeedOrd.this)
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h1 : HoonMap.get c.blocks 1 = some ⟨[], [Pole.mov 2 1], Termin.don 1⟩)
    (h2 : HoonMap.get c.blocks 2 = some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp b 4⟩)
    (h3 : HoonMap.get c.blocks 3 = some ⟨[], [Pole.mov 6 2], Termin.hop ⟨[], 1⟩⟩)
    (h4 : HoonMap.get c.blocks 4 = some ⟨[], [Pole.hed 0 6, Pole.tal 0 5], Termin.hop ⟨[], 3⟩⟩)
    (hN : N b true = some nd) :
    BellContractAt lib N b false c := by
  intro s _ args ha
  simp only [Bool.false_eq_true, if_false, hn] at ha
  cases s with
  | atom _ => simp [SkaModel.split] at ha
  | cell x y =>
  simp only [SkaModel.split, Option.bind_some, List.nil_append, Option.some.injEq] at ha
  subst ha
  have hfit0 : ∀ a : Nat, Fits b.less (C (A 0) (A a)) := fun _ => by rw [hl]; trivial
  have hargs0 : ∀ (M : Needs) (a : Nat), N ≤ M → argsFor M b true (C (A 0) (A a)) = some [C (A 0) (A a)] :=
    fun M a hle => by simp [argsFor, hle b true nd hN]
  refine ⟨?_, ?_⟩
  · intro σ Inv ν O n gul ti tm r hNi _ hF hm st hI htr
    cases n with
    | zero => simp [minkF] at hm
    | succ n =>
    rw [hf] at hm
    cases y with
    | cell p q =>
      rw [minkF_slot6_cell] at hm
      cases hm
      exact ⟨Tone.zero p, st, execEntry_cellSide O st h0 h4 h3 h1 p q ti gul, ToneRel.zero p⟩
    | atom a =>
      rw [minkF_slot6_atom] at hm
      cases hm
      have hm' : minkF lib gul (n + 1) tm (C (A 0) (A a)) b.fol = some (Tone.two tm) := by
        rw [hf]; exact minkF_slot6_atom n tm _ a
      obtain ⟨ton, st', he, hrel⟩ := hF.call st b true [C (A 0) (A a)] ti tm gul (C (A 0) (A a)) (n + 1)
        (Tone.two tm) hI (by simp [slackOf]) (hfit0 a) (hargs0 _ a (hNi st hI)) htr hm'
      exact ⟨ton, st', by rw [execEntry_fall O st h0 h2 a ti gul]; exact he, hrel⟩
  · intro σ Inv ν O gul ti tm hNi _ hB st ton st' hI htr he
    rw [hf]
    cases y with
    | cell p q =>
      rw [execEntry_cellSide O st h0 h4 h3 h1 p q ti gul] at he
      cases he
      exact ⟨Tone.zero p, ⟨1, minkF_slot6_cell 0 tm x p q⟩, ToneRel.zero p⟩
    | atom a =>
      rw [execEntry_fall O st h0 h2 a ti gul] at he
      obtain ⟨r, ⟨k, hk⟩, hrel⟩ := hB.call st b true [C (A 0) (A a)] ti gul ton st' hI he (C (A 0) (A a)) tm
        (hfit0 a) (hargs0 _ a (hNi st hI)) htr
      rw [hf] at hk
      have hr : r = Tone.two tm := minkF_det lib gul hk (minkF_slot6_atom 0 tm _ a)
      subst hr
      exact ⟨Tone.two tm, ⟨1, minkF_slot6_atom 0 tm x a⟩, hrel⟩

end

#check @OracleFwdAt
#check @OracleFwdAt.weaken
#check @oracleFwdAt_iff
#check @OracleFwdAt.toFwd
#check @ContractFwdAt
#check @ContractFwd.toAt
#check @contractFwdAt_zero_iff
#check @slackOf
#check @BellContractAt
#check @BellContract.toAt
#check @bellContractAt_true_iff
#check @SoundAt
#check @Sound.toAt
#check @interp_fwd_at
#check @interp_fwd_of_at
#check @meek_of_soundAt
#check @execEntry_cellSide
#check @contractFwdAt_of_selfCall
#check @contractBwd_of_selfCall
#print axioms contractFwdAt_of_selfCall
#print axioms contractBwd_of_selfCall
#check @bellContractAt_fall
#print axioms interp_fwd_at
#print axioms interp_fwd_of_at
#print axioms meek_of_soundAt
#print axioms bellContractAt_fall
#print axioms Sound.toAt

end Glue
end SkaModel
end Formalization
