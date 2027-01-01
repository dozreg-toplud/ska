import proofs.Total.OptCarry.OptLinkTotalAlias

/-!
# `EntryOK` of raw code from four static facts

`Opt.Keeps` assumes `EntryOK` of every entry (`ReadsOK`, `ArgsOK`, `LocalOK`).  Here it follows, for every oracle,
scry gate, state and trace, from facts of the blocks, none of them about executions:

* `DefFirst`: on every path of blocks from `0`, a register with a definition is read only after one;
* `TotOpt.ReadsIn n`: a register that a reachable block reads is defined in the map or is below `n`;
* a cell guard: a `%hed s` / `%tal s` runs only where `s` holds a cell (`EntryPath.lean`, `EntryPathD.lean`);
* a POISON CERTIFICATE `PoisAnn bl W`: `+sect` passes `~` to join parameters that the code after reads only under a
  re-test of a branch's flag, so `W` has the facts of the `%brn` / `%brz` edges of a path and the registers that may
  hold `~`, and no real read is of such a register.

The proof is one invariant of the configurations of a path from the entry: the path's blocks are a `BPath`, the
registers hold no poison but where the certificate allows it, and every register below `n`, or defined by an earlier
block of the path, by a parameter or by an op already run of the current block, is in the file.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path
open TotOpt

section
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] {σ : Type}

/-! ## The two new static facts -/

/-- The register a `%hed` or `%tal` takes apart. -/
def splitReg : Pole → Option Nat
  | Pole.hed s _ => some s
  | Pole.tal s _ => some s
  | _ => Option.none

/-! ## Small facts -/

theorem bpath_reach {bl : Map Blob} : ∀ {l : List Nat}, BPath bl l → ∀ {o p}, l = o :: p → Reach bl o := by
  intro l h
  induction h with
  | start => intro o p e; cases e; exact Reach.zero
  | step _ hb hj ih => intro o p e; cases e; exact Reach.jump (ih rfl) hb hj

theorem taken_mem {regs : Map (Option Noun)} {f : Termin} {j : Jmp} (h : taken regs f = some j) :
    j ∈ getJmps f := by
  cases f with
  | lti n r z o =>
    simp only [taken, Option.map_eq_some_iff] at h; obtain ⟨v, _, rfl⟩ := h
    have key : ∀ c : Bool, (if c = true then z else o) ∈ [z, o] := fun c => by cases c <;> simp
    exact key _
  | clq r z o =>
    simp only [taken, Option.map_eq_some_iff] at h; obtain ⟨v, _, rfl⟩ := h; split <;> simp [getJmps]
  | eqq l r z o =>
    simp only [taken, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; split <;> simp [getJmps]
  | brn r z o =>
    simp only [taken, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    split at h
    · cases h; simp [getJmps]
    · split at h
      · cases h; simp [getJmps]
      · cases h
  | brz r z o =>
    simp only [taken, Option.map_eq_some_iff] at h; obtain ⟨v, _, rfl⟩ := h; split <;> simp [getJmps]
  | hop t => simp only [taken, Option.some.injEq] at h; subst h; simp [getJmps]
  | jmp => simp [taken] at h
  | jmf => simp [taken] at h
  | jsp => simp [taken] at h
  | jsf => simp [taken] at h
  | don => simp [taken] at h
  | bom => simp [taken] at h
  | dox => simp [taken] at h

/-- No register holds poison. -/
def Pure (regs : Map (Option Noun)) : Prop := ∀ r, HoonMap.get regs r ≠ some Option.none

/-- The register is in the file. -/
def Present (regs : Map (Option Noun)) (r : Nat) : Prop := (HoonMap.get regs r).isSome

theorem read_of_present {regs : Map (Option Noun)} {r : Nat} (hp : HoonMap.get regs r ≠ some Option.none)
    (h : Present regs r) :
    ∃ v, read r regs = some v := by
  unfold Present at h; unfold read
  cases e : HoonMap.get regs r with
  | none => rw [e] at h; cases h
  | some u => cases u with
    | none => exact absurd e hp
    | some v => exact ⟨v, rfl⟩

theorem present_put {regs : Map (Option Noun)} {r d : Nat} {u : Option Noun} (h : Present regs r) :
    Present (HoonMap.put regs d u) r := by
  unfold Present at *; rw [HoonMap.get_put]; split <;> simp_all

/-- The registers of the entry: argument `i` in the register `k + i`. -/
theorem get_regsFrom : ∀ (vs : List Noun) (k : Nat) (m : Map (Option Noun)) (x : Nat),
    HoonMap.get (regsFrom k vs m) x =
      if k ≤ x ∧ x < k + vs.length then vs[x - k]?.map some else HoonMap.get m x
  | [], k, m, x => by simp only [regsFrom, List.length_nil, Nat.add_zero]; rw [ite_eq_right (by omega)]
  | v :: vs, k, m, x => by
    simp only [regsFrom, get_regsFrom vs (k + 1), HoonMap.get_put, List.length_cons]
    by_cases e : x = k
    · subst e; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; rfl
    · by_cases h1 : k + 1 ≤ x ∧ x < k + 1 + vs.length
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
        have : x - k = (x - (k + 1)) + 1 := by omega
        rw [this]; simp
      · rw [ite_eq_right h1, ite_eq_right e, ite_eq_right (by omega)]

theorem pure_regsOf (vals : List Noun) : Pure (regsOf (Map := Map) vals) := by
  intro r
  unfold regsOf
  rw [get_regsFrom]
  split
  · cases vals[r - 0]? <;> simp
  · rw [HoonMap.get_empty]; simp

theorem present_regsOf {vals : List Noun} {r : Nat} (h : r < vals.length) : Present (regsOf (Map := Map) vals) r := by
  unfold Present regsOf
  rw [get_regsFrom, ite_eq_left (by omega)]
  simp [List.getElem?_eq_getElem h]

/-! ## One op -/

/-- **An op that steps changes only the register it writes**, to a value or,
for a `%mov`, to what its source holds. -/
theorem execPole_zero {lib : Lib} {O : Oracle σ} {gul : Noun} {st st' : σ} {p : Pole}
    {regs R : Map (Option Noun)} {t t' : Trace} {n : Noun}
    (h : execPole lib O gul st p regs t = some (Tone.zero n, R, t', st')) :
    (∀ r, aliasDst p ≠ some r → HoonMap.get R r = HoonMap.get regs r) ∧
    (∀ d, aliasDst p = some d →
      (∃ v, HoonMap.get R d = some (some v)) ∨
        ∃ s, p = Pole.mov s d ∧ HoonMap.get R d = HoonMap.get regs s ∧ (HoonMap.get regs s).isSome) := by
  have hst : ∀ d v, (∀ r, some d ≠ some r → HoonMap.get (store d v regs) r = HoonMap.get regs r) ∧
      (∃ w, HoonMap.get (store d v regs) d = some (some w)) := fun d v =>
    ⟨fun r hr => by simp only [store, HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by rw [e]))],
     ⟨v, by simp [store, HoonMap.get_put]⟩⟩
  cases p with
  | imm a d =>
    simp only [execPole, localPole, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -, -⟩ := h
    exact ⟨(hst d a).1, fun d' e => by cases e; exact Or.inl (hst d a).2⟩
  | mov s d =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _, _⟩, ⟨R0, hm, hR⟩, he⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hR he
    obtain ⟨rfl, rfl, rfl⟩ := hR
    obtain ⟨-, rfl, -, -⟩ := he
    unfold move at hm
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨fun r hr => ?_, fun d' e => ?_⟩
    · simp only [HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by simp [aliasDst, e]))]
    · cases e; exact Or.inr ⟨s, rfl, by simp [HoonMap.get_put, hu], by simp [hu]⟩
  | inc s d =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, ⟨v, _, hv⟩, he⟩ := h
    cases v with
    | cell => simp at hv; obtain ⟨rfl, -⟩ := hv; simp at he
    | atom a =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hv he
      obtain ⟨-, rfl, -⟩ := hv; obtain ⟨-, rfl, -, -⟩ := he
      exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
  | con a b d =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, ⟨_, _, _, _, hv⟩, he⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hv he
    obtain ⟨-, rfl, -⟩ := hv; obtain ⟨-, rfl, -, -⟩ := he
    exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
  | hed s d =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, ⟨v, _, hv⟩, he⟩ := h
    cases v with
    | atom => simp at hv
    | cell x y =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hv he
      obtain ⟨-, rfl, -⟩ := hv; obtain ⟨-, rfl, -, -⟩ := he
      exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
  | tal s d =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, ⟨v, _, hv⟩, he⟩ := h
    cases v with
    | atom => simp at hv
    | cell x y =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hv he
      obtain ⟨-, rfl, -⟩ := hv; obtain ⟨-, rfl, -, -⟩ := he
      exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
  | spy e q d =>
    simp only [execPole, localPole, Option.map_eq_some_iff] at h
    obtain ⟨⟨ton, R0, t0⟩, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, -⟩ := he
    split at hl
    · simp at hl
    · simp only [Option.bind_eq_some_iff] at hl
      obtain ⟨_, _, _, _, _, _, dr, _, hl⟩ := hl
      cases dr with
      | block => simp at hl
      | hunk => simp at hl
      | val v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨-, rfl, -⟩ := hl
        exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
  | nok u f d =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, ⟨ton, st0⟩, _, h⟩ := h
    cases ton with
    | zero q =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -, -⟩ := h
      exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
    | one => simp at h
    | two => simp at h
  | cal a v d | caf a v d _ | cam a v d _ =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, st0⟩, _, h⟩ := h
    cases ton with
    | zero q =>
      simp only [afterCall, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -, -⟩ := h
      exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
    | one => simp [afterCall] at h
    | two => simp [afterCall] at h
  | csl a s d | csf a s d _ | csm a s d _ =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, st0⟩, _, h⟩ := h
    cases ton with
    | zero q =>
      simp only [afterCall, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -, -⟩ := h
      exact ⟨(hst d _).1, fun d' e => by cases e; exact Or.inl (hst d _).2⟩
    | one => simp [afterCall] at h
    | two => simp [afterCall] at h
  | rtl _ d => simp [execPole, localPole] at h
  | cel q | lob q | equ q _ | hsp _ _ | hse _ _ | hdp _ q _ | hde _ q _ | hmp _ _ _ | htp _ _ _ | hcp _ _ | hte =>
    refine ⟨fun r _ => ?_, fun d e => by simp [aliasDst] at e⟩
    simp only [execPole, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, R0, _⟩, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -, -⟩ := he
    simp only [localPole] at hl
    repeat' (first | (rw [Option.bind_eq_some_iff] at hl; obtain ⟨_, _, hl⟩ := hl) | split at hl)
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at hl; rw [← hl.2.1])
      | simp at hl

theorem execPole_cel {lib : Lib} {O : Oracle σ} {gul : Noun} {st st' : σ} {s : Nat}
    {regs R : Map (Option Noun)} {t t' : Trace} {n : Noun}
    (h : execPole lib O gul st (Pole.cel s) regs t = some (Tone.zero n, R, t', st')) :
    ∃ x y, read s regs = some (C x y) := by
  simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _, _⟩, ⟨v, hv, hl⟩, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -, -⟩ := he
  cases v with
  | atom => simp at hl
  | cell x y => exact ⟨x, y, hv⟩

/-! ## An op with the `%rtl` ops that `+eval-blob` takes with it -/

/-- What an op does to the registers: it changes only the register it writes, to a value or, for a `%mov`, to what
its source holds; the register of a `%cel` holds a cell. -/
structure OpWrites (p : Pole) (regs R : Map (Option Noun)) : Prop where
  keep : ∀ r, aliasDst p ≠ some r → HoonMap.get R r = HoonMap.get regs r
  dst : ∀ d, aliasDst p = some d → (∃ v, HoonMap.get R d = some (some v)) ∨
    ∃ s, p = Pole.mov s d ∧ HoonMap.get R d = HoonMap.get regs s ∧ (HoonMap.get regs s).isSome
  cel : ∀ s, p = Pole.cel s → ∃ x y, read s regs = some (C x y)

theorem opWrites_pole {lib : Lib} {O : Oracle σ} {gul : Noun} {st st' : σ} {p : Pole}
    {regs R : Map (Option Noun)} {t t' : Trace} {n : Noun}
    (h : execPole lib O gul st p regs t = some (Tone.zero n, R, t', st')) : OpWrites p regs R :=
  ⟨(execPole_zero h).1, (execPole_zero h).2, fun s e => by subst e; exact execPole_cel h⟩

/-- **An op with the `%rtl` ops that `+eval-blob` takes with it is a row of single ops**: a statement about
configurations that every op keeps, seen on the registers alone (`OpWrites`), holds behind them.  A call whose
product is taken apart counts as one op that writes the first part. -/
theorem opWrites_ind (I : Cfg σ Map → Prop)
    (hI : ∀ (x : Cfg σ Map) (p : Pole) (rest : List Pole) (R : Map (Option Noun)) (t : Trace) (st : σ),
      x.params = [] → x.b.par = [] → x.b.body = p :: rest → OpWrites p x.regs R → I x →
      I { x with b := { x.b with body := rest }, regs := R, t := t, st := st })
    {lib : Lib} {O : Oracle σ} {gul : Noun} {x : Cfg σ Map} {p : Pole} {rest rest' : List Pole}
    {R R' : Map (Option Noun)} {t' : Trace} {st' : σ} {n : Noun} (hp : x.params = []) (hq : x.b.par = [])
    (hb : x.b.body = p :: rest) (h : execPole lib O gul x.st p x.regs x.t = some (Tone.zero n, R, t', st'))
    (hy : takeParts (O.rets st') p R rest = some (R', rest')) (hx : I x) :
    I { x with b := { x.b with body := rest' }, regs := R', t := t', st := st' } := by
  have hw := opWrites_pole h
  -- the loop over the `%rtl` ops
  have loop : ∀ (parts : List Noun) (bod : List Pole) (Q Q' : Map (Option Noun)) (K : List Pole),
      rtlLoop parts Q bod = some (Q', K) →
      I { x with b := { x.b with body := bod }, regs := Q, t := t', st := st' } →
      I { x with b := { x.b with body := K }, regs := Q', t := t', st := st' } := by
    intro parts bod
    induction bod with
    | nil =>
      intro Q Q' K e hi
      simp only [rtlLoop_nil, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hi
    | cons q bod ih =>
      intro Q Q' K e hi
      by_cases hr : q.isRtl = true
      · cases q <;> simp [Pole.isRtl] at hr
        rename_i i d
        simp only [rtlLoop_rtl, Option.bind_eq_some_iff] at e
        obtain ⟨v, -, e⟩ := e
        refine ih _ _ _ e (hI { x with b := { x.b with body := Pole.rtl i d :: bod }, regs := Q, t := t', st := st' }
          (Pole.rtl i d) bod (store d v Q) t' st' hp hq rfl ⟨fun r hr => ?_, fun d' hd => ?_, fun s e => by cases e⟩ hi)
        · simp only [store, HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by rw [e]; rfl))]
        · cases hd; exact Or.inl ⟨v, by simp [store, HoonMap.get_put]⟩
      · rw [rtlLoop_stop parts Q (by simpa [rtlHead] using hr)] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact hi
  have same : some (R, rest) = some (R', rest') →
      I { x with b := { x.b with body := rest' }, regs := R', t := t', st := st' } := by
    intro e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hI x p rest R t' st' hp hq hb hw hx
  rw [takeParts_eq] at hy
  cases hpo : p.partsOf with
  | none => rw [hpo] at hy; exact same hy
  | some a =>
    rw [hpo] at hy
    simp only at hy
    generalize (O.rets st' a.1).getD Rets.one = sap at hy
    cases sap with
    | one => exact same hy
    | pair ra rb =>
      simp only [takeCall, Option.bind_eq_some_iff] at hy
      obtain ⟨w, -, parts, -, v, -, hy⟩ := hy
      have hd : aliasDst p = some a.2 := by
        cases p <;> simp only [Pole.partsOf, Option.some.injEq, reduceCtorEq] at hpo
        all_goals (subst hpo; rfl)
      refine loop parts rest _ _ _ hy (hI x p rest (store a.2 v R) t' st' hp hq hb ⟨fun r hr => ?_, fun d' hd' => ?_,
        hw.cel⟩ hx)
      · simp only [store, HoonMap.get_put]
        rw [ite_eq_right (fun e => hr (by rw [hd, e]))]
        exact hw.keep r hr
      · rw [hd] at hd'; cases hd'
        exact Or.inl ⟨v, by simp [store, HoonMap.get_put]⟩

theorem mem_erase_last {k d : Nat} {l : List Nat} (h : k ∈ l) : k ∈ (l ++ [d]).erase d := by
  by_cases e : k = d
  · subst e; rw [List.erase_append_left _ h]; simp
  · exact (List.mem_erase_of_ne e).mpr (List.mem_append_left _ h)

/-- A real read is a read of `aliasReads`. -/
theorem poleReads_sub {gul : Noun} {p : Pole} {k : Nat} (hk : k ∈ poleReads gul p) : k ∈ aliasReads p := by
  cases p with
  | inc s d => exact mem_erase_last (l := [s]) hk
  | con a b d => exact mem_erase_last (l := [a, b]) hk
  | hed s d => exact mem_erase_last (l := [s]) hk
  | tal s d => exact mem_erase_last (l := [s]) hk
  | cel q => exact hk
  | lob q => exact hk
  | equ a b => exact hk
  | htp n q f => exact hk
  | hmp a v f => exact hk
  | spy e q d =>
    simp only [poleReads] at hk
    split at hk
    · simp at hk
    · exact mem_erase_last (l := [e, q]) hk
  | nok u f d => exact mem_erase_last (l := [u, f]) hk
  | cal a v d => show k ∈ (d :: v).erase d; rw [List.erase_cons_head]; exact hk
  | caf a v d _ => show k ∈ (d :: v).erase d; rw [List.erase_cons_head]; exact hk
  | cam a v d _ => show k ∈ (d :: v).erase d; rw [List.erase_cons_head]; exact hk
  | csl a s d => exact mem_erase_last (l := [s]) hk
  | csf a s d _ => exact mem_erase_last (l := [s]) hk
  | csm a s d _ => exact mem_erase_last (l := [s]) hk
  | imm => simp [poleReads] at hk
  | mov => simp [poleReads] at hk
  | hsp => simp [poleReads] at hk
  | hse => simp [poleReads] at hk
  | hdp n q f => exact hk
  | hde n q f => exact hk
  | hcp => simp [poleReads] at hk
  | hte => simp [poleReads] at hk
  | rtl => simp [poleReads] at hk

theorem finReads_sub {f : Termin} {k : Nat} (hk : k ∈ finReads f) : k ∈ finRegs f := by
  cases f <;> simp only [finReads, finRegs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.mem_append] at hk ⊢
  all_goals first
    | exact Or.inl hk
    | exact hk
    | (rcases hk with h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h))

theorem jmpArgs_sub {f : Termin} {j : Jmp} {k : Nat} (hj : j ∈ getJmps f) (hk : some k ∈ j.args) :
    k ∈ finRegs f := by
  have hr : k ∈ jmpRegs j := by unfold jmpRegs; exact List.mem_filterMap.mpr ⟨some k, hk, rfl⟩
  cases f <;> simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj <;>
    simp only [finRegs, List.mem_cons, List.mem_append]
  all_goals first
    | (rcases hj with rfl | rfl
       · exact Or.inr (Or.inl hr)
       · exact Or.inr (Or.inr hr))
    | (rcases hj with rfl | rfl
       · exact Or.inr (Or.inr (Or.inl hr))
       · exact Or.inr (Or.inr (Or.inr hr)))
    | (subst hj; exact hr)

theorem evalPassLoop_ok : ∀ (args : List (Option Nat)) (par : List Nat) (regs R : Map (Option Noun)),
    evalPassLoop args par regs = some R → (∀ r, Present regs r → Present R r) ∧ ∀ q ∈ par, Present R q
  | [], par, regs, R, h => by
    simp only [evalPassLoop] at h
    split at h
    · rename_i e; cases h; subst e; exact ⟨fun _ x => x, by simp⟩
    · cases h
  | _ :: _, [], _, _, h => by simp [evalPassLoop] at h
  | a :: args, q :: par, regs, R, h => by
    simp only [evalPassLoop] at h
    obtain ⟨R1, hm, h⟩ := Option.bind_eq_some_iff.mp h
    have h1 : (∀ r, Present regs r → Present R1 r) ∧ Present R1 q := by
      cases a with
      | none =>
        cases hm
        exact ⟨fun r hr => present_put hr, by unfold Present poison; simp [HoonMap.get_put]⟩
      | some r =>
        unfold move at hm
        obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact ⟨fun r hr => present_put hr, by unfold Present; simp [HoonMap.get_put]⟩
    obtain ⟨a2, a3⟩ := evalPassLoop_ok args par _ R h
    refine ⟨fun r' hr => a2 r' (h1.1 r' hr), fun q' hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact a2 _ h1.2
    · exact a3 q' hq

/-- `+eval-pass` writes only the parameters. -/
theorem evalPassLoop_keep : ∀ (args : List (Option Nat)) (par : List Nat) (regs R : Map (Option Noun)),
    evalPassLoop args par regs = some R → ∀ k, k ∉ par → HoonMap.get R k = HoonMap.get regs k
  | [], par, regs, R, h, k, hk => by
    simp only [evalPassLoop] at h
    split at h
    · cases h; rfl
    · cases h
  | _ :: _, [], _, _, h, _, _ => by simp [evalPassLoop] at h
  | a :: args, q :: par, regs, R, h, k, hk => by
    simp only [evalPassLoop] at h
    have hkq : k ≠ q := fun e => hk (by rw [e]; exact List.mem_cons_self ..)
    have hk' : k ∉ par := fun m => hk (List.mem_cons_of_mem _ m)
    cases a with
    | none =>
      simp only [Option.bind_some] at h
      rw [evalPassLoop_keep args par _ R h k hk']
      simp only [poison, HoonMap.get_put]; rw [ite_eq_right (fun e => hkq (by rw [e]))]
    | some r =>
      obtain ⟨R1, hm, h⟩ := Option.bind_eq_some_iff.mp h
      rw [evalPassLoop_keep args par R1 R h k hk']
      unfold move at hm
      obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      simp only [HoonMap.get_put]; rw [ite_eq_right (fun e => hkq (by rw [e]))]

/-! ## `~` allowed: the facts of a path and the registers that may hold `~`

`+sect` passes `~` to a parameter of the join for a proxy only the other branch made, and a block after the join may read that parameter
under a re-test of the branch's flag: the read is unreachable at run time, but on a block path.
So the guard of the entry is a CERTIFICATE `W o F P` of the states at block entries: the facts
`F` the branches of a path told (a register holds `0` or not) and the registers `P` that may hold
`~`, closed under every edge the facts allow, with no real read of a register of `P`. -/

/-- No op of the first `i` of the body writes `s`. -/
def NoWriteBefore (body : List Pole) (i s : Nat) : Prop :=
  ∀ l, l < i → ∀ q, body[l]? = some q → aliasDst q ≠ some s

/-- What a path learned at its branches: `some true`, the register holds `0`; `some false`, a value
other than `0`. -/
abbrev BrFacts := Nat → Option Bool

/-- The facts hold of the registers. -/
def BrFactsOK (F : BrFacts) (regs : Map (Option Noun)) : Prop :=
  ∀ r b, F r = some b → ∃ v, read r regs = some v ∧ (v = A 0 ↔ b = true)

open Classical in
/-- The facts left after the first `i` ops of `body`: a write forgets its register's fact. -/
noncomputable def factAt (body : List Pole) (i : Nat) (F : BrFacts) : BrFacts := fun r =>
  if NoWriteBefore body i r then F r else Option.none

theorem factAt_zero (body : List Pole) (F : BrFacts) (r : Nat) : factAt body 0 F r = F r := by
  unfold factAt; rw [ite_eq_left (show NoWriteBefore body 0 r from fun l hl => absurd hl (Nat.not_lt_zero _))]

theorem factAt_some {body : List Pole} {i : Nat} {F : BrFacts} {r : Nat} {v : Bool} (h : factAt body i F r = some v) :
    NoWriteBefore body i r ∧ F r = some v := by
  unfold factAt at h; split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- The source of a `%mov`. -/
def movSrc : Pole → Option Nat
  | Pole.mov s _ => some s
  | _ => Option.none

/-- The registers that may hold `~` after the first `i` ops of `body`, from `P` at the entry: a
`%mov` copies `~`, any other write clears it. -/
def poisAt (body : List Pole) (P : Nat → Prop) : Nat → Nat → Prop
  | 0, r => P r
  | i + 1, r => match body[i]? with
    | some q => if aliasDst q = some r then ∃ s, movSrc q = some s ∧ poisAt body P i s else poisAt body P i r
    | Option.none => poisAt body P i r

/-- The edges of an end, each with what taking it tells of the test register. -/
def edgeOuts : Termin → List (Jmp × Option (Nat × Bool))
  | Termin.brn s z o => [(z, some (s, true)), (o, some (s, false))]
  | Termin.brz s z o => [(z, some (s, true)), (o, some (s, false))]
  | f => (getJmps f).map fun j => (j, Option.none)

theorem edgeOuts_mem {f : Termin} {j : Jmp} {bo : Option (Nat × Bool)} (h : (j, bo) ∈ edgeOuts f) :
    j ∈ getJmps f := by
  have key : ∀ l : List Jmp, (j, bo) ∈ l.map (fun j => (j, (Option.none : Option (Nat × Bool)))) → j ∈ l :=
    fun l h => by obtain ⟨a, ha, e⟩ := List.mem_map.mp h; cases e; exact ha
  cases f with
  | brn s z o =>
    simp only [edgeOuts, getJmps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  | brz s z o =>
    simp only [edgeOuts, getJmps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  | _ => exact key (getJmps _) h

/-- What taking an edge tells of the registers. -/
def EdgeFact (regs : Map (Option Noun)) : Option (Nat × Bool) → Prop
  | Option.none => True
  | some (s, b) => ∃ v, read s regs = some v ∧ (v = A 0 ↔ b = true)

/-- The facts with what an edge tells. -/
def addFact (F : BrFacts) : Option (Nat × Bool) → BrFacts
  | Option.none => F
  | some (s, b) => fun r => if r = s then some b else F r

/-- The facts do not rule the edge out. -/
def Consistent (F : BrFacts) : Option (Nat × Bool) → Prop
  | Option.none => True
  | some (s, b) => F s ≠ some (!b)

theorem taken_edge {regs : Map (Option Noun)} {f : Termin} {j : Jmp} (h : taken regs f = some j) :
    ∃ bo, (j, bo) ∈ edgeOuts f ∧ EdgeFact regs bo := by
  cases f with
  | brn s z o =>
    simp only [taken, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    split at h
    · cases h; exact ⟨some (s, true), by simp [edgeOuts], v, hv, by simp_all⟩
    · split at h
      · cases h; exact ⟨some (s, false), by simp [edgeOuts], v, hv, by simp_all⟩
      · cases h
  | brz s z o =>
    simp only [taken, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    split at h
    · cases h; exact ⟨some (s, true), by simp [edgeOuts], v, hv, by simp_all⟩
    · cases h; exact ⟨some (s, false), by simp [edgeOuts], v, hv, by simp_all⟩
  | _ => exact ⟨Option.none, List.mem_map.mpr ⟨j, taken_mem h, rfl⟩, trivial⟩

theorem consistent_of {F : BrFacts} {regs : Map (Option Noun)} {bo : Option (Nat × Bool)} (hF : BrFactsOK F regs)
    (hE : EdgeFact regs bo) : Consistent F bo := by
  cases bo with
  | none => trivial
  | some sb =>
    obtain ⟨s, b⟩ := sb
    intro h
    obtain ⟨v, hv, hb⟩ := hF s _ h
    obtain ⟨v', hv', hb'⟩ := hE
    rw [hv] at hv'; cases hv'
    cases b <;> simp_all

theorem brFactsOK_add {F : BrFacts} {regs : Map (Option Noun)} {bo : Option (Nat × Bool)} (hF : BrFactsOK F regs)
    (hE : EdgeFact regs bo) : BrFactsOK (addFact F bo) regs := by
  cases bo with
  | none => exact hF
  | some sb =>
    obtain ⟨s, b⟩ := sb
    intro r b' h
    simp only [addFact] at h
    split at h
    · subst r; cases h; exact hE
    · exact hF r b' h

/-- The registers that may hold `~` after a pass of `args` into `par`, from those of `Q` before. -/
def PassPois (Q : Nat → Prop) (par : List Nat) (args : List (Option Nat)) (q : Nat) : Prop :=
  (q ∉ par ∧ Q q) ∨ ∃ a ∈ par.zip args, a.1 = q ∧ (a.2 = Option.none ∨ ∃ r, a.2 = some r ∧ Q r)

theorem passPois_mono {Q Q' : Nat → Prop} (hQ : ∀ r, Q r → Q' r) {par : List Nat} {args : List (Option Nat)} {q : Nat}
    (h : PassPois Q par args q) : PassPois Q' par args q := by
  rcases h with ⟨h1, h2⟩ | ⟨a, ha, e, h | ⟨r, hr, h⟩⟩
  · exact Or.inl ⟨h1, hQ q h2⟩
  · exact Or.inr ⟨a, ha, e, Or.inl h⟩
  · exact Or.inr ⟨a, ha, e, Or.inr ⟨r, hr, hQ r h⟩⟩

/-- **`+eval-pass` poisons only** the parameters that get `~` or a poisoned register. -/
theorem evalPassLoop_pois : ∀ (args : List (Option Nat)) (par : List Nat) (regs R : Map (Option Noun)),
    evalPassLoop args par regs = some R → (∀ r, some r ∈ args → r ∉ par) → ∀ q, HoonMap.get R q = some Option.none →
    PassPois (fun r => HoonMap.get regs r = some Option.none) par args q
  | [], par, regs, R, h, _, q, hq => by
    simp only [evalPassLoop] at h
    split at h
    · rename_i e; cases h; subst e; exact Or.inl ⟨List.not_mem_nil, hq⟩
    · cases h
  | _ :: _, [], _, _, h, _, _, _ => by simp [evalPassLoop] at h
  | a :: args, p :: par, regs, R, h, hA, q, hq => by
    simp only [evalPassLoop] at h
    obtain ⟨R1, hm, h⟩ := Option.bind_eq_some_iff.mp h
    have hA' : ∀ r, some r ∈ args → r ∉ par := fun r hr m => hA r (List.mem_cons_of_mem _ hr) (List.mem_cons_of_mem _ m)
    have hR1 : ∀ r, r ≠ p → HoonMap.get R1 r = HoonMap.get regs r := by
      intro r hr
      cases a with
      | none => cases hm; simp only [poison, HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by rw [e]))]
      | some r' =>
        unfold move at hm
        obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hm
        simp only [HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by rw [e]))]
    rcases evalPassLoop_pois args par R1 R h hA' q hq with ⟨hqn, hq1⟩ | ⟨a', ha', e, hor⟩
    · by_cases hqp : q = p
      · subst hqp
        refine Or.inr ⟨(q, a), by simp, rfl, ?_⟩
        cases a with
        | none => exact Or.inl rfl
        | some r' =>
          unfold move at hm
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hm
          rw [HoonMap.get_put, ite_eq_left rfl] at hq1
          exact Or.inr ⟨r', rfl, by show HoonMap.get regs r' = _; rw [hu, hq1]⟩
      · exact Or.inl ⟨fun m => (List.mem_cons.mp m).elim hqp hqn,
          by show HoonMap.get regs q = _; rw [← hR1 q hqp]; exact hq1⟩
    · refine Or.inr ⟨a', List.mem_cons_of_mem _ ha', e, ?_⟩
      rcases hor with h0 | ⟨r', hr', h1⟩
      · exact Or.inl h0
      · have hin : some r' ∈ args := by rw [← hr']; exact (List.of_mem_zip ha').2
        have hne : r' ≠ p := fun e => hA r' (List.mem_cons_of_mem _ hin) (by rw [e]; exact List.mem_cons_self ..)
        exact Or.inr ⟨r', hr', by show HoonMap.get regs r' = _; rw [← hR1 r' hne]; exact h1⟩

/-- A pass that succeeds is its loop, and moves no parameter (the check of `+eval-pass`). -/
theorem evalPass_loop {args : List (Option Nat)} {par : List Nat} {regs R : Map (Option Noun)}
    (h : evalPass args par regs = some R) : evalPassLoop args par regs = some R ∧ ∀ r, some r ∈ args → r ∉ par := by
  unfold evalPass at h
  split at h
  · rename_i hc
    refine ⟨h, fun r hr m => ?_⟩
    have := List.all_eq_true.mp hc _ hr
    simp only [Bool.not_eq_true'] at this
    simp [m] at this
  · cases h

theorem evalPass_pois {args : List (Option Nat)} {par : List Nat} {regs R : Map (Option Noun)}
    (h : evalPass args par regs = some R) (q : Nat) (hq : HoonMap.get R q = some Option.none) :
    PassPois (fun r => HoonMap.get regs r = some Option.none) par args q :=
  evalPassLoop_pois args par regs R (evalPass_loop h).1 (evalPass_loop h).2 q hq

theorem evalPass_keep {args : List (Option Nat)} {par : List Nat} {regs R : Map (Option Noun)}
    (h : evalPass args par regs = some R) {k : Nat} (hk : k ∉ par) : HoonMap.get R k = HoonMap.get regs k :=
  evalPassLoop_keep args par regs R (evalPass_loop h).1 k hk

/-- **A parameter gets what the argument of its last occurrence holds.** -/
theorem evalPassLoop_par : ∀ (args : List (Option Nat)) (par : List Nat) (regs R : Map (Option Noun)),
    evalPassLoop args par regs = some R → (∀ r, some r ∈ args → r ∉ par) → ∀ q, q ∈ par →
    ∃ a ∈ par.zip args, a.1 = q ∧ HoonMap.get R q = a.2.elim (some Option.none) (fun s => HoonMap.get regs s)
  | [], par, regs, R, h, _, q, hq => by
    simp only [evalPassLoop] at h
    split at h
    · rename_i e; subst e; cases hq
    · cases h
  | _ :: _, [], _, _, h, _, _, _ => by simp [evalPassLoop] at h
  | a :: args, p :: par, regs, R, h, hA, q, hq => by
    simp only [evalPassLoop] at h
    obtain ⟨R1, hm, hl⟩ := Option.bind_eq_some_iff.mp h
    have hA' : ∀ r, some r ∈ args → r ∉ par := fun r hr m => hA r (List.mem_cons_of_mem _ hr) (List.mem_cons_of_mem _ m)
    have hR1 : ∀ r, r ≠ p → HoonMap.get R1 r = HoonMap.get regs r := by
      intro r hr
      cases a with
      | none => cases hm; simp only [poison, HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by rw [e]))]
      | some r' =>
        unfold move at hm
        obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hm
        simp only [HoonMap.get_put]; rw [ite_eq_right (fun e => hr (by rw [e]))]
    by_cases hqt : q ∈ par
    · obtain ⟨⟨q', oa⟩, ha', e, hv⟩ := evalPassLoop_par args par R1 R hl hA' q hqt
      refine ⟨(q', oa), List.mem_cons_of_mem _ ha', e, ?_⟩
      rw [hv]
      cases oa with
      | none => rfl
      | some s =>
        have hin : some s ∈ args := (List.of_mem_zip ha').2
        have hne : s ≠ p := fun e => hA s (List.mem_cons_of_mem _ hin) (by rw [e]; exact List.mem_cons_self ..)
        exact hR1 s hne
    · have hqp : q = p := by
        rcases List.mem_cons.mp hq with h | h
        · exact h
        · exact absurd h hqt
      subst hqp
      refine ⟨(q, a), by simp, rfl, ?_⟩
      rw [evalPassLoop_keep args par R1 R hl q hqt]
      cases a with
      | none => cases hm; simp [poison, HoonMap.get_put]
      | some r' =>
        unfold move at hm
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hm
        simp [HoonMap.get_put, hu]

/-- A fact after a pass of `args` into `par`, from the facts `G` before: a register that is no
parameter keeps its fact, a parameter has it when every argument passed to it has it. -/
def PassFact (G : BrFacts) (par : List Nat) (args : List (Option Nat)) (r : Nat) (v : Bool) : Prop :=
  (r ∉ par ∧ G r = some v) ∨ (r ∈ par ∧ ∀ a ∈ par.zip args, a.1 = r → ∃ s, a.2 = some s ∧ G s = some v)

theorem evalPass_fact {args : List (Option Nat)} {par : List Nat} {regs R : Map (Option Noun)}
    (h : evalPass args par regs = some R) {G : BrFacts} (hG : BrFactsOK G regs) {r : Nat} {v : Bool}
    (hf : PassFact G par args r v) : ∃ w, read r R = some w ∧ (w = A 0 ↔ v = true) := by
  rcases hf with ⟨hnp, hg⟩ | ⟨hp, hall⟩
  · obtain ⟨w, hw, hiff⟩ := hG r v hg
    exact ⟨w, by unfold read; rw [evalPass_keep h hnp]; exact hw, hiff⟩
  · obtain ⟨⟨q', oa⟩, ha, e, hv⟩ := evalPassLoop_par args par regs R (evalPass_loop h).1 (evalPass_loop h).2 r hp
    obtain ⟨s, hs, hgs⟩ := hall _ ha e
    simp only at hs e; subst hs; subst e
    obtain ⟨w, hw, hiff⟩ := hG s v hgs
    exact ⟨w, by unfold read; rw [hv]; exact hw, hiff⟩

theorem evalPass_nil (regs : Map (Option Noun)) : evalPass [] [] regs = some regs := by
  simp [evalPass, evalPassLoop]

theorem poleReads_any {gul : Noun} {p : Pole} {k : Nat} (hk : k ∈ poleReads gul p) : k ∈ poleReads (A 1) p := by
  cases p <;> simp only [poleReads] at hk ⊢ <;> try exact hk
  split at hk
  · simp at hk
  · simpa using hk

/-- **The poison certificate**: `W o F P` (facts `F` and registers `P` that may hold `~` at the entry of block `o`)
covers the entry, keeps `~` off every real read, and is closed under every edge that the facts allow (the pass of the
edge's arguments into the target's parameters).  The blocks are a lookup `bl` (`HoonMap.get` of the code, or the raw
state renamed with no chase, `renView`, which `poisAnn_rename` carries to the finished code). -/
structure PoisAnn (bl : Nat → Option Blob) (W : Nat → BrFacts → (Nat → Prop) → Prop) : Prop where
  start : W 0 (fun _ => Option.none) (fun _ => False)
  body : ∀ o F P b i p r, W o F P → bl o = some b → b.body[i]? = some p → r ∈ poleReads (A 1) p →
    ¬ poisAt b.body P i r
  fin : ∀ o F P b r, W o F P → bl o = some b → r ∈ finReads b.fin → ¬ poisAt b.body P b.body.length r
  edge : ∀ o F P b j bo bt, W o F P → bl o = some b → (j, bo) ∈ edgeOuts b.fin →
    Consistent (factAt b.body b.body.length F) bo → bl j.there = some bt →
    ∃ F' P', W j.there F' P' ∧
      (∀ r v, F' r = some v → PassFact (addFact (factAt b.body b.body.length F) bo) bt.par j.args r v) ∧
      ∀ q, PassPois (poisAt b.body P b.body.length) bt.par j.args q → P' q

/-- The poison part of the invariant: a state `F P` of the certificate at the block covers the
registers after the pending pass and the first `i` ops. -/
def PoisInv (W : Nat → BrFacts → (Nat → Prop) → Prop) (b : Blob) (i : Nat) (y : Cfg σ Map) : Prop :=
  ∃ F P, W y.lab F P ∧ ∀ R, evalPass y.params y.b.par y.regs = some R →
    BrFactsOK (factAt b.body i F) R ∧ ∀ r, HoonMap.get R r = some Option.none → poisAt b.body P i r

/-! ## The invariant of a path from the entry -/

/-- Before the pass of a block: the arguments pending are in the file. -/
def Phase1 (b : Blob) (i : Nat) (y : Cfg σ Map) : Prop :=
  y.b.par = b.par ∧ i = 0 ∧ (∀ k, some k ∈ y.params → Present y.regs k)

/-- In the body of a block, at op `i`: its parameters and what its first `i`
ops wrote are in the file, and a register a `%cel` among them checked, with
no write since, holds a cell. -/
def Phase2 (b : Blob) (i : Nat) (y : Cfg σ Map) : Prop :=
  y.b.par = [] ∧ y.params = [] ∧ i ≤ b.body.length ∧ (∀ r ∈ b.par, Present y.regs r) ∧
  (∀ r ∈ (b.body.take i).filterMap aliasDst, Present y.regs r) ∧
  (∀ j s, j < i → b.body[j]? = some (Pole.cel s) →
    (∀ l, j < l → l < i → ∀ q, b.body[l]? = some q → aliasDst q ≠ some s) → ∃ x z, read s y.regs = some (C x z))

/-- **The invariant**: a configuration at op `i` of block `b`, reached
along the block path `p`, covered by a state of the certificate `W`
(`PoisInv`: no poison but where `W` allows it), and with every register
below `n` or defined by a block of `p` in the file. -/
def EInv (n : Nat) (bl : Map Blob) (W : Nat → BrFacts → (Nat → Prop) → Prop) (y : Cfg σ Map) : Prop :=
  ∃ p b i, BPath bl (y.lab :: p) ∧ HoonMap.get bl y.lab = some b ∧ y.b.fin = b.fin ∧ y.b.body = b.body.drop i ∧
    PoisInv W b i y ∧ (∀ r, (r < n ∨ ∃ o' ∈ p, ∃ b', HoonMap.get bl o' = some b' ∧ r ∈ blockDefs b') → Present y.regs r) ∧
    (Phase1 b i y ∨ Phase2 b i y)

theorem phase2_of {b : Blob} {i : Nat} {y : Cfg σ Map} (h : Phase1 b i y ∨ Phase2 b i y) (hp : y.params = [])
    (hq : y.b.par = []) : Phase2 b i y := by
  rcases h with ⟨e, rfl, -⟩ | h
  · rw [hq] at e
    exact ⟨hq, hp, Nat.zero_le _, by rw [← e]; simp, by simp, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · exact h

/-- **A read at op `i` (or at the end) is of a register in the file.** -/
theorem reads_present {n : Nat} {bl : Map Blob} (hD : DefFirst bl) (hR : TotOpt.ReadsIn n bl)
    {y : Cfg σ Map} {p : List Nat} {b : Blob} {i : Nat} (hB : BPath bl (y.lab :: p)) (hb : HoonMap.get bl y.lab = some b)
    (hpast : ∀ r, (r < n ∨ ∃ o' ∈ p, ∃ b', HoonMap.get bl o' = some b' ∧ r ∈ blockDefs b') → Present y.regs r)
    (h2 : Phase2 b i y) {r : Nat} (hr : ReadAt b i r) : Present y.regs r := by
  rcases hR y.lab b i r (bpath_reach hB rfl) hb hr with hd | hn
  · rcases hD y.lab p b hB hb i r hr hd with h | h | h
    · exact h2.2.2.2.1 r h
    · exact h2.2.2.2.2.1 r h
    · exact hpast r (Or.inr h)
  · exact hpast r (Or.inl hn)

theorem einv_entry {n : Nat} {bl : Map Blob} {W : Nat → BrFacts → (Nat → Prop) → Prop} (hW : PoisAnn (HoonMap.get bl) W)
    {b0 : Blob} (hb0 : HoonMap.get bl 0 = some b0) {vals : List Noun}
    (hn : n ≤ vals.length) (st : σ) (t : Trace) :
    EInv n bl W (⟨0, b0, [], regsOf vals, t, st⟩ : Cfg σ Map) := by
  refine ⟨[], b0, 0, BPath.start, hb0, rfl, by simp, ⟨_, _, hW.start, fun R hR => ?_⟩, fun r hr => ?_,
    Or.inl ⟨rfl, rfl, by simp⟩⟩
  · unfold evalPass at hR
    simp only [List.all_nil, ite_true, evalPassLoop] at hR
    split at hR
    · cases hR
      exact ⟨fun r v h => (by rw [factAt_zero] at h; cases h), fun r h => pure_regsOf vals r h⟩
    · cases hR
  · rcases hr with hr | ⟨_, h, _⟩
    · exact present_regsOf (by omega)
    · cases h

/-- **One op leaves the invariant**, seen on the registers alone (`OpWrites`). -/
theorem einv_op {n : Nat} {bl : Map Blob} {W : Nat → BrFacts → (Nat → Prop) → Prop} {x : Cfg σ Map} {p0 : Pole}
    {rest : List Pole} {R : Map (Option Noun)} {t : Trace} {st : σ} (hp0 : x.params = []) (hq : x.b.par = [])
    (hbo : x.b.body = p0 :: rest) (hw0 : OpWrites p0 x.regs R) (hx : EInv n bl W x) :
    EInv n bl W { x with b := { x.b with body := rest }, regs := R, t := t, st := st } := by
  obtain ⟨p, b, i, hB, hb, hfin, hbody, ⟨F, P, hWF, hpois⟩, hpast, hph⟩ := hx
  have h2 := phase2_of hph hp0 hq
  obtain ⟨-, -, hle, hpar, hdefs, hcel⟩ := h2
  obtain ⟨hf, hpo⟩ := hpois x.regs (by rw [hp0, hq]; exact evalPass_nil _)
  rw [hbody] at hbo
  have hget : b.body[i]? = some p0 := by rw [← List.head?_drop, hbo]; rfl
  have hrest : rest = b.body.drop (i + 1) := by
    rw [← List.drop_drop, hbo]; rfl
  have hlt : i < b.body.length := by
    rcases Nat.lt_or_ge i b.body.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hget; cases hget
  obtain ⟨hkeep, hdst⟩ := And.intro hw0.keep hw0.dst
  have hdp : ∀ d, aliasDst p0 = some d → Present R d := by
    intro d hd
    rcases hdst d hd with ⟨v, hv⟩ | ⟨s, -, hv, hs⟩
    · unfold Present; rw [hv]; rfl
    · unfold Present; rw [hv]; exact hs
  have mono : ∀ r, Present x.regs r → Present R r := by
    intro r hr
    by_cases e : aliasDst p0 = some r
    · exact hdp r e
    · unfold Present at *; rw [hkeep r e]; exact hr
  have hpois' : ∀ R', evalPass ([] : List (Option Nat)) [] R = some R' →
      BrFactsOK (factAt b.body (i + 1) F) R' ∧ ∀ r, HoonMap.get R' r = some Option.none → poisAt b.body P (i + 1) r := by
    intro R' hR'; rw [evalPass_nil] at hR'; cases hR'
    refine ⟨fun r v h => ?_, fun r h => ?_⟩
    · obtain ⟨hnw, hF⟩ := factAt_some h
      have hne : aliasDst p0 ≠ some r := hnw i (Nat.lt_succ_self i) p0 hget
      obtain ⟨w, hw, hiff⟩ := hf r v (by
        unfold factAt
        rw [ite_eq_left (show NoWriteBefore b.body i r from fun l hl q hq => hnw l (Nat.lt_succ_of_lt hl) q hq)]
        exact hF)
      exact ⟨w, by unfold read; rw [hkeep r hne]; exact hw, hiff⟩
    · simp only [poisAt, hget]
      split
      · rename_i e
        rcases hdst r e with ⟨v, hv⟩ | ⟨s, rfl, hv, -⟩
        · rw [hv] at h; cases h
        · exact ⟨s, rfl, hpo s (by rw [← hv]; exact h)⟩
      · rename_i e
        exact hpo r (by rw [← hkeep r e]; exact h)
  refine ⟨p, b, i + 1, hB, hb, hfin, hrest, ⟨F, P, hWF, by rw [hp0, hq]; exact hpois'⟩,
    fun r hr => mono r (hpast r hr), Or.inr ⟨hq, hp0, hlt,
    fun r hr => mono r (hpar r hr), fun r hr => ?_, fun j s hj hjc hw => ?_⟩⟩
  · rw [List.take_add_one, List.filterMap_append, hget] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact mono r (hdefs r hr)
    · simp only [Option.toList_some, List.filterMap_cons, List.filterMap_nil] at hr
      revert hr; cases e : aliasDst p0 with
      | none => simp
      | some d => simp only [List.mem_singleton]; rintro rfl; exact hdp _ e
  · have keep_s : read s R = read s x.regs := by
      have : aliasDst p0 ≠ some s := by
        rcases Nat.lt_or_ge j i with h | h
        · exact hw i h (Nat.lt_succ_self i) p0 hget
        · have : j = i := by omega
          subst this; rw [hget] at hjc; cases hjc; simp [aliasDst]
      unfold read; rw [hkeep s this]
    rw [keep_s]
    rcases Nat.lt_or_ge j i with h | h
    · exact hcel j s h hjc fun l hl1 hl2 q hq => hw l hl1 (Nat.lt_succ_of_lt hl2) q hq
    · have : j = i := by omega
      subst this; rw [hget] at hjc; cases hjc
      exact hw0.cel _ rfl

/-- **`EInv` is kept by every step.** -/
theorem einv_step {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun} {n : Nat}
    {W : Nat → BrFacts → (Nat → Prop) → Prop}
    (hD : DefFirst c.blocks) (hR : TotOpt.ReadsIn n c.blocks) (hW : PoisAnn (HoonMap.get c.blocks) W)
    {x y : Cfg σ Map} {e : List (Nat × Nat)} (hs : Step lib O c gul x e y) (hx : EInv n c.blocks W x) :
    EInv n c.blocks W y := by
  obtain ⟨p, b, i, hB, hb, hfin, hbody, ⟨F, P, hWF, hpois⟩, hpast, hph⟩ := hx
  cases hs with
  | @pass R hne hR' =>
    rcases hph with ⟨hpar, rfl, hargs⟩ | ⟨h1, h2, _⟩
    · obtain ⟨hf, hpo⟩ := hpois R hR'
      have hR0 := hR'
      unfold evalPass at hR'
      split at hR'
      · obtain ⟨a2, a3⟩ := evalPassLoop_ok _ _ _ _ hR'
        refine ⟨p, b, 0, hB, hb, hfin, hbody, ⟨F, P, hWF, fun R' hR'' => ?_⟩, fun r hr => a2 r (hpast r hr),
          Or.inr ⟨rfl, rfl, Nat.zero_le _, fun r hr => a3 r (by rw [hpar]; exact hr), by simp,
            fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
        rw [evalPass_nil] at hR''; cases hR''
        exact ⟨hf, hpo⟩
      · cases hR'
    · exact absurd (by simp [h1, h2] at hne) id
  | @op p0 rest n' R t' st' R' rest' hp0 hq hbo hpole hy =>
    exact opWrites_ind (EInv n c.blocks W) (fun x p0 rest R t st => einv_op) hp0 hq hbo hpole hy
      ⟨p, b, i, hB, hb, hfin, hbody, ⟨F, P, hWF, hpois⟩, hpast, hph⟩
  | @jump j b' hp0 hq hbo ht hb' =>
    have h2 := phase2_of hph hp0 hq
    obtain ⟨-, -, hle, hpar, hdefs, -⟩ := h2
    obtain ⟨hf, hpo⟩ := hpois x.regs (by rw [hp0, hq]; exact evalPass_nil _)
    rw [hbody] at hbo
    have hi : i = b.body.length := by
      have := List.drop_eq_nil_iff.mp hbo; omega
    subst hi
    have hj : j ∈ getJmps b.fin := by rw [← hfin]; exact taken_mem ht
    rw [hfin] at ht
    obtain ⟨bo, hmem, hE⟩ := taken_edge ht
    obtain ⟨F', P', hW', hF', hP'⟩ := hW.edge x.lab F P b j bo b' hWF hb hmem (consistent_of hf hE) hb'
    refine ⟨x.lab :: p, b', 0, BPath.step hB hb hj, hb', rfl, rfl, ⟨F', P', hW', fun R hR => ⟨fun r v h => ?_,
      fun q h => ?_⟩⟩, fun r hr => ?_, Or.inl ⟨rfl, rfl, fun k hk => ?_⟩⟩
    · rw [factAt_zero] at h
      exact evalPass_fact hR (brFactsOK_add hf hE) (hF' r v h)
    · exact hP' q (passPois_mono (fun r h => hpo r h) (evalPass_pois hR q h))
    · rcases hr with hr | ⟨o', ho', b2, hb2, hr⟩
      · exact hpast r (Or.inl hr)
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · rw [hb] at hb2; cases hb2
          unfold blockDefs at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hpar r hr
          · exact hdefs r (by rw [List.take_length]; exact hr)
        · exact hpast r (Or.inr ⟨o', ho', b2, hb2, hr⟩)
    · exact reads_present hD hR hB hb hpast (phase2_of hph hp0 hq) (Or.inr ⟨rfl, jmpArgs_sub hj hk⟩)

/-- At an action of a configuration, a register it reads (as `DefFirst` counts reads: `%mov` sources
and jump arguments too) is in the file. -/
theorem einv_present {n : Nat} {bl : Map Blob} {W : Nat → BrFacts → (Nat → Prop) → Prop}
    (hD : DefFirst bl) (hR : TotOpt.ReadsIn n bl) {y : Cfg σ Map} (hy : EInv n bl W y)
    (hp : y.params = []) (hq : y.b.par = []) {k : Nat}
    (hk : (∃ p rest, y.b.body = p :: rest ∧ k ∈ aliasReads p) ∨ (y.b.body = [] ∧ k ∈ finRegs y.b.fin)) :
    Present y.regs k := by
  obtain ⟨p, b, i, hB, hb, hfin, hbody, -, hpast, hph⟩ := hy
  have h2 := phase2_of hph hp hq
  refine reads_present hD hR hB hb hpast h2 ?_
  rcases hk with ⟨p0, rest, hbo, hk⟩ | ⟨hbo, hk⟩
  · left; rw [← hbody, hbo]; exact hk
  · right; rw [hbody] at hbo; rw [← hfin]
    exact ⟨by have := List.drop_eq_nil_iff.mp hbo; have := h2.2.2.1; omega, hk⟩

/-- **A real read reads a value**: in the file, and no poison by the certificate. -/
theorem einv_read {n : Nat} {bl : Map Blob} {W : Nat → BrFacts → (Nat → Prop) → Prop} {gul : Noun}
    (hD : DefFirst bl) (hR : TotOpt.ReadsIn n bl) (hW : PoisAnn (HoonMap.get bl) W) {y : Cfg σ Map} (hy : EInv n bl W y)
    (hp : y.params = []) (hq : y.b.par = []) {k : Nat}
    (hk : (∃ p rest, y.b.body = p :: rest ∧ k ∈ poleReads gul p) ∨ (y.b.body = [] ∧ k ∈ finReads y.b.fin)) :
    ∃ v, read k y.regs = some v := by
  have hpr := einv_present hD hR hy hp hq (by
    rcases hk with ⟨p, rest, hb, hk⟩ | ⟨hb, hk⟩
    · exact Or.inl ⟨p, rest, hb, poleReads_sub hk⟩
    · exact Or.inr ⟨hb, finReads_sub hk⟩)
  obtain ⟨p, b, i, hB, hb, hfin, hbody, ⟨F, P, hWF, hpois⟩, hpast, hph⟩ := hy
  have h2 := phase2_of hph hp hq
  obtain ⟨-, hpo⟩ := hpois y.regs (by rw [hp, hq]; exact evalPass_nil _)
  refine read_of_present (fun h => ?_) hpr
  have hP := hpo k h
  rcases hk with ⟨p0, rest, hbo, hk⟩ | ⟨hbo, hk⟩
  · have hget : b.body[i]? = some p0 := by rw [← List.head?_drop, ← hbody, hbo]; rfl
    exact hW.body y.lab F P b i p0 k hWF hb hget (poleReads_any hk) hP
  · rw [hbody] at hbo
    have hi : i = b.body.length := by have := List.drop_eq_nil_iff.mp hbo; have := h2.2.2.1; omega
    subst hi
    exact hW.fin y.lab F P b k hWF hb (by rw [← hfin]; exact hk) hP

/-! ## Where the facts of the blocks come from

The step from the certificates to `EntryOK` is `entryOK_ofK` (`EntryPathD.lean`).  The certificates themselves are
carried through the compiler model in `CelView.lean`, `StraightCarry.lean` and `GapStatic.lean`. -/

end

end Glue
end SkaModel
end Formalization
