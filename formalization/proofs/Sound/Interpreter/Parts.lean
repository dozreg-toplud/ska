import proofs.Model.Ska.Interp
import proofs.Model.Ska.RtlBehind

/-! # The parts of a product behind a call: the equations of `rtlLoop`, `takeCall`, `takeParts`

`+eval-blob` takes the product of a `%cal` or `%caf` apart and hands the parts to the `%rtl` ops right behind the
call (`proofs/Model/Ska/Interp.lean`).  Here: the three functions on each kind of op, on a body in two parts (the
second not beginning with a `%rtl`), and the length of what they leave of the body. -/

namespace Formalization.SkaModel

open Nock

section
variable {Map : Type → Type} [HoonMap Map]

/-- The op is a `%rtl`. -/
def Pole.isRtl : Pole → Bool
  | Pole.rtl _ _ => true
  | _ => false

/-- The body begins with a `%rtl`. -/
def rtlHead : List Pole → Bool
  | p :: _ => p.isRtl
  | [] => false

/-- The call whose product `+eval-blob` may take apart: the callee and the register of the product, for a `%cal`
and a `%caf`. -/
def Pole.partsOf : Pole → Option (Bell × Nat)
  | Pole.cal a _ d => some (a, d)
  | Pole.caf a _ d _ => some (a, d)
  | _ => none

theorem rtlLoop_nil (parts : List Noun) (regs : Map (Option Noun)) : rtlLoop parts regs [] = some (regs, []) := by
  simp [rtlLoop]

theorem rtlLoop_rtl (parts : List Noun) (regs : Map (Option Noun)) (i d : Nat) (bod : List Pole) :
    rtlLoop parts regs (Pole.rtl i d :: bod) = (parts[i]?).bind fun v => rtlLoop parts (store d v regs) bod := by
  simp [rtlLoop]

/-- The loop stops at an op that is not a `%rtl`. -/
theorem rtlLoop_stop (parts : List Noun) (regs : Map (Option Noun)) {bod : List Pole} (h : rtlHead bod = false) :
    rtlLoop parts regs bod = some (regs, bod) := by
  cases bod with
  | nil => exact rtlLoop_nil parts regs
  | cons p bod => cases p <;> first | (simp [rtlHead, Pole.isRtl] at h; done) | simp [rtlLoop]

/-- The loop over a body in two parts, the second not beginning with a `%rtl`: the loop over the first. -/
theorem rtlLoop_append (parts : List Noun) {body : List Pole} (h : rtlHead body = false) :
    ∀ (K : List Pole) (regs : Map (Option Noun)),
      rtlLoop parts regs (K ++ body) = (rtlLoop parts regs K).map fun y => (y.1, y.2 ++ body)
  | [], regs => by simp [rtlLoop_nil, rtlLoop_stop parts regs h]
  | p :: K, regs => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [List.cons_append, rtlLoop_rtl]
      cases parts[i]? with
      | none => rfl
      | some v => simpa using rtlLoop_append parts h K (store d v regs)
    · have h1 : rtlHead (p :: K) = false := by simpa [rtlHead] using hp
      have h2 : rtlHead (p :: K ++ body) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1, rtlLoop_stop parts regs h2]; rfl

theorem takeCall_one (d : Nat) (regs : Map (Option Noun)) (bod : List Pole) :
    takeCall Rets.one d regs bod = some (regs, bod) := rfl

theorem takeCall_append (sap : Rets) (d : Nat) {body : List Pole} (h : rtlHead body = false) (K : List Pole)
    (regs : Map (Option Noun)) :
    takeCall sap d regs (K ++ body) = (takeCall sap d regs K).map fun y => (y.1, y.2 ++ body) := by
  cases sap with
  | one => rfl
  | pair p q =>
    simp only [takeCall]
    cases read d regs with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      cases (Rets.pair p q).parts w with
      | none => rfl
      | some parts =>
        simp only [Option.bind_some]
        cases parts[0]? with
        | none => rfl
        | some v => simpa using rtlLoop_append parts h K (store d v regs)

/-- `takeParts` by the call of the op: nothing for an op that is not a `%cal` or `%caf`. -/
theorem takeParts_eq (R : Bell → Option Rets) (p : Pole) (regs : Map (Option Noun)) (bod : List Pole) :
    takeParts R p regs bod =
      match p.partsOf with
      | some (a, d) => takeCall ((R a).getD Rets.one) d regs bod
      | none => some (regs, bod) := by
  cases p <;> rfl

theorem takeParts_none (R : Bell → Option Rets) {p : Pole} (h : p.partsOf = none) (regs : Map (Option Noun))
    (bod : List Pole) : takeParts R p regs bod = some (regs, bod) := by
  rw [takeParts_eq, h]

theorem takeParts_append (R : Bell → Option Rets) (p : Pole) {body : List Pole} (h : rtlHead body = false)
    (K : List Pole) (regs : Map (Option Noun)) :
    takeParts R p regs (K ++ body) = (takeParts R p regs K).map fun y => (y.1, y.2 ++ body) := by
  rw [takeParts_eq, takeParts_eq]
  cases p.partsOf with
  | none => rfl
  | some x => exact takeCall_append _ _ h K regs

/-- The parts behind an op in front of a body in two parts, from those in front of the first part. -/
theorem takeParts_append_of {R : Bell → Option Rets} {p : Pole} {body : List Pole} (hb : rtlHead body = false)
    {K K' : List Pole} {regs R' : Map (Option Noun)} (h : takeParts R p regs K = some (R', K')) :
    takeParts R p regs (K ++ body) = some (R', K' ++ body) := by
  rw [takeParts_append R p hb, h]; rfl

/-- And back: what is left of a body in two parts is what is left of the first part, and the second. -/
theorem takeParts_of_append {R : Bell → Option Rets} {p : Pole} {body : List Pole} (hb : rtlHead body = false)
    {K rest' : List Pole} {regs R' : Map (Option Noun)} (h : takeParts R p regs (K ++ body) = some (R', rest')) :
    ∃ K', takeParts R p regs K = some (R', K') ∧ rest' = K' ++ body := by
  rw [takeParts_append R p hb] at h
  obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨y.2, hy, rfl⟩

/-! ## On two stores

What `+eval-blob` does behind a call reads one register, the call's own, and stores into registers.  So it does the
same on two stores in any relation that the same store on both sides keeps, when the call's register reads the
same. -/

theorem rtlLoop_rel {Rel : Map (Option Noun) → Map (Option Noun) → Prop}
    (hst : ∀ m m' k v, Rel m m' → Rel (store k v m) (store k v m')) (parts : List Noun) :
    ∀ (bod : List Pole) (m m' : Map (Option Noun)), Rel m m' → ∀ (a : Map (Option Noun)) (K : List Pole),
      rtlLoop parts m bod = some (a, K) → ∃ a', rtlLoop parts m' bod = some (a', K) ∧ Rel a a'
  | [], m, m', h, a, K, e => by
    simp only [rtlLoop_nil, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨m', rtlLoop_nil parts m', h⟩
  | p :: bod, m, m', h, a, K, e => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      rw [rtlLoop_rtl] at e ⊢
      cases hv : parts[i]? with
      | none => rw [hv] at e; cases e
      | some v =>
        rw [hv] at e
        exact rtlLoop_rel hst parts bod _ _ (hst m m' d v h) a K e
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts m h1] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨m', rtlLoop_stop parts m' h1, h⟩

theorem takeCall_rel {Rel : Map (Option Noun) → Map (Option Noun) → Prop}
    (hst : ∀ m m' k v, Rel m m' → Rel (store k v m) (store k v m')) (sap : Rets) (d : Nat)
    {m m' : Map (Option Noun)} (h : Rel m m') (hrd : read d m' = read d m) {bod : List Pole}
    {a : Map (Option Noun)} {K : List Pole} (e : takeCall sap d m bod = some (a, K)) :
    ∃ a', takeCall sap d m' bod = some (a', K) ∧ Rel a a' := by
  cases sap with
  | one =>
    simp only [takeCall_one, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨m', rfl, h⟩
  | pair p q =>
    simp only [takeCall] at e ⊢
    rw [hrd]
    cases hw : read d m with
    | none => rw [hw] at e; cases e
    | some w =>
      rw [hw] at e
      simp only [Option.bind_some] at e ⊢
      cases hp : (Rets.pair p q).parts w with
      | none => rw [hp] at e; cases e
      | some parts =>
        rw [hp] at e
        simp only [Option.bind_some] at e ⊢
        cases hv : parts[0]? with
        | none => rw [hv] at e; cases e
        | some v =>
          rw [hv] at e
          exact rtlLoop_rel hst parts bod _ _ (hst m m' d v h) a K e

/-- **What `+eval-blob` does behind an op, on two stores in a relation that a store on both sides keeps**: the
same ops are left, and the stores are in the relation.  `hrd`: the register of a call reads the same in both. -/
theorem takeParts_rel {Rel : Map (Option Noun) → Map (Option Noun) → Prop}
    (hst : ∀ m m' k v, Rel m m' → Rel (store k v m) (store k v m')) (R : Bell → Option Rets) {p : Pole}
    {m m' : Map (Option Noun)} (h : Rel m m') (hrd : ∀ x, p.partsOf = some x → read x.2 m' = read x.2 m)
    {bod : List Pole} {a : Map (Option Noun)} {K : List Pole} (e : takeParts R p m bod = some (a, K)) :
    ∃ a', takeParts R p m' bod = some (a', K) ∧ Rel a a' := by
  rw [takeParts_eq] at e ⊢
  cases hp : p.partsOf with
  | none =>
    rw [hp] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨m', rfl, h⟩
  | some x =>
    rw [hp] at e
    exact takeCall_rel hst _ x.2 h (hrd x hp) e

/-- A `%cal` or `%caf` that returned `[%0 ~]` left its product in its register. -/
theorem execPole_partsOf_read {σ : Type} {lib : Lib} {O : Oracle σ} {gul : Noun} {st st2 : σ} {p : Pole}
    {R R2 : Map (Option Noun)} {t t2 : Trace} {n : Noun}
    (h : execPole lib O gul st p R t = some (Tone.zero n, R2, t2, st2)) {x : Bell × Nat}
    (hp : p.partsOf = some x) : ∃ v, read x.2 R2 = some v := by
  have key : ∀ (st' : σ) (d : Nat) (ton : Tone), afterCall st' R t d ton = some (Tone.zero n, R2, t2, st2) →
      ∃ v, read d R2 = some v := by
    intro st' d ton e
    cases ton with
    | zero v =>
      simp only [afterCall, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl, -, -⟩ := e
      exact ⟨v, by simp [read, store, HoonMap.get_put]⟩
    | one b => simp [afterCall] at e
    | two b => simp [afterCall] at e
  cases p <;> simp only [Pole.partsOf, Option.some.injEq, reduceCtorEq] at hp
  all_goals
    subst hp
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨vs, -, ⟨ton, st'⟩, -, h⟩ := h
    exact key st' _ ton h

/-! ## A first part that does not end in a call

The other condition for a body in two parts: the first part does not end in a `%cal`, a `%caf` or a `%rtl`, so the
ops that a call of the first part takes with it are all in the first part. -/

/-- The op is a `%cal`, a `%caf` or a `%rtl`: the ops behind it may belong to it. -/
def Pole.opensParts (p : Pole) : Bool := p.isRtl || p.partsOf.isSome

/-- The ops do not end in a `%cal`, a `%caf` or a `%rtl`. -/
def endsPlain : List Pole → Bool
  | [] => true
  | [p] => !p.opensParts
  | _ :: q :: l => endsPlain (q :: l)

theorem endsPlain_cons_cons (p q : Pole) (l : List Pole) : endsPlain (p :: q :: l) = endsPlain (q :: l) := rfl

theorem endsPlain_cons_of {p : Pole} {l : List Pole} (hl : l ≠ []) : endsPlain (p :: l) = endsPlain l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons q l => rfl

theorem endsPlain_append (K : List Pole) {L : List Pole} (hL : L ≠ []) : endsPlain (K ++ L) = endsPlain L := by
  induction K with
  | nil => rfl
  | cons p K ih =>
    rw [List.cons_append, endsPlain_cons_of (by simp [hL]), ih]

/-- An end of ops that do not end in a call does not end in a call. -/
theorem endsPlain_suffix {K y : List Pole} (hK : endsPlain K = true) (hy : y <:+ K) : endsPlain y = true := by
  obtain ⟨z, rfl⟩ := hy
  cases y with
  | nil => rfl
  | cons q y => rw [endsPlain_append z (by simp)] at hK; exact hK

/-- The loop over a body in two parts, the first not empty and not ending in a `%rtl`: the loop over the first. -/
theorem rtlLoop_append_end (parts : List Noun) (body : List Pole) :
    ∀ (K : List Pole), K ≠ [] → endsPlain K = true → ∀ (regs : Map (Option Noun)),
      rtlLoop parts regs (K ++ body) = (rtlLoop parts regs K).map fun y => (y.1, y.2 ++ body)
  | [], hne, _, _ => absurd rfl hne
  | p :: K, _hne0, hK, regs => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      have hne : K ≠ [] := by
        intro e; subst e; simp [endsPlain, Pole.opensParts, Pole.isRtl] at hK
      rw [endsPlain_cons_of hne] at hK
      simp only [List.cons_append, rtlLoop_rtl]
      cases parts[i]? with
      | none => rfl
      | some v => simpa using rtlLoop_append_end parts body K hne hK (store d v regs)
    · have h1 : rtlHead (p :: K) = false := by simpa [rtlHead] using hp
      have h2 : rtlHead (p :: K ++ body) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1, rtlLoop_stop parts regs h2]; rfl

/-- The parts behind an op `p` in front of a body in two parts, when `p` and the first part do not end in a
call. -/
theorem takeParts_append_end (R : Bell → Option Rets) (p : Pole) (body : List Pole) (K : List Pole)
    (hK : endsPlain (p :: K) = true) (regs : Map (Option Noun)) :
    takeParts R p regs (K ++ body) = (takeParts R p regs K).map fun y => (y.1, y.2 ++ body) := by
  rw [takeParts_eq, takeParts_eq]
  cases hp : p.partsOf with
  | none => rfl
  | some x =>
    have hne : K ≠ [] := by
      intro e; subst e; simp [endsPlain, Pole.opensParts, hp] at hK
    rw [endsPlain_cons_of hne] at hK
    simp only
    generalize (R x.1).getD Rets.one = sap
    cases sap with
    | one => rfl
    | pair a b =>
      simp only [takeCall]
      cases read x.2 regs with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases (Rets.pair a b).parts w with
        | none => rfl
        | some parts =>
          simp only [Option.bind_some]
          cases parts[0]? with
          | none => rfl
          | some v => simpa using rtlLoop_append_end parts body K hne hK (store x.2 v regs)

/-- **The parts behind an op in front of a body in two parts**, under either condition: the op and the first part
do not end in a call, or the second part does not begin with a `%rtl`. -/
theorem takeParts_append_or (R : Bell → Option Rets) (p : Pole) {body : List Pole} (K : List Pole)
    (h : endsPlain (p :: K) = true ∨ rtlHead body = false) (regs : Map (Option Noun)) :
    takeParts R p regs (K ++ body) = (takeParts R p regs K).map fun y => (y.1, y.2 ++ body) := by
  rcases h with h | h
  · exact takeParts_append_end R p body K h regs
  · exact takeParts_append R p h K regs

/-- A body in which every `%rtl` stands behind its call does not begin with a `%rtl`. -/
theorem rtlHead_of_rtlGo {R : Shapes} {i : Nat} {l : List Pole} (h : rtlGo R i 0 l = true) : rtlHead l = false := by
  cases l with
  | nil => rfl
  | cons p l => cases p <;> first | rfl | simp [rtlGo] at h

theorem RtlBehind.rtlHead {R : Shapes} {b : Blob} (h : RtlBehind R b) : rtlHead b.body = false :=
  rtlHead_of_rtlGo h

/-! ## Dropping ops that are no calls

A pass that drops ops (`+trim-trace-hints`, `+remove-dead-code`, `+alias`) never drops a `%cal`, a `%caf` or a
`%rtl`.  When every `%rtl` of the body stands right behind a call or a `%rtl` (`rtlAdj`, which the clause
`RtlBehind` gives), the ops that a call takes with it are the same before and after. -/

/-- In the body every `%rtl` but possibly the first op stands right behind a `%cal`, a `%caf` or a `%rtl`. -/
def rtlAdj : List Pole → Bool
  | p :: q :: l => (!q.isRtl || p.opensParts) && rtlAdj (q :: l)
  | _ => true

theorem rtlAdj_tail {p : Pole} {l : List Pole} (h : rtlAdj (p :: l) = true) : rtlAdj l = true := by
  cases l with
  | nil => rfl
  | cons q l => simp only [rtlAdj, Bool.and_eq_true] at h; exact h.2

theorem rtlAdj_suffix {l l' : List Pole} (h : rtlAdj l = true) (hs : l' <:+ l) : rtlAdj l' = true := by
  obtain ⟨z, rfl⟩ := hs
  induction z with
  | nil => exact h
  | cons p z ih => exact ih (rtlAdj_tail h)

/-- One op of the walk `rtlGo`: the walk goes on, and it waits for a `%rtl` only behind a call or a `%rtl`. -/
theorem rtlGo_step {R : Shapes} {i n : Nat} {p : Pole} {l : List Pole} (h : rtlGo R i n (p :: l) = true) :
    ∃ i' n', rtlGo R i' n' l = true ∧ (n' = 0 ∨ p.opensParts = true) := by
  cases n with
  | succ n =>
    cases p <;> simp only [rtlGo, Bool.and_eq_true, reduceCtorEq, Bool.false_eq_true] at h
    exact ⟨_, _, h.2, Or.inr rfl⟩
  | zero =>
    cases p <;> simp only [rtlGo, Bool.false_eq_true] at h
    case cal => exact ⟨_, _, h, Or.inr rfl⟩
    case caf => exact ⟨_, _, h, Or.inr rfl⟩
    all_goals exact ⟨_, 0, h, Or.inl rfl⟩

theorem rtlAdj_of_rtlGo {R : Shapes} : ∀ (l : List Pole) (i n : Nat), rtlGo R i n l = true → rtlAdj l = true
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | p :: q :: l, i, n, h => by
    obtain ⟨i', n', h', hp⟩ := rtlGo_step h
    simp only [rtlAdj, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, rtlAdj_of_rtlGo (q :: l) i' n' h'⟩
    rcases hp with rfl | hp
    · exact Or.inl (by simpa [rtlHead] using rtlHead_of_rtlGo h')
    · exact Or.inr hp

theorem RtlBehind.rtlAdj {R : Shapes} {b : Blob} (h : RtlBehind R b) : rtlAdj b.body = true :=
  rtlAdj_of_rtlGo _ _ _ h

/-- A body that does not begin with a `%rtl` does not after the dropping. -/
theorem rtlHead_filter (keep : Pole → Bool) (hk : ∀ q, q.opensParts = true → keep q = true) :
    ∀ (l : List Pole), rtlAdj l = true → rtlHead l = false → rtlHead (l.filter keep) = false
  | [], _, _ => rfl
  | q :: l, ha, hh => by
    by_cases hq : keep q = true
    · rw [List.filter_cons_of_pos hq]; exact hh
    · rw [List.filter_cons_of_neg hq]
      refine rtlHead_filter keep hk l (rtlAdj_tail ha) ?_
      cases l with
      | nil => rfl
      | cons r l =>
        simp only [rtlAdj, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
        rcases ha.1 with h | h
        · exact h
        · exact absurd (hk q h) hq

theorem rtlLoop_filter (keep : Pole → Bool) (hk : ∀ q, q.opensParts = true → keep q = true) (parts : List Noun) :
    ∀ (bod : List Pole) (regs : Map (Option Noun)), rtlAdj bod = true →
      rtlLoop parts regs (bod.filter keep) = (rtlLoop parts regs bod).map fun y => (y.1, y.2.filter keep)
  | [], regs, _ => by simp [rtlLoop_nil]
  | p :: bod, regs, ha => by
    by_cases hp : p.isRtl = true
    · have hkp : keep p = true := hk p (by simp [Pole.opensParts, hp])
      rw [List.filter_cons_of_pos hkp]
      cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl]
      cases parts[i]? with
      | none => rfl
      | some v => simpa using rtlLoop_filter keep hk parts bod (store d v regs) (rtlAdj_tail ha)
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1, rtlLoop_stop parts regs (rtlHead_filter keep hk _ ha h1)]; rfl

/-- **The parts behind an op, in a body from which ops that are no calls and no `%rtl` were dropped.** -/
theorem takeParts_filter (keep : Pole → Bool) (hk : ∀ q, q.opensParts = true → keep q = true)
    (R : Bell → Option Rets) (p : Pole) {rest : List Pole} (ha : rtlAdj rest = true) (regs : Map (Option Noun)) :
    takeParts R p regs (rest.filter keep) = (takeParts R p regs rest).map fun y => (y.1, y.2.filter keep) := by
  rw [takeParts_eq, takeParts_eq]
  cases hp : p.partsOf with
  | none => rfl
  | some x =>
    simp only
    generalize (R x.1).getD Rets.one = sap
    cases sap with
    | one => rfl
    | pair a b =>
      simp only [takeCall]
      cases read x.2 regs with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases (Rets.pair a b).parts w with
        | none => rfl
        | some parts =>
          simp only [Option.bind_some]
          cases parts[0]? with
          | none => rfl
          | some v => simpa using rtlLoop_filter keep hk parts rest (store x.2 v regs) ha

theorem rtlLoop_length' (parts : List Noun) : ∀ (bod : List Pole) (regs : Map (Option Noun))
    (y : Map (Option Noun) × List Pole), rtlLoop parts regs bod = some y → y.2.length ≤ bod.length
  | [], regs, y, h => by simp only [rtlLoop_nil, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | p :: bod, regs, y, h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      exact Nat.le_succ_of_le (rtlLoop_length' parts bod _ y h)
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1] at h
      simp only [Option.some.injEq] at h; subst h; exact Nat.le_refl _

/-! ## Dropping by place

A pass that drops ops by their place in the body (`+trim-trace-hints`: two equal `%hte` of one body, one dropped):
`mfilt m l` keeps the op at place `k` where `m k` holds. -/

/-- The ops of a body at the places the mask keeps. -/
def mfilt (m : Nat → Bool) : List Pole → List Pole
  | [] => []
  | a :: l => if m 0 then a :: mfilt (fun k => m (k + 1)) l else mfilt (fun k => m (k + 1)) l

theorem mfilt_cons_pos {m : Nat → Bool} (a : Pole) (l : List Pole) (h : m 0 = true) :
    mfilt m (a :: l) = a :: mfilt (fun k => m (k + 1)) l := by simp [mfilt, h]

theorem mfilt_cons_neg {m : Nat → Bool} (a : Pole) (l : List Pole) (h : ¬ m 0 = true) :
    mfilt m (a :: l) = mfilt (fun k => m (k + 1)) l := by simp [mfilt, h]

/-- The mask reads only the places of the body. -/
theorem mfilt_congr : ∀ (l : List Pole) {m m' : Nat → Bool}, (∀ k, k < l.length → m k = m' k) → mfilt m l = mfilt m' l
  | [], _, _, _ => rfl
  | a :: l, m, m', h => by
    have h0 := h 0 (Nat.succ_pos _)
    have ht := mfilt_congr l (m := fun k => m (k + 1)) (m' := fun k => m' (k + 1))
      fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    simp only [mfilt, h0, ht]

/-- A front that the mask keeps whole. -/
theorem mfilt_append_kept : ∀ (tk l : List Pole) (m : Nat → Bool), (∀ k, k < tk.length → m k = true) →
    mfilt m (tk ++ l) = tk ++ mfilt (fun k => m (k + tk.length)) l
  | [], l, m, _ => rfl
  | a :: tk, l, m, h => by
    rw [List.cons_append, mfilt_cons_pos _ _ (h 0 (Nat.succ_pos _)),
      mfilt_append_kept tk l _ fun k hk => h (k + 1) (Nat.succ_lt_succ hk)]
    simp only [List.cons_append, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- What is left of a body is a sublist. -/
theorem mfilt_sublist : ∀ (l : List Pole) (m : Nat → Bool), (mfilt m l).Sublist l
  | [], _ => List.Sublist.slnil
  | a :: l, m => by
    by_cases h : m 0 = true
    · rw [mfilt_cons_pos _ _ h]; exact (mfilt_sublist l _).cons₂ a
    · rw [mfilt_cons_neg _ _ h]; exact (mfilt_sublist l _).cons a

theorem mem_of_mem_mfilt {l : List Pole} {m : Nat → Bool} {p : Pole} (h : p ∈ mfilt m l) : p ∈ l :=
  (mfilt_sublist l m).subset h

/-- A body that does not begin with a `%rtl` does not after the dropping, where the mask keeps every call and
every `%rtl`. -/
theorem rtlHead_mfilt : ∀ (l : List Pole) (m : Nat → Bool),
    (∀ k q, l[k]? = some q → q.opensParts = true → m k = true) →
    rtlAdj l = true → rtlHead l = false → rtlHead (mfilt m l) = false
  | [], _, _, _, _ => rfl
  | q :: l, m, hk, ha, hh => by
    by_cases hq : m 0 = true
    · rw [mfilt_cons_pos _ _ hq]; exact hh
    · rw [mfilt_cons_neg _ _ hq]
      refine rtlHead_mfilt l _ (fun k r hr ho => hk (k + 1) r (by simpa using hr) ho) (rtlAdj_tail ha) ?_
      cases l with
      | nil => rfl
      | cons r l =>
        simp only [rtlAdj, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
        rcases ha.1 with h | h
        · exact h
        · exact absurd (hk 0 q rfl h) hq

theorem rtlLoop_mfilt (parts : List Noun) : ∀ (bod : List Pole) (m : Nat → Bool) (regs : Map (Option Noun)),
    (∀ k q, bod[k]? = some q → q.opensParts = true → m k = true) → rtlAdj bod = true →
      rtlLoop parts regs (mfilt m bod) =
        (rtlLoop parts regs bod).map fun y => (y.1, mfilt (fun k => m (k + (bod.length - y.2.length))) y.2)
  | [], m, regs, _, _ => by simp [rtlLoop_nil, mfilt]
  | p :: bod, m, regs, hk, ha => by
    by_cases hp : p.isRtl = true
    · have hkp : m 0 = true := hk 0 p rfl (by simp [Pole.opensParts, hp])
      rw [mfilt_cons_pos _ _ hkp]
      cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl]
      cases parts[i]? with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        rw [rtlLoop_mfilt parts bod _ (store d v regs) (fun k r hr ho => hk (k + 1) r (by simpa using hr) ho)
          (rtlAdj_tail ha)]
        cases e : rtlLoop parts (store d v regs) bod with
        | none => rfl
        | some y =>
          have hle := rtlLoop_length' parts bod _ y e
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, List.length_cons]
          refine mfilt_congr _ fun k _ => ?_
          show m (k + (bod.length - y.2.length) + 1) = m (k + (bod.length + 1 - y.2.length))
          congr 1; omega
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1, rtlLoop_stop parts regs (rtlHead_mfilt _ m hk ha h1)]
      simp only [Option.map_some, Nat.sub_self, Nat.add_zero]

/-- **The parts behind an op, in a body from which ops that are no calls and no `%rtl` were dropped by place.** -/
theorem takeParts_mfilt (m : Nat → Bool) (R : Bell → Option Rets) (p : Pole) {rest : List Pole}
    (hk : ∀ k q, rest[k]? = some q → q.opensParts = true → m k = true) (ha : rtlAdj rest = true)
    (regs : Map (Option Noun)) :
    takeParts R p regs (mfilt m rest) =
      (takeParts R p regs rest).map fun y => (y.1, mfilt (fun k => m (k + (rest.length - y.2.length))) y.2) := by
  rw [takeParts_eq, takeParts_eq]
  cases hp : p.partsOf with
  | none => simp only [Option.map_some, Nat.sub_self, Nat.add_zero]
  | some x =>
    simp only
    generalize (R x.1).getD Rets.one = sap
    cases sap with
    | one => simp only [takeCall_one, Option.map_some, Nat.sub_self, Nat.add_zero]
    | pair a b =>
      simp only [takeCall]
      cases read x.2 regs with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases (Rets.pair a b).parts w with
        | none => rfl
        | some parts =>
          simp only [Option.bind_some]
          cases parts[0]? with
          | none => rfl
          | some v => simpa using rtlLoop_mfilt parts rest m (store x.2 v regs) hk ha

/-- The loop over the `%rtl` ops leaves an end of the body. -/
theorem rtlLoop_suffix (parts : List Noun) : ∀ (bod : List Pole) (regs : Map (Option Noun))
    (y : Map (Option Noun) × List Pole), rtlLoop parts regs bod = some y → y.2 <:+ bod
  | [], regs, y, h => by simp only [rtlLoop_nil, Option.some.injEq] at h; subst h; exact List.suffix_refl _
  | p :: bod, regs, y, h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      exact (rtlLoop_suffix parts bod _ y h).trans (List.suffix_cons _ _)
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1] at h
      simp only [Option.some.injEq] at h; subst h; exact List.suffix_refl _

/-- What `takeParts` leaves of the body is an end of the body. -/
theorem takeParts_suffix {R : Bell → Option Rets} {p : Pole} {regs : Map (Option Noun)} {bod : List Pole}
    {y : Map (Option Noun) × List Pole} (h : takeParts R p regs bod = some y) : y.2 <:+ bod := by
  rw [takeParts_eq] at h
  cases hp : p.partsOf with
  | none => rw [hp] at h; simp only [Option.some.injEq] at h; subst h; exact List.suffix_refl _
  | some x =>
    rw [hp] at h
    simp only at h
    generalize (R x.1).getD Rets.one = sap at h
    cases sap with
    | one => simp only [takeCall_one, Option.some.injEq] at h; subst h; exact List.suffix_refl _
    | pair a b =>
      simp only [takeCall, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      exact rtlLoop_suffix _ _ _ _ h

/-- What the loop takes of the body is `%rtl` ops. -/
theorem rtlLoop_split (parts : List Noun) : ∀ (bod : List Pole) (regs : Map (Option Noun))
    (y : Map (Option Noun) × List Pole), rtlLoop parts regs bod = some y →
      ∃ tk, bod = tk ++ y.2 ∧ ∀ q ∈ tk, q.isRtl = true
  | [], regs, y, h => by
    simp only [rtlLoop_nil, Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩
  | p :: bod, regs, y, h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      obtain ⟨tk, e, htk⟩ := rtlLoop_split parts bod _ y h
      refine ⟨Pole.rtl i d :: tk, by rw [List.cons_append, ← e], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact htk q hq
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1] at h
      simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩

/-- **What `+eval-blob` takes of the body behind an op is `%rtl` ops**, and what it leaves is the rest. -/
theorem takeParts_split {R : Bell → Option Rets} {p : Pole} {regs : Map (Option Noun)} {bod : List Pole}
    {y : Map (Option Noun) × List Pole} (h : takeParts R p regs bod = some y) :
    ∃ tk, bod = tk ++ y.2 ∧ ∀ q ∈ tk, q.isRtl = true := by
  rw [takeParts_eq] at h
  cases hp : p.partsOf with
  | none => rw [hp] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩
  | some x =>
    rw [hp] at h
    simp only at h
    generalize (R x.1).getD Rets.one = sap at h
    cases sap with
    | one => simp only [takeCall_one, Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩
    | pair a b =>
      simp only [takeCall, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      exact rtlLoop_split _ _ _ _ h

/-- A property of the registers that every write into a register of `W` keeps is kept by the loop, when the
`%rtl` ops of the body write into `W`. -/
theorem rtlLoop_ind {Q : Map (Option Noun) → Prop} {W : Nat → Prop}
    (hst : ∀ m k v, W k → Q m → Q (store k v m)) (parts : List Noun) :
    ∀ (bod : List Pole) (m : Map (Option Noun)), Q m → (∀ i d, Pole.rtl i d ∈ bod → W d) →
      ∀ (a : Map (Option Noun)) (K : List Pole), rtlLoop parts m bod = some (a, K) → Q a
  | [], m, h, _, a, K, e => by
    simp only [rtlLoop_nil, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact h
  | p :: bod, m, h, hw, a, K, e => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      rw [rtlLoop_rtl] at e
      cases hv : parts[i]? with
      | none => rw [hv] at e; cases e
      | some v =>
        rw [hv] at e
        exact rtlLoop_ind hst parts bod _ (hst m d v (hw i d List.mem_cons_self) h)
          (fun i' d' h' => hw i' d' (List.mem_cons_of_mem _ h')) a K e
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts m h1] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact h

/-- **The writes of `+eval-blob` behind an op**: the register of the call and the registers of the `%rtl` ops
of the body.  A property of the registers that every write into a register of `W` keeps is kept, when those
registers are in `W`. -/
theorem takeParts_ind {Q : Map (Option Noun) → Prop} {W : Nat → Prop}
    (hst : ∀ m k v, W k → Q m → Q (store k v m)) (R : Bell → Option Rets) {p : Pole}
    {m : Map (Option Noun)} (h : Q m) (hp : ∀ x, p.partsOf = some x → W x.2) {bod : List Pole}
    (hw : ∀ i d, Pole.rtl i d ∈ bod → W d) {a : Map (Option Noun)} {K : List Pole}
    (e : takeParts R p m bod = some (a, K)) : Q a := by
  rw [takeParts_eq] at e
  cases hx : p.partsOf with
  | none => rw [hx] at e; simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e; exact h
  | some x =>
    rw [hx] at e
    simp only at e
    generalize (R x.1).getD Rets.one = sap at e
    cases sap with
    | one => simp only [takeCall_one, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e; exact h
    | pair u v =>
      simp only [takeCall, Option.bind_eq_some_iff] at e
      obtain ⟨_, _, _, _, v0, _, e⟩ := e
      exact rtlLoop_ind hst _ bod _ (hst m x.2 v0 (hp x hx) h) hw a K e

/-- What `takeParts` leaves of the body is no longer than the body. -/
theorem takeParts_length {R : Bell → Option Rets} {p : Pole} {regs : Map (Option Noun)} {bod : List Pole}
    {y : Map (Option Noun) × List Pole} (h : takeParts R p regs bod = some y) : y.2.length ≤ bod.length := by
  rw [takeParts_eq] at h
  cases hp : p.partsOf with
  | none => rw [hp] at h; simp only [Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | some x =>
    rw [hp] at h
    simp only at h
    generalize (R x.1).getD Rets.one = sap at h
    cases sap with
    | one => simp only [takeCall_one, Option.some.injEq] at h; subst h; exact Nat.le_refl _
    | pair a b =>
      simp only [takeCall, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      exact rtlLoop_length' _ _ _ _ h

theorem store_isSome (k : Nat) (v : Noun) (m : Map (Option Noun)) (x : Nat)
    (h : (HoonMap.get m x).isSome = true) : (HoonMap.get (store k v m) x).isSome = true := by
  show (HoonMap.get (HoonMap.put m k (some v)) x).isSome = true
  rw [HoonMap.get_put]; split
  · rfl
  · exact h

theorem store_self (k : Nat) (v : Noun) (m : Map (Option Noun)) :
    (HoonMap.get (store k v m) k).isSome = true := by
  show (HoonMap.get (HoonMap.put m k (some v)) k).isSome = true
  rw [HoonMap.get_put, ite_eq_left rfl]; rfl

/-- Each `%rtl` op that the loop takes has written its register. -/
theorem rtlLoop_wrote (parts : List Noun) : ∀ (bod : List Pole) (regs : Map (Option Noun))
    (y : Map (Option Noun) × List Pole), rtlLoop parts regs bod = some y →
      ∃ tk, bod = tk ++ y.2 ∧ ∀ q ∈ tk, ∃ i d, q = Pole.rtl i d ∧ (HoonMap.get y.1 d).isSome = true
  | [], regs, y, h => by
    simp only [rtlLoop_nil, Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩
  | p :: bod, regs, y, h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      obtain ⟨tk, e, htk⟩ := rtlLoop_wrote parts bod _ y h
      refine ⟨Pole.rtl i d :: tk, by rw [List.cons_append, ← e], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨i, d, rfl, rtlLoop_ind (Q := fun m => (HoonMap.get m d).isSome = true) (W := fun _ => True)
          (fun m k v _ hm => store_isSome k v m d hm) parts bod _ (store_self d v regs)
          (fun _ _ _ => trivial) y.1 y.2 h⟩
      · exact htk q hq
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1] at h
      simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩

/-- **Each `%rtl` op that `+eval-blob` takes behind an op has written its register**, and what is left of the
body is the rest. -/
theorem takeParts_wrote {R : Bell → Option Rets} {p : Pole} {regs : Map (Option Noun)} {bod : List Pole}
    {y : Map (Option Noun) × List Pole} (h : takeParts R p regs bod = some y) :
    ∃ tk, bod = tk ++ y.2 ∧ ∀ q ∈ tk, ∃ i d, q = Pole.rtl i d ∧ (HoonMap.get y.1 d).isSome = true := by
  rw [takeParts_eq] at h
  cases hp : p.partsOf with
  | none => rw [hp] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩
  | some x =>
    rw [hp] at h
    simp only at h
    generalize (R x.1).getD Rets.one = sap at h
    cases sap with
    | one => simp only [takeCall_one, Option.some.injEq] at h; subst h; exact ⟨[], rfl, by simp⟩
    | pair a b =>
      simp only [takeCall, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      exact rtlLoop_wrote _ _ _ _ h

end

end Formalization.SkaModel
