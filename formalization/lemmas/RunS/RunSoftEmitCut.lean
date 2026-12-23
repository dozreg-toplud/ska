import lemmas.RunS.RunSoftEmit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+soft-cut` (Hoon line 5716): what its ops do to a store

Track RN1, item B of the plan of 2026-12-17 (Fable 5.2, sixteenth run): the first piece of (SOFT-EMIT).

`+soft-cut` walks one recorded request `[src ned at pre]` of a soft call.  It emits the fetches that are this
function's own or the callee's first read (`%cel`, `%hed`, `%tal`, each a crash on an atom), the moves into the
`%this` and `%both` registers above the node, and it hands on the parts at a node (`tops`: handed whole, or
tried later by `+soft-try`).  Two tables go through all the requests of one call: `got` (the part of the noun
of the register `org` at an axis is already in a register) and `chk` (the cell at an axis is already checked),
so that no fetch is made twice.

1. `hardCut`: the meaning of the walk on a noun.  It is `softCut` of `Run/RunSoft.lean` (the cut of `RunS`,
   with a try per cell) EXCEPT that a part at a node is handed on whole and is not gone into.
2. `soft_cut`: the ops that `+soft-cut` emits, read through a renaming `u` that keeps the new registers and
   the registers of the need (`cond.gen`), crash where `hardCut` is `none`; and where it is `some c` they give
   a store that is `fillOwn c.own` of the store before on every old register, in which every register of
   `tops` holds the noun of its part, and the two tables stay true of the noun `V` of `org` (`CutPost`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Axes, lists, stores -/

theorem under_two (x : Nat) : Under x (2 * x) := ⟨1, Nat.le_refl 1, by rw [Nat.pow_one]; omega⟩

theorem under_three (x : Nat) : Under x (2 * x + 1) := ⟨1, Nat.le_refl 1, by rw [Nat.pow_one]; omega⟩

theorem under_of_two {x y : Nat} (h : Under (2 * x) y) : Under x y := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k + 1, by omega, ?_⟩
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, e]; omega

theorem under_of_three {x y : Nat} (h : Under (2 * x + 1) y) : Under x y := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k + 1, by omega, ?_⟩
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, e]; omega

/-- An axis strictly under `a` is at least `2 a`. -/
theorem under_two_le {a y : Nat} (h : Under a y) : 2 * a ≤ y := by
  obtain ⟨k, hk, e⟩ := h
  have h2 := two_le_pow hk
  have h3 : y / 2 ^ k * 2 ^ k ≤ y := Nat.div_mul_le_self y (2 ^ k)
  rw [e] at h3
  have h4 : a * 2 ≤ a * 2 ^ k := Nat.mul_le_mul_left a h2
  omega

/-- Two lists related entry by entry. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → All2 R l l' → All2 R (a :: l) (b :: l')

theorem All2.append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {l1' l2' : List β} (h1 : All2 R l1 l1')
    (h2 : All2 R l2 l2') : All2 R (l1 ++ l2) (l1' ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact All2.cons h ih

theorem All2.imp {α β : Type} {R S : α → β → Prop} (hi : ∀ a b, R a b → S a b) {l : List α} {l' : List β}
    (h : All2 R l l') : All2 S l l' := by
  induction h with
  | nil => exact All2.nil
  | cons h _ ih => exact All2.cons (hi _ _ h) ih

theorem fillOwn_get_congr : ∀ (own : List (Nat × Noun)) (m m' : Regs) (y : Nat),
    HoonMap.get m y = HoonMap.get m' y → HoonMap.get (fillOwn own m) y = HoonMap.get (fillOwn own m') y
  | [], _, _, _, h => h
  | a :: own, m, m', y, h => by
    show HoonMap.get (fillOwn own (HoonMap.put m a.1 (some a.2))) y =
      HoonMap.get (fillOwn own (HoonMap.put m' a.1 (some a.2))) y
    exact fillOwn_get_congr own _ _ y (by rw [HoonMap.get_put, HoonMap.get_put, h])

theorem lookup_ite_cons {c : Bool} {k' : Nat × Nat} {r' : Nat} {l : SoftGot} {k : Nat × Nat} {r : Nat}
    (h : (if c then (k', r') :: l else l).lookup k = some r) : (c = true ∧ k = k' ∧ r = r') ∨ l.lookup k = some r := by
  cases c with
  | false => exact Or.inr (by simpa using h)
  | true =>
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup] at h
      exact Or.inl ⟨rfl, rfl, h.symm⟩
    · right
      have hb : (k == k') = false := by simpa using hk
      simpa [List.lookup, hb] using h

theorem lookup_ite_cons_ne {c : Bool} {k' : Nat × Nat} {r' : Nat} {l : SoftGot} {k : Nat × Nat} (hk : k ≠ k') :
    (if c then (k', r') :: l else l).lookup k = l.lookup k := by
  cases c with
  | false => simp
  | true =>
    have hb : (k == k') = false := by simpa using hk
    simp [List.lookup, hb]

theorem gen_re_trans {g1 g2 g3 : Gen TM} (h1 : g2 = { g1 with re := g2.re }) (h2 : g3 = { g2 with re := g3.re }) :
    g3 = { g1 with re := g3.re } :=
  h2.trans (by rw [h1])

/-- A register from the table, or a new one. -/
theorem gotReg_cases (o : Option Nat) (g g1 : Gen TM) (r : Nat)
    (h : (match o with | some u => pure u | Option.none => re : CM TM Nat) g = some (r, g1)) :
    (o = some r ∧ g1 = g) ∨ (o = none ∧ r = g.re ∧ g1 = { g with re := g.re + 1 }) := by
  cases o with
  | some u' =>
    left
    have h' : some (u', g) = some (r, g1) := h
    cases h'
    exact ⟨rfl, rfl⟩
  | none =>
    right
    have h' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h
    cases h'
    exact ⟨rfl, rfl, rfl⟩

theorem run_optCel (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (u : Nat → Nat) (c : Bool) (s : Nat)
    (m : Regs) (a b : Noun) (hs : read (u s) m = some (Noun.cell a b)) (K rest : List Pole) :
    runOps O scry st m tr (((if c then [] else [Pole.cel s]) ++ K).map (renPole u) ++ rest) =
      runOps O scry st m tr (K.map (renPole u) ++ rest) := by
  cases c
  · exact runOps_cel_cell O scry st tr (u s) _ m a b hs
  · rfl

theorem run_optHed (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (u : Nat → Nat) (c : Bool) (s d : Nat)
    (m : Regs) (a b : Noun) (hs : read (u s) m = some (Noun.cell a b)) (K rest : List Pole) :
    runOps O scry st m tr (((if c then [] else [Pole.hed s d]) ++ K).map (renPole u) ++ rest) =
      runOps O scry st (if c then m else HoonMap.put m (u d) (some a)) tr (K.map (renPole u) ++ rest) := by
  cases c
  · exact runOps_hed O scry st tr (u s) (u d) _ m a b hs
  · rfl

theorem run_optTal (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (u : Nat → Nat) (c : Bool) (s d : Nat)
    (m : Regs) (a b : Noun) (hs : read (u s) m = some (Noun.cell a b)) (K rest : List Pole) :
    runOps O scry st m tr (((if c then [] else [Pole.tal s d]) ++ K).map (renPole u) ++ rest) =
      runOps O scry st (if c then m else HoonMap.put m (u d) (some b)) tr (K.map (renPole u) ++ rest) := by
  cases c
  · exact runOps_tal O scry st tr (u s) (u d) _ m a b hs
  · rfl

/-! ## 2. The meaning of the walk -/

/-- What `+soft-cut` gives of a noun: the registers that receive a noun (`own`), and the parts at a node that are
handed on (`tops`: the node, the noun, the need). -/
structure HCut where
  own : List (Nat × Noun)
  tops : List (Nat × Noun × Need)

/-- **The cut of a noun as `+soft-cut` makes it.**  A `%this` at a node is handed on.  A cell of the need at a
node that the callee does not read first thing (`+sure-at` is no) is handed on whole.  Any other cell of the
need must be a cell of the noun (`none`: the crash of `%cel`), and the cut goes into both halves; the register of
a `%both` there receives the noun. -/
def hardCut (sur : NeedOrd) (k : Sock) : Need → Noun → Nat → Nat → Option HCut
  | Need.none, _, _, _ => some ⟨[], []⟩
  | Need.lax _ _ _ _, _, _, _ => some ⟨[], []⟩
  | Need.this r, v, node, pre =>
    if node ≠ 0 ∧ pre = 1 then some ⟨[], [(node, v, Need.this r)]⟩ else some ⟨[(r, v)], []⟩
  | Need.pair h t, v, node, pre =>
    if node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false then some ⟨[], [(node, v, Need.pair h t)]⟩ else
    match v with
    | Noun.atom _ => none
    | Noun.cell a b =>
      (hardCut sur k h a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).1.2).bind fun X =>
        (hardCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).map fun Y => ⟨X.own ++ Y.own, X.tops ++ Y.tops⟩
  | Need.both r h t, v, node, pre =>
    if node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false then some ⟨[], [(node, v, Need.both r h t)]⟩ else
    match v with
    | Noun.atom _ => none
    | Noun.cell a b =>
      (hardCut sur k h a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).1.2).bind fun X =>
        (hardCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).map fun Y =>
            ⟨(r, Noun.cell a b) :: (X.own ++ Y.own), X.tops ++ Y.tops⟩

/-! ## 3. The walk into a cell -/

/-- What `+soft-cut` returns. -/
abbrev CutM := CM TM (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)

/-- The walk of `+soft-cut` into a cell of the need (Hoon lines 5755 to 5800): the check, the two registers of the
halves (from the table `got` or new), the two walks, and the ops in order.  `pfx`: the move into the register of
a `%both`. -/
def cutGo (org : Nat) (pfx : List Pole) (useH useT : Bool)
    (fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM)
    (src x : Nat) (ph pt : Nat × Nat) (got : SoftGot) (chk : SoftChk) : CutM := do
  let cel := if chk.contains (org, x) then [] else [Pole.cel src]
  let chk := (org, x) :: chk
  let gh := got.lookup (org, Hoon.pegF x 2)
  let gt := got.lookup (org, Hoon.pegF x 3)
  let rh ← (match gh with | some u => pure u | Option.none => re : CM TM Nat)
  let rt ← (match gt with | some u => pure u | Option.none => re : CM TM Nat)
  let got := if useH then ((org, Hoon.pegF x 2), rh) :: got else got
  let got := if useT then ((org, Hoon.pegF x 3), rt) :: got else got
  let (oa, ta, got, chk) ← fh rh (Hoon.pegF x 2) ph.1 ph.2 got chk
  let (ob, tb, got, chk) ← ft rt (Hoon.pegF x 3) pt.1 pt.2 got chk
  pure (pfx ++ cel ++ (if !useH || gh.isSome then [] else [Pole.hed src rh]) ++ oa ++
    (if !useT || gt.isSome then [] else [Pole.tal src rt]) ++ ob, ta ++ tb, got, chk)

/-- `cutGo` behind the halves of the place (`+cap` of a prefix 0 is a crash). -/
def cutGoH (sur : NeedOrd) (k : Sock) (org : Nat) (pfx : List Pole) (h t : Need)
    (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) : CutM :=
  match softHalves node pre with
  | Option.none => crashM
  | some (ph, pt) =>
    cutGo org pfx (decide (h ≠ Need.none)) (decide (t ≠ Need.none))
      (fun s x n p g c => softCutM sur k org s h x n p g c) (fun s x n p g c => softCutM sur k org s t x n p g c)
      src x ph pt got chk

theorem softCutM_pair (sur : NeedOrd) (k : Sock) (org src : Nat) (h t : Need) (x node pre : Nat) (got : SoftGot)
    (chk : SoftChk) :
    softCutM (Map := TM) sur k org src (Need.pair h t) x node pre got chk =
      (if node ≠ 0 ∧ pre = 1 then
        match sureAt node sur k with
        | Option.none => crashM
        | some false => pure ([], [(node, src, Need.pair h t)], got, chk)
        | some true => cutGoH sur k org [] h t src x node pre got chk
      else cutGoH sur k org [] h t src x node pre got chk) := by
  rw [softCutM]; rfl

theorem softCutM_both (sur : NeedOrd) (k : Sock) (org src r : Nat) (h t : Need) (x node pre : Nat) (got : SoftGot)
    (chk : SoftChk) :
    softCutM (Map := TM) sur k org src (Need.both r h t) x node pre got chk =
      (if node ≠ 0 ∧ pre = 1 then
        match sureAt node sur k with
        | Option.none => crashM
        | some false => pure ([], [(node, src, Need.both r h t)], got, chk)
        | some true => cutGoH sur k org (if src = r then [] else [Pole.mov src r]) h t src x node pre got chk
      else cutGoH sur k org (if src = r then [] else [Pole.mov src r]) h t src x node pre got chk) := by
  rw [softCutM]; rfl

/-! ## 4. The law -/

theorem lookup_got2 {cH cT : Bool} {kH kT : Nat × Nat} {rh rt : Nat} {got : SoftGot} {k : Nat × Nat} {r : Nat}
    (e : (if cT then (kT, rt) :: (if cH then (kH, rh) :: got else got)
      else (if cH then (kH, rh) :: got else got)).lookup k = some r) :
    (cT = true ∧ k = kT ∧ r = rt) ∨ (cH = true ∧ k = kH ∧ r = rh) ∨ got.lookup k = some r := by
  rcases lookup_ite_cons e with h | e
  · exact Or.inl h
  · rcases lookup_ite_cons e with h | e
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr e)

/-- The table `got` is true of the noun `V` of `org` at the axes strictly under `x`: a register of the table is
at or above `B` and below `N`, and holds the part of `V` at its axis. -/
def GotOK (B org : Nat) (V : Noun) (x : Nat) (got : SoftGot) (m : Regs) (N : Nat) : Prop :=
  ∀ y r, Under x y → got.lookup (org, y) = some r →
    B ≤ r ∧ r < N ∧ ∃ p, slot? y V = some p ∧ read r m = some p

/-- The table `chk` is true of the noun `V` of `org`: a checked axis is a cell of `V`. -/
def ChkOK (org : Nat) (V : Noun) (chk : SoftChk) : Prop :=
  ∀ y, (org, y) ∈ chk → ∃ a b, slot? y V = some (Noun.cell a b)

/-- A part handed on: the register (through `u`) holds the noun of the part, and it is the source, a new
register, or a register of the table at an axis under `x`. -/
def TopOK (u : Nat → Nat) (org x : Nat) (got : SoftGot) (lo hi src : Nat) (m : Regs)
    (t : Nat × Nat × Need) (c : Nat × Noun × Need) : Prop :=
  t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (u t.2.1) m = some c.2.1 ∧
    (t.2.1 = src ∨ (lo ≤ t.2.1 ∧ t.2.1 < hi) ∨ ∃ y, Under x y ∧ got.lookup (org, y) = some t.2.1)

/-- What the ops of `+soft-cut` leave, where the cut is `c`: below `lo` (`re-gen` before) the store is
`fillOwn c.own` of the store before; the parts handed on are in their registers; a new entry of `got` is at an
axis under `x`, in a new register that holds the part; a new entry of `chk` is a cell of `V`. -/
structure CutPost (u : Nat → Nat) (org : Nat) (V : Noun) (x : Nat) (got : SoftGot) (chk : SoftChk)
    (lo hi src : Nat) (m m' : Regs) (c : HCut) (ned : Need) (tops : List (Nat × Nat × Need)) (got' : SoftGot)
    (chk' : SoftChk) : Prop where
  frame : ∀ y, y < lo → HoonMap.get m' y = HoonMap.get (fillOwn c.own m) y
  own : ∀ a ∈ c.own, a.1 ∈ flattenNeed ned
  tops : All2 (TopOK u org x got lo hi src m') tops c.tops
  gotN : ∀ y r, got'.lookup (org, y) = some r → got.lookup (org, y) = some r ∨
    (Under x y ∧ lo ≤ r ∧ r < hi ∧ ∃ p, slot? y V = some p ∧ read r m' = some p)
  gotO : ∀ o' y, o' ≠ org → got'.lookup (o', y) = got.lookup (o', y)
  chkN : ∀ o' y, (o', y) ∈ chk' → (o', y) ∈ chk ∨ (o' = org ∧ ∃ a b, slot? y V = some (Noun.cell a b))

/-- The outcome of ops against a cut: a crash with the trace where the cut is `none`; else the run of `rest`
from a store that meets `post`. -/
def CutRes (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (L rest : List Pole)
    (post : HCut → Regs → Prop) : Option HCut → Prop
  | none => ∃ mc, runOps O scry st m tr L = some (Tone.two tr, mc, tr, st)
  | some c => ∃ m', runOps O scry st m tr L = runOps O scry st m' tr rest ∧ post c m'

theorem CutRes.crash_iff {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {m : Regs} {L rest : List Pole}
    {post : HCut → Regs → Prop} :
    CutRes O scry st tr m L rest post none ↔ ∃ mc, runOps O scry st m tr L = some (Tone.two tr, mc, tr, st) :=
  Iff.rfl

theorem CutRes.ok_iff {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {m : Regs} {L rest : List Pole}
    {post : HCut → Regs → Prop} {c : HCut} :
    CutRes O scry st tr m L rest post (some c) ↔
      ∃ m', runOps O scry st m tr L = runOps O scry st m' tr rest ∧ post c m' :=
  Iff.rfl

theorem CutRes.none_congr {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {m : Regs} {L rest rest' : List Pole}
    {post post' : HCut → Regs → Prop} (h : CutRes O scry st tr m L rest post none) :
    CutRes O scry st tr m L rest' post' none := h

theorem CutRes.pre {O : Oracle σ} {scry : Noun} {st : σ} {tr : Trace} {m m1 : Regs} {L L1 rest : List Pole}
    {post : HCut → Regs → Prop} {r : Option HCut}
    (e : runOps O scry st m tr L = runOps O scry st m1 tr L1) (h : CutRes O scry st tr m1 L1 rest post r) :
    CutRes O scry st tr m L rest post r := by
  cases r with
  | none => obtain ⟨mc, e'⟩ := h; exact ⟨mc, e.trans e'⟩
  | some c => obtain ⟨m', e', p⟩ := h; exact ⟨m', e.trans e', p⟩

/-- The law of one walk: only `re-gen` grows, and the ops, read through `u` and run in front of any ops
`rest` from a store in which `u src` holds the part `v` of `V` at `x` and of which the tables are true, crash
where `hardCut` is `none` and leave `CutPost` where it is `some c`. -/
def CutConc (u : Nat → Nat) (B : Nat) (sur : NeedOrd) (k : Sock) (org : Nat) (V : Noun) (ned : Need)
    (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk) : Prop :=
  g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (v : Noun) (rest : List Pole),
    B ≤ g.re → 1 ≤ x → u src < g.re → u src ∉ flattenNeed ned →
    (ned ≠ Need.none → read (u src) m = some v) → slot? x V = some v →
    GotOK B org V x got m g.re → ChkOK org V chk →
    CutRes O scry st tr m (ops.map (renPole u) ++ rest) rest
      (fun c m' => CutPost u org V x got chk g.re g'.re src m m' c ned tops got' chk')
      (hardCut sur k ned v node pre)

def CutSpec (u : Nat → Nat) (B : Nat) (sur : NeedOrd) (k : Sock) (org : Nat) (V : Noun) (ned : Need)
    (f : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM) : Prop :=
  ∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk),
    f src x node pre got chk g = some ((ops, tops, got', chk'), g') →
    CutConc u B sur k org V ned src x node pre got chk g g' ops tops got' chk'

set_option maxHeartbeats 3200000 in
/-- **The walk into a cell**, from the laws of the two halves. -/
theorem cutGo_sem (u : Nat → Nat) (B : Nat) (hu : ∀ y, B ≤ y → u y = y) (sur : NeedOrd) (k : Sock) (org : Nat)
    (V : Noun) {h t : Need} {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM}
    (hh : CutSpec u B sur k org V h fh) (ht : CutSpec u B sur k org V t ft)
    (pfx : List Pole) (ned : Need) (hsubH : ∀ r ∈ flattenNeed h, r ∈ flattenNeed ned)
    (hsubT : ∀ r ∈ flattenNeed t, r ∈ flattenNeed ned) (hB : ∀ r ∈ flattenNeed ned, r < B)
    (src x : Nat) (ph pt : Nat × Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGo org pfx (decide (h ≠ Need.none)) (decide (t ≠ Need.none)) fh ft src x ph pt got chk g =
      some ((ops, tops, got', chk'), g')) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∃ ops', ops = pfx ++ ops' ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (v : Noun) (rest : List Pole),
      B ≤ g.re → 1 ≤ x → u src < g.re → u src ∉ flattenNeed ned →
      read (u src) m = some v → slot? x V = some v →
      GotOK B org V x got m g.re → ChkOK org V chk →
      CutRes O scry st tr m (ops'.map (renPole u) ++ rest) rest
        (fun c m' => CutPost u org V x got chk g.re g'.re src m m' c ned tops got' chk')
        (match v with
          | Noun.atom _ => none
          | Noun.cell a b => (hardCut sur k h a ph.1 ph.2).bind fun X =>
              (hardCut sur k t b pt.1 pt.2).map fun Y => (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut)) := by
  unfold cutGo at hk
  obtain ⟨rh, g1, e1, hk⟩ := bindC_some hk
  obtain ⟨rt, g2, e2, hk⟩ := bindC_some hk
  obtain ⟨⟨oa, ta, got3, chk2⟩, g3, eh, hk⟩ := bindC_some hk
  obtain ⟨⟨ob, tb, gotZ, chkZ⟩, gZ, et, hk⟩ := bindC_some hk
  have hk' := Option.some.inj hk
  cases hk'
  have c1 := gotReg_cases _ g g1 rh e1
  have c2 := gotReg_cases _ g1 g2 rt e2
  have G1 : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re := by
    rcases c1 with ⟨_, e⟩ | ⟨_, _, e⟩ <;> subst e
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_succ _⟩
  have G2 : g2 = { g1 with re := g2.re } ∧ g1.re ≤ g2.re := by
    rcases c2 with ⟨_, e⟩ | ⟨_, _, e⟩ <;> subst e
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_succ _⟩
  have hRh : got.lookup (org, Hoon.pegF x 2) = some rh ∨
      (got.lookup (org, Hoon.pegF x 2) = none ∧ rh = g.re ∧ g.re < g1.re) := by
    rcases c1 with ⟨e, _⟩ | ⟨e, e', ex⟩
    · exact Or.inl e
    · subst ex; exact Or.inr ⟨e, e', Nat.lt_succ_self _⟩
  have hRt : got.lookup (org, Hoon.pegF x 3) = some rt ∨
      (got.lookup (org, Hoon.pegF x 3) = none ∧ rt = g1.re ∧ g1.re < g2.re) := by
    rcases c2 with ⟨e, _⟩ | ⟨e, e', ex⟩
    · exact Or.inl e
    · subst ex; exact Or.inr ⟨e, e', Nat.lt_succ_self _⟩
  obtain ⟨hg3, hre3, semH⟩ := hh rh (Hoon.pegF x 2) ph.1 ph.2 _ _ g2 g3 oa ta got3 chk2 eh
  obtain ⟨hg', hre4, semT⟩ := ht rt (Hoon.pegF x 3) pt.1 pt.2 got3 chk2 g3 g' ob tb got' chk' et
  have hre1 : g.re ≤ g1.re := G1.2
  have hre2 : g1.re ≤ g2.re := G2.2
  refine ⟨gen_re_trans (gen_re_trans (gen_re_trans G1.1 G2.1) hg3) hg', by omega,
    (if chk.contains (org, x) then [] else [Pole.cel src]) ++
      ((if !decide (h ≠ Need.none) || (got.lookup (org, Hoon.pegF x 2)).isSome then [] else [Pole.hed src rh]) ++
        (oa ++ ((if !decide (t ≠ Need.none) || (got.lookup (org, Hoon.pegF x 3)).isSome then []
          else [Pole.tal src rt]) ++ ob))), by simp [List.append_assoc], ?_⟩
  intro σ O scry st tr m v rest hBg hx hsrc hnin hread hslot hgot hchk
  have hX2 : Hoon.pegF x 2 = 2 * x := (pegF_two x hx).trans (Nat.add_zero _)
  have hX3 : Hoon.pegF x 3 = 2 * x + 1 := pegF_three x hx
  cases v with
  | atom n =>
    by_cases hc : chk.contains (org, x) = true
    · obtain ⟨a, b, e⟩ := hchk x (by simpa using hc)
      rw [hslot] at e; cases e
    · refine CutRes.crash_iff.2 ⟨m, ?_⟩
      rw [if_neg hc]
      exact runOps_cel_atom O scry st tr (u src) _ m n hread
  | cell a b =>
    show CutRes O scry st tr m _ rest _ ((hardCut sur k h a ph.1 ph.2).bind fun X =>
      (hardCut sur k t b pt.1 pt.2).map fun Y => (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut))
    have hsl2 : slot? (Hoon.pegF x 2) V = some a := by
      rw [slot_zpeg_all x hx V 2, hslot]; simp [zslot_two, child]
    have hsl3 : slot? (Hoon.pegF x 3) V = some b := by
      rw [slot_zpeg_all x hx V 3, hslot]; simp [zslot_three, child]
    have hU2 : Under x (Hoon.pegF x 2) := by rw [hX2]; exact under_two x
    have hU3 : Under x (Hoon.pegF x 3) := by rw [hX3]; exact under_three x
    have hrh : B ≤ rh ∧ rh < g2.re ∧
        (got.lookup (org, Hoon.pegF x 2) = some rh → rh < g.re ∧ read rh m = some a) := by
      rcases hRh with e | ⟨e, e', ex⟩
      · obtain ⟨p1, p2, p, p3, p4⟩ := hgot _ _ hU2 e
        rw [hsl2] at p3; cases p3
        exact ⟨p1, by omega, fun _ => ⟨p2, p4⟩⟩
      · exact ⟨by omega, by omega, fun e2 => by rw [e] at e2; cases e2⟩
    have hrt : B ≤ rt ∧ rt < g2.re ∧
        (got.lookup (org, Hoon.pegF x 3) = some rt → rt < g.re ∧ read rt m = some b) := by
      rcases hRt with e | ⟨e, e', ex⟩
      · obtain ⟨p1, p2, p, p3, p4⟩ := hgot _ _ hU3 e
        rw [hsl3] at p3; cases p3
        exact ⟨p1, by omega, fun _ => ⟨p2, p4⟩⟩
      · exact ⟨by omega, by omega, fun e2 => by rw [e] at e2; cases e2⟩
    have hneH : got.lookup (org, Hoon.pegF x 2) = none → rh = g.re := by
      intro e
      rcases hRh with e' | ⟨_, e', _⟩
      · rw [e] at e'; cases e'
      · exact e'
    have hne : got.lookup (org, Hoon.pegF x 3) = none → rt ≠ rh ∧ g.re ≤ rt := by
      intro e
      rcases hRt with e' | ⟨_, e', ex⟩
      · rw [e] at e'; cases e'
      · rcases hRh with e2 | ⟨_, e2, e3⟩
        · have := (hrh.2.2 e2).1; omega
        · omega
    have hurh : u rh = rh := hu rh hrh.1
    have hurt : u rt = rt := hu rt hrt.1
    -- the head
    have H1 : ∃ m1, (∀ K rest', runOps O scry st m tr
          (((if !decide (h ≠ Need.none) || (got.lookup (org, Hoon.pegF x 2)).isSome then [] else [Pole.hed src rh]) ++
            K).map (renPole u) ++ rest') = runOps O scry st m1 tr (K.map (renPole u) ++ rest')) ∧
        (∀ y, (got.lookup (org, Hoon.pegF x 2) = none → y ≠ rh) → HoonMap.get m1 y = HoonMap.get m y) ∧
        (h ≠ Need.none → read rh m1 = some a) := by
      by_cases hc : (!decide (h ≠ Need.none) || (got.lookup (org, Hoon.pegF x 2)).isSome) = true
      · refine ⟨m, fun K rest' => by rw [if_pos hc]; rfl, fun _ _ => rfl, fun hne' => ?_⟩
        have hi : (got.lookup (org, Hoon.pegF x 2)).isSome = true := by simpa [hne'] using hc
        rcases hRh with e | ⟨e, _⟩
        · exact (hrh.2.2 e).2
        · rw [e] at hi; cases hi
      · refine ⟨HoonMap.put m (u rh) (some a), fun K rest' => ?_, fun y hy => ?_, fun _ => ?_⟩
        · rw [if_neg hc]
          exact runOps_hed O scry st tr (u src) (u rh) _ m a b hread
        · have hn' : got.lookup (org, Hoon.pegF x 2) = none := by
            cases hl : got.lookup (org, Hoon.pegF x 2) with
            | none => rfl
            | some r' => exact absurd (by simp [hl]) hc
          rw [hurh, HoonMap.get_put, if_neg (hy hn')]
        · rw [hurh]; exact read_put _ _ _
    obtain ⟨m1, r1, m1o, m1r⟩ := H1
    refine CutRes.pre (m1 := m1)
      (by rw [run_optCel O scry st tr u _ src m a b hread, r1, List.map_append, List.append_assoc]) ?_
    specialize semH O scry st tr m1 a
      (((if !decide (t ≠ Need.none) || (got.lookup (org, Hoon.pegF x 3)).isSome then []
          else [Pole.tal src rt]) ++ ob).map (renPole u) ++ rest)
      (by omega) (by rw [hX2]; omega) (by rw [hurh]; exact hrh.2.1)
      (by rw [hurh]; intro hin; have := hB _ (hsubH _ hin); have := hrh.1; omega)
      (by rw [hurh]; exact m1r) hsl2
      (by
        intro y r hy e
        have hy2 := under_two_le hy
        rw [hX2] at hy hy2
        rcases lookup_got2 e with ⟨_, ek, _⟩ | ⟨_, ek, _⟩ | e0
        · exfalso; have := (Prod.mk.inj ek).2; rw [hX3] at this; omega
        · exfalso; have := (Prod.mk.inj ek).2; rw [hX2] at this; omega
        · obtain ⟨p1, p2, p, p3, p4⟩ := hgot y r (under_of_two hy) e0
          exact ⟨p1, by omega, p, p3,
            (read_congr (m1o r (fun en => by have := hneH en; omega))).trans p4⟩)
      (by
        intro y hy
        rcases List.mem_cons.1 hy with e | e
        · cases e; exact ⟨a, b, hslot⟩
        · exact hchk y e)
    cases hH : hardCut sur k h a ph.1 ph.2 with
    | none =>
      rw [hH] at semH
      exact CutRes.none_congr semH
    | some X =>
      rw [hH] at semH
      obtain ⟨m2, e2', PH⟩ := CutRes.ok_iff.1 semH
      have keep2 : ∀ r, B ≤ r → r < g2.re → (got.lookup (org, Hoon.pegF x 2) = none → r ≠ rh) →
          read r m2 = read r m := by
        intro r q1 q2 q3
        refine (read_congr ?_).trans (read_congr (m1o r q3))
        rw [PH.frame r q2]
        exact fillOwn_get_out _ _ _ (fun y hy e => by have := hB _ (hsubH _ (PH.own y hy)); omega)
      have hread2 : read (u src) m2 = some (Noun.cell a b) := by
        refine (read_congr ?_).trans hread
        rw [PH.frame (u src) (by omega)]
        rw [fillOwn_get_out _ _ _ (fun y hy e => hnin (by rw [← e]; exact hsubH _ (PH.own y hy)))]
        exact m1o _ (fun en => by have := hneH en; omega)
      -- the tail
      have H3 : ∃ m3, (∀ K rest', runOps O scry st m2 tr
            (((if !decide (t ≠ Need.none) || (got.lookup (org, Hoon.pegF x 3)).isSome then []
              else [Pole.tal src rt]) ++ K).map (renPole u) ++ rest') =
              runOps O scry st m3 tr (K.map (renPole u) ++ rest')) ∧
          (∀ y, (got.lookup (org, Hoon.pegF x 3) = none → y ≠ rt) → HoonMap.get m3 y = HoonMap.get m2 y) ∧
          (t ≠ Need.none → read rt m3 = some b) := by
        by_cases hc : (!decide (t ≠ Need.none) || (got.lookup (org, Hoon.pegF x 3)).isSome) = true
        · refine ⟨m2, fun K rest' => by rw [if_pos hc]; rfl, fun _ _ => rfl, fun hne' => ?_⟩
          have hi : (got.lookup (org, Hoon.pegF x 3)).isSome = true := by simpa [hne'] using hc
          rcases hRt with e | ⟨e, _⟩
          · rw [keep2 rt hrt.1 hrt.2.1 (fun en => by have := hneH en; have := (hrt.2.2 e).1; omega)]
            exact (hrt.2.2 e).2
          · rw [e] at hi; cases hi
        · refine ⟨HoonMap.put m2 (u rt) (some b), fun K rest' => ?_, fun y hy => ?_, fun _ => ?_⟩
          · rw [if_neg hc]
            exact runOps_tal O scry st tr (u src) (u rt) _ m2 a b hread2
          · have hn' : got.lookup (org, Hoon.pegF x 3) = none := by
              cases hl : got.lookup (org, Hoon.pegF x 3) with
              | none => rfl
              | some r' => exact absurd (by simp [hl]) hc
            rw [hurt, HoonMap.get_put, if_neg (hy hn')]
          · rw [hurt]; exact read_put _ _ _
      obtain ⟨m3, r3, m3o, m3r⟩ := H3
      refine CutRes.pre (m1 := m3) (e2'.trans (r3 ob rest)) ?_
      specialize semT O scry st tr m3 b rest
        (by omega) (by rw [hX3]; omega) (by rw [hurt]; have := hrt.2.1; omega)
        (by rw [hurt]; intro hin; have := hB _ (hsubT _ hin); have := hrt.1; omega)
        (by rw [hurt]; exact m3r) hsl3
        (by
          intro y r hy e
          have hy2 := under_two_le hy
          rw [hX3] at hy hy2
          rcases PH.gotN y r e with e2 | ⟨_, l1, l2, p, p1, p2⟩
          · rcases lookup_got2 e2 with ⟨_, ek, _⟩ | ⟨_, ek, _⟩ | e0
            · exfalso; have := (Prod.mk.inj ek).2; rw [hX3] at this; omega
            · exfalso; have := (Prod.mk.inj ek).2; rw [hX2] at this; omega
            · obtain ⟨p1, p2, p, p3, p4⟩ := hgot y r (under_of_three hy) e0
              refine ⟨p1, by omega, p, p3, ?_⟩
              rw [read_congr (m3o r (fun en => by have := (hne en).2; omega)),
                keep2 r p1 (by omega) (fun en => by have := hneH en; omega)]
              exact p4
          · exact ⟨by omega, l2, p, p1,
              (read_congr (m3o r (fun en => by have := hrt.2.1; omega))).trans p2⟩)
        (by
          intro y hy
          rcases PH.chkN org y hy with e | ⟨_, r⟩
          · rcases List.mem_cons.1 e with e | e
            · cases e; exact ⟨a, b, hslot⟩
            · exact hchk y e
          · exact r)
      cases hT : hardCut sur k t b pt.1 pt.2 with
      | none =>
        rw [hT] at semT
        exact CutRes.none_congr semT
      | some Y =>
        rw [hT] at semT
        obtain ⟨m4, e4, PT⟩ := CutRes.ok_iff.1 semT
        have keep43 : ∀ r, B ≤ r → r < g3.re → read r m4 = read r m3 := by
          intro r q1 q2
          refine read_congr ?_
          rw [PT.frame r q2]
          exact fillOwn_get_out _ _ _ (fun y hy e => by have := hB _ (hsubT _ (PT.own y hy)); omega)
        have keep4 : ∀ r, B ≤ r → r < g3.re → (got.lookup (org, Hoon.pegF x 3) = none → r ≠ rt) →
            read r m4 = read r m2 := fun r q1 q2 q3 => (keep43 r q1 q2).trans (read_congr (m3o r q3))
        have keep21 : ∀ r, B ≤ r → r < g2.re → read r m2 = read r m1 := by
          intro r q1 q2
          refine read_congr ?_
          rw [PH.frame r q2]
          exact fillOwn_get_out _ _ _ (fun y hy e => by have := hB _ (hsubH _ (PH.own y hy)); omega)
        show CutRes O scry st tr m3 _ rest _ (some ⟨X.own ++ Y.own, X.tops ++ Y.tops⟩)
        refine CutRes.ok_iff.2 ⟨m4, e4, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · -- frame
          intro y hy
          rw [PT.frame y (by omega), fillOwn_append]
          apply fillOwn_get_congr
          rw [m3o y (fun en => by have := (hne en).2; omega), PH.frame y (by omega)]
          exact fillOwn_get_congr _ _ _ y (m1o y (fun en => by have := hneH en; omega))
        · -- own
          intro a' ha
          rcases List.mem_append.1 ha with h1 | h1
          · exact hsubH _ (PH.own a' h1)
          · exact hsubT _ (PT.own a' h1)
        · -- tops
          refine All2.append (All2.imp ?_ PH.tops) (All2.imp ?_ PT.tops)
          · rintro tt cc ⟨q1, q2, q3, q4⟩
            have key : B ≤ tt.2.1 ∧ tt.2.1 < g3.re ∧
                (got.lookup (org, Hoon.pegF x 3) = none → tt.2.1 ≠ rt) ∧
                (tt.2.1 = src ∨ (g.re ≤ tt.2.1 ∧ tt.2.1 < g'.re) ∨
                  ∃ y, Under x y ∧ got.lookup (org, y) = some tt.2.1) := by
              rcases q4 with e | ⟨l1, l2⟩ | ⟨y, hy, e⟩
              · rw [e]
                refine ⟨hrh.1, by have := hrh.2.1; omega, fun en => (hne en).1.symm, ?_⟩
                rcases hRh with e' | ⟨_, e', _⟩
                · exact Or.inr (Or.inr ⟨_, hU2, e'⟩)
                · exact Or.inr (Or.inl ⟨by omega, by have := hrh.2.1; omega⟩)
              · exact ⟨by omega, l2, fun en => by have := hrt.2.1; omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              · have hy2 := under_two_le hy
                rw [hX2] at hy hy2
                rcases lookup_got2 e with ⟨_, ek, _⟩ | ⟨_, ek, _⟩ | e0
                · exfalso; have := (Prod.mk.inj ek).2; rw [hX3] at this; omega
                · exfalso; have := (Prod.mk.inj ek).2; rw [hX2] at this; omega
                · obtain ⟨p1, p2, _⟩ := hgot y _ (under_of_two hy) e0
                  exact ⟨p1, by omega, fun en => by have := (hne en).2; omega,
                    Or.inr (Or.inr ⟨y, under_of_two hy, e0⟩)⟩
            refine ⟨q1, q2, ?_, key.2.2.2⟩
            rw [hu _ key.1] at q3 ⊢
            exact (keep4 _ key.1 key.2.1 key.2.2.1).trans q3
          · rintro tt cc ⟨q1, q2, q3, q4⟩
            refine ⟨q1, q2, q3, ?_⟩
            rcases q4 with e | ⟨l1, l2⟩ | ⟨y, hy, e⟩
            · rw [e]
              rcases hRt with e' | ⟨_, e', _⟩
              · exact Or.inr (Or.inr ⟨_, hU3, e'⟩)
              · exact Or.inr (Or.inl ⟨by omega, by have := hrt.2.1; omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, l2⟩)
            · have hy2 := under_two_le hy
              rw [hX3] at hy hy2
              rcases PH.gotN y _ e with e2 | ⟨_, l1, l2, _⟩
              · rcases lookup_got2 e2 with ⟨_, ek, _⟩ | ⟨_, ek, _⟩ | e0
                · exfalso; have := (Prod.mk.inj ek).2; rw [hX3] at this; omega
                · exfalso; have := (Prod.mk.inj ek).2; rw [hX2] at this; omega
                · exact Or.inr (Or.inr ⟨y, under_of_three hy, e0⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · -- got
          intro y r e
          rcases PT.gotN y r e with e3 | ⟨hy, l1, l2, p, p1, p2⟩
          · rcases PH.gotN y r e3 with e2 | ⟨hy, l1, l2, p, p1, p2⟩
            · rcases lookup_got2 e2 with ⟨cT, ek, er⟩ | ⟨cH, ek, er⟩ | e0
              · have ey : y = Hoon.pegF x 3 := (Prod.mk.inj ek).2
                subst ey; subst er
                rcases hRt with e' | ⟨e', e'', ex⟩
                · exact Or.inl e'
                · exact Or.inr ⟨hU3, by omega, by have := hrt.2.1; omega, b, hsl3,
                    (keep43 _ hrt.1 (by have := hrt.2.1; omega)).trans (m3r (of_decide_eq_true cT))⟩
              · have ey : y = Hoon.pegF x 2 := (Prod.mk.inj ek).2
                subst ey; subst er
                rcases hRh with e' | ⟨e', e'', ex⟩
                · exact Or.inl e'
                · exact Or.inr ⟨hU2, by omega, by have := hrh.2.1; omega, a, hsl2,
                    ((keep4 _ hrh.1 (by have := hrh.2.1; omega) (fun en => (hne en).1.symm)).trans
                      (keep21 _ hrh.1 hrh.2.1)).trans (m1r (of_decide_eq_true cH))⟩
              · exact Or.inl e0
            · rw [hX2] at hy
              exact Or.inr ⟨under_of_two hy, by omega, by omega, p, p1,
                (keep4 r (by omega) l2 (fun en => by have := hrt.2.1; omega)).trans p2⟩
          · rw [hX3] at hy
            exact Or.inr ⟨under_of_three hy, by omega, l2, p, p1, p2⟩
        · -- gotO
          intro o' y ho
          rw [PT.gotO o' y ho, PH.gotO o' y ho,
            lookup_ite_cons_ne (fun e => ho (Prod.mk.inj e).1), lookup_ite_cons_ne (fun e => ho (Prod.mk.inj e).1)]
        · -- chk
          intro o' y e
          rcases PT.chkN o' y e with e2 | r
          · rcases PH.chkN o' y e2 with e1 | r
            · rcases List.mem_cons.1 e1 with e0 | e0
              · cases e0; exact Or.inr ⟨rfl, a, b, hslot⟩
              · exact Or.inl e0
            · exact Or.inr r
          · exact Or.inr r

/-! ## 5. `+soft-cut` -/

theorem CutPost.same (u : Nat → Nat) (org : Nat) (V : Noun) (x : Nat) (got : SoftGot) (chk : SoftChk)
    (lo hi src : Nat) (m : Regs) (ned : Need) :
    CutPost u org V x got chk lo hi src m m ⟨[], []⟩ ned [] got chk :=
  ⟨fun _ _ => rfl, (fun a ha => by cases ha), All2.nil, fun _ _ e => Or.inl e, fun _ _ _ => rfl,
    fun _ _ e => Or.inl e⟩

/-- A part handed on whole: no op, the source holds it. -/
theorem CutPost.top (u : Nat → Nat) (org : Nat) (V : Noun) (x : Nat) (got : SoftGot) (chk : SoftChk)
    (lo hi src : Nat) (m : Regs) (ned : Need) (node : Nat) (v : Noun) (hr : read (u src) m = some v) :
    CutPost u org V x got chk lo hi src m m ⟨[], [(node, v, ned)]⟩ ned [(node, src, ned)] got chk :=
  ⟨fun _ _ => rfl, (fun a ha => by cases ha), All2.cons ⟨rfl, rfl, hr, Or.inl rfl⟩ All2.nil,
    fun _ _ e => Or.inl e, fun _ _ _ => rfl, fun _ _ e => Or.inl e⟩

set_option maxHeartbeats 1600000 in
/-- **The law of `+soft-cut`** (Hoon line 5716), for a need whose registers are below `B` and are kept by the
renaming `u`, which also keeps every register from `B` on (the new ones): `CutConc` at every call. -/
theorem soft_cut (u : Nat → Nat) (B : Nat) (hu : ∀ y, B ≤ y → u y = y) (sur : NeedOrd) (k : Sock) (org : Nat)
    (V : Noun) : ∀ (ned : Need), (∀ r ∈ flattenNeed ned, r < B ∧ u r = r) →
      CutSpec u B sur k org V ned (fun src x node pre got chk => softCutM sur k org src ned x node pre got chk)
  | Need.none, _ => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    have hk' := Option.some.inj hk
    cases hk'
    refine ⟨rfl, Nat.le_refl _, ?_⟩
    intro σ O scry st tr m v rest _ _ _ _ _ _ _ _
    exact CutRes.ok_iff.2 ⟨m, rfl, CutPost.same ..⟩
  | Need.lax _ _ _ _, _ => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    simp [softCutM, crashM] at hk
  | Need.this r, hn => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    replace hk : softCutM (Map := TM) sur k org src (Need.this r) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM] at hk
    have hur : u r = r := (hn r (by simp [flattenNeed])).2
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, ?_⟩
      intro σ O scry st tr m v rest _ _ _ _ hread _ _ _
      have e : hardCut sur k (Need.this r) v node pre = some ⟨[], [(node, v, Need.this r)]⟩ := by
        rw [hardCut, if_pos htop]
      rw [e]
      exact CutRes.ok_iff.2 ⟨m, rfl, CutPost.top _ _ _ _ _ _ _ _ _ _ _ _ _ (hread (by simp))⟩
    · rw [if_neg htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, ?_⟩
      intro σ O scry st tr m v rest _ _ _ hnin hread _ _ _
      have hsr : src ≠ r := fun e => hnin (by rw [e, hur]; simp [flattenNeed])
      rw [if_neg hsr]
      have e : hardCut sur k (Need.this r) v node pre = some ⟨[(r, v)], []⟩ := by
        rw [hardCut, if_neg htop]
      rw [e]
      refine CutRes.ok_iff.2 ⟨HoonMap.put m r (some v), ?_, ⟨fun _ _ => rfl, ?_, All2.nil, fun _ _ e => Or.inl e,
        fun _ _ _ => rfl, fun _ _ e => Or.inl e⟩⟩
      · show runOps O scry st m tr (Pole.mov (u src) (u r) :: rest) = _
        rw [hur]
        exact runOps_mov O scry st tr (u src) r rest m v (hread (by simp))
      · intro a ha
        rcases List.mem_singleton.1 ha with rfl
        simp [flattenNeed]
  | Need.pair h t, hn => by
    have IHh := soft_cut u B hu sur k org V h (fun r hr => hn r (by simp [flattenNeed, hr]))
    have IHt := soft_cut u B hu sur k org V t (fun r hr => hn r (by simp [flattenNeed, hr]))
    intro src x node pre got chk g g' ops tops got' chk' hk
    replace hk : softCutM (Map := TM) sur k org src (Need.pair h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_pair] at hk
    have go : cutGoH sur k org [] h t src x node pre got chk g = some ((ops, tops, got', chk'), g') →
        ¬ (node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false) →
        CutConc u B sur k org V (Need.pair h t) src x node pre got chk g g' ops tops got' chk' := by
      intro hk hgo
      unfold cutGoH at hk
      cases hh : softHalves node pre with
      | none => rw [hh] at hk; simp [crashM] at hk
      | some pp =>
        obtain ⟨ph, pt⟩ := pp
        rw [hh] at hk
        obtain ⟨hg', hre, ops', hops, sem⟩ := cutGo_sem u B hu sur k org V IHh IHt [] (Need.pair h t)
          (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr])
          (fun r hr => (hn r hr).1) src x ph pt got chk g g' ops tops got' chk' hk
        subst hops
        refine ⟨hg', hre, ?_⟩
        intro σ O scry st tr m v rest hBg hx hsrc hnin hread hslot hgot hchk
        have S := sem O scry st tr m v rest hBg hx hsrc hnin (hread (by simp)) hslot hgot hchk
        cases v with
        | atom n =>
          have e : hardCut sur k (Need.pair h t) (Noun.atom n) node pre = none := by
            rw [hardCut, if_neg hgo]
          rw [e]
          exact S
        | cell a b =>
          have e : hardCut sur k (Need.pair h t) (Noun.cell a b) node pre =
              ((hardCut sur k h a ph.1 ph.2).bind fun X =>
                (hardCut sur k t b pt.1 pt.2).map fun Y => (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut)) := by
            rw [hardCut, if_neg hgo]
            simp only [hh, Option.getD_some]
          rw [e]
          exact S
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hs : sureAt node sur k with
      | none => rw [hs] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hs] at hk
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨rfl, Nat.le_refl _, ?_⟩
          intro σ O scry st tr m v rest _ _ _ _ hread _ _ _
          have e : hardCut sur k (Need.pair h t) v node pre = some ⟨[], [(node, v, Need.pair h t)]⟩ := by
            cases v <;> rw [hardCut, if_pos ⟨htop.1, htop.2, hs⟩]
          rw [e]
          exact CutRes.ok_iff.2 ⟨m, rfl, CutPost.top _ _ _ _ _ _ _ _ _ _ _ _ _ (hread (by simp))⟩
        | true =>
          rw [hs] at hk
          exact go hk (fun hc => by rw [hs] at hc; cases hc.2.2)
    · rw [if_neg htop] at hk
      exact go hk (fun hc => htop ⟨hc.1, hc.2.1⟩)
  | Need.both r h t, hn => by
    have IHh := soft_cut u B hu sur k org V h (fun r' hr => hn r' (by simp [flattenNeed, hr]))
    have IHt := soft_cut u B hu sur k org V t (fun r' hr => hn r' (by simp [flattenNeed, hr]))
    have hur : u r = r := (hn r (by simp [flattenNeed])).2
    have hrB : r < B := (hn r (by simp [flattenNeed])).1
    intro src x node pre got chk g g' ops tops got' chk' hk
    replace hk : softCutM (Map := TM) sur k org src (Need.both r h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_both] at hk
    have go : cutGoH sur k org (if src = r then [] else [Pole.mov src r]) h t src x node pre got chk g =
          some ((ops, tops, got', chk'), g') →
        ¬ (node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false) →
        CutConc u B sur k org V (Need.both r h t) src x node pre got chk g g' ops tops got' chk' := by
      intro hk hgo
      unfold cutGoH at hk
      cases hh : softHalves node pre with
      | none => rw [hh] at hk; simp [crashM] at hk
      | some pp =>
        obtain ⟨ph, pt⟩ := pp
        rw [hh] at hk
        obtain ⟨hg', hre, ops', hops, sem⟩ := cutGo_sem u B hu sur k org V IHh IHt _ (Need.both r h t)
          (fun r' hr => by simp [flattenNeed, hr]) (fun r' hr => by simp [flattenNeed, hr])
          (fun r' hr => (hn r' hr).1) src x ph pt got chk g g' ops tops got' chk' hk
        subst hops
        refine ⟨hg', hre, ?_⟩
        intro σ O scry st tr m v rest hBg hx hsrc hnin hread hslot hgot hchk
        have hsr : src ≠ r := fun e => hnin (by rw [e, hur]; simp [flattenNeed])
        have hne : u src ≠ r := fun e => hnin (by rw [e]; simp [flattenNeed])
        have hrd := hread (by simp)
        rw [if_neg hsr]
        have hstep : runOps O scry st m tr (([Pole.mov src r] ++ ops').map (renPole u) ++ rest) =
            runOps O scry st (HoonMap.put m r (some v)) tr (ops'.map (renPole u) ++ rest) := by
          show runOps O scry st m tr (Pole.mov (u src) (u r) :: _) = _
          rw [hur]
          exact runOps_mov O scry st tr (u src) r _ m v hrd
        refine CutRes.pre hstep ?_
        have S := sem O scry st tr (HoonMap.put m r (some v)) v rest hBg hx hsrc hnin
          (by rw [read_put_ne _ _ _ _ hne]; exact hrd) hslot
          (fun y r' hy e => by
            obtain ⟨p1, p2, p, p3, p4⟩ := hgot y r' hy e
            exact ⟨p1, p2, p, p3, by rw [read_put_ne _ _ _ _ (by omega)]; exact p4⟩) hchk
        cases v with
        | atom n =>
          have e : hardCut sur k (Need.both r h t) (Noun.atom n) node pre = none := by
            rw [hardCut, if_neg hgo]
          rw [e]
          exact CutRes.none_congr S
        | cell a b =>
          have e : hardCut sur k (Need.both r h t) (Noun.cell a b) node pre =
              ((hardCut sur k h a ph.1 ph.2).bind fun X =>
                (hardCut sur k t b pt.1 pt.2).map fun Y =>
                  (⟨(r, Noun.cell a b) :: (X.own ++ Y.own), X.tops ++ Y.tops⟩ : HCut)) := by
            rw [hardCut, if_neg hgo]
            simp only [hh, Option.getD_some]
          rw [e]
          replace S : CutRes O scry st tr (HoonMap.put m r (some (Noun.cell a b))) _ rest _
              ((hardCut sur k h a ph.1 ph.2).bind fun X =>
                (hardCut sur k t b pt.1 pt.2).map fun Y => (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut)) := S
          cases hH : hardCut sur k h a ph.1 ph.2 with
          | none => rw [hH] at S; exact CutRes.none_congr S
          | some X =>
            cases hT : hardCut sur k t b pt.1 pt.2 with
            | none => rw [hH, hT] at S; exact CutRes.none_congr S
            | some Y =>
              rw [hH, hT] at S
              obtain ⟨m', e', P⟩ := CutRes.ok_iff.1 S
              show CutRes O scry st tr _ _ rest _ (some ⟨(r, Noun.cell a b) :: (X.own ++ Y.own), X.tops ++ Y.tops⟩)
              refine CutRes.ok_iff.2 ⟨m', e', ⟨P.frame, ?_, P.tops, P.gotN, P.gotO, P.chkN⟩⟩
              intro a' ha
              rcases List.mem_cons.1 ha with e0 | e0
              · subst e0; simp [flattenNeed]
              · exact P.own a' e0
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hs : sureAt node sur k with
      | none => rw [hs] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hs] at hk
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨rfl, Nat.le_refl _, ?_⟩
          intro σ O scry st tr m v rest _ _ _ _ hread _ _ _
          have e : hardCut sur k (Need.both r h t) v node pre = some ⟨[], [(node, v, Need.both r h t)]⟩ := by
            cases v <;> rw [hardCut, if_pos ⟨htop.1, htop.2, hs⟩]
          rw [e]
          exact CutRes.ok_iff.2 ⟨m, rfl, CutPost.top _ _ _ _ _ _ _ _ _ _ _ _ _ (hread (by simp))⟩
        | true =>
          rw [hs] at hk
          exact go hk (fun hc => by rw [hs] at hc; cases hc.2.2)
    · rw [if_neg htop] at hk
      exact go hk (fun hc => htop ⟨hc.1, hc.2.1⟩)

end Formalization.SkaModel.RunSpec
