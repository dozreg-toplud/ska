import lemmas.Glue.SoftContractFall

/-! # F2 `RebuildMink` from a model of what `+mink` reads (track SR1, README Gaps 38)

F2 (`Glue/SoftContractFall.lean`) asks that `+mink` computes on `rebuild np b.less x` what it computes
on `x`, fuel for fuel.  The two subjects fit the bell's sock and agree wherever the pessimized need
reads (`agree_rebuild`), so F2 is an instance of NEED-SUFFICIENCY, `NeedSuff`: `+mink` on the bell's
formula gives one result on any two subjects of the sock that agree where the need reads
(`rebuildMink_of_suff`).  Nothing in the model said what `+mink` reads; this file is that model.

* **`Twin`**: what two nouns share, position by position: a known noun, the same noun, nothing,
  or two cells.  `Holds t x y`.  `TRel t` lifts it to two results of `+mink` (both none, two
  products that `t` relates, or one and the same other tone).
* **`aiF` / `ai`**: the reads analysis, one case per case of `minkStep`, run on the formula with the
  `Twin` of the two subjects; its product is the `Twin` of the two products.  A test needs the
  same value on both sides, a `%2` / `%9` needs a known formula (it is then looked up in a table of
  calls `H` or analysed inline, `d` levels deep) or the same subject and formula; a hint that
  leaves a frame needs the same clue; a `%12` the same reference and path.  The sock's knowledge
  rides along (`Twin.known`), so a test it decides analyses one branch.
* **`ai_sound`**: if every entry of the table is checked (`tabOK`), every result of the analysis is
  sound at every fuel (one induction on the fuel: a call and a subformula both run one level down).
* **`ofNeed np k`**: the `Twin` of two subjects of the sock `k` that agree where `np` reads
  (`holds_ofNeed`).  **`needSuff_of_reads`**, **`rebuildMink_of_reads`**: F2 from the Bool
  `readsOK` (the table checked, the bell's own analysis exact).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

/-- **The two subjects agree where the need reads**: the same noun at a `%this` / `%both`, two cells
at a pair. -/
def Agree : NeedOrd → Noun → Noun → Prop
  | NeedOrd.none, _, _ => True
  | NeedOrd.this, x, y => x = y
  | NeedOrd.both _ _, x, y => x = y
  | NeedOrd.pair p q, x, y => ∃ x1 x2 y1 y2, x = C x1 x2 ∧ y = C y1 y2 ∧ Agree p x1 y1 ∧ Agree q x2 y2

/-- **NEED-SUFFICIENCY**: `+mink` on `f` gives one result, fuel for fuel, on any two subjects of the
sock `k` that agree where the need `np` reads. -/
def NeedSuff (lib : Lib) (k : Sock) (np : NeedOrd) (f : Noun) : Prop :=
  ∀ x y, Fits k x → Fits k y → Agree np x y → ∀ gul n tm, minkF lib gul n tm x f = minkF lib gul n tm y f

namespace Reads

/-- **What two nouns share**, position by position. -/
inductive Twin where
  | known : Noun → Twin
  | same : Twin
  | free : Twin
  | cell : Twin → Twin → Twin
  deriving DecidableEq, Repr

/-- `x` and `y` share what `t` says. -/
inductive Holds : Twin → Noun → Noun → Prop
  | known (d : Noun) : Holds (Twin.known d) d d
  | same (x : Noun) : Holds Twin.same x x
  | free (x y : Noun) : Holds Twin.free x y
  | cell {a b : Twin} {x1 x2 y1 y2 : Noun} : Holds a x1 y1 → Holds b x2 y2 →
      Holds (Twin.cell a b) (C x1 x2) (C y1 y2)

/-- Two results of `+mink`: both none, two products `t` relates, or one and the same other tone. -/
inductive TRel (t : Twin) : Option Tone → Option Tone → Prop
  | none : TRel t none none
  | zero {p q : Noun} : Holds t p q → TRel t (some (Tone.zero p)) (some (Tone.zero q))
  | other {u : Tone} : (∀ p, u ≠ Tone.zero p) → TRel t (some u) (some u)

/-- Two partial nouns (a slot, an edit): both none or two that `t` relates. -/
inductive ORel (t : Twin) : Option Noun → Option Noun → Prop
  | none : ORel t none none
  | some {p q : Noun} : Holds t p q → ORel t (some p) (some q)

/-- Every position is the same noun on both sides. -/
def exact : Twin → Bool
  | Twin.known _ => true
  | Twin.same => true
  | Twin.free => false
  | Twin.cell a b => exact a && exact b

/-- The one noun both sides are. -/
def knownOf : Twin → Option Noun
  | Twin.known d => some d
  | Twin.cell a b =>
    match knownOf a, knownOf b with
    | some p, some q => some (C p q)
    | _, _ => none
  | _ => none

/-- `a` says at least what `b` says (a test of `Holds a ⊆ Holds b`). -/
def le : Twin → Twin → Bool
  | _, Twin.free => true
  | Twin.known d, Twin.known e => d == e
  | Twin.known _, Twin.same => true
  | Twin.same, Twin.same => true
  | Twin.cell a b, Twin.same => exact a && exact b
  | Twin.cell a b, Twin.cell a' b' => le a a' && le b b'
  | _, _ => false

/-- What both of two `Twin`s say (the two branches of a test that is the same on both sides). -/
def join : Twin → Twin → Twin
  | Twin.cell a b, Twin.cell a' b' => Twin.cell (join a a') (join b b')
  | a, b => if a = b then a else if exact a && exact b then Twin.same else Twin.free

/-- A slot along a path (`slotAtPath`); `free` where both sides crash. -/
def slotT : List Bool → Twin → Option Twin
  | [], a => some a
  | p, Twin.known d => some ((slotAtPath d p).elim Twin.free Twin.known)
  | _ :: _, Twin.same => some Twin.same
  | _ :: _, Twin.free => none
  | false :: rest, Twin.cell a _ => slotT rest a
  | true :: rest, Twin.cell _ b => slotT rest b

/-- An edit along a path (`editAtPath`) of `t` by `v`; `free` where both sides crash. -/
def editT : List Bool → Twin → Twin → Option Twin
  | [], v, _ => some v
  | _ :: _, _, Twin.free => none
  | _ :: _, _, Twin.known (Noun.atom _) => some Twin.free
  | false :: rest, v, Twin.known (Noun.cell h t) => (editT rest v (Twin.known h)).map (Twin.cell · (Twin.known t))
  | true :: rest, v, Twin.known (Noun.cell h t) => (editT rest v (Twin.known t)).map (Twin.cell (Twin.known h) ·)
  | false :: rest, v, Twin.same => (editT rest v Twin.same).map (Twin.cell · Twin.same)
  | true :: rest, v, Twin.same => (editT rest v Twin.same).map (Twin.cell Twin.same ·)
  | false :: rest, v, Twin.cell a b => (editT rest v a).map (Twin.cell · b)
  | true :: rest, v, Twin.cell a b => (editT rest v b).map (Twin.cell a ·)

/-- `?` of `%3`. -/
def wutT : Twin → Option Twin
  | Twin.known d => some (Twin.known (wut d))
  | Twin.same => some Twin.same
  | Twin.cell _ _ => some (Twin.known (A 0))
  | Twin.free => none

/-- `+` of `%4`; `free` where both sides crash. -/
def incT : Twin → Option Twin
  | Twin.known (Noun.atom k) => some (Twin.known (A (k + 1)))
  | Twin.known (Noun.cell _ _) => some Twin.free
  | Twin.same => some Twin.same
  | Twin.cell _ _ => some Twin.free
  | Twin.free => none

/-- A table of calls: what the subjects share, the formula, what the products share. -/
abbrev Tab := List (Twin × Noun × Twin)

/-- The entry of the table for a call of `f` on subjects that share at least what `a` says. -/
def look (H : Tab) (a : Twin) (f : Noun) : Option Twin :=
  (H.find? fun e => e.2.1 == f && le a e.1).map fun e => e.2.2

/-- A call (`%2`, `%9`) on subjects that share `s` of a formula that shares `f`: a known formula is
looked up in the table, else analysed by `call`, else (`call` fails) the same subject gives the same
result; an unknown formula needs the same subject and formula. -/
def callT (H : Tab) (call : Twin → Noun → Option Twin) (s f : Twin) : Option Twin :=
  match knownOf f with
  | some g =>
    match look H s g with
    | some r => some r
    | none =>
      match call s g with
      | some r => some r
      | none => if exact s then some Twin.same else none
  | none => if exact s && exact f then some Twin.same else none

/-- **The reads analysis, one level**: one case per case of `minkStep`, in its order.  `call`
analyses the known formula of a call that the table does not have. -/
def aiF (H : Tab) (call : Twin → Noun → Option Twin) : Twin → Noun → Option Twin
  | a, Noun.cell (Noun.cell p q) c =>
      (aiF H call a (C p q)).bind fun ah => (aiF H call a c).map fun aq => Twin.cell ah aq
  | a, Noun.cell (Noun.atom 0) (Noun.atom axis) =>
      match axisPath axis with
      | none => some Twin.free
      | some path => slotT path a
  | _, Noun.cell (Noun.atom 1) k => some (Twin.known k)
  | a, Noun.cell (Noun.atom 2) (Noun.cell b c) =>
      (aiF H call a b).bind fun s => (aiF H call a c).bind fun f => callT H call s f
  | a, Noun.cell (Noun.atom 3) b => (aiF H call a b).bind wutT
  | a, Noun.cell (Noun.atom 4) b => (aiF H call a b).bind incT
  | a, Noun.cell (Noun.atom 5) (Noun.cell b c) =>
      (aiF H call a b).bind fun u => (aiF H call a c).bind fun v =>
        match knownOf u, knownOf v with
        | some x, some y => some (Twin.known (eqCode x y))
        | _, _ => if exact u && exact v then some Twin.same else none
  | a, Noun.cell (Noun.atom 6) (Noun.cell b (Noun.cell c d)) =>
      (aiF H call a b).bind fun t =>
        match knownOf t with
        | some (Noun.atom 0) => aiF H call a c
        | some (Noun.atom 1) => aiF H call a d
        | some _ => some Twin.free
        | none =>
          if exact t then (aiF H call a c).bind fun u => (aiF H call a d).map fun v => join u v
          else none
  | a, Noun.cell (Noun.atom 7) (Noun.cell b c) => (aiF H call a b).bind fun s => aiF H call s c
  | a, Noun.cell (Noun.atom 8) (Noun.cell b c) =>
      (aiF H call a b).bind fun h => aiF H call (Twin.cell h a) c
  | a, Noun.cell (Noun.atom 9) (Noun.cell (Noun.atom axis) c) =>
      (aiF H call a c).bind fun core =>
        match axisPath axis with
        | none => some Twin.free
        | some path => (slotT path core).bind fun arm => callT H call core arm
  | a, Noun.cell (Noun.atom 10) (Noun.cell (Noun.cell (Noun.atom axis) v) tgt) =>
      if axis = 0 then some Twin.free else
      (aiF H call a tgt).bind fun t => (aiF H call a v).bind fun x =>
        match axisPath axis with
        | none => some Twin.free
        | some path => editT path x t
  | a, Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom _) nx) => aiF H call a nx
  | a, Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom tag) clue) nx) =>
      (aiF H call a clue).bind fun c =>
        if stopTag tag && !exact c then none else aiF H call a nx
  | a, Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.cell _ _) clue) nx) =>
      (aiF H call a clue).bind fun _ => aiF H call a nx
  | a, Noun.cell (Noun.atom 12) (Noun.cell ref path) =>
      (aiF H call a ref).bind fun r => (aiF H call a path).bind fun p =>
        if exact r && exact p then some Twin.same else none
  | _, _ => some Twin.free

/-- **The reads analysis**, calls not in the table analysed inline `d` levels deep. -/
def ai (H : Tab) : Nat → Twin → Noun → Option Twin
  | 0 => aiF H fun _ _ => none
  | d + 1 => aiF H (ai H d)

/-- Every entry of the table is checked at depth `D`. -/
def tabOK (H : Tab) (D : Nat) : Bool :=
  H.all fun e =>
    match ai H D e.1 e.2.1 with
    | some r => le r e.2.2
    | none => false

/-- What a sock alone says of two of its nouns. -/
def ofSockC : Cape → Noun → Twin
  | Cape.yes, d => Twin.known d
  | Cape.no, _ => Twin.free
  | Cape.cell h t, d =>
    if (h.isNo && t.isNo) = true then Twin.free else
    match d with
    | Noun.cell dh dt => Twin.cell (ofSockC h dh) (ofSockC t dt)
    | Noun.atom _ => Twin.free

/-- What a sock says of one of its nouns taken twice. -/
def sameC : Cape → Noun → Twin
  | Cape.yes, d => Twin.known d
  | Cape.no, _ => Twin.same
  | Cape.cell h t, d =>
    if (h.isNo && t.isNo) = true then Twin.same else
    match d with
    | Noun.cell dh dt => Twin.cell (sameC h dh) (sameC t dt)
    | Noun.atom _ => Twin.same

/-- **What two subjects of the sock `k` that agree where `np` reads share.** -/
def ofNeed : NeedOrd → Sock → Twin
  | NeedOrd.pair p q, k => Twin.cell (ofNeed p (So.hed k)) (ofNeed q (So.tel k))
  | NeedOrd.none, Sock.mk c d => ofSockC c d
  | NeedOrd.none, Sock.void => Twin.free
  | _, Sock.mk c d => sameC c d
  | _, Sock.void => Twin.same

/-- **The test F2 is proved from**: the table checked at depth `D`, and the analysis of `f` at depth
`d` on two subjects of `k` that agree where `np` reads gives one product. -/
def readsOK (H : Tab) (D d : Nat) (np : NeedOrd) (k : Sock) (f : Noun) : Bool :=
  tabOK H D &&
    match ai H d (ofNeed np k) f with
    | some r => exact r
    | none => false

/-- The table of the bell's own call, on two subjects of its sock that agree where `np` reads. -/
def selfTab (np : NeedOrd) (b : Bell) : Tab := [(ofNeed np b.less, b.fol, Twin.same)]

/-- **F2's test at a bell** (`readsOK` with the bell's own call as the table, at depth `d`). -/
def readsSelf (d : Nat) (np : NeedOrd) (b : Bell) : Bool := readsOK (selfTab np b) d d np b.less b.fol



/-! ## Soundness of the reads analysis -/

theorem holds_exact {a : Twin} {x y : Noun} (he : exact a = true) (h : Holds a x y) : x = y := by
  induction h with
  | known => rfl
  | same => rfl
  | free => simp [exact] at he
  | cell _ _ ih1 ih2 =>
    simp only [exact, Bool.and_eq_true] at he
    rw [ih1 he.1, ih2 he.2]

theorem holds_knownOf {a : Twin} {x y : Noun} (h : Holds a x y) : ∀ {d : Noun}, knownOf a = some d → x = d ∧ y = d := by
  induction h with
  | known => intro d hk; simp only [knownOf, Option.some.injEq] at hk; subst hk; exact ⟨rfl, rfl⟩
  | same => intro d hk; simp [knownOf] at hk
  | free => intro d hk; simp [knownOf] at hk
  | @cell a b x1 x2 y1 y2 _ _ ih1 ih2 =>
    intro d hk
    simp only [knownOf] at hk
    cases ea : knownOf a with
    | none => rw [ea] at hk; simp at hk
    | some p =>
      cases eb : knownOf b with
      | none => rw [ea, eb] at hk; simp at hk
      | some q =>
        rw [ea, eb] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        obtain ⟨rfl, rfl⟩ := ih1 ea
        obtain ⟨rfl, rfl⟩ := ih2 eb
        exact ⟨rfl, rfl⟩

/-- `le` is sound. -/
theorem le_sound {a : Twin} {x y : Noun} (h : Holds a x y) : ∀ {b : Twin}, le a b = true → Holds b x y := by
  induction h with
  | known d =>
    intro b hl
    cases b with
    | known e => simp only [le, beq_iff_eq] at hl; subst hl; exact Holds.known _
    | same => exact Holds.same _
    | free => exact Holds.free _ _
    | cell _ _ => simp [le] at hl
  | same x =>
    intro b hl
    cases b with
    | same => exact Holds.same _
    | free => exact Holds.free _ _
    | known _ => simp [le] at hl
    | cell _ _ => simp [le] at hl
  | free x y =>
    intro b hl
    cases b with
    | free => exact Holds.free _ _
    | same => simp [le] at hl
    | known _ => simp [le] at hl
    | cell _ _ => simp [le] at hl
  | @cell a1 b1 x1 x2 y1 y2 h1 h2 ih1 ih2 =>
    intro b hl
    cases b with
    | same =>
      have := holds_exact (a := Twin.cell a1 b1) (by simpa [le, exact] using hl) (Holds.cell h1 h2)
      rw [this]; exact Holds.same _
    | free => exact Holds.free _ _
    | cell a' b' =>
      simp only [le, Bool.and_eq_true] at hl
      exact Holds.cell (ih1 hl.1) (ih2 hl.2)
    | known _ => simp [le] at hl

theorem holds_ite {a b : Twin} {x y : Noun} (h : Holds a x y ∨ Holds b x y) :
    Holds (if a = b then a else if (exact a && exact b) = true then Twin.same else Twin.free) x y := by
  split
  · rename_i e; subst e; exact h.elim id id
  · split
    · rename_i he
      simp only [Bool.and_eq_true] at he
      have : x = y := h.elim (holds_exact he.1) (holds_exact he.2)
      subst this
      exact Holds.same _
    · exact Holds.free _ _

/-- `join` says what both of its sides say. -/
theorem holds_join : ∀ {a b : Twin} {x y : Noun}, (Holds a x y ∨ Holds b x y) → Holds (join a b) x y
  | Twin.cell a b, Twin.cell a' b', _, _, h => by
    simp only [join]
    rcases h with h | h
    · cases h with
      | cell h1 h2 => exact Holds.cell (holds_join (Or.inl h1)) (holds_join (Or.inl h2))
    · cases h with
      | cell h1 h2 => exact Holds.cell (holds_join (Or.inr h1)) (holds_join (Or.inr h2))
  | Twin.known _, _, _, _, h => holds_ite h
  | Twin.same, _, _, _, h => holds_ite h
  | Twin.free, _, _, _, h => holds_ite h
  | Twin.cell _ _, Twin.known _, _, _, h => holds_ite h
  | Twin.cell _ _, Twin.same, _, _, h => holds_ite h
  | Twin.cell _ _, Twin.free, _, _, h => holds_ite h

theorem trel_imp {a b : Twin} (hab : ∀ p q, Holds a p q → Holds b p q) {r r' : Option Tone}
    (h : TRel a r r') : TRel b r r' := by
  cases h with
  | none => exact TRel.none
  | zero h => exact TRel.zero (hab _ _ h)
  | other hu => exact TRel.other hu

theorem tone_ne_zero_one (b : Noun) : ∀ p, Tone.one b ≠ Tone.zero p := fun _ h => Tone.noConfusion h

theorem tone_ne_zero_two (u : Trace) : ∀ p, Tone.two u ≠ Tone.zero p := fun _ h => Tone.noConfusion h

theorem trel_same_refl : ∀ (r : Option Tone), TRel Twin.same r r
  | none => TRel.none
  | some (Tone.zero p) => TRel.zero (Holds.same p)
  | some (Tone.one b) => TRel.other (tone_ne_zero_one b)
  | some (Tone.two u) => TRel.other (tone_ne_zero_two u)

theorem trel_two (t : Twin) (u : Trace) : TRel t (some (Tone.two u)) (some (Tone.two u)) :=
  TRel.other (tone_ne_zero_two u)

theorem trel_exact {a : Twin} (he : exact a = true) {r r' : Option Tone} (h : TRel a r r') : r = r' := by
  cases h with
  | none => rfl
  | zero h => rw [holds_exact he h]
  | other _ => rfl

theorem tbind_ne {u : Tone} (hu : ∀ p, u ≠ Tone.zero p) (k : Noun → Option Tone) : tbind (some u) k = some u := by
  cases u with
  | zero p => exact absurd rfl (hu p)
  | one _ => rfl
  | two _ => rfl

/-- **`?.  ?=(%0 -.x)  x`** keeps `TRel`. -/
theorem trel_tbind {a b : Twin} {k k' : Noun → Option Tone} (hk : ∀ p q, Holds a p q → TRel b (k p) (k' q))
    {r r' : Option Tone} (h : TRel a r r') : TRel b (tbind r k) (tbind r' k') := by
  cases h with
  | none => exact TRel.none
  | zero h => exact hk _ _ h
  | other hu => rw [tbind_ne hu, tbind_ne hu]; exact TRel.other hu

theorem slotT_sound : ∀ (p : List Bool) {a r : Twin} {x y : Noun}, slotT p a = some r → Holds a x y →
    ORel r (slotAtPath x p) (slotAtPath y p)
  | [], a, r, x, y, h, hh => by
    simp only [slotT, Option.some.injEq] at h
    subst h
    simp only [slotAtPath]
    exact ORel.some hh
  | b :: rest, a, r, x, y, h, hh => by
    cases hh with
    | known =>
      simp only [slotT, Option.some.injEq] at h
      subst h
      cases slotAtPath x (b :: rest) with
      | none => exact ORel.none
      | some q => exact ORel.some (Holds.known q)
    | same =>
      simp only [slotT, Option.some.injEq] at h
      subst h
      cases slotAtPath x (b :: rest) with
      | none => exact ORel.none
      | some q => exact ORel.some (Holds.same q)
    | free => simp [slotT] at h
    | cell h1 h2 =>
      cases b
      · simp only [slotT] at h
        simp only [slotAtPath]
        exact slotT_sound rest h h1
      · simp only [slotT] at h
        simp only [slotAtPath]
        exact slotT_sound rest h h2

/-- The edit of a head, as `editAtPath` makes it. -/
theorem orel_hed {r0 b : Twin} {rest : List Bool} {vx vy x1 x2 y1 y2 : Noun}
    (h : ORel r0 (editAtPath rest vx x1) (editAtPath rest vy y1)) (ht : Holds b x2 y2) :
    ORel (Twin.cell r0 b) (editAtPath (false :: rest) vx (C x1 x2)) (editAtPath (false :: rest) vy (C y1 y2)) := by
  cases e1 : editAtPath rest vx x1 <;> cases e2 : editAtPath rest vy y1 <;> rw [e1, e2] at h <;> cases h <;>
    simp only [editAtPath, e1, e2]
  · exact ORel.none
  · exact ORel.some (Holds.cell ‹_› ht)

/-- The edit of a tail, as `editAtPath` makes it. -/
theorem orel_tel {r0 a : Twin} {rest : List Bool} {vx vy x1 x2 y1 y2 : Noun}
    (h : ORel r0 (editAtPath rest vx x2) (editAtPath rest vy y2)) (hh : Holds a x1 y1) :
    ORel (Twin.cell a r0) (editAtPath (true :: rest) vx (C x1 x2)) (editAtPath (true :: rest) vy (C y1 y2)) := by
  cases e1 : editAtPath rest vx x2 <;> cases e2 : editAtPath rest vy y2 <;> rw [e1, e2] at h <;> cases h <;>
    simp only [editAtPath, e1, e2]
  · exact ORel.none
  · exact ORel.some (Holds.cell hh ‹_›)

theorem editT_sound : ∀ (p : List Bool) {v t r : Twin} {vx vy x y : Noun}, editT p v t = some r →
    Holds v vx vy → Holds t x y → ORel r (editAtPath p vx x) (editAtPath p vy y)
  | [], v, t, r, vx, vy, x, y, h, hv, _ => by
    simp only [editT, Option.some.injEq] at h
    subst h
    simp only [editAtPath]
    exact ORel.some hv
  | b :: rest, v, t, r, vx, vy, x, y, h, hv, ht => by
    cases ht with
    | free => simp [editT] at h
    | known =>
      cases x with
      | atom _ => simp only [editAtPath]; exact ORel.none
      | cell hd tl =>
        cases b
        · simp only [editT, Option.map_eq_some_iff] at h
          obtain ⟨r0, h0, rfl⟩ := h
          exact orel_hed (editT_sound rest h0 hv (Holds.known hd)) (Holds.known tl)
        · simp only [editT, Option.map_eq_some_iff] at h
          obtain ⟨r0, h0, rfl⟩ := h
          exact orel_tel (editT_sound rest h0 hv (Holds.known tl)) (Holds.known hd)
    | same =>
      cases x with
      | atom _ => simp only [editAtPath]; exact ORel.none
      | cell hd tl =>
        cases b
        · simp only [editT, Option.map_eq_some_iff] at h
          obtain ⟨r0, h0, rfl⟩ := h
          exact orel_hed (editT_sound rest h0 hv (Holds.same hd)) (Holds.same tl)
        · simp only [editT, Option.map_eq_some_iff] at h
          obtain ⟨r0, h0, rfl⟩ := h
          exact orel_tel (editT_sound rest h0 hv (Holds.same tl)) (Holds.same hd)
    | cell h1 h2 =>
      cases b
      · simp only [editT, Option.map_eq_some_iff] at h
        obtain ⟨r0, h0, rfl⟩ := h
        exact orel_hed (editT_sound rest h0 hv h1) h2
      · simp only [editT, Option.map_eq_some_iff] at h
        obtain ⟨r0, h0, rfl⟩ := h
        exact orel_tel (editT_sound rest h0 hv h2) h1

section Step
variable {lib : Lib} {gul : Noun}

/-- What the analysis claims of a formula at a fuel. -/
def Sound (lib : Lib) (gul : Noun) (n : Nat) (a : Twin) (f : Noun) (r : Twin) : Prop :=
  ∀ x y tm, Holds a x y → TRel r (minkF lib gul n tm x f) (minkF lib gul n tm y f)

theorem callT_sound {H : Tab} {call : Twin → Noun → Option Twin} {n : Nat}
    (hC : ∀ a f r, call a f = some r → Sound lib gul n a f r)
    (hH : ∀ e ∈ H, Sound lib gul n e.1 e.2.1 e.2.2) {s f r : Twin} (h : callT H call s f = some r)
    {s1 s2 f1 f2 : Noun} (hs : Holds s s1 s2) (hf : Holds f f1 f2) (tm : Trace) :
    TRel r (minkF lib gul n tm s1 f1) (minkF lib gul n tm s2 f2) := by
  unfold callT at h
  cases e : knownOf f with
  | some g =>
    simp only [e] at h
    obtain ⟨e1, e2⟩ := holds_knownOf hf e
    rw [e1, e2]
    cases el : look H s g with
    | some r' =>
      simp only [el, Option.some.injEq] at h
      subst h
      unfold look at el
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp el
      have hm := List.mem_of_find?_eq_some he'
      have hp := List.find?_some he'
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have := hH e' hm s1 s2 tm (le_sound hs hp.2)
      rw [hp.1] at this
      exact this
    | none =>
      simp only [el] at h
      cases ec : call s g with
      | some r' =>
        simp only [ec, Option.some.injEq] at h
        subst h
        exact hC s g r' ec s1 s2 tm hs
      | none =>
        simp only [ec] at h
        split at h
        · rename_i hx
          simp only [Option.some.injEq] at h
          subst h
          rw [holds_exact hx hs]
          exact trel_same_refl _
        · cases h
  | none =>
    simp only [e] at h
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true] at hx
      simp only [Option.some.injEq] at h
      subst h
      rw [holds_exact hx.1 hs, holds_exact hx.2 hf]
      exact trel_same_refl _
    · cases h

/-- **One level of the analysis is sound**: from the soundness of its subformulas, of `call` and of
the table one level down. -/
theorem aiF_step {n : Nat} {H : Tab} {call : Twin → Noun → Option Twin}
    (hS : ∀ a f r, aiF H call a f = some r → Sound lib gul n a f r)
    (hC : ∀ a f r, call a f = some r → Sound lib gul n a f r)
    (hH : ∀ e ∈ H, Sound lib gul n e.1 e.2.1 e.2.2) :
    ∀ a f r, aiF H call a f = some r → Sound lib gul (n + 1) a f r := by
  intro a f r h x y tm hxy
  simp only [minkF]
  unfold minkStep
  split
  · -- `[[p q] c]`
    simp only [aiF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ah, h1, aq, h2, rfl⟩ := h
    exact trel_tbind (fun ph ph' hph => trel_tbind (fun pt pt' hpt => TRel.zero (Holds.cell hph hpt))
      (hS _ _ _ h2 x y tm hxy)) (hS _ _ _ h1 x y tm hxy)
  · -- `[0 axis]`
    rename_i axis
    simp only [aiF] at h
    unfold slot?
    cases ep : axisPath axis with
    | none => exact trel_two _ _
    | some path =>
      rw [ep] at h
      have hs := slotT_sound path h hxy
      simp only
      generalize slotAtPath x path = o1 at hs ⊢
      generalize slotAtPath y path = o2 at hs ⊢
      cases hs with
      | none => exact trel_two _ _
      | some hpq => exact TRel.zero hpq
  · -- `[1 k]`
    rename_i k
    simp only [aiF, Option.some.injEq] at h
    subst h
    exact TRel.zero (Holds.known k)
  · -- `[2 b c]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨s, h1, g, h2, h3⟩ := h
    exact trel_tbind (fun s1 s2 hs => trel_tbind (fun f1 f2 hf => callT_sound hC hH h3 hs hf tm)
      (hS _ _ _ h2 x y tm hxy)) (hS _ _ _ h1 x y tm hxy)
  · -- `[3 b]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    refine trel_tbind (fun p q hpq => ?_) (hS _ _ _ h1 x y tm hxy)
    cases hpq with
    | known => simp only [wutT, Option.some.injEq] at h2; subst h2; exact TRel.zero (Holds.known _)
    | same => simp only [wutT, Option.some.injEq] at h2; subst h2; exact TRel.zero (Holds.same _)
    | cell _ _ => simp only [wutT, Option.some.injEq] at h2; subst h2; exact TRel.zero (Holds.known _)
    | free => simp [wutT] at h2
  · -- `[4 b]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    refine trel_tbind (fun p q hpq => ?_) (hS _ _ _ h1 x y tm hxy)
    cases hpq with
    | known =>
      cases p with
      | atom k => simp only [incT, Option.some.injEq] at h2; subst h2; exact TRel.zero (Holds.known _)
      | cell _ _ => exact trel_two _ _
    | same =>
      simp only [incT, Option.some.injEq] at h2; subst h2
      cases p with
      | atom _ => exact TRel.zero (Holds.same _)
      | cell _ _ => exact trel_two _ _
    | cell _ _ => exact trel_two _ _
    | free => simp [incT] at h2
  · -- `[5 b c]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, v, h2, h3⟩ := h
    refine trel_tbind (fun p1 q1 h1' => trel_tbind (fun p2 q2 h2' => ?_) (hS _ _ _ h2 x y tm hxy))
      (hS _ _ _ h1 x y tm hxy)
    cases eu : knownOf u with
    | some du =>
      cases ev : knownOf v with
      | some dv =>
        simp only [eu, ev, Option.some.injEq] at h3
        subst h3
        obtain ⟨rfl, rfl⟩ := holds_knownOf h1' eu
        obtain ⟨rfl, rfl⟩ := holds_knownOf h2' ev
        exact TRel.zero (Holds.known _)
      | none =>
        simp only [eu, ev] at h3
        split at h3
        · rename_i hx
          simp only [Bool.and_eq_true] at hx
          simp only [Option.some.injEq] at h3
          subst h3
          rw [holds_exact hx.1 h1', holds_exact hx.2 h2']
          exact TRel.zero (Holds.same _)
        · cases h3
    | none =>
      simp only [eu] at h3
      split at h3
      · rename_i hx
        simp only [Bool.and_eq_true] at hx
        simp only [Option.some.injEq] at h3
        subst h3
        rw [holds_exact hx.1 h1', holds_exact hx.2 h2']
        exact TRel.zero (Holds.same _)
      · cases h3
  · -- `[6 b c d]`
    rename_i b c d
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    refine trel_tbind (fun t1 t2 ht => ?_) (hS _ _ _ h1 x y tm hxy)
    cases ek : knownOf t with
    | some v =>
      obtain ⟨e1, e2⟩ := holds_knownOf ht ek
      rw [e1, e2]
      simp only [ek] at h2
      split
      · first | exact hS _ _ _ h2 x y tm hxy | (simp only at h2; exact hS _ _ _ h2 x y tm hxy)
      · first | exact hS _ _ _ h2 x y tm hxy | (simp only at h2; exact hS _ _ _ h2 x y tm hxy)
      · exact trel_two _ _
    | none =>
      simp only [ek] at h2
      split at h2
      · rename_i hx
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h2
        obtain ⟨u, hu, w, hw, rfl⟩ := h2
        rw [holds_exact hx ht]
        split
        · exact trel_imp (fun p q hp => holds_join (Or.inl hp)) (hS _ _ _ hu x y tm hxy)
        · exact trel_imp (fun p q hp => holds_join (Or.inr hp)) (hS _ _ _ hw x y tm hxy)
        · exact trel_two _ _
      · cases h2
  · -- `[7 b c]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨s, h1, h2⟩ := h
    exact trel_tbind (fun s1 s2 hs => hS _ _ _ h2 s1 s2 tm hs) (hS _ _ _ h1 x y tm hxy)
  · -- `[8 b c]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨s, h1, h2⟩ := h
    exact trel_tbind (fun p1 p2 hp => hS _ _ _ h2 (C p1 x) (C p2 y) tm (Holds.cell hp hxy))
      (hS _ _ _ h1 x y tm hxy)
  · -- `[9 axis c]`
    rename_i axis c
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨core, h1, h2⟩ := h
    refine trel_tbind (fun c1 c2 hc => ?_) (hS _ _ _ h1 x y tm hxy)
    unfold slot?
    cases ep : axisPath axis with
    | none => exact trel_two _ _
    | some path =>
      rw [ep] at h2
      simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨arm, h3, h4⟩ := h2
      have hs := slotT_sound path h3 hc
      simp only
      generalize slotAtPath c1 path = o1 at hs ⊢
      generalize slotAtPath c2 path = o2 at hs ⊢
      cases hs with
      | none => exact trel_two _ _
      | some hpq => exact callT_sound hC hH h4 hc hpq tm
  · -- `[10 [axis v] tgt]`
    rename_i axis v tgt
    simp only [aiF] at h
    split
    · exact trel_two _ _
    · rename_i h0
      rw [if_neg h0] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t, h1, w, h2, h3⟩ := h
      refine trel_tbind (fun t1 t2 ht => trel_tbind (fun w1 w2 hw => ?_) (hS _ _ _ h2 x y tm hxy))
        (hS _ _ _ h1 x y tm hxy)
      unfold edit?
      cases ep : axisPath axis with
      | none => exact trel_two _ _
      | some path =>
        rw [ep] at h3
        have he := editT_sound path h3 hw ht
        simp only
        generalize editAtPath path w1 t1 = o1 at he ⊢
        generalize editAtPath path w2 t2 = o2 at he ⊢
        cases he with
        | none => exact trel_two _ _
        | some hpq => exact TRel.zero hpq
  · -- `[11 tag nx]`
    simp only [aiF] at h
    exact trel_tbind (fun p q hpq => TRel.zero hpq) (hS _ _ _ h x y tm hxy)
  · -- `[11 [tag clue] nx]`
    rename_i tag clue nx
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨c, h1, h2⟩ := h
    split at h2
    · cases h2
    · rename_i hn
      refine trel_tbind (fun c1 c2 hc => ?_) (hS _ _ _ h1 x y tm hxy)
      have htr : (if stopTag tag = true then (tag, c1) :: tm else tm) =
          (if stopTag tag = true then (tag, c2) :: tm else tm) := by
        cases hst : stopTag tag
        · rfl
        · rw [hst] at hn
          have hx : exact c = true := by simpa using hn
          simp only [if_true]
          rw [holds_exact hx hc]
      rw [htr]
      exact trel_tbind (fun p q hpq => TRel.zero hpq) (hS _ _ _ h2 x y _ hxy)
  · -- `[11 [[_ _] clue] nx]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨c, h1, h2⟩ := h
    exact trel_tbind (fun _ _ _ => trel_tbind (fun p q hpq => TRel.zero hpq) (hS _ _ _ h2 x y tm hxy))
      (hS _ _ _ h1 x y tm hxy)
  · -- `[12 ref path]`
    simp only [aiF, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, v, h2, h3⟩ := h
    split at h3
    · rename_i hx
      simp only [Bool.and_eq_true] at hx
      simp only [Option.some.injEq] at h3
      subst h3
      refine trel_tbind (fun r1 r2 hr => trel_tbind (fun p1 p2 hp => ?_) (hS _ _ _ h2 x y tm hxy))
        (hS _ _ _ h1 x y tm hxy)
      rw [holds_exact hx.1 hr, holds_exact hx.2 hp]
      exact trel_same_refl _
    · cases h3
  · -- every other formula: `[%2 trace]` on both sides
    exact trel_two _ _

/-- **THE READS ANALYSIS IS SOUND** at every fuel, when its table is checked. -/
theorem ai_sound {H : Tab} {D : Nat} (hT : tabOK H D = true) (lib : Lib) (gul : Noun) :
    ∀ n d a f r, ai H d a f = some r → Sound lib gul n a f r := by
  intro n
  induction n with
  | zero => intro d a f r _ x y tm _; exact TRel.none
  | succ n ih =>
    have hH : ∀ e ∈ H, Sound lib gul n e.1 e.2.1 e.2.2 := by
      intro e he x y tm hxy
      have := List.all_eq_true.mp hT e he
      cases e' : ai H D e.1 e.2.1 with
      | none => rw [e'] at this; cases this
      | some r0 =>
        rw [e'] at this
        exact trel_imp (fun p q hp => le_sound hp this) (ih D _ _ _ e' x y tm hxy)
    intro d
    cases d with
    | zero => exact aiF_step (ih 0) (fun _ _ _ h => by cases h) hH
    | succ d => exact aiF_step (ih (d + 1)) (ih d) hH

end Step

/-! ## The subjects of a sock that agree where a need reads -/

theorem holds_ofSockC : ∀ (c : Cape) (d : Noun) {x y : Noun}, FitsCape c d x → FitsCape c d y →
    Holds (ofSockC c d) x y
  | Cape.yes, _, _, _, hx, hy => by
    simp only [FitsCape] at hx hy
    subst hx hy
    exact Holds.known _
  | Cape.no, _, _, _, _, _ => Holds.free _ _
  | Cape.cell h t, d, x, y, hx, hy => by
    simp only [ofSockC]
    split
    · exact Holds.free _ _
    · rename_i hn
      rcases hx with hx | ⟨dh, dt, xh, xt, rfl, rfl, hxh, hxt⟩
      · exact absurd hx hn
      rcases hy with hy | ⟨dh', dt', yh, yt, e, rfl, hyh, hyt⟩
      · exact absurd hy hn
      cases e
      exact Holds.cell (holds_ofSockC h dh hxh hyh) (holds_ofSockC t dt hxt hyt)

theorem holds_sameC : ∀ (c : Cape) (d : Noun) {x : Noun}, FitsCape c d x → Holds (sameC c d) x x
  | Cape.yes, _, _, hx => by
    simp only [FitsCape] at hx
    subst hx
    exact Holds.known _
  | Cape.no, _, _, _ => Holds.same _
  | Cape.cell h t, d, x, hx => by
    simp only [sameC]
    split
    · exact Holds.same _
    · rename_i hn
      rcases hx with hx | ⟨dh, dt, xh, xt, rfl, rfl, hxh, hxt⟩
      · exact absurd hx hn
      exact Holds.cell (holds_sameC h dh hxh) (holds_sameC t dt hxt)

/-- **`ofNeed` holds of two subjects of the sock that agree where the need reads.** -/
theorem holds_ofNeed : ∀ (np : NeedOrd) (k : Sock) {x y : Noun}, Fits k x → Fits k y → Agree np x y →
    Holds (ofNeed np k) x y
  | NeedOrd.pair p q, k, _, _, hx, hy, ⟨x1, x2, y1, y2, e1, e2, h1, h2⟩ => by
    subst e1 e2
    exact Holds.cell (holds_ofNeed p _ (hed_fits hx) (hed_fits hy) h1)
      (holds_ofNeed q _ (tel_fits hx) (tel_fits hy) h2)
  | NeedOrd.none, Sock.mk c d, _, _, hx, hy, _ => holds_ofSockC c d hx hy
  | NeedOrd.none, Sock.void, _, _, hx, _, _ => hx.elim
  | NeedOrd.this, Sock.mk c d, _, _, hx, _, e => by
    have e' : _ = _ := e
    subst e'
    exact holds_sameC c d hx
  | NeedOrd.this, Sock.void, _, _, hx, _, _ => hx.elim
  | NeedOrd.both _ _, Sock.mk c d, _, _, hx, _, e => by
    have e' : _ = _ := e
    subst e'
    exact holds_sameC c d hx
  | NeedOrd.both _ _, Sock.void, _, _, hx, _, _ => hx.elim

/-- **NEED-SUFFICIENCY FROM THE READS ANALYSIS.** -/
theorem needSuff_of_reads {H : Tab} {D d : Nat} {np : NeedOrd} {k : Sock} {f : Noun}
    (h : readsOK H D d np k f = true) (lib : Lib) : NeedSuff lib k np f := by
  simp only [readsOK, Bool.and_eq_true] at h
  obtain ⟨hT, h2⟩ := h
  cases e : ai H d (ofNeed np k) f with
  | none => rw [e] at h2; cases h2
  | some r =>
    rw [e] at h2
    intro x y hx hy hag gul n tm
    exact trel_exact h2 (ai_sound hT lib gul n d _ f r e x y tm (holds_ofNeed np k hx hy hag))

end Reads

/-- **The rebuilt subject agrees with the subject where the need reads.** -/
theorem agree_rebuild : ∀ (np : NeedOrd) (k : Sock) (x : Noun), (split np x).isSome → Agree np (rebuild np k x) x
  | NeedOrd.none, _, _, _ => trivial
  | NeedOrd.this, _, _, _ => rfl
  | NeedOrd.both _ _, _, Noun.cell _ _, _ => rfl
  | NeedOrd.both _ _, _, Noun.atom _, hs => by simp [split] at hs
  | NeedOrd.pair p q, k, Noun.cell h t, hs => by
    have hp : (split p h).isSome := by
      cases e : split p h <;> simp_all [split]
    have hq : (split q t).isSome := by
      cases e : split q t <;> simp_all [split]
    exact ⟨_, _, h, t, rfl, rfl, agree_rebuild p _ h hp, agree_rebuild q _ t hq⟩
  | NeedOrd.pair _ _, _, Noun.atom _, hs => by simp [split] at hs

/-- **F2 from need-sufficiency.** -/
theorem rebuildMink_of_suff {lib : Lib} {b : Bell} {np0 np : NeedOrd} (hS : NeedSuff lib b.less np b.fol) :
    RebuildMink lib b np0 np := fun x hx _ hs gul n tm =>
  hS _ _ (fits_rebuild np b.less x hx hs) hx (agree_rebuild np b.less x hs) gul n tm

/-- **F2 FROM THE READS ANALYSIS**: the Bool `readsOK` at the bell's sock, formula and the need. -/
theorem rebuildMink_of_reads {lib : Lib} {b : Bell} {np0 np : NeedOrd} {H : Reads.Tab} {D d : Nat}
    (h : Reads.readsOK H D d np b.less b.fol = true) : RebuildMink lib b np0 np :=
  rebuildMink_of_suff (Reads.needSuff_of_reads h lib)

/-- **F2 AT A BELL FROM ITS OWN TABLE**: what F2 asks becomes the Bool `readsSelf d np b` (kind M, a
computation; EXECUTED true on the two live falls, `Glue/SoftRebuildCheck.lean`). -/
theorem rebuildMink_of_readsSelf {lib : Lib} {b : Bell} {np0 np : NeedOrd} {d : Nat}
    (h : Reads.readsSelf d np b = true) : RebuildMink lib b np0 np :=
  rebuildMink_of_reads h

#check @Agree
#check @NeedSuff
#check @Reads.Twin
#check @Reads.Holds
#check @Reads.TRel
#check @Reads.aiF
#check @Reads.ai
#check @Reads.tabOK
#check @Reads.ofNeed
#check @Reads.readsOK
#check @Reads.aiF_step
#check @Reads.ai_sound
#check @Reads.holds_ofNeed
#check @Reads.needSuff_of_reads
#check @agree_rebuild
#check @rebuildMink_of_suff
#check @rebuildMink_of_reads
#print axioms Reads.ai_sound
#check @Reads.readsSelf
#check @rebuildMink_of_readsSelf
#print axioms rebuildMink_of_reads
#print axioms rebuildMink_of_readsSelf

end Glue
end SkaModel
end Formalization
