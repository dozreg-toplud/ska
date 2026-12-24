import lemmas.Link.Mold.OptOnce
import lemmas.Ska.OptTrimGuard
import lemmas.Ska.OptAliasLti
import lemmas.Compiler.TreapKey

/-!
# `+trim-trace-hints` at the data structures of the Hoon (track TRM, run one, 2026-12-24)

The driver's pass is `Opt.trimGuard` (`lemmas/Ska/OptTrimGuard.lean`, over `lemmas/Ska/OptTrim.lean` and
`OptTrimCheck.lean`).  It keeps the unsafe keys as a test `Uns = TKey → Bool`, the counted open keys as a function
`Cnt = TKey → Nat`, the opened keys as a list and the stacks of the bracket check as a function.  The Hoon
(`desk/lib/nock-compilation.hoon` 9263..9406) keeps `(set key)`, `(map key @ud)`, `(map @uwoo (map key @ud))` and
`(map @uwoo (list (unit key)))`, with `key` a tagged noun.  The twin here is on those:

* `tkeyNoun`, the instance `Ana.TKey Opt.TKey`: `key` as a noun (`[%clue n p]`, `[%defer bell v f]`, `[%konst n f]`).
* sets `KSet = FinMap Opt.TKey Unit`, counts `KCnt = FinMap Opt.TKey Nat` (the driver's treap at that key class),
  `KOut = TreapMap mugF KCnt`, `KStk = TreapMap mugF (List (Option Opt.TKey))`.
* `unoT` (`+uno:by` with a merge that does not read the key), `keysT` (`+key:by`), `uniT` (`+uni:in`).
* the walk in the shape of the Nock: the trap over `topo` (`walkK`) and the trap over a body (`bodyK`), which ends in
  the walk of the rest of `topo`, so it takes that walk as a function; the join rule (`ruleT`, the `+rep:by` over the
  open counts with `+levy` over the predecessors' maps), `openedT`, the bracket check (`framesT`, `jumpsK`, `nestedK`,
  with `+get-jmps` as the Nock answers at `%lti`: `getJmpsH`), `trimRunT`.
* **`trimGuardT`** and **`trimGuardT_eq : Opt.NoLti b → trimGuardT b topo rev = Opt.trimGuard b topo rev`**.

The one side condition is the existing `Opt.NoLti` (no block ends in `%lti`; the mold `termin` of the Hoon has no
such case), for the `+get-jmps` inlined in the bracket check.  The join rule reads only the keys of the map `open`
where the model reads the keys of positive count: that the walk's maps never hold a count `0` is a part of the
relation `KRC`, kept by every step from the empty `out` (it is no hypothesis).

Nothing here is a link; the statements are about the model only.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana Compiler

/-! ## The key as a noun -/

/-- `key` of `+trim-trace-hints` as a noun: `[%clue hint reg]`, `[%defer a v f]`, `[%konst n f]`. -/
def tkeyNoun : Opt.TKey → Noun
  | Opt.TKey.clue h r => C (A 1702194275) (C (A h) (A r))
  | Opt.TKey.defer a v f => C (A 491327481188) (C a.toNoun (C (listNoun A v) f))
  | Opt.TKey.konst n f => C (A 500152823659) (C n f)

theorem listNounA_inj : ∀ a b : List Nat, listNoun A a = listNoun A b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listNoun] at h
  | _ :: _, [], h => by simp [listNoun] at h
  | x :: a, y :: b, h => by
    simp only [listNoun, Noun.cell.injEq, Noun.atom.injEq] at h
    rw [h.1, listNounA_inj a b h.2]

theorem tkeyNoun_inj : ∀ a b : Opt.TKey, tkeyNoun a = tkeyNoun b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [tkeyNoun, Noun.cell.injEq, Noun.atom.injEq] at h <;>
    first
    | (obtain ⟨_, h1, h2⟩ := h; subst h1; subst h2; rfl)
    | (obtain ⟨_, h1, h2, h3⟩ := h
       have e1 := Ana.TKey.enc_inj (κ := Bell) _ _ h1
       have e2 := listNounA_inj _ _ h2
       subst e1; subst e2; subst h3; rfl)
    | (exact absurd h.1 (by decide))

instance tkeyTKey : Ana.TKey Opt.TKey := ⟨tkeyNoun, tkeyNoun_inj⟩

/-- `(set key)`. -/
abbrev KSet := FinMap Opt.TKey Unit
/-- `(map key @ud)`. -/
abbrev KCnt := FinMap Opt.TKey Nat
/-- `out=(map @uwoo (map key @ud))`. -/
abbrev KOut := TreapMap Hoon.mugF KCnt
/-- `stk=(map @uwoo (list (unit key)))`. -/
abbrev KStk := TreapMap Hoon.mugF (List (Option Opt.TKey))

/-- Two lists related member by member. -/
inductive KRel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : KRel2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → KRel2 R l l' → KRel2 R (a :: l) (b :: l')

noncomputable section

/-! ## Three operations of the treap that the class `Treap` does not have -/

section ops

variable {κ ν : Type}

/-- The value of `+uno:by` at one key, for a merge that does not read the key. -/
def mergeOpt (f : ν → ν → ν) : Option ν → Option ν → Option ν
  | some x, some y => some (f x y)
  | some x, none => some x
  | none, y => y

/-- `((~(uno by a) b) meg)` for a gate `meg` that returns `f v w` on `[k v w]`. -/
def unoT (f : ν → ν → ν) (a b : FinMap κ ν) : FinMap κ ν :=
  ⟨fun k => mergeOpt f (a.1 k) (b.1 k), by
    obtain ⟨la, ha⟩ := a.2
    obtain ⟨lb, hb⟩ := b.2
    refine ⟨la ++ lb, fun k h => ?_⟩
    have h : mergeOpt f (a.1 k) (b.1 k) ≠ none := h
    rw [List.mem_append]
    cases ea : a.1 k with
    | some x => exact Or.inl (ha k (fun e => by simp [ea] at e))
    | none =>
      cases eb : b.1 k with
      | some y => exact Or.inr (hb k (fun e => by simp [eb] at e))
      | none => rw [ea, eb] at h; exact absurd rfl h⟩

/-- `~(key by m)`. -/
def keysT (m : FinMap κ ν) : FinMap κ Unit :=
  ⟨fun k => (m.1 k).map fun _ => (), by
    obtain ⟨l, hl⟩ := m.2
    exact ⟨l, fun k h => hl k fun e => h (by show Option.map (fun _ => ()) (m.1 k) = none; rw [e]; rfl)⟩⟩

/-- `(~(uni in a) b)`. -/
def uniT (a b : FinMap κ Unit) : FinMap κ Unit :=
  ⟨fun k => (a.1 k).orElse fun _ => b.1 k, by
    obtain ⟨la, ha⟩ := a.2
    obtain ⟨lb, hb⟩ := b.2
    refine ⟨la ++ lb, fun k h => ?_⟩
    have h : ((a.1 k).orElse fun _ => b.1 k) ≠ none := h
    rw [List.mem_append]
    cases ea : a.1 k with
    | some x => exact Or.inl (ha k (fun e => by simp [ea] at e))
    | none => exact Or.inr (hb k fun eb => h (by rw [ea, eb]; rfl))⟩

variable [DecidableEq κ] [Ana.TKey κ]

theorem get_unoT (f : ν → ν → ν) (a b : FinMap κ ν) (k : κ) :
    Treap.get (unoT f a b) k = mergeOpt f (Treap.get a k) (Treap.get b k) := rfl

theorem get_keysT (m : FinMap κ ν) (k : κ) : Treap.get (keysT m) k = (Treap.get m k).map fun _ => () := rfl

theorem has_keysT (m : FinMap κ ν) (k : κ) : Treap.has (keysT m) k = (Treap.get m k).isSome := by
  unfold Treap.has
  rw [get_keysT]
  cases Treap.get m k <;> rfl

theorem get_uniT (a b : FinMap κ Unit) (k : κ) :
    Treap.get (uniT a b) k = (Treap.get a k).orElse fun _ => Treap.get b k := rfl

theorem has_uniT (a b : FinMap κ Unit) (k : κ) : Treap.has (uniT a b) k = (Treap.has a k || Treap.has b k) := by
  unfold Treap.has
  rw [get_uniT]
  cases Treap.get a k <;> simp

end ops

/-- A fold that adds members: the members of the result. -/
theorem foldl_mem_iff {σ α κ : Type} (M : σ → κ → Prop) (f : σ → α → σ) (P : α → κ → Prop)
    (hf : ∀ s a k, M (f s a) k ↔ M s k ∨ P a k) :
    ∀ (l : List α) (s : σ) (k : κ), M (l.foldl f s) k ↔ M s k ∨ ∃ a ∈ l, P a k
  | [], s, k => by simp
  | a :: l, s, k => by
    rw [List.foldl_cons, foldl_mem_iff M f P hf l (f s a) k, hf]
    constructor
    · rintro ((h | h) | ⟨a', h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ h1, h2⟩
    · rintro (h | ⟨a', h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨a', h1, h2⟩

/-! ## The walk that makes `unsafe` -/

/-- `(~(gut by m) k 0)`. -/
def kcntAt (m : KCnt) (k : Opt.TKey) : Nat := (Treap.get m k).getD 0

/-- The gate of the `+turn` over the predecessors: `(~(gut by out) p *(map key @ud))`. -/
def preOneT (out : KOut) (p : Nat) : KCnt := (HoonMap.get out p).getD Treap.empty

/-- The gate of the `+roll` over `pre`: `((~(uno by acc) m) max)`. -/
def joinT (m acc : KCnt) : KCnt := unoT max acc m

/-- `open` at the start of a block: the `+roll`. -/
def openT (pre : List KCnt) : KCnt := pre.foldl (fun acc m => joinT m acc) Treap.empty

/-- The gate of the `+rep:by` of the join rule: a key whose count is not that of every predecessor's map. -/
def ruleStepT (pre : List KCnt) (k : Opt.TKey) (n : Nat) (acc : KSet) : KSet :=
  if pre.all (fun m => decide (n = kcntAt m k)) = true then acc else Treap.ins acc k

/-- The join rule: `+rep:by` over `open`. -/
def ruleT (pre : List KCnt) (opn : KCnt) (uns : KSet) : KSet :=
  (Treap.rap opn).foldl (fun acc p => ruleStepT pre p.1 p.2 acc) uns

/-- `(~(uni in unsafe) ~(key by open))`. -/
def addT (uns : KSet) (opn : KCnt) : KSet := uniT uns (keysT opn)

/-- The trap over the body of a block.  At the end of the body it makes the step of the terminator and goes on
with the walk of the rest of `topo` (`walk`, at the new `out` and `unsafe`), as the Nock does. -/
def bodyK (walk : KOut → KSet → Option KSet) (fin : Termin) (o : Nat) (out : KOut) :
    List Pole → KCnt → KSet → Option KSet
  | [], opn, uns => walk (HoonMap.put out o opn) (if finQuiet fin = true then uns else addT uns opn)
  | op :: body, opn, uns =>
    match traceKey op with
    | some (true, k) => bodyK walk fin o out body (Treap.put opn k (kcntAt opn k + 1)) uns
    | some (false, k) =>
      bodyK walk fin o out body
        (if kcntAt opn k ≤ 1 then Treap.del opn k else Treap.put opn k (kcntAt opn k - 1))
        (if kcntAt opn k = 0 then Treap.ins uns k else uns)
    | none =>
      if notCrashing op = true then bodyK walk fin o out body opn uns
      else bodyK walk fin o out body opn (addT uns opn)

/-- The trap over `topo`. -/
def walkK (bl : BlM) (rev : RevM) : List Nat → KOut → KSet → Option KSet
  | [], _, uns => some uns
  | o :: topo, out, uns => (HoonMap.get bl o).bind fun b =>
      bodyK (walkK bl rev topo) b.fin o out b.body (openT ((getJa rev o).map (preOneT out)))
        (ruleT ((getJa rev o).map (preOneT out)) (openT ((getJa rev o).map (preOneT out))) uns)

/-! ## `opened` -/

/-- The gate of the `+roll` over a body. -/
def openedOpT (op : Pole) (acc : KSet) : KSet :=
  match traceKey op with
  | some (true, k) => Treap.ins acc k
  | _ => acc

/-- The gate of the `+rep:by` over the blocks, at one block. -/
def openedBlkT (b : Blob) (acc : KSet) : KSet := b.body.foldl (fun acc op => openedOpT op acc) acc

/-- The same gate at a label. -/
def openedStepT (bl : BlM) (o : Nat) (acc : KSet) : KSet :=
  match HoonMap.get bl o with
  | some b => openedBlkT b acc
  | none => acc

/-- `opened`. -/
def openedT (bl : BlM) : KSet := (HoonMapKeys.keys bl).foldl (fun acc o => openedStepT bl o acc) Treap.empty

/-! ## The bracket check and the result -/

/-- `drop`: the hints that go, by key. -/
def trimDropT (uns opened : KSet) (k : Opt.TKey) : Bool := !Treap.has uns k && Treap.has opened k

/-- The gate of the `+skip`. -/
def dropOpT (uns opened : KSet) (op : Pole) : Bool :=
  match traceKey op with
  | some (_, k) => trimDropT uns opened k
  | none => false

/-- The frame of an op that is no trace hint: a `%hdp` / `%hde` of `%hunk`, `%hand`, `%lose`. -/
def frameNoKey : Pole → Option (Bool × Option Opt.TKey)
  | Pole.hdp n _ _ => if n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose then some (true, none) else none
  | Pole.hde n _ _ => if n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose then some (false, none) else none
  | _ => none

/-- `frame`: whether the op opens a frame, and the frame: the key of a hint that goes, `~` for any other. -/
def frameT (uns opened : KSet) (op : Pole) : Option (Bool × Option Opt.TKey) :=
  match traceKey op with
  | some (o, k) => some (o, if trimDropT uns opened k = true then some k else none)
  | none => frameNoKey op

/-- The trap over a body that makes `end`: the frames open behind the body, `~` where an epilogue does not find
its frame on top. -/
def framesT (uns opened : KSet) : List Pole → List (Option Opt.TKey) → Option (List (Option Opt.TKey))
  | [], g => some g
  | op :: body, g =>
    match frameT uns opened op with
    | none => framesT uns opened body g
    | some (true, k) => framesT uns opened body (k :: g)
    | some (false, k) =>
      match g with
      | i :: t => if i = k then framesT uns opened body t else none
      | [] => none

/-- The trap over the jumps of a block; at their end it goes on with the walk of the rest of `topo` (`walk`). -/
def jumpsK (walk : KStk → Bool) (e : List (Option Opt.TKey)) : List Jmp → KStk → Bool
  | [], stk => walk stk
  | j :: js, stk =>
    match HoonMap.get stk j.there with
    | none => jumpsK walk e js (HoonMap.put stk j.there e)
    | some had => if had = e then jumpsK walk e js stk else false

/-- `nested`: the trap over `topo`. -/
def nestedK (uns opened : KSet) (bl : BlM) : List Nat → KStk → Bool
  | [], _ => true
  | o :: topo, stk =>
    match HoonMap.get stk o with
    | none => nestedK uns opened bl topo stk
    | some top =>
      match HoonMap.get bl o with
      | none => false
      | some b =>
        match framesT uns opened b.body top with
        | none => false
        | some e => jumpsK (nestedK uns opened bl topo) e (getJmpsH b.fin) stk

/-- The gate of the `+run:by`. -/
def trimBlobT (uns opened : KSet) (b : Blob) : Blob :=
  { b with body := b.body.filter fun op => !dropOpT uns opened op }

/-- One step of the model's fold that stands for `+run:by`. -/
def runStepT (F : Blob → Blob) (bl : BlM) (acc : BlM) (o : Nat) : BlM :=
  match HoonMap.get bl o with
  | some b => HoonMap.put acc o (F b)
  | none => acc

/-- `+run:by`: every block with the body skipped. -/
def trimRunT (bl : BlM) (uns opened : KSet) : BlM :=
  (MapKeys.keys bl).foldl (runStepT (trimBlobT uns opened) bl) bl

/-- **`+trim-trace-hints` at the data structures of the Hoon.** -/
def trimGuardT (bl : BlM) (topo : List Nat) (rev : RevM) : Option BlM :=
  (walkK bl rev topo HoonMap.empty Treap.empty).map fun uns =>
    if nestedK uns (openedT bl) bl topo (HoonMap.put HoonMap.empty 0 []) = true then trimRunT bl uns (openedT bl)
    else bl

/-! ## The relations to the model's values -/

/-- A set of keys and a test with the same members. -/
def KRU (s : KSet) (u : Uns) : Prop := ∀ k, u k = Treap.has s k

/-- A map of counts and the model's counts: the same count at every key (an absent key counts `0`), and the map
holds no `0`. -/
def KRC (m : KCnt) (c : Cnt) : Prop := (∀ k, c k = kcntAt m k) ∧ ∀ k, Treap.get m k ≠ some 0

/-- `out`. -/
def KRO (out : KOut) (out' : TreapMap Hoon.mugF Cnt) : Prop :=
  ∀ p, OptRel KRC (HoonMap.get out p) (HoonMap.get out' p)

/-- `stk`. -/
def KRS (stk : KStk) (f : Stk) : Prop := ∀ o, HoonMap.get stk o = f o

theorem cntAt_put (m : KCnt) (k : Opt.TKey) (v : Nat) (k' : Opt.TKey) :
    kcntAt (Treap.put m k v) k' = if k' = k then v else kcntAt m k' := by
  unfold kcntAt
  rw [Treap.get_put]
  split <;> rfl

theorem cntAt_del (m : KCnt) (k k' : Opt.TKey) :
    kcntAt (Treap.del m k) k' = if k' = k then 0 else kcntAt m k' := by
  unfold kcntAt
  rw [Treap.get_del]
  split <;> rfl

theorem KRU.empty : KRU Treap.empty (fun _ => false) := fun _ => rfl

theorem KRU.ins {s : KSet} {u : Uns} (h : KRU s u) (k : Opt.TKey) : KRU (Treap.ins s k) (u.put k) := by
  intro k'
  unfold Uns.put Treap.ins Treap.has
  rw [Treap.get_put, h k']
  unfold Treap.has
  by_cases e : k' = k <;> simp [e]

theorem KRC.empty : KRC Treap.empty Cnt.empty :=
  ⟨fun _ => rfl, fun _ h => by cases h⟩

/-- A key is in the map exactly when its count is positive. -/
theorem KRC.pos {m : KCnt} {c : Cnt} (h : KRC m c) (k : Opt.TKey) : (Treap.get m k).isSome = decide (0 < c k) := by
  have h1 := h.1 k
  have h2 := h.2 k
  unfold kcntAt at h1
  cases e : Treap.get m k with
  | none => rw [e] at h1; simp [h1]
  | some v =>
    rw [e] at h1 h2
    have hv : v ≠ 0 := fun z => h2 (by rw [z])
    have h1' : c k = v := h1
    simp [h1']
    omega

theorem KRC.open {m : KCnt} {c : Cnt} (h : KRC m c) (k : Opt.TKey) :
    KRC (Treap.put m k (kcntAt m k + 1)) (c.set k (c k + 1)) := by
  refine ⟨fun k' => ?_, fun k' => ?_⟩
  · rw [cntAt_put]
    unfold Cnt.set
    rw [h.1 k, h.1 k']
  · rw [Treap.get_put]
    split
    · intro e
      have := Option.some.inj e
      omega
    · exact h.2 k'

theorem KRC.close {m : KCnt} {c : Cnt} (h : KRC m c) (k : Opt.TKey) :
    KRC (if kcntAt m k ≤ 1 then Treap.del m k else Treap.put m k (kcntAt m k - 1))
      (if c k ≤ 1 then c.set k 0 else c.set k (c k - 1)) := by
  rw [h.1 k]
  split
  · refine ⟨fun k' => ?_, fun k' => ?_⟩
    · rw [cntAt_del]
      unfold Cnt.set
      rw [h.1 k']
    · rw [Treap.get_del]
      split
      · exact fun e => by cases e
      · exact h.2 k'
  · refine ⟨fun k' => ?_, fun k' => ?_⟩
    · rw [cntAt_put]
      unfold Cnt.set
      rw [h.1 k']
    · rw [Treap.get_put]
      split
      · intro e
        have := Option.some.inj e
        omega
      · exact h.2 k'

theorem KRU.closeAt {s : KSet} {u : Uns} {m : KCnt} {c : Cnt} (hu : KRU s u) (hc : KRC m c) (k : Opt.TKey) :
    KRU (if kcntAt m k = 0 then Treap.ins s k else s) (if c k = 0 then u.put k else u) := by
  rw [hc.1 k]
  split
  · exact hu.ins k
  · exact hu

theorem KRU.add {s : KSet} {u : Uns} {m : KCnt} {c : Cnt} (hu : KRU s u) (hc : KRC m c) :
    KRU (addT s m) (u.add c) := by
  intro k
  unfold Uns.add addT
  rw [has_uniT, has_keysT, hu k, hc.pos k]

theorem KRC.join {a b : KCnt} {c d : Cnt} (ha : KRC a c) (hb : KRC b d) : KRC (unoT max a b) (c.join d) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h1 := ha.1 k
    have h2 := hb.1 k
    unfold Cnt.join
    rw [h1, h2]
    unfold kcntAt
    rw [get_unoT]
    cases Treap.get a k <;> cases Treap.get b k <;> simp [mergeOpt]
  · have h1 := ha.2 k
    have h2 := hb.2 k
    rw [get_unoT]
    cases ea : Treap.get a k with
    | none =>
      cases eb : Treap.get b k with
      | none => exact fun e => by cases e
      | some y => rw [eb] at h2; exact h2
    | some x =>
      rw [ea] at h1
      cases eb : Treap.get b k with
      | none => exact h1
      | some y =>
        rw [eb] at h2
        have hx : x ≠ 0 := fun e => h1 (by rw [e])
        intro e
        have e' : max x y = 0 := Option.some.inj e
        have := Nat.le_max_left x y
        omega

theorem has_ruleStepT (pre : List KCnt) (p : Opt.TKey) (n : Nat) (s : KSet) (k : Opt.TKey) :
    Treap.has (ruleStepT pre p n s) k = true ↔
      Treap.has s k = true ∨ (p = k ∧ (pre.all fun m => decide (n = kcntAt m k)) = false) := by
  unfold ruleStepT
  by_cases e : p = k
  · subst e
    cases ha : pre.all (fun m => decide (n = kcntAt m p))
    · simp [Treap.has, Treap.ins, Treap.get_put]
    · simp
  · have e' : ¬ k = p := fun h => e h.symm
    split
    · simp [e]
    · simp [Treap.has, Treap.ins, Treap.get_put, e, e']

theorem has_ruleT (pre : List KCnt) (opn : KCnt) (s : KSet) (k : Opt.TKey) :
    Treap.has (ruleT pre opn s) k = true ↔
      Treap.has s k = true ∨ ∃ n, Treap.get opn k = some n ∧ (pre.all fun m => decide (n = kcntAt m k)) = false := by
  unfold ruleT
  rw [foldl_mem_iff (fun (s : KSet) (k : Opt.TKey) => Treap.has s k = true)
    (fun acc (p : Opt.TKey × Nat) => ruleStepT pre p.1 p.2 acc)
    (fun (p : Opt.TKey × Nat) k => p.1 = k ∧ (pre.all fun m => decide (p.2 = kcntAt m k)) = false)
    (fun s p k => has_ruleStepT pre p.1 p.2 s k)]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨p, hp, e, ha⟩
    subst e
    exact ⟨p.2, (Treap.mem_rap opn p.1 p.2).1 hp, ha⟩
  · rintro ⟨n, hn, ha⟩
    exact ⟨(k, n), (Treap.mem_rap opn k n).2 hn, rfl, ha⟩

theorem KRU.rule {s : KSet} {u : Uns} {pre : List KCnt} {preC : List Cnt} {opn : KCnt} {c : Cnt}
    (h : KRU s u) (hc : KRC opn c) (hp : KRel2 KRC pre preC) : KRU (ruleT pre opn s) (u.rule preC c) := by
  intro k
  have hall : ∀ n, (pre.all fun m => decide (n = kcntAt m k)) = (preC.all fun m => decide (m k = n)) := by
    intro n
    induction hp with
    | nil => rfl
    | cons hab _ ih =>
      simp only [List.all_cons, ih, hab.1 k]
      congr 1
      exact decide_eq_decide.2 eq_comm
  apply Bool.eq_iff_iff.2
  unfold Uns.rule
  rw [has_ruleT, Bool.or_eq_true, h k, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine or_congr Iff.rfl ?_
  have h1 := hc.1 k
  have h2 := hc.2 k
  unfold kcntAt at h1
  constructor
  · rintro ⟨hpos, ha⟩
    cases e : Treap.get opn k with
    | none =>
      rw [e] at h1
      have : c k = 0 := h1
      omega
    | some n =>
      rw [e] at h1
      have hn : c k = n := h1
      refine ⟨n, rfl, ?_⟩
      rw [hall n, ← hn]
      exact ha
  · rintro ⟨n, e, ha⟩
    rw [e] at h1 h2
    have hn : c k = n := h1
    have hz : n ≠ 0 := fun z => h2 (by rw [z])
    refine ⟨by omega, ?_⟩
    rw [hn, ← hall n]
    exact ha

theorem KRO.empty : KRO HoonMap.empty HoonMap.empty := fun p => by
  rw [HoonMap.get_empty, HoonMap.get_empty]
  trivial

theorem KRO.put {out : KOut} {out' : TreapMap Hoon.mugF Cnt} (h : KRO out out') (o : Nat) {m : KCnt} {c : Cnt}
    (hc : KRC m c) : KRO (HoonMap.put out o m) (HoonMap.put out' o c) := fun p => by
  rw [HoonMap.get_put, HoonMap.get_put]
  split
  · exact hc
  · exact h p

theorem KRO.pre {out : KOut} {out' : TreapMap Hoon.mugF Cnt} (h : KRO out out') (p : Nat) :
    KRC (preOneT out p) ((HoonMap.get out' p).getD Cnt.empty) := by
  have hp := h p
  unfold preOneT
  cases e1 : HoonMap.get out p with
  | none =>
    cases e2 : HoonMap.get out' p with
    | none => exact KRC.empty
    | some c => rw [e1, e2] at hp; exact False.elim hp
  | some m =>
    cases e2 : HoonMap.get out' p with
    | none => rw [e1, e2] at hp; exact False.elim hp
    | some c => rw [e1, e2] at hp; exact hp

theorem pre_rel {out : KOut} {out' : TreapMap Hoon.mugF Cnt} (h : KRO out out') (rev : RevM) (o : Nat) :
    KRel2 KRC ((getJa rev o).map (preOneT out)) (trimPre rev out' o) := by
  unfold trimPre
  induction getJa rev o with
  | nil => exact KRel2.nil
  | cons p l ih => exact KRel2.cons (h.pre p) ih

theorem open_rel {out : KOut} {out' : TreapMap Hoon.mugF Cnt} (h : KRO out out') (rev : RevM) (o : Nat) :
    KRC (openT ((getJa rev o).map (preOneT out))) (trimOpen rev out' o) := by
  unfold openT trimOpen
  rw [List.foldl_map]
  have key : ∀ (l : List Nat) (a : KCnt) (c : Cnt), KRC a c →
      KRC (l.foldl (fun acc p => joinT (preOneT out p) acc) a)
        (l.foldl (fun acc p => acc.join ((HoonMap.get out' p).getD Cnt.empty)) c) := by
    intro l
    induction l with
    | nil => intro a c hac; exact hac
    | cons p l ih => intro a c hac; exact ih _ _ (hac.join (h.pre p))
  exact key _ _ _ KRC.empty

/-- **The trap over a body against the model's walk of the body**, for any two walks of the rest that agree. -/
theorem bodyK_rel {walk : KOut → KSet → Option KSet} {walk' : TreapMap Hoon.mugF Cnt → Uns → Option Uns}
    (fin : Termin) (o : Nat) {out : KOut} {out' : TreapMap Hoon.mugF Cnt} (ho : KRO out out')
    (hw : ∀ out out' s u, KRO out out' → KRU s u → OptRel KRU (walk out s) (walk' out' u)) :
    ∀ (body : List Pole) (opn : KCnt) (c : Cnt) (s : KSet) (u : Uns), KRC opn c → KRU s u →
      OptRel KRU (bodyK walk fin o out body opn s)
        (walk' (HoonMap.put out' o (trimBody body c u).1)
          (if finQuiet fin = true then (trimBody body c u).2 else (trimBody body c u).2.add (trimBody body c u).1))
  | [], opn, c, s, u, hc, hu => by
    simp only [bodyK, trimBody]
    apply hw _ _ _ _ (ho.put o hc)
    split
    · exact hu
    · exact hu.add hc
  | op :: body, opn, c, s, u, hc, hu => by
    cases e : traceKey op with
    | none =>
      cases hn : notCrashing op
      · simp only [bodyK, trimBody, e, hn, Bool.false_eq_true, if_false]
        exact bodyK_rel fin o ho hw body _ _ _ _ hc (hu.add hc)
      · simp only [bodyK, trimBody, e, hn, if_true]
        exact bodyK_rel fin o ho hw body _ _ _ _ hc hu
    | some p =>
      obtain ⟨b, k⟩ := p
      cases b
      · simp only [bodyK, trimBody, e]
        exact bodyK_rel fin o ho hw body _ _ _ _ (hc.close k) (hu.closeAt hc k)
      · simp only [bodyK, trimBody, e]
        exact bodyK_rel fin o ho hw body _ _ _ _ (hc.open k) hu

/-- **The trap over `topo` against the model's walk.** -/
theorem walkK_rel (bl : BlM) (rev : RevM) : ∀ (topo : List Nat) (out : KOut) (out' : TreapMap Hoon.mugF Cnt)
    (s : KSet) (u : Uns), KRO out out' → KRU s u → OptRel KRU (walkK bl rev topo out s) (trimWalk bl rev topo out' u)
  | [], _, _, s, u, _, hu => by
    simp only [walkK, trimWalk]
    exact hu
  | o :: topo, out, out', s, u, ho, hu => by
    simp only [walkK, trimWalk]
    cases HoonMap.get bl o with
    | none => simp [OptRel]
    | some b =>
      simp only [Option.bind_some]
      exact bodyK_rel b.fin o ho
        (fun out1 out1' s1 u1 h1 h2 => walkK_rel bl rev topo out1 out1' s1 u1 h1 h2)
        b.body _ _ _ _ (open_rel ho rev o) (hu.rule (open_rel ho rev o) (pre_rel ho rev o))

/-! ## `opened` -/

/-- Some op of some block opens the key. -/
def Opens (bl : BlM) (k : Opt.TKey) : Prop :=
  ∃ o, ∃ b, HoonMap.get bl o = some b ∧ ∃ op ∈ b.body, traceKey op = some (true, k)

theorem has_openedOpT (op : Pole) (acc : KSet) (k : Opt.TKey) :
    Treap.has (openedOpT op acc) k = true ↔ Treap.has acc k = true ∨ traceKey op = some (true, k) := by
  unfold openedOpT
  split
  · rename_i k' e
    rw [e]
    unfold Treap.ins Treap.has
    rw [Treap.get_put]
    by_cases h : k = k'
    · subst h; simp
    · have h' : ¬ k' = k := fun x => h x.symm
      simp [h, h']
  · rename_i hne
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h (hne k)

theorem has_openedBlkT (b : Blob) (acc : KSet) (k : Opt.TKey) :
    Treap.has (openedBlkT b acc) k = true ↔
      Treap.has acc k = true ∨ ∃ op ∈ b.body, traceKey op = some (true, k) :=
  foldl_mem_iff (fun (s : KSet) (k : Opt.TKey) => Treap.has s k = true) (fun acc op => openedOpT op acc)
    (fun op k => traceKey op = some (true, k)) (fun s op k => has_openedOpT op s k) b.body acc k

theorem has_openedStepT (bl : BlM) (o : Nat) (acc : KSet) (k : Opt.TKey) :
    Treap.has (openedStepT bl o acc) k = true ↔
      Treap.has acc k = true ∨ ∃ b, HoonMap.get bl o = some b ∧ ∃ op ∈ b.body, traceKey op = some (true, k) := by
  unfold openedStepT
  cases e : HoonMap.get bl o with
  | none => simp
  | some b => simp [has_openedBlkT]

theorem has_openedT (bl : BlM) (k : Opt.TKey) : Treap.has (openedT bl) k = true ↔ Opens bl k := by
  unfold openedT
  rw [foldl_mem_iff (fun (s : KSet) (k : Opt.TKey) => Treap.has s k = true) (fun acc o => openedStepT bl o acc)
    (fun o k => ∃ b, HoonMap.get bl o = some b ∧ ∃ op ∈ b.body, traceKey op = some (true, k))
    (fun s o k => has_openedStepT bl o s k)]
  constructor
  · rintro (h | ⟨o, _, b, hb, h⟩)
    · cases h
    · exact ⟨o, b, hb, h⟩
  · rintro ⟨o, b, hb, h⟩
    refine Or.inr ⟨o, ?_, b, hb, h⟩
    rw [HoonMapKeys.mem_keys, hb]
    rfl

theorem mem_trimOpened (bl : BlM) (k : Opt.TKey) : k ∈ trimOpened bl ↔ Opens bl k := by
  unfold trimOpened
  refine Iff.trans (foldl_mem_iff (fun (s : List Opt.TKey) (k : Opt.TKey) => k ∈ s) _
    (fun o k => ∃ b, HoonMap.get bl o = some b ∧ ∃ op ∈ b.body, traceKey op = some (true, k)) ?_ _ _ k) ?_
  · intro s o k
    cases e : HoonMap.get bl o with
    | none => simp
    | some b =>
      simp only [Option.some.injEq, exists_eq_left']
      refine foldl_mem_iff (fun (s : List Opt.TKey) (k : Opt.TKey) => k ∈ s) _
        (fun op k => traceKey op = some (true, k)) ?_ b.body s k
      intro s op k
      split
      · rename_i k' e'
        rw [e', List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inr (by rw [h])
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (by cases h; rfl)
      · rename_i hne
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · exact absurd h (hne k)
  · constructor
    · rintro (h | ⟨o, _, b, hb, h⟩)
      · cases h
      · exact ⟨o, b, hb, h⟩
    · rintro ⟨o, b, hb, h⟩
      refine Or.inr ⟨o, ?_, b, hb, h⟩
      rw [MapKeys.mem_keys, hb]
      rfl

/-! ## The bracket check -/

/-- The step of the frames: a frame pushed, or popped where it is on top. -/
def frameStep : Option (Bool × Option Opt.TKey) → List (Option Opt.TKey) → Option (List (Option Opt.TKey))
  | none, g => some g
  | some (true, k), g => some (k :: g)
  | some (false, k), i :: t => if i = k then some t else none
  | some (false, _), [] => none

theorem framesT_cons (s od : KSet) (op : Pole) (body : List Pole) (g : List (Option Opt.TKey)) :
    framesT s od (op :: body) g = (frameStep (frameT s od op) g).bind (framesT s od body) := by
  rw [framesT]
  cases frameT s od op with
  | none => rfl
  | some p =>
    obtain ⟨b, k⟩ := p
    cases b
    · cases g with
      | nil => rfl
      | cons i t => by_cases h : i = k <;> simp [frameStep, h]
    · rfl

theorem stopTag_iff {n : Nat} (h : ¬ (n = Tag.spot ∨ n = Tag.mean)) :
    stopTag n = true ↔ (n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose) := by
  unfold stopTag
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((((h1 | h2) | h3) | h4) | h5)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exact absurd (Or.inr h4) h
    · exact absurd (Or.inl h5) h
  · rintro (h1 | h2 | h3)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inr h3))

theorem trimHunk_p : traceKey (Pole.hdp Tag.hunk 0 (A 0)) = none := by decide
theorem trimHunk_e : traceKey (Pole.hde Tag.hunk 0 (A 0)) = none := by decide

/-- **The frame of an op is the model's step** on the op with the hints of the kept keys erased. -/
theorem frameStep_brOp {E : Opt.TKey → Bool} {s od : KSet} (hE : ∀ k, E k = !trimDropT s od k) (op : Pole)
    (g : List (Option Opt.TKey)) : frameStep (frameT s od op) g = brOp g (eraseOp E op) := by
  cases e : traceKey op with
  | some p =>
    obtain ⟨b, k⟩ := p
    cases hd : trimDropT s od k
    · have hk : E k = true := by rw [hE, hd]; rfl
      cases b
      · have e1 : eraseOp E op = Pole.hde Tag.hunk 0 (A 0) := by simp [eraseOp, e, hk]
        rw [e1]
        simp only [frameT, e, hd, Bool.false_eq_true, if_false]
        unfold brOp
        rw [trimHunk_e]
        rcases g with _ | ⟨_ | i, t⟩ <;> simp [frameStep, stopTag]
      · have e1 : eraseOp E op = Pole.hdp Tag.hunk 0 (A 0) := by simp [eraseOp, e, hk]
        rw [e1]
        simp only [frameT, e, hd, Bool.false_eq_true, if_false]
        unfold brOp
        rw [trimHunk_p]
        simp [frameStep, stopTag]
    · have hk : E k = false := by rw [hE, hd]; rfl
      cases b
      · have e1 : eraseOp E op = op := by simp [eraseOp, e, hk]
        rw [e1]
        simp only [frameT, e, hd, if_true]
        unfold brOp
        rw [e]
        rcases g with _ | ⟨_ | i, t⟩ <;> simp [frameStep]
      · have e1 : eraseOp E op = op := by simp [eraseOp, e, hk]
        rw [e1]
        simp only [frameT, e, hd, if_true]
        unfold brOp
        rw [e]
        rfl
  | none =>
    have e1 : eraseOp E op = op := by simp [eraseOp, e]
    rw [e1]
    simp only [frameT, e]
    unfold brOp
    rw [e]
    cases op with
    | hdp n p f =>
      have hsm : ¬ (n = Tag.spot ∨ n = Tag.mean) := fun h => by simp [traceKey, h] at e
      by_cases hk : n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose
      · have hs : stopTag n = true := (stopTag_iff hsm).2 hk
        simp [frameNoKey, frameStep, hk, hs]
      · have hs : stopTag n = false := by
          cases h : stopTag n
          · rfl
          · exact absurd ((stopTag_iff hsm).1 h) hk
        simp [frameNoKey, frameStep, hk, hs]
    | hde n p f =>
      have hsm : ¬ (n = Tag.spot ∨ n = Tag.mean) := fun h => by simp [traceKey, h] at e
      by_cases hk : n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose
      · have hs : stopTag n = true := (stopTag_iff hsm).2 hk
        rcases g with _ | ⟨_ | i, t⟩ <;> simp [frameNoKey, frameStep, hk, hs]
      · have hs : stopTag n = false := by
          cases h : stopTag n
          · rfl
          · exact absurd ((stopTag_iff hsm).1 h) hk
        simp [frameNoKey, frameStep, hk, hs]
    | hmp a v f => simp [traceKey] at e
    | hme a v f => simp [traceKey] at e
    | hcp n f => simp [traceKey] at e
    | hce n f => simp [traceKey] at e
    | _ => rfl

/-- **The trap over a body is the model's `brBody`** on the body with the hints of the kept keys erased. -/
theorem framesT_eq {E : Opt.TKey → Bool} {s od : KSet} (hE : ∀ k, E k = !trimDropT s od k) :
    ∀ (body : List Pole) (g : List (Option Opt.TKey)), framesT s od body g = brBody g (body.map (eraseOp E))
  | [], g => rfl
  | op :: body, g => by
    rw [framesT_cons, frameStep_brOp hE, List.map_cons, brBody]
    cases brOp g (eraseOp E op) with
    | none => rfl
    | some g' => exact framesT_eq hE body g'

theorem KRS.put {stk : KStk} {f : Stk} (h : KRS stk f) (o : Nat) (e : List (Option Opt.TKey)) :
    KRS (HoonMap.put stk o e) (updA f o (some e)) := fun p => by
  rw [HoonMap.get_put]
  unfold updA
  rw [h p]

theorem jumpsK_rel {walk : KStk → Bool} {walk' : Stk → Bool} (hw : ∀ stk f, KRS stk f → walk stk = walk' f)
    (e : List (Option Opt.TKey)) : ∀ (js : List Jmp) (stk : KStk) (f : Stk), KRS stk f →
      jumpsK walk e js stk = ((brJmps e js f).map walk').getD false
  | [], stk, f, hs => by
    simp only [jumpsK, brJmps, Option.map_some, Option.getD_some]
    exact hw stk f hs
  | j :: js, stk, f, hs => by
    rw [jumpsK, brJmps, ← hs j.there]
    cases HoonMap.get stk j.there with
    | none => exact jumpsK_rel hw e js _ _ (hs.put j.there e)
    | some had =>
      by_cases h : had = e
      · simp only [h, if_true]
        exact jumpsK_rel hw e js stk f hs
      · simp [h]

/-- **The trap `nested` against the model's check**, on blocks of the mold (`Opt.NoLti`: the Nock's `+get-jmps`
answers `~` at `%lti`). -/
theorem nestedK_rel {E : Opt.TKey → Bool} {s od : KSet} (hE : ∀ k, E k = !trimDropT s od k) (bl : BlM)
    (hl : Opt.NoLti bl) : ∀ (topo : List Nat) (stk : KStk) (f : Stk), KRS stk f →
      nestedK s od bl topo stk = brCheckGo E bl topo f
  | [], _, _, _ => by simp only [nestedK, brCheckGo]
  | o :: topo, stk, f, hs => by
    rw [nestedK, brCheckGo, ← hs o]
    cases e1 : HoonMap.get stk o with
    | none => exact nestedK_rel hE bl hl topo stk f hs
    | some top =>
      simp only []
      cases e2 : HoonMap.get bl o with
      | none => rfl
      | some b =>
        simp only []
        rw [framesT_eq hE, getJmpsH_eq _ (hl o b e2)]
        cases e3 : brBody top (b.body.map (eraseOp E)) with
        | none => rfl
        | some g' =>
          simp only []
          rw [jumpsK_rel (fun stk1 f1 h1 => nestedK_rel hE bl hl topo stk1 f1 h1) g' _ stk f hs]
          cases brJmps g' (getJmps b.fin) f <;> rfl

/-! ## The result -/

theorem runStepT_get (F : Blob → Blob) (bl : BlM) (k : Nat) :
    ∀ (L : List Nat) (acc : BlM), HoonMap.get (L.foldl (runStepT F bl) acc) k =
      if k ∈ L then (match HoonMap.get bl k with | some b => some (F b) | none => HoonMap.get acc k)
      else HoonMap.get acc k
  | [], acc => by simp
  | a :: L, acc => by
    rw [List.foldl_cons, runStepT_get F bl k L]
    by_cases hka : k = a
    · subst hka
      cases hm : HoonMap.get bl k with
      | none => simp [runStepT, hm]
      | some b => simp [runStepT, hm, HoonMap.get_put]
    · cases hm : HoonMap.get bl a with
      | none => simp [runStepT, hm, hka]
      | some b => simp [runStepT, hm, hka, HoonMap.get_put]

/-- **The lookup law of the result** (what the link of `+run:by` asks). -/
theorem trimRunT_get (bl : BlM) (uns opened : KSet) (k : Nat) :
    HoonMap.get (trimRunT bl uns opened) k = (HoonMap.get bl k).map (trimBlobT uns opened) := by
  unfold trimRunT
  rw [runStepT_get]
  cases hm : HoonMap.get bl k with
  | none =>
    have hk : k ∉ MapKeys.keys bl := by rw [MapKeys.mem_keys, hm]; simp
    simp [hk]
  | some b =>
    have hk : k ∈ MapKeys.keys bl := by rw [MapKeys.mem_keys, hm]; rfl
    simp [hk]

theorem dropT_kept {s od : KSet} {u : Uns} {ol : List Opt.TKey} (hu : KRU s u)
    (hod : ∀ k, Treap.has od k = decide (k ∈ ol)) (k : Opt.TKey) : keptOf u ol k = !trimDropT s od k := by
  unfold keptOf trimDropT
  rw [hu k, hod k]
  cases Treap.has s k <;> cases decide (k ∈ ol) <;> rfl

theorem dropOpT_eq {s od : KSet} {u : Uns} {ol : List Opt.TKey} (hu : KRU s u)
    (hod : ∀ k, Treap.has od k = decide (k ∈ ol)) : dropOpT s od = trimDrop u ol := by
  funext op
  unfold dropOpT trimDrop
  cases traceKey op with
  | none => rfl
  | some p =>
    obtain ⟨b, k⟩ := p
    show trimDropT s od k = (!u k && decide (k ∈ ol))
    unfold trimDropT
    rw [hu k, hod k]

theorem trimRunT_eq {s od : KSet} {u : Uns} {ol : List Opt.TKey} (bl : BlM) (hu : KRU s u)
    (hod : ∀ k, Treap.has od k = decide (k ∈ ol)) : trimRunT bl s od = trimRun bl u ol := by
  unfold trimRunT trimRun trimBlobT
  rw [dropOpT_eq hu hod]
  rfl

theorem map_rel {x : Option KSet} {y : Option Uns} (h : OptRel KRU x y) (F : KSet → BlM) (G : Uns → BlM)
    (hFG : ∀ s u, KRU s u → F s = G u) : x.map F = y.map G := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some u => exact False.elim h
  | some s =>
    cases y with
    | none => exact False.elim h
    | some u =>
      simp only [Option.map_some]
      rw [hFG s u h]

/-- **`+trim-trace-hints` at the data structures of the Hoon IS the driver's pass**, on blocks of the mold. -/
theorem trimGuardT_eq (b : BlM) (topo : List Nat) (rev : RevM) (h : Opt.NoLti b) :
    trimGuardT b topo rev = Opt.trimGuard b topo rev := by
  unfold trimGuardT trimGuard
  refine map_rel (walkK_rel b rev topo HoonMap.empty HoonMap.empty Treap.empty (fun _ => false) KRO.empty KRU.empty)
    _ _ ?_
  intro s u hu
  have hod : ∀ k, Treap.has (openedT b) k = decide (k ∈ trimOpened b) := fun k =>
    Bool.eq_iff_iff.2 (by rw [has_openedT, decide_eq_true_eq, mem_trimOpened])
  have hn : nestedK s (openedT b) b topo (HoonMap.put HoonMap.empty 0 []) =
      brCheck (keptOf u (trimOpened b)) b topo := by
    unfold brCheck
    refine nestedK_rel (dropT_kept hu hod) b h topo _ _ ?_
    intro o
    rw [HoonMap.get_put, HoonMap.get_empty]
    rfl
  rw [hn]
  by_cases hc : brCheck (keptOf u (trimOpened b)) b topo = true
  · rw [if_pos hc, if_pos hc]
    exact trimRunT_eq b hu hod
  · rw [if_neg hc, if_neg hc]

end

end Link
end Formalization

#print axioms Formalization.Link.tkeyNoun_inj
#print axioms Formalization.Link.walkK_rel
#print axioms Formalization.Link.nestedK_rel
#print axioms Formalization.Link.trimRunT_get
#print axioms Formalization.Link.trimGuardT_eq
