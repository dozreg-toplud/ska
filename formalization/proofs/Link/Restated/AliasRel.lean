import proofs.Link.Restated.AliasT
import proofs.Sound.Optimizer.OptAliasPerm

/-!
# `+alias`: the relations between the restated function's state and the model's

The restated function (`proofs/Link/Restated/AliasT.lean`) holds maps, sets and jugs where the model
(`proofs/Sound/Optimizer/OptAliasModel.lean`) holds functions and lists.  The relations, container by container:

* `NSetOf s l`: the set has the members of the list (`hed-of`, `tel-of`, the sets of the two jugs).  A set with
  the members of `l` IS `Treap.silt l` (`Treap.ext`), so its root is the model's choice `pickT M l`
  (`NSetOf.root`), and it is `~` exactly when `l = []` (`NSetOf.nonempty`).
* `RegOf x y`: an `info-reg` of the restated function against the model's.  It is `InfoEq` of
  `proofs/Sound/Optimizer/OptAliasPerm.lean` read on the restated function: `is-cell` and the units EQUAL, `hed-of` /
  `tel-of` the same members, and `is-loob ∨ ?=([~ ?] has-imm)` equal.  NOT `is-loob` itself: `join-info` returns an
  equal subtree as it is where the model joins pointwise, and `join-reg x x` sets `is-loob` under a loobean `has-imm`
  (the slack of the restated function's header).
* `InfoOf m f`: a map of facts against the model's function, key by key (`OptRel RegOf`).
* `OldOf m f`: `rn` on the map is the model's function.
* The relation of `imms`: a jug against the model's function of lists, by members (`imms-local`, and `rev` at atom keys).
* `BRel st st'`: the part of the state that the body changes.

and what the two parameters of the restated function must satisfy (theorems about the instance):

* `JoinLaw ji`: at a key of both maps `ji a b` holds `joinRegT x y`, or `x` when `x = y`; no other key.
* `JoinImmsLaw jm`: `jm a b` has the members that are in both.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

variable {Map : Type → Type} [HoonMap Map] {M : Type → Type → Type} [Treap M] [TKey Nat] [TKey Noun]

/-! ## Options -/

theorem OptRel.map {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → γ} {g : β → δ} (h : OptRel R x y) (hf : ∀ a b, R a b → Q (f a) (g b)) :
    OptRel Q (x.map f) (y.map g) := by
  cases x <;> cases y <;> simp [OptRel] at h ⊢
  exact hf _ _ h

theorem OptRel.mono {α β : Type} {R Q : α → β → Prop} {x : Option α} {y : Option β} (h : OptRel R x y)
    (hf : ∀ a b, R a b → Q a b) : OptRel Q x y := by
  cases x <;> cases y <;> simp [OptRel] at h ⊢
  exact hf _ _ h

/-- A relation that is closed under an equivalence on the model's side goes through a model-side step. -/
theorem OptRel.rightR {α β : Type} {R : α → β → Prop} {E : β → β → Prop} (hRE : ∀ a b c, R a b → E b c → R a c)
    {x : Option α} {y z : Option β} (h : OptRel R x y) (e : OptR E y z) : OptRel R x z := by
  cases x <;> cases y <;> cases z <;> simp [OptRel, OptR] at h e ⊢
  exact hRE _ _ _ h e

theorem optUnit_ext {o o' : Option Unit} (h : o = some () ↔ o' = some ()) : o = o' := by
  cases o <;> cases o' <;> simp at h ⊢

/-! ## Sets -/

/-- The set has the members of the list. -/
def NSetOf (s : M Nat Unit) (l : List Nat) : Prop := ∀ x, Treap.get s x = some () ↔ x ∈ l

theorem NSetOf.empty : NSetOf (Treap.empty : M Nat Unit) [] := fun x => by simp [Treap.get_empty]

theorem NSetOf.put {s : M Nat Unit} {l : List Nat} (h : NSetOf s l) (d : Nat) :
    NSetOf (Treap.put s d ()) (insN l d) := by
  intro x
  rw [Treap.get_put]
  unfold insN
  by_cases e : x = d
  · subst e
    by_cases hm : x ∈ l <;> simp [hm]
  · by_cases hm : d ∈ l <;> simp [hm, e, h x]

theorem NSetOf.single (a : Nat) : NSetOf (Treap.put (Treap.empty : M Nat Unit) a ()) [a] := by
  intro x
  rw [Treap.get_put, Treap.get_empty]
  by_cases e : x = a <;> simp [e]

theorem get_silt_fold' (k : Nat) : ∀ (l : List Nat) (acc : M Nat Unit),
    Treap.get (l.foldl Treap.ins acc) k = some () ↔ Treap.get acc k = some () ∨ k ∈ l
  | [], acc => by simp
  | x :: l, acc => by
    simp only [List.foldl_cons]
    rw [get_silt_fold' k l (Treap.ins acc x)]
    unfold Treap.ins
    rw [Treap.get_put]
    by_cases e : k = x
    · subst e; simp
    · simp [e]

/-- The set of a list has its members. -/
theorem setOf_silt (l : List Nat) : NSetOf (Treap.silt l : M Nat Unit) l := by
  intro k
  unfold Treap.silt
  rw [get_silt_fold' k l Treap.empty, Treap.get_empty]
  simp

/-- A set with the members of `l` IS the set of `l`. -/
theorem NSetOf.eq_silt {s : M Nat Unit} {l : List Nat} (h : NSetOf s l) : s = Treap.silt l :=
  Treap.ext _ _ fun k => optUnit_ext (by rw [h k, setOf_silt l k])

/-- **The root of a set with the members of `l` is the model's choice.** -/
theorem NSetOf.root {s : M Nat Unit} {l : List Nat} (h : NSetOf s l) : rootOf s = pickT M l := by
  rw [h.eq_silt]
  rfl

/-- A set is not `~` exactly when the list is not empty. -/
theorem NSetOf.nonempty {s : M Nat Unit} {l : List Nat} (h : NSetOf s l) :
    (!(Treap.tap s).isEmpty) = true ↔ l ≠ [] := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff]
  constructor
  · intro hn hl
    apply hn
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    rintro ⟨x, u⟩ hx
    have := (h x).1 ((Treap.mem_tap s x u).1 hx)
    rw [hl] at this
    cases this
  · intro hn he
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hn
    have := (Treap.mem_tap s x ()).2 ((h x).2 hx)
    rw [he] at this
    cases this

theorem get_intFold (b : M Nat Unit) (k : Nat) : ∀ (L : List (Nat × Unit)) (acc : M Nat Unit),
    Treap.get (L.foldl (fun s p => if Treap.has b p.1 then Treap.put s p.1 () else s) acc) k = some () ↔
      Treap.get acc k = some () ∨ ((k, ()) ∈ L ∧ Treap.get b k = some ())
  | [], acc => by simp
  | p :: L, acc => by
    rw [List.foldl_cons, get_intFold b k L, List.mem_cons]
    obtain ⟨x, u⟩ := p
    by_cases hb : Treap.has b x = true
    · rw [ite_eq_left hb, Treap.get_put]
      have hb' : Treap.get b x = some () := by
        unfold Treap.has at hb
        cases hg : Treap.get b x with
        | none => rw [hg] at hb; cases hb
        | some u => rfl
      by_cases e : k = x
      · subst e; simp [hb']
      · simp [e]
    · rw [ite_eq_right hb]
      have hb' : ¬ Treap.get b x = some () := by
        intro hg
        apply hb
        unfold Treap.has
        rw [hg]
        rfl
      by_cases e : k = x
      · subst e; simp [hb']
      · simp [e]

/-- **`+int:in`** against the filter. -/
theorem NSetOf.int {a b : M Nat Unit} {l m : List Nat} (ha : NSetOf a l) (hb : NSetOf b m) :
    NSetOf (intIn a b) (l.filter (· ∈ m)) := by
  intro k
  unfold intIn
  rw [get_intFold, Treap.get_empty, Treap.mem_tap, ha k, hb k, List.mem_filter]
  simp

/-- The members of `+int:in`, in the form of the library link `intInT_link`. -/
theorem has_intIn (a b : M Nat Unit) (k : Nat) :
    Treap.has (intIn a b) k = (Treap.has a k && Treap.has b k) := by
  have h : Treap.get (intIn a b) k = some () ↔ Treap.get a k = some () ∧ Treap.get b k = some () := by
    unfold intIn
    rw [get_intFold, Treap.get_empty, Treap.mem_tap]
    simp
  unfold Treap.has
  cases h1 : Treap.get (intIn a b) k <;> cases h2 : Treap.get a k <;> cases h3 : Treap.get b k <;>
    simp [h1, h2, h3] at h ⊢

/-! ## `info-reg` -/

/-- **An `info-reg` of the restated function against the model's**: `InfoEq` read on the restated function. -/
structure RegOf (x : InfoRegT M) (y : InfoReg) : Prop where
  cell : x.isCell = y.isCell
  loob : (x.isLoob || x.loobImm) = y.loobC
  hed : NSetOf x.hedOf y.hedOf
  tel : NSetOf x.telOf y.telOf
  hasHed : x.hasHed = y.hasHed
  hasTel : x.hasTel = y.hasTel
  decOf : x.decOf = y.decOf
  hasImm : x.hasImm = y.hasImm

theorem RegOf.bunt : RegOf (InfoRegT.bunt : InfoRegT M) {} where
  cell := rfl
  loob := rfl
  hed := NSetOf.empty
  tel := NSetOf.empty
  hasHed := rfl
  hasTel := rfl
  decOf := rfl
  hasImm := rfl

theorem RegOf.loobImm {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) : x.loobImm = y.loobImm := by
  unfold InfoRegT.loobImm InfoReg.loobImm
  rw [h.hasImm]
  generalize y.hasImm = o
  rcases o with _ | (n | ⟨p, q⟩)
  · rfl
  · rcases n with _ | _ | n <;> rfl
  · rfl

theorem RegOf.cellImm {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) : x.cellImm = y.cellImm := by
  unfold InfoRegT.cellImm InfoReg.cellImm
  rw [h.hasImm]
  generalize y.hasImm = o
  rcases o with _ | (n | ⟨p, q⟩)
  · rfl
  · rcases n with _ | _ | n <;> rfl
  · rfl

theorem RegOf.atomImm {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) : x.atomImm = y.atomImm := by
  unfold InfoRegT.atomImm InfoReg.atomImm
  rw [h.hasImm]
  generalize y.hasImm = o
  rcases o with _ | (n | ⟨p, q⟩)
  · rfl
  · rcases n with _ | _ | n <;> rfl
  · rfl

/-- The test of `%lob`. -/
theorem RegOf.lobTest {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) :
    (x.isLoob || x.loobImm) = (y.isLoob || y.loobImm) := h.loob

/-- `is-loob` itself, where `has-imm` is no loobean. -/
theorem RegOf.isLoob {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (hl : y.loobImm = false) :
    x.isLoob = y.isLoob := by
  have := h.loob
  rw [h.loobImm] at this
  unfold InfoReg.loobC at this
  rw [hl] at this
  simpa using this

/-- The second test of `%clq`: `|(is-loob ?=([~ @] has-imm))`. -/
theorem RegOf.clqTest {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) :
    (x.isLoob || x.atomImm) = (y.isLoob || y.atomImm) := by
  rw [h.atomImm]
  by_cases ha : y.atomImm = true
  · simp [ha]
  · have hl : y.loobImm = false := by
      unfold InfoReg.atomImm at ha
      unfold InfoReg.loobImm
      split <;> simp_all
    rw [h.isLoob hl]

/-- `RegOf` is closed under `InfoEq` on the model's side. -/
theorem RegOf.rightEq {x : InfoRegT M} {y z : InfoReg} (h : RegOf x y) (e : InfoEq y z) : RegOf x z where
  cell := h.cell.trans e.cell
  loob := h.loob.trans e.loob
  hed k := (h.hed k).trans (e.hed k)
  tel k := (h.tel k).trans (e.tel k)
  hasHed := h.hasHed.trans e.hasHed
  hasTel := h.hasTel.trans e.hasTel
  decOf := h.decOf.trans e.decOf
  hasImm := h.hasImm.trans e.hasImm

theorem joinRegT_loobImm {a b : InfoRegT M} (h : (joinRegT a b).loobImm = true) :
    a.loobImm = true ∧ b.loobImm = true := by
  have e : (joinRegT a b).hasImm = if a.hasImm = b.hasImm then a.hasImm else none := rfl
  unfold InfoRegT.loobImm at h ⊢
  rw [e] at h
  by_cases hab : a.hasImm = b.hasImm
  · rw [ite_eq_left hab] at h
    exact ⟨h, by rw [← hab]; exact h⟩
  · rw [ite_eq_right hab] at h
    simp at h

/-- **`join-reg`** on the restated function against the model's. -/
theorem RegOf.join {a b : InfoRegT M} {a' b' : InfoReg} (ha : RegOf a a') (hb : RegOf b b') :
    RegOf (joinRegT a b) (joinReg a' b') where
  cell := by simp [joinRegT, joinReg, ha.cell, hb.cell]
  loob := by
    rw [loobC_joinReg, ← ha.loob, ← hb.loob]
    show (((a.isLoob || a.loobImm) && (b.isLoob || b.loobImm)) || (joinRegT a b).loobImm) = _
    cases hl : (joinRegT a b).loobImm
    · simp
    · obtain ⟨h1, h2⟩ := joinRegT_loobImm hl
      simp [h1, h2]
  hed := NSetOf.int ha.hed hb.hed
  tel := NSetOf.int ha.tel hb.tel
  hasHed := by simp [joinRegT, joinReg, ha.hasHed, hb.hasHed]
  hasTel := by simp [joinRegT, joinReg, ha.hasTel, hb.hasTel]
  decOf := by simp [joinRegT, joinReg, ha.decOf, hb.decOf]
  hasImm := by simp [joinRegT, joinReg, ha.hasImm, hb.hasImm]

/-- Two model facts that one fact of the restated function is related to are the same up to `InfoEq`. -/
theorem RegOf.infoEq {x : InfoRegT M} {y z : InfoReg} (h1 : RegOf x y) (h2 : RegOf x z) : InfoEq y z where
  cell := h1.cell.symm.trans h2.cell
  loob := h1.loob.symm.trans h2.loob
  hed k := (h1.hed k).symm.trans (h2.hed k)
  tel k := (h1.tel k).symm.trans (h2.tel k)
  hasHed := h1.hasHed.symm.trans h2.hasHed
  hasTel := h1.hasTel.symm.trans h2.hasTel
  decOf := h1.decOf.symm.trans h2.decOf
  hasImm := h1.hasImm.symm.trans h2.hasImm

/-! ## Maps -/

/-- A map against a partial function, key by key. -/
def MapFn {α β : Type} (R : α → β → Prop) (m : Map α) (f : Nat → Option β) : Prop :=
  ∀ k, OptRel R (HoonMap.get m k) (f k)

theorem MapFn.empty {α β : Type} (R : α → β → Prop) : MapFn R (HoonMap.empty : Map α) (fun _ => none) :=
  fun k => by rw [HoonMap.get_empty]; trivial

theorem MapFn.put {α β : Type} {R : α → β → Prop} {m : Map α} {f : Nat → Option β} (h : MapFn R m f) (k : Nat)
    {x : α} {y : β} (hx : R x y) : MapFn R (HoonMap.put m k x) (updA f k (some y)) := by
  intro k'
  rw [HoonMap.get_put]
  unfold updA
  by_cases e : k' = k
  · rw [ite_eq_left e, ite_eq_left e]; exact hx
  · rw [ite_eq_right e, ite_eq_right e]; exact h k'

/-- **A map of facts against the model's function.** -/
abbrev InfoOf (m : Map (InfoRegT M)) (f : AInfo) : Prop := MapFn RegOf m f

/-- `+jab:by` on a map of facts. -/
theorem InfoOf.jab {m : Map (InfoRegT M)} {f : AInfo} (h : InfoOf m f) (k : Nat) {g : InfoRegT M → InfoRegT M}
    {g' : InfoReg → InfoReg} (hg : ∀ x y, RegOf x y → RegOf (g x) (g' y)) :
    OptRel InfoOf (jabT m k g) (jabA f k g') := by
  unfold jabT jabA
  exact OptRel.map (h k) fun x y hxy => MapFn.put h k (hg x y hxy)

/-- `InfoOf` is closed under `AInfoEq` on the model's side. -/
theorem InfoOf.rightEq {m : Map (InfoRegT M)} {f f' : AInfo} (h : InfoOf m f) (e : AInfoEq f f') : InfoOf m f' :=
  fun k => OptRel.rightR (R := RegOf) (E := InfoEq) (fun _ _ _ hab hbc => RegOf.rightEq hab hbc) (h k) (e k)

/-- **`rn` on the map is the model's function.** -/
def OldOf (m : Map Nat) (f : Nat → Nat) : Prop := ∀ r, rnT m r = f r

theorem OldOf.empty : OldOf (HoonMap.empty : Map Nat) id := fun r => by simp [rnT, HoonMap.get_empty]

theorem OldOf.put {m : Map Nat} {f : Nat → Nat} (h : OldOf m f) (d v : Nat) :
    OldOf (HoonMap.put m d v) (updA f d v) := by
  intro r
  have hr := h r
  unfold rnT at hr ⊢
  unfold updA
  rw [HoonMap.get_put]
  by_cases e : r = d
  · simp [e]
  · simp [e, hr]

theorem OldOf.fn {m : Map Nat} {f : Nat → Nat} (h : OldOf m f) : rnT m = f := funext h

/-! ## Jugs -/

/-- **A jug against the model's function of lists**: under every key the set has the members of the list. -/
def JugOf {κ : Type} [DecidableEq κ] [TKey κ] (J : M κ (M Nat Unit)) (f : κ → List Nat) : Prop :=
  ∀ n, NSetOf (getJu J n) (f n)

theorem JugOf.empty {κ : Type} [DecidableEq κ] [TKey κ] : JugOf (Treap.empty : M κ (M Nat Unit)) (fun _ => []) := by
  intro n
  have e : getJu (Treap.empty : M κ (M Nat Unit)) n = Treap.empty := by simp [getJu, Treap.get_empty]
  rw [e]
  exact NSetOf.empty

/-- `+put:ju`. -/
theorem JugOf.put {κ : Type} [DecidableEq κ] [TKey κ] {J : M κ (M Nat Unit)} {f : κ → List Nat} (h : JugOf J f)
    (n : κ) (d : Nat) : JugOf (putJu J n d) (fun m => if m = n then insN (f m) d else f m) := by
  intro m
  rw [getJu_putJu]
  dsimp only
  by_cases e : m = n
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact (h m).put d
  · rw [ite_eq_right e, ite_eq_right e]
    exact h m

/-- `+del:ju` (`delJuB`): the pair deleted. -/
theorem memJu_delJuB {κ : Type} [DecidableEq κ] [TKey κ] (a : M κ (M Nat Unit)) (k k' : κ) (v v' : Nat) :
    memJu (delJuB a k v) k' v' ↔ memJu a k' v' ∧ ¬(k' = k ∧ v' = v) := by
  unfold memJu delJuB
  show Treap.get (getJu (if (Treap.tap (Treap.del (getJu a k) v)).isEmpty then Treap.del a k
      else Treap.put a k (Treap.del (getJu a k) v)) k') v' = some () ↔ _
  by_cases hk : k' = k
  · subst hk
    split
    · rename_i he
      have e : getJu (Treap.del a k') k' = (Treap.empty : M Nat Unit) := by
        simp [getJu, Treap.get_del]
      rw [e, Treap.get_empty]
      constructor
      · intro h; cases h
      · rintro ⟨hm, hn⟩
        exfalso
        have hin : (v', ()) ∈ Treap.tap (Treap.del (getJu a k') v) := by
          rw [Treap.mem_tap, Treap.get_del, ite_eq_right (fun e => hn ⟨rfl, e⟩)]
          exact hm
        rw [List.isEmpty_iff] at he
        rw [he] at hin
        cases hin
    · have e : getJu (Treap.put a k' (Treap.del (getJu a k') v)) k' = Treap.del (getJu a k') v := by
        simp [getJu, Treap.get_put]
      rw [e, Treap.get_del]
      by_cases hv : v' = v <;> simp [hv]
  · have e : getJu (if (Treap.tap (Treap.del (getJu a k) v)).isEmpty then Treap.del a k
        else Treap.put a k (Treap.del (getJu a k) v)) k' = getJu a k' := by
      split <;> simp [getJu, Treap.get_del, Treap.get_put, hk]
    rw [e]
    simp [hk]

theorem JugOf.del {J : M Nat (M Nat Unit)} {f : Nat → List Nat} (h : JugOf J f) (hn : RevNodup f) (k o : Nat) :
    JugOf (delJuB J k o) (delJu f k o) := by
  intro k' x
  have hm := memJu_delJuB J k k' o x
  unfold memJu at hm
  rw [hm, h k' x]
  unfold delJu updA
  by_cases e : k' = k
  · subst e
    rw [ite_eq_left rfl, (hn k').mem_erase_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun e => h2 ⟨rfl, e⟩, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun e => h1 e.2⟩
  · rw [ite_eq_right e]
    simp [e]

/-! ## The two parameters of the restated function -/

/-- **What `join-info` must satisfy**: at a key of both maps the join of the two facts, or the fact itself when
the two are the same (an equal subtree is returned as it is); no other key. -/
def JoinLaw (ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M)) : Prop :=
  ∀ a b k,
    (∀ x y, HoonMap.get a k = some x → HoonMap.get b k = some y →
      HoonMap.get (ji a b) k = some (joinRegT x y) ∨ (x = y ∧ HoonMap.get (ji a b) k = some x)) ∧
    ((HoonMap.get a k = none ∨ HoonMap.get b k = none) → HoonMap.get (ji a b) k = none)

/-- `join-info` under `JoinLaw` against the model's pointwise join. -/
theorem JoinLaw.rel {ji : Map (InfoRegT M) → Map (InfoRegT M) → Map (InfoRegT M)} (hji : JoinLaw ji)
    {a b : Map (InfoRegT M)} {a' b' : AInfo} (ha : InfoOf a a') (hb : InfoOf b b') :
    InfoOf (ji a b) (joinInfoA a' b') := by
  intro k
  obtain ⟨h1, h2⟩ := hji a b k
  have hak := ha k
  have hbk := hb k
  show OptRel RegOf (HoonMap.get (ji a b) k) (joinInfoA a' b' k)
  unfold joinInfoA
  cases hga : HoonMap.get a k with
  | none =>
    rw [h2 (Or.inl hga)]
    rw [hga] at hak
    cases ha' : a' k with
    | some _ => rw [ha'] at hak; exact (hak : False).elim
    | none => simp [OptRel]
  | some x =>
    rw [hga] at hak
    cases ha' : a' k with
    | none => rw [ha'] at hak; exact (hak : False).elim
    | some x' =>
      rw [ha'] at hak
      cases hgb : HoonMap.get b k with
      | none =>
        rw [h2 (Or.inr hgb)]
        rw [hgb] at hbk
        cases hb' : b' k with
        | some _ => rw [hb'] at hbk; exact (hbk : False).elim
        | none => simp [OptRel]
      | some y =>
        rw [hgb] at hbk
        cases hb' : b' k with
        | none => rw [hb'] at hbk; exact (hbk : False).elim
        | some y' =>
          rw [hb'] at hbk
          have hx : RegOf x x' := hak
          have hy : RegOf y y' := hbk
          simp only
          rcases h1 x y hga hgb with hl | ⟨rfl, hl⟩
          · rw [hl]
            exact (hx.join hy).rightEq (infoEq_equiv.symm (joinRegE_eq x' y'))
          · rw [hl]
            have e : InfoEq x' y' := hx.infoEq hy
            exact hx.rightEq (infoEq_equiv.symm ((joinRegE_eq x' y').trans
              ((joinReg_congr (InfoEq.refl x') e.symm).trans (joinReg_idem x'))))

/-- **What `join-imms` must satisfy**: the members that are in both jugs. -/
def JoinImmsLaw (jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit)) : Prop :=
  ∀ a b n x, memJu (jm a b) n x ↔ memJu a n x ∧ memJu b n x

theorem JoinImmsLaw.rel {jm : M Noun (M Nat Unit) → M Noun (M Nat Unit) → M Noun (M Nat Unit)}
    (hjm : JoinImmsLaw jm) {a b : M Noun (M Nat Unit)} {a' b' : AImms} (ha : JugOf a a') (hb : JugOf b b') :
    JugOf (jm a b) (joinImmsA a' b') := by
  intro n x
  have h := hjm a b n x
  unfold memJu at h
  rw [h, ha n x, hb n x]
  unfold joinImmsA
  simp

/-- `JugOf` is closed under `ImmsEq` on the model's side. -/
theorem JugOf.rightEq {J : M Noun (M Nat Unit)} {f f' : AImms} (h : JugOf J f) (e : ImmsEq f f') : JugOf J f' :=
  fun n x => (h n x).trans (e n x)

/-! ## The part of the state that the body changes -/

/-- **The restated function's `old`, `info-local`, `imms-local` against the model's `ABody`.** -/
structure BRel (st : ABodyT Map M) (st' : ABody) : Prop where
  old : OldOf st.old st'.old
  loc : InfoOf st.loc st'.loc
  imml : JugOf st.imml st'.imml

end Link
end Formalization
