import lemmas.Compiler.TreapSet
import lemmas.Total.RegFastRet

/-!
# Jugs: `+uni-ju`, `+dif-ju`, `+gas:ju` on treaps, and the frame slots `pend.jets`, `back.cole` (track ST)

Two slots of the pill's `long-ska` are no part of the model's state: `pend.jets` (`(jug path sock)`: the core
registrations that old bells wait for) and `back.cole` (`(jug ring bell)`: the inverse of `call.cole`).  The frame
bridge (`FrBridge`) writes them; this file has the functions it writes them with.

**On any treap** (`[Treap M]`; for the pill link, track L2M, to import): `getJu` (`+get:ju`), `uniIn` (`+uni:in`),
`putJu` (`+put:ju`), `gasJu` (`+gas:ju`), `uniJu` (`+uni-ju`, Hoon 1071), `difJu` (`+dif-ju`, Hoon 1080), `invJu`.
A treap is determined by its contents (`Treap.ext`), so the order of the folds is that of the Hoon only for the
reader.

**On nouns** (at `Compiler.FinMap`, whose nouns are the Hoon's treaps): `jugOf` reads a jug off a noun (total: on
a noun that is no jug it reads what the nodes give), `jugNoun` writes one; `jugOK_jugNoun`: what is written is a
jug (`Total.JugOK`: a map whose values are sets).

**The frame**:

* `backNoun cole`: `back.cole` as the inverse jug of `call.cole`.  The Hoon writes `back` only in `+cole-put`
  (1389 to 1392: `(~(put ju back.c) r b)` next to `(~(put by call.c) b r)`) and in `+ska-cole-restore` (1399:
  both emptied).
* `pendNext pend core core' ov p`: `pend.jets` after a poke, from `pend` and `core.jets` before it, `core.jets`
  after it, the ovum and the product.  What each issued poke does to `pend.jets`, by reading the Hoon:
  - `%fast` with reset: `~` (`+ska-cole-restore`, 1401);
  - `%fast` without reset: `((uni-ju pend) ((dif-ju core.reg) old))` (10012): the registrations that the poke
    added to `core`;
  - `%full`: `((uni-ju pend) new-cores)` (1920), `new-cores` the `+gas:ju` of the pairs `[pax tem]` of `new.regs`
    (1912), which the Hoon hands to its caller in the product (`%ir`, flopped) and does not store;
  - `%dire`: no write of `long-ska`;
  - `%jets` (not issued): `~` (`+ska-cole-settle`, 1391).
  And to `back.cole`: `%fast` with reset rebuilds it with `call` (1399, then `+ska-cole-update` on the bells of
  `code`); `%full` adds the new bells that get a ring (`+ska-cole-update`, 1356); `%fast` without reset and
  `%dire` do not write it.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Jug

open Nock Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Ana Formalization.SkaModel.Total

section Generic

variable {M : Type → Type → Type} [Treap M] {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν]

/-- `+get:ju`: the set under a key, `~` where there is none. -/
def getJu (a : M κ (M ν Unit)) (k : κ) : M ν Unit := (Treap.get a k).getD Treap.empty

/-- `+uni:in`. -/
def uniIn (a b : M ν Unit) : M ν Unit := (Treap.rap b).foldl (fun s p => Treap.put s p.1 ()) a

/-- `+put:ju`. -/
def putJu (a : M κ (M ν Unit)) (k : κ) (v : ν) : M κ (M ν Unit) := Treap.put a k (Treap.put (getJu a k) v ())

/-- `+gas:ju`. -/
def gasJu (a : M κ (M ν Unit)) (l : List (κ × ν)) : M κ (M ν Unit) := l.foldl (fun a p => putJu a p.1 p.2) a

/-- **`+uni-ju`** (Hoon 1071): `a` with every set of `b` united into the set under its key. -/
def uniJu (a b : M κ (M ν Unit)) : M κ (M ν Unit) :=
  (Treap.rap b).foldl (fun a p => Treap.put a p.1 (uniIn (getJu a p.1) p.2)) a

/-- **`+dif-ju`** (Hoon 1080): `a` without the members of `b`: a key of `a` that `b` does not have keeps its set
(`(~(dif by a) b)`); one that `b` has keeps the members that are not under it in `b`, and goes when none is
left. -/
def difJu (a b : M κ (M ν Unit)) : M κ (M ν Unit) :=
  (Treap.rap a).foldl (fun c p =>
    match Treap.get b p.1 with
    | none => c
    | some r =>
      let s := Treap.dif p.2 r
      if (Treap.tap s).isEmpty then c else Treap.put c p.1 s) (Treap.dif a b)

/-- The inverse of a map as a jug: under each value the keys that have it (`back.cole` of `call.cole`). -/
def invJu (c : M κ ν) : M ν (M κ Unit) := (Treap.rap c).foldl (fun a p => putJu a p.2 p.1) Treap.empty

end Generic

/-! ## Nouns -/

/-- The nodes of the noun of a treap, in pre-order. -/
def nodes : Noun → List Noun
  | Noun.cell n (Noun.cell l r) => n :: (nodes l ++ nodes r)
  | _ => []

/-- The set that a noun reads as: its nodes. -/
noncomputable def setOf (n : Noun) : FinMap Noun Unit := (nodes n).foldl (fun s x => Treap.put s x ()) Treap.empty

/-- The jug that a noun reads as: its nodes `[key set]`. -/
noncomputable def jugOf (n : Noun) : FinMap Noun (FinMap Noun Unit) :=
  (nodes n).foldl (fun a x =>
    match x with
    | Noun.cell k v => Treap.put a k (setOf v)
    | _ => a) Treap.empty

/-- The noun of a jug. -/
noncomputable def jugNoun {κ ν : Type} [TKey κ] [TKey ν] (P : FinMap κ (FinMap ν Unit)) : Noun :=
  P.toNoun FinMap.setNoun

/-- **The noun of a jug is a jug.** -/
theorem jugOK_jugNoun {κ ν : Type} [TKey κ] [TKey ν] (P : FinMap κ (FinMap ν Unit)) : JugOK (jugNoun P) := by
  refine ⟨FinMap.isMap_toNoun _ P, fun k s h => ?_⟩
  obtain ⟨k', v, -, -, rfl⟩ := (FinMap.get_toNoun _ P k s).1 h
  exact FinMap.isSet_setNoun v

/-- The noun of a jug with no key is `~`. -/
theorem jugNoun_of_none {κ ν : Type} [TKey κ] [TKey ν] {P : FinMap κ (FinMap ν Unit)} (h : ∀ k, P.1 k = none) :
    jugNoun P = A 0 := by
  unfold jugNoun FinMap.toNoun
  generalize P.supp = L
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [List.foldl_cons, FinMap.step, h]
    exact ih

/-! ## The frame -/

/-- **`back.cole`**: the inverse jug of `call.cole`. -/
noncomputable def backNoun (cole : FinMap Bell Noun) : Noun := jugNoun (invJu cole)

/-- `back.cole` of the empty `call.cole` is `~`. -/
theorem backNoun_empty : backNoun (Treap.empty : FinMap Bell Noun) = A 0 := by
  have e : Treap.rap (Treap.empty : FinMap Bell Noun) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
    have h := (Treap.mem_rap (Treap.empty : FinMap Bell Noun) p.1 p.2).mp hp
    rw [Treap.get_empty] at h
    cases h
  unfold backNoun invJu
  rw [e]
  exact jugNoun_of_none (fun _ => rfl)

/-- The pairs `[pax tem]` of the list of registrations of a product (`[pax tem clue]` each). -/
def newPairs : Noun → List (Noun × Noun)
  | Noun.cell (Noun.cell pax (Noun.cell tem _)) t => (pax, tem) :: newPairs t
  | _ => []

/-- **`pend.jets` after a poke** (see the head of the file for the Hoon lines). -/
noncomputable def pendNext {Map : Type → Type} (pend core core' : Noun) (ov : Ovum) (p : Prod Map) : Noun :=
  match ov with
  | Ovum.fast true _ => A 0
  | Ovum.fast false _ => jugNoun (uniJu (jugOf pend) (difJu (jugOf core') (jugOf core)))
  | Ovum.full _ _ =>
    match p with
    | Prod.ir _ _ new => jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs new)))
    | _ => pend
  | _ => pend

/-- **`pend.jets` stays a jug.** -/
theorem jugOK_pendNext {Map : Type → Type} {pend : Noun} (h : JugOK pend) (core core' : Noun) (ov : Ovum) (p : Prod Map) :
    JugOK (pendNext pend core core' ov p) := by
  unfold pendNext
  cases ov with
  | fast r q =>
    cases r with
    | true => exact jugOK_nil
    | false => exact jugOK_jugNoun _
  | full s f =>
    cases p with
    | ir b c new => exact jugOK_jugNoun _
    | nil => exact h
    | drop l => exact h
  | dire b m => exact h
  | jets q => exact h

end Jug
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Jug.jugOK_jugNoun
#print axioms Formalization.SkaModel.Jug.backNoun_empty
#print axioms Formalization.SkaModel.Jug.jugOK_pendNext
