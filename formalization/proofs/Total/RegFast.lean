import proofs.Total.ColeMatch
import proofs.Link.Analysis.HeSock
import proofs.Link.Hoon.TapBy
import proofs.Link.Hoon.Ju
import proofs.Link.Hoon.UniIn
import proofs.Sound.Analysis.Bake

/-!
# The registrations: `regs`, and the gates that `+register-fast` calls

`regs` (Hoon 764) as a type, and the models of the library gates and small arms that `+register-fast` (Hoon 1165)
and `+register-template` (Hoon 1258) call.  The two arms themselves are in `RegFastTyped.lean`.

* The sets and the jugs of the nouns are the models of `proofs/Link/Hoon`: `putInF mugF` is `+put:in`,
  `hasInF mugF` `+has:in`, `juGetF mugF`, `juHasF mugF`, `juPutF mugF` are `+get:ju`, `+has:ju`, `+put:ju`
  (`Sets.lean`, `Ju.lean`: each has its spec under `IsMap` / `IsSet` and is linked to the Nock of its gate);
  `getF mugF`, `putF mugF` are `+get:by`, `+put:by`; `tapF` (`TapBy.lean`) is `+tap:in`; `hasByN` is `+has:by`.
* `setUniN`: `+uni:in`; `setUniF` is its loop with fuel (the relation `UniR` of `proofs/Link/Hoon/UniIn.lean` is the same
  loop, one constructor per branch; `RegFastUni.lean` joins the two).
* `met3`, `cat3`, `scotUd`, `saneTas`: `(met 3 a)`, `(cat 3 a b)`, `(scot %ud a)`, `((sane %tas) a)`.
* `safeN`: `+safe` (Hoon 1046) as "is not `~`"; `fastParent`: `+fast-parent` (Hoon 1117).
* `Pax`, `Tem`, `Regs`: a path of a registration, a template, `regs`.  Every value of `Regs` is a value the Hoon
  can hold (the jugs are treaps, the templates are tidy socks, the paths are lists of atoms that are not empty), so
  nothing is asked of the registrations as an invariant of the state.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

/-! ## Sets and jugs on nouns -/

/-- The loop of `+uni:in` (hoon.hoon 1399), with fuel. -/
def setUniF : Nat → Noun → Noun → Option Noun
  | 0, _, _ => none
  | _ + 1, a, Noun.atom 0 => some a
  | _ + 1, Noun.atom 0, b => some b
  | n + 1, Noun.cell na (Noun.cell la ra), Noun.cell nb (Noun.cell lb rb) =>
    if nb = na then
      (setUniF n la lb).bind fun l => (setUniF n ra rb).map fun r => C nb (C l r)
    else if morF mugF na nb then
      if gorF mugF nb na then
        (setUniF n la (C nb (C lb (A 0)))).bind fun l => setUniF n (C na (C l ra)) rb
      else
        (setUniF n ra (C nb (C (A 0) rb))).bind fun r => setUniF n (C na (C la r)) lb
    else if gorF mugF na nb then
      (setUniF n (C na (C la (A 0))) lb).bind fun l => setUniF n ra (C nb (C l rb))
    else
      (setUniF n (C na (C (A 0) ra)) rb).bind fun r => setUniF n la (C nb (C lb r))
  | _ + 1, _, _ => none

/-- The fuel of `+uni:in` on two sets of `m` nodes together: `1 + 2 + .. + (m + 1)` (enough: `uniPF_of_sets`,
`RegFastUni.lean`). -/
def uniFuel : Nat → Nat
  | 0 => 1
  | m + 1 => uniFuel m + m + 2

/-- `+uni:in`. -/
def setUniN (a b : Noun) : Option Noun :=
  if a = b then some a else setUniF (uniFuel (uniSz a + uniSz b)) a b

/-- `+has:by` (hoon.hoon 1729). -/
def hasByN (a b : Noun) : Option Bool := (getF mugF b a).map fun u => decide (u ≠ A 0)

/-! ## Atoms as text -/

/-- `(met 3 a)`: the bytes of an atom. -/
def met3 (n : Nat) : Nat := if h : n = 0 then 0 else met3 (n / 256) + 1
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- The bytes of an atom, the low one first. -/
def bytes3 (n : Nat) : List Nat := if h : n = 0 then [] else n % 256 :: bytes3 (n / 256)
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- The atom of a text, its first character the low byte. -/
def cordOf : List Nat → Nat
  | [] => 0
  | c :: t => c + 256 * cordOf t

/-- `(cat 3 a b)` (hoon.hoon 785). -/
def cat3 (a b : Nat) : Nat := a + b * 256 ^ met3 a

/-- A dot after every three digits, on the digits from the low one. -/
def udDots : List Nat → List Nat
  | a :: b :: c :: d :: t => a :: b :: c :: 46 :: udDots (d :: t)
  | l => l
termination_by l => l.length

/-- `(scot %ud a)`: the decimal digits, a dot between the groups of three. -/
def scotUd (n : Nat) : Nat := cordOf (udDots ((Nat.toDigits 10 n).reverse.map Char.toNat)).reverse

/-- `((sane %tas) a)` (hoon.hoon 4871). -/
def saneTas (b : Nat) : Bool :=
  match bytes3 b with
  | [] => true
  | c :: t => decide (97 ≤ c ∧ c ≤ 122) &&
      t.all fun c => decide (97 ≤ c ∧ c ≤ 122) || c == 45 || decide (48 ≤ c ∧ c ≤ 57)

/-- The `label` of `+register-fast` (Hoon 1181 to 1183); `none` where the name of the clue is neither an atom nor
a pair of atoms. -/
def labelOf : Noun → Option Nat
  | Noun.atom a => some a
  | Noun.cell (Noun.atom a) (Noun.atom b) => some (cat3 a (scotUd b))
  | _ => none

/-! ## `+safe`, `+fast-parent` -/

/-- `+safe` (Hoon 1046) does not give `~`. -/
def safeN : Noun → Bool
  | Noun.cell (Noun.atom 1) _ => true
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom a) p@(Noun.cell _ _)) => stopTag a && safeN p
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom a) h@(Noun.cell _ _)) p@(Noun.cell _ _)) =>
    stopTag a && safeN h && safeN p
  | Noun.cell p@(Noun.cell _ _) q@(Noun.cell _ _) => safeN p && safeN q
  | _ => false

/-- `+fast-parent` (Hoon 1117): `none` a failure, `some none` a root, `some (some axis)` a child. -/
def fastParent : Noun → Option (Option Nat)
  | Noun.cell (Noun.atom 1) (Noun.atom 0) => some none
  | Noun.cell (Noun.atom 0) (Noun.atom p) => some (some p)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom _) p@(Noun.cell _ _)) => fastParent p
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom _) f@(Noun.cell _ _)) p@(Noun.cell _ _)) =>
    if safeN f then fastParent p else none
  | _ => none

/-- `+flop` on the noun of a list. -/
def flopN : Noun → Noun → Noun
  | Noun.cell h t, acc => flopN t (C h acc)
  | _, acc => acc

/-! ## The registrations -/

/-- **A path of a registration**, `(lest knot)`: `~[label]` of a root, `[label i.past]` of a child (Hoon 1200,
1230), `pax=(lest knot)` of a `%fast` ovum.  It is never empty. -/
structure Pax where
  head : Nat
  tail : List Nat
  deriving DecidableEq, Repr

/-- The path as a list, the `path` of a `ring`. -/
def Pax.toList (p : Pax) : List Nat := p.head :: p.tail

def Pax.toNoun (p : Pax) : Noun := listNoun A p.toList

theorem listNoun_atoms_inj : ∀ a b : List Nat, listNoun A a = listNoun A b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listNoun] at h
  | _ :: _, [], h => by simp [listNoun] at h
  | x :: a, y :: b, h => by
    simp only [listNoun, Noun.cell.injEq, Noun.atom.injEq] at h
    rw [h.1, listNoun_atoms_inj a b h.2]

@[simp] theorem Pax.toNoun_mk (h : Nat) (t : List Nat) : Pax.toNoun ⟨h, t⟩ = C (A h) (listNoun A t) := rfl

theorem Pax.toNoun_inj_iff {a b : Pax} : a.toNoun = b.toNoun ↔ a = b := by
  constructor
  · intro h
    have e := listNoun_atoms_inj _ _ h
    cases a; cases b
    simp only [Pax.toList, List.cons.injEq] at e
    rw [e.1, e.2]
  · rintro rfl
    rfl

instance : TKey Pax := ⟨Pax.toNoun, fun _ _ h => Pax.toNoun_inj_iff.1 h⟩

/-- **A template of a registration**: a tidy sock that is not `%void`, what the normalization of
`+register-template` (Hoon 1262 to 1276) gives after `?>  ?=(^ tem)`. -/
abbrev Tem : Type := {k : Sock // Tidy k ∧ k ≠ Sock.void}

def Tem.toNoun (t : Tem) : Noun := t.1.toNoun

@[simp] theorem Tem.toNoun_mk (s : Sock) (h : Tidy s ∧ s ≠ Sock.void) : Tem.toNoun ⟨s, h⟩ = s.toNoun := rfl

theorem Tem.toNoun_inj_iff {a b : Tem} : a.toNoun = b.toNoun ↔ a = b :=
  ⟨fun h => Subtype.ext (Sock.toNoun_inj _ _ h), fun h => h ▸ rfl⟩

instance : TKey Tem := ⟨Tem.toNoun, fun _ _ h => Tem.toNoun_inj_iff.1 h⟩

/-- `cape.tem`. -/
def Tem.cape (t : Tem) : Cape :=
  match t.1 with
  | Sock.mk c _ => c
  | Sock.void => Cape.no

/-- `data.tem`. -/
def Tem.data (t : Tem) : Noun :=
  match t.1 with
  | Sock.mk _ d => d
  | Sock.void => A 0

@[simp] theorem Tem.cape_mk (c : Cape) (d : Noun) (h : Tidy (Sock.mk c d) ∧ Sock.mk c d ≠ Sock.void) :
    Tem.cape ⟨Sock.mk c d, h⟩ = c := rfl

@[simp] theorem Tem.data_mk (c : Cape) (d : Noun) (h : Tidy (Sock.mk c d) ∧ Sock.mk c d ≠ Sock.void) :
    Tem.data ⟨Sock.mk c d, h⟩ = d := rfl

open Classical in
/-- A sock as a template: `none` where it is `%void` or not tidy. -/
noncomputable def Tem.ofSock? (k : Sock) : Option Tem := if h : Tidy k ∧ k ≠ Sock.void then some ⟨k, h⟩ else none

theorem Tem.ofSock?_of {k : Sock} (h : Tidy k ∧ k ≠ Sock.void) : Tem.ofSock? k = some ⟨k, h⟩ := dite_eq_left h

theorem Tem.ofSock?_some {k : Sock} {t : Tem} (h : Tem.ofSock? k = some t) : t.1 = k := by
  unfold Tem.ofSock? at h
  split at h
  · cases h; rfl
  · cases h

/-- The noun of a jug, `(jug κ ν)`: a map of sets. -/
noncomputable abbrev _root_.Formalization.Compiler.FinMap.jugNoun {κ ν : Type} [TKey κ] [TKey ν]
    (a : Compiler.FinMap κ (Compiler.FinMap ν Unit)) : Noun :=
  Treap.toNoun (fun s : Compiler.FinMap ν Unit => Treap.setNoun s) a

/-- **`regs`** (Hoon 764): `root=(jug * path)`, `core=(jug path sock)`, `batt=(jug ^ path)`, `arms=(jug ^ path)`,
`new=(list [pax=path tem=sock clue=*])`. -/
structure Regs where
  root : Compiler.FinMap Noun (Compiler.FinMap Pax Unit)
  core : Compiler.FinMap Pax (Compiler.FinMap Tem Unit)
  batt : Compiler.FinMap Noun (Compiler.FinMap Pax Unit)
  arms : Compiler.FinMap Noun (Compiler.FinMap Pax Unit)
  new : List (Pax × Tem × Noun)

/-- An entry of `new.regs` as a noun. -/
def newNoun (e : Pax × Tem × Noun) : Noun := C e.1.toNoun (C e.2.1.toNoun e.2.2)

/-- The noun of `regs`. -/
noncomputable def Regs.toNoun (r : Regs) : Noun :=
  C r.root.jugNoun (C r.core.jugNoun (C r.batt.jugNoun (C r.arms.jugNoun (listNoun newNoun r.new))))

/-- `regs` with nothing registered (`*regs`). -/
def Regs.empty : Regs := ⟨Compiler.FinMap.empty, Compiler.FinMap.empty, Compiler.FinMap.empty, Compiler.FinMap.empty, []⟩

/-- **The readers of the registrations** (`RegsX`, `ColeMatch.lean`): `+cole-match` walks the tree of `core` and
the poke hands `new` out, so each is read as its noun. -/
noncomputable def XN : RegsX Regs where
  core := fun r => r.core.jugNoun
  arms := fun r => r.arms.jugNoun
  new := fun r => listNoun newNoun r.new.reverse
  fresh := fun r => { r with new := [] }

/-- **Every key of the noun of `core` is the noun of a path.** -/
theorem XN_core_keys (r : Regs) {k s : Noun} (h : Get (XN.core r) k s) : ∃ p : Pax, k = p.toNoun := by
  obtain ⟨p, _, -, rfl, -⟩ := (Compiler.FinMap.get_toNoun _ r.core k s).1 h
  exact ⟨p, rfl⟩

/-- The noun of a path is the noun of the list of its atoms. -/
theorem Pax.toNoun_eq (p : Pax) : p.toNoun = listNoun A p.toList := rfl

end Formalization.SkaModel.Total
