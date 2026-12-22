import lemmas.Total.ColeMatch
import lemmas.Hoon.TapBy
import lemmas.Ska.Bake

/-!
# `+register-fast` and `+register-template` on the nouns of the registrations (track TOT, run eighteen, 2 a)

Until here `+register-fast` was the field `registerFast` of `Env`, an oracle in the rows.  This is its model, arm by
arm, on a concrete `regs` (Hoon 712): five nouns, `root` a `(jug * path)`, `core` a `(jug path sock)`, `batt` and
`arms` a `(jug ^ path)`, `new` a list, each the noun the Hoon holds (a treap ordered by `+gor` and `+mor` of the
real `mug`).  A crash is `none`; every definition is computable.

* `setPutN`, `setUniN`: `+put:in`, `+uni:in` on the noun of a set (`setUniF` is the loop of `+uni:in`, fuelled);
  `getJuN`, `hasByN`, `hasJuN`, `putJuN`: `+get:ju`, `+has:by`, `+has:ju`, `+put:ju`; `tapF` (`lemmas/Hoon/TapBy`)
  is `+tap:in`, `getF mugF`, `putF mugF` are `+get:by`, `+put:by`.
* `met3`, `cat3`, `scotUd`, `saneTas`: `(met 3 a)`, `(cat 3 a b)`, `(scot %ud a)`, `((sane %tas) a)`.
* `safeN`: `+safe` (Hoon 990) as "is not `~`"; `fastParent`: `+fast-parent` (Hoon 1061).
* `indexArms`: `+index-arms` (Hoon 1234).
* `registerTemplateN`: `+register-template` (Hoon 1202); the normalization of the template (1206 to 1220) is
  `normCD` of `lemmas/Ska/Bake.lean` (the same text as `+norm-sock`).
* `registerFastN`: `+register-fast` (Hoon 1109): `(miss, regs)`, `miss` true where a child registration found no
  parent.

WHERE THE HOON CAN CRASH and the model is `none`: `+huge:so` on a template that is not tidy; `-.data` of the
normalization on a cell cape over an atom; the `?>` of `+register-template` (a void template, a battery that is not
a known cell, a root template that is not known whole); a jug that is not the noun of a treap.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

/-! ## Sets and jugs on nouns -/

/-- `+put:in` (hoon.hoon 1351). -/
def setPutN (b : Noun) : Noun → Option Noun
  | Noun.atom 0 => some (C b (C (A 0) (A 0)))
  | Noun.cell n (Noun.cell l r) =>
    if b = n then some (C n (C l r))
    else if gorF mugF b n then
      match setPutN b l with
      | some (Noun.cell cn (Noun.cell cl cr)) =>
        if morF mugF n cn then some (C n (C (C cn (C cl cr)) r)) else some (C cn (C cl (C n (C cr r))))
      | _ => none
    else
      match setPutN b r with
      | some (Noun.cell cn (Noun.cell cl cr)) =>
        if morF mugF n cn then some (C n (C l (C cn (C cl cr)))) else some (C cn (C (C n (C l cl)) cr))
      | _ => none
  | _ => none

/-- The loop of `+uni:in` (hoon.hoon 1396), with fuel. -/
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

/-- The nodes of the noun of a set or a map. -/
def tsize : Noun → Nat
  | Noun.cell _ (Noun.cell l r) => tsize l + tsize r + 1
  | _ => 0

/-- `+uni:in`. -/
def setUniN (a b : Noun) : Option Noun :=
  if a = b then some a else setUniF ((tsize a + tsize b) * (tsize a + tsize b) + (tsize a + tsize b) + 2) a b

/-- `+get:ju` (hoon.hoon 1765). -/
def getJuN (a b : Noun) : Option Noun :=
  (getF mugF b a).map fun u => match u with
    | Noun.cell _ v => v
    | _ => A 0

/-- `+has:by` (hoon.hoon 1550). -/
def hasByN (a b : Noun) : Option Bool := (getF mugF b a).map fun u => decide (u ≠ A 0)

/-- `+has:ju` (hoon.hoon 1770). -/
def hasJuN (a b c : Noun) : Option Bool := (getJuN a b).map (setHasN c)

/-- `+put:ju` (hoon.hoon 1775). -/
def putJuN (a b c : Noun) : Option Noun :=
  (getJuN a b).bind fun d => (setPutN c d).bind fun s => putF mugF b s a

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

/-- `((sane %tas) a)` (hoon.hoon 4267). -/
def saneTas (b : Nat) : Bool :=
  match bytes3 b with
  | [] => true
  | c :: t => decide (97 ≤ c ∧ c ≤ 122) &&
      t.all fun c => decide (97 ≤ c ∧ c ≤ 122) || c == 45 || decide (48 ≤ c ∧ c ≤ 57)

/-- The `label` of `+register-fast` (Hoon 1125 to 1127); `none` where the name of the clue is neither an atom nor
a pair of atoms. -/
def labelOf : Noun → Option Nat
  | Noun.atom a => some a
  | Noun.cell (Noun.atom a) (Noun.atom b) => some (cat3 a (scotUd b))
  | _ => none

/-! ## `+safe`, `+fast-parent` -/

/-- `+safe` (Hoon 990) does not give `~`. -/
def safeN : Noun → Bool
  | Noun.cell (Noun.atom 1) _ => true
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom a) p@(Noun.cell _ _)) => stopTag a && safeN p
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom a) h@(Noun.cell _ _)) p@(Noun.cell _ _)) =>
    stopTag a && safeN h && safeN p
  | Noun.cell p@(Noun.cell _ _) q@(Noun.cell _ _) => safeN p && safeN q
  | _ => false

/-- `+fast-parent` (Hoon 1061): `none` a failure, `some none` a root, `some (some axis)` a child. -/
def fastParent : Noun → Option (Option Nat)
  | Noun.cell (Noun.atom 1) (Noun.atom 0) => some none
  | Noun.cell (Noun.atom 0) (Noun.atom p) => some (some p)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom _) p@(Noun.cell _ _)) => fastParent p
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom _) f@(Noun.cell _ _)) p@(Noun.cell _ _)) =>
    if safeN f then fastParent p else none
  | _ => none

/-! ## The registrations -/

/-- `regs` (Hoon 712), each field the noun the Hoon holds. -/
structure Regs where
  root : Noun
  core : Noun
  batt : Noun
  arms : Noun
  new : Noun
  deriving DecidableEq

/-- The noun of `regs`. -/
def Regs.toNoun (r : Regs) : Noun := C r.root (C r.core (C r.batt (C r.arms r.new)))

/-- `regs` from its noun. -/
def Regs.ofNoun? : Noun → Option Regs
  | Noun.cell ro (Noun.cell c (Noun.cell b (Noun.cell a n))) => some ⟨ro, c, b, a, n⟩
  | _ => none

/-- The loop of `+index-arms` (Hoon 1239 to 1244). -/
def indexLoop (pax : Noun) : Noun → Noun → Option Noun
  | Noun.cell h t, arms =>
    (putJuN arms (C h t) pax).bind fun arms =>
      match h with
      | Noun.cell _ _ =>
        (indexLoop pax h arms).bind fun arms =>
          match t with
          | Noun.cell _ _ => indexLoop pax t arms
          | _ => some arms
      | _ => some arms
  | _, _ => none

/-- `+index-arms` (Hoon 1234). -/
def indexArms (batt pax arms : Noun) : Option Noun :=
  (hasJuN arms batt pax).bind fun has => if has then some arms else indexLoop pax batt arms

/-- `+register-template` (Hoon 1202). -/
def registerTemplateN (pax : Noun) (tem : Sock) (clue : Noun) (reg : Regs) : Option Regs :=
  match tem with
  | Sock.void => none
  | Sock.mk c d =>
    (normCD c d).bind fun n =>
      let temN := C n.1.toNoun n.2
      (hasJuN reg.core pax temN).bind fun has =>
        if has then some reg else
        match So.hed (Sock.mk n.1 n.2) with
        | Sock.mk bc (Noun.cell bh bt) =>
          if !Ca.all bc then none else
          (putJuN reg.core pax temN).bind fun core =>
            (indexArms (C bh bt) pax reg.arms).bind fun arms =>
              match pax with
              | Noun.cell _ (Noun.atom 0) =>
                if !Ca.all n.1 then none else
                (putJuN reg.root n.2 pax).map fun root =>
                  ⟨root, core, reg.batt, arms, C (C pax (C temN clue)) reg.new⟩
              | _ =>
                (putJuN reg.batt (C bh bt) pax).map fun batt =>
                  ⟨reg.root, core, batt, arms, C (C pax (C temN clue)) reg.new⟩
        | _ => none

/-- `sock-loop` of `+register-fast` (Hoon 1178 to 1190) on the list of the templates of a path: the template of the
child, where a template of the parent holds of `fore`. -/
def rfSocks (fore : Sock) (battD : Noun) (axis : Nat) : Noun → Option (Option Sock)
  | Noun.cell s t =>
    (sockOfNoun? s).bind fun i =>
      (So.huge i fore).bind fun h =>
        if h then (So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C battD (A 0))) axis i).map some
        else rfSocks fore battD axis t
  | _ => some none

/-- `past-loop` of `+register-fast` (Hoon 1171 to 1190) on the list of the candidate paths of the parent. -/
def rfPast (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (clue : Noun) (reg : Regs) :
    Noun → Option (Bool × Regs)
  | Noun.cell p t =>
    (getJuN reg.core p).bind fun set =>
      (tapF set (A 0)).bind fun socks =>
        (rfSocks fore battD axis socks).bind fun m =>
          match m with
          | some tem => (registerTemplateN (C (A label) p) tem clue reg).map fun r => (false, r)
          | none => rfPast label fore battD axis clue reg t
  | _ => some (true, reg)

/-- The candidate paths of the parent, `past` of `+register-fast` (Hoon 1154 to 1168): the root registrations of
the noun of `fore`, where it is known whole, with the registrations of its battery. -/
def rfCands (fore : Sock) (reg : Regs) : Option Noun :=
  match fore with
  | Sock.void => none
  | Sock.mk fc fd =>
    (hasByN reg.root fd).bind fun hasRoot =>
      (if !hasRoot then some (A 0) else if !Ca.all fc then some (A 0) else getJuN reg.root fd).bind fun s1 =>
        (match So.pullLoop fc fd 2 with
          | Sock.mk bc (Noun.cell bh bt) => if Ca.all bc then getJuN reg.batt (C bh bt) else some (A 0)
          | _ => some (A 0)).bind fun s2 =>
          (setUniN s1 s2).bind fun u => tapF u (A 0)

/-- **`+register-fast`** (Hoon 1109) on the products of the hint and of the hinted formula: whether a child
registration missed its parent, and the registrations. -/
def registerFastN (clue prod : Sock) (reg : Regs) : Option (Bool × Regs) :=
  match clue, prod with
  | Sock.void, _ => some (false, reg)
  | _, Sock.void => some (false, reg)
  | Sock.mk cc cd, Sock.mk pc pd =>
    if !Ca.all cc then some (false, reg) else
    match cd with
    | Noun.cell name (Noun.cell (Noun.cell dh dt) _) =>
      match labelOf name with
      | none => some (false, reg)
      | some label =>
        if !saneTas label then some (false, reg) else
        match fastParent (C dh dt) with
        | none => some (false, reg)
        | some none =>
          if !Ca.all pc then some (false, reg) else
          match pd with
          | Noun.cell (Noun.cell _ _) _ =>
            (registerTemplateN (C (A label) (A 0)) (Sock.mk pc pd) cd reg).map fun r => (false, r)
          | _ => some (false, reg)
        | some (some axis) =>
          if !(decide (axis > 1) && cap axis == 3) then some (false, reg) else
          match So.pullLoop pc pd 2 with
          | Sock.mk bc (Noun.cell bh bt) =>
            if !Ca.all bc then some (false, reg) else
            let fore := So.pullLoop pc pd axis
            (rfCands fore reg).bind fun past => rfPast label fore (C bh bt) axis cd reg past
          | _ => some (false, reg)
    | _ => some (false, reg)

/-- `+register-fast` on the noun of `regs`. -/
def registerFastNoun (clue prod : Sock) (r : Noun) : Option (Bool × Noun) :=
  (Regs.ofNoun? r).bind fun reg => (registerFastN clue prod reg).map fun p => (p.1, p.2.toNoun)

/-- **The readers of the registrations** (`RegsX`, `ColeMatch.lean`) on `Regs`. -/
def flopN : Noun → Noun → Noun
  | Noun.cell h t, acc => flopN t (C h acc)
  | _, acc => acc

def XN : RegsX Regs where
  core := Regs.core
  arms := Regs.arms
  new := fun r => flopN r.new (A 0)
  fresh := fun r => { r with new := A 0 }

end Formalization.SkaModel.Total
