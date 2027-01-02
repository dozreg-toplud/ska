import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.Types
import proofs.Model.Ska.FuelSame
import proofs.Model.Ska.Sock
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Analysis/NommSem.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

/-- `+$ev-val`: the value of a fold with the parts it does not know.  `konst` is a noun that is known, `rest a` what
is at the axis `a` of the subject that the fold began with, `pair` a cell of two values. -/
inductive EvVal where
  | konst (n : Noun)
  | rest (a : Nat)
  | pair (h t : EvVal)
deriving DecidableEq

/-- The noun of a value: the tags are `%k`, `%r`, `%c`. -/
def EvVal.toNoun : EvVal → Noun
  | konst n => C (A 107) n
  | rest a => C (A 114) (A a)
  | pair h t => C (A 99) (C h.toNoun t.toNoun)

/-- The fields `a=sock` and `e=(unit ev-val)` of `info-2`: what the call site knows of the callee's subject
(`+know` writes it; the scan leaves it `*sock`), and the product that a fold of the call gave in part. -/
structure SiteK where
  sock : Sock
  val : Option EvVal := none
deriving DecidableEq

/-- Where a sock is asked of a site, its field `a`. -/
instance : Coe SiteK Sock := ⟨SiteK.sock⟩

/-- `+$nomm`.  `info` is `info-2`, `[b=bell k=(unit *) a=sock e=(unit ev-val)]`: the callee, a memoization key, and
the two fields of `SiteK`. -/
inductive Nomm where
  | cons (p q : Nomm)
  | n0 (p : Nat)
  | n1 (p : Noun)
  | n2 (p q : Nomm) (info : Option (Bell × Option Noun × SiteK))
  | n3 (p : Nomm)
  | n4 (p : Nomm)
  | n5 (p q : Nomm)
  | n6 (p q r : Nomm)
  | n7 (p q : Nomm)
  | n10 (a : Nat) (v q : Nomm)
  | n11s (tag : Nat) (q : Nomm) (body : Noun)
  | n11d (tag : Nat) (h q : Nomm) (body : Noun)
  | n12 (p q : Nomm)
  | mean (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun)

/-- One level of the semantics of a nomm: `go` runs a sub-nomm, `mk` runs
plain Nock (an indirect call). -/
def nommStep (lib : Lib) (gul : Noun) (code : Bell → Option Nomm)
    (go : Trace → Noun → Nomm → Option Tone) (mk : Trace → Noun → Noun → Option Tone)
    (trace : Trace) (s : Noun) : Nomm → Option Tone
  | Nomm.cons p q =>
      tbind (go trace s p) fun a => tbind (go trace s q) fun b => some (Tone.zero (C a b))
  | Nomm.n0 axis =>
      match slot? axis s with
      | none => some (Tone.two trace)
      | some p => some (Tone.zero p)
  | Nomm.n1 k => some (Tone.zero k)
  | Nomm.n2 p q none =>
      tbind (go trace s p) fun s' => tbind (go trace s q) fun f' => mk trace s' f'
  | Nomm.n2 p q (some (b, _)) =>
      tbind (go trace s p) fun s' => tbind (go trace s q) fun _ =>
        (code b).bind fun nb => go trace s' nb
  | Nomm.n3 p => tbind (go trace s p) fun x => some (Tone.zero (wut x))
  | Nomm.n4 p => tbind (go trace s p) fun x =>
      match x with
      | Noun.cell _ _ => some (Tone.two trace)
      | Noun.atom a => some (Tone.zero (A (a + 1)))
  | Nomm.n5 p q => tbind (go trace s p) fun x => tbind (go trace s q) fun y =>
      some (Tone.zero (eqCode x y))
  | Nomm.n6 p q r => tbind (go trace s p) fun t =>
      match t with
      | Noun.atom 0 => go trace s q
      | Noun.atom 1 => go trace s r
      | _ => some (Tone.two trace)
  | Nomm.n7 p q => tbind (go trace s p) fun s' => go trace s' q
  | Nomm.n10 a v q =>
      if a = 0 then some (Tone.two trace) else
      tbind (go trace s q) fun t => tbind (go trace s v) fun x =>
        match edit? a x t with
        | none => some (Tone.two trace)
        | some r => some (Tone.zero r)
  | Nomm.n11s _ q _ => tbind (go trace s q) fun p => some (Tone.zero p)
  | Nomm.n11d tag h q _ => tbind (go trace s h) fun c =>
      tbind (go (if stopTag tag then (tag, c) :: trace else trace) s q) fun p =>
        some (Tone.zero p)
  | Nomm.n12 p q =>
      tbind (go trace s p) fun r => tbind (go trace s q) fun path =>
        if gul = A 0 then some (Tone.two trace) else
        (lib.slam gul (C r path)).bind fun res => (scryDecode res).bind fun d =>
          match d with
          | ScryRes.block => some (Tone.one path)
          | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r path) :: trace))
          | ScryRes.val v => some (Tone.zero v)
  | Nomm.mean p _ q _ _ => tbind (go trace s p) fun trap =>
      tbind (go ((Tag.mean, trap) :: trace) s q) fun x => some (Tone.zero x)

/-- The semantics of a nomm, with fuel. -/
def nommF (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) :
    Nat → Trace → Noun → Nomm → Option Tone
  | 0 => fun _ _ _ => none
  | n + 1 => nommStep lib gul code (nommF lib gul code n) (minkF lib gul n)

/-- The products of the formula `b` on the subjects of `P`, from any scry gate. -/
def Img (lib : Lib) (P : Noun → Prop) (b : Noun) : Noun → Prop :=
  fun y => ∃ x gul, P x ∧ Mink lib gul [] x b (Tone.zero y)

/-- The subjects `[*[x b] x]` of the body of `[8 b c]`. -/
def Img8 (lib : Lib) (P : Noun → Prop) (b : Noun) : Noun → Prop :=
  fun z => ∃ x y gul, P x ∧ Mink lib gul [] x b (Tone.zero y) ∧ z = C y x

/-- `+mink` crashes on `f` with the trace as it is, on every subject: an atom,
or a formula whose first operand is no formula. -/
def CrashesAtOnce (lib : Lib) (f : Noun) : Prop :=
  ∀ gul t s, Mink lib gul t s f (Tone.two t)

/-- The noun that a value stands for, on the subject `y` that the fold began with; `none` where the subject has no
such axis. -/
def EvVal.denote (y : Noun) : EvVal → Option Noun
  | konst n => some n
  | rest a => slot? a y
  | pair h t => (h.denote y).bind fun h => (t.denote y).map fun t => C h t

/-- What is true of the site of a call on a subject `y` that the call passes: `y` fits the sock of the site, and
where the site has the product of a fold, every product of the callee's formula `g` on `y` is what that value
stands for on `y`. -/
structure SiteFits (lib : Lib) (g : Noun) (a : SiteK) (y : Noun) : Prop where
  sock : FitsStrict a.sock y
  val : ∀ v, a.val = some v → ∀ gul z, Mink lib gul [] y g (Tone.zero z) → v.denote y = some z

/-- **The invariant of nomm.**  `Annot lib code P f n`: the nomm `n` stands
for the formula `f` on the subjects of `P`, with the callees' nomms in
`code`. -/
inductive Annot (lib : Lib) (code : Bell → Option Nomm) : (Noun → Prop) → Noun → Nomm → Prop where
  | cons {P a1 a2 b p q} : Annot lib code P (C a1 a2) p → Annot lib code P b q →
      Annot lib code P (C (C a1 a2) b) (Nomm.cons p q)
  | n0 {P axis} : Annot lib code P (slot axis) (Nomm.n0 axis)
  | n1 {P k} : Annot lib code P (quote k) (Nomm.n1 k)
  /-- An indirect call. -/
  | indirect {P b c p q} : Annot lib code P b p → Annot lib code P c q →
      Annot lib code P (n3 (A 2) b c) (Nomm.n2 p q none)
  /-- A direct call of the bell `bl`, which has a nomm in the table (`CodeOK`
  says what it is).  The last premise (`SiteFits`) is the invariant of the sock `a` that `+know` writes into the call's
  info: whenever the call is reached, the callee's subject fits `a` in the strict reading (`FitsStrict`: where
  `a` has a cell cape, also `[| |]`, the subject is a cell).  The soft test of the call trusts it
  (`+cell-sound`).  The same premise says of the product of a fold (the field `e`) that it is the product. -/
  | direct {P b c p q bl k} {a : SiteK} {nb} : Annot lib code P b p → Annot lib code P c q →
      code bl = some nb →
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → Fits bl.less y) →
      (∀ x gul g, P x → Mink lib gul [] x c (Tone.zero g) → g = bl.fol) →
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → SiteFits lib bl.fol a y) →
      Annot lib code P (n3 (A 2) b c) (Nomm.n2 p q (some (bl, k, a)))
  /-- An inlined call of the formula `g`: the formula-formula `c` is dropped,
  so it must return `g` on every subject, at the same fuels on every subject
  ((FUEL-SAME): the Hoon drops it only behind `+safe-fol-fol`). -/
  | inline {P b c g p q} : Annot lib code P b p →
      (∀ x gul, P x → Mink lib gul [] x c (Tone.zero g)) →
      Annot lib code (Img lib P b) g q →
      FuelSame lib P c →
      Annot lib code P (n3 (A 2) b c) (Nomm.n7 p q)
  /-- A call of the formula `g` that returns `v` on every subject it gets, at the same fuels on each ((FUEL-SAME)):
  the fold of a call by `+ev`.  The two operands stay, for the crashes they may have, and the call is dropped. -/
  | foldKeep {P b c g p q v} : Annot lib code P b p → Annot lib code P c q →
      (∀ x gul y, P x → Mink lib gul [] x c (Tone.zero y) → y = g) →
      (∀ y gul, Img lib P b y → Mink lib gul [] y g (Tone.zero v)) →
      FuelSame lib (Img lib P b) g →
      Annot lib code P (n3 (A 2) b c) (Nomm.n7 (Nomm.cons p q) (Nomm.n1 v))
  | n3 {P b p} : Annot lib code P b p → Annot lib code P (n2 (A 3) b) (Nomm.n3 p)
  | n4 {P b p} : Annot lib code P b p → Annot lib code P (n2 (A 4) b) (Nomm.n4 p)
  | n5 {P b c p q} : Annot lib code P b p → Annot lib code P c q →
      Annot lib code P (n3 (A 5) b c) (Nomm.n5 p q)
  | n6 {P b c d p q r} : Annot lib code P b p → Annot lib code P c q → Annot lib code P d r →
      Annot lib code P (n4 (A 6) b c d) (Nomm.n6 p q r)
  | n7 {P b c p q} : Annot lib code P b p → Annot lib code (Img lib P b) c q →
      Annot lib code P (n3 (A 7) b c) (Nomm.n7 p q)
  /-- `[8 b c]` as `[7 [b 0 1] c]`. -/
  | n8 {P b c p q} : Annot lib code P b p → Annot lib code (Img8 lib P b) c q →
      Annot lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p (Nomm.n0 1)) q)
  /-- `[9 a c]` as `[7 c 2 [0 1] 0 a]`. -/
  | n9 {P axis c q r} : Annot lib code P c q →
      Annot lib code (Img lib P c) (n3 (A 2) (slot 1) (slot axis)) r →
      Annot lib code P (n3 (A 9) (A axis) c) (Nomm.n7 q r)
  | n10 {P axis v t p q} : axis ≠ 0 → Annot lib code P v p → Annot lib code P t q →
      Annot lib code P (n3 (A 10) (n2 (A axis) v) t) (Nomm.n10 axis p q)
  | n11s {P tag q f} : Annot lib code P f q →
      Annot lib code P (n3 (A 11) (A tag) f) (Nomm.n11s tag q f)
  | n11d {P tag h f p q} : Annot lib code P h p → Annot lib code P f q →
      Annot lib code P (n3 (A 11) (C (A tag) h) f) (Nomm.n11d tag p q f)
  /-- `[11 [t h] f]` whose tag `t` is a cell names no hint: as under the tag
  `%$`, the clue is computed and dropped, and the nomm is that of
  `[11 [%$ h] f]`. -/
  | n11c {P x y h f p q} : Annot lib code P h p → Annot lib code P f q →
      Annot lib code P (n3 (A 11) (C (C x y) h) f) (Nomm.n11d 0 p q f)
  /-- A `%mean` whose trap's arm is known: `b` is the bell of the direct call
  of that arm (`?>  ?=([%2 * * ^] nomm.call)` of `fol-loop`), so it has a nomm.
  The bell is that of the call `[%2 [%0 1] %0 2]` on the product of the trap
  formula `h` (Hoon 2975 to 2985), so the two last premises read as those of
  `direct` at `b := slot 1`, `c := slot 2`: every product of `h` fits the
  bell's sock, and it is a cell whose head is the bell's formula.  The last
  premise: the bell's formula is a cell (`+fol-loop` makes the bell only behind
  `?=(^ data.sock.prod.f)`, and `+validate-bell` asserts it). -/
  | mean {P h f p q b k} : Annot lib code P h p → Annot lib code P f q → (∃ nb, code b = some nb) →
      (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → Fits b.less y) →
      (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → ∃ t, y = C b.fol t) →
      (∃ a c, b.fol = C a c) →
      Annot lib code P (n3 (A 11) (C (A Tag.mean) h) f) (Nomm.mean p b q f k)
  | n12 {P b c p q} : Annot lib code P b p → Annot lib code P c q →
      Annot lib code P (n3 (A 12) b c) (Nomm.n12 p q)
  /-- `%bare` inside a formula: an indirect call of the hinted formula itself,
  which `+eval-top` gives to `+mink`. -/
  | bare {P f} : isBare f = true → Annot lib code P f (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) none)
  /-- `[11 [%memo h] f]` with a safe clue: the call of `f` on the subject,
  `[2 [0 1] 1 f]`, memoized.  The clue is dropped, so it must return, at the
  same fuels on every subject ((FUEL-SAME)). -/
  | memo {P h f nm} : (∀ x gul, P x → ∃ c, Mink lib gul [] x h (Tone.zero c)) →
      Annot lib code P (n3 (A 2) (slot 1) (quote f)) nm →
      FuelSame lib P h →
      Annot lib code P (n3 (A 11) (C (A Tag.memo) h) f) nm
  /-- The default case of `fol-loop`: a crash, for formulas on which `+mink`
  crashes at once, at the same fuels on every subject ((FUEL-SAME); the
  producers crash at the fuel 1 or 2 on every subject, `shape_other_fuel`,
  `fuelSame_of_one`).  `CrashesAtOnce` alone has no fuel: the formula
  `[6 [0 2] [0 0] [7 [0 3] [0 0]]]` crashes with the trace as it is on every
  subject, at the fuel 2 on `[0 0]` and at the fuel 3 on `[1 0]`. -/
  | crash {P f} : CrashesAtOnce lib f → FuelSame lib P f → Annot lib code P f (Nomm.n0 0)
  /-- A computation that `+know` folds: the formula returns `v` on every
  subject, at the same fuels on every subject ((FUEL-SAME)), so its nomm is
  the literal. -/
  | fold {P f v} : (∀ x gul, P x → Mink lib gul [] x f (Tone.zero v)) → FuelSame lib P f →
      Annot lib code P f (Nomm.n1 v)
  /-- A `%6` whose condition returns `0` on every subject: `+know` keeps the
  nomm of the branch taken.  The dropped condition returns at the same fuels
  on every subject ((FUEL-SAME)). -/
  | six0 {P b c d q} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 0))) → Annot lib code P c q →
      FuelSame lib P b →
      Annot lib code P (n4 (A 6) b c d) q
  /-- A `%6` whose condition returns `1` on every subject. -/
  | six1 {P b c d r} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 1))) → Annot lib code P d r →
      FuelSame lib P b →
      Annot lib code P (n4 (A 6) b c d) r
  /-- `[8 b c]` whose pushed subject `+know` folded to a literal (`r`, for
  `[0 1]`). -/
  | n8g {P b c p r q} : Annot lib code P b p → Annot lib code P (slot 1) r →
      Annot lib code (Img8 lib P b) c q →
      Annot lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p r) q)
  /-- `[8 b c]` whose pushed pair `+know` folded whole: `b` returns `y` on
  every subject, and the subject is `d`. -/
  | n8l {P b c y d q} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero y) ∧ x = d) →
      Annot lib code (Img8 lib P b) c q →
      Annot lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.n1 (C y d)) q)
  /-- `%bare` on a subject that `+know` knows whole: the subject is a literal. -/
  | bareLit {P f d} : isBare f = true → (∀ x, P x → x = d) →
      Annot lib code P f (Nomm.n2 (Nomm.n1 d) (Nomm.n1 f) none)

end SkaModel
end Formalization
