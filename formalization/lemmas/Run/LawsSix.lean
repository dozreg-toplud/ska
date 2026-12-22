import lemmas.Run.Run

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The laws of the arms of the `%6` case (SPEC-SIX section 4, SPEC-LAX section 3) as Props

Restated on 2026-12-15 for the compiler of `005da1b5` (the lax join and the flat lazy need).  No theorem here.

1. The laws of SPEC-SIX that the flat need keeps: `+kerf`, `+fork-sure`, `+sect`, `+copy`, each with the forms of
   its requests.  The laws of `+lazy-shut`, `+fork`, `+past-fork` and `+leap` went with their arms.
2. The laws of SPEC-LAX: `+lax-whole` and `+lax-parts` (L1), `+copy-need-make-ops` (L2), `+lay-of` (L3),
   `+lax-ord` and `+lazy-want` (L4), `+meet` (L5), `+lerf` (L6).

A law about requests reads "for every form of the requests on the left there is a form of the requests on the
right": the code on the left chooses how it hands each `%lax` part on. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 3. The laws of SPEC-SIX section 4 on the flat need -/

/-- Law 1, `+kerf`: from `out` with the noun in `pro`, as from the target with the need met for the noun.  Every
`%lax` part of the need is met whole (`+kern-need` meets it by `+lax-whole`). -/
def eqKerf (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (out pro : Nat) (v : Noun) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) (w.holding pro v) s' (jmp0 out) [] ≐ RunNex (gul := gul) w s nex v whole

def lawKerf (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (out pro : Nat), kerfS nex s = some ((out, pro), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [nex.laz] = true → (eqKerf (gul := gul) w s s' nex out pro v).holdsIn w s'

/-- Law 2, `+fork-sure`: the copy `suri` at the block `oi` (`i` is `0` or `1`). -/
def eqForkSure (w : World σ) (s s' : GenSf TM) (sur : Sure LS) (o : Nat) (suri : Sure LS) (oi : Nat) (v : Noun)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) w s' (jmp0 oi) [⟨oi, suri, v, f⟩] ≐ Run (gul := gul) w s (jmp0 o) [⟨o, sur, v, f'⟩]

def lawForkSure (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (sur sur0 sur1 : Sure LS) (o o0 o1 : Nat),
    liftS (forkSure sur o o0 o1) s = some ((sur0, sur1), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form), w.ok s [ofSure sur] = true →
      (∃ f', (eqForkSure (gul := gul) w s s' sur o sur0 o0 v f f').holdsIn w s') ∧
      (∃ f', (eqForkSure (gul := gul) w s s' sur o sur1 o1 v f f').holdsIn w s')

/-- Law 4, `+sect`: from the start `b` of a branch (`yes` or `nuh`) with the need of the fork, as from the end of
that branch with its need.  The registers are the same, so the form is. -/
def eqSect (w : World σ) (s s' : GenSf TM) (lazy : Lazy LS) (b : Nat) (nexi : NextL LS) (v : Noun) (f : Form) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) w s' (jmp0 b) (about v b lazy f) ≐ RunNex (gul := gul) w s nexi v f

def lawSect (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex0 nex1 : NextL LS) (o0 o1 : Nat) (rb : List Nat) (cb cw : TM (Nat × List Nat))
    (lazy : Lazy LS) (yes nuh : Nat),
    liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some ((lazy, yes, nuh), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form),
      w.ok s [nex0.laz, nex1.laz] = true → w.undefined s = true →
      (eqSect (gul := gul) w s s' lazy yes nex0 v f).holdsIn w s' ∧ (eqSect (gul := gul) w s s' lazy nuh nex1 v f).holdsIn w s'

/-- Law 6, `+copy`: the one need at the new block, as the two needs of the same noun at the old target. -/
def eqCopy (w : World σ) (s s' : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) (v : Noun)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s' nex v f ≐ RunNex (gul := gul) w s first v f' (about v first.th.there second f')

/-- Corrected on 2026-12-16 to what the tower proves (`copy_law` of `lemmas/RunS/RunCopyLaw.lean`): the law as
first written was false of hand-built needs.  The premises are invariants of the needs of the compiler: (TAG) of
both needs (no two entries of one need at one block), no pair of two `%none`s in the second need (two such pairs
merge into `%none`, which an atom meets and the two needs do not), and no register named twice by the two needs.
(LAXIN) of both is in `World.ok`.  The theorem has in addition the well-formedness of the state and of the `next`
as Props (`StOK`, `GoalN`), where `World.ok` has their executable part. -/
def lawCopy (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (first nex : NextL LS) (second : Lazy LS), copyLS first second s = some (nex, s') →
    KeysOK first.laz → KeysOK second → NormA second → (lazyRegs first.laz ++ lazyRegs second).Nodup →
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form), w.ok s [first.laz, second] = true →
      ∃ f', (eqCopy (gul := gul) w s s' first second nex v f f').holdsIn w s'

/-! ## 4. The laws of SPEC-LAX -/

/-- A need with no look. -/
abbrev nedS (n : Need) : Sure LS := ⟨n, HoonSet.empty⟩

/-- Two stores hold the same in every register. -/
def sameStore (a b : Regs) : Prop := ∀ k, HoonMap.get a k = HoonMap.get b k

/-- **L1, `+lax-whole`**: on a store where `src` holds the noun `x`, the ops meet the need `[%lax g r h t]` for
`x` whole, as (LAX) says, with 0 in every register of the parts, and change nothing else. -/
def lawLaxWhole (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (tr : Trace) (src g r : Nat) (h t : Need) (x : Noun) (m : Regs),
    HoonMap.get m src = some (some x) → src ∉ g :: r :: (flattenNeed h ++ flattenNeed t) →
    ∃ m', runOps O gul st m tr (laxWholeOps src g r h t) = some (Tone.zero (A 0), m', tr, st) ∧
      sameStore m' (fillWhole (fun _ => A 0) g r h t x m)

/-- **L1, `+lax-parts`**: the ops put 1 into the flag and 0 into the register, and change nothing else: with the
parts met, the need is met in parts. -/
def lawLaxParts (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (tr : Trace) (g r : Nat) (m : Regs),
    ∃ m', runOps O gul st m tr (laxPartsOps g r) = some (Tone.zero (A 0), m', tr, st) ∧
      sameStore m' (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (A 0)))

/-- **L2, `+copy-need-make-ops`**, as its callers use it: the ops go in front of the body of block `o`.  A run
from any block `j` under any other requests: with the one need met for the noun at `o`, as with the two needs
met for it there. -/
def eqCopyNeed (w : World σ) (s s' : GenSf TM) (o : Nat) (l r ned : Need) (v : Noun) (j : Jmp) (rq : List Req)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) w s' j (⟨o, nedS ned, v, f⟩ :: rq) ≐ Run (gul := gul) w s j (⟨o, nedS l, v, f'⟩ :: ⟨o, nedS r, v, f'⟩ :: rq)

/-- Corrected on 2026-12-16 to what the tower proves (`copyNeed_sem` of `lemmas/RunS/RunCopyNeed.lean`): no pair
of two `%none`s in either need (the theorem asks only that no two such pairs meet, `PairOK`), and no register
named twice by the two needs.  (LAXIN) of both is in `World.ok`. -/
def lawCopyNeed (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (o : Nat) (l r ned : Need) (ops : List Pole),
    liftS (do let x ← copyNeed l r []; addOps o x.2; pure x) s = some ((ned, ops), s') →
    NoPNN l → NoPNN r → (flattenNeed l ++ flattenNeed r).Nodup →
    ∀ {σ : Type} (w : World σ) (v : Noun) (j : Jmp) (rq : List Req) (f : Form),
      w.ok s [ofSure (nedS l), ofSure (nedS r)] = true →
      ∃ f', (eqCopyNeed (gul := gul) w s s' o l r ned v j rq f f').holdsIn w s'

/-- A noun fits a `$lay`: where the lay is a cell the noun is a cell whose halves fit, and nothing fits `%x`.
`%w` and `%p` say nothing about the noun. -/
def fitsLay : Lay → Noun → Bool
  | Lay.w, _ => true
  | Lay.p, _ => true
  | Lay.x, _ => false
  | Lay.cell h t, Noun.cell a b => fitsLay h a && fitsLay t b
  | Lay.cell _ _, Noun.atom _ => false

/-- **L3, `+lay-of`**: the product of a formula fits the lay of the formula, for a subject that fits the lay of
the subject. -/
def lawLayOf (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (nm : Nomm) (sub lay : Lay) (s v : Noun) (fuel : Nat) (t : Trace), layOf nm sub = some lay →
    fitsLay sub s = true → nommF libT gul code fuel t s nm = some (Tone.zero v) → fitsLay lay v = true

/-- A noun has the parts that a shape names: a `%lax` part names none. -/
def hasPartsOrd : NeedOrd → Noun → Bool
  | NeedOrd.none, _ => true
  | NeedOrd.this, _ => true
  | NeedOrd.lax _ _, _ => true
  | NeedOrd.pair p q, Noun.cell a b => hasPartsOrd p a && hasPartsOrd q b
  | NeedOrd.pair _ _, Noun.atom _ => false
  | NeedOrd.both p q, Noun.cell a b => hasPartsOrd p a && hasPartsOrd q b
  | NeedOrd.both _ _, Noun.atom _ => false

/-- **L4, `+lax-ord`**: a noun that fits the lay of either branch has every part that the need names. -/
def lawLaxOrd : Prop :=
  ∀ (s : NeedOrd) (a b : Lay) (v : Noun), fitsLay a v = true ∨ fitsLay b v = true →
    hasPartsOrd (laxOrd s a b) v = true

/-- **L4, `+lazy-want`**: a noun that has the parts of the want has the parts of the need of every block, and
the axes that the block looks at. -/
def lawLazyWant : Prop :=
  ∀ (laz : Lazy LS) (want : NeedOrd) (v : Noun), lazyWant laz = some want → hasPartsOrd want v = true →
    ∀ q ∈ about v 0 laz whole, hasParts q.sur v = true

/-- The same world with the registers of the need `l` holding the parts of `v` in the form `f`. -/
def World.having (w : World σ) (l : Need) (v : Noun) (f : Form) : World σ :=
  { w with store := (fillNeed f l v w.store).getD w.store }

/-- **L5, `+meet`**: a run from any block `j` under any other requests, with the need `l` met for the noun: as
with the need `t` met for it at the lazy block `o`. -/
def eqMeet (w : World σ) (s s' : GenSf TM) (o : Nat) (l t : Need) (v : Noun) (j : Jmp) (rq : List Req)
    (f f' : Form) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) (w.having l v f) s' j rq ≐ Run (gul := gul) (w.having l v f) s j (⟨o, nedS t, v, f'⟩ :: rq)

/-- Corrected on 2026-12-16 to what the tower proves (`meet_law` of `lemmas/RunS/RunMeetLax.lean`, premises
`MPre`): the registers of `t` are named once, none is a proxy, and none is a register of `l`.  (LAXIN) of `t` is in
`World.ok`. -/
def lawMeet (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (o : Nat) (l t : Need), liftS (meet o l t) s = some ((), s') →
    (flattenNeed t).Nodup → (∀ x ∈ flattenNeed t, HoonMap.get s.g.cond x = none) →
    (∀ x ∈ flattenNeed l, x ∉ flattenNeed t) →
    ∀ {σ : Type} (w : World σ) (v : Noun) (j : Jmp) (rq : List Req) (f : Form),
      (w.having l v f).ok s [ofSure (nedS t)] = true → laxIn false l = true → hasParts (nedS l) v = true →
      ∃ f', (eqMeet (gul := gul) w s s' o l t v j rq f f').holdsIn w s'

/-- The need that `+lerf` asks of the product of the fork: `(lax-ord (lazy-want laz) (lay-of q %p) (lay-of r %p))`
on the entries of the need. -/
def loOf (laz : Lazy LS) (q r : Nomm) : Option NeedOrd :=
  (lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS)).bind fun w => (layOf q Lay.p).bind fun a => (layOf r Lay.p).map fun b =>
    laxOrd w a b

/-- **L6, `+lerf`**, where it answers `[~ nex']`: from the new block with the one sure need met for the noun, as
from the target with the lazy need met for it. -/
def eqLerf (w : World σ) (s s' : GenSf TM) (nex nex' : NextL LS) (v : Noun) (f f' : Form) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s' nex' v f ≐ RunNex (gul := gul) w s nex v f'

def lawLerf (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex nex' : NextL LS) (q r : Nomm) (lo : NeedOrd),
    lerfS nex q r s = some (some nex', s') → loOf nex.laz q r = some lo →
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form), w.ok s [nex.laz] = true → hasPartsOrd lo v = true →
      ∃ f', (eqLerf (gul := gul) w s s' nex nex' v f f').holdsIn w s'

/-- **L6, `+lerf`**, where it answers `~`: nothing is emitted. -/
def lawLerfNone : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (q r : Nomm), lerfS nex q r s = some (Option.none, s') → s' = s

end Formalization.SkaModel.RunSpec
