import lemmas.Run.Run

/-! # The laws of the arms of the `%6` case (SPEC-SIX section 4) as Props

`SpecRun.lean` section 3, unchanged.  No theorem here. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 3. The laws of SPEC-SIX section 4 -/

/-- Law 1, `+kerf`. -/
def eqKerf (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (out pro : Nat) (v : Noun) : Eqn :=
  Run (w.holding pro v) s' (jmp0 out) [] ≐ RunNex w s nex v

def lawKerf : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (out pro : Nat), kerfS nex s = some ((out, pro), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [nex.laz] = true → (eqKerf w s s' nex out pro v).holdsIn w s'

/-- Law 1, `+lazy-shut`. -/
def eqLazyShut (w : World σ) (s s' : GenSf TM) (o : Nat) (laz laz' : Lazy LS) (v : Noun) : Eqn :=
  Run w s' (jmp0 o) (about v o laz') ≐ Run w s (jmp0 o) (about v o laz)

def lawLazyShut : Prop :=
  ∀ (s s' : GenSf TM) (o : Nat) (laz laz' : Lazy LS), lazyShutS o laz s = some (laz', s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [laz] = true → (eqLazyShut w s s' o laz laz' v).holdsIn w s'

/-- Law 2, `+fork-sure`: the copy `suri` at the block `oi` (`i` is `0` or `1`). -/
def eqForkSure (w : World σ) (s s' : GenSf TM) (sur : Sure LS) (o : Nat) (suri : Sure LS) (oi : Nat) (v : Noun) : Eqn :=
  Run w s' (jmp0 oi) [⟨oi, suri, v⟩] ≐ Run w s (jmp0 o) [⟨o, sur, v⟩]

def lawForkSure : Prop :=
  ∀ (s s' : GenSf TM) (sur sur0 sur1 : Sure LS) (o o0 o1 : Nat),
    liftS (forkSure sur o o0 o1) s = some ((sur0, sur1), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [ofSure sur] = true →
      (eqForkSure w s s' sur o sur0 o0 v).holdsIn w s' ∧ (eqForkSure w s s' sur o sur1 o1 v).holdsIn w s'

/-- Law 3, `+fork`: with `r-cond` holding `i`, the side `nexi`. -/
def eqFork (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (rc : Nat) (i : Nat) (nexi : NextL LS) (v : Noun) : Eqn :=
  RunNex (w.holding rc (A i)) s' nexi v ≐ RunNex (w.holding rc (A i)) s nex v

def lawFork : Prop :=
  ∀ (s s' : GenSf TM) (nex nex0 nex1 : NextL LS) (rc : Nat), liftS (forkL nex rc) s = some ((nex0, nex1), s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [nex.laz] = true →
      (eqFork w s s' nex rc 0 nex0 v).holdsIn w s' ∧ (eqFork w s s' nex rc 1 nex1 v).holdsIn w s'

/-- Law 4, `+sect`: from the start `b` of a branch (`yes` or `nuh`) with the result, as from the end of that branch. -/
def eqSect (w : World σ) (s s' : GenSf TM) (lazy : Lazy LS) (b : Nat) (nexi : NextL LS) (v : Noun) : Eqn :=
  Run w s' (jmp0 b) (about v b lazy) ≐ RunNex w s nexi v

/-- The store of law 4: `r-cond`, where the `%6` has one, holds `i`. -/
def condIs (w : World σ) (rc : Option Nat) (i : Nat) : Prop :=
  ∀ r, rc = some r → HoonMap.get w.store r = some (some (A i))

def lawSect : Prop :=
  ∀ (s s' : GenSf TM) (nex0 nex1 : NextL LS) (o0 o1 : Nat) (rb : List Nat) (cb cw : TM (Nat × List Nat))
    (lazy : Lazy LS) (yes nuh : Nat),
    liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some ((lazy, yes, nuh), s') →
    ∀ {σ : Type} (w : World σ) (rc : Option Nat) (v : Noun),
      w.ok s [nex0.laz, nex1.laz] = true → w.undefined s = true →
      (condIs w rc 0 → (eqSect w s s' lazy yes nex0 v).holdsIn w s') ∧
      (condIs w rc 1 → (eqSect w s s' lazy nuh nex1 v).holdsIn w s')

/-- A request as a noun-free key: block, need, looks. -/
def Req.key (q : Req) : Nat × Need × List Nat := (q.o, q.sur.ned, HoonSet.toList q.sur.lok)

/-- The requests of a need that ask something, as keys. -/
def asks (l : Lazy LS) : List (Nat × Need × List Nat) :=
  ((about (A 0) 0 l).filter fun q => !(q.sur.ned == Need.none && (HoonSet.toList q.sur.lok).isEmpty)).map Req.key

/-- Law 5, `+past-fork`: the same requests at the same blocks. -/
def lawPastFork : Prop :=
  ∀ (cod : Bell → Option Bool) (laz laz' : Lazy LS) (nom : Nomm), pastFork cod laz nom = some laz' →
    (asks laz').Perm (asks laz)

/-- Law 6, `+copy`. -/
def eqCopy (w : World σ) (s s' : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) (v : Noun) : Eqn :=
  RunNex w s' nex v ≐ RunNex w s first v (about v first.th.there second)

def lawCopy : Prop :=
  ∀ (s s' : GenSf TM) (first nex : NextL LS) (second : Lazy LS), liftS (copyL first second) s = some (nex, s') →
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [first.laz, second] = true →
      (eqCopy w s s' first second nex v).holdsIn w s'

/-- The premise of law 7: the part of `v` at `p` is the part of `x` at `a`, for every pair of `+pass-both`. -/
def passes (q r : Nomm) (v x : Noun) : Bool :=
  match passBoth q r with
  | some ps => ps.all fun pa => slot? pa.1 v == slot? pa.2 x
  | Option.none => false

/-- Law 7, `+leap`. -/
def eqLeap (w : World σ) (s : GenSf TM) (t : Jmp) (laz rest : Lazy LS) (bys : List (Lazy LS)) (v x : Noun) : Eqn :=
  Run w s t (about v t.there laz) ≐ Run w s t (about v t.there rest ++ bys.flatMap (about x t.there))

def lawLeap : Prop :=
  ∀ (laz rest : Lazy LS) (bys : List (Lazy LS)) (q r : Nomm), leap laz q r = some (some (rest, bys)) →
    ∀ {σ : Type} (w : World σ) (s : GenSf TM) (t : Jmp) (v x : Noun), passes q r v x = true →
      w.ok s [laz] = true → (eqLeap w s t laz rest bys v x).holdsIn w s

end Formalization.SkaModel.RunSpec
