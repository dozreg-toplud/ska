import lemmas.Run.LawRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The laws of the arms outside the `%6` case (SPEC-RUN sections 4, 6, 8) as Props

`SpecRun.lean` sections 4, 6 and 7, unchanged.  No theorem here. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 4. The laws of SPEC-RUN: the plain arms -/

/-- A request that no noun meets: a crash on entry to its block. -/
def Req.never (o : Nat) : Req := ⟨o, ⟨Need.pair Need.none Need.none, HoonSet.empty⟩, A 0⟩

/-- A crash on entry to the target of the jump `t`. -/
def crashAt (w : World σ) (s : GenSf TM) (t : Jmp) (gul : Noun := A 0) : Option Tone := Run (gul := gul) w s t [Req.never t.there]

/-! Laws 9, 10 and 11 (`+simple-next`, `+bomb`, `+from`) were here.  They are proved since 2026-12-16 as parts of
the case `[%0 ax]`, restated in `lemmas/RunS/RunZero.lean`: `+bomb` as `bomb_eq` and `bomb_run`, `+simple-next`
as `simple_done`, `simple_pick` and `zero_via_run`, `+from` as `fillReq_from`, `fillReq_from_none` (one request)
and `zero_next_run`, `zero_next_crash` (a need, with `+soft-from`).  The law of the case is `law_zero`. -/

/-- Law 12, `+split`. -/
def eqSplit (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (hed tel : Lazy LS) (o : Nat) (a b : Noun) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) w s' (jmp0 o) (about a o hed ++ about b o tel) ≐ RunNex (gul := gul) w s nex (C a b)

def lawSplit (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (hed tel : Lazy LS) (o : Nat),
    liftS (splitL nex) s = some ((hed, tel, o), s') →
    ∀ {σ : Type} (w : World σ) (a b : Noun), w.ok s [nex.laz] = true → (eqSplit (gul := gul) w s s' nex hed tel o a b).holdsIn w s'

/-- Law 13, `+into`: `d` is the new part, `r` the noun it is put into. -/
def eqInto (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (axe : Nat) (don rec : Lazy LS) (o : Nat) (d r : Noun) (gul : Noun := A 0) :
    Eqn :=
  Run (gul := gul) w s' (jmp0 o) (about d o don ++ about r o rec) ≐
  match edit? axe d r with
  | some x => RunNex (gul := gul) w s nex x
  | Option.none => crashAt (gul := gul) w s' (jmp0 o)

def lawInto (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (axe : Nat) (don rec : Lazy LS) (o : Nat),
    liftS (intoL nex axe) s = some ((don, rec, o), s') →
    ∀ {σ : Type} (w : World σ) (d r : Noun), w.ok s [nex.laz] = true → (eqInto (gul := gul) w s s' nex axe don rec o d r).holdsIn w s'

/-- Law 14, `+mede`. -/
def eqMede (w : World σ) (s s' : GenSf TM) (th : Jmp) (som : Noun) (laz : Lazy LS) (o : Nat) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) w s' (jmp0 o) [] ≐ Run (gul := gul) w s th (about som th.there laz)

def lawMede (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (th : Jmp) (som : Noun) (laz : Lazy LS) (o : Nat), medeLS th som laz s = some (o, s') →
    ∀ {σ : Type} (w : World σ), w.ok s [laz] = true → (eqMede (gul := gul) w s s' th som laz o).holdsIn w s'

/-- Law 15, `+collapse-lazy-atom`, when it returns `~`: the need asks nothing. -/
def eqCollapseNone (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s nex v ≐ Run (gul := gul) w s nex.th []

/-- Law 15, `+collapse-lazy-atom`, when it returns `[~ r o]`: for an atom `a`. -/
def eqCollapse (w : World σ) (s s' : GenSf TM) (nex : NextL LS) (r o : Nat) (a : Nat) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) (w.holding r (A a)) s' (jmp0 o) [] ≐ RunNex (gul := gul) w s nex (A a)

def lawCollapseLazyAtom (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex : NextL LS) (res : Option (Nat × Nat)), collapseLazyAtomLS nex s = some (res, s') →
    ∀ {σ : Type} (w : World σ), w.ok s [nex.laz] = true →
      match res with
      | Option.none => ∀ v : Noun, (eqCollapseNone (gul := gul) w s' nex v).holdsIn w s'
      | some (r, o) => ∀ a : Nat, (eqCollapse (gul := gul) w s s' nex r o a).holdsIn w s'

/-- Law 16, `+forl`: from the block `oi` of the loobean `i`. -/
def eqForl (w : World σ) (s s' : GenSf TM) (r o : Nat) (i : Nat) (oi : Nat) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) w s' (jmp0 oi) [] ≐ Run (gul := gul) (w.holding r (A i)) s (jmp0 o) []

def lawForl (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (r o z o1 : Nat), liftS (forl r o) s = some ((z, o1), s') →
    ∀ {σ : Type} (w : World σ), w.ok s [] = true → (eqForl (gul := gul) w s s' r o 0 z).holdsIn w s' ∧ (eqForl (gul := gul) w s s' r o 1 o1).holdsIn w s'

/-- The result of an arm asks what its argument asked: laws 17, 18 and 19. -/
def eqSame (w : World σ) (s s' : GenSf TM) (nex nex' : NextL LS) (v : Noun) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s' nex' v ≐ RunNex (gul := gul) w s nex v

/-- A sure part that asks nothing. -/
def emptySure (sur : Sure LS) : Bool := sur.ned == Need.none && (HoonSet.toList sur.lok).isEmpty

/-- Law 17, `+past`: the same requests, and the result may ride on the run of `nom`. -/
def lawPast (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (cod : Bell → Option Bool) (nex nex' : NextL LS) (nom : Nomm) (region : List Nat),
    liftS (pastL cod nex nom region) s = some (nex', s') →
    rides cod nom nex'.laz = true ∧
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [nex.laz] = true → (eqSame (gul := gul) w s s' nex nex' v).holdsIn w s'

/-- What `+past-if` leaves at the target: nothing, or a need that `+sound` says a product of `nom` meets. -/
def soundAt (snd : Nomm → NeedOrd → Bool) (nom : Nomm) (sur : Sure LS) : Bool :=
  emptySure sur || (HoonSet.small sur.lok && snd nom (needToOrd sur.ned))

/-- Law 18, `+past-if`: the same requests, and the sure part of the result is `soundAt`. -/
def lawPastIf (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (snd : Nomm → NeedOrd → Bool) (nex nex' : NextL LS) (nom : Nomm) (region : List Nat),
    liftS (pastIfL snd nex nom region) s = some (nex', s') →
    soundAt snd nom nex'.laz.sure = true ∧
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [nex.laz] = true → (eqSame (gul := gul) w s s' nex nex' v).holdsIn w s'

/-- Law 19, `+lazy-bound`: the same requests, and nothing is left at the target. -/
def lawLazyBound (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (nex nex' : NextL LS) (region : List Nat), liftS (lazyBound nex region) s = some (nex', s') →
    (emptySure nex'.laz.sure && nex'.laz.fork.isEmpty) = true ∧
    ∀ {σ : Type} (w : World σ) (v : Noun), w.ok s [nex.laz] = true → (eqSame (gul := gul) w s s' nex nex' v).holdsIn w s'

/-! ## 6. The direct call -/

/-- `b on x`: the nomm of the callee in the code table, on the subject `x`. -/
def callOf (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (b : Bell) (x : Noun) (gul : Noun := A 0) : Option Tone :=
  (code b).bind fun nm => nommF libT gul code fuel w.trace x nm

/-- The noun has the parts that the cape knows, equal to those of the data. -/
def fitsSock : Cape → Noun → Noun → Bool
  | Cape.yes, d, x => d == x
  | Cape.no, _, _ => true
  | Cape.cell h t, Noun.cell dh dt, Noun.cell a b => fitsSock h dh a && fitsSock t dt b
  | Cape.cell _ _, _, _ => false

/-- The subject fits the bell: it has the known parts of the sock of the bell. -/
def bellFits (b : Bell) (x : Noun) : Bool :=
  match b.less with
  | Sock.mk c d => fitsSock c d x
  | Sock.void => false

/-- A need as a sure need that looks at nothing. -/
def sureOf (n : Need) : Sure LS := ⟨n, HoonSet.empty⟩

/-- The registers of `ned` are distinct and no need of `ls` names one. -/
def apart (ned : Need) (ls : List (Lazy LS)) : Bool :=
  (flattenNeed ned).eraseDups.length == (flattenNeed ned).length &&
  (flattenNeed ned).all fun r => ls.all fun l => !(lazyRegs l).contains r

/-- What law 20 says of `+need-ord-alloc-regs`: the shape of the argument, registers that are new and distinct,
and no block. -/
def allocOK (s s' : GenSf TM) (ord : NeedOrd) (ned : Need) : Bool :=
  decide (needToOrd ned = ord) && (flattenNeed ned).eraseDups.length == (flattenNeed ned).length &&
  (flattenNeed ned).all (fun r => s.g.re ≤ r && r < s'.g.re) && s'.g.bo == s.g.bo

def lawAllocRegs : Prop :=
  ∀ (s s' : GenSf TM) (ord : NeedOrd) (ned : Need), liftS (needOrdAllocRegs ord) s = some (ned, s') →
    allocOK s s' ord ned = true

/-- The blocks of the direct call under `mono` `|` (lines 4011 to 4053): a jump under `%done` with no key, else
`simple-next`, `+kerf` and the call op, and `+soft-new` when `sof`. -/
def callBlocks (env : CallEnv) (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL LS) (sof : Bool) :
    CMS TM Nat :=
  match key, goal with
  | Option.none, CGoalL.done => do
      let o ← liftS (emit ⟨[], [], jumpOpR b (env.ring b) Option.none (flattenNeed subNed)⟩)
      if sof then softNew o 1 b (env.ring b) subNed (env.sure b) 0 0
      pure o
  | Option.none, g => do
      let nex ← liftS (simpleNextL g)
      let (out, pro) ← kerfS nex
      let o ← liftS (emit ⟨[], [callOpR b (env.ring b) Option.none Option.none (flattenNeed subNed) pro],
        Termin.hop (jmp0 out)⟩)
      if sof then softNew o 0 b (env.ring b) subNed (env.sure b) pro out
      pure o
  | some k, g => keyBlockS env sof b k subNed g

/-- The blocks of the call and the need of the callee in front of them (lines 4011 to 4079): `callBlocks`, then
`+soft-bond` when the block of the call is soft. -/
def callArg (env : CallEnv) (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL LS) (sof : Bool)
    (region : List Nat) : CMS TM (NextL LS) := do
  let o ← callBlocks env b key subNed goal sof
  let nexArg0 : NextL LS := ⟨ofSure (sureOf subNed), jmp0 o⟩
  withSoft fun sf => if sf o then softBond nexArg0 region else pure nexArg0

/-- **Law 21, the call**: with the need of the callee requested about `x`, the code is the call on `x`, then the
goal. -/
def eqCall (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s s' : GenSf TM) (b : Bell) (goal : CGoalL LS)
    (nexArg : NextL LS) (x : Noun) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s' nexArg x ≐
  match callOf (gul := gul) w code fuel b x with
  | some (Tone.zero v) => K (gul := gul) w s goal v
  | r => r

def lawCall (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL LS) (sof : Bool)
    (region : List Nat) (nexArg : NextL LS),
    callArg env b key subNed goal sof region s = some (nexArg, s') →
    memoNeed key (env.need b) = some (needToOrd subNed) →
    ∀ {σ : Type} (w : World σ) (x : Noun) (fuel : Nat),
      w.ok s (ofSure (sureOf subNed) :: goalNeeds goal) = true → apart subNed (goalNeeds goal) = true →
      OracleOK w.O code env.need → bellFits b x = true →
      ((sof && key.isNone) || hasParts (sureOf subNed) x) = true →
      (callOf (gul := gul) w code fuel b x).isSome = true →
      (eqCall (gul := gul) w code fuel s s' b goal nexArg x).blur.holdsIn w s'

/-- **Law 22, `+mono-try-call`**: the parts are taken when the noun has them, else the run goes to `pes`. -/
def eqMonoTryCall (w : World σ) (s s' : GenSf TM) (ned : Need) (opt sub pes o : Nat) (x : Noun) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) (w.holding sub x) s' (jmp0 o) [] ≐
  if hasParts (sureOf ned) x then Run (gul := gul) (w.holding sub x) s (jmp0 opt) [⟨opt, sureOf ned, x⟩]
  else Run (gul := gul) (w.holding sub x) s (jmp0 pes) []

def lawMonoTryCall (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (ned : Need) (opt sub pes o : Nat), liftS (monoTryCall ned opt sub pes) s = some (o, s') →
    ∀ {σ : Type} (w : World σ) (x : Noun), w.ok s [ofSure (sureOf ned)] = true → sub < s.g.re →
      (flattenNeed ned).contains sub = false → (eqMonoTryCall (gul := gul) w s s' ned opt sub pes o x).holdsIn w s'

/-- **Law 23, the call under `mono` `&`**: with the subject of the callee in `sub-pes`, the code is the call. -/
def eqMonoCall (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s s' : GenSf TM) (b : Bell) (goal : CGoalL LS)
    (subPes o : Nat) (x : Noun) (gul : Noun := A 0) : Eqn :=
  Run (gul := gul) (w.holding subPes x) s' (jmp0 o) [] ≐
  match callOf (gul := gul) w code fuel b x with
  | some (Tone.zero v) => K (gul := gul) w s goal v
  | r => r

def lawMonoCall (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL LS) (subPes o : Nat),
    liftS (monoBlocks b key subNed goal) s = some ((subPes, o), s') →
    memoNeed key (env.need b) = some (needToOrd subNed) →
    ∀ {σ : Type} (w : World σ) (x : Noun) (fuel : Nat),
      w.ok s (ofSure (sureOf subNed) :: goalNeeds goal) = true → apart subNed (goalNeeds goal) = true →
      OracleOK w.O code env.need → bellFits b x = true → (callOf (gul := gul) w code fuel b x).isSome = true →
      (eqMonoCall (gul := gul) w code fuel s s' b goal subPes o x).blur.holdsIn w s'

/-- **Law 24, `+need-soft` and `+callee-sure`**: when `+need-soft` is false, a subject that lacks a part of the
need of the callee crashes the callee with the trace it started with. -/
def lawCalleeSure (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (b : Bell) (ord : NeedOrd), env.need b = some ord → needSoft ord (env.sure b) b.less = some false →
    ∀ {σ : Type} (w : World σ) (x : Noun) (fuel : Nat), bellFits b x = true → split ord x = Option.none →
      (callOf (gul := gul) w code fuel b x).isSome = true → callOf (gul := gul) w code fuel b x = crash w

/-- `sof` of lines 4001 to 4008 for a call with no key. -/
def sofOf (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (sup : Option Nomm) (b : Bell) (ord : NeedOrd) :
    Bool :=
  !(snd (made p sup) ord) && (needSoft ord (env.sure b) b.less != some false || hinted env.cod p != some false ||
    hinted env.cod q != some false)

/-- **Law 25, `+sound`**: when it holds of a nomm and a need, every product of the nomm has the parts of the
need. -/
def lawSound (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (nm : Nomm) (ord : NeedOrd), snd nm ord = true →
    ∀ (subj v : Noun) (fuel : Nat) (t : Trace), Fits (gul := gul) code nm subj →
      nommF libT gul code fuel t subj nm = some (Tone.zero v) → (split ord v).isSome = true

/-! ## 7. `%mean` -/

/-- **Law 26, `+mean-konst`**: the constant is the product of the arm on every trap that fits its bell. -/
def lawMeanKonst (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (b : Bell) (k : Option Noun) (c : Noun), meanKonst env b k = some c →
    ∀ {σ : Type} (w : World σ) (x : Noun) (fuel : Nat), bellFits b x = true →
      (callOf (gul := gul) w code fuel b x).isSome = true → callOf (gul := gul) w code fuel b x = some (Tone.zero c)

/-- The frame that the code keeps for the trap `t` of a `%mean`: the constant, or the bell of the arm with the
parts of `t` that the arm needs, or `t` itself when it lacks one. -/
def meanFrame (b : Bell) (konst : Option Noun) (ord : NeedOrd) (t : Noun) : Frame :=
  match konst with
  | some c => (Tag.meac, c)
  | Option.none =>
    match split ord t with
    | some vs => (Tag.meaf, C b.toNoun (listNoun id vs))
    | Option.none => (Tag.mean, t)

/-- **Law 27, the push of a `%mean`**: with the need of the arm requested about the trap `t`, the code in front of
the hinted formula pushes `meanFrame` and goes on to it. -/
def eqMeanPush (w : World σ) (s s' : GenSf TM) (b : Bell) (konst : Option Noun) (ord : NeedOrd)
    (nexArg nexFol : NextL LS) (t : Noun) (gul : Noun := A 0) : Eqn :=
  RunNex (gul := gul) w s' nexArg t ≐ Run (gul := gul) { w with trace := meanFrame b konst ord t :: w.trace } s nexFol.th []

/-- The code in front of the formula of a `%mean` under `mono` `|` (lines 4354 to 4372): the prologue, and for a
need that `+sound` does not vouch for `+soft-new` and `+soft-bond`. -/
def meanArg (b : Bell) (konst : Option Noun) (subNed : Need) (body : Noun) (epil : Nat) (nexFol : NextL LS)
    (sound : Bool) (region : List Nat) : CMS TM (NextL LS) := do
  let prol ← liftS (emit ⟨[], [match konst with
    | some n => Pole.hcp n body | Option.none => Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol.th⟩)
  let nexArg0 : NextL LS := ⟨ofSure (sureOf subNed), jmp0 prol⟩
  if sound then pure nexArg0 else do
    softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol.th.there (some (epil, body))
    softBond nexArg0 region

def lawMeanPush (gul : Noun := A 0) : Prop :=
  ∀ (s s' : GenSf TM) (b : Bell) (konst : Option Noun) (subNed : Need) (body : Noun) (epil : Nat)
    (nexFol nexArg : NextL LS) (sound : Bool) (region : List Nat),
    meanArg b konst subNed body epil nexFol sound region s = some (nexArg, s') →
    ∀ {σ : Type} (w : World σ) (t : Noun), w.ok s [ofSure (sureOf subNed)] = true →
      apart subNed [] = true → (!sound || hasParts (sureOf subNed) t) = true →
      (eqMeanPush (gul := gul) w s s' b konst (needToOrd subNed) nexArg nexFol t).holdsIn w s'

end Formalization.SkaModel.RunSpec
