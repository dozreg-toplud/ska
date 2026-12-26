import proofs.Link.Compile.ClassPre
import proofs.Link.Compile.Member
import proofs.Link.Compile.InlinedN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The invariants of the passes of a class, against the nouns of the Nock

`BodyLink` (`Root.lean`) is proved through `armGrowK_many` (`ClassIx.lean`) and `armGrowK_alone` (`ClassPre.lean`),
which ask for the Nock's side BETWEEN the member steps of the restated model: `I0` at the entry, `IM` in the
`%may` roll, `IH` at the head of the sweep loop, `IS` in the roll of a sweep, `IF` in the roll of `final`, `IEnd` at
the end.  This file STATES them, on the cache of the poke (`KX sccs0`, `NockSide.lean`).  Nothing here opens a
formula of the pill: the Nock of the passes enters as six functions on nouns (`ClassN`), and the equations
between them that the Hoon text gives are a named structure (`ClassLaws`), to be proved of the pill's formula by
the link scripts (entries of `spec-04.txt`: the bells `s6/compile-scc-in/$` and its `^3`, `^3/$/^0`, `^5`, `^7`,
`^7/$/^0`).

## The relations between the restated function's tables and the nouns

* `MlNX X ml strs m`: `map-local` of the Nock (`m`, a map of straights) against the restated function's `ml` (the
  needs) and `strs` (the straights of the final pass): at a bell with a straight in `strs` the map has THAT straight,
  at any other bell of `ml` the placeholder `[need 0 ~]` (`holdS`, Hoon 3681); `ml` has the need of every straight of
  `strs`; `ml` has members of the class only.
* `SureNX X run C`: `sure.cache` of the Nock's cache `C` holds at the members exactly the restated function's running
  sure needs `run`, and `run` holds members only.
* `InlI T S n ent c c'`: `mono.cache` as it was at `c`; `nary.cache` only grew; `inl.cache` is what `+inlined`
  leaves when it is entered, in some order, at the members entered so far (`ent`) and at the bells that got a
  straight since `c`.  At `ent := []` this is `StepQ` (`InlOrder.lean`) with the growth of `nary.cache`; try 5 of
  the written attempt there says why the members stand apart inside a class.
* `TopNX`, `TickNX`: `top` and `st` of the sweep loop as nouns (`[any tick ned ran chg]`, Hoon 3809).
* `RollAt W step K all pre acc`: a roll of the Nock in progress.  The gate `step` folded over the members done
  (`pre`) took the roll's first accumulator to `acc`, and the WHOLE (`W`: the Nock of `+compile-scc-in` on the
  entry subject, an `Option Noun`) equals `K` of the roll over all the members.  The first half goes forward with
  the fold of the restated function; the second is the Nock in front of the roll, said once.

## The invariants (`c` the cache at the entry, `c1` the Nock's cache now)

* `I0X c1`: `c1 = c`.
* `IFX keep pre (ml, strs, run) c1`: `MlNX`, the keys of `strs` are `pre`, at `keep` `|` the keys of `ml` are in
  `pre` too (the final pass of a class alone starts from the empty `map-local`, so a member not yet done has no
  entry: `member` takes the branch of 3703 with no previous shape), `SureNX`, `InlI` at the members
  entered (`pre`; with `keep` also the DFS order, which the sweeps entered), and `RollAt` of the gate of `final`
  over the class with the accumulator `[m cache(c1)]`, behind which `finK` writes the map into `nary.cache`.
* `IMX pre (ml, run) c1`: the same in the `%may` roll over the DFS order (`strs` empty), behind which `mayK`
  makes `top` and enters the loop.
* `IHX top st (ml, run) c1`: `W` is the loop on `[top st map-local cache(c1) counter]`.
* `ISX top e0 pre (st, (ml, run)) c1`: `RollAt` of the gate of a sweep with the accumulator `[st m cache(c1)]`,
  behind which `swK` enters the loop again or, when no member was compiled (`any` is `|`), enters `final &` at
  the map and the cache of the sweep's START; while `any` is `|` the accumulator is the start's.
* `IEnd` is fixed by `BodyLink`: the Nock returned `[m c'']` (`NSccX`), `c''` reads as `classEnd`.

## Hand checks (the Hoon text of `desk/lib/nock-compilation.hoon` against the restated functions of `Class.lean`)

1. FINAL, one step (3739 to 3741; restated function `finalOneE`): the gate takes `[b m c]`, runs
   `(member b %done keep m ~ c)` and returns `[ray cache]`.  `member` puts `(finish ..)` at `b` into the map it was
   given (3707, 3723) and writes `sure.cache` at `b` (3658); the restated function puts `o.str.need` into `ml`,
   `o.str` into `strs`, `o.sur` into `run`.  `MlNX`: the new map has `o.str` at `b` (first clause, `strs` side), the
   other bells as before; the need of `o.str` is in `ml` (second clause).  `SureNX`: the Nock's cache has `o.sur` at
   `b`.  The keys of `strs` grow by `b`.  A class alone: `m` is `~`, `ml`, `strs`, `run` empty, one step, and the map
   has the one straight.
2. FINAL, the end (3736, 3737): `[m c(nary (~(uni by nary.c) m))]`.  With every member in `strs` the map `m` has
   the straights of the members and nothing else (`ml` has members only), which is `SccMapOf`; the cache reads as
   `classEnd`: `nary` is `strs` in front of the old one (`uni:by` takes the second map's value at a common key),
   `sure` is `run` in front of the sure needs outside the class (`SureNX`).
3. THE VIEW: the model reads the Nock's cache without the members' sure needs (`viewX`, `stripS`).  The write of
   3658 changes `sure.cache` at a member only, so the view is the SAME LIST (`stripS_sureSet` below: `tap:by` lists
   a map in the `+gor` order of its keys, `finTap_filter_ext`), and the chain of the compiles on demand (`RX`),
   which ends in that view, does not see the write.
4. `%may`, one step (3805 to 3806; restated function `mayOneE`): `[ray cache]:(member b %may | m ~ c)`; not `done`, so
   `finish` gives the placeholder `[need 0 ~]` (3681) with the need the restated function puts into `ml`
   (`SweepOut.need`); `strs` stays empty.  Behind the roll (3808 to 3811): `top` is `need` of every entry, which by
   `MlNX` is the restated function's `m.1`; `st` is `[| 0 0 ~ ~]`, the restated function's `⟨false, 0, 0, [], []⟩`;
   `map-local` is still the bunt of 3563 (the `=^` of 3802 names `may`), the restated function's `[]`; the cache is
   the roll's.
5. A SWEEP, one step (3816 to 3840; restated function `sweepOneE`): `dirty` reads `ran.st` at `b` and `chg.st` at the
   kids (`TickNX`); not dirty: the accumulator as it was, the restated function `some x`.  Else `t`, `free`,
   `(member b %must !free m top c)`, `nee` (the need of the old entry of `m` against the new: `MlNX` on both), and the
   new `st` `[& t ?:(nee t ned) (put ran b t) ?:(chg.r (put chg b t) chg)]`, the restated function's record field by
   field.
6. A SWEEP, the end (3842 to 3849): `any.st.res` `|`: `(final & map-local cache)` with the map and the cache of
   the loop's subject, which are the sweep's START (the roll's product is not written back); the restated function
   hands the start state `x` to `finalE .. true`.  The Nock's cache at that point is the start's because every member
   was skipped (the clause of `ISX` under `any = false`).  Else the loop on `st.res(any |)`, `m.res`, `c.res`,
   `+(counter)`; the restated function `{ r.1 with any := false }`, `r.2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The view does not see the write of `member` to `sure.cache` -/

/-- A key that a noun decodes to encodes to the noun. -/
theorem enc_of_decode {κ : Type} [TKey κ] {kn : Noun} {k : κ} (h : FinMap.decode? (κ := κ) kn = some k) :
    TKey.enc k = kn := by
  unfold FinMap.decode? at h
  by_cases hx : ∃ k' : κ, TKey.enc k' = kn
  · rw [dite_eq_left hx] at h
    cases h
    exact Classical.choose_spec hx
  · rw [dite_eq_right hx] at h
    cases h

/-- `~(tap by m)` of a finite map lists the keys in strictly decreasing `+gor` order of their nouns. -/
theorem finTap_pairwise {κ ν : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ ν) :
    (Treap.tap m).Pairwise (fun x y : κ × ν =>
      TKey.enc x.1 ≠ TKey.enc y.1 ∧ gorF mugF (TKey.enc y.1) (TKey.enc x.1) = true) := by
  show (FinMap.tap m).Pairwise _
  unfold FinMap.tap
  refine List.Pairwise.filterMap _ ?_ (tapList_pairwise (FinMap.isMap_toNoun (fun _ => A 0) m))
  intro a a' hR b hb b' hb'
  obtain ⟨kx, vx, ky, vy, rfl, rfl, ne, g⟩ := hR
  simp only [FinMap.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb hb'
  obtain ⟨k, hk, v, -, rfl⟩ := hb
  obtain ⟨k', hk', v', -, rfl⟩ := hb'
  rw [enc_of_decode hk, enc_of_decode hk']
  exact ⟨ne, g⟩

/-- **Two finite maps that agree at the keys of a test have the same `tap` at those keys**, as lists. -/
theorem finTap_filter_ext {κ ν : Type} [DecidableEq κ] [TKey κ] (m m' : FinMap κ ν) (p : κ → Bool)
    (h : ∀ k, p k = true → Treap.get m' k = Treap.get m k) :
    (Treap.tap m').filter (fun x => p x.1) = (Treap.tap m).filter (fun x => p x.1) := by
  refine pairwise_ext (fun x y h1 h2 => h1.1 (gorF_antisymm mugF h2.2 h1.2))
    ((finTap_pairwise m').filter _) ((finTap_pairwise m).filter _) (fun x => ?_)
  obtain ⟨k, v⟩ := x
  rw [List.mem_filter, List.mem_filter, Treap.mem_tap, Treap.mem_tap]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h k h2) ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h k h2).symm ▸ h1, h2⟩

/-- The cache with `sure.cache` put at `b` (`member`, Hoon 3658). -/
noncomputable def sureSet (c : CacheX) (b : Bell) (v : NeedOrd) : CacheX :=
  { c with rest := { c.rest with sure := Treap.put c.rest.sure b v } }

/-- **The view of a class does not see a write of `sure.cache` at a member**: the same list. -/
theorem stripS_sureSet (c : CacheX) {X : List Bell} {b : Bell} (hb : b ∈ X) (v : NeedOrd) :
    stripS (cacheOf (sureSet c b v)) X = stripS (cacheOf c) X := by
  have e := finTap_filter_ext c.rest.sure (Treap.put c.rest.sure b v) (fun k => !decide (k ∈ X)) (fun k hk => by
    have hne : k ≠ b := fun e => by
      rw [e] at hk
      simp [hb] at hk
    rw [Treap.get_put, ite_eq_right hne])
  show ({ nary := Treap.tap c.nary,
          sure := (Treap.tap (Treap.put c.rest.sure b v)).filter fun p => !decide (p.1 ∈ X) } : Drv.Cache) =
    { nary := Treap.tap c.nary, sure := (Treap.tap c.rest.sure).filter fun p => !decide (p.1 ∈ X) }
  rw [e]

/-! ## `BodyLink` at one class -/

/-- The text of `BodyLink` (`Root.lean`) at one bell `x`. -/
def BodyOne {κ : Type} (co : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 U : Drv.Cache)
    (x : Bell) (J : κ → Prop) (NScc : κ → Bell → κ → Prop) (NLeaf : κ → Bell → NeedOrd → κ → Prop) : Prop :=
  ∀ c, PX co T S c0 U x c → J c →
    (∀ a ∈ (S x).1, Drv.get (co c).sure a = Option.none) →
    ∀ (V : Drv.Cache) (fuel : Nat) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd),
      sccE T fuel (S x).1 (S x).2 V = some r → CacheLe [] V U →
      (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : κ), PX co T S c0 U x c1 → J c1 →
        needN V k = some nd →
        ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeaf c1 k nd c' ∧ ∀ a ∈ (S x).1, Drv.get (co c').sure a = Drv.get (co c1).sure a)) →
      ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
        (fun C (_ : Unit) => sccE T fuel (S x).1 (S x).2 C) () c r
        (fun c' => ∃ c'', NScc c x c'' ∧ Reads (co c'') (classEnd (viewX co S x c') r))

theorem bodyLink_iff {κ : Type} (co : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell)
    (c0 U : Drv.Cache) (b : Bell) (J : κ → Prop) (NScc : κ → Bell → κ → Prop)
    (NLeaf : κ → Bell → NeedOrd → κ → Prop) :
    BodyLink co T S c0 U b J NScc NLeaf ↔ ∀ x, AskReach T S b x → BodyOne co T S c0 U x J NScc NLeaf :=
  Iff.rfl

/-! ## The relations -/

/-- The placeholder of a member in `map-local` before the final pass: `[need 0 ~]` (Hoon 3681). -/
def holdS (nd : NeedOrd) : Straight TM := ⟨nd, 0, HoonMap.empty⟩

/-- The noun of a map of straights. -/
noncomputable def mapN (m : FinMap Bell (Straight TM)) : Noun := FinMap.toNoun Straight.toNoun m

/-- **`map-local` of the Nock against the restated function's tables**: `ml` the needs, `strs` the straights of the
final pass (empty in the sweeps). -/
def MlNX (X : List Bell) (ml : Drv.Tbl NeedOrd) (strs : Drv.Tbl (Straight TM)) (m : FinMap Bell (Straight TM)) :
    Prop :=
  (∀ a, Treap.get m a = match Drv.get strs a with
    | some s => some s
    | Option.none => (Drv.get ml a).map holdS) ∧
  (∀ a s, Drv.get strs a = some s → Drv.get ml a = some s.need) ∧
  ∀ a, (Drv.get ml a).isSome = true → a ∈ X

/-- **`sure.cache` of the Nock's cache against the restated function's running sure needs.** -/
def SureNX (X : List Bell) (run : Drv.Tbl NeedOrd) (C : Drv.Cache) : Prop :=
  (∀ a ∈ X, Drv.get C.sure a = Drv.get run a) ∧ ∀ a, a ∉ X → Drv.get run a = Option.none

/-- **`mono.cache`, `nary.cache` and `inl.cache` inside a class**: `ent` the members that `+inlined` was entered
at since the cache `c`.  (`InlI .. [] c c'` is `StepQ .. c c'` with the growth of `nary.cache`.) -/
def InlI (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (ent : List Bell) (c c' : CacheX) : Prop :=
  c'.mono = c.mono ∧ (∀ b, Treap.get c.nary b ≠ none → Treap.get c'.nary b ≠ none) ∧
  ∃ bs : List Bell,
    (∀ b, b ∈ bs ↔ (b ∈ ent ∨ (Treap.get c'.nary b ≠ none ∧ Treap.get c.nary b = none))) ∧
    bs.foldlM (inlEnterO T S n) c.rest.inl = some c'.rest.inl

/-- `top` of the sweep loop as a noun (Hoon 3808). -/
def TopNX (top : Drv.Tbl NeedOrd) (topN : Noun) : Prop :=
  ∃ tm : FinMap Bell NeedOrd, (∀ a, Treap.get tm a = Drv.get top a) ∧ topN = FinMap.toNoun NeedOrd.toNoun tm

/-- `st` of the sweep loop as a noun: `[any tick ned ran chg]` (Hoon 3809). -/
def TickNX (st : Drv.Tick) (stN : Noun) : Prop :=
  ∃ ran chg : FinMap Bell Nat, (∀ a, Treap.get ran a = Drv.get st.ran a) ∧
    (∀ a, Treap.get chg a = Drv.get st.chg a) ∧
    stN = C (if st.any then A 0 else A 1) (C (A st.tick) (C (A st.ned)
      (C (FinMap.toNoun (fun n : Nat => A n) ran) (FinMap.toNoun (fun n : Nat => A n) chg))))

/-! ## The Nock of the passes, as functions on nouns -/

/-- **The Nock of one `+compile-scc-in` behind the miss test** (Hoon 3564 to 3849), as functions on nouns. -/
structure ClassN where
  /-- the gate of the roll of `final` (3739 to 3741) at `keep`, on the accumulator `[m c]` and a bell -/
  fin : Bool → Noun → Noun → Option Noun
  /-- behind the roll of `final` (3736, 3737): `[m c(nary (~(uni by nary.c) m))]` -/
  finK : Noun → Option Noun
  /-- the gate of the `%may` roll (3805 to 3806), on `[m c]` and a bell -/
  may : Noun → Noun → Option Noun
  /-- `top` (3808) of the map that the `%may` roll left -/
  top : Noun → Option Noun
  /-- the gate of the roll of a sweep (3816 to 3840) at `may`, `top`, on `[st m c]` and a bell -/
  sw : Noun → Noun → Noun → Noun → Option Noun
  /-- the sweep loop (3812 to 3849) on `may`, `top`, `st`, `map-local`, `cache`, `counter`.  `may` (the map of 3802) is
  pinned in the subject of the loop and of the gate of the sweep's roll: neither reads it behind `top`, but as
  functions of nouns they are given it. -/
  loop : Noun → Noun → Noun → Noun → Noun → Nat → Option Noun

/-- A roll of the Nock over bells: the gate folded from the first accumulator. -/
def rollB (step : Noun → Noun → Option Noun) (l : List Bell) (a : Noun) : Option Noun :=
  l.foldlM (fun acc b => step acc b.toNoun) a

/-- The Nock behind the `%may` roll (Hoon 3808 to 3811): `top`, the first `st` `[| 0 0 ~ ~]`, and the loop from
the empty `map-local` and the counter 0. -/
def ClassN.mayK (N : ClassN) : Noun → Option Noun
  | Noun.cell m c => (N.top m).bind fun t => N.loop m t (C (A 1) (C (A 0) (C (A 0) (C (A 0) (A 0))))) (A 0) c 0
  | Noun.atom _ => Option.none

/-- The Nock behind the roll of a sweep (Hoon 3843 to 3849) that started at the map `m0`, the cache `c0` and the
counter `k`: the loop again, or `final &` at the start's map and cache. -/
def ClassN.swK (N : ClassN) (scc : List Bell) (mayN topN m0 c0 : Noun) (k : Nat) : Noun → Option Noun
  | Noun.cell (Noun.cell any st) (Noun.cell m c) =>
    if any = A 0 then N.loop mayN topN (C (A 1) st) m c (k + 1)
    else if any = A 1 then (rollB (N.fin true) scc (C m0 c0)).bind N.finK
    else Option.none
  | _ => Option.none

/-- **The equations of the Hoon text between the six functions** (`W` the whole: the Nock of `+compile-scc-in` on
the entry subject, `cN` the noun of the cache at the entry).  To be proved of the pill's formula. -/
structure ClassLaws (N : ClassN) (W : Option Noun) (cN : Noun) (al : Bool) (scc order : List Bell) : Prop where
  /-- Hoon 3742: `?:  done  (final | map-local cache)`, `map-local` the bunt of 3563 -/
  alone : al = true → W = (rollB (N.fin false) scc (C (A 0) cN)).bind N.finK
  /-- Hoon 3802 to 3811: the `%may` roll over the DFS order from `[~ cache]`, then the loop -/
  may : al = false → W = (rollB N.may order (C (A 0) cN)).bind N.mayK
  /-- Hoon 3808: the needs of the entries -/
  top : ∀ m : FinMap Bell (Straight TM), ∃ tm : FinMap Bell NeedOrd,
    (∀ a, Treap.get tm a = (Treap.get m a).map (·.need)) ∧
    N.top (mapN m) = some (FinMap.toNoun NeedOrd.toNoun tm)
  /-- Hoon 3816 to 3849: one turn of the loop -/
  loop : ∀ mayN topN stN mN c k,
    N.loop mayN topN stN mN c k =
      (rollB (N.sw mayN topN) order (C stN (C mN c))).bind (N.swK scc mayN topN mN c k)
  /-- Hoon 3736, 3737: the map goes into `nary.cache` (`uni:by`: the map's value at a common key) -/
  finK : ∀ (m : FinMap Bell (Straight TM)) (c : CacheX), ∃ n' : FinMap Bell (Straight TM),
    (∀ a, Treap.get n' a = (Treap.get m a).or (Treap.get c.nary a)) ∧
    N.finK (C (mapN m) (Frame.cacheNoun c)) = some (C (mapN m) (Frame.cacheNoun { c with nary := n' }))

/-- **A roll of the Nock in progress.** -/
def RollAt (W : Option Noun) (step : Noun → Noun → Option Noun) (K : Noun → Option Noun) (all pre : List Bell)
    (acc : Noun) : Prop :=
  ∃ a0, rollB step pre a0 = some acc ∧ W = (rollB step all a0).bind K

/-! ## The invariants -/

section Inv

variable (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (sccs0 : FinMap Bell (FinMap Bell Unit))
  (N : ClassN) (W : Option Noun) (x : Bell) (c : KX sccs0)

/-- What every invariant says of `sure.cache`, `mono.cache`, `nary.cache` and `inl.cache`. -/
def SideI (ent : List Bell) (run : Drv.Tbl NeedOrd) (c1 : KX sccs0) : Prop :=
  SureNX (S x).1 run (coX sccs0 c1) ∧ InlI T S n ent c.1 c1.1

/-- `IF`: in the roll of `final` at `keep`, behind the members `pre`. -/
def IFX (keep : Bool) (pre : List Bell) (y : EFin) (c1 : KX sccs0) : Prop :=
  ∃ mN : FinMap Bell (Straight TM), MlNX (S x).1 y.1 y.2.1 mN ∧
    (∀ a, (Drv.get y.2.1 a).isSome = true ↔ a ∈ pre) ∧
    (keep = false → ∀ a, (Drv.get y.1 a).isSome = true → a ∈ pre) ∧
    SideI T S n sccs0 x c (if keep then (S x).2 ++ pre else pre) y.2.2 c1 ∧
    RollAt W (N.fin keep) N.finK (S x).1 pre (C (mapN mN) (Frame.cacheNoun c1.1))

/-- `IM`: in the `%may` roll, behind the members `pre` of the DFS order. -/
def IMX (pre : List Bell) (e : ESw) (c1 : KX sccs0) : Prop :=
  ∃ mN : FinMap Bell (Straight TM), MlNX (S x).1 e.1 [] mN ∧ SideI T S n sccs0 x c pre e.2 c1 ∧
    RollAt W N.may N.mayK (S x).2 pre (C (mapN mN) (Frame.cacheNoun c1.1))

/-- `IH`: at the head of the sweep loop. -/
def IHX (top : Drv.Tbl NeedOrd) (st : Drv.Tick) (e : ESw) (c1 : KX sccs0) : Prop :=
  ∃ (mN : FinMap Bell (Straight TM)) (mayN topN stN : Noun) (k : Nat), MlNX (S x).1 e.1 [] mN ∧
    SideI T S n sccs0 x c (S x).2 e.2 c1 ∧ TopNX top topN ∧ TickNX st stN ∧
    W = N.loop mayN topN stN (mapN mN) (Frame.cacheNoun c1.1) k

/-- `IS`: in the roll of the sweep that started at the restated function's state `e0`, behind the members `pre`. -/
def ISX (top : Drv.Tbl NeedOrd) (e0 : ESw) (pre : List Bell) (p : Drv.Tick × ESw) (c1 : KX sccs0) : Prop :=
  ∃ (mN m0 : FinMap Bell (Straight TM)) (mayN topN stN : Noun) (k : Nat) (cs : KX sccs0),
    MlNX (S x).1 p.2.1 [] mN ∧ MlNX (S x).1 e0.1 [] m0 ∧ SideI T S n sccs0 x c (S x).2 p.2.2 c1 ∧
    TopNX top topN ∧ TickNX p.1 stN ∧ (p.1.any = false → mN = m0 ∧ c1 = cs ∧ p.2 = e0) ∧
    RollAt W (N.sw mayN topN) (N.swK (S x).1 mayN topN (mapN m0) (Frame.cacheNoun cs.1) k) (S x).2 pre
      (C stN (C (mapN mN) (Frame.cacheNoun c1.1)))

end Inv

end Formalization.Link
