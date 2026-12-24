import lemmas.Link.Drv.Root
import lemmas.Link.Drv.Callee
import lemmas.Link.MoldsGen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock side of the closing induction on the cache of the poke (track DRV, run three)

`closing` (`Closing.lean`) is stated over an abstract type `κ` of caches of the Nock's side and two relations
`NScc`, `NLeaf`.  This file fixes them on `CacheX`, the cache of the poke model at the instance of the state bridge:

* `KX sccs0`: the caches whose `sccs` is `sccs0` (within the compile of one root `+scc-of` is a hit that writes
  nothing, Hoon 3268, so `sccs.cache` stays as `+scc-of` of the root left it);
* `NSccX c x c'`: `sccs0` has the class `sc` of `x`, and the Nock of `+compile-scc-in` on the sample
  `[sc long-ska jets-hot cache]` (Hoon 3462) with the cache `c` returns `[m cache']` with the cache `c'`, where `m`
  holds exactly the straights of the members of `sc` as `c'` has them (`SccMapOf`);
* `NLeafX c k nd c'`: the Nock of `+callee-compiled` (Hoon 4589) of `k`, in a door whose `cache.gen` is `c`,
  returns the need `nd` and the door's `gen` with the cache `c'`; the door context is bound (any `bat`, `pay`,
  frame, state `g` that is not dropping, under the context predicate `D` and the slots of `pay` that the arm reads).

The statements of the link scripts' theorems enter as PARAMETERS, so that this file does not import a generated
table (ruled seam between tables: the formula as the pill's noun, the context as plain facts):

* `CCLink lib fcc fso fin D`: the text of `«s6/comp/$/callee-compiled».l2` (final-cache form; `fcc`, `fso`, `fin`
  the formulas of `+callee-compiled`, `+scc-of`, `+compile-scc-in`; `D` the door context of the table);
* `SOLink lib fso Dso`: the text of `«s6/scc-of@hit».l2`;
* `INHit lib fin lsN jhN outC`: `+compile-scc-in` at a class wholly in `nary.cache` (Hoon 3468 to 3470).

From the first two, **`HLeafHit` and `HLeafMiss` of `closing` are theorems** (`leafHitX`, `leafMissX`), and `HHit`
is `INHit` at the classes of `sccs0` (`hitX`).  **`closingX_nock`**: `closingX_run` with these three discharged; the
hypotheses left on the Nock's side are `INHit` (the link of one arm at a hit) and `BodyLink`.

`Q` is a relation between the cache a step enters with and the cache it leaves (any reflexive one): `NSccX` and
`NLeafX` carry it, so that what the passes of a class prove of the fields the driver's model does not read (`mono`
as it was, `inl` by `+inlined` at the members compiled: `InlOrder.lean`) comes out of the induction at the root.

`leafMissX` needs no reachability: `NSccX` itself says that `sccs0` has the class.  The reachability is used once,
in `hitX`, by `sccsHitX`: a bell that the root reaches by asks is a key of `sccs0` (`SccsOK.closed`, from the key
of the root), its entry is the class the driver's table reads (`sccX`), and it is a member of it.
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

/-! ## A bell reached by asks is reached by calls -/

section Reach

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- An ask of a class is reached by calls from its bell (the step inside `askRank_scan`, `lemmas/Total/Scc.lean`). -/
theorem ask_creach_scan {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Noun)
    {b k : Bell}
    (hk : k ∈ asksOf (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code))
      (sccOrd (scanTab L fl cole) scc b)) : CReach L.code b k := by
  unfold asksOf at hk
  obtain ⟨m, hm, hk⟩ := List.mem_flatMap.mp hk
  have hmb : m ∈ scc b := (sccOrd_mem _ scc b m).mp hm
  cases hin : (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code)).inl m with
  | none => rw [hin] at hk; cases hk
  | some nm =>
    rw [hin] at hk
    obtain ⟨hk1, -⟩ := List.mem_filter.mp hk
    have hin' : inlinedM (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code m + 1) m = some nm := hin
    have hcm : ∃ m', (scanTab L fl cole).code m = some m' := by
      cases hc : (scanTab L fl cole).code m with
      | none => simp [inlinedM, hc] at hin'
      | some m' => exact ⟨m', rfl⟩
    obtain ⟨r, hr, -, hrc⟩ := inlinedM_retC (T := scanTab L fl cole) (S := sccOrd (scanTab L fl cole) scc)
      (rk := rkOf L.code) (C := fun a c => CReach L.code a c) (scan_a10 hI) (fun b => sccIs_self hs b)
      (downU_scan hcov hs fl cole) (inlOK_scan hI hcov hs fl cole)
      (fun a m' c ha hc => CReach.one (calls_of_callB hcov ha hc))
      (fun a m' c x ha hc hx => (CReach.one (calls_of_callB hcov ha (infoB_sub_callB m' c hc))).trans hx)
      (rkOf L.code m + 1) m hcm (Nat.lt_succ_self _)
    rw [hin'] at hr
    cases hr
    exact ((hs.1 b m).mp hmb).1.trans (hrc k (needB_sub_callB _ nm k hk1))

/-- **A bell that `b` reaches by asks, at the instance, is reached by calls.** -/
theorem askReachX_creach {lib : Lib} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) {b x : Bell}
    (h : AskReach (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) b x) : CReach L.code b x := by
  rw [tabX_eq hinl (sccX_sccT sccFuelX_ok hS hin hscc)] at h
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  unfold ordX tab0X at h
  rw [e] at h
  induction h with
  | refl => exact CReach.refl _
  | step hk _ ih => exact (ask_creach_scan hI hcov hs _ _ hk).trans ih

/-- **The class of a bell that the root reaches**: with the root a key of `sccs`, the bell is a key, its entry is
the class that the driver's table reads, and the bell is a member of it. -/
theorem sccsHitX {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell}
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hkey : Treap.get sccs func = some scc) {x : Bell} (hx : CReach L.code func x) :
    ∃ sc, Treap.get sccs x = some sc ∧ (ordX sccFuelX L j sccs scc x).1 = tapKeys sc ∧ x ∈ tapKeys sc := by
  have hne : Treap.get sccs x ≠ none := key_reach hS.closed hx (by rw [hkey]; exact fun h => by cases h)
  cases hsc : Treap.get sccs x with
  | none => exact absurd hsc hne
  | some sc =>
    have hself : x ∈ tapKeys sc := by
      rw [mem_tapKeys, ← Treap.has_iff]
      exact (hS.cls x sc hsc x).mpr ⟨CReach.refl x, CReach.refl x⟩
    refine ⟨sc, rfl, ?_, hself⟩
    show sccX sccFuelX L sccs scc x = tapKeys sc
    unfold sccX
    by_cases hm : x ∈ tapKeys scc
    · rw [if_pos hm]
      have hxs : CReach L.code func x ∧ CReach L.code x func := by
        rw [mem_tapKeys, ← Treap.has_iff] at hm
        exact (hscc x).mp hm
      have : sc = scc := by
        apply set_ext
        intro y
        rw [hS.cls x sc hsc y, hscc y]
        exact ⟨fun h => ⟨hxs.1.trans h.1, h.2.trans hxs.2⟩, fun h => ⟨hxs.2.trans h.1, h.2.trans hxs.1⟩⟩
      rw [this]
    · rw [if_neg hm]
      unfold sccRead
      rw [sccArmF_hit hsc]

/-- **The root is a key of `sccs.cache` after its `+scc-of`** (the poke, Hoon 10090 and 10099: `+scc-of` of the root
threads `sccs.cache.state`, then `+compiled-mono` / `+compiled-nary` hand the set to `+compile-scc`): the entry of
the root in the cache returned is the set returned.  This pays the hypothesis `hkey` of `closingX_nock` at the
step `compileStepF` of the poke's model. -/
theorem sccArmF_key {L : LongB M} {sccs : M Bell (M Bell Unit)} {b : Bell} {n : Nat}
    {q : M Bell Unit × M Bell (M Bell Unit)} (hS : SccsOK L.code sccs) (hin : CallsIn L.code)
    (hbc : ∃ e, Treap.get L.code b = some e) (h : sccArmF n b L sccs = some q) :
    Treap.get q.2 b = some q.1 := by
  obtain ⟨hS', hq, -, h4⟩ := sccArmF_keeps hS hin hbc h
  cases hg : Treap.get q.2 b with
  | none => exact absurd hg (h4 b (CReach.refl b))
  | some s =>
    have e : s = q.1 := set_ext (fun y => by rw [hS'.cls b s hg y, hq y])
    rw [e]

end Reach

/-! ## The statements of the scripts' theorems, as parameters -/

/-- The text of `«s6/scc-of@hit».l2` (`spec-d.txt`), with the formula `fso` and the context predicate `Dso`. -/
def SOLink (lib : Lib) (fso : Noun) (Dso : Noun → Prop) : Prop :=
  ∀ (ctx : Noun), Dso ctx → ∀ (sccs : FinMap Bell (FinMap Bell Unit)) (calls : Noun) (b : Bell),
    slot? 65535 ctx = some layer2 → ∀ r, sccOfHitX sccs b = some r →
    ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fso (C (C b.toNoun (C calls (FinMap.toNoun FinMap.setNoun sccs))) ctx)) fso =
        some (Tone.zero (C (FinMap.setNoun r) (FinMap.toNoun FinMap.setNoun sccs)))

/-- The text of `«s6/comp/$/callee-compiled».l2` (`spec-d.txt`, the final-cache form), with the formulas `fcc`
(`+callee-compiled`), `fso` (`+scc-of`), `fin` (`+compile-scc-in`) and the door context predicate `D`. -/
def CCLink (lib : Lib) (fcc fso fin : Noun) (D : Noun → Prop) : Prop :=
  ∀ (bat pay fr' : Noun) (g : Gen (TreapMap mugF)) (c : CacheX),
    D (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)) →
    ∀ (sc : FinMap Bell Unit) (m : FinMap Bell (Straight TM)) (cT : CacheX) (callsN outC lsN jhN : Noun)
      (b : Bell),
    g.drop = false → slot? 262143 pay = some layer2 → slot? 107 pay = some callsN → slot? 7 pay = some outC →
    slot? 26 pay = some lsN → slot? 54 pay = some jhN →
    ∀ (R : CacheX → List Bell → CacheX → Prop), (∀ c, R c [] c) →
      (∀ c a c1 b c', R c a c1 → R c1 b c' → R c (a ++ b) c') →
    ∀ (P : CacheX → Prop),
    (Treap.get c.nary b = none → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fso (C (C b.toNoun (C callsN (FinMap.toNoun FinMap.setNoun c.sccs))) outC)) fso =
        some (Tone.zero (C (FinMap.setNoun sc) (FinMap.toNoun FinMap.setNoun c.sccs)))) →
    (P c → Treap.get c.nary b = none → KontAt R P c cT (fun c' => ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) fin =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'))))) →
    P c → ∀ r, calleeCompiledM c m b = some r →
    ∃ c' asks, R c asks c' ∧ P c' ∧
      (((Treap.get c.nary b).isSome = true → c' = c) ∧ (Treap.get c.nary b = none → c' = cT)) ∧
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C fcc (C b.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)))) fcc =
          some (Tone.zero (C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr'))))

/-- The map that `+compile-scc-in` returns: the straights of the members of the class, as the cache has them, and
nothing else. -/
def SccMapOf (m : FinMap Bell (Straight TM)) (sc : FinMap Bell Unit) (nary : FinMap Bell (Straight TM)) : Prop :=
  ∀ a, Treap.get m a = if a ∈ tapKeys sc then Treap.get nary a else none

/-- **`+compile-scc-in` at a class wholly in `nary.cache`** (Hoon 3468 to 3470): the map of the stored straights,
the cache as it was.  (The link of one arm on one branch: the target of the script entry of `s6/compile-scc-in/$`.) -/
def INHit (lib : Lib) (fin lsN jhN outC : Noun) : Prop :=
  ∀ (sc : FinMap Bell Unit) (c : CacheX), ((tapKeys sc).all fun a => (Treap.get c.nary a).isSome) = true →
    ∃ m, SccMapOf m sc c.nary ∧ ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) fin =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c)))

/-! ## The Nock side on `CacheX` -/

/-- The caches of the Nock's side within the compile of one root: `sccs.cache` is fixed. -/
abbrev KX (sccs0 : FinMap Bell (FinMap Bell Unit)) : Type := {c : CacheX // c.sccs = sccs0}

/-- What the driver's model reads of a cache of the Nock's side. -/
noncomputable def coX (sccs0 : FinMap Bell (FinMap Bell Unit)) (c : KX sccs0) : Drv.Cache := cacheOf c.1

/-- **`NScc` on `CacheX`**: the Nock of `+compile-scc-in` of the class of `x`, from the cache `c` to the cache `c'`. -/
def NSccX (Q : CacheX → CacheX → Prop) (lib : Lib) (fin lsN jhN outC : Noun) (sccs0 : FinMap Bell (FinMap Bell Unit)) (c : KX sccs0) (x : Bell)
    (c' : KX sccs0) : Prop :=
  ∃ (sc : FinMap Bell Unit) (m : FinMap Bell (Straight TM)),
    Treap.get sccs0 x = some sc ∧ x ∈ tapKeys sc ∧ SccMapOf m sc c'.1.nary ∧ Q c.1 c'.1 ∧
    ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC)) fin =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'.1)))

/-- **`NLeaf` on `CacheX`**: the Nock of `+callee-compiled` of `k` in a door whose `cache.gen` is `c`. -/
def NLeafX (Q : CacheX → CacheX → Prop) (lib : Lib) (fcc : Noun) (D : Noun → Prop) (callsN outC lsN jhN : Noun)
    (sccs0 : FinMap Bell (FinMap Bell Unit)) (c : KX sccs0) (k : Bell) (nd : NeedOrd) (c' : KX sccs0) : Prop :=
  Q c.1 c'.1 ∧ ∀ (bat pay fr' : Noun) (g : Gen (TreapMap mugF)),
    D (C bat (C (genNoun g (C (Frame.cacheNoun c.1) fr')) pay)) → g.drop = false →
    slot? 262143 pay = some layer2 → slot? 107 pay = some callsN → slot? 7 pay = some outC →
    slot? 26 pay = some lsN → slot? 54 pay = some jhN →
    ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fcc (C k.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c.1) fr')) pay)))) fcc =
        some (Tone.zero (C nd.toNoun (genNoun g (C (Frame.cacheNoun c'.1) fr'))))

section Side

variable {Q : CacheX → CacheX → Prop} {lib : Lib} {fcc fso fin : Noun} {D Dso : Noun → Prop} {callsN outC lsN jhN : Noun}
  {sccs0 : FinMap Bell (FinMap Bell Unit)}

/-- **`HLeafHit` is a theorem** (Hoon 4592). -/
theorem leafHitX (hQ : ∀ c, Q c c) (hcc : CCLink lib fcc fso fin D) (c : KX sccs0) (k : Bell) (s : Straight TM)
    (hg : Drv.get (coX sccs0 c).nary k = some s) :
    NLeafX Q lib fcc D callsN outC lsN jhN sccs0 c k s.need c := by
  refine ⟨hQ c.1, ?_⟩
  intro bat pay fr' g hD hrun hl2 hcalls hout hls hjh gul tr
  have hg' : Treap.get c.1.nary k = some s := (get_tap c.1.nary k).symm.trans hg
  obtain ⟨c', asks, -, -, ⟨h1, -⟩, hr⟩ := hcc bat pay fr' g c.1 hD (Treap.empty : FinMap Bell Unit)
    (Treap.empty : FinMap Bell (Straight TM)) c.1 callsN outC lsN jhN k hrun hl2 hcalls hout hls hjh
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ => True)
    (fun h => by rw [hg'] at h; cases h) (fun _ h => by rw [hg'] at h; cases h) trivial s.need
    (by unfold calleeCompiledM; rw [hg'])
  have e : c' = c.1 := h1 (by rw [hg']; rfl)
  rw [e] at hr
  exact hr gul tr

/-- **`HLeafMiss` is a theorem** (Hoon 4593 to 4597): `+scc-of` is a hit (`NSccX` has the class), `+compile-scc-in`
is `NSccX`, and the read of the straight is in the map returned. -/
theorem leafMissX (hcc : CCLink lib fcc fso fin D) (hso : SOLink lib fso Dso) (hDso : Dso outC)
    (hl2o : slot? 65535 outC = some layer2) (k : Bell) (c c' : KX sccs0) (s : Straight TM)
    (hg : Drv.get (coX sccs0 c).nary k = Option.none) (hN : NSccX Q lib fin lsN jhN outC sccs0 c k c')
    (hs : Drv.get (coX sccs0 c').nary k = some s) :
    NLeafX Q lib fcc D callsN outC lsN jhN sccs0 c k s.need c' := by
  obtain ⟨sc, m, hsc, hmem, hm, hq, hin⟩ := hN
  refine ⟨hq, ?_⟩
  intro bat pay fr' g hD hrun hl2 hcalls hout hls hjh gul tr
  have hg' : Treap.get c.1.nary k = none := (get_tap c.1.nary k).symm.trans hg
  have hs' : Treap.get c'.1.nary k = some s := (get_tap c'.1.nary k).symm.trans hs
  have hmk : Treap.get m k = some s := by rw [hm k, if_pos hmem]; exact hs'
  obtain ⟨c1, asks, -, -, ⟨-, h2⟩, hr⟩ := hcc bat pay fr' g c.1 hD sc m c'.1 callsN outC lsN jhN k hrun hl2 hcalls hout hls hjh
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ => True)
    (fun _ => hso outC hDso c.1.sccs callsN k hl2o sc (by unfold sccOfHitX; rw [c.2]; exact hsc))
    (fun _ _ => ⟨c'.1, [], trivial, trivial, rfl, hin⟩) trivial s.need
    (by unfold calleeCompiledM; rw [hg', hmk]; rfl)
  rw [h2 hg'] at hr
  exact hr gul tr

/-- **`HHit` from the link of `+compile-scc-in` at a hit**, at the classes that `sccs0` has. -/
theorem hitX {T : Drv.Tab} {S : Bell → List Bell × List Bell} {func : Bell} (hQ : ∀ c, Q c c)
    (hin : INHit lib fin lsN jhN outC)
    (hcls : ∀ x, AskReach T S func x → ∃ sc, Treap.get sccs0 x = some sc ∧ (S x).1 = tapKeys sc ∧ x ∈ tapKeys sc)
    (x : Bell) (hx : AskReach T S func x) (c : KX sccs0)
    (hall : ((S x).1.all fun a => (Drv.get (coX sccs0 c).nary a).isSome) = true) :
    NSccX Q lib fin lsN jhN outC sccs0 c x c := by
  obtain ⟨sc, hsc, hS, hmem⟩ := hcls x hx
  rw [hS] at hall
  have hall' : ((tapKeys sc).all fun a => (Treap.get c.1.nary a).isSome) = true := by
    rw [← hall]
    congr 1
    funext a
    exact congrArg Option.isSome (get_tap c.1.nary a).symm
  obtain ⟨m, hm, hr⟩ := hin sc c.1 hall'
  exact ⟨sc, m, hsc, hmem, hm, hQ c.1, hr⟩

end Side

/-! ## The closing induction with the leaf links discharged -/

/-- **The closing induction on the driver of the poke's model, on `CacheX`**: for `func` a key of `sccs.cache` with
the class `scc`, the Nock of `+compile-scc-in` on `[scc long-ska jets-hot cache]` returns `[m cache']` where
`cache'` keeps `sccs`, reads (`nary`, `sure`) as the cache of `sccRunX`, and `m` holds the straights of the members
of `scc`.  Hypotheses on the Nock's side: the scripts' theorems of `+callee-compiled` and `+scc-of` at a hit (as
statements, `CCLink`, `SOLink`, with the context of `+scc-of` at the outer core `outC`), `INHit` and `BodyLink`.
`HLeafHit`, `HLeafMiss` of `closingX_run` are discharged; `HHit` is `INHit`. -/
theorem closingX_nock {R : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func : Bell} {n : Nat} {cm : Drv.Cache} {log : List Drv.Ev} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hfm : func ∈ tapKeys scc)
    (hm : sccRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheOf c) n = some (cm, log))
    (hkey : Treap.get c.sccs func = some scc)
    {Q : CacheX → CacheX → Prop} (hQ : ∀ c, Q c c) {J : KX c.sccs → Prop} (hJ : J ⟨c, rfl⟩)
    {fcc fso fin : Noun} {D Dso : Noun → Prop} {callsN outC lsN jhN : Noun}
    (hcc : CCLink lib fcc fso fin D) (hso : SOLink lib fso Dso) (hDso : Dso outC)
    (hl2o : slot? 65535 outC = some layer2)
    (HHit : INHit lib fin lsN jhN outC)
    (HBody : ∀ U, B1Ctx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheOf c) U func → CacheLe [] (cacheOf c) U →
      BodyLink (coX c.sccs) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheOf c) U
        func J (NSccX Q lib fin lsN jhN outC c.sccs) (NLeafX Q lib fcc D callsN outC lsN jhN c.sccs)) :
    ∃ (c' : CacheX) (m : FinMap Bell (Straight TM)), c'.sccs = c.sccs ∧ SccMapOf m scc c'.nary ∧
      Reads (cacheOf c') cm ∧ Q c c' ∧
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C fin (C (C (FinMap.setNoun scc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) fin =
          some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'))) := by
  obtain ⟨c', ⟨sc, m, hsc, -, hmo, hq, hr⟩, hRd⟩ := closingX_run (co := coX c.sccs)
    (NScc := NSccX Q lib fin lsN jhN outC c.sccs) (NLeaf := NLeafX Q lib fcc D callsN outC lsN jhN c.sccs)
    hI hcov hin hS hscc hinl hw hd hfm hm rfl rfl
    (hitX hQ HHit (fun x hx => sccsHitX hS hscc hkey (askReachX_creach hI hcov hin hS hscc hinl hx)))
    (leafHitX hQ hcc) (fun k _ => leafMissX hcc hso hDso hl2o k) HBody (⟨c, rfl⟩ : KX c.sccs) rfl hJ
  rw [hkey] at hsc
  cases hsc
  exact ⟨c'.1, m, c'.2, hmo, hRd, hq, hr⟩

end Formalization.Link

#print axioms Formalization.Link.leafHitX
#print axioms Formalization.Link.leafMissX
#print axioms Formalization.Link.hitX
#print axioms Formalization.Link.closingX_nock
