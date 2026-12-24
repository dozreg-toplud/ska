import lemmas.Fin.FinGapJ
import lemmas.Fin.FinSoftStatic
import lemmas.Opt.MonoQ
import lemmas.Opt.EntryStatic
import lemmas.Opt.PesFlatProof
import lemmas.Total.CoerceMid
import lemmas.Total.SoftRum
import lemmas.Opt.CelView
import lemmas.Opt.OptInOK

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track OPT: the static side of the distance (OPT): `StaticX`, (CEL) and (BR) as statements (split from `GapOpt.lean`, run three)

FIN's `gapGXL` (`lemmas/Fin/FinGapJ.lean`, the top at the joint invariant since 2026-12-23) takes the distance
(OPT) as ONE hypothesis `hO : OptStep ..` at the invariant `fun st => InvGL libT pk st ∧ X st`, for a state
predicate `X` that the pokes keep.  Here `X` is

  `StaticX st := InvQM (fun _ => StaticAnn) StaticAnn libT RGN st`:

the totality track's `InvXN`, and the two static clauses (`StaticAnn`: a poison certificate and a cell annotation)
of every straight of `nary.cache` and of `mono.cache`.  With it `hO` is FIN's `optStepGXL` (my `optStepGX`,
`OptStepInst.lean`, at the joint invariant) from `CacheOpt` at the states with `InvGL` and `StaticX`, and `CacheOpt` is `cacheOpt_of` (`EntryStatic.lean`):

* its field `entry` (`EntryOK` against every oracle) is a THEOREM from `StaticX` (`entryAll_of_ok`);
* its field `keeps` (what `+optimize` returns `Keeps` the entry) is the statement `KeepsCache` (BR), at the states
  of the pokes.  SINCE RUN SIX IT IS A THEOREM with no premise (`QRetO.keepsCache`, `lemmas/Opt/GuardDriver.lean`):
  the eighth Hoon round made `+trim-trace-hints` check the bracket of its input, and `passesH` names the checked
  pass.  (The plain bracket of the trace hints is false at the join of a deferred `%mean`, which is why no
  invariant of the entry gave it before.)

THE ATTEMPT OF RUN THREE, ROLLED BACK IN RUN FOUR (2026-12-23): for some hours `KeepsCache` was derived from two
named premises, `BrPrem` (the bracket up to keys that are not count-safe, `BrU`, at the straight that enters
`+optimize`) and `AliasBrU` (`+alias` keeps `BrU`, `lemmas/Ska/OptBrUDriver.lean`).  **`AliasBrU` IS FALSE** (the
witness is in its doc comment: `+alias` merges two keys, and a key that was not count-safe becomes count-safe
without becoming bracketed), so it is no binder of the top any more.  What was proved under it stays as
CONDITIONAL lemmas, at a state predicate of their own: `BrQ`, `BrPrem`, `StaticB`, `StaticXB`, `KeepsCacheB`,
`keepsCacheB : AliasBrU .. → KeepsCacheB pk`.  Nothing of the top reads them.  `BrPrem` is a statement about what
ONE compile returns (not refutable by a hand-built block; rows EXECUTED 2026-12-23 on the real Hoon, 2,258 n-ary and
377 mono straights of set m4, the six wide sets and set S: the bracket up to the keys that are not
count-consistent 0 false), but alone it gives nothing: the invariant that replaces `BrU` must say more.

`StaticX` is kept by the pokes (`pokeKeepsQMI`, `fastKeepsQM`, `invQM_emptyN`, `lemmas/Opt/MonoQ.lean`) from the
statement about ONE compile:

* the poison half of a compile by arguments: `memberQ_pois`, under TOT's three steps of the finish, which are
  theorems under `SoftPre` (`coerceMid_of_softPre`, `softMid_of_ned`, `pesMid`), the named fact `SoftRum` (TOT's
  fold of `+soft-done`), and `PesFlat`, a theorem (`pesFlat`, `lemmas/Opt/PesFlatProof.lean`);
* the poison half of a compile by subject: `unaryP_pois`, under `WalkPre` alone;
* the cell half of both: `CelPrem` (CEL), which `celPrem_of` gives from `CelMono` and `CelMember` (both theorems
  since run three: `celMember` from `WalkPreN`, `lemmas/Opt/CelLazy.lean`; `celMono` from `WalkPre`,
  `lemmas/Opt/CelMono.lean`): an all-blocks cell annotation (`BlocksOKAV`, `lemmas/Opt/CelView.lean`) of the blocks seen
  through `unproxy`, by subject behind `+kerf` and by arguments behind `+soft-done` (and behind `+coerce-soft` of
  a pessimized shape).  The carries through the immediates of the bake (`celFront_addOps`) and through
  `+to-straight` (`celAnn_renU`, `celAnn_toStraightU`) are theorems.

`SoftRum` is TOT's `softRum_of_softPre` (`lemmas/Total/SoftRum.lean`) from `SoftPre` (`SoftCensus` is its theorem).

The top (`pokeKeepsStatic`, `soundOpt`, `gapOpt`) is `lemmas/Opt/GapOpt.lean`, which imports the proofs of (CEL-N)
(`lemmas/Opt/CelLazy.lean`); this file holds what those proofs read (`CelFront`, `CelMember`, `CelMono`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace QRetO

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- "A cell annotation exists", of a straight: the second clause of `StaticAnn`. -/
def CelQ (s : Straight TM) : Prop := ∃ K, Glue.CelAnn s.blocks K

/-- **(CEL)**: the straight of one compile has a cell annotation (every `%hed` / `%tal` is behind a `%cel` or a yes
edge of a `%clq` of its register), by arguments and by subject, under the statics of the compile.  `celPrem_of`
gives it from `CelMono` and `CelMember`.  Rows (EXECUTED, the 25 sets): 0 false at every entry
of the two caches. -/
structure CelPrem : Prop where
  nary : MemberQ (fun _ => CelQ)
  mono : UnaryP CelQ

/-- What (CEL) asks of a state `+to-straight` takes, entered at block `o`: an all-blocks cell annotation of the
blocks seen through `unproxy`, with nothing annotated at the entry block. -/
def CelFront (g : Comp.Gen TM) (o : Nat) : Prop :=
  ∃ K, BlocksOKAV (renView g.blocks (unproxy g.cond)) K ∧ ∀ s, ¬ K o s

/-- **The local form of the cell guard gives `CelFront`** (`CelLocal`, `lemmas/Opt/CelView.lean`: no annotation
named; the form for a field of the walk's post and for a step of `+soft-done`). -/
theorem celFront_of_local {g : Comp.Gen TM} {o : Nat}
    (h : CelLocal (renView g.blocks (unproxy g.cond)) o) : CelFront g o := blocksOKAV_local h

/-- **(CEL-U)** (a theorem from `WalkPre`: `celMono`, `lemmas/Opt/CelMono.lean`): behind `+kerf` of a walk at mono
`&`, `CelFront` at the block of `+kerf`.
Rows (EXECUTED, the 25 sets, `OPT celAllU` at u-M2): 0 false at 1253 walks; controls (no yes edge of `%clq`; no
annotation) false at 693. -/
def CelMono : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 s2 : GenSf TM) (o sub : Nat),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    kerfS nex s1 = some ((o, sub), s2) → CelFront s2.g o

/-- **(CEL-N)** (a theorem from `WalkPreN`: `celMember`, `lemmas/Opt/CelLazy.lean`): of a compile by arguments, at the state behind `+soft-done`: no register of the
baked need is a proxy, and `CelFront` at the entry block; and behind `+coerce-soft` of a pessimized shape: no
register of its entry need is a proxy, and `CelFront` at its entry block.  Rows (EXECUTED, the 25 sets, `OPT prox
need`, `OPT celAllU` at n-M4 and n-M6): 0 false; controls false. -/
def CelMember : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (cape : Cape) (dat : Noun)
    (r : MemRes LS) (st s3 : GenSf TM) (g3 : Comp.Gen TM),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm → b.less = Sock.mk cape dat →
    memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st) →
    coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
    softDone softEmit TreapMap.tap s3 = some g3 →
    ((∀ x ∈ flattenNeed r.bak.1, HoonMap.get g3.cond x = Option.none) ∧ CelFront g3 r.o) ∧
    ∀ (g4 : Comp.Gen TM) (p np : NeedOrd) (nd : Need) (first : Nat) (g5 : Comp.Gen TM),
      addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4) → SNormO p →
      msgOrdKept r.needNew p cape = some np →
      coerceSoftM b (env.ring b) np r.bak.1 r.o g4 = some ((nd, first), g5) →
      (∀ x ∈ flattenNeed nd, HoonMap.get g5.cond x = Option.none) ∧ CelFront g5 first

/-- **Ops with no `%hed` / `%tal` put in front of the entry block keep `CelFront`** and the proxies (the
immediates of the bake). -/
theorem celFront_addOps {g g' : Comp.Gen TM} {o : Nat} {ops : List Pole}
    (hops : ∀ p ∈ ops, Glue.splitReg p = Option.none) (h : addOps o ops g = some ((), g')) (hF : CelFront g o) :
    g'.cond = g.cond ∧ CelFront g' o := by
  unfold addOps at h
  split at h
  · cases h; exact ⟨rfl, hF⟩
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      refine ⟨rfl, ?_⟩
      obtain ⟨K, hB, ho⟩ := hF
      refine ⟨K, blocksOKAV_front hB ho (fun k b' hk => ?_), ho⟩
      have hk' : (HoonMap.get (HoonMap.put g.blocks o { b with body := ops ++ b.body }) k).map
          (renBlob (unproxy g.cond)) = some b' := hk
      rw [HoonMap.get_put] at hk'
      by_cases ko : k = o
      · rw [if_pos ko] at hk'
        simp only [Option.map_some, Option.some.injEq] at hk'
        subst hk'
        refine Or.inr ⟨ko, renBlob (unproxy g.cond) b, ops.map (renPole (unproxy g.cond)),
          by simp [renView, hb], ?_, ?_⟩
        · simp [renBlob, List.map_append]
        · intro p hp
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
          rw [splitReg_ren, hops p0 hp0]; rfl
      · rw [if_neg ko] at hk'
        exact Or.inl ⟨ko, hk'⟩

/-- **The straight of one run of `+compile-unary` has a cell annotation**, under (CEL-U). -/
theorem unaryP_cel (hU : CelMono) : UnaryP CelQ := by
  intro env code nm str hes hno hh hc hx h
  unfold unaryText at h
  obtain ⟨⟨nex, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, e2, h⟩ := Option.bind_eq_some_iff.mp h
  have e3 : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := h
  obtain ⟨K, hB, ho⟩ := hU env code nm nex s1 s2 o sub hes hno hh hc hx e1 e2
  obtain ⟨start, hs, -, hren⟩ := Total.toStraightF_spec e3
  exact celAnn_renU hs (Total.renReg_inj sub) hren hB ho

/-- **The straight of one compile by arguments has a cell annotation**, under (CEL-N). -/
theorem memberQ_cel (hN : CelMember) : MemberQ (fun _ => CelQ) := by
  intro env code b nm keep was prev out hes hno hso hh hc hx hprev hmem
  cases hbl : b.less with
  | void =>
    unfold memberDone at hmem
    rw [hbl] at hmem
    cases hmem
  | mk cape dat =>
    obtain ⟨nex', s1', nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
      memberRes_ret hso hh hc hx cape dat
    obtain ⟨pes, hfin, hpes⟩ := memberDone_str hbl hres hmem
    obtain ⟨s3, g3, g4, h3, hs, h4, h5⟩ := finishS_parts hfin
    obtain ⟨⟨hn3, hF3⟩, hpesN⟩ := hN env code b nm cape dat _ _ s3 g3 hes hno hso hh hc hx hbl hres h3 hs
    obtain ⟨hcond, K, hB, hK⟩ := celFront_addOps (fun p hp => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp; rfl) h4 hF3
    have hn4 : ∀ x ∈ flattenNeed bak.1, HoonMap.get g4.cond x = Option.none := fun x hx => by
      rw [hcond]; exact hn3 x hx
    cases pes with
    | none =>
      have h5n : toStraightF g4.cond g4.blocks bak.1 nex'.th.there = some out.str := h5
      exact celAnn_toStraightU hn4 h5n hB hK
    | some np =>
      obtain ⟨p, hpp, hk⟩ := hpes np rfl
      have h5' : (coerceSoftM b (env.ring b) np bak.1 nex'.th.there g4).bind
          (fun (x : (Need × Nat) × Comp.Gen TM) => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some out.str := h5
      obtain ⟨⟨⟨nd5, first⟩, g5⟩, e5, h6⟩ := Option.bind_eq_some_iff.mp h5'
      obtain ⟨hn5, K5, hB5, hK5⟩ := hpesN g4 p np nd5 first g5 h4 (hprev p hpp) hk e5
      exact celAnn_toStraightU hn5 h6 hB5 hK5

/-- **(CEL) from its two named premises** at the states `+to-straight` takes. -/
theorem celPrem_of (hU : CelMono) (hN : CelMember) : CelPrem := ⟨memberQ_cel hN, unaryP_cel hU⟩

/-- The two static clauses of the straight of a compile by arguments. -/
theorem memberQ_static (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSR : SoftRum)
    (hPF : PesFlat) (hCel : CelPrem) : MemberQ (fun _ => StaticAnn) :=
  fun env code b nm keep was prev out h1 h2 h3 h4 h5 h6 h7 h8 =>
    ⟨memberQ_pois hWN hC hS hP hSR hPF env code b nm keep was prev out h1 h2 h3 h4 h5 h6 h7 h8,
      hCel.nary env code b nm keep was prev out h1 h2 h3 h4 h5 h6 h7 h8⟩

/-- The two static clauses of the straight of a compile by subject. -/
theorem unaryP_static (hW : WalkPre) (hCel : CelPrem) : UnaryP StaticAnn :=
  fun env code nm str h1 h2 h3 h4 h5 h6 =>
    ⟨unaryP_pois hW env code nm str h1 h2 h3 h4 h5 h6, hCel.mono env code nm str h1 h2 h3 h4 h5 h6⟩

/-- **The trace hints of a straight are bracketed up to keys that are not count-safe** (`BrU`,
`lemmas/Ska/OptTrimCnt.lean`). -/
def BrQ (s : Straight TM) : Prop := BrU s.blocks

/-- **(BR) AT THE STRAIGHT THAT ENTERS `+optimize`, NAMED, NOT PROVED** (owner: track OPT): `BrQ` of the straight
of one compile by arguments and of one compile by subject.  NO BINDER OF THE TOP since run four (see the head of
the file): alone it gives nothing, since `+alias` does not keep `BrU`. -/
structure BrPrem : Prop where
  nary : MemberQ (fun _ => BrQ)
  mono : UnaryP BrQ

/-- The three static clauses of a straight: `StaticAnn` and `BrQ`. -/
def StaticB (c : Straight TM) : Prop := StaticAnn c ∧ BrQ c

theorem memberQ_staticB (hS : MemberQ (fun _ => StaticAnn)) (hB : BrPrem) : MemberQ (fun _ => StaticB) :=
  fun env code b nm keep was prev out h1 h2 h3 h4 h5 h6 h7 h8 =>
    ⟨hS env code b nm keep was prev out h1 h2 h3 h4 h5 h6 h7 h8,
      hB.nary env code b nm keep was prev out h1 h2 h3 h4 h5 h6 h7 h8⟩

theorem unaryP_staticB (hS : UnaryP StaticAnn) (hB : BrPrem) : UnaryP StaticB :=
  fun env code nm str h1 h2 h3 h4 h5 h6 =>
    ⟨hS env code nm str h1 h2 h3 h4 h5 h6, hB.mono env code nm str h1 h2 h3 h4 h5 h6⟩

/-- **The state predicate beside `InvGL`**: `InvXN`, and `StaticAnn` of every straight of the two caches. -/
def StaticX (st : StX M H) : Prop := InvQM (M := M) (H := H) (fun _ => StaticAnn) StaticAnn libT RGN st

/-- **(BR)**: what `optArm passesH` returns on an entry of the two caches `Keeps` it, at the states with `InvGL`
and `StaticX`.  A THEOREM since run six of track OPT: `QRetO.keepsCache` (`lemmas/Opt/GuardDriver.lean`), no
premise.  (`optOK_keeps`, `OptInOK.lean`, gives it at an entry whose trace hints are bracketed in the plain form,
which is false at the join of a deferred `%mean`.) -/
def KeepsCache (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ st, InvGL (M := M) (H := H) libT pk st ∧ StaticX st → ∀ b c c',
    Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    optArm passesH c = some c' → Keeps c c'

/-- (CONDITIONAL, not read by the top) the state predicate with the third clause `BrQ`. -/
def StaticXB (st : StX M H) : Prop := InvQM (M := M) (H := H) (fun _ => StaticB) StaticB libT RGN st

/-- (CONDITIONAL, not read by the top) `KeepsCache` at the states with `InvGL` and `StaticXB`. -/
def KeepsCacheB (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ st, InvGL (M := M) (H := H) libT pk st ∧ StaticXB st → ∀ b c c',
    Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    optArm passesH c = some c' → Keeps c c'

/-- **(CONDITIONAL, not read by the top; ITS HYPOTHESIS `AliasBrU` IS FALSE, see the doc comment of `AliasBrU`)**:
`KeepsCacheB` from `AliasBrU` at the pick of the poke model: an entry of the two caches has `OptOK` (the totality
track's invariant) and `BrU` (`StaticXB`), and `optOK_keeps_brU` runs the driver.  Kept for the proof shape: the
invariant that replaces `BrU` goes the same way. -/
theorem keepsCacheB {pk : StX M H → Ovum → Option (Prod TM × StX M H)}
    (hAl : AliasBrU (Map := TM) Total.pickH) : KeepsCacheB (M := M) (H := H) pk := by
  intro st hI b c c' hm ho
  have hO : Total.OptOK c := by
    rcases hm with hm | hm
    · exact hI.2.q.n.inv.inv.mono b c hm
    · exact hI.2.q.n.nary b c hm
  exact optOK_keeps_brU hO (hm.elim (hI.2.m b c) (hI.2.q.q b c)).2 hAl ho

/-- **`CacheOpt` at the states with `InvGL` and `StaticX`**: `entry` is a theorem, `keeps` is (BR). -/
theorem cacheOpt_static {pk : StX M H → Ovum → Option (Prod TM × StX M H)} (hK : KeepsCache pk) :
    ∀ st, InvGL (M := M) (H := H) libT pk st ∧ StaticX st → CacheOpt libT st :=
  fun st hI => cacheOpt_of hI.2.q.n (hK st hI) (fun b c hm => hm.elim (hI.2.m b c) (hI.2.q.q b c))
end QRetO

#check @QRetO.celFront_of_local
#check @QRetO.celFront_addOps
#check @QRetO.celPrem_of
#check @QRetO.keepsCacheB
#check @QRetO.cacheOpt_static
#print axioms QRetO.celFront_of_local
#print axioms QRetO.celFront_addOps
#print axioms QRetO.celPrem_of
#print axioms QRetO.keepsCacheB
#print axioms QRetO.cacheOpt_static

end Opt
end SkaModel
end Formalization
