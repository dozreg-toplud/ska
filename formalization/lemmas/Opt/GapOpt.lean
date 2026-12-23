import lemmas.Fin.FinGapTop
import lemmas.Opt.MonoQ
import lemmas.Opt.EntryStatic
import lemmas.Opt.PesFlatProof
import lemmas.Total.CoerceMid
import lemmas.Total.SoftRum
import lemmas.Opt.CelView

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track OPT, run one: `Assembly.Gap` of the instance with the distance (OPT) opened into its named pieces

FIN's `gapGX` (`lemmas/Fin/FinGapTop.lean`) takes the distance (OPT) as ONE hypothesis `hO : OptStep ..` at the
invariant `fun st => InvG libT pk st ∧ X st`, for a state predicate `X` that the pokes keep.  Here `X` is

  `StaticX st := InvQM (fun _ => StaticAnn) StaticAnn libT RGN st`:

the totality track's `InvXN`, and the two static clauses (`StaticAnn`: a poison certificate and a cell annotation)
of every straight of `nary.cache` and of `mono.cache`.  With it `hO` is `optStepGX` (`OptStepInst.lean`) from
`CacheOpt` at the states with `InvG` and `StaticX`, and `CacheOpt` is `cacheOpt_of` (`EntryStatic.lean`):

* its field `entry` (`EntryOK` against every oracle) is a THEOREM from `StaticX` (`entryAll_of_ok`);
* its field `keeps` (what `+optimize` returns `Keeps` the entry) is the named premise `KeepsCache` (BR): it waits
  for the weak bracket of the trace hints (the plain one is false at the join of a deferred `%mean`).

`StaticX` is kept by the pokes (`pokeKeepsQMI`, `fastKeepsQM`, `invQM_emptyN`, `lemmas/Opt/MonoQ.lean`) from the
statement about ONE compile:

* the poison half of a compile by arguments: `memberQ_pois`, under TOT's three steps of the finish, which are
  theorems under `SoftPre` (`coerceMid_of_softPre`, `softMid_of_ned`, `pesMid`), the named fact `SoftRum` (TOT's
  fold of `+soft-done`), and `PesFlat`, a theorem (`pesFlat`, `lemmas/Opt/PesFlatProof.lean`);
* the poison half of a compile by subject: `unaryP_pois`, under `WalkPre` alone;
* the cell half of both: `CelPrem` (CEL), which `celPrem_of` gives from the two named premises `CelMono` and
  `CelMember`, NOT proved: an all-blocks cell annotation (`BlocksOKAV`, `lemmas/Opt/CelView.lean`) of the blocks seen
  through `unproxy` at the state `+to-straight` takes, by subject (behind `+kerf`) and by arguments (behind the
  immediates of the bake, and behind `+coerce-soft` of a pessimized shape).  The carry through `+to-straight` is a
  theorem (`celAnn_renU`, `celAnn_toStraightU`).

`SoftRum` is TOT's `softRum_of_census` (`lemmas/Total/SoftRum.lean`) from `SoftPre` and `SoftCensus`.

**`gapOpt`** is `gapGX` at this `X`: its hypothesis list has no `hO`, no `FinishOpt` and no `GhostKeeps` (FIN's
`ghostKeepsG` gives it from hypotheses of the list), but the pieces under them: `SoftPre`, `SoftCensus`, `CelMono`,
`CelMember`, `KeepsCache`.  `soundOpt` is the same instance of `soundGX`.  `hSP : SoftPre` enters each of
`pokeKeepsStatic`, `soundOpt`, `gapOpt` as a binder only: when `SoftPre` is a theorem, the binder goes and one
`have hSP : SoftPre := ..` at the head of the proof takes its place.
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
gives it from the named premises `CelMono` and `CelMember`.  Rows (EXECUTED, the 25 sets): 0 false at every entry
of the two caches. -/
structure CelPrem : Prop where
  nary : MemberQ (fun _ => CelQ)
  mono : UnaryP CelQ

/-- What (CEL) asks of a state `+to-straight` takes, entered at block `o`: an all-blocks cell annotation of the
blocks seen through `unproxy`, with nothing annotated at the entry block. -/
def CelFront (g : Comp.Gen TM) (o : Nat) : Prop :=
  ∃ K, BlocksOKAV (renView g.blocks (unproxy g.cond)) K ∧ ∀ s, ¬ K o s

/-- **(CEL-U), NAMED, NOT PROVED**: behind `+kerf` of a walk at mono `&`, `CelFront` at the block of `+kerf`.
Rows (EXECUTED, the 25 sets, `OPT celAllU` at u-M2): 0 false at 1253 walks; controls (no yes edge of `%clq`; no
annotation) false at 693. -/
def CelMono : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS) (s1 s2 : GenSf TM) (o sub : Nat),
    SndOK snd → Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    kerfS nex s1 = some ((o, sub), s2) → CelFront s2.g o

/-- **(CEL-N), NAMED, NOT PROVED**: of a compile by arguments, at the state behind the immediates of the bake
(the state `+to-straight` takes when the shape is not pessimized), and behind `+coerce-soft` of a pessimized shape:
no register of the entry need is a proxy, and `CelFront` at the entry block.  Rows (EXECUTED, the 25 sets,
`OPT prox need`, `OPT celAllU` at n-M6 and n-M5): 0 false; controls false. -/
def CelMember : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (cape : Cape) (dat : Noun)
    (r : MemRes LS) (st s3 : GenSf TM) (g3 g4 : Comp.Gen TM),
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm → b.less = Sock.mk cape dat →
    memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st) →
    coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
    softDone softEmit TreapMap.tap s3 = some g3 →
    addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4) →
    ((∀ x ∈ flattenNeed r.bak.1, HoonMap.get g4.cond x = Option.none) ∧ CelFront g4 r.o) ∧
    ∀ (p np : NeedOrd) (nd : Need) (first : Nat) (g5 : Comp.Gen TM), SNormO p →
      msgOrdKept r.needNew p cape = some np →
      coerceSoftM b (env.ring b) np r.bak.1 r.o g4 = some ((nd, first), g5) →
      (∀ x ∈ flattenNeed nd, HoonMap.get g5.cond x = Option.none) ∧ CelFront g5 first

/-- **The straight of one run of `+compile-unary` has a cell annotation**, under (CEL-U). -/
theorem unaryP_cel (hU : CelMono) : UnaryP CelQ := by
  intro env snd nm str hsnd hh hc hx h
  unfold unaryText at h
  obtain ⟨⟨nex, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o, sub⟩, s2⟩, e2, h⟩ := Option.bind_eq_some_iff.mp h
  have e3 : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := h
  obtain ⟨K, hB, ho⟩ := hU env snd nm nex s1 s2 o sub hsnd hh hc hx e1 e2
  obtain ⟨start, hs, -, hren⟩ := Total.toStraightF_spec e3
  exact celAnn_renU hs (Total.renReg_inj sub) hren hB ho

/-- **The straight of one compile by arguments has a cell annotation**, under (CEL-N). -/
theorem memberQ_cel (hN : CelMember) : MemberQ (fun _ => CelQ) := by
  intro env code b nm keep was prev out hso hh hc hx hprev hmem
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
    obtain ⟨⟨hn4, K, hB, hK⟩, hpesN⟩ := hN env code b nm cape dat _ _ s3 g3 g4 hso hh hc hx hbl hres h3 hs h4
    cases pes with
    | none =>
      have h5n : toStraightF g4.cond g4.blocks bak.1 nex'.th.there = some out.str := h5
      exact celAnn_toStraightU hn4 h5n hB hK
    | some np =>
      obtain ⟨p, hpp, hk⟩ := hpes np rfl
      have h5' : (coerceSoftM b (env.ring b) np bak.1 nex'.th.there g4).bind
          (fun (x : (Need × Nat) × Comp.Gen TM) => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2) = some out.str := h5
      obtain ⟨⟨⟨nd5, first⟩, g5⟩, e5, h6⟩ := Option.bind_eq_some_iff.mp h5'
      obtain ⟨hn5, K5, hB5, hK5⟩ := hpesN p np nd5 first g5 (hprev p hpp) hk e5
      exact celAnn_toStraightU hn5 h6 hB5 hK5

/-- **(CEL) from its two named premises** at the states `+to-straight` takes. -/
theorem celPrem_of (hU : CelMono) (hN : CelMember) : CelPrem := ⟨memberQ_cel hN, unaryP_cel hU⟩

/-- The two static clauses of the straight of a compile by arguments. -/
theorem memberQ_static (hWN : WalkPreN) (hC : CoerceMid) (hS : SoftMid) (hP : PesMid) (hSR : SoftRum)
    (hPF : PesFlat) (hCel : CelPrem) : MemberQ (fun _ => StaticAnn) :=
  fun env code b nm keep was prev out h1 h2 h3 h4 h5 h6 =>
    ⟨memberQ_pois hWN hC hS hP hSR hPF env code b nm keep was prev out h1 h2 h3 h4 h5 h6,
      hCel.nary env code b nm keep was prev out h1 h2 h3 h4 h5 h6⟩

/-- The two static clauses of the straight of a compile by subject. -/
theorem unaryP_static (hW : WalkPre) (hCel : CelPrem) : UnaryP StaticAnn :=
  fun env snd nm str h1 h2 h3 h4 h5 =>
    ⟨unaryP_pois hW env snd nm str h1 h2 h3 h4 h5, hCel.mono env snd nm str h1 h2 h3 h4 h5⟩

/-- **The state predicate beside `InvG`**: `InvXN`, and `StaticAnn` of every straight of the two caches. -/
def StaticX (st : StX M H) : Prop := InvQM (M := M) (H := H) (fun _ => StaticAnn) StaticAnn libT RGN st

/-- **(BR), NAMED, NOT PROVED**: what `optArm passesH` returns on an entry of the two caches `Keeps` it, at the
states with `InvG` and `StaticX`.  (`optOK_keeps`, `OptInOK.lean`, gives it at an entry whose trace hints are
bracketed in the plain form, which is false at the join of a deferred `%mean`; the weak form is not proved.) -/
def KeepsCache (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ st, InvG (M := M) (H := H) libT pk st ∧ StaticX st → ∀ b c c',
    Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    optArm passesH c = some c' → Keeps c c'

/-- **`CacheOpt` at the states with `InvG` and `StaticX`**: `entry` is a theorem, `keeps` is (BR). -/
theorem cacheOpt_static {pk : StX M H → Ovum → Option (Prod TM × StX M H)} (hK : KeepsCache pk) :
    ∀ st, InvG (M := M) (H := H) libT pk st ∧ StaticX st → CacheOpt libT st :=
  fun st hI => cacheOpt_of hI.2.q.n (hK st hI) (fun b c hm => hm.elim (hI.2.m b c) (hI.2.q.q b c))

/-- **The pokes keep `StaticX`.** -/
theorem pokeKeepsStatic (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hSP : SoftPre) (hCen : Total.SoftCensus) (hCU : CelMono) (hCN : CelMember)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (StaticX (M := M) (H := H)) :=
  pokeKeepsQMI (memberQ_static hWN (coerceMid_of_softPre hSP) (softMid_of_ned hSP) pesMid
      (softRum_of_census hSP hCen) pesFlat (celPrem_of hCU hCN))
    (unaryP_static hW (celPrem_of hCU hCN)) A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP) opt

/-- **`Sound` of the instance at `InvG` and `StaticX`**, the distance (OPT) opened into its named pieces. -/
theorem soundOpt (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hSP : SoftPre) (hCen : Total.SoftCensus) (hCU : CelMono) (hCN : CelMember)
    (hNC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMC : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hK : KeepsCache (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
        StaticX st) :=
  soundGX A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP) hNC hMC
    (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hCen hCU hCN _)
    (optStepGX A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)
      (ghostKeepsG A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)) hNC hMC
      (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hCen hCU hCN _) (cacheOpt_static hK))

/-- **`Assembly.Gap` of the instance at `InvG` and `StaticX`**: FIN's `gapGX` with the distance (OPT) opened into
its named pieces.  No `hO`, no `FinishOpt`. -/
theorem gapOpt (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN)
    (hSP : SoftPre) (hCen : Total.SoftCensus) (hCU : CelMono) (hCN : CelMember)
    (hNC : NaryCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hMC : MonoCode (gul := (A 0)) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hK : KeepsCache (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (fun st => InvG (gul := (A 0)) (M := M) (H := H) libT
        (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧ StaticX st)) :=
  gapGX B A0 hd0 hpm hls hlf hmf hhe hrf hsoft hW hWN (finishOpt_of_softPre hSP) hNC hMC
    (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hCen hCU hCN _)
    (fun st r q p st' hx hp => fastKeepsQM (armsI A0 env fold frozen) rfl _ hx hp)
    (invQM_emptyN _ _ libT hot)
    (optStepGX A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)
      (ghostKeepsG A0 hrf hsoft hW hWN (finishOpt_of_softPre hSP)) hNC hMC
      (pokeKeepsStatic A0 hrf hsoft hW hWN hSP hCen hCU hCN _) (cacheOpt_static hK))

end QRetO

#check @QRetO.celPrem_of
#check @QRetO.cacheOpt_static
#check @QRetO.pokeKeepsStatic
#check @QRetO.soundOpt
#check @QRetO.gapOpt
#print axioms QRetO.celPrem_of
#print axioms QRetO.cacheOpt_static
#print axioms QRetO.pokeKeepsStatic
#print axioms QRetO.soundOpt
#print axioms QRetO.gapOpt

end Opt
end SkaModel
end Formalization
