import lemmas.Link.State.DireClosed
import lemmas.Link.State.ColeRing

/-!
# Every value of `call.cole` is a ring: the pokes and the cores of the top (track RING, run one, 2026-12-24)

`ColeRing.lean` has the writers of `call.cole` and of the paths of the registrations.  Here they are put under the
poke of the top (`Top.pokeP`) and under its invariant on cores.

* **`RingInv st`**: `RGP st.jets.reg ∧ ColeRing st.jets.cole`: the paths of the registrations are lists of atoms,
  and every value of `call.cole` is a ring.
* **`ringInv_poke`**: every poke of the model that returns keeps `RingInv`, from a state whose registrations have
  `RGN`: `%full` (the scan, `Total.scanArmX_ring`; the compile step leaves `jets`), `%dire` (the compile step),
  `%fast` (`Total.fastPokeN_ring`); `%jets` does not return.
* **`KPR`**: the invariant of the top on cores with the ring clause: the core reads as a state with `InvP`,
  `CacheBells` (this is `Top.KP`, `DireClosed.lean`) AND `RingInv`.  `RingInv` rides beside `InvP` the way
  `CacheBells` does: no structure of the invariants gets a field.
* `kpr_start`: the pill's `cor` has it.  `kpr_poke`, `kpr_fast`: the three issued pokes keep it.
* **`direG_PR`**: `DireG (pkFr bridge pokeP) KPR HasCode`, the laws that `Top.pokeModel_of_at` asks of the invariant
  of a top (`Top.direG_P` with `KPR` for `KP`).

So `RingInv` is a theorem at every core the top's proof meets: the top carries an invariant `K` of cores along
`Reach` (`pokeModel_of_at`, `lemmas/Top/GapTop.lean`), from `K cor` by the laws `DireG`; with `K := KPR` the link
of `+poke` is asked at cores with `KPR` only (`PokeModelAt`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `DireClosed.lean`). -/
local instance libAtR : LibAt libP := ⟨⟩

/-- **The ring clause of a state**: the paths of the registrations are lists of atoms, and every value of
`call.cole` is a ring. -/
def RingInv (st : SX) : Prop := RGP st.jets.reg ∧ ColeRing st.jets.cole

/-- `RingInv` gives the line that the links read: every value of `call.cole` is the noun of its ring. -/
theorem RingInv.ring {st : SX} (h : RingInv st) :
    ∀ (b : Bell) (u : Noun), Treap.get st.jets.cole b = some u → (ringOfNoun u).toNoun = u := h.2

/-- The empty state has `RingInv`. -/
theorem ringInv_empty : RingInv (emptyN ()) := ⟨rgp_empty (A 0), coleRing_empty⟩

/-- The compile step leaves `jets`. -/
theorem compileStepF_jets {A : Arms FinMap TM (JX FinMap Total.Regs) Unit (CRX FinMap)}
    {opt : Straight TM → Option (Straight TM)} {st : SX} {b : Bell} {m : Bool} {p : Straight TM × SX}
    (h : compileStepF A opt st b m = some p) : p.2.jets = st.jets := by
  unfold compileStepF at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, -, e⟩ := Option.map_eq_some_iff.mp h
  subst e
  rfl

/-- **Every poke of the model that returns keeps `RingInv`**, from a state whose registrations have `RGN`. -/
theorem ringInv_poke {st st' : SX} {ov : Ovum} {p : Prod TM} (hR : RGN st.jets.reg) (hQ : RingInv st)
    (hp : pokeP st ov = some (p, st')) : RingInv st' := by
  cases ov with
  | full s f =>
    have hp' : pokeSF (armsI a0P (envTop softSpotP) foldP frozenP) (optArm passesH) st (Ovum.full s f) =
        some (p, st') := hp
    simp only [pokeSF] at hp'
    obtain ⟨q, hq, hp'⟩ := Option.bind_eq_some_iff.mp hp'
    have hj : (armsI a0P (envTop softSpotP) foldP frozenP).jetRoot q.2.2.1 st.hot q.1 = none := rfl
    rw [hj] at hp'
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp hp'
    cases e
    have hk : scanArmX (envTop softSpotP) (jetX XN) foldP frozenP (anaFuel (envTop softSpotP) (regX XN)) bakeFuel
        XN s f st.long st.jets st.hot = some q := hq
    have h1 := scanArmX_ring (envTop_registerFast softSpotP) hR hQ.1 hQ.2 hk
    have hjt := compileStepF_jets hr
    show RGP r.2.jets.reg ∧ ColeRing r.2.jets.cole
    rw [hjt]
    exact h1
  | dire b m =>
    have hp' : pokeSF (armsI a0P (envTop softSpotP) foldP frozenP) (optArm passesH) st (Ovum.dire b m) =
        some (p, st') := hp
    simp only [pokeSF] at hp'
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp hp'
    cases e
    have hjt := compileStepF_jets hr
    show RGP r.2.jets.reg ∧ ColeRing r.2.jets.cole
    rw [hjt]
    exact hQ
  | fast r q =>
    have hp' : (fastPokeN st r q).map (fun x => ((Prod.nil : Prod TM), ({ st with jets := x.1, cache := x.2 } : SX))) =
        some (p, st') := hp
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hp'
    cases e
    exact fastPokeN_ring hR hQ.1 hQ.2 hx
  | jets q =>
    have hn : pokeP st (Ovum.jets q) = none := rfl
    rw [hn] at hp
    cases hp

/-- The registrations of a state with the invariant of the top have `RGN`. -/
theorem rgn_of_invP {st : SX} (hI : InvP st) : RGN st.jets.reg :=
  (hI.1.1.at (A 0)).n.inv.inv.inv.scan.rg

/-! ## The invariant on cores -/

/-- **The invariant of the top on cores, with the ring clause**: the core reads as a state with the invariant of
the top, `CacheBells`, and `RingInv`. -/
def KPR : Noun → Prop := InvFr bridge (fun st => (InvP st ∧ CacheBells st) ∧ RingInv st)

theorem KPR.kp {cr : Noun} (h : KPR cr) : KP cr :=
  let ⟨st, hd, hI⟩ := h; ⟨st, hd, hI.1⟩

/-- At a core with `KPR`, the state it reads as has `RingInv`. -/
theorem KPR.ring {cr : Noun} (h : KPR cr) {st : SX} (hd : bridge.dec cr = some st) : RingInv st := by
  obtain ⟨st0, hd0, hI⟩ := h
  rw [hd0] at hd
  cases hd
  exact hI.2

/-- **The pill's `cor` has `KPR`**: it reads as the empty state. -/
theorem kpr_start : KPR cor :=
  ⟨emptyN (), bridge_hd0,
    ⟨⟨invGL_emptyN a0P libP (envTop softSpotP) foldP frozenP _ (), invQM_emptyN _ _ libP ()⟩,
      cacheBells_empty ()⟩, ringInv_empty⟩

/-- **A `%dire` or a `%full` poke that returns keeps `KPR`.** -/
theorem kpr_poke (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) {cr cr' : Noun} {ov : Ovum}
    {p : Prod TM} (hI : KPR cr) (hov : DireOrFull ov) (hp : pkFr bridge pokeP cr ov = some (p, cr')) :
    KPR cr' := by
  obtain ⟨st0, hd0, hK0, hR0⟩ := hI
  obtain ⟨st, st', hd, hInv, hp1, hd', -⟩ := poke_after hW hWN ⟨st0, hd0, hK0.1⟩ hov hp
  rw [hd0] at hd
  cases hd
  obtain ⟨st2, hd2, hK2⟩ := kp_poke hW hWN hSC ⟨st0, hd0, hK0⟩ hov hp
  rw [hd'] at hd2
  cases hd2
  exact ⟨_, hd', hK2, ringInv_poke (rgn_of_invP hInv) hR0 hp1⟩

/-- **A `%fast` poke that returns keeps `KPR`.** -/
theorem kpr_fast (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) {cr cr' : Noun} {r : Bool}
    {q : Noun} {p : Prod TM} (hI : KPR cr) (hp : pkFr bridge pokeP cr (Ovum.fast r q) = some (p, cr')) :
    KPR cr' := by
  obtain ⟨st0, hd0, hK0, hR0⟩ := hI
  obtain ⟨st2, hd2, hK2⟩ := kp_fast hW hWN hSC ⟨st0, hd0, hK0⟩ hp
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨-, hok'⟩ := invP_fast hW hWN hK0.1 (bridge.dec_ok cr st0 hd0) hp1
  have hd' := bridge.dec_enc cr (Ovum.fast r q) p st0 st' hd0 hok'
  rw [hd'] at hd2
  cases hd2
  exact ⟨_, hd', hK2, ringInv_poke (rgn_of_invP hK0.1) hR0 hp1⟩

/-- **THE LAWS OF THE ONE-WAY `%dire` AT THE PILL, WITH THE RING CLAUSE**: `Top.direG_P` with `KPR` for `KP`. -/
theorem direG_PR (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hSC : SCOwed) :
    DireG (pkFr bridge pokeP) KPR HasCode where
  keep :=
    { dire := fun cr b m p cr' hI hp => kpr_poke hW hWN hSC hI (Or.inl ⟨b, m, rfl⟩) hp
      full := fun cr s f p cr' hI hp => kpr_poke hW hWN hSC hI (Or.inr ⟨s, f, rfl⟩) hp }
  fast := fun cr r q p cr' hI hp => kpr_fast hW hWN hSC hI hp
  answered := fun cr a m hI h => dire_answered hW hWN hI.kp.inv h m
  good := fun cr ov b c new cr' hI hov hp => strG_of_bells (good_of_poke hW hWN hSC hI.kp hov hp).1
  kept := fun cr ov p cr' a hI hov hp h => hasCode_kept hW hWN hI.kp.inv hov hp h

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.ringInv_poke
#print axioms Formalization.SkaModel.Top.kpr_start
#print axioms Formalization.SkaModel.Top.kpr_poke
#print axioms Formalization.SkaModel.Top.kpr_fast
#print axioms Formalization.SkaModel.Top.direG_PR
