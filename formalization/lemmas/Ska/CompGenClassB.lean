import lemmas.Ska.CompGenClass
import lemmas.Ska.RawInvCLSACountSplit
import lemmas.Ska.CompGenInto

/-!
# The general cons taken apart, and the goals of its parts

README Gaps 12.39, item 12.  The cons `[p q]` of two call-free parts under
`%next L th` at a goal of the class (`PremG`): `+split` (state `gS`), `q`
under `%next tel (jmp0 g0.bo)` (state `g2`), `p` under `%next hed nq.th`
(state `g3`), `+copy` of the two results (`ConsGAt`, `consGAt_of_run`,
`ConsGAt.copyOK`).  The fresh registers of `+split` occur at most once in
both halves over all labels (`cb_split_count`, a count without the
definitions of `SCR`), so the halves are apart across labels
(`halvesApart_split`), and each part's goal meets the class's premises
(`premG_tel`, `premG_hed`).

C15: the halves arise in three ways (`ConsWay`): `+split` of the goal, given
(`GivenHalves`), or `+into` of a sure goal (`edit a`: `[10 [a v] q]` at an
entry-free goal, `cb_into`, `consGAt_edit`); the product of the two values
is `ConsWay.K` (the pair, or the edit).  `+into` over forks and bonds is not
here: it is needed only at a goal with entries (phase F).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The second part of a cons, then `+past` of the first** (the cons's code
between the split and the first part, B9): the second part's result is
parked when the first part is hinted, and kept when it is pure
(`runPast_pure`). -/
def runPast (env : CallEnv) (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat) :
    CM Map (NextL S) :=
  runLC env sup q goal region >>= fun n => pastL env.cod n p region

theorem runPast_pure (env : CallEnv) (sup : Option Nomm) {p : Nomm} (hp : p.pure = true) (q : Nomm) :
    (runPast env sup p q : CGoalL S → List Nat → CM Map (NextL S)) = runLC env sup q := by
  funext goal region
  simp only [runPast, pastL_pure _ _ hp, bind_pure]

/-- **`+past` behind a pure nomm changes nothing.** -/
theorem pastL_pure_eq (cod : Bell → Option Bool) {nex nex' : NextL S} {nom : Nomm} (h : nom.pure = true)
    {region : List Nat} {g g' : Gen Map} (hp : pastL cod nex nom region g = some (nex', g')) :
    nex' = nex ∧ g' = g := by
  rw [pastL_pure _ _ h, pure_apply] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  exact ⟨hp.1.symm, hp.2.symm⟩

/-- **The cons under `%next`, taken apart**: the split, `+past` of the
first part's half behind the second part (`nh`: the half unchanged, or parked
behind a new block when the second part is hinted, `pastL_hinted`; B10), the
second part then `+past` of the first (`runPast`), the first part at the
half `nh`, the copy.  (Either part may call: B9, B10.) -/
theorem runLC_consG_apart (env : CallEnv) (sup : Option Nomm) {p q : Nomm}
    {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (h : runLC env sup (Nomm.cons p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (hed tel : Lazy S) (o : Nat) (gS gH g2 g3 : Gen Map) (nh nq np : NextL S),
      splitL ⟨L, th⟩ g0 = some ((hed, tel, o), gS) ∧
      pastL env.cod ⟨hed, jmp0 o⟩ q region gS = some (nh, gH) ∧
      runPast env sup p q (CGoalL.next tel nh.th) region gH = some (nq, g2) ∧
      runLC env sup p (CGoalL.next nh.laz nq.th) region g2 = some (np, g3) ∧
      copyL np nq.laz g3 = some (nex, g1) := by
  have e : (runLC env sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← runLC env sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL env.cod nex2 p region
        let nex1 ← runLC env sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := rfl
  rw [e] at h
  obtain ⟨⟨hed, tel, o⟩, gS, hs, h⟩ := bind_some h
  simp only at h
  obtain ⟨nexh, gb, hph, h⟩ := bind_some h
  obtain ⟨nq, g2, h3, h⟩ := bind_some h
  obtain ⟨nq', g2', hp2, h⟩ := bind_some h
  obtain ⟨np, g3, h4, hcp⟩ := bind_some h
  exact ⟨hed, tel, o, gS, gb, g2', g3, nexh, nq', np, hs, hph,
    by simp only [runPast, bind_apply, h3, Option.bind_some]; exact hp2, h4, hcp⟩

/-- **How the halves of a binary nomm arise**: by `+split` of the goal
(`split`, the cons under `%next`), given (`given`, `GivenHalves`: the pair
`[p q]` of `[5 p q]` and `[2 p q]`, and the cons under `%pick`), or by
`+into` of the goal (`edit a`, C15: `[10 [a v] q]`; track B22: at any goal,
`intoL`; the first half is the edited noun's, the second the new part's). -/
inductive ConsWay
  | split
  | given
  | edit (a : Nat)

/-- The product of the halves' values: the pair, or the edit. -/
def ConsWay.K : ConsWay → Noun → Noun → Option Noun
  | ConsWay.edit a => editK a
  | _ => consK

/-- **A way whose ops write middle registers** (track B22): `+into`. -/
def ConsWay.mid : ConsWay → Bool
  | ConsWay.edit _ => true
  | _ => false

/-- **The walk of the way** (track B22): `+split` of the goal, or `+into` of
it, its halves in the cons's order (`hed` the recipient, `tel` the donor). -/
def WayRun : ConsWay → Lazy S → Jmp → Gen Map → Lazy S → Lazy S → Gen Map → Prop
  | ConsWay.edit a, L, th, g0, hed, tel, gS => intoL ⟨L, th⟩ a g0 = some ((tel, hed, g0.bo), gS)
  | _, L, th, g0, hed, tel, gS => splitL ⟨L, th⟩ g0 = some ((hed, tel, g0.bo), gS)

/-- **The split of the cons's goal**: `+split` from `g0` (its hop block at
`g0.bo`, its per-label spec `SplitOKD`) to `gS`.  Track B22: over the way
(`+into` too, its halves swapped, `SplitOKD.swap`), with `kn`: where the
product fails the first half does not fit (`intoL_isSome`). -/
structure ConsSplitAt (w : ConsWay) (L : Lazy S) (th : Jmp) (g0 : Gen Map) (hed tel : Lazy S) (gS : Gen Map) :
    Prop where
  hs : WayRun w L th g0 hed tel gS
  eo : HoonMap.get (g0.emitted ⟨[], [], Termin.hop th⟩).blocks g0.bo = some ⟨[], [], Termin.hop th⟩
  sp : SplitOKD w.K w.mid (g0.emitted ⟨[], [], Termin.hop th⟩) gS ((g0.bo, L) :: entries L)
    ((g0.bo, hed) :: entries hed) ((g0.bo, tel) :: entries tel)
  boS : gS.bo = g0.bo + 1
  kn : ∀ x y, w.K x y = Option.none → ¬ FitsS hed.sure x

/-- **The walk of a way gives its split** (track B22): `splitL_okD`, or
`intoL_okD` with the halves swapped. -/
theorem consSplitAt_of {w : ConsWay} (hw : w ≠ ConsWay.given) {L : Lazy S} {th : Jmp} {g0 gS : Gen Map}
    {hed tel : Lazy S} (h : WayRun w L th g0 hed tel gS) (hd : g0.drop = false)
    (hb : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩) :
    ConsSplitAt w L th g0 hed tel gS := by
  cases w with
  | given => exact absurd rfl hw
  | split =>
    obtain ⟨-, eo, sp⟩ := splitL_okD h hd hb
    have sp0 := sp
    obtain ⟨_, PP, -⟩ := sp0
    exact ⟨h, eo, sp, PP.bo, fun x y e => by simp [ConsWay.K, consK] at e⟩
  | edit a =>
    obtain ⟨-, eo, sp⟩ := intoL_okD h hd hb
    have sp0 := sp
    obtain ⟨_, PP, -⟩ := sp0
    refine ⟨h, eo, sp.swap (K := intoK a) (fun _ _ => rfl), PP.bo, fun x y e hf => ?_⟩
    have := intoL_isSome h y x hf
    simp only [ConsWay.K, editK] at e
    rw [e] at this; cases this

theorem consSplitAt_sure {u : Sure S} {a : Nat} {th : Jmp} {g0 gS : Gen Map} {hu tu : Sure S}
    (hi : into ⟨u, th⟩ a g0 = some ((tu, hu, g0.bo), gS)) :
    WayRun (ConsWay.edit a) (ofSure u) th g0 (ofSure hu) (ofSure tu) gS := by
  show intoL ⟨ofSure u, th⟩ a g0 = _
  rw [intoL_mk, map_apply, hi]; rfl

/-- **`+into` of a sure goal** (track B22): its walk is `into`'s, sure halves. -/
theorem wayRun_sure {a : Nat} {u : Sure S} {th : Jmp} {g0 gS : Gen Map} {hed tel : Lazy S}
    (h : WayRun (ConsWay.edit a) (ofSure u) th g0 hed tel gS) :
    ∃ hu tu, hed = ofSure hu ∧ tel = ofSure tu ∧ into ⟨u, th⟩ a g0 = some ((tu, hu, g0.bo), gS) := by
  have h1 : intoL ⟨ofSure u, th⟩ a g0 = some ((tel, hed, g0.bo), gS) := h
  rw [intoL_mk, map_apply] at h1
  obtain ⟨⟨⟨tu, hu, o⟩, g'⟩, hi, e2⟩ := Option.map_eq_some_iff.mp h1
  simp only [Prod.mk.injEq] at e2
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e2
  exact ⟨hu, tu, rfl, rfl, hi⟩

/-- **The given halves of a sure goal**: the goal `[this a this a+1]`
(`pairReg a`) with its two registers (the pair `[p q]` of `[5 p q]` and
`[2 p q]`), or the goal that asks nothing with halves that ask nothing (the
cons under `%pick`, whose parts run under `%next` of the bunt into the bomb
block). -/
def GivenHalves (u hu tu : Sure S) : Prop :=
  (∃ a, u = pairReg a ∧ hu = lazyReg a ∧ tu = lazyReg (a + 1)) ∨ (u = Sure.bunt ∧ hu = Sure.bunt ∧ tu = Sure.bunt)

theorem GivenHalves.subH {u hu tu : Sure S} (h : GivenHalves u hu tu) {r : Nat} (hr : NMem hu.ned r) :
    NMem u.ned r := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl hr
  · exact hr

theorem GivenHalves.subT {u hu tu : Sure S} (h : GivenHalves u hu tu) {r : Nat} (hr : NMem tu.ned r) :
    NMem u.ned r := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr hr
  · exact hr

theorem GivenHalves.apart {u hu tu : Sure S} (h : GivenHalves u hu tu) {r : Nat} (h1 : NMem hu.ned r)
    (h2 : NMem tu.ned r) : False := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [lazyReg, NMem] at h1 h2; omega
  · exact h1

theorem GivenHalves.okH {u hu tu : Sure S} (h : GivenHalves u hu tu) : Distinct hu.ned ∧ Clean hu.ned := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨trivial, trivial⟩

theorem GivenHalves.okT {u hu tu : Sure S} (h : GivenHalves u hu tu) : Distinct tu.ned ∧ Clean tu.ned := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨trivial, trivial⟩

theorem GivenHalves.fits {u hu tu : Sure S} (h : GivenHalves u hu tu) (x y : Noun) :
    FitsS u (C x y) ∧ FitsS hu x ∧ FitsS tu y := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨fitsS_pairReg _ x y, fitsS_lazyReg _ x, fitsS_lazyReg _ y⟩
  · exact ⟨fitsS_bunt _, fitsS_bunt _, fitsS_bunt _⟩

theorem GivenHalves.holds {u hu tu : Sure S} (h : GivenHalves u hu tu) {R : Map (Option Noun)} {x y : Noun}
    (hx : HoldsN hu.ned R x) (hy : HoldsN tu.ned R y) : HoldsN u.ned R (C x y) := by
  rcases h with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hx, hy⟩
  · trivial

/-- **How the halves arise**: `+split` or `+into` of the goal (`ConsSplitAt`
over the way, its block at `g0.bo`; for `+into` `tel` the new part's need,
`hed` the edited noun's; track B22: at any goal); given (a sure goal, sure
halves, no block, `gS = g0`).  B12, `pk = true`: the first part's half `hs`
of `+split` or `+into` (at `gP`, entry-free goal) parked by `+past` behind
the hinted second part (`pastL_hinted`): the block `g0.bo + 1 = [hop g0.bo]`,
tagged with the region, and `hed = [bunt ~ [g0.bo+1 hs]]` (`ConsHow.park`;
never for given halves). -/
def ConsHow : Bool → ConsWay → Lazy S → Jmp → List Nat → Gen Map → Lazy S → Lazy S → Gen Map → Prop
  | false, ConsWay.given, L, _, _, g0, hed, tel, gS =>
    gS = g0 ∧ ∃ u hu tu, GivenHalves u hu tu ∧ L = ofSure u ∧ hed = ofSure hu ∧ tel = ofSure tu
  | false, w, L, th, _, g0, hed, tel, gS => ConsSplitAt w L th g0 hed tel gS
  | true, ConsWay.given, _, _, _, _, _, _, _ => False
  | true, w, L, th, region, g0, hed, tel, gS =>
    entries L = [] ∧ ∃ (hs : Sure S) (gP : Gen Map), ConsSplitAt w L th g0 (ofSure hs) tel gP ∧
      hed = mk Sure.bunt [] [(g0.bo + 1, ofSure hs)] ∧
      gS = (gP.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).tagged (g0.bo + 1) region

/-- `ConsHow false` of a way other than given is its split (track B22). -/
theorem consHow_way {w : ConsWay} (hw : w ≠ ConsWay.given) {L : Lazy S} {th : Jmp} {region : List Nat}
    {g0 gS : Gen Map} {hed tel : Lazy S} :
    ConsHow false w L th region g0 hed tel gS ↔ ConsSplitAt w L th g0 hed tel gS := by
  cases w with
  | given => exact absurd rfl hw
  | split => exact Iff.rfl
  | edit a => exact Iff.rfl

/-- **`q`'s jump**: the block `o` of the split or of `+into`, or the goal's
jump when the halves are given; with the first part's half parked (B12,
`pk`), the parking block `o + 1`. -/
def consJq : Bool → ConsWay → Jmp → Nat → Jmp
  | true, _, _, o => jmp0 (o + 1)
  | false, ConsWay.given, th, _ => th
  | false, _, _, o => jmp0 o

/-- `q`'s jump after `+split` or `+into` is their block (track B22). -/
theorem consJq_way {w : ConsWay} (hw : w ≠ ConsWay.given) (th : Jmp) (o : Nat) : consJq false w th o = jmp0 o := by
  cases w <;> first | exact absurd rfl hw | rfl

/-- **The run of the general cons, every state named**: `gS` (after the
split, whose block is `g0.bo`, or `g0` when the halves are given: `ConsHow`),
`g2` (after `q`), `g3` (after `p`), `g1`; the halves `hed`, `tel`; the parts'
results `nq`, `np`.  The parts' runs are parameters (B9): `runLC` of the two
nomms, or (`runPast`) the second part followed by `+past` of the first,
which parks its result when the first part is hinted.  B12, `pk`: the first
part's half parked behind the hinted second part (`ConsHow`, `consJq`): its
one entry is at the parking block `g0.bo + 1`, not a goal label. -/
structure ConsGAt (pk : Bool) (spl : ConsWay) (L : Lazy S) (th : Jmp) (runp runq : CGoalL S → List Nat → CM Map (NextL S))
    (region : List Nat) (g0 g1 : Gen Map) (nex : NextL S) (hed tel : Lazy S) (gS g2 g3 : Gen Map) (nq np : NextL S) :
    Prop where
  how : ConsHow pk spl L th region g0 hed tel gS
  dS : gS.drop = false
  reS : g0.re ≤ gS.re
  condS : gS.cond = g0.cond
  growS : GrowU g0 gS
  luh : Raw.LabUniq hed
  lut : Raw.LabUniq tel
  labH : ∀ e ∈ entries hed, e.1 ∈ (entries L).map Prod.fst ∨ pk = true
  labT : ∀ e ∈ entries tel, e.1 ∈ (entries L).map Prod.fst
  rq : runq (CGoalL.next tel (consJq pk spl th g0.bo)) region gS = some (nq, g2)
  rp : runp (CGoalL.next hed nq.th) region g2 = some (np, g3)
  cp : copyL np nq.laz g3 = some (nex, g1)
  hc : copyLazyL g3.bo np.laz nq.laz (g3.emitted ⟨[], [], Termin.hop np.th⟩) = some (nex.laz, g1)
  eth : nex.th = jmp0 g3.bo

/-- The split of a cons taken apart by `+split` (track B22: or by `+into`). -/
theorem ConsGAt.split {w : ConsWay} (hw : w ≠ ConsWay.given) {L : Lazy S} {th : Jmp}
    {runp runq : CGoalL S → List Nat → CM Map (NextL S)}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map}
    {nq np : NextL S} (C : ConsGAt false w L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np) :
    ConsSplitAt w L th g0 hed tel gS := (consHow_way hw).mp C.how

/-- The entries of a parked sure need. -/
theorem entries_park (u : Sure S) (o : Nat) :
    entries (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) = [(o, ofSure u)] := by
  simp [entries, bondEntries, forkEntries, entries_ofSure]

/-- **The first part's half parked, from the halves before the parking**
(B13): `+split` or `+into` (`ConsHow false`, at `gP`, its block `g0.bo`) of an
entry-free goal, then the parking block `g0.bo + 1 = [hop g0.bo]` tagged with
the region, the second part at `jmp0 (g0.bo + 1)`, the first at `[bunt ~
[g0.bo+1 hs]]`, `+copy`.  What `+past` behind a hinted second part makes of
a cons (`consGAt_of_run`) and of a `%10` (`consGAt_of_ten`). -/
theorem consGAt_park {spl : ConsWay} (hg : spl ≠ ConsWay.given) {L : Lazy S} {th : Jmp}
    {runp runq : CGoalL S → List Nat → CM Map (NextL S)} {region : List Nat} {g0 g1 gP g2 g3 : Gen Map}
    {nex nq np : NextL S} {hs : Sure S} {tel : Lazy S}
    (G : PremG (Map := Map) L th g0) (hL : entries L = [])
    (hP : ConsHow false spl L th region g0 (ofSure hs) tel gP)
    (dP : gP.drop = false) (reP : g0.re ≤ gP.re) (cdP : gP.cond = g0.cond) (GP : GrowU g0 gP)
    (bP : gP.bo = g0.bo + 1) (lut : Raw.LabUniq tel) (labT : ∀ e ∈ entries tel, e.1 ∈ (entries L).map Prod.fst)
    (rq : runq (CGoalL.next tel (jmp0 (g0.bo + 1))) region
      ((gP.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).tagged (g0.bo + 1) region) = some (nq, g2))
    (rp : runp (CGoalL.next (Lazy.mk Sure.bunt [] [(g0.bo + 1, ofSure hs)]) nq.th) region g2 = some (np, g3))
    (hcp : copyL np nq.laz g3 = some (nex, g1)) :
    ConsGAt true spl L th runp runq region g0 g1 nex (Lazy.mk Sure.bunt [] [(g0.bo + 1, ofSure hs)]) tel
      ((gP.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).tagged (g0.bo + 1) region) g2 g3 nq np := by
  obtain ⟨eth, hc⟩ := copyL_apart hcp
  have hj : 1 ≤ g0.bo := G.bo
  have how : ConsHow true spl L th region g0 (Lazy.mk Sure.bunt [] [(g0.bo + 1, ofSure hs)]) tel
      ((gP.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).tagged (g0.bo + 1) region) := by
    cases spl with
    | split => exact ⟨hL, hs, gP, hP, rfl, rfl⟩
    | given => exact absurd rfl hg
    | edit a => exact ⟨hL, hs, gP, hP, rfl, rfl⟩
  refine ⟨how, ?_, ?_, ?_, ?_, ?_, lut, fun e he => Or.inr rfl, labT, rq, rp, hcp, hc, eth⟩
  · simp only [tagged_drop, emitted_drop]; exact dP
  · simp only [tagged_re, emitted_re]; exact reP
  · rw [tagged_cond, emitted_cond]; exact cdP
  · rw [← bP]
    exact GP.trans ((growU_emit (b := ⟨[], [], Termin.hop (jmp0 g0.bo)⟩)
      (jumpsBelow_hop (by simp only [jmp0]; omega) (by simp only [jmp0]; omega)) (GP.up G.up)).trans
      (growU_tagged _ _ _))
  · intro e he
    rw [List.mem_cons, entries_park, List.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [ofSure]

/-- **The halves' labels of a way's walk** (track B22): `Raw.lab_splitL`, or
`Raw.lab_intoL` swapped. -/
theorem WayRun.lab {w : ConsWay} {L : Lazy S} {th : Jmp} {g0 gS : Gen Map} {hed tel : Lazy S}
    (h : WayRun w L th g0 hed tel gS) (hl : Raw.LabUniq L) :
    Raw.LabUniq hed ∧ Raw.LabUniq tel ∧ (∀ e ∈ entries hed, e.1 ∈ (entries L).map Prod.fst) ∧
      ∀ e ∈ entries tel, e.1 ∈ (entries L).map Prod.fst := by
  have hq : ∀ e ∈ entries L, e.1 ∈ (entries L).map Prod.fst := fun e he => List.mem_map_of_mem he
  cases w with
  | edit a =>
    obtain ⟨a1, a2, a3, a4⟩ := Raw.lab_intoL (Q := fun o => o ∈ (entries L).map Prod.fst) (nex := ⟨L, th⟩) h hl hq
    exact ⟨a2, a1, a4, a3⟩
  | split => exact Raw.lab_splitL (Q := fun o => o ∈ (entries L).map Prod.fst) (nex := ⟨L, th⟩) h hl hq
  | given => exact Raw.lab_splitL (Q := fun o => o ∈ (entries L).map Prod.fst) (nex := ⟨L, th⟩) h hl hq

/-- **A binary nomm taken apart over a way** (track B22: the core of
`consGAt_of_run` and `consGAt_of_ten`, at any goal): the walk of the way to
`gS`, `+past` of the first part's half behind the second part `q` (kept, or
parked when `q` is hinted at an entry-free goal), the parts' runs, `+copy`. -/
theorem consGAt_of_way {w : ConsWay} (hw : w ≠ ConsWay.given) (cod : Bell → Option Bool) {q : Nomm}
    {runp runq : CGoalL S → List Nat → CM Map (NextL S)}
    {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 gS gH g2 g3 : Gen Map} {nex nh nq np : NextL S}
    {hed tel : Lazy S}
    (hq : q.pure = true ∨ (hinted cod q = some true ∧ entries L = []))
    (G : PremG (Map := Map) L th g0) (hs : WayRun w L th g0 hed tel gS)
    (hph : pastL cod ⟨hed, jmp0 g0.bo⟩ q region gS = some (nh, gH))
    (h3 : runq (CGoalL.next tel nh.th) region gH = some (nq, g2))
    (h4 : runp (CGoalL.next nh.laz nq.th) region g2 = some (np, g3))
    (hcp : copyL np nq.laz g3 = some (nex, g1)) :
    ∃ (pk : Bool) (hed' : Lazy S) (gS' : Gen Map),
      ConsGAt pk w L th runp runq region g0 g1 nex hed' tel gS' g2 g3 nq np ∧
      (q.pure = true → pk = false) ∧ (hinted cod q = some true → pk = false → ∀ x, FitsS hed'.sure x) := by
  have CS : ConsSplitAt w L th g0 hed tel gS := consSplitAt_of hw hs G.drop (fun e he => by
    obtain ⟨_, hlt, B, th', hb'⟩ := G.goal.lab e he
    exact ⟨hlt, B, _, hb'⟩)
  obtain ⟨eth, hc⟩ := copyL_apart hcp
  obtain ⟨luh, lut, qh, qt⟩ := hs.lab G.lu
  have dE : (g0.emitted ⟨[], [], Termin.hop th⟩).drop = false := G.drop
  have WS0 := CS.sp
  obtain ⟨PS, PPS, -, -⟩ := WS0
  have GE : GrowU g0 (g0.emitted ⟨[], [], Termin.hop th⟩) :=
    growU_emit (jumpsBelow_hop G.goal.jmp.1 G.goal.jmp.2) G.up
  have dS : gS.drop = false := PPS.drop.trans dE
  have reS : g0.re ≤ gS.re := by have := PPS.re; simp only [emitted_re] at *; omega
  have cdS : gS.cond = g0.cond := by rw [PPS.cond]; rfl
  have GS : GrowU g0 gS := GE.trans PPS.growU
  have bS : gS.bo = g0.bo + 1 := CS.boS
  have hj : jmp0 g0.bo = consJq false w th g0.bo := (consJq_way hw th g0.bo).symm
  rcases hq with hqp | ⟨hh, hL⟩
  · obtain ⟨e1, e2⟩ := pastL_pure_eq cod hqp hph
    subst e1; rw [e2] at h3
    refine ⟨false, hed, gS, ⟨(consHow_way hw).mpr CS, dS, reS, cdS, GS, luh, lut, fun e he => Or.inl (qh e he), qt,
      by rw [← hj]; exact h3, h4, hcp, hc, eth⟩, fun _ => rfl, fun hh' => ?_⟩
    simp [hinted_pure cod q hqp] at hh'
  · rcases pastL_hinted hh hph with ⟨e1, e2, hn, hsm, hf⟩ | ⟨rfl, rfl⟩
    · subst e1; rw [e2] at h3
      refine ⟨false, hed, gS, ⟨(consHow_way hw).mpr CS, dS, reS, cdS, GS, luh, lut, fun e he => Or.inl (qh e he), qt,
          by rw [← hj]; exact h3, h4, hcp, hc, eth⟩, fun hqp => ?_, fun _ _ x => ?_⟩
      · simp [hinted_pure cod q hqp] at hh
      · exact ⟨by rw [hn]; trivial, looks_small hsm x⟩
    · have eH : entries hed = [] := by
        cases e : entries hed with
        | nil => rfl
        | cons x xs =>
          have := qh x (by rw [e]; exact List.mem_cons_self ..)
          rw [hL] at this; cases this
      obtain ⟨hs0, rfl⟩ : ∃ hs0, hed = ofSure hs0 := ⟨_, eq_ofSure_of_entries eH⟩
      rw [bS] at h3 h4
      refine ⟨true, _, _, consGAt_park hw G hL ((consHow_way hw).mpr CS) dS reS cdS GS bS lut qt h3 h4 hcp,
        fun hqp => ?_, fun _ h => absurd h (by decide)⟩
      simp [hinted_pure cod q hqp] at hh

theorem consGAt_of_run (env : CallEnv) (sup : Option Nomm) {p q : Nomm}
    {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hq : q.pure = true ∨ (hinted env.cod q = some true ∧ entries L = []))
    (G : PremG (Map := Map) L th g0)
    (h : runLC env sup (Nomm.cons p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (pk : Bool) (hed tel : Lazy S) (gS g2 g3 : Gen Map) (nq np : NextL S),
      ConsGAt pk ConsWay.split L th (runLC env sup p) (runPast env sup p q) region g0 g1 nex hed tel gS g2 g3 nq np ∧
      (q.pure = true → pk = false) ∧ (hinted env.cod q = some true → pk = false → ∀ x, FitsS hed.sure x) := by
  obtain ⟨hed, tel, o, gS, gH, g2, g3, nh, nq, np, hs, hph, h3, h4, hcp⟩ := runLC_consG_apart env sup h
  obtain ⟨rfl, -, -⟩ := splitL_okD hs G.drop (fun e he => by
    obtain ⟨_, hlt, B, th', hb'⟩ := G.goal.lab e he
    exact ⟨hlt, B, _, hb'⟩)
  obtain ⟨pk, hed', gS', CA, h1, h2⟩ := consGAt_of_way (w := ConsWay.split) ConsWay.noConfusion env.cod hq G hs hph h3 h4 hcp
  exact ⟨pk, hed', tel, gS', g2, g3, nq, np, CA, h1, h2⟩

/-- **The pair of `[5 p q]` (and `[2 p q]`) as a cons with given halves**:
`q` under `%next (lazy-from-reg a+1) th`, `p` under `%next (lazy-from-reg a)
nq.th`, `+copy`, from a state whose goal `[this a this a+1]` has no block. -/
theorem consGAt_given {runp runq : CGoalL S → List Nat → CM Map (NextL S)} {region : List Nat} {u hu tu : Sure S}
    (gh : GivenHalves u hu tu)
    {th : Jmp} {g0 g1 g2 g3 : Gen Map} {nex nq np : NextL S} (d0 : g0.drop = false)
    (h3 : runq (CGoalL.next (ofSure tu) th) region g0 = some (nq, g2))
    (h4 : runp (CGoalL.next (ofSure hu) nq.th) region g2 = some (np, g3))
    (hcp : copyL np nq.laz g3 = some (nex, g1)) :
    ConsGAt false ConsWay.given (ofSure u) th runp runq region g0 g1 nex (ofSure hu) (ofSure tu) g0 g2 g3 nq np := by
  obtain ⟨eth, hc⟩ := copyL_apart hcp
  have e0 : ∀ r : Sure S, entries (ofSure r) = [] := fun r => entries_ofSure _
  exact ⟨⟨rfl, u, hu, tu, gh, rfl, rfl, rfl⟩, d0, Nat.le_refl _, rfl, GrowU.refl g0, Raw.labUniq_ofSure _,
    Raw.labUniq_ofSure _, fun e he => (by rw [e0] at he; cases he), fun e he => (by rw [e0] at he; cases he),
    h3, h4, hcp, hc, eth⟩

/-- **The copy's per-label spec** (track D's `copyLazyL_okL`), once the
copy's start has `drop` off and both results are `LabUniq`. -/
theorem ConsGAt.copyOK {pk : Bool} {spl : ConsWay} {L : Lazy S} {th : Jmp} {runp runq : CGoalL S → List Nat → CM Map (NextL S)}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map}
    {nq np : NextL S} (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (d3 : g3.drop = false) (lup : Raw.LabUniq np.laz) (luq : Raw.LabUniq nq.laz) :
    CopyOKL (g3.emitted ⟨[], [], Termin.hop np.th⟩) g1 ((g3.bo, np.laz) :: entries np.laz)
      ((g3.bo, nq.laz) :: entries nq.laz) ((g3.bo, nex.laz) :: entries nex.laz) :=
  copyLazyL_okL g3.bo np.laz nq.laz _ g1 nex.laz C.hc d3 lup luq

/-! ## The fresh registers of `+split`, counted -/

/-- **A count of registers without the definitions**: each register occurs
in the output at most as often as in the input, plus once when fresh. -/
def CntR {α : Type} (ri : List Nat) (m : CM Map α) (ro : α → List Nat) : Prop :=
  ∀ g x g', m g = some (x, g') → g.re ≤ g'.re ∧ ∀ y, (ro x).count y ≤ ri.count y + Raw.fr g.re g'.re y

theorem cb_bind {α β : Type} {ri : List Nat} {r1 : α → List Nat} {ro : β → List Nat} {m : CM Map α}
    {f : α → CM Map β} (hm : CntR (Map := Map) ri m r1) (hf : ∀ a, CntR (Map := Map) (r1 a) (f a) ro) :
    CntR (Map := Map) ri (m >>= f) ro := by
  intro g x g' h
  obtain ⟨a, g1, h1, h2⟩ := bind_some h
  obtain ⟨l1, c1⟩ := hm g a g1 h1
  obtain ⟨l2, c2⟩ := hf a g1 x g' h2
  refine ⟨Nat.le_trans l1 l2, fun y => ?_⟩
  have := c1 y; have := c2 y; have := Raw.fr_add l1 l2 y
  omega

theorem cb_pure {α : Type} {ri : List Nat} {ro : α → List Nat} {a : α} (h : ∀ y, (ro a).count y ≤ ri.count y) :
    CntR (Map := Map) ri (pure a : CM Map α) ro := by
  intro g x g' e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨Nat.le_refl _, fun y => by have := h y; omega⟩

theorem cb_re (ri : List Nat) : CntR (Map := Map) ri (re : CM Map Nat) (fun r => ri ++ [r]) := by
  intro g x g' e
  rw [re_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨Nat.le_succ _, fun y => ?_⟩
  simp only [List.count_append, List.count_singleton, Raw.fr]
  by_cases e : g.re = y
  · subst e; simp
  · have : ¬ (g.re ≤ y ∧ y < g.re + 1) := fun h => e (by omega)
    simp [e, this]

theorem cb_ite {α : Type} {ri : List Nat} {ro : α → List Nat} (c : Prop) [Decidable c] {a b : CM Map α}
    (ha : CntR (Map := Map) ri a ro) (hb : CntR (Map := Map) ri b ro) : CntR (Map := Map) ri (if c then a else b) ro := by
  split
  · exact ha
  · exact hb

theorem cb_addOps (o : Nat) (A : List Pole) (ri : List Nat) :
    CntR (Map := Map) ri (addOps o A) (fun _ => ri) := by
  intro g x g' e
  unfold addOps at e
  split at e
  · injection e with e
    injection e with _ e
    subst e
    exact ⟨Nat.le_refl _, fun y => Nat.le_add_right _ _⟩
  · obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e
    injection e with _ e
    subst e
    exact ⟨Nat.le_refl _, fun y => Nat.le_add_right _ _⟩

theorem cb_emit (b : Blob) (ri : List Nat) : CntR (Map := Map) ri (emit b) (fun _ => ri) := by
  intro g x g' e
  rw [emit_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨Nat.le_refl _, fun y => Nat.le_add_right _ _⟩

/-- A count with a frame list `X` on both sides. -/
theorem cb_fr {α : Type} {ri : List Nat} {m : CM Map α} {ro : α → List Nat} (h : CntR (Map := Map) ri m ro)
    (X : List Nat) {ri' : List Nat} {ro' : α → List Nat} (hi : ∀ y, ri.count y + X.count y ≤ ri'.count y)
    (ho : ∀ x y, (ro' x).count y ≤ (ro x).count y + X.count y) : CntR (Map := Map) ri' m ro' := by
  intro g x g' e
  obtain ⟨l1, c1⟩ := h g x g' e
  exact ⟨l1, fun y => by have := c1 y; have := hi y; have := ho x y; omega⟩

theorem cb_must (ned : Need) : CntR (Map := Map) (flattenNeed ned) (must ned) (fun x => flattenNeed x.2) := by
  cases ned with
  | both r h t => exact cb_pure fun _ => Nat.le_refl _
  | this r => exact cb_pure fun _ => Nat.le_refl _
  | pair p q =>
    simp only [must]
    refine cb_bind (cb_re _) fun r => cb_pure fun y => ?_
    have e : flattenNeed (Need.both r p q) = r :: (flattenNeed (Need.pair p q)) := rfl
    rw [e]
    exact Nat.le_of_eq ((List.perm_append_singleton r _).count_eq y).symm
  | none =>
    simp only [must]
    refine cb_bind (cb_re _) fun r => cb_pure fun y => ?_
    simp [flattenNeed]

theorem cb_need (ned : Need) (o : Nat) :
    CntR (Map := Map) (flattenNeed ned) (splitNeed ned o) (fun x => flattenNeed x.1 ++ flattenNeed x.2) := by
  cases ned with
  | pair p q => exact cb_pure fun _ => Nat.le_refl _
  | none => exact cb_pure fun _ => by simp [flattenNeed]
  | this r =>
    simp only [splitNeed]
    refine cb_bind (cb_re _) fun h => cb_bind (cb_re _) fun t => ?_
    refine cb_bind (cb_addOps o _ _) fun _ => cb_pure fun y => ?_
    simp only [flattenNeed, List.singleton_append, List.cons_append, List.nil_append]
    exact (List.sublist_cons_self r [h, t]).count_le y
  | both r h t =>
    have e : flattenNeed (Need.both r h t) = [r] ++ (flattenNeed h ++ flattenNeed t) := rfl
    simp only [splitNeed]
    rw [e]
    refine cb_bind (cb_fr (cb_must h) ([r] ++ flattenNeed t)
      (ro' := fun x => [r] ++ (flattenNeed x.2 ++ flattenNeed t))
      (fun y => by simp only [List.count_append]; omega) (fun x y => by simp only [List.count_append]; omega))
      fun hed => ?_
    refine cb_bind (cb_fr (cb_must t) ([r] ++ flattenNeed hed.2)
      (ro' := fun x => [r] ++ (flattenNeed hed.2 ++ flattenNeed x.2))
      (fun y => by simp only [List.count_append]; omega) (fun x y => by simp only [List.count_append]; omega))
      fun tel => ?_
    refine cb_bind (cb_addOps o _ _) fun _ => cb_pure fun y => ?_
    simp only [List.count_append]; omega

theorem cb_sure (sur : Sure S) (o : Nat) :
    CntR (Map := Map) (flattenNeed sur.ned) (splitSure sur o) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned) := by
  intro g x g' e
  unfold splitSure at e
  obtain ⟨⟨lh, lt⟩, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  exact cb_need sur.ned o g _ g1 e1

/-- The count of a need built by `+into-need`'s `roll` (track B22). -/
theorem cb_consNeed (a b : Need) (y : Nat) :
    (flattenNeed (consNeed a b)).count y = (flattenNeed a).count y + (flattenNeed b).count y := by
  unfold consNeed
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; simp [flattenNeed]
  · simp [flattenNeed, List.count_append]

theorem cb_side (h : Bool) (a b : Need) (y : Nat) :
    (flattenNeed (side h a b)).count y = (flattenNeed a).count y + (flattenNeed b).count y := by
  unfold side
  split <;> rw [cb_consNeed] <;> omega

/-- **The count of `+into-need`'s recursion** (track B22): over the donor and
the recipient, a register occurs at most as often as in the need, plus once
when fresh. -/
theorem cb_intoRec : ∀ (axe : Nat) (ned : Need),
    CntR (Map := Map) (flattenNeed ned) (intoRec axe ned) (fun x => flattenNeed x.1 ++ flattenNeed x.2.1) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
  intro ned
  rw [intoRec]
  by_cases h1 : axe ≤ 1
  · rw [dif_pos h1]; exact cb_pure fun y => by simp [flattenNeed]
  rw [dif_neg h1]
  have hm : mas axe < axe := mas_lt axe (by omega)
  cases ned with
  | none =>
    refine cb_bind (ih _ hm Need.none) fun x => cb_pure fun y => ?_
    simp only [List.count_append, cb_side, flattenNeed]
    simp
  | this r =>
    refine cb_bind (cb_re _) fun l => cb_bind (cb_re _) fun r' => ?_
    refine cb_bind (cb_fr (ih _ hm (Need.this (if decide (cap axe = 2) then l else r')))
      (flattenNeed (Need.this (if decide (cap axe = 2) then r' else l)))
      (ri' := flattenNeed (Need.this r) ++ [l] ++ [r'])
      (ro' := fun x => flattenNeed x.1 ++ flattenNeed x.2.1 ++
        flattenNeed (Need.this (if decide (cap axe = 2) then r' else l)))
      (fun y => ?_) (fun x y => by simp only [List.count_append]; omega)) fun x => cb_pure fun y => ?_
    · simp only [flattenNeed, List.count_append, List.count_singleton]
      split <;> omega
    · simp only [List.count_append, cb_side]; omega
  | pair p q =>
    refine cb_bind (cb_fr (ih _ hm (if decide (cap axe = 2) then p else q))
      (flattenNeed (if decide (cap axe = 2) then q else p))
      (ri' := flattenNeed (Need.pair p q))
      (ro' := fun x => flattenNeed x.1 ++ flattenNeed x.2.1 ++ flattenNeed (if decide (cap axe = 2) then q else p))
      (fun y => ?_) (fun x y => by simp only [List.count_append]; omega)) fun x => cb_pure fun y => ?_
    · simp only [flattenNeed, List.count_append]
      split <;> omega
    · simp only [List.count_append, cb_side]; omega
  | both r hh t =>
    refine cb_bind (cb_fr (cb_must hh) (r :: flattenNeed t) (ri' := flattenNeed (Need.both r hh t))
      (ro' := fun l => flattenNeed l.2 ++ (r :: flattenNeed t))
      (fun y => by simp only [flattenNeed, List.count_append, List.count_cons]; omega)
      (fun x y => by simp only [List.count_append]; omega)) fun l => ?_
    refine cb_bind (cb_fr (cb_must t) (flattenNeed l.2 ++ [r]) (ri' := flattenNeed l.2 ++ (r :: flattenNeed t))
      (ro' := fun r' => flattenNeed r'.2 ++ (flattenNeed l.2 ++ [r]))
      (fun y => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)
      (fun x y => by simp only [List.count_append]; omega)) fun r' => ?_
    refine cb_bind (cb_fr (ih _ hm (if decide (cap axe = 2) then l.2 else r'.2))
      (flattenNeed (if decide (cap axe = 2) then r'.2 else l.2))
      (ri' := flattenNeed r'.2 ++ (flattenNeed l.2 ++ [r]))
      (ro' := fun x => flattenNeed x.1 ++ flattenNeed x.2.1 ++ flattenNeed (if decide (cap axe = 2) then r'.2 else l.2))
      (fun y => ?_) (fun x y => by simp only [List.count_append]; omega)) fun x => cb_pure fun y => ?_
    · simp only [List.count_append, List.count_singleton]
      split <;> omega
    · simp only [List.count_append, cb_side]; omega

/-- **The count of `+into-sure`** (track B22). -/
theorem cb_intoSure (axe : Nat) (sur : Sure S) (o : Nat) :
    CntR (Map := Map) (flattenNeed sur.ned) (intoSure axe sur o) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned) := by
  intro g x g' e
  simp only [intoSure] at e
  obtain ⟨⟨ld, lr⟩, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨⟨nd, nr⟩, g1⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only [intoNeed] at e1
  by_cases a0 : axe = 0
  · simp [a0] at e1
  rw [if_neg a0] at e1
  by_cases a1 : axe = 1
  · rw [if_pos a1] at e1
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1
    exact ⟨Nat.le_refl _, fun y => by simp [flattenNeed]⟩
  rw [if_neg a1] at e1
  obtain ⟨d, r, ops, g2, e3, e4, ex⟩ := intoLoop_rec _ _ _ _ _ _ _ e1
  simp only [List.foldl_nil, Prod.mk.injEq] at ex
  obtain ⟨rfl, rfl⟩ := ex
  obtain ⟨l1, c1⟩ := cb_intoRec axe sur.ned g _ g2 e3
  obtain ⟨l2, c2⟩ := cb_addOps o (ops ++ []) (flattenNeed nd ++ flattenNeed nr) g2 () g1 e4
  refine ⟨Nat.le_trans l1 l2, fun y => ?_⟩
  have := c1 y; have := c2 y; have := Raw.fr_add l1 l2 y
  dsimp only at *
  omega

mutual
/-- **The count of `split-loop`** (`Raw.scspLoop` without the definitions; track B22: of any walk
whose step counts, `walkLoop`). -/
theorem cbLoop (sp : Sure S → Nat → CM Map (Sure S × Sure S))
    (hS : ∀ s o, CntR (Map := Map) (flattenNeed s.ned) (sp s o) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned)) :
    ∀ (l : Lazy S) (o : Nat),
    CntR (Map := Map) (Raw.sarR l) (walkLoop sp l o) (fun x => Raw.sarR x.1 ++ Raw.sarR x.2)
  | mk s f b, o => by
    rw [walkLoop, Raw.scsp_sarR_mk]
    refine cb_bind (cb_fr (hS s o) (Raw.regsL (bondEntries b) ++ Raw.regsL (forkEntries f))
      (ro' := fun p => flattenNeed p.1.ned ++ flattenNeed p.2.ned ++
        (Raw.regsL (bondEntries b) ++ Raw.regsL (forkEntries f)))
      (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
      fun p => ?_
    obtain ⟨sh, st⟩ := p
    refine cb_ite _ (cb_pure fun z => ?_) ?_
    · simp only [Raw.sarR_ofSure, List.count_append]; omega
    · refine cb_bind (cb_fr (cbForks sp hS f) (flattenNeed sh.ned ++ flattenNeed st.ned ++ Raw.regsL (bondEntries b))
        (ro' := fun p => flattenNeed sh.ned ++ flattenNeed st.ned ++ Raw.regsL (bondEntries b) ++
          (Raw.regsL (forkEntries p.1) ++ Raw.regsL (forkEntries p.2)))
        (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
        fun p => ?_
      obtain ⟨fh, ft⟩ := p
      refine cb_bind (cb_fr (cbBonds sp hS b)
        (flattenNeed sh.ned ++ flattenNeed st.ned ++ (Raw.regsL (forkEntries fh) ++ Raw.regsL (forkEntries ft)))
        (ro' := fun p => flattenNeed sh.ned ++ flattenNeed st.ned ++
          (Raw.regsL (bondEntries p.1) ++ Raw.regsL (bondEntries p.2)) ++
          (Raw.regsL (forkEntries fh) ++ Raw.regsL (forkEntries ft)))
        (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
        fun p => ?_
      obtain ⟨bh, bt⟩ := p
      refine cb_pure fun z => ?_
      have h1 := Raw.scsp_prune sh fh bh z
      have h2 := Raw.scsp_prune st ft bt z
      simp only [List.count_append] at h1 h2 ⊢
      omega

theorem cbForks (sp : Sure S → Nat → CM Map (Sure S × Sure S))
    (hS : ∀ s o, CntR (Map := Map) (flattenNeed s.ned) (sp s o) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned)) :
    ∀ (f : List (ForkE S)),
    CntR (Map := Map) (Raw.regsL (forkEntries f)) (walkLoopForks sp f)
      (fun x => Raw.regsL (forkEntries x.1) ++ Raw.regsL (forkEntries x.2))
  | [] => by
    rw [walkLoopForks]
    exact cb_pure fun z => by simp [forkEntries, Raw.regsL_nil]
  | ((oy, y), (on, n)) :: rest => by
    rw [walkLoopForks, Raw.scsp_fe_cons]
    refine cb_bind (cb_fr (cbLoop sp hS y oy) (Raw.sarR n ++ Raw.regsL (forkEntries rest))
      (ro' := fun p => Raw.sarR p.1 ++ Raw.sarR p.2 ++ (Raw.sarR n ++ Raw.regsL (forkEntries rest)))
      (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
      fun p => ?_
    obtain ⟨yh, yt⟩ := p
    refine cb_bind (cb_fr (cbLoop sp hS n on) (Raw.sarR yh ++ Raw.sarR yt ++ Raw.regsL (forkEntries rest))
      (ro' := fun p => Raw.sarR yh ++ Raw.sarR yt ++ (Raw.sarR p.1 ++ Raw.sarR p.2) ++ Raw.regsL (forkEntries rest))
      (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
      fun p => ?_
    obtain ⟨nh, nt⟩ := p
    refine cb_bind (cb_fr (cbForks sp hS rest) (Raw.sarR yh ++ Raw.sarR yt ++ (Raw.sarR nh ++ Raw.sarR nt))
      (ro' := fun p => Raw.sarR yh ++ Raw.sarR yt ++ (Raw.sarR nh ++ Raw.sarR nt) ++
        (Raw.regsL (forkEntries p.1) ++ Raw.regsL (forkEntries p.2)))
      (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
      fun p => ?_
    obtain ⟨rh, rt⟩ := p
    refine cb_pure fun z => ?_
    rw [Raw.scsp_fe_cons, Raw.scsp_fe_cons]
    simp only [List.count_append]
    omega

theorem cbBonds (sp : Sure S → Nat → CM Map (Sure S × Sure S))
    (hS : ∀ s o, CntR (Map := Map) (flattenNeed s.ned) (sp s o) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned)) :
    ∀ (b : List (Nat × Lazy S)),
    CntR (Map := Map) (Raw.regsL (bondEntries b)) (walkLoopBonds sp b)
      (fun x => Raw.regsL (bondEntries x.1) ++ Raw.regsL (bondEntries x.2))
  | [] => by
    rw [walkLoopBonds]
    exact cb_pure fun z => by simp [bondEntries, Raw.regsL_nil]
  | (o, l) :: rest => by
    rw [walkLoopBonds, Raw.scsp_be_cons]
    refine cb_bind (cb_fr (cbLoop sp hS l o) (Raw.regsL (bondEntries rest))
      (ro' := fun p => Raw.sarR p.1 ++ Raw.sarR p.2 ++ Raw.regsL (bondEntries rest))
      (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
      fun p => ?_
    obtain ⟨lh, lt⟩ := p
    refine cb_bind (cb_fr (cbBonds sp hS rest) (Raw.sarR lh ++ Raw.sarR lt)
      (ro' := fun p => Raw.sarR lh ++ Raw.sarR lt ++ (Raw.regsL (bondEntries p.1) ++ Raw.regsL (bondEntries p.2)))
      (fun z => by simp only [List.count_append]; omega) (fun x z => by simp only [List.count_append]; omega))
      fun p => ?_
    obtain ⟨rh, rt⟩ := p
    refine cb_pure fun z => ?_
    rw [Raw.scsp_be_cons, Raw.scsp_be_cons]
    simp only [List.count_append]
    omega
end

/-- **The count of `+split`**: over both halves, a register occurs at most
as often as in the goal's tree, plus once when fresh.  Track B22: of `+into`
too (`WayRun`, the halves in either order). -/
theorem cb_split_count {w : ConsWay} {L : Lazy S} {th : Jmp} {g g' : Gen Map} {hed tel : Lazy S}
    (h : WayRun w L th g hed tel g') (y : Nat) :
    (Raw.sarR hed ++ Raw.sarR tel).count y ≤ (Raw.sarR L).count y + Raw.fr g.re g'.re y := by
  have CS : CntR (Map := Map) (Raw.sarR L) (splitL ⟨L, th⟩) (fun x => Raw.sarR x.1 ++ Raw.sarR x.2.1) := by
    unfold splitL
    refine cb_bind (cb_emit _ _) fun o => cb_bind (r1 := fun x => Raw.sarR x.1 ++ Raw.sarR x.2) ?_ fun p => ?_
    · rw [splitLoop_walk]; exact cbLoop _ cb_sure L o
    · obtain ⟨h, t⟩ := p
      exact cb_pure fun z => Nat.le_refl _
  cases w with
  | edit a =>
    have CI : CntR (Map := Map) (Raw.sarR L) (intoL ⟨L, th⟩ a) (fun x => Raw.sarR x.1 ++ Raw.sarR x.2.1) := by
      unfold intoL
      refine cb_bind (cb_emit _ _) fun o => cb_bind (r1 := fun x => Raw.sarR x.1 ++ Raw.sarR x.2) ?_ fun p => ?_
      · rw [intoLoopL_walk]; exact cbLoop _ (cb_intoSure a) L o
      · obtain ⟨h, t⟩ := p
        exact cb_pure fun z => Nat.le_refl _
    have := (CI g _ g' h).2 y
    simp only [List.count_append] at this ⊢
    omega
  | split => exact (CS g _ g' h).2 y
  | given => exact (CS g _ g' h).2 y

/-! ## The halves per label -/

theorem cb_mem_atL_self (o : Nat) (l : Lazy S) (es : List (Nat × Lazy S)) : l.sure ∈ atL ((o, l) :: es) o := by
  simp [atL]

theorem cb_mem_atL_of {e : Nat × Lazy S} {es : List (Nat × Lazy S)} (he : e ∈ es) (x : Nat × Lazy S) :
    e.2.sure ∈ atL (x :: es) e.1 := by
  unfold atL
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ he, by simp⟩, rfl⟩

theorem cb_mem_atL_ent {e : Nat × Lazy S} {es : List (Nat × Lazy S)} (he : e ∈ es) : e.2.sure ∈ atL es e.1 := by
  unfold atL
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩

theorem cb_atL_sub (x : Nat × Lazy S) (es : List (Nat × Lazy S)) (k : Nat) : (atL es k).Sublist (atL (x :: es) k) :=
  ((List.sublist_cons_self x es).filter _).map _

/-- A half's need at a label comes from one piece of the split there. -/
theorem cb_pieceH {K : Noun → Noun → Option Noun} {mid : Bool} {g g' : Gen Map} {es hs ts : List (Nat × Lazy S)} (W : SplitOKD K mid g g' es hs ts) {k : Nat}
    {H : Sure S} (hH : H ∈ atL hs k) :
    ∃ p : SplitE S, p.1 ∈ atL es k ∧ SplitP (Map := Map) K mid g.re g'.re p ∧ (p.2.1 = H ∨ p.2.2.1 = H) := by
  obtain ⟨P, PP, O, A⟩ := W
  obtain ⟨ps, eP, pE, dH, dT, sP, aP⟩ := A k
  obtain ⟨kk, hp, -⟩ := dH
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_append_left _ hH))
  exact ⟨p, pE.mem_iff.mp (List.mem_map_of_mem hp'), sP p hp', Or.inl rfl⟩

theorem cb_pieceT {K : Noun → Noun → Option Noun} {mid : Bool} {g g' : Gen Map} {es hs ts : List (Nat × Lazy S)} (W : SplitOKD K mid g g' es hs ts) {k : Nat}
    {H : Sure S} (hH : H ∈ atL ts k) :
    ∃ p : SplitE S, p.1 ∈ atL es k ∧ SplitP (Map := Map) K mid g.re g'.re p ∧ (p.2.1 = H ∨ p.2.2.1 = H) := by
  obtain ⟨P, PP, O, A⟩ := W
  obtain ⟨ps, eP, pE, dH, dT, sP, aP⟩ := A k
  obtain ⟨kk, hp, -⟩ := dT
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_append_left _ hH))
  exact ⟨p, pE.mem_iff.mp (List.mem_map_of_mem hp'), sP p hp', Or.inr rfl⟩

/-- **A half's registers at a label** (track B22): the goal's there, or fresh
(`SplitP.mh`, `SplitP.mt` of the piece). -/
theorem SplitOKD.regH {K : Noun → Noun → Option Noun} {mid : Bool} {g g' : Gen Map} {es hs ts : List (Nat × Lazy S)}
    (W : SplitOKD K mid g g' es hs ts) (k : Nat) :
    ∀ H ∈ atL hs k, ∀ r, NMem H.ned r → (∃ L' ∈ atL es k, NMem L'.ned r) ∨ (g.re ≤ r ∧ r < g'.re) := by
  intro H hH r hr
  obtain ⟨p, hp1, sp, e⟩ := cb_pieceH W hH
  rcases e with rfl | rfl
  · exact (sp.mh r hr).imp (fun h => ⟨p.1, hp1, h⟩) id
  · exact (sp.mt r hr).imp (fun h => ⟨p.1, hp1, h⟩) id

theorem SplitOKD.regT {K : Noun → Noun → Option Noun} {mid : Bool} {g g' : Gen Map} {es hs ts : List (Nat × Lazy S)}
    (W : SplitOKD K mid g g' es hs ts) (k : Nat) :
    ∀ T ∈ atL ts k, ∀ r, NMem T.ned r → (∃ L' ∈ atL es k, NMem L'.ned r) ∨ (g.re ≤ r ∧ r < g'.re) := by
  intro T hT r hr
  obtain ⟨p, hp1, sp, e⟩ := cb_pieceT W hT
  rcases e with rfl | rfl
  · exact (sp.mh r hr).imp (fun h => ⟨p.1, hp1, h⟩) id
  · exact (sp.mt r hr).imp (fun h => ⟨p.1, hp1, h⟩) id

theorem cb_atL_root {o : Nat} {L : Lazy S} (hl : ∀ e ∈ entries L, e.1 < o) {F : Sure S}
    (h : F ∈ atL ((o, L) :: entries L) o) : F = L.sure := by
  obtain ⟨e, he, e1, e2⟩ := mem_atL h
  rcases List.mem_cons.mp he with rfl | he
  · exact e2.symm
  · have := hl e he; omega

theorem cb_atL_ent {o : Nat} {L : Lazy S} {k : Nat} (hk : k < o) {F : Sure S}
    (h : F ∈ atL ((o, L) :: entries L) k) : ∃ e0 ∈ entries L, e0.1 = k ∧ e0.2.sure = F := by
  obtain ⟨e, he, e1, e2⟩ := mem_atL h
  rcases List.mem_cons.mp he with rfl | he
  · simp only at e1; omega
  · exact ⟨e, he, e1, e2⟩

/-- **What a half of the split is, per label**: distinct clean needs whose
registers are the goal's at the same place, or fresh. -/
structure HalfOK (L : Lazy S) (lo hi : Nat) (h : Lazy S) : Prop where
  sd : Distinct h.sure.ned
  sr : ∀ r, NMem h.sure.ned r → NMem L.sure.ned r ∨ (lo ≤ r ∧ r < hi)
  sc : Clean h.sure.ned
  ed : ∀ e ∈ entries h, Distinct e.2.sure.ned
  er : ∀ e ∈ entries h, ∀ r, NMem e.2.sure.ned r →
    (∃ e0 ∈ entries L, e0.1 = e.1 ∧ NMem e0.2.sure.ned r) ∨
      (NMem L.sure.ned r ∧ e.1 ∉ (entries L).map Prod.fst) ∨ (lo ≤ r ∧ r < hi)
  ec : ∀ e ∈ entries h, Clean e.2.sure.ned

/-- A register of a half below the split's start is a register of the goal. -/
theorem HalfOK.goalReg {L h : Lazy S} {lo hi : Nat} (H : HalfOK L lo hi h) (x : Nat) (hx : x < lo)
    (hm : GoalReg h x) : GoalReg L x := by
  rcases hm with hm | ⟨e, he, hm⟩
  · exact (H.sr x hm).elim Or.inl (fun h => by omega)
  · rcases H.er e he x hm with ⟨e0, he0, -, h⟩ | h | h
    · exact Or.inr ⟨e0, he0, h⟩
    · exact Or.inl h.1
    · omega

theorem cb_halfOK {L h : Lazy S} {th : Jmp} {g0 : Gen Map} {hi : Nat} (G : PremG (Map := Map) L th g0)
    (hl : ∀ e ∈ entries h, e.1 ∈ (entries L).map Prod.fst)
    (pc : ∀ k (H : Sure S), H ∈ atL ((g0.bo, h) :: entries h) k → ∃ p : SplitE S,
      p.1 ∈ atL ((g0.bo, L) :: entries L) k ∧ SplitP (Map := Map) K mid g0.re hi p ∧ (p.2.1 = H ∨ p.2.2.1 = H)) :
    HalfOK L g0.re hi h := by
  have hlab : ∀ e ∈ entries L, e.1 < g0.bo := fun e he => (G.goal.lab e he).2.1
  have hlab' : ∀ e ∈ entries h, e.1 < g0.bo := fun e he => by
    obtain ⟨e0, he0, e1⟩ := List.mem_map.mp (hl e he)
    rw [← e1]; exact hlab e0 he0
  -- the root
  obtain ⟨p, hp1, sp, hpH⟩ := pc g0.bo h.sure (cb_mem_atL_self _ _ _)
  have ep : p.1 = L.sure := cb_atL_root hlab hp1
  have sm := sp.sem (by rw [ep]; exact G.goal.dist) (fun y hy => by rw [ep] at hy; exact G.goal.sregs y hy)
  have scl := sp.cl (by rw [ep]; exact G.cl)
  -- an entry
  have ent : ∀ e ∈ entries h, ∃ e0 ∈ entries L, e0.1 = e.1 ∧ Distinct e.2.sure.ned ∧
      (∀ r, NMem e.2.sure.ned r → NMem e0.2.sure.ned r ∨ (g0.re ≤ r ∧ r < hi)) ∧ Clean e.2.sure.ned := by
    intro e he
    obtain ⟨q, hq1, sq, hqH⟩ := pc e.1 e.2.sure (cb_mem_atL_of he _)
    obtain ⟨e0, he0, e01, e02⟩ := cb_atL_ent (hlab' e he) hq1
    have sm' := sq.sem (by rw [← e02]; exact (G.goal.eregs e0 he0).1)
      (fun y hy => by rw [← e02] at hy; exact (G.goal.eregs e0 he0).2 y hy)
    have qcl := sq.cl (by rw [← e02]; exact G.ecl e0 he0)
    refine ⟨e0, he0, e01, ?_, fun r hr => ?_, ?_⟩
    · rcases hqH with e | e <;> rw [← e]
      · exact sm'.1
      · exact sm'.2.1
    · rcases hqH with e | e <;> rw [← e] at hr
      · rcases sq.mh r hr with h | h
        · rw [← e02] at h; exact Or.inl h
        · exact Or.inr h
      · rcases sq.mt r hr with h | h
        · rw [← e02] at h; exact Or.inl h
        · exact Or.inr h
    · rcases hqH with e | e <;> rw [← e]
      · exact qcl.1
      · exact qcl.2
  refine ⟨?_, fun r hr => ?_, ?_, fun e he => (Classical.choose_spec (ent e he)).2.2.1, fun e he r hr => ?_,
    fun e he => (Classical.choose_spec (ent e he)).2.2.2.2⟩
  · rcases hpH with e | e <;> rw [← e]
    · exact sm.1
    · exact sm.2.1
  · rcases hpH with e | e <;> rw [← e] at hr
    · rcases sp.mh r hr with h | h
      · rw [ep] at h; exact Or.inl h
      · exact Or.inr h
    · rcases sp.mt r hr with h | h
      · rw [ep] at h; exact Or.inl h
      · exact Or.inr h
  · rcases hpH with e | e <;> rw [← e]
    · exact scl.1
    · exact scl.2
  · obtain ⟨e0, he0, e01, -, hr0, -⟩ := ent e he
    rcases hr0 r hr with h | h
    · exact Or.inl ⟨e0, he0, e01, h⟩
    · exact Or.inr (Or.inr h)

section Halves
variable {pk : Bool} {spl : ConsWay} {L : Lazy S} {th : Jmp} {runp runq : CGoalL S → List Nat → CM Map (NextL S)} {region : List Nat}
  {g0 g1 : Gen Map} {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S}

/-- **The given halves**: `gS = g0`, the goal `[this a this a+1]`, the
halves its registers, no entries. -/
theorem ConsGAt.given (C : ConsGAt false ConsWay.given L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np) :
    gS = g0 ∧ ∃ u hu tu, GivenHalves u hu tu ∧ L = ofSure u ∧ hed = ofSure hu ∧ tel = ofSure tu := C.how

/-- **The halves of `+into`** (track B22: at any goal, its split). -/
theorem ConsGAt.edit {a : Nat}
    (C : ConsGAt false (ConsWay.edit a) L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np) :
    ConsSplitAt (ConsWay.edit a) L th g0 hed tel gS :=
  C.how

/-- **The parked halves** (B12): the goal entry-free, the first part's half
`hs` of `+split` or `+into` (`ConsHow false`, at `gP`), parked at the block
`g0.bo + 1` (`= gP.bo`). -/
theorem ConsHow.park (h : ConsHow true spl L th region g0 hed tel gS) :
    entries L = [] ∧ spl ≠ ConsWay.given ∧ ∃ (hs : Sure S) (gP : Gen Map),
      ConsHow false spl L th region g0 (ofSure hs) tel gP ∧ hed = Lazy.mk Sure.bunt [] [(g0.bo + 1, ofSure hs)] ∧
      gS = (gP.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).tagged (g0.bo + 1) region := by
  cases spl with
  | split =>
    obtain ⟨hL, hs, gP, h1, h2, h3⟩ := h
    exact ⟨hL, ConsWay.noConfusion, hs, gP, h1, h2, h3⟩
  | given => exact h.elim
  | edit a =>
    obtain ⟨hL, hs, gP, h1, h2, h3⟩ := h
    exact ⟨hL, ConsWay.noConfusion, hs, gP, h1, h2, h3⟩

/-- **What `+into` of a sure goal gives the class** (`into_okK`,
`clean_into`, `kc_into`, `into_down`): one block, `cond` kept, `GrowU`, the
halves `HalfOK` and apart. -/
theorem cb_into {u hu tu : Sure S} {a : Nat} (hi : into ⟨u, th⟩ a g0 = some ((tu, hu, g0.bo), gS))
    (G : PremG (Map := Map) (ofSure u) th g0) :
    gS.bo = g0.bo + 1 ∧ Ext g0 gS ∧ gS.cond = g0.cond ∧ GrowU g0 gS ∧
      HalfOK (ofSure u) g0.re gS.re (ofSure hu) ∧ HalfOK (ofSure u) g0.re gS.re (ofSure tu) ∧
      ∀ r, NMem hu.ned r → ¬ NMem tu.ned r := by
  obtain ⟨-, -, E, bS, Md, Mr, -, SP⟩ := into_okK hi
  have dist : Distinct u.ned := by simpa only [ofSure, sure_mk] using G.goal.dist
  have sreg : ∀ y, NMem u.ned y → y < g0.re := fun y hy => G.goal.sregs y (by simpa only [ofSure, sure_mk] using hy)
  obtain ⟨Dd, Dr, Ddr, -, -⟩ := SP dist sreg
  have CI := clean_into hi (by simpa only [ofSure, sure_mk] using G.cl)
  have GD := into_down hi G.goal.jmp.1 G.goal.jmp.2 G.drop
  have nE : ∀ (r : Sure S) (e : Nat × Lazy S), e ∉ entries (ofSure r) := fun r e he => by
    rw [entries_ofSure] at he; cases he
  exact ⟨bS, E, (kc_into _ _).keep _ _ _ hi, GD.1.toU G.up,
    ⟨Dr, fun r hr => Mr r hr, CI.2, fun e he => absurd he (nE _ e), fun e he => absurd he (nE _ e),
      fun e he => absurd he (nE _ e)⟩,
    ⟨Dd, fun r hr => Md r hr, CI.1, fun e he => absurd he (nE _ e), fun e he => absurd he (nE _ e),
      fun e he => absurd he (nE _ e)⟩,
    fun r hr ht => Ddr r ht hr⟩

/-- **The halves of `+split`, `+into` or given are `HalfOK`** (B12: over
`ConsHow false`, so that the parked case reads its first part's half). -/
theorem consHow_halfOK (h : ConsHow false spl L th region g0 hed tel gS) (G : PremG (Map := Map) L th g0)
    (lh : ∀ e ∈ entries hed, e.1 ∈ (entries L).map Prod.fst) (lt : ∀ e ∈ entries tel, e.1 ∈ (entries L).map Prod.fst) :
    HalfOK L g0.re gS.re hed ∧ HalfOK L g0.re gS.re tel := by
  by_cases hg : spl = ConsWay.given
  · subst hg
    obtain ⟨rfl, u, hu, tu, gh, rfl, rfl, rfl⟩ := h
    exact ⟨⟨gh.okH.1, fun r hr => Or.inl (gh.subH hr), gh.okH.2, fun e he => by simp [entries_ofSure] at he,
      fun e he => by simp [entries_ofSure] at he, fun e he => by simp [entries_ofSure] at he⟩,
      ⟨gh.okT.1, fun r hr => Or.inl (gh.subT hr), gh.okT.2, fun e he => by simp [entries_ofSure] at he,
      fun e he => by simp [entries_ofSure] at he, fun e he => by simp [entries_ofSure] at he⟩⟩
  · have h' := (consHow_way hg).mp h
    exact ⟨cb_halfOK G lh fun k H hH => cb_pieceH h'.sp hH, cb_halfOK G lt fun k H hH => cb_pieceT h'.sp hH⟩

/-- `+split` and `+into` emit one block. -/
theorem consHow_bo (h : ConsHow false spl L th region g0 hed tel gS) (hs : spl ≠ ConsWay.given) :
    gS.bo = g0.bo + 1 := by
  exact ((consHow_way hs).mp h).boS

/-- The halves at one label are pairwise apart (`SplitOKD.apartAt` at the goal). -/
theorem ConsSplitAt.apartAt (W : ConsSplitAt spl L th g0 hed tel gS) (G : PremG (Map := Map) L th g0) (k : Nat) :
    (atL ((g0.bo, hed) :: entries hed) k ++ atL ((g0.bo, tel) :: entries tel) k).Pairwise
      fun L L' => ∀ r, NMem L.ned r → ¬ NMem L'.ned r := by
  have hlab : ∀ e ∈ entries L, e.1 < g0.bo := fun e he => (G.goal.lab e he).2.1
  refine W.sp.apartAt (List.pairwise_cons.mpr ⟨fun e he heq => ?_, G.goal.labDisj⟩) (fun e he => ?_) k
  · have := hlab e he; simp only at heq; omega
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨G.goal.dist, fun y hy => G.goal.sregs y hy⟩
    · exact G.goal.eregs e he

/-- The sure halves are apart. -/
theorem consHow_apart (h : ConsHow false spl L th region g0 hed tel gS) (G : PremG (Map := Map) L th g0) :
    ∀ r, NMem hed.sure.ned r → ¬ NMem tel.sure.ned r := by
  by_cases hg : spl = ConsWay.given
  · subst hg
    obtain ⟨rfl, u, hu, tu, gh, rfl, rfl, rfl⟩ := h
    exact fun r h1 h2 => gh.apart h1 h2
  · exact fun r h1 h2 => (List.pairwise_append.mp (((consHow_way hg).mp h).apartAt G
      g0.bo)).2.2 _ (cb_mem_atL_self _ _ _) _ (cb_mem_atL_self _ _ _) r h1 h2

/-- **The parked halves, read off** (B12): the goal and `q`'s half are
entry-free, `p`'s half is `[bunt ~ [g0.bo+1 hs]]` with `hs` the split's half
(`HalfOK`, apart from `q`'s), and `gS` ends with the parking block
`g0.bo + 1 = [hop g0.bo]`. -/
theorem ConsGAt.parkS (C : ConsGAt true spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) :
    entries L = [] ∧ entries tel = [] ∧ ∃ hs : Sure S, hed = Lazy.mk Sure.bunt [] [(g0.bo + 1, ofSure hs)] ∧
      HalfOK L g0.re gS.re (ofSure hs) ∧ HalfOK L g0.re gS.re tel ∧ (∀ r, NMem hs.ned r → ¬ NMem tel.sure.ned r) ∧
      gS.bo = g0.bo + 2 ∧ HoonMap.get gS.blocks (g0.bo + 1) = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩ := by
  have dS := C.dS
  have lT := C.labT
  obtain ⟨hL, hg, hs, gP, h, rfl, rfl⟩ := C.how.park
  have eT : entries tel = [] := by
    cases e : entries tel with
    | nil => rfl
    | cons x xs =>
      have := lT x (by rw [e]; exact List.mem_cons_self ..)
      rw [hL] at this; cases this
  obtain ⟨HH, HT⟩ := consHow_halfOK h G (fun e he => by rw [entries_ofSure] at he; cases he)
    (fun e he => by rw [eT] at he; cases he)
  have bP := consHow_bo h hg
  simp only [tagged_drop, emitted_drop] at dS
  simp only [tagged_re, emitted_re, tagged_bo, emitted_bo, tagged_blocks]
  refine ⟨hL, eT, hs, rfl, HH, HT, consHow_apart h G, by omega, ?_⟩
  rw [← bP]; exact emitted_get gP _ dS

theorem ConsGAt.halfH (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : HalfOK L g0.re gS.re hed := by
  cases pk with
  | false => exact (consHow_halfOK C.how G (fun e he => (C.labH e he).resolve_right Bool.false_ne_true) C.labT).1
  | true =>
    obtain ⟨hL, -, hs, rfl, HH, -⟩ := C.parkS G
    have eE := entries_park hs (g0.bo + 1)
    refine ⟨trivial, fun r hr => False.elim hr, trivial, fun e he => ?_, fun e he r hr => ?_, fun e he => ?_⟩ <;>
      rw [eE, List.mem_singleton] at he <;> subst he
    · exact HH.sd
    · rcases HH.sr r hr with h | h
      · exact Or.inr (Or.inl ⟨h, by rw [hL]; simp⟩)
      · exact Or.inr (Or.inr h)
    · exact HH.sc

theorem ConsGAt.halfT (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : HalfOK L g0.re gS.re tel := by
  cases pk with
  | false => exact (consHow_halfOK C.how G (fun e he => (C.labH e he).resolve_right Bool.false_ne_true) C.labT).2
  | true => obtain ⟨-, -, hs, -, -, HT, -⟩ := C.parkS G; exact HT

/-- **A fresh register of the split occurs once** over both halves, every label. -/
theorem ConsGAt.fresh1 (hg : spl ≠ ConsWay.given)
    (C : ConsGAt false spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) {r : Nat} (hr : g0.re ≤ r) :
    (flattenNeed hed.sure.ned).count r + (Raw.regsL (entries hed)).count r +
      ((flattenNeed tel.sure.ned).count r + (Raw.regsL (entries tel)).count r) ≤ 1 := by
  have c := cb_split_count (C.split hg).hs r
  have z : (Raw.sarR L).count r = 0 := by
    refine List.count_eq_zero.mpr fun hm => ?_
    unfold Raw.sarR at hm
    rcases List.mem_append.mp hm with hm | hm
    · have := G.goal.sregs r ((mem_flatten _ _).mp hm); omega
    · obtain ⟨e, he, hn⟩ := Raw.mem_regsL.mp hm
      have := (G.goal.eregs e he).2 r hn; omega
  have f1 := Raw.fr_le_one g0.re gS.re r
  simp only [Raw.sarR, List.count_append] at c z
  omega

theorem cb_count_pos {l : List Nat} {r : Nat} (h : r ∈ l) : 1 ≤ l.count r := List.count_pos_iff.mpr h

/-- **The split's halves are apart as the copy reads them.** -/
theorem halvesApart_split (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : HalvesApart hed tel gS.re := by
  cases pk with
  | true =>
    obtain ⟨-, eT, hs, rfl, HH, HT, ap, -⟩ := C.parkS G
    have reS := C.reS
    have eE := entries_park hs (g0.bo + 1)
    have nT : ∀ e, e ∉ entries tel := fun e he => by rw [eT] at he; cases he
    refine ⟨fun r h1 _ => False.elim h1, fun e _ e' he' => absurd he' (nT e'), fun e he => absurd he (nT e),
      fun e he r h1 h2 => ?_, ⟨fun r hr => False.elim hr, fun e he r hr => ?_⟩,
      ⟨fun r hr => ?_, fun e he => absurd he (nT e)⟩⟩
    · rw [eE, List.mem_singleton] at he; subst he; exact ap r h2 h1
    · rw [eE, List.mem_singleton] at he; subst he
      rcases HH.sr r hr with h | h
      · have := G.goal.sregs r h; omega
      · exact h.2
    · rcases HT.sr r hr with h | h
      · have := G.goal.sregs r h; omega
      · exact h.2
  | false =>
    by_cases hg : spl = ConsWay.given
    · subst hg
      obtain ⟨rfl, u, hu, tu, gh, rfl, rfl, rfl⟩ := C.given
      refine ⟨fun r h1 h2 => ?_, fun e he => by simp [entries_ofSure] at he, fun e he => by simp [entries_ofSure] at he,
        fun e he => by simp [entries_ofSure] at he, ⟨fun r hr => ?_, fun e he => by simp [entries_ofSure] at he⟩,
        ⟨fun r hr => ?_, fun e he => by simp [entries_ofSure] at he⟩⟩
      · simp only [ofSure, sure_mk] at h1 h2; exact gh.apart h1 h2
      · simp only [ofSure, sure_mk] at hr
        have := G.goal.sregs r (by simpa only [ofSure, sure_mk] using gh.subH hr); omega
      · simp only [ofSure, sure_mk] at hr
        have := G.goal.sregs r (by simpa only [ofSure, sure_mk] using gh.subT hr); omega
    · 
      have HH := C.halfH G
      have HT := C.halfT G
      have reS := C.reS
      refine ⟨fun r h1 h2 => ?_, fun e he e' he' heq r h1 h2 => ?_, fun e he r h1 h2 => ?_, fun e he r h1 h2 => ?_,
        ⟨fun r hr => ?_, fun e he r hr => ?_⟩, ⟨fun r hr => ?_, fun e he r hr => ?_⟩⟩
      · exact (List.pairwise_append.mp ((C.split hg).apartAt G g0.bo)).2.2 _ (cb_mem_atL_self _ _ _) _ (cb_mem_atL_self _ _ _)
          r h1 h2
      · refine (List.pairwise_append.mp ((C.split hg).apartAt G e.1)).2.2 _ (cb_mem_atL_of he _) _ ?_ r h1 h2
        rw [heq]; exact cb_mem_atL_of he' _
      · by_cases hr : g0.re ≤ r
        · have := C.fresh1 hg G hr
          have a1 := cb_count_pos ((mem_flatten _ _).mpr h1)
          have a2 := cb_count_pos (Raw.mem_regsL.mpr ⟨e, he, h2⟩)
          omega
        · rcases HH.sr r h1 with h | h
          · rcases HT.er e he r h2 with ⟨e0, he0, -, h0⟩ | h' | h'
            · exact G.sa e0 he0 r h0 h
            · exact h'.2 (C.labT e he)
            · omega
          · omega
      · by_cases hr : g0.re ≤ r
        · have := C.fresh1 hg G hr
          have a1 := cb_count_pos ((mem_flatten _ _).mpr h1)
          have a2 := cb_count_pos (Raw.mem_regsL.mpr ⟨e, he, h2⟩)
          omega
        · rcases HT.sr r h1 with h | h
          · rcases HH.er e he r h2 with ⟨e0, he0, -, h0⟩ | h' | h'
            · exact G.sa e0 he0 r h0 h
            · exact h'.2 ((C.labH e he).resolve_right Bool.false_ne_true)
            · omega
          · omega
      · rcases HH.sr r hr with h | h
        · have := G.goal.sregs r h; omega
        · omega
      · rcases HH.er e he r hr with ⟨e0, he0, -, h0⟩ | h | h
        · have := (G.goal.eregs e0 he0).2 r h0; omega
        · have := G.goal.sregs r h.1; omega
        · omega
      · rcases HT.sr r hr with h | h
        · have := G.goal.sregs r h; omega
        · omega
      · rcases HT.er e he r hr with ⟨e0, he0, -, h0⟩ | h | h
        · have := (G.goal.eregs e0 he0).2 r h0; omega
        · have := G.goal.sregs r h.1; omega
        · omega

end Halves

/-! ## The goals of the parts -/

/-- `LabDisj` from apartness at every label. -/
theorem cb_labDisj_of_atL {l : Lazy S}
    (h : ∀ k, (atL (entries l) k).Pairwise fun L L' => ∀ r, NMem L.ned r → ¬ NMem L'.ned r) : LabDisj l := by
  unfold LabDisj
  generalize entries l = es at h ⊢
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    refine List.pairwise_cons.mpr ⟨fun e' he' heq r hr hr' => ?_, ih fun k => (h k).sublist (cb_atL_sub e rest k)⟩
    have hk := h e.1
    have e1 : atL (e :: rest) e.1 = e.2.sure :: atL rest e.1 := by simp [atL, List.filter_cons]
    rw [e1, List.pairwise_cons] at hk
    exact hk.1 e'.2.sure (by rw [heq]; exact cb_mem_atL_ent he') r hr hr'

theorem cb_lab_grow {g g' : Gen Map} (Gr : GrowR g g') {k : Nat} (hk : k < g.bo) {B : List Pole} {j : Jmp}
    (hb : HoonMap.get g.blocks k = some ⟨[], B, Termin.hop j⟩) :
    ∃ B', HoonMap.get g'.blocks k = some ⟨[], B', Termin.hop j⟩ := by
  obtain ⟨b', h1, h2, h3⟩ := Gr.keep k _ hk hb
  refine ⟨b'.body, ?_⟩
  rw [h1]
  cases b' with
  | mk par body fin => simp only at h2 h3; subst h2; subst h3; rfl

theorem cb_cond_none {L : Lazy S} {th : Jmp} {g0 : Gen Map} (G : PremG (Map := Map) L th g0) {r : Nat}
    (hr : g0.re ≤ r) : HoonMap.get g0.cond r = Option.none := by
  cases e : HoonMap.get g0.cond r with
  | none => rfl
  | some v => have := G.cb r (by rw [e]; rfl); omega

/-- **A half's goal meets the class's premises** at a later state `g`. -/
theorem cb_premHalf {L h : Lazy S} {th j : Jmp} {g0 g : Gen Map} {hi : Nat} (G : PremG (Map := Map) L th g0)
    (H : HalfOK L g0.re hi h)
    (hl : ∀ e ∈ entries h, e.1 ∈ (entries L).map Prod.fst ∨
      (1 ≤ e.1 ∧ e.1 < g.bo ∧ ∃ B th', HoonMap.get g.blocks e.1 = some ⟨[], B, Termin.hop th'⟩))
    (lu : Raw.LabUniq h)
    (ld : LabDisj h) (sa : SureApart h) (Gr : GrowR g0 g) (hlo : g0.re ≤ hi) (hre : hi ≤ g.re)
    (hj : 1 ≤ j.there ∧ j.there < g.bo) (ta : j.args = [])
    (hcond : ∀ r, r < hi → HoonMap.get g.cond r = HoonMap.get g0.cond r)
    (d : g.drop = false) (cb : CondBelow g) : PremG (Map := Map) h j g := by
  have reg : ∀ r, NMem L.sure.ned r ∨ (g0.re ≤ r ∧ r < hi) → r < g.re ∧ HoonMap.get g.cond r = Option.none := by
    intro r hr
    have hb : r < hi := by
      rcases hr with h | h
      · have := G.goal.sregs r h; omega
      · exact h.2
    refine ⟨by omega, ?_⟩
    rw [hcond r hb]
    rcases hr with h | h
    · exact G.nc r h
    · exact cb_cond_none G h.1
  have ereg : ∀ e ∈ entries h, ∀ r, NMem e.2.sure.ned r → r < g.re ∧ HoonMap.get g.cond r = Option.none := by
    intro e he r hr
    rcases H.er e he r hr with ⟨e0, he0, -, h0⟩ | h | h
    · have hb : r < hi := by have := (G.goal.eregs e0 he0).2 r h0; omega
      refine ⟨by omega, ?_⟩
      rw [hcond r hb]
      exact G.ec e0 he0 r h0
    · exact reg r (Or.inl h.1)
    · exact reg r (Or.inr h)
  refine ⟨⟨by omega, hj, fun e he => ?_, fun e he => ⟨H.ed e he, fun r hr => (ereg e he r hr).1⟩, ld, H.sd,
    fun r hr => (reg r (H.sr r hr)).1⟩, fun r hr => (reg r (H.sr r hr)).2, fun e he r hr => (ereg e he r hr).2,
    lu, H.sc, H.ec, sa, ta, by omega, d, Gr.up G.up, G.clr.growR Gr, cb⟩
  rcases hl e he with hm | hm
  · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp hm
    obtain ⟨h1, h2, B, th', hb⟩ := G.goal.lab e0 he0
    obtain ⟨B', hb'⟩ := cb_lab_grow Gr h2 hb
    have := Gr.bo
    rw [← e1]
    exact ⟨h1, by omega, B', th', hb'⟩
  · exact hm

section Halves2
variable {pk : Bool} {spl : ConsWay} {L : Lazy S} {th : Jmp} {runp runq : CGoalL S → List Nat → CM Map (NextL S)} {region : List Nat}
  {g0 g1 : Gen Map} {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S}

theorem ConsGAt.labDisjH (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : LabDisj hed := by
  cases pk with
  | true =>
    obtain ⟨-, -, hs, rfl, -⟩ := C.parkS G
    show (entries _).Pairwise _
    rw [entries_park]; exact List.pairwise_singleton _ _
  | false =>
  by_cases hg : spl = ConsWay.given
  · subst hg; obtain ⟨-, u, hu, tu, -, -, rfl, -⟩ := C.given; simp [LabDisj, entries_ofSure]
  · exact cb_labDisj_of_atL fun k => ((List.pairwise_append.mp ((C.split hg).apartAt G k)).1).sublist (cb_atL_sub _ _ k)

theorem ConsGAt.labDisjT (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : LabDisj tel := by
  cases pk with
  | true => obtain ⟨-, eT, -⟩ := C.parkS G; simp [LabDisj, eT]
  | false =>
  by_cases hg : spl = ConsWay.given
  · subst hg; obtain ⟨-, u, hu, tu, -, -, -, rfl⟩ := C.given; simp [LabDisj, entries_ofSure]
  · exact cb_labDisj_of_atL fun k => ((List.pairwise_append.mp ((C.split hg).apartAt G k)).2.1).sublist (cb_atL_sub _ _ k)

theorem ConsGAt.sureApartH (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : SureApart hed := by
  cases pk with
  | true => obtain ⟨-, -, hs, rfl, -⟩ := C.parkS G; exact fun e _ r _ h1 => False.elim h1
  | false =>
  by_cases hg : spl = ConsWay.given
  · subst hg; obtain ⟨-, u, hu, tu, -, -, rfl, -⟩ := C.given; intro e he; simp [entries_ofSure] at he
  · intro e he r h2 h1
    have HH := C.halfH G
    by_cases hr : g0.re ≤ r
    · have := C.fresh1 hg G hr
      have a1 := cb_count_pos ((mem_flatten _ _).mpr h1)
      have a2 := cb_count_pos (Raw.mem_regsL.mpr ⟨e, he, h2⟩)
      omega
    · rcases HH.sr r h1 with h | h
      · rcases HH.er e he r h2 with ⟨e0, he0, -, h0⟩ | h' | h'
        · exact G.sa e0 he0 r h0 h
        · exact h'.2 ((C.labH e he).resolve_right Bool.false_ne_true)
        · omega
      · omega

theorem ConsGAt.sureApartT (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : SureApart tel := by
  cases pk with
  | true => obtain ⟨-, eT, -⟩ := C.parkS G; intro e he; rw [eT] at he; cases he
  | false =>
  by_cases hg : spl = ConsWay.given
  · subst hg; obtain ⟨-, u, hu, tu, -, -, -, rfl⟩ := C.given; intro e he; simp [entries_ofSure] at he
  · intro e he r h2 h1
    have HT := C.halfT G
    by_cases hr : g0.re ≤ r
    · have := C.fresh1 hg G hr
      have a1 := cb_count_pos ((mem_flatten _ _).mpr h1)
      have a2 := cb_count_pos (Raw.mem_regsL.mpr ⟨e, he, h2⟩)
      omega
    · rcases HT.sr r h1 with h | h
      · rcases HT.er e he r h2 with ⟨e0, he0, -, h0⟩ | h' | h'
        · exact G.sa e0 he0 r h0 h
        · exact h'.2 (C.labT e he)
        · omega
      · omega

theorem ConsGAt.condBelowS (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : CondBelow gS :=
  CondFresh.below ⟨C.reS, fun k => Or.inl (by rw [C.condS])⟩ G.cb

/-- **`p`'s half's labels** (B12): the goal's, or the parking block's
`g0.bo + 1` (below `gS.bo`). -/
theorem ConsGAt.labS (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) :
    ∀ e ∈ entries hed, (e.1 ∈ (entries L).map Prod.fst ∧ e.1 < g0.bo) ∨ (e.1 = g0.bo + 1 ∧ g0.bo + 1 < gS.bo) := by
  cases pk with
  | false =>
    intro e he
    have h := (C.labH e he).resolve_right Bool.false_ne_true
    obtain ⟨e0, he0, h0⟩ := List.mem_map.mp h
    exact Or.inl ⟨h, by rw [← h0]; exact (G.goal.lab e0 he0).2.1⟩
  | true =>
    obtain ⟨-, -, hs, rfl, -, -, -, bS, -⟩ := C.parkS G
    intro e he
    rw [entries_park, List.mem_singleton] at he; subst he
    exact Or.inr ⟨rfl, by omega⟩

/-- **The split's half that `p`'s value fills** (B12): `p`'s goal's sure
part, or the half parked in its one entry. -/
def parkedHalf : Bool → Lazy S → Sure S
  | false, hed => hed.sure
  | true, hed => match hed.bond with
    | [(_, l)] => l.sure
    | _ => Sure.bunt

/-- **The halves before the parking** (B12): at `pk = false` the cons's own;
at `pk` the split's (or `+into`'s) first half `ofSure hs` at `gP`, whose
registers and blocks up to `g0.bo` are `gS`'s. -/
theorem ConsGAt.under (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np) :
    ∃ (hed0 : Lazy S) (gS0 : Gen Map), ConsHow false spl L th region g0 hed0 tel gS0 ∧
      hed0.sure = parkedHalf pk hed ∧ (∀ e ∈ entries hed0, e.1 ∈ (entries L).map Prod.fst) ∧ gS0.re = gS.re ∧
      (∀ o, o < g0.bo + 1 → HoonMap.get gS.blocks o = HoonMap.get gS0.blocks o) ∧
      (spl ≠ ConsWay.given → g0.bo + 1 ≤ gS.bo) := by
  cases pk with
  | false =>
    refine ⟨hed, gS, C.how, rfl, fun e he => (C.labH e he).resolve_right Bool.false_ne_true, rfl,
      fun _ _ => rfl, fun hg => ?_⟩
    have := consHow_bo C.how hg
    omega
  | true =>
    obtain ⟨-, hg, hs, gP, h, rfl, rfl⟩ := C.how.park
    have := consHow_bo h hg
    have eT : ∀ e, e ∉ entries (ofSure hs : Lazy S) := fun e he => by rw [entries_ofSure] at he; cases he
    refine ⟨ofSure hs, gP, h, rfl, fun e he => absurd he (eT e), by simp [emitted_re], fun o ho => ?_,
      fun _ => (by simp only [tagged_bo, emitted_bo]; omega)⟩
    have hne : o ≠ gP.bo := by omega
    rw [tagged_blocks]
    unfold Gen.emitted
    cases gP.drop <;> simp [HoonMap.get_put, hne]

/-- **The parked half against `p`'s goal** (B12): `p`'s goal asks no more of
the value than the split's half, and the split's half's registers are the
goal's or fresh, apart from `q`'s half. -/
theorem ConsGAt.parkedHalf_ok (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) :
    (∀ x, FitsS (parkedHalf pk hed) x → FitsS hed.sure x) ∧
    ∀ x, NMem (parkedHalf pk hed).ned x → (NMem L.sure.ned x ∨ (g0.re ≤ x ∧ x < gS.re)) ∧ ¬ NMem tel.sure.ned x := by
  cases pk with
  | false => exact ⟨fun _ h => h, fun x hx => ⟨(C.halfH G).sr x hx, fun m => (halvesApart_split C G).ss x hx m⟩⟩
  | true =>
    obtain ⟨-, -, hs, rfl, HH, -, ap, -⟩ := C.parkS G
    exact ⟨fun _ _ => fitsS_bunt _, fun x hx => ⟨HH.sr x hx, ap x hx⟩⟩

/-- **`q`'s jump is below `gS.bo`, with no arguments.** -/
theorem ConsGAt.jq (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) :
    (1 ≤ (consJq pk spl th g0.bo).there ∧ (consJq pk spl th g0.bo).there < gS.bo) ∧
      (consJq pk spl th g0.bo).args = [] := by
  cases pk with
  | true =>
    obtain ⟨-, -, -, -, -, -, -, bS, -⟩ := C.parkS G
    exact ⟨⟨by simp only [consJq, jmp0]; omega, by simp only [consJq, jmp0]; omega⟩, rfl⟩
  | false =>
  cases spl with
  | split => exact ⟨⟨G.bo, by simp only [consJq, jmp0]; rw [(C.split ConsWay.noConfusion).boS]; omega⟩, rfl⟩
  | given => obtain ⟨rfl, -⟩ := C.given; exact ⟨G.goal.jmp, G.ta⟩
  | edit a => exact ⟨⟨G.bo, by simp only [consJq, jmp0]; rw [(C.split ConsWay.noConfusion).boS]; omega⟩, rfl⟩

/-- `+split`'s blocks are at least the goal's. -/
theorem ConsGAt.boLe (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np) : g0.bo ≤ gS.bo := by
  cases pk with
  | true =>
    obtain ⟨-, hg, hs, gP, h, -, rfl⟩ := C.how.park
    have := consHow_bo h hg
    simp only [tagged_bo, emitted_bo]; omega
  | false =>
  by_cases hg : spl = ConsWay.given
  · subst hg; obtain ⟨rfl, -⟩ := C.given; exact Nat.le_refl _
  · have := (C.split hg).boS; omega

/-- **`q`'s goal meets the class's premises.** -/
theorem premG_tel (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) : PremG (Map := Map) tel (consJq pk spl th g0.bo) gS :=
  cb_premHalf G (C.halfT G) (fun e he => Or.inl (C.labT e he)) C.lut (C.labDisjT G) (C.sureApartT G) C.growS.toR C.reS (Nat.le_refl _)
    (C.jq G).1 (C.jq G).2 (fun r _ => by rw [C.condS]) C.dS (C.condBelowS G)

/-- **`p`'s goal meets the class's premises**, given `q`'s frame and growth. -/
theorem premG_hed (C : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np)
    (G : PremG (Map := Map) L th g0) {Qq : Wit}
    (F : FrameG (Map := Map) tel (consJq pk spl th g0.bo) Qq gS g2 nq) (Gq : GrowR gS g2) :
    PremG (Map := Map) hed nq.th g2 := by
  have hl : ∀ e ∈ entries hed, e.1 ∈ (entries L).map Prod.fst ∨
      (1 ≤ e.1 ∧ e.1 < g2.bo ∧ ∃ B th', HoonMap.get g2.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) := by
    cases pk with
    | false => exact fun e he => Or.inl ((C.labH e he).resolve_right Bool.false_ne_true)
    | true =>
      obtain ⟨-, -, hs, rfl, -, -, -, bS, hb⟩ := C.parkS G
      intro e he
      rw [entries_park, List.mem_singleton] at he; subst he
      obtain ⟨B', hb'⟩ := cb_lab_grow Gq (by omega) hb
      have := Gq.bo
      exact Or.inr ⟨by omega, by omega, B', _, hb'⟩
  have ta : nq.th.args = [] := by
    rcases F.ent with ⟨_, _, _, a⟩ | e
    · exact a
    · simp only [GoalJ] at e; rw [e]; exact (C.jq G).2
  have hre := F.re
  refine cb_premHalf G (C.halfH G) hl C.luh (C.labDisjH G) (C.sureApartH G) (C.growS.toR.trans Gq) C.reS F.re
    ⟨F.lo, F.hi⟩ ta (fun r hr => ?_) (F.drop.trans C.dS) (F.cfr.below (C.condBelowS G))
  rcases F.cfr.2 r with e | ⟨h1, _⟩
  · rw [e, C.condS]
  · omega

/-- **`[10 [a v] q]` at a sure goal as a binary nomm whose halves `+into`
makes**: `+into` (its block at `g0.bo`), the new part `q` (the nomm's `v`)
under `%next tu (jmp0 g0.bo)`, the edited noun `p` (the nomm's `q`) under
`%next hu nq.th`, `+copy`. -/
theorem consGAt_edit {u hu tu : Sure S} {a : Nat} (G : PremG (Map := Map) (ofSure u) th g0)
    (hi : into ⟨u, th⟩ a g0 = some ((tu, hu, g0.bo), gS))
    (h3 : runq (CGoalL.next (ofSure tu) (jmp0 g0.bo)) region gS = some (nq, g2))
    (h4 : runp (CGoalL.next (ofSure hu) nq.th) region g2 = some (np, g3))
    (hcp : copyL np nq.laz g3 = some (nex, g1)) :
    ConsGAt false (ConsWay.edit a) (ofSure u) th runp runq region g0 g1 nex (ofSure hu) (ofSure tu) gS g2 g3 nq np := by
  obtain ⟨eth, hc⟩ := copyL_apart hcp
  obtain ⟨-, E, hcond, GU, -, -, -⟩ := cb_into hi G
  have e0 : ∀ r : Sure S, entries (ofSure r) = [] := fun r => entries_ofSure _
  exact ⟨consSplitAt_of (w := ConsWay.edit a) ConsWay.noConfusion (consSplitAt_sure hi) G.drop
      (fun e he => by rw [entries_ofSure] at he; cases he), E.2.2.1.trans G.drop, E.1, hcond, GU, Raw.labUniq_ofSure _,
    Raw.labUniq_ofSure _, fun e he => (by rw [e0] at he; cases he), fun e he => (by rw [e0] at he; cases he),
    h3, h4, hcp, hc, eth⟩

end Halves2

end Comp
end SkaModel
end Formalization
