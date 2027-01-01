import proofs.Sound.Run.RunSoftEmitMean
import proofs.Sound.Run.RunFitsLook
import proofs.Sound.Run.RunSoftTries
import proofs.Sound.Run.SoftWalk
import proofs.Sound.Run.RunMeetLax
import proofs.Sound.Run.RunBornMean

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (SOFT-RET): what `+soft-emit` of an open call needs in order to return

`softDone` (`proofs/Model/Ska/SccLoopSoftFin.lean`) runs `softEmit mine o e` (`SccLoopSoftTry.lean`) of every open
call `[o e]` of `soft.gen`, one after the other.  `softEmit` is partial: `none` is a crash of the Hoon arm.  This
file holds THE DEFINITION of the precondition under which `softEmit mine o e` returns from a `gen` `g`:

* `NormT`: the normal form of the comment of `+$  need` (no `%pair` and no `%both` of two `%none`s);
* `RetPre g o e`: the precondition.

NOTHING IS PROVED HERE YET.  The plan of (SOFT-RET), in three parts:

* half 1 (this file, next): `RetPre g o e → ∃ g', softEmit mine o e g = some ((), g')`, with a frame;
* half 2a: `RetPre` of every open call at the state behind `+coerce-lazy`;
* half 2b: `RetPre` of an open call is kept across the `softEmit` of the other open calls.

Where each field is read by the arm (the Hoon lines are those of `+soft-emit`, `+soft-cut`, `+soft-fits`):

* `drop`: `softDone` runs `softEmit` only when the mode is not `%drop`.
* `kin`: the kind is `%call` (0), `%tail` (1) or `%mean` (2); another one crashes the arm.
* `nolax`: `+soft-axes` crashes on a `%lax` in the callee's need (`%lax-in-a-shape`).  At kind 2 this is
  (NED-NOLAX-2), a fact of the record set at the birth of the deferred `%mean`: it is a FIELD here, not derived.
* `bell`: `+sure-at` and `+soft-walk` crash on the sock `%void`.
* `fits`: `+soft-fits` of every recorded request answers `&` (the arm asserts it); this also says that the need
  of a request holds no `%lax`.
* `pre`: a request at a node has a prefix that is not 0 (`+cap` of 0 crashes in `+soft-halves`).
* `regs`: the registers of the need of a request are below `re-gen`.
* `norm`: the need of a request is normal.  A top `[%both r none none]` would make the try need
  `[none none]`, on which `+need-ord-alloc-regs` crashes; `NoPNN` (`Run.lean`) is the `%pair` half alone.
* `once`: no node of the callee's subject gets two nouns (the assert `tags-once` on the parts that the cuts
  hand on; `reqTops` of `RunSoftTries.lean` is the static mirror of the cuts, `softCutsM_tops`).
* `head`, `last`, `bond`: the three blocks of the bond as `+soft-bond` made them: `head` has no parameter and
  hops to the block `o` of the bond; `last` is empty and hops to `plain` ((LAST-EMPTY), `CallShape.lastE` of
  `RunHop.lean`); the block of the bond hops to `last` (so `softFreeF` answers within the fuel).
* `lab`: the labels `o` and `plain` are below `bo-gen` and are two labels.
* `k2`: at kind 2 the record holds the epilogue `[epil body]`; the block `plain` (the prologue) has no parameter
  and hops with no argument; the epilogue block is there, has no parameter, ends in a hop, and its last op is
  the pop `%hte` (the asserts of the `%mean` branch, `softEmitMean`).  This is (EPI-SHAPE): a FIELD here, not
  derived.  The epilogue is none of `plain`, `head`, `last`, which the arm rewrites. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {mine : Formalization.SkaModel.Rets}

/- `NormT` (the normal form of a need) and `normT_iff` are in `proofs/Sound/Run/Run.lean`, beside `NoPNN` and `NoBNN`,
so that `RunHop.lean` and `RunNormLook.lean` can name them. -/

/-- **(SOFT-RET), the precondition**: what `softEmit mine o e` reads of the `gen` `g` and of the record `e` of the open
call at the block `o`.  See the head of the file for the arm's line behind each field. -/
structure RetPre (g : Gen TM) (o : Nat) (e : SoftCall) : Prop where
  drop : g.drop = false
  kin : e.kin ≤ 2
  nolax : noLax e.ned = true
  bell : e.b.less ≠ Sock.void
  fits : ∀ axs, softAxes e.ned 1 [] = some axs → ∀ q ∈ e.req,
    softFits axs q.2.2.1 q.2.2.2 q.2.1 1 = some true
  pre : ∀ q ∈ e.req, q.2.2.1 ≠ 0 → q.2.2.2 ≠ 0
  regs : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, r < g.re
  norm : ∀ q ∈ e.req, NormT q.2.1
  once : tagsOnce ((e.req.reverse.flatMap (reqTops e.sur e.b.less)).map (·.1)) = true
  head : ∃ b, HoonMap.get g.blocks e.head = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 o)
  last : HoonMap.get g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩
  bond : ∃ b, HoonMap.get g.blocks o = some b ∧ b.fin = Termin.hop (jmp0 e.last)
  lab : o < g.bo ∧ e.plain < g.bo ∧ o ≠ e.plain
  /-- the record of a call has one register for each register of the shape of the callee's product (`movsOf`
  over `pros.s`: the crash `?>  ?=(^ b)` of the moves of the block `merge`) -/
  pros : e.kin = 0 → e.pros.length = e.ret.size
  k2 : e.kin = 2 → ∃ body : Noun, e.aux = some body

/-! ## 2. Half 1: `softEmit` returns

The frame of a step that returns (`Keep`), the triple (`Ret`), and one lemma per function of the text. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The frame of a step: the mode is not `%drop`, `bo-gen` and `re-gen` do not shrink, and a block below the
first `bo-gen` whose label is not in `W` is the first one. -/
structure Keep (g0 g : Gen TM) (W : List Nat) : Prop where
  drop : g.drop = false
  bo : g0.bo ≤ g.bo
  re : g0.re ≤ g.re
  blk : ∀ x, x < g0.bo → x ∉ W → HoonMap.get g.blocks x = HoonMap.get g0.blocks x

theorem Keep.refl {g : Gen TM} (hd : g.drop = false) (W : List Nat) : Keep g g W :=
  ⟨hd, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Keep.mono {g0 g : Gen TM} {W W' : List Nat} (K : Keep g0 g W) (h : ∀ x ∈ W, x ∈ W') : Keep g0 g W' :=
  ⟨K.drop, K.bo, K.re, fun x hx hn => K.blk x hx (fun hw => hn (h x hw))⟩

theorem Keep.reOnly {g0 g g' : Gen TM} {W : List Nat} (K : Keep g0 g W) (h1 : g' = { g with re := g'.re })
    (h2 : g.re ≤ g'.re) : Keep g0 g' W := by
  refine ⟨by rw [h1]; exact K.drop, by rw [h1]; exact K.bo, Nat.le_trans K.re h2, fun x hx hn => ?_⟩
  rw [h1]; exact K.blk x hx hn

/-- **The triple of a step that returns**: from `g` the step returns, in a state of the frame whose `re-gen` is
not below the one of `g`, with `Q`. -/
def Ret {α : Type} (m : CM TM α) (g0 g : Gen TM) (W : List Nat) (Q : α → Gen TM → Prop) : Prop :=
  ∃ a g', m g = some (a, g') ∧ Keep g0 g' W ∧ g.re ≤ g'.re ∧ Q a g'

theorem Ret.pure {α : Type} {g0 g : Gen TM} {W : List Nat} {Q : α → Gen TM → Prop} (K : Keep g0 g W) (a : α)
    (hQ : Q a g) : Ret (Pure.pure a : CM TM α) g0 g W Q := ⟨a, g, rfl, K, Nat.le_refl _, hQ⟩

theorem Ret.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} {g0 g : Gen TM} {W : List Nat}
    {Q : α → Gen TM → Prop} {R : β → Gen TM → Prop} (hm : Ret m g0 g W Q)
    (hf : ∀ a g1, Keep g0 g1 W → g.re ≤ g1.re → Q a g1 → Ret (f a) g0 g1 W R) : Ret (m >>= f) g0 g W R := by
  obtain ⟨a, g1, e1, K1, l1, q1⟩ := hm
  obtain ⟨b, g2, e2, K2, l2, q2⟩ := hf a g1 K1 l1 q1
  refine ⟨b, g2, ?_, K2, Nat.le_trans l1 l2, q2⟩
  show (m g).bind (fun p => f p.1 p.2) = some (b, g2)
  rw [e1]; exact e2

theorem Ret.post {α : Type} {m : CM TM α} {g0 g : Gen TM} {W : List Nat} {Q Q' : α → Gen TM → Prop}
    (h : Ret m g0 g W Q) (hq : ∀ a g', g.re ≤ g'.re → Q a g' → Q' a g') : Ret m g0 g W Q' := by
  obtain ⟨a, g1, e1, K1, l1, q1⟩ := h
  exact ⟨a, g1, e1, K1, l1, hq a g1 l1 q1⟩

theorem Ret.wide {α : Type} {m : CM TM α} {g0 g : Gen TM} {W W' : List Nat} {Q : α → Gen TM → Prop}
    (h : Ret m g0 g W Q) (hW : ∀ x ∈ W, x ∈ W') : Ret m g0 g W' Q := by
  obtain ⟨a, g1, e1, K1, l1, q1⟩ := h
  exact ⟨a, g1, e1, K1.mono hW, l1, q1⟩

/-- A step that returns and writes `re-gen` only. -/
theorem Ret.ofRe {α : Type} {m : CM TM α} {g0 g g' : Gen TM} {W : List Nat} (K : Keep g0 g W) {a : α}
    (h : m g = some (a, g')) (h1 : g' = { g with re := g'.re }) (h2 : g.re ≤ g'.re) {Q : α → Gen TM → Prop}
    (hQ : Q a g') : Ret m g0 g W Q := ⟨a, g', h, K.reOnly h1 h2, h2, hQ⟩

theorem Ret.re {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) :
    Ret (Comp.re : CM TM Nat) g0 g W (fun a g' => a = g.re ∧ g'.re = g.re + 1) :=
  ⟨g.re, { g with re := g.re + 1 }, rfl, K.reOnly rfl (Nat.le_succ _), Nat.le_succ _, rfl, rfl⟩

theorem Ret.emit {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) (b : Blob) :
    Ret (emit b : CM TM Nat) g0 g W (fun _ g' => g'.re = g.re) := by
  refine ⟨g.bo, _, emitC_eq g b K.drop, ⟨K.drop, Nat.le_succ_of_le K.bo, K.re, fun x hx hn => ?_⟩,
    Nat.le_refl _, rfl⟩
  show HoonMap.get (HoonMap.put g.blocks g.bo b) x = _
  have := K.bo
  rw [HoonMap.get_put, ite_eq_right (by omega)]
  exact K.blk x hx hn

theorem Ret.emir {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) (R : Nat) (hR : R ∈ W) (b : Blob) :
    Ret (emir R b : CM TM Unit) g0 g W (fun _ g' => g'.re = g.re) := by
  refine ⟨(), _, emirC_eq g R b K.drop, ⟨K.drop, K.bo, K.re, fun x hx hn => ?_⟩, Nat.le_refl _, rfl⟩
  show HoonMap.get (HoonMap.put g.blocks R b) x = _
  rw [HoonMap.get_put, ite_eq_right (fun (h : x = R) => hn (h ▸ hR))]
  exact K.blk x hx hn

/-- A step returns (no frame). -/
def Ex {α : Type} (m : CM TM α) (g : Gen TM) : Prop := ∃ a g', m g = some (a, g')

theorem Ex.pure {α : Type} (a : α) (g : Gen TM) : Ex (Pure.pure a : CM TM α) g := ⟨a, g, rfl⟩

theorem Ex.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} {g : Gen TM} (hm : Ex m g)
    (hf : ∀ a g1, m g = some (a, g1) → Ex (f a) g1) : Ex (m >>= f) g := by
  obtain ⟨a, g1, e1⟩ := hm
  obtain ⟨b, g2, e2⟩ := hf a g1 e1
  refine ⟨b, g2, ?_⟩
  show (m g).bind (fun p => f p.1 p.2) = some (b, g2)
  rw [e1]; exact e2

/-! ### The cuts -/

theorem softAxes_some : ∀ (ned : Need) (axe : Nat) (m : List (Nat × Nat)), noLax ned = true →
    ∃ axs, softAxes ned axe m = some axs
  | Need.none, _, m, _ => ⟨m, rfl⟩
  | Need.this _, _, _, _ => ⟨_, rfl⟩
  | Need.pair h t, axe, m, hn => by
    simp only [noLax, Bool.and_eq_true] at hn
    obtain ⟨m1, e1⟩ := softAxes_some h (Hoon.pegF axe 2) m hn.1
    obtain ⟨m2, e2⟩ := softAxes_some t (Hoon.pegF axe 3) m1 hn.2
    exact ⟨m2, by simp [softAxes, e1, e2]⟩
  | Need.both r h t, axe, m, hn => by
    simp only [noLax, Bool.and_eq_true] at hn
    obtain ⟨m1, e1⟩ := softAxes_some h (Hoon.pegF axe 2) ((r, axe) :: m) hn.1
    obtain ⟨m2, e2⟩ := softAxes_some t (Hoon.pegF axe 3) m1 hn.2
    exact ⟨m2, by simp [softAxes, e1, e2]⟩
  | Need.lax _ _ _ _, _, _, hn => by simp [noLax] at hn

theorem mas_ne_zero : ∀ a, 2 ≤ a → mas a ≠ 0
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by simp [mas]
  | 3, _ => by simp [mas]
  | a + 4, _ => by
    have ih := mas_ne_zero ((a + 4) / 2) (by omega)
    rw [mas]
    omega
decreasing_by omega

theorem cellSure_some (sur : NeedOrd) {k : Sock} (h : k ≠ Sock.void) : ∃ b, cellSure sur k = some b := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases sur <;> cases c <;> cases d <;> exact ⟨_, rfl⟩

theorem sureAt_some : ∀ (axe : Nat) (sur : NeedOrd) (k : Sock), axe ≠ 0 → k ≠ Sock.void →
    ∃ b, sureAt axe sur k = some b := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro sur k h0 hk
    rw [sureAt]
    by_cases h1 : axe = 1
    · rw [dite_eq_left h1]; exact cellSure_some sur hk
    · rw [dite_eq_right h1, dite_eq_right h0]
      split
      · exact ih (mas axe) (mas_lt axe (by omega)) _ _ (mas_ne_zero axe (by omega)) (hed_ne_void hk)
      · exact ih (mas axe) (mas_lt axe (by omega)) _ _ (mas_ne_zero axe (by omega)) (tel_ne_void hk)

theorem softHalves_some {node pre : Nat} (h : node ≠ 0 → pre ≠ 0) :
    ∃ ph pt, softHalves node pre = some (ph, pt) ∧ (ph.1 ≠ 0 → ph.2 ≠ 0) ∧ (pt.1 ≠ 0 → pt.2 ≠ 0) := by
  unfold softHalves
  by_cases hn : node = 0
  · rw [ite_eq_left hn]; exact ⟨_, _, rfl, fun _ => Nat.one_ne_zero, fun _ => Nat.one_ne_zero⟩
  · rw [ite_eq_right hn]
    by_cases hp : pre = 1
    · rw [ite_eq_left hp]; exact ⟨_, _, rfl, fun _ => Nat.one_ne_zero, fun _ => Nat.one_ne_zero⟩
    · rw [ite_eq_right hp, ite_eq_right (h hn)]
      have hm : mas pre ≠ 0 := mas_ne_zero pre (by have := h hn; omega)
      split
      · exact ⟨_, _, rfl, fun _ => hm, fun _ => Nat.one_ne_zero⟩
      · exact ⟨_, _, rfl, fun _ => Nat.one_ne_zero, fun _ => hm⟩

/-- A cut returns where the two cuts of the halves do. -/
theorem cutGo_ex (org : Nat) (pfx : List Pole) (useH useT : Bool)
    {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM}
    (src x : Nat) (ph pt : Nat × Nat)
    (hh : ∀ s y got chk g, Ex (fh s y ph.1 ph.2 got chk) g)
    (ht : ∀ s y got chk g, Ex (ft s y pt.1 pt.2 got chk) g)
    (got : SoftGot) (chk : SoftChk) (g : Gen TM) :
    Ex (cutGo org pfx useH useT fh ft src x ph pt got chk) g := by
  have hreg : ∀ (o : Option Nat) (g : Gen TM),
      Ex (match o with | some u => Pure.pure u | Option.none => Comp.re : CM TM Nat) g := by
    intro o g
    cases o with
    | none => exact ⟨_, _, rfl⟩
    | some u => exact ⟨_, _, rfl⟩
  unfold cutGo
  refine Ex.bind (hreg _ g) (fun rh g1 _ => ?_)
  refine Ex.bind (hreg _ g1) (fun rt g2 _ => ?_)
  refine Ex.bind (hh _ _ _ _ g2) (fun r3 g3 _ => ?_)
  obtain ⟨oa, ta, got3, chk3⟩ := r3
  refine Ex.bind (ht _ _ _ _ g3) (fun r4 g4 _ => ?_)
  obtain ⟨ob, tb, got4, chk4⟩ := r4
  exact Ex.pure _ _

theorem cutGoH_ex (sur : NeedOrd) (k : Sock) (org : Nat) (pfx : List Pole) {h t : Need}
    (hh : ∀ s y node pre got chk g, (node ≠ 0 → pre ≠ 0) → Ex (softCutM sur k org s h y node pre got chk) g)
    (ht : ∀ s y node pre got chk g, (node ≠ 0 → pre ≠ 0) → Ex (softCutM sur k org s t y node pre got chk) g)
    (src x node pre : Nat) (hp : node ≠ 0 → pre ≠ 0) (got : SoftGot) (chk : SoftChk) (g : Gen TM) :
    Ex (cutGoH sur k org pfx h t src x node pre got chk) g := by
  obtain ⟨ph, pt, e, h1, h2⟩ := softHalves_some hp
  unfold cutGoH
  rw [e]
  exact cutGo_ex org pfx _ _ src x ph pt (fun s y got chk g => hh s y _ _ got chk g h1)
    (fun s y got chk g => ht s y _ _ got chk g h2) got chk g

/-- **`+soft-cut` returns**: the need holds no `%lax`, a node has a prefix that is not 0, and the sock of the
bell is not `%void`. -/
theorem softCutM_ex (sur : NeedOrd) {k : Sock} (hk : k ≠ Sock.void) (org : Nat) : ∀ (ned : Need),
    noLax ned = true → ∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g : Gen TM),
    (node ≠ 0 → pre ≠ 0) → Ex (softCutM sur k org src ned x node pre got chk) g
  | Need.none, _ => fun src x node pre got chk g _ => by
    rw [softCutM]; exact Ex.pure _ _
  | Need.lax _ _ _ _, hn => by simp [noLax] at hn
  | Need.this r, _ => fun src x node pre got chk g _ => by
    rw [softCutM]
    split
    · exact Ex.pure _ _
    · exact Ex.pure _ _
  | Need.pair h t, hn => fun src x node pre got chk g hp => by
    simp only [noLax, Bool.and_eq_true] at hn
    have IHh := softCutM_ex sur hk org h hn.1
    have IHt := softCutM_ex sur hk org t hn.2
    rw [softCutM_pair]
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [ite_eq_left htop]
      obtain ⟨b, hb⟩ := sureAt_some node sur k htop.1 hk
      rw [hb]
      cases b with
      | false => exact Ex.pure _ _
      | true => exact cutGoH_ex sur k org _ IHh IHt src x node pre hp got chk g
    · rw [ite_eq_right htop]
      exact cutGoH_ex sur k org _ IHh IHt src x node pre hp got chk g
  | Need.both r h t, hn => fun src x node pre got chk g hp => by
    simp only [noLax, Bool.and_eq_true] at hn
    have IHh := softCutM_ex sur hk org h hn.1
    have IHt := softCutM_ex sur hk org t hn.2
    rw [softCutM_both]
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [ite_eq_left htop]
      obtain ⟨b, hb⟩ := sureAt_some node sur k htop.1 hk
      rw [hb]
      cases b with
      | false => exact Ex.pure _ _
      | true => exact cutGoH_ex sur k org _ IHh IHt src x node pre hp got chk g
    · rw [ite_eq_right htop]
      exact cutGoH_ex sur k org _ IHh IHt src x node pre hp got chk g

/-- **The loop of the cuts returns.** -/
theorem softCutsM_ex (axs : List (Nat × Nat)) (sur : NeedOrd) {k : Sock} (hk : k ≠ Sock.void) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)),
    (∀ q ∈ reqs, softFits axs q.2.2.1 q.2.2.2 q.2.1 1 = some true ∧ (q.2.2.1 ≠ 0 → q.2.2.2 ≠ 0)) →
    ∀ (got : SoftGot) (chk : SoftChk) (acc : List Pole × List (Nat × Nat × Need)) (g : Gen TM),
    Ex (softCutsM axs sur k reqs got chk acc) g
  | [], _ => fun got chk acc g => by rw [softCutsM]; exact Ex.pure _ _
  | (src, ned, node, pre) :: rest, hq => fun got chk acc g => by
    obtain ⟨hf, hp⟩ := hq _ List.mem_cons_self
    have hf' : softFits axs node pre ned 1 = some true := hf
    rw [softCutsM, hf']
    refine Ex.bind ⟨g, g, rfl⟩ (fun g1 g2 _ => ?_)
    refine Ex.bind (softCutM_ex sur hk _ ned (softFits_noLax axs node pre ned 1 hf') src 1 node pre got chk g2 hp)
      (fun r g3 _ => ?_)
    obtain ⟨o, t, got1, chk1⟩ := r
    exact softCutsM_ex axs sur hk rest (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) got1 chk1 _ g3

/-! ### `+soft-cons` and the walks -/

theorem bindC_eq {α β : Type} {x : CM TM α} {f : α → CM TM β} {g g1 : Gen TM} {a : α} (h : x g = some (a, g1)) :
    (x >>= f) g = f a g1 := by
  show (x g).bind (fun p => f p.1 p.2) = f a g1
  rw [h]; rfl

/-- **`+soft-cons` returns**, and every walk it asks for has a need with no `%lax` and a sock that is not
`%void`. -/
theorem softConsM_ex (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock) (g : Gen TM),
    noLax ned = true → k ≠ Sock.void →
    ∃ wal kon rub g', softConsM tom ned axe k g = some ((wal, kon, rub), g') ∧
      ∀ j ∈ wal, noLax j.2.1 = true ∧ j.2.2.1 ≠ Sock.void
  | ned, axe, k, g, hn, hk => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def]; simp only [hl]
      split
      · exact ⟨_, _, _, _, rfl, fun j hj => by rw [List.mem_singleton.1 hj]; exact ⟨hn, hk⟩⟩
      · exact ⟨_, _, _, _, rfl, fun j hj => by cases hj⟩
    | none =>
      match ned, hn with
      | Need.this r, _ =>
        rw [softConsM.eq_def]; simp only [hl]
        exact ⟨_, _, _, _, rfl, fun j hj => by cases hj⟩
      | Need.both r _ _, _ =>
        rw [softConsM.eq_def]; simp only [hl]
        exact ⟨_, _, _, _, rfl, fun j hj => by cases hj⟩
      | Need.lax _ _ _ _, hn => simp [noLax] at hn
      | Need.none, _ =>
        rw [softConsM.eq_def]; simp only [hl]
        cases k with
        | void => exact absurd rfl hk
        | mk c d => exact ⟨_, _, _, _, rfl, fun j hj => by cases hj⟩
      | Need.pair h t, hn =>
        simp only [noLax, Bool.and_eq_true] at hn
        obtain ⟨wh, oh, rh, g1, e1, f1⟩ := softConsM_ex tom h (Hoon.pegF axe 2) (So.hed k) g hn.1 (hed_ne_void hk)
        obtain ⟨wt, ot, rt, g2, e2, f2⟩ := softConsM_ex tom t (Hoon.pegF axe 3) (So.tel k) g1 hn.2 (tel_ne_void hk)
        rw [softConsM.eq_def]; simp only [hl]
        refine ⟨wh ++ wt, _, _, _, (bindC_eq e1).trans ((bindC_eq e2).trans rfl), fun j hj => ?_⟩
        exact (List.mem_append.1 hj).elim (f1 j) (f2 j)

theorem Ret.reIf {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) (c : Bool) (x : Nat) :
    Ret (if c = true then Comp.re else Pure.pure x : CM TM Nat) g0 g W (fun _ _ => True) := by
  cases c with
  | true => exact (Ret.re K).post (fun _ _ _ _ => trivial)
  | false => exact Ret.pure K _ trivial

/-- **`+soft-walk-emit` returns.** -/
theorem softWalkM_ret {g0 : Gen TM} {W : List Nat} : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat)
    (g : Gen TM), Keep g0 g W → noLax ned = true → k ≠ Sock.void →
    Ret (softWalkM src ned k res nxt : CM TM Nat) g0 g W (fun _ _ => True) := by
  intro ned
  induction ned with
  | none =>
    intro src k res nxt g K hn hk; unfold Comp.softWalkM
    split
    · exact Ret.pure K _ trivial
    · split
      · split
        · exact (Ret.emit K _).post (fun _ _ _ _ => trivial)
        · exact absurd rfl hk
      · rename_i heq; cases heq
      · rename_i hx _; exact (hx rfl).elim
  | lax _ _ _ _ => intro src k res nxt g K hn hk; simp [noLax] at hn
  | this r =>
    intro src k res nxt g K hn hk; unfold Comp.softWalkM
    split
    · exact Ret.pure K _ trivial
    · rename_i hc; simp [needHasNone] at hc
  | both r h t _ _ =>
    intro src k res nxt g K hn hk; unfold Comp.softWalkM
    split
    · exact Ret.pure K _ trivial
    · rename_i hc; simp [needHasNone] at hc
  | pair h t ihh iht =>
    intro src k res nxt g K hn hk; unfold Comp.softWalkM
    simp only [noLax, Bool.and_eq_true] at hn
    split
    · exact Ret.pure K _ trivial
    · split
      · rename_i heq; cases heq
      · rename_i h' t' heq
        cases heq
        refine Ret.bind (Ret.emit K _) (fun mer g1 K1 _ _ => ?_)
        refine Ret.bind (Ret.emit K1 _) (fun atm g2 K2 _ _ => ?_)
        refine Ret.bind (Ret.re K2) (fun rh g3 K3 _ _ => ?_)
        refine Ret.bind (Ret.re K3) (fun rt g4 K4 _ _ => ?_)
        refine Ret.bind (Ret.reIf K4 _ _) (fun ph g5 K5 _ _ => ?_)
        refine Ret.bind (Ret.reIf K5 _ _) (fun pt g6 K6 _ _ => ?_)
        refine Ret.bind (Ret.re K6) (fun c g7 K7 _ _ => ?_)
        refine Ret.bind (Ret.emit K7 _) (fun con g8 K8 _ _ => ?_)
        refine Ret.bind (iht _ _ _ _ g8 K8 hn.2 (tel_ne_void hk)) (fun wt g9 K9 _ _ => ?_)
        refine Ret.bind (ihh _ _ _ _ g9 K9 hn.1 (hed_ne_void hk)) (fun wh g10 K10 _ _ => ?_)
        refine Ret.bind (Ret.emit K10 _) (fun cel g11 K11 _ _ => ?_)
        exact (Ret.emit K11 _).post (fun _ _ _ _ => trivial)
      · rename_i hx; exact (hx _ _ rfl).elim

/-- **`+soft-walks` returns.** -/
theorem softWalksM_ret {g0 : Gen TM} {W : List Nat} : ∀ (wal : List SoftWalk) (nxt : Nat) (g : Gen TM),
    Keep g0 g W → (∀ j ∈ wal, noLax j.2.1 = true ∧ j.2.2.1 ≠ Sock.void) →
    Ret (softWalksM wal nxt : CM TM Nat) g0 g W (fun _ _ => True) := by
  intro wal
  induction wal with
  | nil => intro nxt g K _; exact Ret.pure K _ trivial
  | cons j wal ih =>
    intro nxt g K hw
    show Ret (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal)) _ _ _ _
    rw [List.foldrM_cons]
    refine Ret.bind (ih nxt g K (fun j' hj' => hw j' (List.mem_cons_of_mem _ hj'))) (fun n g1 K1 _ _ => ?_)
    exact softWalkM_ret _ _ _ _ _ g1 K1 (hw j List.mem_cons_self).1 (hw j List.mem_cons_self).2

/-! ### The tries -/

/-- The normal form of a shape: no `%pair` and no `%both` of two `%none`s. -/
def OrdN : NeedOrd → Prop
  | NeedOrd.pair p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ OrdN p ∧ OrdN q
  | NeedOrd.both p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ OrdN p ∧ OrdN q
  | NeedOrd.lax p q => OrdN p ∧ OrdN q
  | _ => True

theorem needToOrd_none {n : Need} (h : needToOrd n = NeedOrd.none) : n = Need.none := by
  cases n <;> simp [needToOrd] at h ⊢

theorem NormT.ord : ∀ {n : Need}, NormT n → OrdN (needToOrd n)
  | Need.none, _ => trivial
  | Need.this _, _ => trivial
  | Need.pair p q, h => ⟨fun hc => h.1 ⟨needToOrd_none hc.1, needToOrd_none hc.2⟩, NormT.ord h.2.1, NormT.ord h.2.2⟩
  | Need.both _ p q, h => ⟨fun hc => h.1 ⟨needToOrd_none hc.1, needToOrd_none hc.2⟩, NormT.ord h.2.1, NormT.ord h.2.2⟩
  | Need.lax _ _ p q, h => ⟨NormT.ord h.1, NormT.ord h.2⟩

/-- **`+need-ord-alloc-regs` returns** on a normal shape. -/
theorem alloc_ex : ∀ (lo : NeedOrd) (g : Gen TM), OrdN lo → Ex (needOrdAllocRegs lo : CM TM Need) g
  | NeedOrd.none, g, _ => by rw [needOrdAllocRegs]; exact Ex.pure _ _
  | NeedOrd.this, g, _ => ⟨_, _, rfl⟩
  | NeedOrd.pair p q, g, h => by
    rw [needOrdAllocRegs]
    refine Ex.bind (alloc_ex p g h.2.1) (fun hN g1 e1 => ?_)
    refine Ex.bind (alloc_ex q g1 h.2.2) (fun tN g2 e2 => ?_)
    have a1 := (alloc_sem p g g1 hN e1).2.2.2.2.1
    have a2 := (alloc_sem q g1 g2 tN e2).2.2.2.2.1
    rw [ite_eq_right (fun hc => h.1 ⟨by rw [← a1, hc.1]; rfl, by rw [← a2, hc.2]; rfl⟩)]
    exact Ex.pure _ _
  | NeedOrd.both p q, g, h => by
    rw [needOrdAllocRegs]
    refine Ex.bind ⟨_, _, rfl⟩ (fun r g0 _ => ?_)
    refine Ex.bind (alloc_ex p g0 h.2.1) (fun hN g1 e1 => ?_)
    refine Ex.bind (alloc_ex q g1 h.2.2) (fun tN g2 e2 => ?_)
    have a1 := (alloc_sem p g0 g1 hN e1).2.2.2.2.1
    have a2 := (alloc_sem q g1 g2 tN e2).2.2.2.2.1
    rw [ite_eq_right (fun hc => h.1 ⟨by rw [← a1, hc.1]; rfl, by rw [← a2, hc.2]; rfl⟩)]
    exact Ex.pure _ _
  | NeedOrd.lax p q, g, h => by
    rw [needOrdAllocRegs]
    refine Ex.bind ⟨_, _, rfl⟩ (fun r0 g0 _ => ?_)
    refine Ex.bind ⟨_, _, rfl⟩ (fun r g0' _ => ?_)
    refine Ex.bind (alloc_ex p g0' h.1) (fun hN g1 e1 => ?_)
    refine Ex.bind (alloc_ex q g1 h.2) (fun tN g2 e2 => ?_)
    exact Ex.pure _ _

/-- **`+mono-try-call` returns**: the need holds no `%lax`, its registers are below `re-gen`, and the register
taken apart is none of them (or the need is a `%pair`: only a `%this` and a `%both` move it whole). -/
theorem monoTryLoop_ret {g0 : Gen TM} {W : List Nat} (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g : Gen TM),
    Keep g0 g W → noLax ned = true → (∀ x ∈ flattenNeed ned, x < g.re) →
    (r ∉ flattenNeed ned ∨ ∃ h t, ned = Need.pair h t) →
    Ret (monoTryLoop fail ned r o : CM TM Nat) g0 g W (fun _ _ => True) := by
  intro ned
  induction ned with
  | none => intro r o g K _ _ _; rw [monoTryLoop]; exact Ret.pure K _ trivial
  | lax _ _ _ _ => intro r o g K hn _ _; simp [noLax] at hn
  | this rn =>
    intro r o g K _ _ hr
    have hne : r ≠ rn := by
      rcases hr with hr | ⟨h, t, e⟩
      · exact fun e => hr (by simp [flattenNeed, e])
      · cases e
    rw [monoTryLoop, ite_eq_right hne]
    exact (Ret.emit K _).post (fun _ _ _ _ => trivial)
  | pair h t ihh iht =>
    intro r o g K hn hlt _
    simp only [noLax, Bool.and_eq_true] at hn
    rw [monoTryLoop]
    refine Ret.bind (Ret.re K) (fun rt g1 K1 _ q1 => ?_)
    refine Ret.bind (Ret.re K1) (fun rh g2 K2 _ q2 => ?_)
    obtain ⟨e1, e1'⟩ := q1
    obtain ⟨e2, e2'⟩ := q2
    have ht' : ∀ x ∈ flattenNeed t, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
    have hh' : ∀ x ∈ flattenNeed h, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
    refine Ret.bind (iht rt o g2 K2 hn.2 (fun x hx => by have := ht' x hx; omega)
      (Or.inl (fun hx => by have := ht' rt hx; omega))) (fun ot g3 K3 l3 _ => ?_)
    refine Ret.bind (ihh rh ot g3 K3 hn.1 (fun x hx => by have := hh' x hx; omega)
      (Or.inl (fun hx => by have := hh' rh hx; omega))) (fun oh g4 K4 _ _ => ?_)
    refine Ret.bind (Ret.emit K4 _) (fun os g5 K5 _ _ => ?_)
    exact (Ret.emit K5 _).post (fun _ _ _ _ => trivial)
  | both rn h t ihh iht =>
    intro r o g K hn hlt hr
    simp only [noLax, Bool.and_eq_true] at hn
    have hne : r ≠ rn := by
      rcases hr with hr | ⟨h', t', e⟩
      · exact fun e => hr (by simp [flattenNeed, e])
      · cases e
    rw [monoTryLoop]
    refine Ret.bind (Ret.re K) (fun rt g1 K1 _ q1 => ?_)
    refine Ret.bind (Ret.re K1) (fun rh g2 K2 _ q2 => ?_)
    obtain ⟨e1, e1'⟩ := q1
    obtain ⟨e2, e2'⟩ := q2
    have ht' : ∀ x ∈ flattenNeed t, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
    have hh' : ∀ x ∈ flattenNeed h, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
    refine Ret.bind (iht rt o g2 K2 hn.2 (fun x hx => by have := ht' x hx; omega)
      (Or.inl (fun hx => by have := ht' rt hx; omega))) (fun ot g3 K3 l3 _ => ?_)
    refine Ret.bind (ihh rh ot g3 K3 hn.1 (fun x hx => by have := hh' x hx; omega)
      (Or.inl (fun hx => by have := hh' rh hx; omega))) (fun oh g4 K4 _ _ => ?_)
    rw [ite_eq_right hne]
    refine Ret.bind (Ret.emit K4 _) (fun os g5 K5 _ _ => ?_)
    exact (Ret.emit K5 _).post (fun _ _ _ _ => trivial)

/-- **`+soft-try` returns**: the need of the try is a `%pair` with no `%lax`, of a normal shape. -/
theorem softTry_ret {g0 : Gen TM} {W : List Nat} (src : Nat) {ned : Need} (pre f nxt : Nat) {g : Gen TM}
    (K : Keep g0 g W) (hn : noLax ned = true) (ho : OrdN (needToOrd ned)) (hp : ∃ h t, ned = Need.pair h t) :
    Ret (softTry src ned pre f nxt : CM TM Nat) g0 g W (fun _ _ => True) := by
  unfold Comp.softTry
  refine Ret.bind (Ret.emit K _) (fun merge g1 K1 _ _ => ?_)
  obtain ⟨tem, g2, e2⟩ := alloc_ex (needToOrd ned) g1 ho
  obtain ⟨a1, a2, _, a4, a5, _⟩ := alloc_sem _ g1 g2 tem e2
  refine Ret.bind (Ret.ofRe K1 e2 a1 a2 (Q := fun t g' => t = tem ∧ g' = g2) ⟨rfl, rfl⟩) (fun tem' g2' K2 _ q => ?_)
  obtain ⟨rfl, rfl⟩ := q
  refine Ret.bind (Ret.emit K2 _) (fun good g3 K3 _ q3 => ?_)
  refine Ret.bind (Ret.re K3) (fun zero g4 K4 _ q4 => ?_)
  refine Ret.bind (Ret.re K4) (fun one g5 K5 _ q5 => ?_)
  refine Ret.bind (Ret.emit K5 _) (fun bad g6 K6 _ q6 => ?_)
  refine monoTryLoop_ret bad tem' src good g6 K6 ?_ (fun x hx => ?_) ?_
  · rw [noLax_ord, a5, ← noLax_ord]; exact hn
  · have := (a4 x hx).2
    have := q4.2
    have := q5.2
    omega
  · obtain ⟨h, t, rfl⟩ := hp
    cases tem' <;> simp [needToOrd] at a5
    exact Or.inr ⟨_, _, rfl⟩

theorem softFlagLoop_ret {g0 : Gen TM} {W : List Nat} (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need))
    (fla : List Nat) (nxt : Nat) (g : Gen TM), Keep g0 g W → fla.length = tops.length →
    (∀ q ∈ tops, noLax q.2.2 = true ∧ OrdN (needToOrd q.2.2) ∧ ∃ h t, q.2.2 = Need.pair h t) →
    Ret (softFlagLoop f0 tops fla nxt : CM TM (Nat × Nat)) g0 g W (fun _ _ => True) := by
  intro tops
  induction tops with
  | nil => intro fla nxt g K _ _; unfold Comp.softFlagLoop; exact Ret.pure K _ trivial
  | cons q tops ih =>
    intro fla nxt g K hl hq
    obtain ⟨a, r, ned⟩ := q
    cases fla with
    | nil => simp at hl
    | cons fl fla =>
      unfold Comp.softFlagLoop
      obtain ⟨h1, h2, h3⟩ := hq _ List.mem_cons_self
      refine Ret.bind (softTry_ret r _ fl nxt K h1 h2 h3) (fun n g1 K1 _ _ => ?_)
      refine Ret.bind (ih fla n g1 K1 (by simpa using hl) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')))
        (fun p g2 K2 _ _ => ?_)
      obtain ⟨fir, x⟩ := p
      exact Ret.pure K2 _ trivial

theorem reN_ex : ∀ (n : Nat) (g : Gen TM), Ex (reN n : CM TM (List Nat)) g
  | 0, g => ⟨[], g, rfl⟩
  | n + 1, g => by
    rw [reN]
    refine Ex.bind ⟨_, _, rfl⟩ (fun r g1 _ => ?_)
    refine Ex.bind (reN_ex n g1) (fun rest g2 _ => ?_)
    exact Ex.pure _ _

/-- **`flag` returns**: `head` and `last` are in the frame's set. -/
theorem softFlag_ret {g0 : Gen TM} {W : List Nat} (s : SoftCall) (ops : List Pole)
    (tries : List (Nat × Nat × Need)) (ht lt : Jmp) (fail : Nat) {g : Gen TM} (K : Keep g0 g W)
    (hh : s.head ∈ W) (hl : s.last ∈ W)
    (hq : ∀ q ∈ tries, noLax q.2.2 = true ∧ OrdN (needToOrd q.2.2) ∧ ∃ h t, q.2.2 = Need.pair h t) :
    Ret (softFlag s ops tries ht lt fail : CM TM Nat) g0 g W (fun _ _ => True) := by
  unfold Comp.softFlag
  refine Ret.bind (Ret.re K) (fun f0 g1 K1 _ _ => ?_)
  obtain ⟨fla, g2, e2⟩ := reN_ex tries.length g1
  obtain ⟨a1, a2⟩ := reN_spec _ g1 g2 fla e2
  refine Ret.bind (Ret.ofRe K1 e2 (by rw [a1]) (by rw [a1]; exact Nat.le_add_right _ _)
    (Q := fun l _ => l = fla) rfl) (fun fla' g2' K2 _ q => ?_)
  subst q
  refine Ret.bind (softFlagLoop_ret f0 tries.reverse fla'.reverse ht.there g2' K2 (by rw [a2]; simp)
    (fun q hq' => hq q (List.mem_reverse.1 hq'))) (fun p g3 K3 _ _ => ?_)
  obtain ⟨first, f⟩ := p
  refine Ret.bind (Ret.emir K3 _ hh _) (fun _ g4 K4 _ _ => ?_)
  refine Ret.bind (Ret.emir K4 _ hl _) (fun _ g5 K5 _ _ => ?_)
  exact Ret.pure K5 _ trivial

/-! ### `+soft-free` -/

theorem softFreeF_bond {blocks : TM Blob} {las o : Nat} {dfn : List Nat} {b : Blob}
    (hb : HoonMap.get blocks o = some b) (hf : b.fin = Termin.hop (jmp0 las)) (n : Nat) :
    ∃ r, softFreeF blocks las dfn (n + 3) [o] [] = some r := by
  by_cases h : o = las
  · exact ⟨true, by simp [softFreeF, h]⟩
  · by_cases hb2 : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = true
    · exact ⟨false, by simp [softFreeF, h, hb, hb2]⟩
    · exact ⟨true, by simp [softFreeF, h, hb, hb2, hf, finNext, jmp0]⟩

theorem softFuel_ge {bs : TM Blob} {o : Nat} {b : Blob} (hb : HoonMap.get bs o = some b) :
    ∃ n, softFuel bs = n + 3 := by
  have hm : o ∈ HoonMapKeys.keys bs := (HoonMapKeys.mem_keys bs o).2 (by rw [hb]; rfl)
  have hl := List.length_pos_of_mem hm
  exact ⟨2 * (HoonMapKeys.keys bs).length - 1, by unfold softFuel; omega⟩

/-! ### The registers of a shape, `+conv`, `+soft-back` -/

theorem Ret.retsRegs {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) (ret : Rets) :
    Ret (retsRegs ret : CM TM (List Nat)) g0 g W (fun v _ => v.length = ret.size) :=
  Ret.ofRe K (regsN_eq ret.size g) rfl (Nat.le_add_right _ _) List.length_range'

theorem Ret.lest {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) {v : List Nat} (hv : v ≠ []) :
    Ret (lest v : CM TM (Nat × List Nat)) g0 g W (fun _ _ => True) := by
  cases v with
  | nil => exact absurd rfl hv
  | cons r rs => exact Ret.pure K _ trivial

/-- **`+conv` returns** on as many registers as the shape has. -/
theorem Ret.conv {g0 : Gen TM} {W : List Nat} : ∀ (ret : Rets) (r : Nat) (v : List Nat) (g : Gen TM),
    Keep g0 g W → v.length = ret.size → Ret (conv r ret v : CM TM (List Pole)) g0 g W (fun _ _ => True)
  | Rets.one, r, v, g, K, hl => by
    cases v with
    | nil => simp [Rets.size] at hl
    | cons x xs => exact Ret.pure K _ trivial
  | Rets.pair p q, r, v, g, K, hl => by
    have hl' : v.length = p.size + q.size := hl
    rw [Comp.conv]
    refine Ret.bind (Ret.re K) (fun h g1 K1 _ _ => ?_)
    refine Ret.bind (Ret.re K1) (fun t g2 K2 _ _ => ?_)
    refine Ret.bind (Ret.conv p h (v.take p.size) g2 K2 (by rw [List.length_take]; omega))
      (fun op g3 K3 _ _ => ?_)
    refine Ret.bind (Ret.conv q t (v.drop p.size) g3 K3 (by rw [List.length_drop]; omega))
      (fun oq g4 K4 _ _ => ?_)
    exact Ret.pure K4 _ trivial

theorem movsOf_some : ∀ (as bs : List Nat), as.length ≤ bs.length → ∃ l, movsOf as bs = some l
  | [], _, _ => ⟨[], rfl⟩
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    obtain ⟨l, hl⟩ := movsOf_some as bs (by simpa using h)
    exact ⟨Pole.mov a b :: l, by simp [movsOf, hl]⟩

/-- **`+soft-back` returns.** -/
theorem softBack_ret {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) (mine : Rets) (kon : List Pole) (b : Bell)
    (rin : Option Ring) (rub : Nat) : Ret (softBack mine kon b rin rub : CM TM Nat) g0 g W (fun _ _ => True) := by
  cases mine with
  | one => exact (Ret.emit K _).post (fun _ _ _ _ => trivial)
  | pair p q =>
    rw [softBack]
    refine Ret.bind (Ret.re K) (fun w g1 K1 _ _ => ?_)
    refine Ret.bind (Ret.retsRegs K1 (Rets.pair p q)) (fun v g2 K2 _ hv => ?_)
    have hpos := rets_size_pos (Rets.pair p q)
    refine Ret.bind (Ret.lest K2 (fun h => by rw [h] at hv; simp at hv; omega)) (fun _ g3 K3 _ _ => ?_)
    refine Ret.bind (Ret.conv (Rets.pair p q) w v g3 K3 hv) (fun ops g4 K4 _ _ => ?_)
    exact (Ret.emit K4 _).post (fun _ _ _ _ => trivial)

/-! ### The lemmas, second part: a step in a smaller set, reads -/

/-- `Ret.bind` with the step in one set and the rest in another: the rest gets the frame of the step's set. -/
theorem Ret.bindW {α β : Type} {m : CM TM α} {f : α → CM TM β} {g0 g : Gen TM} {W W' : List Nat}
    {Q : α → Gen TM → Prop} {R : β → Gen TM → Prop} (hm : Ret m g0 g W Q)
    (hf : ∀ a g1, Keep g0 g1 W → g.re ≤ g1.re → Q a g1 → Ret (f a) g0 g1 W' R) : Ret (m >>= f) g0 g W' R := by
  obtain ⟨a, g1, e1, K1, l1, q1⟩ := hm
  obtain ⟨b, g2, e2, K2, l2, q2⟩ := hf a g1 K1 l1 q1
  refine ⟨b, g2, ?_, K2, Nat.le_trans l1 l2, q2⟩
  show (m g).bind (fun p => f p.1 p.2) = some (b, g2)
  rw [e1]; exact e2

/-- A step whose result is known. -/
theorem Ret.step {α β : Type} {x : CM TM α} {f : α → CM TM β} {g0 g g1 : Gen TM} {W : List Nat}
    {R : β → Gen TM → Prop} {a : α} (h : x g = some (a, g1)) (hre : g.re ≤ g1.re) (hf : Ret (f a) g0 g1 W R) :
    Ret (x >>= f) g0 g W R := by
  obtain ⟨b, g2, e2, K2, l2, q2⟩ := hf
  exact ⟨b, g2, (bindC_eq h).trans e2, K2, Nat.le_trans hre l2, q2⟩

/-- A block of the first state that the frame keeps is read as it was. -/
theorem Ret.blobAt {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) {x : Nat} {b : Blob} (hx : x < g0.bo)
    (hW : x ∉ W) (hb : HoonMap.get g0.blocks x = some b) :
    Ret (blobAt x : CM TM Blob) g0 g W (fun a g' => a = b ∧ g' = g) := by
  refine ⟨b, g, ?_, K, Nat.le_refl _, rfl, rfl⟩
  show (HoonMap.get g.blocks x).map (fun b => (b, g)) = some (b, g)
  rw [K.blk x hx hW, hb]; rfl

theorem Ret.get {g0 g : Gen TM} {W : List Nat} (K : Keep g0 g W) :
    Ret (get : CM TM (Gen TM)) g0 g W (fun a g' => a = g ∧ g' = g) :=
  ⟨g, g, rfl, K, Nat.le_refl _, rfl, rfl⟩

/-! ### The tries of the tops -/

/-- A property of needs that goes from a `%pair` and from a `%both` to the two halves holds of every part that the
cut of a need with it hands on. -/
theorem cutTops_all (sur : NeedOrd) (k : Sock) (Pr : Need → Prop)
    (hp : ∀ h t, Pr (Need.pair h t) → Pr h ∧ Pr t) (hb : ∀ r h t, Pr (Need.both r h t) → Pr h ∧ Pr t) :
    ∀ (ned : Need) (node pre : Nat), Pr ned → ∀ p ∈ cutTops sur k ned node pre, Pr p.2
  | Need.none, node, pre => fun _ p hp' => by rw [cutTops] at hp'; cases hp'
  | Need.lax _ _ _ _, node, pre => fun _ p hp' => by rw [cutTops] at hp'; cases hp'
  | Need.this r, node, pre => fun h0 p hp' => by
    rw [cutTops] at hp'
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [ite_eq_left htop] at hp'; rw [List.mem_singleton.1 hp']; exact h0
    · rw [ite_eq_right htop] at hp'; cases hp'
  | Need.pair h t, node, pre => fun h0 p hp' => by
    rw [cutTops] at hp'
    by_cases htop : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · rw [ite_eq_left htop] at hp'; rw [List.mem_singleton.1 hp']; exact h0
    · rw [ite_eq_right htop] at hp'
      rcases List.mem_append.1 hp' with h1 | h1
      · exact cutTops_all sur k Pr hp hb h _ _ (hp h t h0).1 p h1
      · exact cutTops_all sur k Pr hp hb t _ _ (hp h t h0).2 p h1
  | Need.both r h t, node, pre => fun h0 p hp' => by
    rw [cutTops] at hp'
    by_cases htop : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · rw [ite_eq_left htop] at hp'; rw [List.mem_singleton.1 hp']; exact h0
    · rw [ite_eq_right htop] at hp'
      rcases List.mem_append.1 hp' with h1 | h1
      · exact cutTops_all sur k Pr hp hb h _ _ (hb r h t h0).1 p h1
      · exact cutTops_all sur k Pr hp hb t _ _ (hb r h t h0).2 p h1

/-- **The tries of `+soft-emit`**: the need of each is a `%pair` with no `%lax`, of a normal shape, and names
registers below the first `re-gen`. -/
theorem tries_facts {g : Gen TM} {o : Nat} {e : SoftCall} (H : RetPre g o e) {axs : List (Nat × Nat)}
    (hax : softAxes e.ned 1 [] = some axs) {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g = some ((opsC, topsC), g1)) :
    ∀ q ∈ softTriesP topsC, noLax q.2.2 = true ∧ OrdN (needToOrd q.2.2) ∧ (∃ h t, q.2.2 = Need.pair h t) ∧
      ∀ x ∈ flattenNeed q.2.2, x < g.re := by
  intro q hq
  rw [softTriesP_eq] at hq
  obtain ⟨t0, ht0, e0⟩ := List.mem_filterMap.1 hq
  obtain ⟨a0, r0, n0⟩ := t0
  have hT := softCutsM_tops axs e.sur e.b.less e.req.reverse [] [] ([], []) g g1 opsC topsC hc
  have hm : (a0, n0) ∈ e.req.reverse.flatMap (reqTops e.sur e.b.less) := by
    have hm' : (a0, n0) ∈ topsC.map fun t => (t.1, t.2.2) := List.mem_map.2 ⟨(a0, r0, n0), ht0, rfl⟩
    rw [hT] at hm'
    simpa using hm'
  obtain ⟨rq, hrq, hin⟩ := List.mem_flatMap.1 hm
  have hrq' : rq ∈ e.req := List.mem_reverse.1 hrq
  have hP : noLax n0 = true ∧ NormT n0 ∧ ∀ x ∈ flattenNeed n0, x < g.re :=
    cutTops_all e.sur e.b.less (fun n => noLax n = true ∧ NormT n ∧ ∀ x ∈ flattenNeed n, x < g.re)
      (fun h t hh => by
        obtain ⟨a, b, c⟩ := hh
        simp only [noLax, Bool.and_eq_true] at a
        have b' : ¬(h = Need.none ∧ t = Need.none) ∧ NormT h ∧ NormT t := b
        exact ⟨⟨a.1, b'.2.1, fun x hx => c x (by simp [flattenNeed, hx])⟩,
          ⟨a.2, b'.2.2, fun x hx => c x (by simp [flattenNeed, hx])⟩⟩)
      (fun r h t hh => by
        obtain ⟨a, b, c⟩ := hh
        simp only [noLax, Bool.and_eq_true] at a
        have b' : ¬(h = Need.none ∧ t = Need.none) ∧ NormT h ∧ NormT t := b
        exact ⟨⟨a.1, b'.2.1, fun x hx => c x (by simp [flattenNeed, hx])⟩,
          ⟨a.2, b'.2.2, fun x hx => c x (by simp [flattenNeed, hx])⟩⟩)
      rq.2.1 rq.2.2.1 rq.2.2.2
      ⟨softFits_noLax axs _ _ _ _ (H.fits axs hax rq hrq'), H.norm rq hrq', H.regs rq hrq'⟩ (a0, n0) hin
  obtain ⟨p1, p2, p3⟩ := hP
  cases n0 with
  | none => simp [topTryS] at e0
  | this d => simp [topTryS] at e0
  | lax a b c d => simp [topTryS] at e0
  | pair h t =>
    have e1 : (a0, r0, Need.pair h t) = q := Option.some.inj e0
    subst e1
    exact ⟨p1, NormT.ord p2, ⟨h, t, rfl⟩, p3⟩
  | both d h t =>
    have e1 : (a0, r0, Need.pair h t) = q := Option.some.inj e0
    subst e1
    have p2' : ¬(h = Need.none ∧ t = Need.none) ∧ NormT h ∧ NormT t := p2
    refine ⟨?_, NormT.ord (n := Need.pair h t) p2', ⟨h, t, rfl⟩, fun x hx => p3 x (List.mem_cons_of_mem _ hx)⟩
    simp only [noLax, Bool.and_eq_true] at p1 ⊢
    exact p1

/-- **The free path of the tries returns** (`+mono-try-call` of each try, back to front). -/
theorem monoTries_ret {g0 : Gen TM} {W : List Nat} (fail N : Nat) : ∀ (tries : List (Nat × Nat × Need))
    (nxt : Nat) (g : Gen TM), Keep g0 g W → N ≤ g.re →
    (∀ q ∈ tries, noLax q.2.2 = true ∧ (∃ h t, q.2.2 = Need.pair h t) ∧ ∀ x ∈ flattenNeed q.2.2, x < N) →
    Ret (tries.foldlM (fun nxt (q : Nat × Nat × Need) => monoTryCall q.2.2 nxt q.2.1 fail) nxt : CM TM Nat)
      g0 g W (fun _ _ => True) := by
  intro tries
  induction tries with
  | nil => intro nxt g K _ _; exact Ret.pure K _ trivial
  | cons q tries ih =>
    intro nxt g K hN hq
    rw [List.foldlM_cons]
    obtain ⟨h1, h2, h3⟩ := hq q List.mem_cons_self
    refine Ret.bind (monoTryLoop_ret fail q.2.2 q.2.1 nxt g K h1
      (fun x hx => Nat.lt_of_lt_of_le (h3 x hx) hN) (Or.inr h2)) (fun n g1 K1 l1 _ => ?_)
    exact ih n g1 K1 (Nat.le_trans hN l1) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))

/-! ### The `%mean` branch -/

/-- **The `%mean` branch of `+soft-emit` returns**: it makes the fail block and the walks in front of it, then the
flag; it reads no block. -/
theorem softEmitMean_ret {g0 g : Gen TM} {e : SoftCall} {o : Nat} (H : RetPre g0 o e) (hk : e.kin = 2)
    (K : Keep g0 g []) (flag : Nat → CM TM Nat)
    (hflag : ∀ fail g1, Keep g0 g1 [] →
      Ret (flag fail) g0 g1 [e.head, e.last, e.plain] (fun _ _ => True))
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat)
    (hw : ∀ j ∈ wal, noLax j.2.1 = true ∧ j.2.2.1 ≠ Sock.void) :
    Ret (softEmitMean e.aux e.out flag wal kon rub : CM TM Unit) g0 g
      [e.head, e.last, e.plain] (fun _ _ => True) := by
  obtain ⟨body, haux⟩ := H.k2 hk
  rw [haux]
  unfold Comp.softEmitMean
  dsimp only
  refine Ret.bindW (Ret.emit K _) (fun fail0 g3 K3 _ _ => ?_)
  refine Ret.bindW (softWalksM_ret wal fail0 g3 K3 hw) (fun fail g4 K4 _ _ => ?_)
  refine Ret.bind (hflag fail g4 K4) (fun f g7 K7 _ _ => ?_)
  exact Ret.pure K7 _ trivial

/-! ### `+soft-emit` -/

/-- The block of the bond is none of `head`, `last`, `plain`. -/
theorem RetPre.o_ne {g : Gen TM} {o : Nat} {e : SoftCall} (H : RetPre g o e) :
    o ≠ e.head ∧ o ≠ e.last ∧ o ≠ e.plain := by
  obtain ⟨hb, hbg, hbp, hbf⟩ := H.head
  obtain ⟨bo, hbo, hbof⟩ := H.bond
  have hl := H.last
  have hne : o ≠ e.last := by
    intro h
    rw [h, hl] at hbo
    cases Option.some.inj hbo
    simp only [jmp0, Termin.hop.injEq, Jmp.mk.injEq, true_and] at hbof
    exact H.lab.2.2 (by rw [h]; exact hbof.symm)
  refine ⟨fun h => ?_, hne, H.lab.2.2⟩
  rw [h, hbg] at hbo
  cases Option.some.inj hbo
  rw [hbf] at hbof
  simp only [jmp0, Termin.hop.injEq, Jmp.mk.injEq, true_and] at hbof
  exact hne (by rw [← hbof, h])

set_option maxHeartbeats 1600000 in
/-- **(SOFT-RET), half 1: `+soft-emit` of an open call returns** from a state of `RetPre`, and it rewrites no
block below the first `bo-gen` but `head`, `last`, `plain` and the epilogue of the record. -/
theorem softEmit_ret {g : Gen TM} {o : Nat} {e : SoftCall} (H : RetPre g o e) :
    Ret (softEmit mine o e : CM TM Unit) g g [e.head, e.last, e.plain]
      (fun _ _ => True) := by
  have K0 : Keep g g [] := Keep.refl H.drop []
  have hsub : ∀ x ∈ [e.head, e.last, e.plain], x ∈ [e.head, e.last, e.plain] := fun x hx => hx
  unfold Comp.softEmit
  split
  · exact Ret.pure (K0.mono (fun _ h => by cases h)) _ trivial
  · obtain ⟨axs, hax⟩ := softAxes_some e.ned 1 [] H.nolax
    rw [hax]
    dsimp only
    -- the cuts
    obtain ⟨⟨opsC, topsC⟩, g1, hc⟩ := softCutsM_ex axs e.sur H.bell e.req.reverse
      (fun q hq => ⟨H.fits axs hax q (List.mem_reverse.1 hq), H.pre q (List.mem_reverse.1 hq)⟩) [] [] ([], []) g
    obtain ⟨c1, c2, -, -⟩ := cuts_respec axs e g _ g1 hc
    have K1 : Keep g g1 [] := K0.reOnly c1 c2
    have eb : g1.blocks = g.blocks := by rw [c1]
    have hT := softCutsM_tops axs e.sur e.b.less e.req.reverse [] [] ([], []) g g1 opsC topsC hc
    have htag : tagsOnce (topsC.map fun e => e.1) = true := by
      have e1 : (topsC.map fun e => e.1) = (topsC.map fun t => (t.1, t.2.2)).map (·.1) := by
        rw [List.map_map]; rfl
      rw [e1, hT]
      simpa using H.once
    have hfacts := tries_facts H hax hc
    refine Ret.step hc c2 ?_
    dsimp only
    rw [ite_eq_right (by simp [htag])]
    -- the head
    obtain ⟨hb, hbg, hbp, hbf⟩ := H.head
    have hh : (hopOf e.head true : CM TM (Blob × Jmp)) g1 = some ((hb, jmp0 o), g1) := by
      show (HoonMap.get g1.blocks e.head).bind _ = _
      rw [eb, hbg]
      simp [hbp, hbf, jmp0]
    refine Ret.step hh (Nat.le_refl _) ?_
    dsimp only
    split
    · exact (Ret.emir (K1.mono (fun _ h => by cases h)) e.head List.mem_cons_self _).post
        (fun _ _ _ _ => trivial)
    · have hl : (hopOf e.last false : CM TM (Blob × Jmp)) g1 =
          some ((⟨[], [], Termin.hop (jmp0 e.plain)⟩, jmp0 e.plain), g1) := by
        show (HoonMap.get g1.blocks e.last).bind _ = _
        rw [eb, H.last]
        simp [jmp0]
      refine Ret.step hl (Nat.le_refl _) ?_
      dsimp only
      -- `+soft-cons`
      obtain ⟨wal, kon, rub, g2, hcons, hw⟩ := softConsM_ex
        ((topsC.map fun ((q, r, _) : Nat × Nat × Need) => (q, r)).reverse) e.ned 1 (softKno e) g1 H.nolax
        (softKno_ne_void H.bell)
      obtain ⟨d1, d2, -, -⟩ := cons_respec _ e.ned 1 (softKno e) g1 _ g2 hcons
      have K2 : Keep g g2 [] := K1.reOnly d1 d2
      refine Ret.step hcons d2 ?_
      dsimp only
      have hq3 : ∀ q ∈ softTriesP topsC,
          noLax q.2.2 = true ∧ OrdN (needToOrd q.2.2) ∧ ∃ h t, q.2.2 = Need.pair h t :=
        fun q hq => ⟨(hfacts q hq).1, (hfacts q hq).2.1, (hfacts q hq).2.2.1⟩
      split
      · rename_i hk2
        exact softEmitMean_ret H hk2 K2 _
          (fun fail g' K' => softFlag_ret e _ _ _ _ fail
            (K'.mono (fun x hx => by cases hx))
            List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hq3) wal kon rub hw
      · rename_i hk2
        refine Ret.wide ?_ hsub
        have K2p : Keep g g2 [e.plain] := K2.mono (fun _ h => by cases h)
        refine Ret.bindW (W := [e.plain]) (Q := fun _ _ => True) ?_ (fun pes g3 K3 _ _ => ?_)
        · split
          · exact softBack_ret K2p mine [] e.b e.rin rub
          · split
            · rename_i hk1 hk0
              have hpl : e.pros.length = e.ret.size := H.pros hk0
              have hpos := rets_size_pos e.ret
              refine Ret.bind (Ret.retsRegs K2p e.ret) (fun opt g3 K3 _ hopt => ?_)
              refine Ret.bind (Ret.retsRegs K3 e.ret) (fun mer g4 K4 _ hmer => ?_)
              refine Ret.bind (Ret.lest K4 (fun h => by rw [h] at hopt; simp at hopt; omega))
                (fun x g5 K5 _ _ => ?_)
              obtain ⟨o0, orest⟩ := x
              dsimp only
              obtain ⟨movs, hmovs⟩ := movsOf_some mer e.pros (by omega)
              refine Ret.bind (Q := fun _ _ => True) ⟨movs, g5, by rw [hmovs]; rfl, K5, Nat.le_refl _, trivial⟩
                (fun _ g6 K6 _ _ => ?_)
              refine Ret.bind (Ret.emit K6 _) (fun merge g7 K7 _ _ => ?_)
              refine Ret.bind (Ret.emir K7 e.plain List.mem_cons_self _) (fun _ g8 K8 _ _ => ?_)
              refine Ret.bind (Ret.re K8) (fun proPes g9 K9 _ _ => ?_)
              refine Ret.bind (Ret.retsRegs K9 e.ret) (fun pv g10 K10 _ hpv => ?_)
              refine Ret.bind (Ret.conv e.ret proPes pv g10 K10 hpv) (fun kon' g11 K11 _ _ => ?_)
              exact (Ret.emit K11 _).post (fun _ _ _ _ => trivial)
            · rename_i hk1 hk0
              have := H.kin
              omega
        · refine Ret.bindW (Ret.emit K3 _) (fun fail0 g4 K4 _ _ => ?_)
          refine Ret.bindW (softWalksM_ret wal fail0 g4 K4 hw) (fun fail g5 K5 _ _ => ?_)
          refine Ret.bindW (Ret.get K5) (fun gc g6 K6 _ q => ?_)
          obtain ⟨rfl, rfl⟩ := q
          obtain ⟨bo, hbo, hbof⟩ := H.bond
          have hbo' : HoonMap.get g6.blocks o = some bo := by
            rw [K5.blk o H.lab.1 (fun h => H.o_ne.2.2 (List.mem_singleton.1 h))]; exact hbo
          obtain ⟨n, hn⟩ := softFuel_ge hbo'
          obtain ⟨r, hr⟩ := softFreeF_bond (las := e.last)
            (dfn := ((softTriesP topsC).map fun ((_, _, n) : Nat × Nat × Need) => flattenNeed n).flatten)
            hbo' hbof n
          rw [← hn] at hr
          have K6' : Keep g g6 [e.head, e.last, e.plain] := K5.mono (fun x hx => by
            rw [List.mem_singleton.1 hx]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          rw [hr]
          cases r with
          | false =>
            dsimp only
            refine Ret.bind (softFlag_ret e _ _ _ _ fail K6' List.mem_cons_self
              (List.mem_cons_of_mem _ List.mem_cons_self) hq3) (fun _ g7 K7 _ _ => ?_)
            exact Ret.pure K7 _ trivial
          | true =>
            dsimp only
            refine Ret.bind (monoTries_ret fail g.re (softTriesP topsC) _ g6 K6' K6'.re
              (fun q hq => ⟨(hfacts q hq).1, (hfacts q hq).2.2.1, (hfacts q hq).2.2.2⟩)) (fun first g7 K7 _ _ => ?_)
            refine Ret.bind (Ret.emir K7 e.head List.mem_cons_self _) (fun _ g8 K8 _ _ => ?_)
            exact (Ret.emir K8 e.last (List.mem_cons_of_mem _ List.mem_cons_self) _).post (fun _ _ _ _ => trivial)

end Formalization.SkaModel.RunSpec
