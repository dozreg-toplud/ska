import lemmas.Glue.BakeClass
import lemmas.Ska.CompNaryTopSixR
import lemmas.Ska.CompNaryTopDone
import lemmas.Ska.CompGenPark

/-!
# The n-ary class real code reaches: `DirFrag` (track B3, 2026-12-07, LEDGER 9 M5)

Track B2 (`checks/Glue/BakeDirCheck.lean`) found that 80 of the 87 keys where the no-ring reference
answers have a DIRECT CALL, and that no n-ary class with a raw contract reaches them: `CallTreeDNB`
reads its formula constructor by constructor (the bells' formulas have `%8`, `%9` and `%6` where the
nomm has `%7`, a cons and `%6`) and has no `%6` and no `%10`.  `Frag0` (`Ska/CompGenClassS.lean`) reads
its formula through `+mink` only, so since C14 its class is a property of the NOMM alone (`Frag0B :=
pure ∧ shapeOK`, `frag0_of_annot`).  `DirFrag` is that class with the direct call added:

* `PureBut D nm`: `Nomm.pure` with one parameter, the direct calls `[2 p q bl]` (no key) that `D`
  admits; `Nomm.pure` is the instance at no call (**`pureBut_none`**).
* `DirCall lib env p q bl`: what `CallTreeDN.direct` asks of the callee and of `q`, minus what the
  annotation gives (the products of `p` fit `bl.less`, `q`'s formula returns `bl.fol`: `Annot.direct`),
  with `CalleeNec` in place of `SplitsLess`: `q` is `[1 k]`, the callee has a need, no ring, is not
  pure, is in the code table (`cod`), the call is not soft (`sof`), and the callee crashes at once,
  with the trace as it is, on a noun that fits its sock and does not split by its need (`CalleeNec`
  on `Fits bl.less`, the fact the Hoon's `sof` stands for: `+need-soft` against `+callee-sure`).
* `DirFrag lib`: `PureBut (DirCall lib env) nm`, `Frag0`'s `shapeOK` (one clause: `[7 p q]` has `p`
  of `consShape` or `q` without `%6`), nothing baked.  `Frag0B`'s nomms are in it
  (**`dirFrag_of_frag0B`**).

`SplitsLess` (every noun that fits the callee's sock splits by its need) is not asked: it fails at 35
of the 84 member keys (the need asks a cell where the sock knows nothing).  But some fact on the
callee is needed (track B4): the n-ary code computes `p` into the registers of the callee's need, so it
crashes where a product of `p` does not split, before the call, while `+mink` runs the callee there.
`env.sof` is a parameter of the model, so with `DirCall` asking only `sof = false` the class held
calls to a callee that does not crash there, and `DirFragRun` and `RawNaryD S Map lib DirFrag` were
FALSE (EXECUTED witness in `BakeDirCheck`, section `DirFrag's callee`: the callee `[1 0]` with the
need `[this this]`, the caller `[2 [0 3] [1 [1 0]]]` or the same under a `%6`, entered with the need
`this`: the code crashes on `[0 5]` and `[[0 0] 5]`, `+mink` gives `0`).  So `DirCall` asks
`CalleeNec` on the callee's sock (the run lemmas take it since B4: `jmpN_run`, `callN_run`,
`tailN_doneF`, `callLBN_runF`, `doneE_tailN`).  EXECUTED at the 84 members (`BakeDirCheck`, same
section): 134 fills of the callees' socks and 26 products of `p` do not split by the callee's need,
and on all 160 the callee crashes at once with the trace as it is.  `inFrag` at `bakeN SockB (FN15 ∪
DirFrag lib)` holds at 84 of the 87 keys as far as `dfc` decides (the syntactic part; `CalleeNec` by
the test above); 2 have a soft call (`sof`), 1 a `[7 p q]` outside `shapeOK`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp

/-- **A nomm that is pure but for the direct calls `D` admits**: `Nomm.pure` with the direct
call `[2 p q bl]` (no key) allowed where `D p q bl` holds and `p` is again of the kind (`q` is
`D`'s).  `Nomm.pure` is the instance at no call (`pureBut_none`). -/
def PureBut (D : Nomm → Nomm → Bell → Prop) : Nomm → Prop
  | Nomm.cons p q => PureBut D p ∧ PureBut D q
  | Nomm.n5 p q => PureBut D p ∧ PureBut D q
  | Nomm.n7 p q => PureBut D p ∧ PureBut D q
  | Nomm.n10 _ p q => PureBut D p ∧ PureBut D q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n3 p => PureBut D p
  | Nomm.n4 p => PureBut D p
  | Nomm.n6 c a b => PureBut D c ∧ PureBut D a ∧ PureBut D b
  | Nomm.n2 p q (some (bl, Option.none)) => PureBut D p ∧ D p q bl
  | _ => False

/-- **`Nomm.pure` is `PureBut` at no call.** -/
theorem pureBut_none : ∀ (nm : Nomm), PureBut (fun _ _ _ => False) nm ↔ nm.pure = true
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q => by
    simp only [PureBut, Nomm.pure, Bool.and_eq_true, pureBut_none p, pureBut_none q]
  | Nomm.n3 p | Nomm.n4 p => by simp only [PureBut, Nomm.pure, pureBut_none p]
  | Nomm.n6 c a b => by
    simp only [PureBut, Nomm.pure, Bool.and_eq_true, pureBut_none c, pureBut_none a, pureBut_none b, and_assoc]
  | Nomm.n0 _ | Nomm.n1 _ => by simp [PureBut, Nomm.pure]
  | Nomm.n2 p q (some (bl, Option.none)) => by simp [PureBut, Nomm.pure]
  | Nomm.n2 _ _ (some (_, some _)) | Nomm.n2 _ _ Option.none | Nomm.n11s _ _ _ | Nomm.n11d _ _ _ _
  | Nomm.n12 _ _ | Nomm.mean _ _ _ _ _ => by simp [PureBut, Nomm.pure]

/-- `PureBut` is monotone in the calls it admits. -/
theorem PureBut.mono {D D' : Nomm → Nomm → Bell → Prop} (hD : ∀ p q bl, D p q bl → D' p q bl) :
    ∀ {nm : Nomm}, PureBut D nm → PureBut D' nm
  | Nomm.cons p q, h | Nomm.n5 p q, h | Nomm.n7 p q, h | Nomm.n10 _ p q, h => ⟨h.1.mono hD, h.2.mono hD⟩
  | Nomm.n3 p, h | Nomm.n4 p, h => PureBut.mono hD (nm := p) h
  | Nomm.n6 c a b, h => ⟨h.1.mono hD, h.2.1.mono hD, h.2.2.mono hD⟩
  | Nomm.n0 _, h | Nomm.n1 _, h => trivial
  | Nomm.n2 p q (some (bl, Option.none)), h => ⟨h.1.mono hD, hD p q bl h.2⟩

/-- **A direct call `DirFrag` admits**: `q` is `[1 k]`; the callee has a need, no ring, is not
pure and is in the code table (`cod`), the call is not soft (`sof`, at every `made`), and the callee
crashes at once on a noun that fits its sock and does not split by its need (`CalleeNec`).  What
`CallTreeDN.direct` asks besides: the products of `p` fitting the callee's sock and `q`'s formula
returning the callee's formula come from the annotation (`Annot.direct`), `N bl false` from
`CalleeNeeds`; `SplitsLess` is not asked (`SplitsLess.nec` gives `CalleeNec`; see the header).
`CalleeNec` on the callee's sock is the fact the compiler rests on at a direct call (author-confirmed
2026-12-07: the subject is split by a need the callee really needs, so the callee crashes on every
subject that does not fit it); at real callees it is a premise of membership. -/
def DirCall (lib : Lib) (env : CallEnv) (p q : Nomm) (bl : Bell) : Prop :=
  (∃ k, q = Nomm.n1 k) ∧ env.ring bl = Option.none ∧ env.pure bl = false ∧ env.cod bl = some false ∧
    ∃ bNed, env.need bl = some bNed ∧ (∀ m, env.sof m p q bl bNed = false) ∧
      CalleeNec lib (SkaModel.Fits bl.less) bl bNed

/-- **The n-ary class real code reaches**: `Frag0`'s class (`pure`, `shapeOK`) with the direct calls
of `DirCall`, nothing baked. -/
def DirFrag (lib : Lib) : NaryClass := fun env _ _ _ bake nm =>
  PureBut (DirCall lib env) nm ∧ Comp.shapeOK nm = true ∧ ∀ ned, bake ned = (ned, [])

/-- **`Frag0B`'s nomms are in `DirFrag`** (nothing baked). -/
theorem dirFrag_of_frag0B {lib : Lib} {env : CallEnv} {N : Needs} {bl : Bell} {cape : Cape} {bake : BakeFn} {nm : Nomm}
    (h : Frag0B env N bl nm) (hb : ∀ ned, bake ned = (ned, [])) : DirFrag lib env N bl cape bake nm :=
  ⟨((pureBut_none nm).mpr h.1).mono (fun _ _ _ e => e.elim), h.2, hb⟩

/-! ## The raw contract (C): the new tower (track B5)

The n-ary top `Comp.finishLFC_bellContractGBN` (`Ska/CompNaryTopSixR.lean`) gives the bell contract of
`finishLFC` from the run under `%done` from `gen0` in either tower (`RunOKGF d`) with the jump at no
entry; here at `d = true`: `RunOKGD` (the class under `%done`, `DoneGS`) with the result's labels apart.
`doneGS_tailAnn` proves `DoneGS` on the members whose direct calls are all at the tail (`TailAnn`:
`frag0_all` for the pure parts, `doneGS_tailN` for the call); the rest is the named premise
`DirFragDone`, and the labels the named premise `DirFragLabs`. -/

variable {S : Type} [Comp.HoonSet S] {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]

/-- **The `q` of a direct call of `DirFrag` from the annotation**: `[1 k]` annotated at `c`, whose
products are the callee's formula (`Annot.direct`), meets `QDirect` (what `tailN_doneF` and
`callLBN_runF` ask). -/
theorem qDirect_of_annot {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {P : Noun → Prop}
    {c k : Noun} {bl : Bell} (hq : Annot lib code P c (Nomm.n1 k))
    (hret : ∀ x gul g, P x → Mink lib gul [] x c (Tone.zero g) → g = bl.fol) : QDirect lib P (Nomm.n1 k) c bl := by
  have M := minkEq_annot hok rfl hq
  have e : ∀ {s : Noun} {gul : Noun} {tm : Trace} {r : Tone}, P s → Mink lib gul tm s c r → r = Tone.zero bl.fol :=
    fun {s gul tm r} hs hm => by
      have h1 := (M s hs gul tm r).mp hm
      have h2 := hret s gul k hs ((M s hs gul [] _).mpr (by simp [toneOf, pureEval]))
      rw [h1, ← h2]; simp [toneOf, pureEval]
  refine ⟨rfl, rfl, fun hs hm => e hs ⟨_, hm⟩, fun {s gul tm} hs => ?_⟩
  have h2 := hret s gul k hs ((M s hs gul [] _).mpr (by simp [toneOf, pureEval]))
  rw [← h2]
  exact (M s hs gul tm _).mpr (by simp [toneOf, pureEval])

/-- **The members whose direct calls are all at the tail**, with their annotation: a pure nomm of
`shapeOK` (`Frag0`), `[7 p q]` with `p` pure and `shapeOK`'s clause (`p` of `consShape`, or `q`
without `%6`, here also in the subject of its call: `sixCount`), `[6 c a b]` with `c` pure, and the direct call `[2 p [1 k] bl]` of `DirCall` with `p`
pure. -/
inductive TailAnn (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | pure {P f nm} : Annot lib code P f nm → nm.pure = true → Comp.shapeOK nm = true → TailAnn lib code env P f nm
  | n7 {P b c p q} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true →
      (Comp.consShape p = true ∨ sixCount q = 0) →
      TailAnn lib code env (Img lib P b) c q → TailAnn lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n6 {P b c d p q r} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true →
      TailAnn lib code env P c q → TailAnn lib code env P d r →
      TailAnn lib code env P (n4 (A 6) b c d) (Nomm.n6 p q r)
  | call {P b c p k bl nb} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true →
      Annot lib code P c (Nomm.n1 k) → code bl = some nb →
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → SkaModel.Fits bl.less y) →
      (∀ x gul g, P x → Mink lib gul [] x c (Tone.zero g) → g = bl.fol) →
      DirCall lib env p (Nomm.n1 k) bl →
      TailAnn lib code env P (n3 (A 2) b c) (Nomm.n2 p (Nomm.n1 k) (some (bl, Option.none)))

/-- **A nomm whose direct calls are all at the tail, without annotation** (`TailAnn`'s shape
without `%6`, track B7): pure, `[7 p q]` with `p` pure, or the direct call `[2 p [1 k] b]` with `p`
pure and the callee not pure (`DirCall` gives it). -/
inductive TailCalls (env : CallEnv) : Nomm → Prop
  | pure {nm} : nm.pure = true → TailCalls env nm
  | n7 {p q} : p.pure = true → TailCalls env q → TailCalls env (Nomm.n7 p q)
  | call {p k bl} : p.pure = true → env.pure bl = false →
      TailCalls env (Nomm.n2 p (Nomm.n1 k) (some (bl, Option.none)))

/-- **A `TailAnn` member without `%6` has the shape `TailCalls`.** -/
theorem TailAnn.tailCalls {lib : Lib} {code : Bell → Option Nomm} {env : CallEnv} {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (h : TailAnn lib code env P f nm) (h6 : sixCount nm = 0) : TailCalls env nm := by
  induction h with
  | pure _ hp _ => exact .pure hp
  | n7 _ hp _ _ _ ihq =>
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    exact .n7 hp (ihq h6.2)
  | n6 => simp [sixCount] at h6
  | call _ hp _ _ _ _ _ hd => exact .call hp hd.2.2.1

/-- **A nomm of `TailCalls` without `%6` (`sixCount`: also in a call's subject, which runs under
`%next`) returns a need without entries at every goal** (track B6 on `TailAnn`, B7 without the
annotation): the pure parts by `entries_pure_any`, the call by `entries_dirN_any` (the callee is not
pure, `q` is `[1 k]`), `[7 p q]` with `q`'s need entry-free, so `p` runs under a fork-free `%next`. -/
theorem entries_tailCalls {env : CallEnv} {nm : Nomm} (h : TailCalls env nm) (h6 : sixCount nm = 0) :
    ∀ {sup : Option Nomm} {goal : CGoal S} {region : List Nat} {g0 g1 : Comp.Gen Map} {nex : Comp.NextL S},
      runLC env sup nm goal.toL region g0 = some (nex, g1) → entries nex.laz = [] := by
  induction h with
  | pure hp => exact fun hr => entries_pure_any env hp (noSix_of_sixCount _ h6) hr
  | @n7 p _ hp _ ihq =>
    intro sup goal region g0 g2 nex hr
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    rw [runLC_n7] at hr
    obtain ⟨nx, g1, h1, h2⟩ := bind_some hr
    have ex := eq_ofSure_of_entries (ihq h6.2 h1)
    have h2' : runLC env sup p (CGoal.toL (CGoal.next nx.laz.sure nx.th)) region g1 = some (nex, g2) := by
      simp only [CGoal.toL]; rw [← ex]; exact h2
    exact entries_pure_any env hp (noSix_of_sixCount _ h6.1) h2'
  | call hp hpb =>
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    exact fun hr => entries_dirN_any env hp (noSix_of_sixCount _ h6.1) hpb rfl hr

/-- **The direct calls of a `TailAnn` member read the subject at an axis**: every direct call
`[2 p q b]` on its tail has `p = [0 a]`, `a ≥ 1` (the `p` of a `%7` and a `%6` test are call-free).
EXECUTED: every one of the 102 direct calls of the 84 members (`BakeDirCheck`, section `The 12
off-tail members park`). -/
def callsAt0 : Nomm → Bool
  | Nomm.n7 _ q => callsAt0 q
  | Nomm.n6 _ a b => callsAt0 a && callsAt0 b
  | Nomm.n2 (Nomm.n0 a) _ (some _) => a != 0
  | Nomm.n2 _ _ (some _) => false
  | _ => true

/-- **A member of `TailAnn` without `%6` whose calls read the subject at an axis is in the class
at entry-free goals** (`NextGC0`, the new tower; the `%next` counterpart of `doneGS_tailAnn`): the
pure parts by `frag0_all`, `[7 p q]` by `closed0_n7` (`p` in `NextGC0` at `q`'s entry-free results,
`entries_tailCalls`), the call by `nextGC0_dirN0`.  What runs under a parked `%10` or half of a cons
in the 12 off-tail members (the `%7` chains that end in their off-tail calls). -/
theorem nextGC0_tailAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : TailAnn lib code env P f nm) (h6 : sixCount nm = 0) (h0 : callsAt0 nm = true) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  induction h with
  | pure hA hp hs => exact (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hp hs)).1
  | n7 hb hp hs _ hq ihq =>
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    exact closed0_n7 lib N env (minkC7_seven lib _ _ _)
      (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).1)
      (fun hr => entries_tailCalls (hq.tailCalls h6.2) h6.2 hr) (ihq h6.2 h0)
  | n6 => simp [sixCount] at h6
  | @call P b c p k bl nb hb hp hs hc hcode hfit hret hd =>
    obtain ⟨-, hring, hpure, -, bNed, hned, hsof, hnec⟩ := hd
    have Q := qDirect_of_annot hok hc hret
    cases p with
    | n0 a =>
      have ha : 1 ≤ a := by simp only [callsAt0, bne_iff_ne, ne_eq] at h0; omega
      intro _ _ _ _ _ _ _ G hL hr
      exact nextGC0_dirN0 (S := S) (Map := Map) lib env ha (minkEq_annot hok rfl hb) hring hned hsof
        (hcn _ _ hned) hnec hpure Q.safe hfit Q.ret Q.mink G hL hr
    | _ => simp [callsAt0] at h0

/-- **`TailAnn` is in the class under `%done`** (`DoneGS`, the new tower): `frag0_all` at the pure
parts, `cm2_done_n7` (`p` in `NextGCS` when of `consShape`, else in `NextGC0` with `q`'s need
entry-free, `entries_tailCalls`), `cm2_done_n6`, and `doneGS_tailN` at the call. -/
theorem doneGS_tailAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : TailAnn lib code env P f nm) : DoneGS S Map lib N env P f nm false := by
  induction h with
  | pure hA hp hs => exact doneGS_frag0 (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hp hs)
  | n7 hb hp hs hc hq ihq =>
    have hF := frag0_of_annot hok hb hp hs
    intro _ _ _ _ _ goal
    rcases hc with hc | hc
    · exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
        (NextGCS.to7 (nextGCS_shape (S := S) (Map := Map) lib N env hF hc) (tagCA_shape env hc)) (fun _ => trivial)
        ihq goal
    · exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
        (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env hF).1) (fun hr => entries_tailCalls (hq.tailCalls hc) hc hr) ihq
        goal
  | n6 hb hp hs _ _ iha ihb =>
    intro _ _ _ _ _ goal
    exact cm2_done_n6 (S := S) (Map := Map) lib N env (minkC6_six lib _ _ _ _) (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).2.2
      iha ihb goal
  | call hb hp hs hc hcode hfit hret hd =>
    obtain ⟨-, hring, -, -, bNed, hned, hsof, hnec⟩ := hd
    have Q := qDirect_of_annot hok hc hret
    intro _ _ _ _ _ goal
    exact doneGS_tailN (S := S) (Map := Map) lib hring hned hsof (hcn _ _ hned) hnec (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).1
      Q.safe hfit Q.ret Q.mink goal

/-- **The members that call in the head of a cons over a call-free tail** (track B9, kind 21 of
`BakeDirCheck`'s `parkSites`): `[p q]` with `p` in `TailAnn` without `%6`, its calls at an axis, and
hinted (so `+past` parks `q`'s result, `runPast`), `q` pure of `shapeOK` without `%6`.  EXECUTED
(`BakeDirCheck`, section `ConsPark`): 1 of the 84 members (member 11), none of the 72 of `TailAnn`. -/
inductive ConsPark (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | mk {P a1 a2 b p q} : TailAnn lib code env P (C a1 a2) p → sixCount p = 0 → callsAt0 p = true →
      hinted env.cod p = some true → Annot lib code P b q → q.pure = true → Comp.shapeOK q = true →
      sixCount q = 0 → ConsPark lib code env P (C (C a1 a2) b) (Nomm.cons p q)

/-- **`ConsPark` is in the class at entry-free goals** (`NextGC0`, the new tower): the cons with the
tail's result parked (`nextGC0_consPark`: the head by `nextGC0_tailAnn`, the tail by `frag0_all`, its
results entry-free by `entries_pure_any`). -/
theorem ConsPark.nextGC0 {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : ConsPark lib code env P f nm) : NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  obtain ⟨hT, h6, h0, hh, hA, hqp, hs, hq6⟩ := h
  refine nextGC0_consPark lib N env (minkCC_cons lib P ⟨_, _, rfl⟩ _) hh hqp (minkEq_annot hok hqp hA)
    (fun {sup region g0 g1 L th nex} hL hr => ?_) (nextGC0_tailAnn hok hcn hT h6 h0)
    (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hqp hs)).1
  have e := eq_ofSure_of_entries hL
  rw [e] at hr
  exact entries_pure_any (goal := CGoal.next L.sure th) env hqp (noSix_of_sixCount _ hq6) hr

/-- **`ConsPark` is in the class under `%done`** (`DoneGS`, the new tower): `ConsPark.nextGC0`, then
`doneGS_of_nextGC0`. -/
theorem doneGS_consPark {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : ConsPark lib code env P f nm) : DoneGS S Map lib N env P f nm false := by
  exact doneGS_of_nextGC0 (Or.inl (by cases h; exact ⟨_, _, rfl⟩)) (ConsPark.nextGC0 hok hcn h)

/-- **The shapes with a parked half** (track B10; `BakeDirCheck`'s kinds 11, 12, 31, 32): the cons
`[p q]` (`+split`) or `[10 [a q] p]` (`+into`, `a ≠ 0`) whose part `q` is hinted, so `+past` parks
the goal's half of `p` behind a new block (`runLC_consG_apart`, `runLC_ten_apart`: `nh`). -/
def HalfAt (spl : ConsWay) (p q nm : Nomm) : Prop :=
  (spl = ConsWay.split ∧ nm = Nomm.cons p q) ∨ ∃ a, a ≠ 0 ∧ spl = ConsWay.edit a ∧ nm = Nomm.n10 a q p

/-- **The parked half in the class** (the statement; PROVED by track B13, `parkHalf`): a cons or a
`%10` (`HalfAt`) whose hinted part `q` is in the class at entry-free goals, over a part `p` of
`consShape` at the parked half, is in the class at entry-free goals (`NextGC0`).  The class lemma of
B9 7.1: `ConsHow` with the parking block `o+1 = [hop o]` after the split's or `+into`'s block `o`
(so outside `q`'s range), `q`'s jump `jmp0 (o+1)`, `p` at `[bunt ~ [o+1 half]]` (`nextGCS_shape`),
the semantics of block `o+1` from `p`'s front there (`FrontsSG`) or, where `p` keeps the entry, from
the whole's entry (`AgreeGA`, `runOKGen_park`'s pattern); `q`'s `+mink` is never asked pure (the
parked half's sure need is `bunt`).  EXECUTED (`BakeDirCheck`, section `The parked half`): at the 13
sites of the members where `p` is pure, `p` is `[1 k]` (fills the entry), `[0 1]` or of `consShape`
(keeps it); it is used at members 1 to 6, 9 and 10 (`HalfAnn`), and the contract holds there (the
520 runs of section `DirFrag`).  Track B11: the semantics of block `o+1` is proved
(`Comp.consFill_park`: `p`'s front at `o+1` under the code's view there fills the split's half,
then `+split`'s block; `cs_goal_cons`, `ConsSemPre`, `semCoreG_consG` take a split's half apart from
`p`'s goal and the step `ConsFill`); left: the structural side (`ConsHow` with the parking block)
and the view `EntView` at `o+1` from the copy. -/
def ParkHalf (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (code : Bell → Option Nomm) (env : CallEnv) (N : Needs) (P : Noun → Prop) (spl : ConsWay)
    (f fp fq : Noun) (p q nm : Nomm),
    CodeOK lib code → HalfAt spl p q nm → MinkCC lib P spl.K f fp fq → hinted env.cod q = some true →
    Annot lib code P fp p → p.pure = true → Comp.shapeOK p = true → Comp.consShape p = true →
    NextGC0 (S := S) (Map := Map) lib N env P fq q → NextGC0 (S := S) (Map := Map) lib N env P f nm

/-- **`ParkHalf` holds** (track B13): the parts' runs read off (`consGAt_of_run` for the cons,
`consGAt_of_ten` for the `%10`, both at the hinted `q` over an entry-free goal: the half kept and
asking nothing, or parked, `ConsGAt true`), `+past` of the pure `p` nothing (`runPast_pure`), then
`runOKGen_consG0`: `p` in `NextGCS` of `consShape` (`nextGCS_shape`) with the tags of `tagCA_shape`
(also at the parked half, `Hps`), `q` in `NextGC0`, `p`'s `+mink` its pure value (`minkEq_annot`),
`q`'s never asked (its half's sure need fits every subject: `bunt` when parked, `ConsGAt.parkS`). -/
theorem parkHalf (lib : Lib) : ParkHalf S Map lib := by
  intro code env N P spl f fp fq p q nm hok hH M hh hA hpp hs hc Hq sup region g0 g1 L th nex G hL h
  have HS : NextGCS (S := S) (Map := Map) lib N env P fp p :=
    nextGCS_shape (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hpp hs) hc
  have HT : TagCA (S := S) (Map := Map) env p := tagCA_shape (S := S) (Map := Map) env hc
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk⟩ : ∃ (pk : Bool) (hed tel : Lazy S) (gS g2 g3 : Comp.Gen Map)
      (nq np : NextL S), ConsGAt pk spl L th (runLC env sup p) (runLC env sup q) region g0 g1 nex hed tel gS g2 g3
        nq np ∧ (pk = false → ∀ x, FitsS hed.sure x) := by
    rcases hH with ⟨rfl, rfl⟩ | ⟨a, -, rfl, rfl⟩
    · obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, -, hpk⟩ := consGAt_of_run env sup (Or.inr ⟨hh, hL⟩) G h
      rw [runPast_pure env sup hpp] at CA
      exact ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk hh⟩
    · obtain ⟨u, rfl⟩ : ∃ u, L = Lazy.ofSure u := ⟨_, eq_ofSure_of_entries hL⟩
      obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, -, hpk⟩ := consGAt_of_ten env sup (Or.inr hh) G h
      rw [runPast_pure env sup hpp] at CA
      exact ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk hh⟩
  have HF : ∀ x, FitsS hed.sure x := by
    cases pk with
    | false => exact hpk rfl
    | true =>
      obtain ⟨-, -, hs0, rfl, -⟩ := CA.parkS G
      exact fitsS_bunt
  exact runOKGen_consG0 lib N (p := p) (q := q) M (nextGC0_run (NextGCS.to0 HS HT) sup)
    (fun _ => fun G' ht hr =>
      let ⟨Q, R, g, n, r, _⟩ := HS G' hr
      let T := HT G'.drop ht hr
      ⟨Q, R, g, n, r, T.1, T.2⟩)
    (nextGC0_run Hq sup) CA G hL ((minkEq_annot hok hpp hA).sub fun _ h => h.1)
    (fun s hs => absurd (HF hs.2.choose) hs.2.choose_spec)

/-- **What runs in the class at entry-free goals with a parked part** (track B10): `TailAnn` without
`%6` with its calls at an axis (`nextGC0_tailAnn`), `ConsPark` (`ConsPark.nextGC0`, B9), a parked
half over a part of the kind (`HalfAt`, `ParkHalf`), and `[10 [a v] q]` with `q` of the kind and
hinted, over a pure `v` without `%6` (its result parked, `nextGC0_tenPark`, B9). -/
inductive NextAnn (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | tail {P f nm} : TailAnn lib code env P f nm → sixCount nm = 0 → callsAt0 nm = true →
      NextAnn lib code env P f nm
  | cpark {P f nm} : ConsPark lib code env P f nm → NextAnn lib code env P f nm
  | half {spl P f fp fq p q nm} : HalfAt spl p q nm → MinkCC lib P spl.K f fp fq → hinted env.cod q = some true →
      Annot lib code P fp p → p.pure = true → Comp.shapeOK p = true → Comp.consShape p = true →
      NextAnn lib code env P fq q → NextAnn lib code env P f nm
  | ten {P a fv fq v q} : a ≠ 0 → hinted env.cod q = some true → Annot lib code P fv v → v.pure = true →
      Comp.shapeOK v = true → sixCount v = 0 → NextAnn lib code env P fq q →
      NextAnn lib code env P (n3 (A 10) (n2 (A a) fv) fq) (Nomm.n10 a v q)

/-- **`NextAnn` is in the class at entry-free goals** (the parked half by `parkHalf`). -/
theorem nextGC0_nextAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : NextAnn lib code env P f nm) : NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  induction h with
  | tail hT h6 h0 => exact nextGC0_tailAnn hok hcn hT h6 h0
  | cpark hk => exact ConsPark.nextGC0 hok hcn hk
  | half hH M hh hA hp hs hc _ ihq => exact parkHalf lib code env N _ _ _ _ _ _ _ _ hok hH M hh hA hp hs hc ihq
  | @ten P a fv fq v q ha hh hA hvp hs h6 _ ihq =>
    refine nextGC0_tenPark lib N env (minkCC_ten lib P ha fv fq) hh hvp (minkEq_annot hok hvp hA)
      (fun {sup region g0 g1 L th nex} hL hr => ?_) ihq
      (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hvp hs)).1
    have e := eq_ofSure_of_entries hL
    rw [e] at hr
    exact entries_pure_any (goal := CGoal.next L.sure th) env hvp (noSix_of_sixCount _ h6) hr

/-- **The members with a parked part, under `%done`** (track B10): `TailAnn`; `NextAnn` at a cons
(`doneGS_of_nextGC0`); `[7 p q]` with `p` pure of `consShape` over the kind, or with `p` of
`NextAnn` over `q` of `TailAnn` without `%6` (whose results have no entry); `[6 c a b]` with `c`
pure over the kind.  EXECUTED (`BakeDirCheck`, section `HalfAnn`): 81 of the 84 members (the 72 of
`TailAnn`, member 11 of `ConsPark`, members 1 to 6, 9 and 10). -/
inductive HalfAnn (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | tail {P f nm} : TailAnn lib code env P f nm → HalfAnn lib code env P f nm
  | top {P f p q} : NextAnn lib code env P f (Nomm.cons p q) → HalfAnn lib code env P f (Nomm.cons p q)
  | n7c {P b c p q} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true → Comp.consShape p = true →
      HalfAnn lib code env (Img lib P b) c q → HalfAnn lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n7x {P b c p q} : NextAnn lib code env P b p → TailAnn lib code env (Img lib P b) c q → sixCount q = 0 →
      HalfAnn lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n6 {P b c d p q r} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true →
      HalfAnn lib code env P c q → HalfAnn lib code env P d r →
      HalfAnn lib code env P (n4 (A 6) b c d) (Nomm.n6 p q r)

/-- **`HalfAnn` is in the class under `%done`** (`DoneGS`; the parked half by `parkHalf`): `doneGS_tailAnn`,
`doneGS_of_nextGC0` at a cons of `NextAnn`, `cm2_done_n7` (`p` in `NextGCS` of `consShape`, or in
`NextGC0` with `q`'s results entry-free, `entries_tailCalls`), `cm2_done_n6`. -/
theorem doneGS_halfAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : HalfAnn lib code env P f nm) : DoneGS S Map lib N env P f nm false := by
  induction h with
  | tail hT => exact doneGS_tailAnn hok hcn hT
  | top hA => exact doneGS_of_nextGC0 (Or.inl ⟨_, _, rfl⟩) (nextGC0_nextAnn hok hcn hA)
  | n7c hb hp hs hc _ ihq =>
    intro _ _ _ _ _ goal
    exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
      (NextGCS.to7 (nextGCS_shape (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs) hc)
        (tagCA_shape env hc)) (fun _ => trivial) ihq goal
  | n7x hA hT h6 =>
    intro _ _ _ _ _ goal
    exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
      (NextGC0.to7 (nextGC0_nextAnn hok hcn hA)) (fun hr => entries_tailCalls (hT.tailCalls h6) h6 hr)
      (doneGS_tailAnn hok hcn hT) goal
  | n6 hb hp hs _ _ iha ihb =>
    intro _ _ _ _ _ goal
    exact cm2_done_n6 (S := S) (Map := Map) lib N env (minkC6_six lib _ _ _ _)
      (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).2.2 iha ihb goal

/-- **The run fact of `DirFrag` outside `TailAnn`** (NAMED PREMISE, kind C, NOT PROVED; on `TailAnn`
it is `doneGS_tailAnn`): every annotated member of the class without a `TailAnn` derivation is in the
class under `%done` (`DoneGS`).  EXECUTED through the contract (`BakeDirCheck`, section `DirFrag`:
520 runs agree at the 84 members).  `TailAnn`'s nomm side holds at 72 of the 84 (`BakeDirCheck`,
`tailAnnB`: exactly the members that call only at the tail, since track B6's `[7 p q]` with `q`
without `%6` in place of `p` of `consShape`); the 12 others call off the tail (in a cons, a `%10`, or
the `p` of a `%7`).  Track B7: at all 12 the `+past` in front of a call parks the need of the other
half of a cons or of the recipient of a `%10` (a direct call to a callee that is not pure is hinted;
`BakeDirCheck`, section `The 12 off-tail members park`), and the new tower has no cons or `%10` with
a parked half; the `%7` chains that hold the calls are in `NextGC0` (`nextGC0_tailAnn`).  Track B8: the
22 `+past` sites of the 12 by kind (`BakeDirCheck`, `parkSites`: a cons's head half parked over a
hinted tail 4, a cons's tail result over a hinted head 6, a `%10`'s recipient half over a hinted `v`
11, its new part's result over a hinted recipient 1); a parked result without entries is in the new
tower (`runOKGen_park`, `nextGC0_pastL`, `Ska/CompGenPark.lean`); the cons and `%10` around it are
not: `runOKGen_consG0` reads its parts' runs as `ConsGAt.rq` / `rp` (`runLC` of the two nomms at
fixed goals, so a part cannot be "`q`, then `+past`", nor run behind a parking block) and asks
`MinkEq` of both parts (`semCoreG_consG`), which a calling part has not.  Track B9: both generalized
(the parts' runs are `ConsGAt`'s parameters, `runPast`; a part's `+mink` pure only where the other's
need can fail), and the premise is no longer asked at `ConsPark` (member 11, `doneGS_consPark`).
Track B10: nor at `HalfAnn` (`doneGS_halfAnn`, given the class premise `ParkHalf` for a parked HALF:
members 1 to 6, 9 and 10); it is asked at 3 of the 84 members (`BakeDirCheck`, section `HalfAnn`):
members 7 and 8 park a half behind a tail that calls over a head that calls too (kind 12), member 12
runs a pure `%7` head not of `consShape` (a `%10`) at the parked cons's result.  Track B13: `ParkHalf` is
proved (`parkHalf`), so `rawNaryD_dirFrag` asks this premise and `DirFragLabs` only. -/
def DirFragDone (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (code : Bell → Option Nomm) (env : CallEnv) (N : Needs) (P : Noun → Prop) (f : Noun) (nm : Nomm),
    CodeOK lib code → Annot lib code P f nm → PureBut (DirCall lib env) nm → Comp.shapeOK nm = true →
    CalleeNeeds env N → ¬ HalfAnn lib code env P f nm → DoneGS S Map lib N env P f nm false

/-- **The labels of `DirFrag`'s runs are apart** (NAMED PREMISE, kind C, NOT PROVED): the run under
`%done` from `gen0` of a member has its jump and its entries' labels pairwise distinct (what
`+coerce-lazy`'s spec reads; `RunOKGD` asks only `LabDisj`).  EXECUTED at the 84 members
(`BakeDirCheck`, section `DirFrag's labels`): 84 of 84; and (track B6) on 14,096 small nomms of the
class beyond them (section `DirFragLabs beyond the members`: `%6` forks split by a cons-shaped `p`,
merged again by `+copy` at their label): all apart.  A proof needs a label clause across the whole tree
of entries, kept by `splitL` / `fromL` (sub-trees), `%6` (fresh labels) and `copyLazyL` (`mergeForks`:
the two trees agree where they share a label).  Track B7: asked only outside `TailCalls` without
`%6` (there the result has no entry, `entries_tailCalls`, so the jump alone is apart): at 49 of the 84
members (`BakeDirCheck`, section `The 12 off-tail members park`, `tailCallsB`). -/
def DirFragLabs (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (env : CallEnv) (nm : Nomm), PureBut (DirCall lib env) nm → Comp.shapeOK nm = true →
    ¬ (TailCalls env nm ∧ sixCount nm = 0) →
    ∀ {nex : Comp.NextL S} {gE : Comp.Gen Map}, runLC env Option.none nm (CGoalL.done : CGoalL S) []
      (gen0 : Comp.Gen Map) = some (nex, gE) → (nex.th.there :: (entries nex.laz).map Prod.fst).Nodup

/-- **The raw n-ary contract on `DirFrag`** (`finishLFC_bellContractGBN` at `d = true`): `DoneGS` of
the member (`doneGS_tailAnn`, else `DirFragDone`) and the labels apart (`entries_tailCalls` on
`TailCalls` without `%6`, else `DirFragLabs`). -/
theorem rawNaryD_dirFrag {lib : Lib} (H : DirFragDone S Map lib) (HL : DirFragLabs S Map lib) :
    RawNaryD S Map lib (DirFrag lib) := by
  intro code bl nm env ord cape data bake s N hok hA hbl hn hf hc h
  refine finishLFC_bellContractGBN N (d := true) (fun {nex gE} hr => ?_) hbl hn hf.2.2 h
  have D : DoneGS S Map lib N env (SkaModel.Fits bl.less) bl.fol nm false := by
    by_cases ht : HalfAnn lib code env (SkaModel.Fits bl.less) bl.fol nm
    · exact doneGS_halfAnn hok hc ht
    · exact H code env N _ _ nm hok hA hf.1 hf.2.1 hc ht
  have R := (D CGoal.done rfl (by simp [gen0]) rfl upBelow_gen0 clear_gen0 condBelow_gen0 hr).1
  have hnd : (nex.th.there :: (entries nex.laz).map Prod.fst).Nodup := by
    by_cases hT : TailCalls env nm ∧ sixCount nm = 0
    · rw [entries_tailCalls (S := S) (Map := Map) hT.1 hT.2 (goal := CGoal.done) hr]; simp
    · exact HL env nm hf.1 hf.2.1 hT hr
  have hnd := List.nodup_cons.mp hnd
  exact ⟨⟨R, hnd.2⟩, hnd.1⟩

#check @TailAnn
#check @doneGS_tailAnn
#check @TailCalls
#check @TailAnn.tailCalls
#check @entries_tailCalls
#check @callsAt0
#check @nextGC0_tailAnn
#check @DirFragDone
#check @ConsPark
#check @doneGS_consPark
#check @ConsPark.nextGC0
#check @HalfAt
#check @ParkHalf
#check @parkHalf
#check @NextAnn
#check @nextGC0_nextAnn
#check @HalfAnn
#check @doneGS_halfAnn
#check @DirFragLabs
#check @rawNaryD_dirFrag
#check @qDirect_of_annot
#check @PureBut
#check @pureBut_none
#check @PureBut.mono
#check @DirCall
#check @DirFrag
#check @dirFrag_of_frag0B
#print axioms rawNaryD_dirFrag
#print axioms qDirect_of_annot
#print axioms pureBut_none
#print axioms nextGC0_tailAnn
#print axioms doneGS_consPark
#print axioms doneGS_halfAnn
#print axioms parkHalf

end Glue
end SkaModel
end Formalization
