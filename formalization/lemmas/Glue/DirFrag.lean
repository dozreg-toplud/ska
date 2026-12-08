import lemmas.Glue.BakeClass
import lemmas.Ska.CompNaryTopSixR
import lemmas.Ska.CompNaryTopDone
import lemmas.Ska.CompGenPark
import lemmas.Ska.CompGenJump
import lemmas.Ska.CompGenPlaceTop
import lemmas.Ska.CompGenFlatRes
import lemmas.Ska.CompGenSixNone
import lemmas.Ska.CompGenLeapRun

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
* `DirFrag lib`: `PureBut (DirCall lib env) nm`, `Frag0`'s `shapeOK` at every depth (`shapeDeep`, one
  clause: `[7 p q]` has `p` of `consShape` or `q` without `%6`, inside the calls too and counting the
  calls' `%6`; track B18), nothing baked.  `Frag0B`'s nomms are in it (**`dirFrag_of_frag0B`**).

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
of `DirCall`, nothing baked.  Track B18: `shapeOK` at every depth (`Comp.shapeDeep`: inside the
calls' subjects, and `q` of `[7 p q]` without `%6` inside its calls either), the clause
`BakeDirCheck`'s `dfc` checks on the 84 members (they have it); with `shapeOK`, which stops at a
call, the class held nomms whose labels repeat (`DirFragLabs`). -/
def DirFrag (lib : Lib) : NaryClass := fun env _ _ _ bake nm =>
  PureBut (DirCall lib env) nm ∧ Comp.shapeDeep nm = true ∧ ∀ ned, bake ned = (ned, [])

/-- **`Frag0B`'s nomms are in `DirFrag`** (nothing baked). -/
theorem dirFrag_of_frag0B {lib : Lib} {env : CallEnv} {N : Needs} {bl : Bell} {cape : Cape} {bake : BakeFn} {nm : Nomm}
    (h : Frag0B env N bl nm) (hb : ∀ ned, bake ned = (ned, [])) : DirFrag lib env N bl cape bake nm :=
  ⟨((pureBut_none nm).mpr h.1).mono (fun _ _ _ e => e.elim), shapeDeep_of_pure h.1 h.2, hb⟩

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
pure and the callee not pure (`DirCall` gives it).  Track B24: `[7 p q]` with both parts of the kind
(a call in `p` runs at `q`'s results, which have no entry). -/
inductive TailCalls (env : CallEnv) : Nomm → Prop
  | pure {nm} : nm.pure = true → TailCalls env nm
  | n7 {p q} : TailCalls env p → TailCalls env q → TailCalls env (Nomm.n7 p q)
  | call {p k bl} : p.pure = true → env.pure bl = false →
      TailCalls env (Nomm.n2 p (Nomm.n1 k) (some (bl, Option.none)))

/-- **A `TailAnn` member without `%6` has the shape `TailCalls`.** -/
theorem TailAnn.tailCalls {lib : Lib} {code : Bell → Option Nomm} {env : CallEnv} {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (h : TailAnn lib code env P f nm) (h6 : sixCount nm = 0) : TailCalls env nm := by
  induction h with
  | pure _ hp _ => exact .pure hp
  | n7 _ hp _ _ _ ihq =>
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    exact .n7 (.pure hp) (ihq h6.2)
  | n6 => simp [sixCount] at h6
  | call _ hp _ _ _ _ _ hd => exact .call hp hd.2.2.1

/-- **A `TailAnn` member is annotated** (track B31; `Annot.direct` at the call). -/
theorem TailAnn.annot {lib : Lib} {code : Bell → Option Nomm} {env : CallEnv} {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (h : TailAnn lib code env P f nm) : Annot lib code P f nm := by
  induction h with
  | pure hA => exact hA
  | n7 hb _ _ _ _ ihq => exact Annot.n7 hb ihq
  | n6 hb _ _ _ _ ihq ihr => exact Annot.n6 hb ihq ihr
  | call hb _ _ hc hcode hfit hfol _ => exact Annot.direct hb hc hcode hfit hfol

/-- An entry-free lazy goal under `%next` is a sure one. -/
theorem goal_ofSure {L : Lazy S} {th : Jmp} (hL : entries L = []) : ∃ g : CGoal S, CGoalL.next L th = g.toL :=
  ⟨CGoal.next L.sure th, by simp only [CGoal.toL]; rw [← eq_ofSure_of_entries hL]⟩

/-- **A nomm of `TailCalls` without `%6` (`sixCount`: also in a call's subject, which runs under
`%next`) returns a need without entries at every sure goal, and at every lazy goal when it calls**
(track B6 on `TailAnn`, B7 without the annotation; B14 the lazy goals): the pure parts by
`entries_pure_any`, the call by `entries_dirN_any` (the callee is not pure, `q` is `[1 k]`; any goal),
`[7 p q]` with `q`'s need entry-free, so `p` runs under a fork-free `%next`. -/
theorem entries_tailCalls {env : CallEnv} {nm : Nomm} (h : TailCalls env nm) (h6 : sixCount nm = 0) :
    ∀ {sup : Option Nomm} {goal : CGoalL S} {region : List Nat} {g0 g1 : Comp.Gen Map} {nex : Comp.NextL S},
      (nm.pure = false ∨ ∃ g : CGoal S, goal = g.toL) →
      runLC env sup nm goal region g0 = some (nex, g1) → entries nex.laz = [] := by
  induction h with
  | pure hp =>
    intro sup goal region g0 g1 nex hg hr
    obtain ⟨g, rfl⟩ := hg.resolve_left (by simp [hp])
    exact entries_pure_any env hp (noSix_of_sixCount _ h6) hr
  | @n7 p q _ _ ihp ihq =>
    intro sup goal region g0 g2 nex hg hr
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    rw [runLC_n7] at hr
    obtain ⟨nx, g1, h1, h2⟩ := bind_some hr
    -- `q`'s result has no entry (at a sure goal, or at any goal when `q` calls): `p` runs at a sure goal
    have hsure : entries nx.laz = [] → entries nex.laz = [] := fun e => by
      have ex := eq_ofSure_of_entries e
      have h2' : runLC env sup p (CGoal.toL (CGoal.next nx.laz.sure nx.th)) region g1 = some (nex, g2) := by
        simp only [CGoal.toL]; rw [← ex]; exact h2
      exact ihp h6.1 (Or.inr ⟨_, rfl⟩) h2'
    cases hq : q.pure with
    | false => exact hsure (ihq h6.2 (Or.inl hq) h1)
    | true =>
      rcases hg with hg | hg
      · exact ihp h6.1 (Or.inl (by simpa [Nomm.pure, hq] using hg)) h2
      · exact hsure (ihq h6.2 (Or.inr hg) h1)
  | call hp hpb =>
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    exact fun _ hr => entries_dirN_any env hp (noSix_of_sixCount _ h6.1) hpb rfl hr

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
at entry-free goals, and at flat goals when it calls** (`NextG7`; the `%next` counterpart of
`doneGS_tailAnn`; B14 the flat goals, where the first part of a cons runs when its half is parked):
the pure parts by `frag0_all` (entry-free goals only), `[7 p q]` by `nextG7_n7` (`p` in `NextGC0` at
`q`'s entry-free results, `entries_tailCalls`), the call by `nextG7_dirN`.  What runs under a parked
`%10` or half of a cons in the 12 off-tail members (the `%7` chains that end in their off-tail calls). -/
theorem nextG7_tailAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : TailAnn lib code env P f nm) (h6 : sixCount nm = 0) (h0 : callsAt0 nm = true) :
    NextG7 (S := S) (Map := Map) (fun L => entries L = [] ∨ (nm.pure = false ∧ Flat L)) lib N env P f nm := by
  induction h with
  | pure hA hp hs =>
    exact NextG7.mono (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hp hs)).1)
      fun L hL => Or.resolve_right hL (by simp [hp])
  | @n7 P b c p q hb hp hs _ hq ihq =>
    simp only [sixCount, Nat.add_eq_zero_iff] at h6
    have epq : (Nomm.n7 p q).pure = q.pure := by simp [Nomm.pure, hp]
    have Hq7 : NextG7 (S := S) (Map := Map) (fun L => entries L = [] ∨ ((Nomm.n7 p q).pure = false ∧ Flat L))
        lib N env (Img lib P b) c q :=
      NextG7.mono (E' := fun L => entries L = [] ∨ ((Nomm.n7 p q).pure = false ∧ Flat L)) (ihq h6.2 h0) fun L hL => by
        rcases hL with hL | ⟨hf, hfl⟩
        · exact Or.inl hL
        · exact Or.inr ⟨by rw [← epq]; exact hf, hfl⟩
    have hE : ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Comp.Gen Map} {L : Lazy S} {th : Jmp}
        {nex : Comp.NextL S}, (entries L = [] ∨ ((Nomm.n7 p q).pure = false ∧ Flat L)) →
        runLC env sup q (CGoalL.next L th) region g0 = some (nex, g1) → entries nex.laz = [] := by
      intro sup region g0 g1 L th nex hL hr
      rcases hL with hL | ⟨hpf, -⟩
      · exact entries_tailCalls (hq.tailCalls h6.2) h6.2 (Or.inr (goal_ofSure hL)) hr
      · exact entries_tailCalls (hq.tailCalls h6.2) h6.2 (Or.inl (by rw [← epq]; exact hpf)) hr
    intro sup region g0 g1 L th nex G hEL hT hr
    exact nextG7_n7 lib N env (minkC7_seven lib _ _ _)
      (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).1) hE Hq7 G hEL hT hr
  | n6 => simp [sixCount] at h6
  | @call P b c p k bl nb hb hp hs hc hcode hfit hret hd =>
    obtain ⟨-, hring, hpure, -, bNed, hned, hsof, hnec⟩ := hd
    have Q := qDirect_of_annot hok hc hret
    cases p with
    | n0 a =>
      have ha : 1 ≤ a := by simp only [callsAt0, bne_iff_ne, ne_eq] at h0; omega
      intro sup region g0 g1 L th nex G hEL hT hr
      exact nextG7_dirN (S := S) (Map := Map) lib env hring hned hsof (hcn _ _ hned) hnec hpure
        (lokS_n0 (S := S) (Map := Map) (N := N) lib env ha (minkEq_annot hok rfl hb)).toF
        (tagCA_callTreeA env (CallTreeA.n0 a)) rfl rfl Q.safe hfit Q.ret Q.mink G
        (Or.elim hEL flat_of_entries And.right) hT hr
    | _ => simp [callsAt0] at h0

/-- **A member of `TailAnn` without `%6` whose calls read the subject at an axis is in the class
at entry-free goals** (`NextGC0`; `nextG7_tailAnn` there). -/
theorem nextGC0_tailAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : TailAnn lib code env P f nm) (h6 : sixCount nm = 0) (h0 : callsAt0 nm = true) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm :=
  NextG7.to0 (NextG7.mono (nextG7_tailAnn hok hcn h h6 h0) fun _ hL => Or.inl hL)

/-- **`TailAnn` is in the class under `%done` and under `%pick`** (`DoneGS …
pk`, the new tower; track B29: at every `pk`): `frag0_all` at the pure parts, `cm2_done_n7` (`p` in
`NextGCS` when of `consShape`, else in `NextGC0` with `q`'s need entry-free, `entries_tailCalls`),
`cm2_done_n6`, and `doneGS_tailN` at the call (under `%pick` its call block is the named premise
`Comp.callBlockPick`, track B30). -/
theorem doneGS_tailAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {pk : Bool} {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (h : TailAnn lib code env P f nm) : DoneGS S Map lib N env P f nm pk := by
  induction h with
  | pure hA hp hs =>
    have F := frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hp hs)
    intro _ _ _ _ _ goal
    cases pk
    · exact F.2.1 goal
    · exact F.2.2 goal
  | n7 hb hp hs hc hq ihq =>
    have hF := frag0_of_annot hok hb hp hs
    intro _ _ _ _ _ goal
    rcases hc with hc | hc
    · exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
        (NextGCS.to7 (nextGCS_shape (S := S) (Map := Map) lib N env hF hc) (tagCA_shape env hc)) (fun _ => trivial)
        ihq goal
    · exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
        (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env hF).1) (fun hr => entries_tailCalls (hq.tailCalls hc) hc (Or.inr ⟨_, rfl⟩) hr) ihq
        goal
  | n6 hb hp hs _ _ iha ihb =>
    intro _ _ _ _ _ goal
    exact cm2_done_n6 (S := S) (Map := Map) lib N env (minkC6_six lib _ _ _ _) (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).2.2
      iha ihb goal
  | call hb hp hs hc hcode hfit hret hd =>
    obtain ⟨-, hring, -, -, bNed, hned, hsof, hnec⟩ := hd
    have Q := qDirect_of_annot hok hc hret
    intro _ _ _ _ _ goal
    exact doneGS_tailN (S := S) (Map := Map) lib hring hned hsof (hcn _ _ hned) hnec
      (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs)).1 Q.safe hfit Q.ret Q.mink goal

/-- **The members that call in the head of a cons over a call-free tail** (track B9, kind 21 of
`BakeDirCheck`'s `parkSites`): `[p q]` with `p` in `TailAnn` without `%6`, its calls at an axis, and
hinted (so `+past` parks `q`'s result, `runPast`), `q` pure of `shapeOK` (track B23: with `%6` too, its
result parked whatever its entries, `nextGC0_consPark`; B9 asked it without `%6`).  EXECUTED
(`BakeDirCheck`, section `ConsPark`): 1 of the 84 members (member 11), none of the 72 of `TailAnn`. -/
inductive ConsPark (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | mk {P a1 a2 b p q} : TailAnn lib code env P (C a1 a2) p → sixCount p = 0 → callsAt0 p = true →
      hinted env.cod p = some true → Annot lib code P b q → q.pure = true → Comp.shapeOK q = true →
      ConsPark lib code env P (C (C a1 a2) b) (Nomm.cons p q)

/-- **`ConsPark` is in the class at entry-free goals** (`NextGC0`, the new tower): the cons with the
tail's result parked (`nextGC0_consPark`: the head by `nextGC0_tailAnn`, the tail by `frag0_all`). -/
theorem ConsPark.nextGC0 {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : ConsPark lib code env P f nm) : NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  obtain ⟨hT, h6, h0, hh, hA, hqp, hs⟩ := h
  exact nextGC0_consPark lib N env (minkCC_cons lib P ⟨_, _, rfl⟩ _) hh hqp (minkEq_annot hok hqp hA)
    (nextGC0_tailAnn hok hcn hT h6 h0) (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hqp hs)).1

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
and the view `EntView` at `o+1` from the copy.  Track B14: generalized over `p`'s kind: `p` in the
class at flat goals (`NextG7` at `Flat`: the parked goal is flat), and either pure with its `+mink`
its pure value (B13's case: `p` of `consShape`, `NextGCS`), or hinted over a `q` whose results at
entry-free goals are entry-free (then `+past` parks `q`'s result behind `p`, so `p`'s `+mink` is never
asked: member 8, both parts call chains).  Track B15: the hinted kind asks nothing of `q`'s results
(`runOKGen_park` parks any result: member 7, whose `q` keeps a parked half).  Track B23: `p` at flat
FLAG-FREE goals (the parked goal's sure part is `bunt`), where a `%4` runs (`nextG7_n4`).  Track B25:
over the head's clause `Hd` (`parkHalf`: `p` in `NextG7` at flat flag-free goals; the named premise
`ParkSix`: `p` a `%6` over branches there, `SixHead`). -/
def ParkHalf (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) (Hd : CallEnv → Needs → (Noun → Prop) → Noun → Nomm → Prop) : Prop :=
  ∀ (env : CallEnv) (N : Needs) (P : Noun → Prop) (spl : ConsWay) (f fp fq : Noun) (p q nm : Nomm),
    HalfAt spl p q nm → MinkCC lib P spl.K f fp fq → hinted env.cod q = some true →
    Hd env N P fp p →
    ((p.pure = true ∧ MinkEq lib P fp p) ∨ hinted env.cod p = some true) →
    NextGC0 (S := S) (Map := Map) lib N env P fq q → NextGC0 (S := S) (Map := Map) lib N env P f nm

/-- **The parked half, run by run** (track B27: the core of `parkHalf` and `parkHalfSix`; B13, B14 over
`p`'s kind): the parts' runs read off (`consGAt_of_run` for the cons, `consGAt_of_ten` for the `%10`,
both at the hinted `q` over an entry-free goal: the half kept and asking nothing, or parked, `ConsGAt
true`), then `runOKGen_consG0`: `p` in `NextGC0` (the half kept), and at each run whose half of `p` is
parked either `p`'s run at that one parked goal in `RunG7` (`Hps`) or the whole's clause outright;
the head may re-point the parked label (track B28: `RunG7` at `fun _ => True`, `+fork`'s `insertHop`);
`q`'s `+mink` never asked (its half's sure need fits every subject: `bunt` when parked,
`ConsGAt.parkS`); a pure `p`: `+past` of it nothing (`runPast_pure`), its `+mink` its pure value; a
hinted `p`: `+past` parks `q`'s result (`runGC0_runPast`), so `p`'s `+mink` is never asked
(`fitsS_pastL`). -/
theorem parkHalf_at (lib : Lib) (env : CallEnv) (N : Needs) (P : Noun → Prop) (spl : ConsWay) (f fp fq : Noun)
    (p q nm : Nomm) (hH : HalfAt spl p q nm) (M : MinkCC lib P spl.K f fp fq) (hh : hinted env.cod q = some true)
    (Hp0 : NextGC0 (S := S) (Map := Map) lib N env P fp p)
    (hk : (p.pure = true ∧ MinkEq lib P fp p) ∨ hinted env.cod p = some true)
    (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q)
    (Hps : ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Comp.Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S}
      {hed tel : Lazy S} {gS g2 g3 : Comp.Gen Map} {nq np : NextL S}, PremG (Map := Map) L th g0 → entries L = [] →
      ConsGAt true spl L th (runLC env sup p) (runPast env sup p q) region g0 g1 nex hed tel gS g2 g3 nq np →
      RunG7 (S := S) (Map := Map) (fun _ => True) (· = hed) lib N P fp (runLC env sup p) ∨
      ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowR g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
        TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1) :
    NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  intro sup region g0 g1 L th nex G hL h
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk⟩ : ∃ (pk : Bool) (hed tel : Lazy S) (gS g2 g3 : Comp.Gen Map)
      (nq np : NextL S), ConsGAt pk spl L th (runLC env sup p) (runPast env sup p q) region g0 g1 nex hed tel gS g2
        g3 nq np ∧ (pk = false → ∀ x, FitsS hed.sure x) := by
    rcases hH with ⟨rfl, rfl⟩ | ⟨a, -, rfl, rfl⟩
    · obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, -, hpk⟩ := consGAt_of_run env sup (Or.inr ⟨hh, hL⟩) G h
      exact ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk hh⟩
    · obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, -, hpk⟩ := consGAt_of_ten env sup (Or.inr ⟨hh, hL⟩) G h
      exact ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk hh⟩
  have HF : ∀ x, FitsS hed.sure x := by
    cases pk with
    | false => exact hpk rfl
    | true =>
      obtain ⟨-, -, hs0, rfl, -⟩ := CA.parkS G
      exact fitsS_bunt
  obtain ⟨Hq', Mp⟩ : RunGC0 (S := S) (Map := Map) lib N P fq (runPast env sup p q) ∧
      MinkEq lib (fun s => P s ∧ ¬ FitsS nq.laz.sure s) fp p := by
    rcases hk with ⟨hpp, Mp⟩ | hhp
    · rw [runPast_pure env sup hpp]
      exact ⟨nextGC0_run Hq sup, Mp.sub fun _ h => h.1⟩
    · have rq := CA.rq
      unfold runPast at rq
      obtain ⟨_, _, -, hpast⟩ := bind_some rq
      exact ⟨runGC0_runPast lib N env hhp Hq sup, fun s hs => absurd (fitsS_pastL hhp hpast s) hs.2⟩
  have K := fun Hs => runOKGen_consG0 lib N (p := p) (q := q) M (nextGC0_run Hp0 sup) Hs Hq' CA G hL Mp
    (fun s hs => absurd (HF hs.2.choose) hs.2.choose_spec)
  cases pk with
  | false => exact K fun e => absurd e Bool.false_ne_true
  | true => exact (Hps G hL CA).elim (fun Hs => K fun _ => Hs) id

/-- **`ParkHalf` holds** (track B13; B14 over `p`'s kind; B27 through `parkHalf_at`): `p` in `NextG7` at flat
flag-free goals, which the parked goal `[bunt ~ [o hs]]` is (`flatFree_park`). -/
theorem parkHalf (lib : Lib) :
    ParkHalf S Map lib fun env N P fp p => NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P fp p := by
  intro env N P spl f fp fq p q nm hH M hh Hp7 hk Hq
  refine parkHalf_at lib env N P spl f fp fq p q nm hH M hh
    (NextG7.to0 (NextG7.mono Hp7 fun _ hL => ⟨flat_of_entries hL, Or.inr hL⟩)) hk Hq fun G hL CA => Or.inl ?_
  obtain ⟨-, -, hs, rfl, -⟩ := CA.parkS G
  intro _ _ _ _ _ _ G' hE hT hr
  obtain ⟨Q, Ru, g, -, r, T, Et⟩ := Hp7 G' (by subst hE; exact flatFree_park hs _) hT hr
  exact ⟨Q, Ru, fun gb hb _ => g gb hb fun _ _ h => False.elim h, fun _ _ _ => trivial, r, T, Et⟩

/-- **`[10 [a v] q]`, `a ≠ 0`, both parts of `consShape`** (track B15; member 12 runs one, pure, at the
result of a `%7` over a parked cons, a goal with entries). -/
def tenShape : Nomm → Bool
  | Nomm.n10 a v q => a != 0 && Comp.consShape v && Comp.consShape q
  | _ => false

/-- **A pure `%10` of `consShape` parts is in the class at every goal** (PROVED, track B22:
`tenShapeG7`; no longer a premise of `rawNaryD_dirFrag`; named by track B15): `NextG7` at any goal
(with entries too), the `%10` twin of `nextGCS_shape`'s cons (`closedS_cons_of`) with the tags.  Track
B21: ONE walk `walkLoop` for `+split` and `+into`, `SplitP K mid`, `+into` per label
(`Comp.intoL_okD`).  Track B22: `ConsSplitAt` over the way (`Comp.WayRun`: `+split`, or `+into` with
its halves swapped, `SplitOKD.swap`; `kn`: where the edit fails the recipient does not fit,
`intoL_isSome`), so `ConsHow false (edit a)` holds at any goal; `Comp.consGAt_of_way` (the core of
`consGAt_of_run` and `consGAt_of_ten`, now at any goal); `ConsSemPreOf`'s `+into` branch and
`FrontsSGConsOf` over the way (`frontSG_consG` over the product, the split's frame asked only
outside its range); `Comp.nextGCS_consGAt` (the core of `closedS_cons_of`), `Comp.closedS_ten_of`,
the tags `Comp.tagCA_ten` (`intoL_tagC`).  EXECUTED before: used at member 12 only (`BakeDirCheck`,
section `HalfAnn`), whose `%10` `[10 [6 [0 7]] [1 k]]` runs at the result of `[7 [0 1] [CHAIN [0
12]]]` (a parked tail, so an entry); the contract holds there (the 520 runs of section `DirFrag`). -/
def TenShapeG7 (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (env : CallEnv) (N : Needs) (P : Noun → Prop) (f : Noun) (nm : Nomm), Frag0 lib P f nm → tenShape nm = true →
    NextG7 (S := S) (Map := Map) (fun _ => True) lib N env P f nm

/-- **`TenShapeG7` holds** (track B22): `closedS_ten_of` over the parts' `nextGCS_shape`, the tags by
`tagCA_ten` over `tagCA_shape`. -/
theorem tenShapeG7 {lib : Lib} : TenShapeG7 S Map lib := by
  intro env N P f nm hf hs
  cases hf with
  | @n10 P f fv fq a v q _ ha M hv hq =>
    simp only [tenShape, Bool.and_eq_true] at hs
    obtain ⟨⟨-, hsv⟩, hsq⟩ := hs
    exact NextGCS.to7 (closedS_ten_of (S := S) (Map := Map) lib N env (consSemPre_of lib) frontsSG_consG hv.pure
      hq.pure M hv.minkEq hq.minkEq (nextGCS_shape lib N env hv hsv) (nextGCS_shape lib N env hq hsq))
      (tagCA_ten env (tagCA_shape env hsv) (tagCA_shape env hsq))
  | _ => simp [tenShape] at hs

/-- **A run that starts with a `%4` and has entry-free results** (track B23; B22's `entFree4` of
`BakeDirDone`, with the `%4`'s operand without `%6`): `[4 x]` with `x` without `%6`, or `[7 a b]`
over one (`b` runs first, at the goal) with `a` without `%6`.  On a pure nomm: `%4` runs its operand
at a fresh register, so no `%6` leaves no entry. -/
def entFree4 : Nomm → Bool
  | Nomm.n4 x => sixCount x == 0
  | Nomm.n7 a b => sixCount a == 0 && entFree4 b
  | _ => false

/-- **The parked head the tower takes** (track B23; B22's `headF` of `BakeDirDone`): `consShape`,
`tenShape` (both in the class at every goal), or a `%7` whose second part is `entFree4` (it runs
first, at the parked goal). -/
def headF (nm : Nomm) : Bool :=
  Comp.consShape nm || tenShape nm || (match nm with
    | Nomm.n7 _ q => entFree4 q
    | _ => false)

/-- **An `entFree4` run is in the class at flat flag-free goals, with entry-free results** (track
B23): `[4 x]` by `nextG7_n4` (its operand at a fresh register, `NextGC0` by `frag0_all`), its
results `x`'s at that register (`entries_pure_any`); `[7 a b]` by `nextG7_n7`, `a` at `b`'s
entry-free results by `frag0_all`. -/
theorem nextG7_entFree4 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hf : Frag0 lib P f nm) (he : entFree4 nm = true) :
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P f nm ∧
      ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Comp.Gen Map} {L : Lazy S} {th : Jmp}
        {nex : Comp.NextL S}, runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
        entries nex.laz = [] := by
  induction hf with
  | @n4 P f fb x _ M hx _ =>
    simp only [entFree4, beq_iff_eq] at he
    refine ⟨nextG7_n4 lib N env M (frag0_all (S := S) (Map := Map) lib N env hx).1, fun hr => ?_⟩
    obtain ⟨arg, o, gX, h⟩ := runLC_n4_last (fun z o h => by cases h) hr
    exact entries_pure_any (goal := CGoal.next (lazyReg arg) (jmp0 o)) env hx.pure (noSix_of_sixCount _ he) h
  | @n7 P f fb fc a b _ M ha _ _ _ ihb =>
    simp only [entFree4, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨H7, E⟩ := ihb he.2
    refine ⟨nextG7_n7 lib N env M (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env ha).1)
      (fun _ hr => E hr) H7, fun {sup region g0 g2 L th nex} hr => ?_⟩
    rw [runLC_n7] at hr
    obtain ⟨nx, g1, h1, h2⟩ := bind_some hr
    have ex := eq_ofSure_of_entries (E h1)
    have h2' : runLC env sup a (CGoal.toL (CGoal.next nx.laz.sure nx.th)) region g1 = some (nex, g2) := by
      simp only [CGoal.toL]; rw [← ex]; exact h2
    exact entries_pure_any env ha.pure (noSix_of_sixCount _ he.1) h2'
  | _ => simp [entFree4] at he

/-- **A parked head of `headF` is in the class at flat flag-free goals** (track B23; the parked
goal `[bunt ~ [o half]]` is one): `nextGCS_shape`, `tenShapeG7`, or `nextG7_n7` over `entFree4`
(`p` at its entry-free results by `frag0_all`). -/
theorem nextG7_headF (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (hf : Frag0 lib P f nm) (hh : headF nm = true) :
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P f nm := by
  unfold headF at hh
  rcases Bool.or_eq_true_iff.mp hh with hh | hh
  · rcases Bool.or_eq_true_iff.mp hh with hc | ht
    · exact NextG7.mono (E' := fun L => Flat L ∧ FlagFree L)
        (NextGCS.to7 (nextGCS_shape (S := S) (Map := Map) lib N env hf hc) (tagCA_shape env hc))
        fun _ _ => trivial
    · exact NextG7.mono (E' := fun L => Flat L ∧ FlagFree L) (tenShapeG7 env N P f nm hf ht) fun _ _ => trivial
  · cases hf with
    | n7 _ M hp hq _ =>
      obtain ⟨H7, E⟩ := nextG7_entFree4 (S := S) (Map := Map) lib N env hq hh
      exact nextG7_n7 lib N env M (NextGC0.to7 (frag0_all (S := S) (Map := Map) lib N env hp).1)
        (fun _ hr => E hr) H7
    | _ => simp at hh

/-- **A nomm whose runs return flat needs at flat goals, by its shape** (track B24; `FlatK.flatAt`): a
`TailCalls` chain without `%6` that calls (no entry at any goal, `entries_tailCalls`), `[0 a]` (`a ≥ 1`),
`[1 k]`, and the cons and `[7 p q]` of such parts (`Comp.flatAt_cons`, `Comp.flatAt_n7`).  What a calling
chain `p` of `[7 p q]` asks of `q`'s results (`nextG7_tailAnn` at flat goals).  TESTED first
(`BakeDirDone`, section `Track B24`): the result under `%done` is flat at all 1,869 harness nomms of
the class of `flatKB`. -/
inductive FlatK (env : CallEnv) : Nomm → Prop
  | calls {nm} : TailCalls env nm → sixCount nm = 0 → nm.pure = false → FlatK env nm
  | n0 {a} : 1 ≤ a → FlatK env (Nomm.n0 a)
  | n1 {k} : FlatK env (Nomm.n1 k)
  | cons {p q} : FlatK env p → FlatK env q → FlatK env (Nomm.cons p q)
  | n7 {p q} : FlatK env p → FlatK env q → FlatK env (Nomm.n7 p q)

/-- **`FlatK` runs return flat needs at flat goals** (`Comp.FlatAt`). -/
theorem FlatK.flatAt {env : CallEnv} {nm : Nomm} (h : FlatK env nm) : Comp.FlatAt S Map env nm := by
  induction h with
  | calls hT h6 hp => exact fun _ hr => flat_of_entries (entries_tailCalls hT h6 (Or.inl hp) hr)
  | n0 ha => exact Comp.flatAt_n0 env ha
  | n1 => exact Comp.flatAt_n1 env _
  | cons _ _ ihp ihq => exact Comp.flatAt_cons ihp ihq
  | n7 _ _ ihp ihq => exact Comp.flatAt_n7 ihp ihq

/-- **What `[7 p q]` asks of its parts' results** (track B24): `q`'s results have no entry (`TailCalls`
without `%6`; then `p` runs at entry-free goals), or `p` is a calling `TailAnn` chain without `%6`
calling at an axis (in the class at flat goals, `nextG7_tailAnn`) and `q`'s results are flat
(`FlatK`). -/
def SevenRes (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) (P : Noun → Prop) (b : Noun)
    (p q : Nomm) : Prop :=
  (TailCalls env q ∧ sixCount q = 0) ∨
    (TailAnn lib code env P b p ∧ sixCount p = 0 ∧ callsAt0 p = true ∧ p.pure = false ∧ FlatK env q)

/-- **`p` in the class at `q`'s results** (`SevenRes`): what `closed0_n7` and `cm2_done_n7` ask of the
two parts of a `%7`, from `p` in the class at entry-free goals. -/
theorem SevenRes.g7 {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {b : Noun} {p q : Nomm}
    (H : NextGC0 (S := S) (Map := Map) lib N env P b p) (h : SevenRes lib code env P b p q) :
    ∃ E : Lazy S → Prop, NextG7 (S := S) (Map := Map) E lib N env P b p ∧
      ∀ {sup : Option Nomm} {goal : CGoal S} {region : List Nat} {g0 g1 : Comp.Gen Map} {nex : Comp.NextL S},
        runLC env sup q goal.toL region g0 = some (nex, g1) → E nex.laz := by
  rcases h with ⟨hT, h6⟩ | ⟨hT, h6, h0, hpf, hF⟩
  · exact ⟨_, NextGC0.to7 H, fun hr => entries_tailCalls hT h6 (Or.inr ⟨_, rfl⟩) hr⟩
  · exact ⟨_, nextG7_tailAnn hok hcn hT h6 h0, fun hr => Or.inr ⟨hpf, hF.flatAt (Comp.flatGoal_toL _) hr⟩⟩

/-- **A parked head that is a `%6`** (track B25): `[6 c a b]` with the test (pure until track B29) in the class at
`%pick`, the branches in the class at flat flag-free goals.  Such a head is NOT in `NextG7` at flat
flag-free goals itself (so `NextAnn` does not lift to `NextG7` there at its `%6`): at a goal whose bond
is not `this`-only and whose branches pass nothing both, `+fork` re-points the goal's entry, which
`NextG7` forbids.  EXECUTED (`checks/Glue/BakeDirDone.lean`, section `Track B25`): `[6 [0 2] [0 2] [0
3]]` (branches of `consShape`, in `NextG7` at every goal) at `[bunt ~ [2 [[this 5] ~]]]` turns block 2
into `[hop 10]` from `bo = 3`; at the `this`-only parked goals of the harness the run leaps or `+kerf`s
(472 and 3,304 of 3,776 parked `%6` heads; 2,360 would fork at a pair bond).  So it is asked of the cons
or `%10` that parks it (`ParkSix`).  Track B29: the test any nomm in the class at `%pick` (`c.pure = true`
dropped: a test of `SixPart (fun _ => true)`, BP1's 944 parked sites, executed there).  Track B32 (BF3's
notes 8.3): the last field, the test in the class at entry-free goals (`NextGC0`), what the fork's tail
reads at `%next [this rc]` (`Comp.tailKeep_of`'s `Rc`); EXECUTED by BF3 (`checks/Glue/SixForkTest.lean`:
excludes no head) and PROVED at every head `NextAnn.six` builds (`SixPart.nextGC0`). -/
def SixHead (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) (env : CallEnv) (N : Needs) (P : Noun → Prop) (fp : Noun) (p : Nomm) : Prop :=
  ∃ (c a b : Nomm) (fc fa fb : Noun), p = Nomm.n6 c a b ∧ MinkC6 lib P fp fc fa fb ∧
    DoneGS S Map lib N env P fc c true ∧
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P fa a ∧
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P fb b ∧
    NextGC0 (S := S) (Map := Map) lib N env P fc c

/-- **The parked head is annotated** (track B31): an annotation of its formula on `P` under a code
table of `CodeOK`, what the soundness of `+pass-both` reads at a leap (`Comp.passBoth_mink`,
`Comp.leap_parkFill`: the `by`s filled from the subject).  `NextAnn.six` gives it (`SixPart.annot`). -/
def SixAnn (lib : Lib) (P : Noun → Prop) (fp : Noun) (p : Nomm) : Prop :=
  ∃ code : Bell → Option Nomm, CodeOK lib code ∧ Annot lib code P fp p

/-- **The parked `%6` head that leaps: the copy step** (NAMED PREMISE, kind C, NOT PROVED; track B32; was
`ParkSix`, track B25): `ParkSix` asked `ParkHalf` at a head of
`SixHead`: a cons or `%10` whose hinted part `q` is in the class at entry-free goals and parks the
half of a `%6` head (pure or hinted) whose branches are in the class at flat flag-free goals is in
the class at entry-free goals.  `parkHalf`'s route needs the head in `NextG7` at the parked goal,
which a `%6` is not where it forks it (`SixHead`); a proof reads the head's run by its first step
(`+leap`, `+kerf`, `+fork` re-pointing the parked block, phase S) inside the cons.  Asked by
`NextAnn.six`: of B22's 12,714 harness nomms 2,064 more are in `HalfAnn` (8,430 -> 6,366;
`checks/Glue/BakeDirDone.lean`, section `Track B25`); the real compiles and the 84 members do not
ask it (they are in `HalfAnn` without `six`).  Track B26: EXECUTED (`checks/Glue/BakeDirSix.lean`, full
run `tools/sweeps/BakeDirSix.lean`): on the 2,064 (each a top cons `[[6 c a b] q]`), `NextGC0`'s frame
holds at the 24 entry-free goals of six sure needs at two envs (2 x 49,536 runs), where the parked head
leaps 4,128, `+kerf`s 23,736, forks 5,160 (a pair half: the parked block re-pointed) and takes phase S
16,512; the code of `[7 S R]` for 9 readers agrees with `+mink` on all 148,608 runs (28,336 values, 2,592
of them at a forking compile).  No failure, so `SixHead` is not narrowed.  A proof must take the fork:
`NextGC0` is asked at every entry-free goal, and a goal whose head half is a pair forks the head.
Track B27: NARROWED to the runs whose parked head's first step is neither `+kerf` nor phase S
(`¬ KerfStep`, `¬ SimpleStep` at the parked goal `hed` of `ConsGAt true`), so to its leaps and forks:
`ParkHalf` at `SixHead` is now the theorem `parkHalfSix` over this premise, the `+kerf` runs by
`Comp.nextG7_sixKerf`, phase S by `Comp.nextG7_sixNone` (`parkHalf_at`).  Of B26's runs (per env) the
premise is asked at the leap 4,128 and the fork 5,160 (9,288 of 49,536); B26's execution covers them.
Track B28: NARROWED to the leap runs (`¬ ForkStep` too): the fork runs are the theorem `parkHalfSix` over
the head-only premise `SixForkPark` (`runOKGen_consG0` takes the parked label re-pointed); of B26's runs
the premise is asked at the leap 4,128 per env.  Track B31: NARROWED by the head's annotation (`SixAnn`, from
`NextAnn.six`), which the fill of the leap's `by`s reads (`Comp.leap_parkFill`); still the leap runs.
Track B32: `ParkSix` (the cons's run at the leap runs) REPLACED by this head-only premise on the COPY STEP
alone: the leap runs are the theorem `parkHalfSix` through `Comp.runG7_sixLeap` (B31's notes 7.2, 7.3:
`sixNextLC_leapStep`; the rest's goal in `PremG`, `Comp.premG_parkRest`; the rest leaps no more,
`LeapTwice`, so its run at fuel `2` is `runLC`'s and is in the class by `nextG7_sixKerf`, `nextG7_sixNone`,
`SixForkPark`, `closed0_n6_ent`), and what is left is `Comp.LeapCopyG`: from the rest's run in the class,
`copyAll` of the `by`s gives the class's clauses at the parked goal (frame, the front at `o` joined from
the rest's and the copies', `sem`, `semB`, `ResG`, tags).  EXECUTED through the whole only (B26's sweep:
the 4,128 leap runs per env through the cons's frame and contract, no failure).
Track RN1 (NOT PROVED; the first block of B32's route): the `by`s' registers are `u`'s OWN (`needCut`,
`fromPath`), so they lie below the rest's `re` and outside its result's needs at `o`, and the whole's fill at
`o` (it fills the `by`s) is NOT a legal fill for the rest's `FrontLG` (`FillSemL`'s keep clause is over every
register below `lo` outside `Ls'`).  Where the rest's front is `FrontBlk` there is a way round (not written):
`FillSemL` is per subject, so the rest's `FrontLG` can be read at immediates that write the subject's parts
into `Ls'`, from the state after the whole's fill, where they change nothing; that gives the rest's front as a
step from any state in which `Ls'` hold.  Where the rest FORKS (`RepointG`, `FrontRG`) it does not: `EntA`'s
fill may read what the `by`s' registers held before, so that case needs the fork's own front
(`Comp.frontRG_fork` with the result's fill at the `by`s), that is `SixForkPark`'s proof.  The premise is not
asked at the heads of `sixCalm` (`rawNaryD_halfCalm`). -/
def SixLeapCopy (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (env : CallEnv) (N : Needs) (P : Noun → Prop) (fp : Noun) (c a b : Nomm),
    SixHead S Map lib env N P fp (Nomm.n6 c a b) → SixAnn lib P fp (Nomm.n6 c a b) → ∀ {sup : Option Nomm},
    LeapCopyG (S := S) (Map := Map) lib N P fp env sup c a b

/-- **The `%6` head forking at the parked goal** (NAMED PREMISE, kind C, NOT PROVED; track B28, B27's
notes 7.2 (a)): a `%6` head of `SixHead` at a flat goal with one entry and the sure part `bunt` (the
parked goal `[bunt ~ [o ofSure u]]`), whose first step is `+fork` (`Comp.ForkStep`: phase F), is in
`RunG7` with that entry re-pointable (`fun _ => True`): `+fork` re-points the entry's block
(`insertHop`: `o -> [brz] -> o0k/o1k -> join -> o2 -> old body`), so the run is in `RunOKGen` with the
entry `RepointG` and its `FrontRG` (the jump into `o` fills the goal's needs at `o`, then the old body),
and grows as `GrowFrom` from a base below `o`.  A statement about the `%6` alone: inside the cons,
`runOKGen_consG0` (its `Hps` at `fun _ => True`) and `consFill_park`'s re-pointed branch take it to the
whole.  EXECUTED through the whole only: B26's sweep (`checks/Glue/BakeDirSix.lean`,
`tools/sweeps/BakeDirSix.lean`) runs the 5,160 fork runs per env of the parked heads through the cons's
frame and contract with no failure; the head's own clauses (its `FrameG` with `RepointG`, `FrontRG`) are
checked on other families only (`CompGenClassP`'s `chkX`, `CompGenFCheck.lean`).
Track RN1 (NOT PROVED; what BF4's route meets first): (a) the branches' class at the kids, `Comp.KidG7` (the
instance of `RunG7` at the tag-region prefix `[rid]`), is proved for no nomm: `SixHead` gives `NextG7` only (the
prefix `[]`), and the prefix has to go through `TagCA` and the class lemmas of the branches' kinds; (b) `+sect`
THREADS at 1,032 of the 5,160 fork runs per branch (BF3, `checks/Glue/SixForkTest.lean`: a branch that is a call
or a `%7` over a `%4` proxies the kid's block with the parked block's tag): it rewrites `cond` at keys BELOW the
branch's `re` (to a new parameter of the join), while the branch's `RunOKGen` (`SemG`, `FrontsG`) speaks of the
programs unproxied by a `cond` that agrees with the BRANCH's final one below its `re`; the final program is
unproxied by the final `cond`.  So the branch's class says nothing of the final program there: a proof needs a
clause the class does not have (a key tagged outside the run's region occurs in none of the run's fresh
blocks), the join with optional arguments (`Comp.goalSemCM_forkN` has `map some` only), and the kid's front
under the re-pointed proxy.  A fork threads only if a branch is `+whole` (a call, a `%4`); with both `+whole`
the head `+kerf`s.  The premise is not asked at the heads of `sixCalm` (`rawNaryD_halfCalm`). -/
def SixForkPark (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (env : CallEnv) (N : Needs) (P : Noun → Prop) (fp : Noun) (c a b : Nomm),
    SixHead S Map lib env N P fp (Nomm.n6 c a b) → ∀ {sup : Option Nomm},
    RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure u)]) ∧ ForkStep L a b)
      lib N P fp (runLC env sup (Nomm.n6 c a b))

/-- **The `%6` heads `X` admits, where they fork or leap at the parked goal** (track RN1; the hypothesis of
`parkHalfSix`, a parameter's obligation, not a premise of the top): a head `[6 c a b]` of `X` (with `SixHead`
and `SixAnn`) at the parked goal `[bunt ~ [o ofSure u]]` whose first step is neither `+kerf` nor phase S (so
`+fork` or `+leap`) is in `RunG7` with the entry re-pointable.  At every head (`X` true) it is the two named
premises `SixLeapCopy` and `SixForkPark` (`sixParkRuns_all`); at the heads of `sixCalm` it holds with NO premise
(`sixParkRuns_calm`: no such run); at no head (`X` false) it is trivial. -/
def SixParkRuns (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) (X : Nomm → Prop) : Prop :=
  ∀ (env : CallEnv) (N : Needs) (P : Noun → Prop) (fp : Noun) (c a b : Nomm), X (Nomm.n6 c a b) →
    SixHead S Map lib env N P fp (Nomm.n6 c a b) → SixAnn lib P fp (Nomm.n6 c a b) → ∀ {sup : Option Nomm},
    RunG7 (S := S) (Map := Map) (fun _ => True)
      (fun L => (∃ (u : Sure S) (o : Nat), L = Lazy.mk Sure.bunt [] [(o, Lazy.ofSure u)]) ∧
        ¬ KerfStep L a b ∧ ¬ SimpleStep L a b)
      lib N P fp (runLC env sup (Nomm.n6 c a b))

/-- **Every head, from the two named premises** (tracks B28, B32; RN1 the form): the fork runs by `SixForkPark`,
the leap runs by `Comp.runG7_sixLeap` over `SixLeapCopy`. -/
theorem sixParkRuns_all {lib : Lib} (H6 : SixLeapCopy S Map lib) (HF : SixForkPark S Map lib) :
    SixParkRuns S Map lib (fun _ => True) := by
  intro env N P fp c a b _ Hd HA sup region g0 g1 L th nex G hE hT hr
  obtain ⟨c', a', b', fc, fa, fb, e, M6, Hc, Ha, Hb, -⟩ := id Hd
  obtain ⟨rfl, rfl, rfl⟩ := Nomm.n6.inj e
  have Ha0 : NextGC0 (S := S) (Map := Map) lib N env P fa a :=
    NextG7.to0 (NextG7.mono Ha fun _ hL => ⟨flat_of_entries hL, Or.inr hL⟩)
  have Hb0 : NextGC0 (S := S) (Map := Map) lib N env P fb b :=
    NextG7.to0 (NextG7.mono Hb fun _ hL => ⟨flat_of_entries hL, Or.inr hL⟩)
  by_cases hF : ForkStep L a b
  · exact HF env N P fp c a b Hd G ⟨hE.1, hF⟩ hT hr
  · exact runG7_sixLeap lib N env M6 Hc Ha0 Hb0 (annot_noAx0 HA.choose_spec.2) (HF env N P fp c a b Hd)
      (H6 env N P fp c a b Hd HA) G ⟨hE.1, hE.2.1, hE.2.2, hF⟩ hT hr

/-- **The `%6` heads that neither fork nor leap** (track RN1): both branches `+whole` (the product in one
register: a call, `%3`, `%4`, `%5`, an atom constant, a `%7` or hint over one) and `+pass-both` of them empty
(no part both take from one place of the subject).  Then `+leap` finds nothing at every goal and `+kerf`'s first
test holds, so the first step is `+kerf` or phase S (`sixParkRuns_calm`). -/
def sixCalm : Nomm → Prop
  | Nomm.n6 _ a b => (whole a && whole b) = true ∧ passBoth a b = some []
  | _ => False

/-- **A calm head never forks or leaps** (track RN1): `SixParkRuns` at `sixCalm` with NO premise (its goals
are empty: `+leap` over no parts is `some none`, then `KerfStep` or `SimpleStep` by `+none-equivalent`). -/
theorem sixParkRuns_calm {lib : Lib} : SixParkRuns S Map lib sixCalm := by
  intro env N P fp c a b hX _ _ sup region g0 g1 L th nex G hE hT hr
  obtain ⟨⟨u, o, rfl⟩, hK, hS⟩ := hE
  obtain ⟨hw, hp⟩ := hX
  have hl : leap (Lazy.mk (Sure.bunt : Sure S) [] [(o, Lazy.ofSure u)]) a b = some Option.none := by
    simp [leap, hp, leapLoop]
  cases hne : Lazy.noneEquivalentL (Lazy.mk (Sure.bunt : Sure S)
      (Lazy.mk (Sure.bunt : Sure S) [] [(o, Lazy.ofSure u)]).fork (Lazy.mk (Sure.bunt : Sure S) [] [(o, Lazy.ofSure u)]).bond) with
  | true => exact absurd ⟨hl, hne⟩ hS
  | false => exact absurd ⟨hl, hne, by rw [hw]; rfl⟩ hK

/-- **The parked `%6` head in the class** (track B27; was the premise `ParkSix` until B26): `ParkHalf`
at `SixHead`, through `parkHalf_at`: the head kept (`closed0_n6_ent`), parked where it `+kerf`s
(`Comp.nextG7_sixKerf` at the parked goal, flat by `flatFree_park`), at phase S (`Comp.nextG7_sixNone`),
and where it forks or leaps the hypothesis `SixParkRuns X` (track RN1: over the heads `X`; at every head it
is the premises `SixForkPark` (B28) and `SixLeapCopy` (B32), `sixParkRuns_all`; at `sixCalm` nothing). -/
theorem parkHalfSix (lib : Lib) {X : Nomm → Prop} (HR : SixParkRuns S Map lib X) :
    ParkHalf S Map lib (fun env N P fp p => (SixHead S Map lib env N P fp p ∧ SixAnn lib P fp p) ∧ X p) := by
  intro env N P spl f fp fq p q nm hH M hh Hd hk Hq sup0 region0 g00 g10 L0 th0 nex0 G0 hL0 h0
  obtain ⟨⟨Hd, HA⟩, hX⟩ := Hd
  obtain ⟨c, a, b, fc, fa, fb, rfl, M6, Hc, Ha, Hb, -⟩ := id Hd
  have Ha0 : NextGC0 (S := S) (Map := Map) lib N env P fa a :=
    NextG7.to0 (NextG7.mono Ha fun _ hL => ⟨flat_of_entries hL, Or.inr hL⟩)
  have Hb0 : NextGC0 (S := S) (Map := Map) lib N env P fb b :=
    NextG7.to0 (NextG7.mono Hb fun _ hL => ⟨flat_of_entries hL, Or.inr hL⟩)
  exact parkHalf_at lib env N P spl f fp fq _ q nm hH M hh (closed0_n6_ent lib N env M6 Hc Ha0 Hb0) hk Hq
    (fun {sup region g0 g1 L th nex hed tel gS g2 g3 nq np} G hL CA => by
      by_cases hK : KerfStep hed a b
      · left
        obtain ⟨-, -, hs, rfl, -⟩ := CA.parkS G
        intro _ _ _ _ _ _ G' hE hT hr
        obtain ⟨Q, Ru, g, -, r, T, Et⟩ := nextG7_sixKerf lib N env M6 Hc Ha0 Hb0 G'
          (by subst hE; exact ⟨(flatFree_park hs _).1, hK⟩) hT hr
        exact ⟨Q, Ru, fun gb hb _ => g gb hb fun _ _ h => False.elim h, fun _ _ _ => trivial, r, T, Et⟩
      by_cases hS : SimpleStep hed a b
      · left
        intro _ _ _ _ _ _ G' hE hT hr
        obtain ⟨Q, Ru, g, -, r, T, Et⟩ := nextG7_sixNone lib N env M6 Hc Ha0 Hb0 G' (by subst hE; exact hS) hT hr
        exact ⟨Q, Ru, fun gb hb _ => g gb hb fun _ _ h => False.elim h, fun _ _ _ => trivial, r, T, Et⟩
      · left
        obtain ⟨-, -, hs, rfl, -⟩ := CA.parkS G
        exact fun G' hE hT hr => HR env N P fp c a b hX Hd HA G' (by subst hE; exact ⟨⟨hs, _, rfl⟩, hK, hS⟩) hT hr)
      G0 hL0 h0

/-- **A part of a `%6` of the class** (track B25 as `SixBr`, the branches of a parked `%6` head; track
BP1's candidate, track B29 the one inductive with the parameter `hd`): pure of `shapeOK` with `hd`
(`nextG7_headF` at `headF`), or a calling `TailAnn` chain without `%6` calling at an axis, not pure
(`nextG7_tailAnn`).  The branches of `NextAnn.six` are of `SixPart headF`; the TEST of `NextAnn.n6`,
`NextAnn.six` and `HalfAnn.n6` is of `SixPart (fun _ => true)` (track B29: a test that calls, the
`+past-fork` row of `DirFragDone`; `SixPart.doneGS_pick`). -/
inductive SixPart (hd : Nomm → Bool) (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) :
    (Noun → Prop) → Noun → Nomm → Prop
  | pure {P f nm} : Annot lib code P f nm → nm.pure = true → Comp.shapeOK nm = true → hd nm = true →
      SixPart hd lib code env P f nm
  | call {P f nm} : TailAnn lib code env P f nm → sixCount nm = 0 → callsAt0 nm = true → nm.pure = false →
      SixPart hd lib code env P f nm

/-- **A `SixPart headF` branch is in the class at flat flag-free goals.** -/
theorem SixPart.nextG7 {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : SixPart headF lib code env P f nm) :
    NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P f nm := by
  cases h with
  | pure hA hp hs hh => exact nextG7_headF lib N env (frag0_of_annot hok hA hp hs) hh
  | call hT h6 h0 hpf =>
    exact NextG7.mono (E' := fun L => Flat L ∧ FlagFree L) (nextG7_tailAnn hok hcn hT h6 h0)
      fun _ hL => Or.inr ⟨hpf, hL.1⟩

/-- **A `SixPart` is annotated** (track B31: the calling one too, `TailAnn.annot`; the pure-ness
hypothesis dropped). -/
theorem SixPart.annot {hd : Nomm → Bool} {lib : Lib} {code : Bell → Option Nomm} {env : CallEnv}
    {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : SixPart hd lib code env P f nm) :
    Annot lib code P f nm := by
  cases h with
  | pure hA => exact hA
  | call hT => exact hT.annot

/-- **A `SixPart` is in the class at entry-free goals** (track B32; the test field of `SixHead`): the pure part
by `frag0_all`, the calling chain by `nextGC0_tailAnn`. -/
theorem SixPart.nextGC0 {hd : Nomm → Bool} {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code)
    {env : CallEnv} {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : SixPart hd lib code env P f nm) : NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  cases h with
  | pure hA hp hs _ => exact (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hp hs)).1
  | call hT h6 h0 _ => exact nextGC0_tailAnn hok hcn hT h6 h0

/-- **A `SixPart` is in the class at `%pick`** (track B29; the test of a `%6`): the pure part by
`frag0_all`, the calling chain by `doneGS_tailAnn` at `pk = true` (its call block by `callBlockPick`, track B30). -/
theorem SixPart.doneGS_pick {hd : Nomm → Bool} {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code)
    {env : CallEnv} {N : Needs} (hcn : CalleeNeeds env N) {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (h : SixPart hd lib code env P f nm) : DoneGS S Map lib N env P f nm true := by
  cases h with
  | pure hA hp hs _ =>
    intro _ _ _ _ _ goal
    exact (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hp hs)).2.2 goal
  | call hT _ _ _ =>
    intro _ _ _ _ _ goal
    exact doneGS_tailAnn hok hcn hT goal

/-- **What runs in the class at entry-free goals with a parked part** (track B10): `TailAnn` without
`%6` with its calls at an axis (`nextGC0_tailAnn`), `ConsPark` (`ConsPark.nextGC0`, B9), a parked
half over a part of the kind (`HalfAt`, `ParkHalf`), and `[10 [a v] q]` with `q` of the kind and
hinted, over a pure `v` without `%6` (its result parked, `nextGC0_tenPark`, B9); B14 (`halfC`): a parked
half whose two parts are hinted, `p` a `TailAnn` chain without `%6` calling at an axis (member 8); B15:
`q` of the kind (`q`'s result parked behind `p` with its entries, `runOKGen_park`), and `[7 p q]` with
`p` pure of `consShape` over `q` of the kind (`n7c`) or `p` of the kind over `q` a `TailAnn` chain
without `%6` calling at an axis (`n7x`): member 7; B23: `half`'s `p` of `headF` (`nextG7_headF`, a `%7`
over a `%4` first at the parked goal: the one nomm of real code outside `HalfAnn` before); `n6`: a `%6`
with a pure `shapeOK` test over branches of the kind (`closed0_n6`; TESTED first, `BakeDirDone` section
`Track B23`: with it 1,428 more of B22's 12,714 calling harness nomms are in `HalfAnn`); B24: `n7x`
takes `q` of the kind with `SevenRes`: `TailCalls` and no `%6` (its results have no entry; a `TailAnn` `q`
before), or flat results (`FlatK`) under a calling chain `p`; and `cpark` takes a hinted head of the kind
(`ConsPark`'s `TailAnn` chain before; `nextGC0_consPark` asks `NextGC0` of it): TESTED first
(`BakeDirDone`, section `Track B24`), 2,223 more of B22's 12,714 harness nomms in `HalfAnn`.  B25:
`six`, a parked half whose head is a `%6` over branches of `SixBr` (pure or hinted), by the named
premise `ParkSix` (`ParkHalf` at `SixHead`: the `%6` is not in `NextG7` at the parked goal where it
forks it): TESTED first (`BakeDirDone`, section `Track B25`), 2,064 more of B22's 12,714 harness
nomms in `HalfAnn`.  Track B29: the TEST of `n6` and `six` is of `SixPart (fun _ => true)` (pure of
`shapeOK`, or a calling chain; `SixPart.doneGS_pick`; its call block by `callBlockPick` since B30): BP1's `+past-fork` row, 4,128 more
of B22's harness nomms in `HalfAnn` (`checks/Glue/BakeDirPast.lean`). -/
inductive NextAnn (X : Nomm → Prop) (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | tail {P f nm} : TailAnn lib code env P f nm → sixCount nm = 0 → callsAt0 nm = true →
      NextAnn X lib code env P f nm
  | cpark {P a1 a2 b p q} : NextAnn X lib code env P (C a1 a2) p → hinted env.cod p = some true →
      Annot lib code P b q → q.pure = true → Comp.shapeOK q = true →
      NextAnn X lib code env P (C (C a1 a2) b) (Nomm.cons p q)
  | half {spl P f fp fq p q nm} : HalfAt spl p q nm → MinkCC lib P spl.K f fp fq → hinted env.cod q = some true →
      Annot lib code P fp p → p.pure = true → Comp.shapeOK p = true → headF p = true →
      NextAnn X lib code env P fq q → NextAnn X lib code env P f nm
  | ten {P a fv fq v q} : a ≠ 0 → hinted env.cod q = some true → Annot lib code P fv v → v.pure = true →
      Comp.shapeOK v = true → sixCount v = 0 → NextAnn X lib code env P fq q →
      NextAnn X lib code env P (n3 (A 10) (n2 (A a) fv) fq) (Nomm.n10 a v q)
  | halfC {spl P f fp fq p q nm} : HalfAt spl p q nm → MinkCC lib P spl.K f fp fq → hinted env.cod q = some true →
      hinted env.cod p = some true → TailAnn lib code env P fp p → sixCount p = 0 → callsAt0 p = true →
      NextAnn X lib code env P fq q → NextAnn X lib code env P f nm
  | n7c {P b c p q} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true → Comp.consShape p = true →
      NextAnn X lib code env (Img lib P b) c q → NextAnn X lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n7x {P b c p q} : NextAnn X lib code env P b p → NextAnn X lib code env (Img lib P b) c q →
      SevenRes lib code env P b p q → NextAnn X lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n6 {P b c d p q r} : SixPart (fun _ => true) lib code env P b p →
      NextAnn X lib code env P c q → NextAnn X lib code env P d r →
      NextAnn X lib code env P (n4 (A 6) b c d) (Nomm.n6 p q r)
  | six {spl P f fq q nm c a b fc fa fb} : X (Nomm.n6 c a b) → HalfAt spl (Nomm.n6 c a b) q nm →
      MinkCC lib P spl.K f (n4 (A 6) fc fa fb) fq → hinted env.cod q = some true →
      SixPart (fun _ => true) lib code env P fc c →
      SixPart headF lib code env P fa a → SixPart headF lib code env P fb b →
      ((Nomm.n6 c a b).pure = true ∨ hinted env.cod (Nomm.n6 c a b) = some true) →
      NextAnn X lib code env P fq q → NextAnn X lib code env P f nm

/-- **`NextAnn` is in the class at entry-free goals** (the parked half by `parkHalf`: over a pure
`p` of `consShape` through `NextGCS`, over a hinted `TailAnn` chain through `nextG7_tailAnn`; the
`%7`s by `closed0_n7`; B23: the parked head of `headF` by `nextG7_headF`, the `%6` by `closed0_n6`;
B25: the parked `%6` head by the premise `ParkSix`; B32: `parkHalfSix`, the leap by the copy-step premise
`SixLeapCopy`; RN1: over the heads `X` that `six` admits, by the hypothesis `SixParkRuns X`). -/
theorem nextGC0_nextAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {env : CallEnv}
    {N : Needs} (hcn : CalleeNeeds env N) {X : Nomm → Prop} (HR : SixParkRuns S Map lib X)
    {P : Noun → Prop}
    {f : Noun} {nm : Nomm} (h : NextAnn X lib code env P f nm) : NextGC0 (S := S) (Map := Map) lib N env P f nm := by
  induction h with
  | tail hT h6 h0 => exact nextGC0_tailAnn hok hcn hT h6 h0
  | cpark _ hh hA hqp hs ihp =>
    exact nextGC0_consPark lib N env (minkCC_cons lib _ ⟨_, _, rfl⟩ _) hh hqp (minkEq_annot hok hqp hA) ihp
      (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hqp hs)).1
  | half hH M hh hA hp hs hc _ ihq =>
    exact parkHalf (S := S) (Map := Map) lib env N _ _ _ _ _ _ _ _ hH M hh
      (nextG7_headF lib N env (frag0_of_annot hok hA hp hs) hc) (Or.inl ⟨hp, minkEq_annot hok hp hA⟩) ihq
  | @halfC spl P f fp fq p q nm hH M hh hhp hTp hp6 hp0 _ ihq =>
    have hpf : p.pure = false := Bool.eq_false_iff.mpr fun e => by rw [hinted_pure env.cod p e] at hhp; cases hhp
    have Hp7 : NextG7 (S := S) (Map := Map) (fun L => Flat L ∧ FlagFree L) lib N env P fp p :=
      NextG7.mono (E' := fun L => Flat L ∧ FlagFree L) (nextG7_tailAnn hok hcn hTp hp6 hp0) fun _ hL => Or.inr ⟨hpf, hL.1⟩
    intro sup region g0 g1 L th nex G hL hr
    exact parkHalf (S := S) (Map := Map) lib env N P spl f fp fq p q nm hH M hh Hp7 (Or.inr hhp) ihq G hL hr
  | n7c hb hp hs hc _ ihq =>
    exact closed0_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _)
      (NextGCS.to7 (nextGCS_shape (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs) hc)
        (tagCA_shape env hc)) (fun _ => trivial) ihq
  | n7x _ _ hR ihp ihq =>
    obtain ⟨E, Hp, hE⟩ := hR.g7 hok hcn ihp
    exact closed0_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _) Hp hE ihq
  | @ten P a fv fq v q ha hh hA hvp hs h6 _ ihq =>
    exact nextGC0_tenPark lib N env (minkCC_ten lib P ha fv fq) hh hvp (minkEq_annot hok hvp hA) ihq
      (frag0_all (S := S) (Map := Map) lib N env (frag0_of_annot hok hA hvp hs)).1
  | n6 hc _ _ iha ihb =>
    exact closed0_n6 (S := S) (Map := Map) lib N env (minkC6_six lib _ _ _ _) (hc.doneGS_pick hok hcn) iha ihb
  | @six spl P f fq q nm c a b fc fa fb hX hH M hh hc ha hb hk _ ihq =>
    have hA := Annot.n6 hc.annot ha.annot hb.annot
    intro sup region g0 g1 L th nex G hL hr
    exact parkHalfSix lib HR env N P spl f _ fq _ q nm hH M hh
      ⟨⟨⟨c, a, b, fc, fa, fb, rfl, minkC6_six lib P fc fa fb, hc.doneGS_pick hok hcn,
        ha.nextG7 hok hcn, hb.nextG7 hok hcn, hc.nextGC0 hok hcn⟩, ⟨code, hok, hA⟩⟩, hX⟩
      (hk.imp (fun hp => ⟨hp, minkEq_annot hok hp hA⟩) id) ihq G hL hr

/-- **The members with a parked part, under `%done`** (track B10): `TailAnn`; `NextAnn` at a cons
(`doneGS_of_nextGC0`); `[7 p q]` with `p` pure of `consShape` (B15: or of `tenShape`) over the kind, or
with `p` of `NextAnn` over `q` of `TailAnn` without `%6` (whose results have no entry); `[6 c a b]` with
`c` pure over the kind.  EXECUTED (`BakeDirCheck`, section `HalfAnn`): 84 of the 84 members (the 72 of
`TailAnn`, member 11 of `ConsPark`, members 1 to 6, 9 and 10; B14 member 8 through `NextAnn.halfC`; B15
member 7 through `halfC` over a `q` of `NextAnn` and `NextAnn.n7c`, `n7x`, member 12 through `n7c` at a
`p` of `tenShape`).  Track B24: `top` at a `%10` too (`doneGS_of_nextGC0`), and `n7x` over a `q` of
`HalfAnn` with `SevenRes` (`TailCalls` and no `%6`, a `TailAnn` `q` before; or `FlatK` under a calling
chain `p`); with `NextAnn.cpark` over a hinted head of the kind: TESTED first (`BakeDirDone`, section
`Track B24`), 2,748 more of B22's 12,714 calling harness nomms (8,430 left).  Track B29: the test of `n6` is
of `SixPart (fun _ => true)` (as `NextAnn`'s). -/
inductive HalfAnn (X : Nomm → Prop) (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) : (Noun → Prop) → Noun → Nomm → Prop
  | tail {P f nm} : TailAnn lib code env P f nm → HalfAnn X lib code env P f nm
  | top {P f nm} : NextAnn X lib code env P f nm → ((∃ p q, nm = Nomm.cons p q) ∨ ∃ a v q, nm = Nomm.n10 a v q) →
      HalfAnn X lib code env P f nm
  | n7c {P b c p q} : Annot lib code P b p → p.pure = true → Comp.shapeOK p = true →
      (Comp.consShape p || tenShape p) = true →
      HalfAnn X lib code env (Img lib P b) c q → HalfAnn X lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n7x {P b c p q} : NextAnn X lib code env P b p → HalfAnn X lib code env (Img lib P b) c q →
      SevenRes lib code env P b p q → HalfAnn X lib code env P (n3 (A 7) b c) (Nomm.n7 p q)
  | n6 {P b c d p q r} : SixPart (fun _ => true) lib code env P b p →
      HalfAnn X lib code env P c q → HalfAnn X lib code env P d r →
      HalfAnn X lib code env P (n4 (A 6) b c d) (Nomm.n6 p q r)

/-- **`HalfAnn` is in the class under `%done`** (`DoneGS`; the parked half by `parkHalf`): `doneGS_tailAnn`,
`doneGS_of_nextGC0` at a cons of `NextAnn`, `cm2_done_n7` (`p` in `NextGCS` of `consShape`, B15: or of
`tenShape` by `tenShapeG7` (track B22; a premise since B15), or in `NextGC0` with `q`'s results
entry-free, `entries_tailCalls`), `cm2_done_n6`. -/
theorem doneGS_halfAnn {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code)
    {env : CallEnv} {N : Needs} (hcn : CalleeNeeds env N) {X : Nomm → Prop} (HR : SixParkRuns S Map lib X)
    {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (h : HalfAnn X lib code env P f nm) : DoneGS S Map lib N env P f nm false := by
  induction h with
  | tail hT => exact doneGS_tailAnn hok hcn hT
  | top hA hs =>
    exact doneGS_of_nextGC0 (hs.elim Or.inl fun h => Or.inr (Or.inr (Or.inr h))) (nextGC0_nextAnn hok hcn HR hA)
  | @n7c P b c p q hb hp hs hc _ ihq =>
    intro _ _ _ _ _ goal
    have Hp : NextG7 (S := S) (Map := Map) (fun _ => True) lib N env P b p := by
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact NextGCS.to7 (nextGCS_shape (S := S) (Map := Map) lib N env (frag0_of_annot hok hb hp hs) hc)
          (tagCA_shape env hc)
      · exact tenShapeG7 env N P b p (frag0_of_annot hok hb hp hs) hc
    exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _) Hp (fun _ => trivial) ihq goal
  | n7x hA _ hR ihq =>
    intro _ _ _ _ _ goal
    obtain ⟨E, Hp, hE⟩ := hR.g7 (S := S) (Map := Map) hok hcn (nextGC0_nextAnn hok hcn HR hA)
    exact cm2_done_n7 (S := S) (Map := Map) lib N env (minkC7_seven lib _ _ _) Hp hE ihq goal
  | n6 hc _ _ iha ihb =>
    intro _ _ _ _ _ goal
    exact cm2_done_n6 (S := S) (Map := Map) lib N env (minkC6_six lib _ _ _ _) (hc.doneGS_pick hok hcn) iha ihb goal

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
proved (`parkHalf`), so `rawNaryD_dirFrag` asks this premise and `DirFragLabs` only.  Track B14: member
8 is in `HalfAnn` (`NextAnn.halfC`; its first part runs at the parked goal, `nextG7_tailAnn`), so this
premise is asked at members 7 and 12 (`BakeDirCheck`, section `HalfAnn`: 82 of 84): member 7 parks a
result WITH entries (`+past` behind a hinted head of a tail whose `%10` keeps a parked half by `[0 28]`;
`runOKGen_park` parks entry-free results only), member 12 runs a pure `%10` at a goal with entries
(`+into` at a lazy goal: no `NextGCS` lemma for `%10`).  Track B15: `runOKGen_park` parks any result
(its entries go along, up to order), `halfC` takes any `q` of `NextAnn`, and `NextAnn` has the `%7`s
`n7c` and `n7x`: member 7 is in `HalfAnn` (83 of 84), so this premise is asked at member 12 only;
and `HalfAnn.n7c` takes a head of `tenShape` given the named premise `TenShapeG7` (a pure `%10` of
`consShape` parts in the class at every goal): member 12 is in `HalfAnn` too (84 of 84), so on the 84
members this premise is asked at none (it stays a premise for the class beyond them).  Track B23:
`NextAnn.half` takes a parked head of `headF` (`nextG7_headF`: a `%7` whose second part runs a `%4`
first at the parked goal, `nextG7_n4` at flat flag-free goals), so on real code this premise is asked
at NO compile: `checks/Glue/BakeDirDone.lean`, section `Track B22: the parked head`, `halfAnnF` over the
Lean `headF`: 164 of the 164 `%done` compiles of `DirFrag` and the 84 members; it stays a premise for
the class beyond real code (the map of that file's last section).  Track B24: `HalfAnn` has a `%10`
top and `%7`s over a `q` of the class with `SevenRes` (`TailCalls`, or flat results under a calling
chain), and `NextAnn.cpark` takes a hinted head of the kind, so of B22's 12,714 harness nomms 8,430 are
outside (`BakeDirDone`, section `Track B24`: 4,640 call in a `%6` test, `+past-fork`; every other one
asks the class at a flat goal with an entry).  Track B25: `NextAnn.six` takes a parked `%6` head over
branches of `SixBr` given the named premise `ParkSix` (the lift of `NextAnn` to `NextG7` at flat
flag-free goals is FALSE at its `%6`: `+fork` re-points the goal's entry; `BakeDirDone`, section `Track
B25`), so 6,366 of the 12,714 are outside (4,640 in a `%6` test; the rest a `%6` head or a call chain
at the flat results of a `%7`'s second part, and cons with both parts hinted, `restK`).  Track B29: the
test of `NextAnn.n6`, `NextAnn.six`, `HalfAnn.n6` is of `SixPart (fun _ => true)` (a calling test too), so
of the 4,640 that call in a `%6` test 4,128 are in `HalfAnn` (BP1, `checks/Glue/BakeDirPast.lean`): 2,238
of the 12,714 are outside (the 512 left of that row: a cons with both parts hinted 288, the `%7` row 224;
and B25's 1,726). -/
def DirFragDone (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (code : Bell → Option Nomm) (env : CallEnv) (N : Needs) (P : Noun → Prop) (f : Noun) (nm : Nomm),
    CodeOK lib code → Annot lib code P f nm → PureBut (DirCall lib env) nm → Comp.shapeOK nm = true →
    CalleeNeeds env N → ¬ HalfAnn (fun _ => True) lib code env P f nm → DoneGS S Map lib N env P f nm false

/-- **The labels of `DirFrag`'s runs are apart** (PROVED, track B19: `dirFragLabs`, by `Comp.nodup_done`;
no longer a premise of `rawNaryD_dirFrag`): the run under
`%done` from `gen0` of a member with cold `%6` tests (`sixCold`) has its entries' labels pairwise
distinct (what `+coerce-lazy`'s spec reads, with the jump at no label; `RunOKGD` asks only `LabDisj`).
Track B18: asked at `shapeDeep` nomms (with `shapeOK` it was FALSE: `shapeOK` stops at a call, and
its `noSix` does not count a call's `%6`, so a root fork reached a hinted `p` that parks it, at
`[2 [7 [[[0 1] CALL] [0 1]] [6 [0 2] [0 2] [0 3]]] [1 k] bl]` and at `[7 [[[0 1] CALL] [0 1]]
[2 [6 [0 2] [0 2] [0 3]] [1 k] bl]]`, labels `[12, 5, 6, 10, 5, 6]` and `[13, 5, 6, 11, 5, 6]`; 1,431 of
8,960 such nomms repeat a label: `checks/Glue/BakeDirHot.lean`, section `The shape inside calls`;
`DirFrag` asks `shapeDeep` now, which the 84 members have).  Track B17: asked at `sixCold` nomms only
(a pure narrowing: without it the premise was FALSE, at `[6 CALL [0 2] [0 3]]`, see `DirFragHot`); TESTED on the cold class (`checks/Glue/BakeDirHot.lean`):
23,439 harness nomms at `%done`, all apart; and the ghost-position clause (every label of a result at
one place, the goal's labels where the goal had them) at 41,376 runs from 326 `%next` goals (a goal
with a root fork at `consShape` nomms only, the only ones `shapeOK` code runs there), all hold.  Track B16: the jump part is
PROVED and no longer asked (`Comp.jump_not_label_done`, `Ska/CompGenJump.lean`: at every run of
`runLC`, a goal whose labels lie below its jump gives a result whose labels lie below its jump, so
under `%done` the jump is above every label); the premise asks the labels' nodup only.  EXECUTED at the 84 members
(`BakeDirCheck`, section `DirFrag's labels`): 84 of 84; and (track B6) on 14,096 small nomms of the
class beyond them (section `DirFragLabs beyond the members`: `%6` forks split by a cons-shaped `p`,
merged again by `+copy` at their label): all apart.  A proof needs a label clause across the whole tree
of entries, kept by `splitL` / `fromL` (sub-trees), `%6` (fresh labels) and `copyLazyL` (`mergeForks`:
the two trees agree where they share a label).  Track B7: asked only outside `TailCalls` without
`%6` (there the result has no entry, `entries_tailCalls`, so the jump alone is apart): at 49 of the 84
members (`BakeDirCheck`, section `The 12 off-tail members park`, `tailCallsB`).  Track B15 (TEST,
`BakeDirCheck` section `The jump above the labels`): the result's jump is ABOVE every label of its
entries at `%done` (84 members, 14,096 small nomms) and, as a relative run fact, at `%next` goals with
entries whose jump is above their labels (16,000 runs of small nomms, 3,360 of the members, all hold);
so the jump part of this premise is a run clause to carry (goal's jump above its labels gives the
result's; NOT PROVED: expected from a fresh block's jump at `+split`, `+into`, `+copy`, `+past`, `%6`'s
test over its branches, and the goal's jump over sub-trees of its labels at `+from`); the labels' part
needs the tree-wide clause (`mergeForks`). -/
def DirFragLabs (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (env : CallEnv) (nm : Nomm), PureBut (DirCall lib env) nm → Comp.shapeDeep nm = true →
    ¬ (TailCalls env nm ∧ sixCount nm = 0) → sixCold env nm = true →
    ∀ {nex : Comp.NextL S} {gE : Comp.Gen Map}, runLC env Option.none nm (CGoalL.done : CGoalL S) []
      (gen0 : Comp.Gen Map) = some (nex, gE) → ((entries nex.laz).map Prod.fst).Nodup

/-- **`DirFragLabs` holds** (track B19): the places' run invariant `Comp.runPL_runLC`
under `%done` (`Comp.nodup_done`), at `shapeDeep` nomms with cold tests. -/
theorem dirFragLabs {lib : Lib} : DirFragLabs S Map lib :=
  fun _ _ _ hs _ hc _ _ hr => Comp.nodup_done hs hc hr

/-- **The members with a hinted `%6` test** (PROVED, track B20: `dirFragHot`, from `rawNaryD_dirFrag`;
no longer a premise of it; track B17 named it): the raw
contract on the members of `DirFrag` that are not `sixCold`.  The route of `rawNaryD_dirFrag` (the
d = true top, `finishLFC_bellContractGBN`) asks the result's labels apart, and at a hinted `%6` test
`+past-fork` repeats them BY DESIGN: it wraps each branch `[o laz]` in the shell `[o [*sure ~ [o laz]~]]`
(`nock-compilation.hoon`, `++  past-fork`; the model's `pastFork` is the same), so `o` is the label
of the branch and of the bond under it.  EXECUTED (`checks/Glue/BakeDirHot.lean`): `[6 CALL [0 2]
[0 3]]` at `%done` has the labels `[3, 3, 4, 4]` (the old `DirFragLabs`, without `sixCold`, was FALSE:
with the callee's need `this`, `CalleeNec` holds at every `lib`); of 21,549 hot nomms of the harness,
21,486 repeat a label and all 21,549 have their labels apart once the shells' entries are left out (a
shell's sure need is `none`, so its `+coerce-lazy` adds nothing).  Track B19: that route (the top over
`deshell`) is FALSE as stated, a shell's sure has looks at 38 of 5,388 hot nomms.  Track B20: the top
reads the labels PER LABEL (`Comp.finishTopF_genB`: one piece of ops per entry at a label, their fills
composed by `LabDisj`, which `RunOKGD` has; `Comp.coerceLazyL_spec` without `Nodup`), so the hot
members go the cold ones' way.  TESTED first (`checks/Glue/BakeDirHot.lean`, section `Track B20`):
`LabDisj` at all 21,549 hot nomms of the harness (21,486 repeat a label), and the pieces clause (the
block at each label is its entries' pieces, the last coerced first, in front of the run's body) at all
5,388 of `hotS`, at `this` and at a pair. -/
def DirFragHot (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  RawNaryD S Map lib fun env N bl cape bake nm => DirFrag lib env N bl cape bake nm ∧ sixCold env nm = false

/-- **More heads, more members** (track RN1). -/
theorem NextAnn.mono {X X' : Nomm → Prop} (hX : ∀ p, X p → X' p) {lib : Lib} {code : Bell → Option Nomm}
    {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : NextAnn X lib code env P f nm) :
    NextAnn X' lib code env P f nm := by
  induction h with
  | tail hT h6 h0 => exact NextAnn.tail hT h6 h0
  | cpark _ hh hA hqp hs ihp => exact NextAnn.cpark ihp hh hA hqp hs
  | half hH M hh hA hp hs hc _ ihq => exact NextAnn.half hH M hh hA hp hs hc ihq
  | ten ha hh hA hvp hs h6 _ ihq => exact NextAnn.ten ha hh hA hvp hs h6 ihq
  | halfC hH M hh hhp hTp hp6 hp0 _ ihq => exact NextAnn.halfC hH M hh hhp hTp hp6 hp0 ihq
  | n7c hb hp hs hc _ ihq => exact NextAnn.n7c hb hp hs hc ihq
  | n7x _ _ hR ihp ihq =>
    exact NextAnn.n7x ihp ihq hR
  | n6 hc _ _ iha ihb => exact NextAnn.n6 hc iha ihb
  | six hx hH M hh hc ha hb hk _ ihq => exact NextAnn.six (hX _ hx) hH M hh hc ha hb hk ihq

theorem HalfAnn.mono {X X' : Nomm → Prop} (hX : ∀ p, X p → X' p) {lib : Lib} {code : Bell → Option Nomm}
    {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} (h : HalfAnn X lib code env P f nm) :
    HalfAnn X' lib code env P f nm := by
  induction h with
  | tail hT => exact HalfAnn.tail hT
  | top hA hs => exact HalfAnn.top (hA.mono hX) hs
  | n7c hb hp hs hc _ ihq => exact HalfAnn.n7c hb hp hs hc ihq
  | n7x hA _ hR ihq => exact HalfAnn.n7x (hA.mono hX) ihq hR
  | n6 hc _ _ iha ihb => exact HalfAnn.n6 hc iha ihb

/-- **The raw n-ary contract on any class whose members are in the class under `%done`, nothing baked**
(track RN1: the core of `rawNaryD_dirFrag`, `finishLFC_bellContractGBN` at `d = true`, the jump at no label by
`jump_not_label_done`): `rawNaryD_dirFrag` (on `DirFrag`, three premises) and `rawNaryD_halfFrag` (on the
members of `HalfAnn`, no `DirFragDone`) are its instances. -/
theorem rawNaryD_done {lib : Lib} {FN : NaryClass}
    (hD : ∀ (code : Bell → Option Nomm) (env : CallEnv) (N : Needs) (bl : Bell) (cape : Cape)
      (bake : Comp.Need → Comp.Need × List (Nat × Noun)) (nm : Nomm), CodeOK lib code →
      Annot lib code (SkaModel.Fits bl.less) bl.fol nm → FN env N bl cape bake nm → CalleeNeeds env N →
      DoneGS S Map lib N env (SkaModel.Fits bl.less) bl.fol nm false ∧ ∀ ned, bake ned = (ned, [])) :
    RawNaryD S Map lib FN := by
  intro code bl nm env ord cape data bake s N hok hA hbl hn hf hc h
  obtain ⟨D, hb⟩ := hD code env N bl cape bake nm hok hA hf hc
  refine finishLFC_bellContractGBN N (d := true) (fun {nex gE} hr => ?_) hbl hn hb h
  exact ⟨(D CGoal.done rfl (by simp [gen0]) rfl upBelow_gen0 clear_gen0 condBelow_gen0 hr).1, jump_not_label_done hr⟩

/-- **The members of `HalfAnn` with nothing baked** (track RN1; the class of the contract with no premise): a
nomm with a `HalfAnn X` derivation on the bell's subjects and formula under SOME code table of `CodeOK` (the
run fact `DoneGS` does not see the table), nothing baked.  No `PureBut`, no `shapeDeep`: the contract does not
read them on `HalfAnn`.  Every real compile is in it at `X` false (164 of the 164 `%done` compiles of `DirFrag`
and the 84 members are in `HalfAnn` without `six`: `checks/Glue/BakeDirDone.lean`, `halfAnnF`; `HalfAnn.mono`). -/
def HalfFrag (lib : Lib) (X : Nomm → Prop) : NaryClass := fun env _ bl _ bake nm =>
  (∃ code : Bell → Option Nomm, CodeOK lib code ∧ HalfAnn X lib code env (SkaModel.Fits bl.less) bl.fol nm) ∧
    ∀ ned, bake ned = (ned, [])

/-- **The class grows with the heads** (track RN1). -/
theorem halfFrag_mono {lib : Lib} {X X' : Nomm → Prop} (hX : ∀ p, X p → X' p) {env : CallEnv} {N : Needs}
    {bl : Bell} {cape : Cape} {bake : Comp.Need → Comp.Need × List (Nat × Noun)} {nm : Nomm}
    (h : HalfFrag lib X env N bl cape bake nm) : HalfFrag lib X' env N bl cape bake nm :=
  ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.mono hX⟩, h.2⟩

/-- **The raw n-ary contract on `DirFrag`** (`finishLFC_bellContractGBN` at `d = true`): `DoneGS` of
the member (`doneGS_halfAnn` on `HalfAnn`, its `tenShape` heads by `tenShapeG7` (track B22; the
premise `TenShapeG7` since B15), else `DirFragDone`), the jump at no label by `jump_not_label_done`
(track B16).  Track B20: the top
reads the labels per label (`LabDisj`, in `RunOKGD`), so neither the labels apart (`dirFragLabs`,
track B19) nor `DirFragHot` (the members with a hinted `%6` test, whose labels repeat, track B17) is
asked any more.  Track B25: also the named premise `ParkSix` (the parked `%6` head, `NextAnn.six`; at no
real compile and none of the 84 members); track B28: and `SixForkPark` (that head where it forks, alone);
track B32: `ParkSix` replaced by `SixLeapCopy` (the copy step of that head where it leaps, alone).  Track RN1: an
instance of `rawNaryD_done`, the statement unchanged; on the members of `HalfAnn` with calm `%6` heads the
contract has NO premise (`rawNaryD_halfCalm`). -/
theorem rawNaryD_dirFrag {lib : Lib} (H : DirFragDone S Map lib) (H6 : SixLeapCopy S Map lib)
    (HF : SixForkPark S Map lib) :
    RawNaryD S Map lib (DirFrag lib) :=
  rawNaryD_done fun code env N bl cape bake nm hok hA hf hc => by
    refine ⟨?_, hf.2.2⟩
    by_cases ht : HalfAnn (fun _ => True) lib code env (SkaModel.Fits bl.less) bl.fol nm
    · exact doneGS_halfAnn hok hc (sixParkRuns_all H6 HF) ht
    · exact H code env N _ _ nm hok hA hf.1 (shapeOK_of_deep hf.2.1) hc ht

/-- **The raw n-ary contract on the members of `HalfAnn X`** (track RN1): from `SixParkRuns X` alone (no
`DirFragDone`: the class is where `doneGS_halfAnn` applies). -/
theorem rawNaryD_halfFrag {lib : Lib} {X : Nomm → Prop} (HR : SixParkRuns S Map lib X) :
    RawNaryD S Map lib (HalfFrag lib X) :=
  rawNaryD_done fun code env N bl cape bake nm _ _ hf hc =>
    ⟨doneGS_halfAnn hf.1.choose_spec.1 hc HR hf.1.choose_spec.2, hf.2⟩

/-- **THE RAW N-ARY CONTRACT WITH NO PREMISE, on the class real code is in** (track RN1): the members of
`HalfAnn` whose parked `%6` heads are calm (`sixCalm`: they neither fork nor leap), nothing baked.  It holds
the class without `six` (`halfFrag_mono`), where every real compile is. -/
theorem rawNaryD_halfCalm {lib : Lib} : RawNaryD S Map lib (HalfFrag lib sixCalm) :=
  rawNaryD_halfFrag sixParkRuns_calm

/-- **`DirFragHot` holds** (track B20): `rawNaryD_dirFrag` on the class's part with a hinted test. -/
theorem dirFragHot {lib : Lib} (H : DirFragDone S Map lib) (H6 : SixLeapCopy S Map lib) (HF : SixForkPark S Map lib) :
    DirFragHot S Map lib :=
  fun code bl nm env ord cape data bake s N hok hA hbl hn hf hc h =>
    rawNaryD_dirFrag H H6 HF code bl nm env ord cape data bake s N hok hA hbl hn hf.1 hc h

#check @TailAnn
#check @doneGS_tailAnn
#check @TailCalls
#check @TailAnn.tailCalls
#check @entries_tailCalls
#check @callsAt0
#check @nextGC0_tailAnn
#check @nextG7_tailAnn
#check @goal_ofSure
#check @DirFragDone
#check @ConsPark
#check @doneGS_consPark
#check @ConsPark.nextGC0
#check @HalfAt
#check @ParkHalf
#check @parkHalf
#check @parkHalf_at
#check @parkHalfSix
#check @NextAnn
#check @SixHead
#check @SixAnn
#check @TailAnn.annot
#check @SixPart.annot
#check @SixLeapCopy
#check @SixForkPark
#check @SixPart
#check @SixPart.nextG7
#check @SixPart.annot
#check @SixPart.doneGS_pick
#check @SixPart.nextGC0
#check @nextGC0_nextAnn
#check @HalfAnn
#check @FlatK
#check @FlatK.flatAt
#check @SevenRes
#check @SevenRes.g7
#check @doneGS_halfAnn
#check @tenShape
#check @TenShapeG7
#check @tenShapeG7
#check @entFree4
#check @headF
#check @nextG7_entFree4
#check @nextG7_headF
#check @DirFragLabs
#check @dirFragLabs
#check @DirFragHot
#check @dirFragHot
#check @rawNaryD_dirFrag
#check @SixParkRuns
#check @sixParkRuns_all
#check @sixCalm
#check @sixParkRuns_calm
#check @NextAnn.mono
#check @HalfAnn.mono
#check @rawNaryD_done
#check @HalfFrag
#check @halfFrag_mono
#check @rawNaryD_halfFrag
#check @rawNaryD_halfCalm
#check @qDirect_of_annot
#check @PureBut
#check @pureBut_none
#check @PureBut.mono
#check @DirCall
#check @DirFrag
#check @dirFrag_of_frag0B
#print axioms rawNaryD_dirFrag
#print axioms tenShapeG7
#print axioms dirFragHot
#print axioms qDirect_of_annot
#print axioms pureBut_none
#print axioms nextGC0_tailAnn
#print axioms doneGS_consPark
#print axioms doneGS_halfAnn
#print axioms parkHalf
#print axioms parkHalfSix
#print axioms nextG7_tailAnn
#print axioms nextGC0_nextAnn
#print axioms FlatK.flatAt
#print axioms SevenRes.g7
#print axioms SixPart.nextG7
#print axioms SixPart.doneGS_pick
#print axioms SixPart.nextGC0
#print axioms rawNaryD_dirFrag
#print axioms rawNaryD_halfCalm
#print axioms sixParkRuns_calm
#print axioms doneGS_tailAnn
#print axioms doneGS_halfAnn

end Glue
end SkaModel
end Formalization
