import lemmas.Glue.BakeClass
import lemmas.Ska.CompNaryTopSixR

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
`CalleeNeeds`; `SplitsLess` is not asked (`SplitsLess.nec` gives `CalleeNec`; see the header). -/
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

/-! ## The raw contract (C): from ONE named premise, the run fact

The n-ary top `Comp.finishLFC_bellContractGBN` (`Ska/CompNaryTopSixR.lean`) gives the bell contract of
`finishLFC` from `RunOKGB` of the run under `%done` from `gen0`, with the jump at no entry.  `DirFragRun`
asks exactly that of every annotated member (any subjects `P`, any formula `f` that annotates the nomm,
as `Frag0`'s results are stated).  Its proof is the generalization of `frag0_all` (`DoneGS`, the
`RunOKGD` family) to the n-ary results (`RunOKGB`) with the direct call (`tailN_doneF`,
`callLBN_runF` with `CalleeNec`); `qDirect_of_annot` is the direct call's `q` from the annotation. -/

/-- **The run fact of `DirFrag`** (NAMED PREMISE, kind C, NOT PROVED): every run under `%done` from
`gen0` of an annotated member of the class meets `RunOKGB` for its formula on its subjects, with the
jump at no entry.  EXECUTED through the contract it gives (`BakeDirCheck`, section `DirFrag`).  Since
B4 the class asks `CalleeNec` of every direct callee; without it this premise was false (header). -/
def DirFragRun (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (code : Bell → Option Nomm) (env : CallEnv) (N : Needs) (P : Noun → Prop) (f : Noun) (nm : Nomm),
    CodeOK lib code → Annot lib code P f nm → PureBut (DirCall lib env) nm → Comp.shapeOK nm = true →
    CalleeNeeds env N →
    ∀ {nex : Comp.NextL S} {gE : Comp.Gen Map}, runLC env Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Comp.Gen Map) =
      some (nex, gE) → RunOKGB lib N P f (CGoal.done : CGoal S) gen0 gE nex ∧
        nex.th.there ∉ (entries nex.laz).map Prod.fst

variable {S : Type} [Comp.HoonSet S] {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]

/-- **The raw n-ary contract on `DirFrag`** from the run fact (`finishLFC_bellContractGBN`). -/
theorem rawNaryD_dirFrag {lib : Lib} (H : DirFragRun S Map lib) : RawNaryD S Map lib (DirFrag lib) := by
  intro code bl nm env ord cape data bake s N hok hA hbl hn hf hc h
  exact finishLFC_bellContractGBN N (fun hr => H code env N _ _ nm hok hA hf.1 hf.2.1 hc hr) hbl hn hf.2.2 h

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

#check @DirFragRun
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

end Glue
end SkaModel
end Formalization
