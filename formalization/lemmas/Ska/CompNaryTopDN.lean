import lemmas.Ska.CompNaryTopCal
import lemmas.Ska.CompDirectMTree

/-!
# The n-ary class `CallTreeDN`

README Gaps 18.15 (d).  `CallTreeG` (CompDirectMTree.lean) for the n-ary run
(`runLC env`, `mono` `|`): the direct call asks that every noun that fits the
bell split by its need (`SplitsLess`) and that there be no soft call.

* `CallTreeDN`: the class.
* `jNewLS_directN`: the jump of an n-ary direct call's run is a new block.
* `lokS_callTreeDN`, `callTreeDN_done`: `lokS_callTreeG` and `callTreeG_done`
  at `runLC env` (`lcModC env`), the direct call by `lokS_directNF`,
  `jNewLS_directN` and `tailN_doneF`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- **`CallTreeG` for the n-ary run** (`runLC env`, `mono` `|`): every noun
that fits the callee's bell splits by its need (`SplitsLess`), and no soft
call (`env.sof`). -/
abbrev CallTreeDN (lib : Lib) (env : CallEnv) (N : Needs) : (Noun → Prop) → Bool → Noun → Nomm → Prop :=
  CallTreeG lib env N fun bl bNed p q => SplitsLess bl bNed ∧ ∀ m, env.sof m p q bl bNed = false

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The jump of an n-ary direct call's run is a new block**
(`callLBN_runF`), for a callee that is not pure, under the premises of
`LOKS.run`. -/
theorem jNewLS_directN (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {p q : Nomm} {fb fq : Noun}
    {b : Bell} {bNed : NeedOrd} (hring : env.ring b = Option.none) (hned : env.need b = some bNed)
    (hsof : ∀ m, env.sof m p q b bNed = false) (hNf : N b false = some bNed)
    (hnec : CalleeNec lib (SkaModel.Fits b.less) b bNed)
    (hpure : env.pure b = false)
    (Sp : LOKSF (S := S) (Map := Map) lib N env P fb p) (hq : safeFolFol q = true)
    (hAp : ∀ x gul y, P x → Mink lib gul [] x fb (Tone.zero y) → SkaModel.Fits b.less y)
    (hq1 : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {rc : Tone}, P s → minkF lib gul n tm s fq = some rc →
      rc = Tone.zero b.fol)
    (hq2 : ∀ {s gul : Noun} {tm : Trace}, P s → Mink lib gul tm s fq (Tone.zero b.fol)) :
    JNewLS (S := S) (Map := Map) env (Nomm.n2 p q (some (b, Option.none))) :=
  fun hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (callLBN_runF lib env hring hned hsof hNf hnec Sp (by simp only [sixCount] at hcount; omega) hq hAp hq1 hq2
      (by rw [hpure]; rfl) b0 d0 hu hcl hcb h1 h2 hta hsd hsl hlab hnd hed hfl hcs hce hr).2.2.1

/-- **Every member of `CallTreeDN` meets `LOKSF`** (a hinted one
`JNewLSF`), and one of index `true` `LOKS false` (a hinted one `JNewLS`):
`lokS_callTreeG` at `runLC env`, the direct call by `lokS_directNF`. -/
theorem lokS_callTreeDN (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {x : Bool} {f : Noun} {nm : Nomm}
    (h : CallTreeDN lib env N P x f nm) :
    (LOKSF (S := S) (Map := Map) lib N env P f nm ∧
        (hinted env.cod nm = some true → JNewLSF (S := S) (Map := Map) env nm)) ∧
      (x = true → LOKS (S := S) (Map := Map) false lib N env P f nm ∧
        (hinted env.cod nm = some true → JNewLS (S := S) (Map := Map) env nm)) :=
  lokS_callTreeG lib (lcModC env) (fun _ _ _ _ _ => rfl)
    (fun hring hned hNf hsn hpure hk hAp Sp hc =>
      ⟨lokS_directNF lib env hring hned hsn.2 hNf hsn.1.nec hpure Sp hk.safe hAp hk.ret hk.mink,
       jNewLS_directN lib env hring hned hsn.2 hNf hsn.1.nec hpure Sp hk.safe hAp hk.ret hk.mink,
       tailN_doneF lib hring hned hsn.2 hNf hsn.1.nec Sp hc hk.safe hAp hk.ret hk.mink⟩) h

/-- **Every member of `CallTreeDN` under `%done` meets `DoneOK`**:
`callTreeG_done` at `runLC env`, the direct call at the top (a tail call)
by `tailN_doneF`. -/
theorem callTreeDN_done (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {x : Bool} {f : Noun} {nm : Nomm}
    (h : CallTreeDN lib env N P x f nm) :
    ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm CGoalL.done region g0 = some (nex, g1) → DoneOK (S := S) (Map := Map) lib N P f g0 g1 nex :=
  callTreeG_done lib (lcModC env) (fun _ _ _ _ _ => rfl)
    (fun hring hned hNf hsn hpure hk hAp Sp hc =>
      ⟨lokS_directNF lib env hring hned hsn.2 hNf hsn.1.nec hpure Sp hk.safe hAp hk.ret hk.mink,
       jNewLS_directN lib env hring hned hsn.2 hNf hsn.1.nec hpure Sp hk.safe hAp hk.ret hk.mink,
       tailN_doneF lib hring hned hsn.2 hNf hsn.1.nec Sp hc hk.safe hAp hk.ret hk.mink⟩) h

end Comp
end SkaModel
end Formalization
