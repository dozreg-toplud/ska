import lemmas.Ska.RawInvCLKIMidU
import lemmas.Ska.UnaryRun

/-!
# Track D's mid-run fact at the hinted run (track H4)

`KIMidX C R Jx` (`RawInvCLKIMidU.lean`) at the whole-subject hinted run `R = runLCH env snd true`
with no ring, on EVERY nomm (the cases `%6`, the hints, the calls), from every goal whose jumps pass
nothing (`Jx = NoA`): the run clause is the run calculus at the hinted run (`kur_runH`,
`Ska/UnaryRun.lean`) at the constant family and the measure `noD` (the count alone), as
`kuRunM_noSix` gives it for `runLCM` on `NoSixC`; the clauses `split`, `into`, `past`, `dn` are
`kimidX_plain`'s (they read no run).

* **`kimidX_lch`**: the fact, with no hypothesis beyond the ring.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **Track D's mid-run fact at the hinted run with no ring, on every nomm**, from goals whose jumps pass
nothing (`kur_runH` at the constant family and `noD`). -/
theorem kimidX_lch [MapKeys Map] (env : CallEnv) (hr : ∀ b, env.ring b = Option.none)
    (snd : Nomm → NeedOrd → Bool) : KIMidX S Map (fun _ => True) (runLCH env snd true) NoA where
  run := fun nm sup _ goal region g g' x hj hx hl h => by
    have K := kur_runH (S := S) (Map := Map) (gFam_const _) (kgTrue Unit).toHr monoKeep_true (dFam_blind fun _ _ => rfl)
      (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD) env hr snd (fun _ => false) nm sup [] ()
      [] goal region hj
    obtain ⟨le, -, c, hq, -⟩ := K g x g' hl h
    have G := gx_sarG hx
    refine ⟨gx_of_count G.1 G.2 le fun y => ?_, hq⟩
    have := c y
    simp only [noD_apply, List.count_nil, Nat.zero_add, id] at this
    omega
  split := (kimidX_plain (S := S) (Map := Map) env).split
  into := (kimidX_plain (S := S) (Map := Map) env).into
  past := (kimidX_plain (S := S) (Map := Map) env).past
  dn := (kimidX_plain (S := S) (Map := Map) env).dn

end Raw
end SkaModel
end Formalization

open Formalization SkaModel Raw in
#check @Raw.kimidX_lch
open Formalization SkaModel Raw in
#print axioms Raw.kimidX_lch
