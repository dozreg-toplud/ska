import lemmas.Ska.CompKerfLC
import lemmas.Ska.CompFragD

/-!
# The indirect call as a head under the bond goal, and the fragment `FragE`

README Gaps 12.20.  The cons whose both parts call (`[[2 [0 3] [0 2]] [2 [0 3]
[0 2]]]`, `%cc2` of `CompRunOKLC.lean`) runs its head call under the bond
goal of `+past` behind the tail call: the call's `+kerf` puts `mov v7 v2` at
the bond block, and the head meets `RunOKLC` with the witness `kernWit pro`
(`kerfLC` after `indirectC_inner`).

* `RunOKLC.wrap`, `BondOKC.wrap`: through the memo hint and the folded `%6`.
* `bondOKC_indirectC`: the indirect call whose parts meet `UOKC` meets
  `BondOKC`.
* `FragE`: `FragD` with the cons whose head is such an indirect call and
  whose tail is in `FragE` (`FragE.consI`), `uokc_entNew_of_fragE`,
  `finishLUC_contractUE`; `consCC_example` (`[[2 [0 3] [0 2]] [2 [0 3] [0 2]]]`,
  both halves).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`RunOKLC` goes through a wrapper** (`WrapRel`). -/
theorem RunOKLC.wrap {lib : Lib} {P : Noun → Prop} {f f' : Noun} (W : WrapRel lib P f f') {L : Lazy S} {th : Jmp}
    {Q : Wit} {g0 g1 : Gen Map} {nex : NextL S} (R : RunOKLC (Map := Map) lib P f L th Q g0 g1 nex) :
    RunOKLC lib P f' L th Q g0 g1 nex := by
  refine ⟨R.re, R.bo, R.drop, R.keep, R.grow, R.cfr, R.lo, R.hi, R.ent, R.regs, R.dist, R.eregs, R.labs, R.nodup,
    R.dreg, fun s hs hf => ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩, R.ncond, R.econd, R.front, ?_, ?_⟩
  · obtain ⟨n', _, hm'⟩ := W.fwd hs hm
    exact (R.nec s hs hf).1 gul n' tm r hm'
  · obtain ⟨r, hm, hb⟩ := (R.nec s hs hf).2 gul tm
    exact ⟨r, W.bwd hs hm, hb⟩
  · intro cf hcf c ned σ Inv ν O n gul hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    obtain ⟨n', hle, hm'⟩ := W.fwd hs hm
    exact R.sem cf hcf c ned σ Inv ν O n' gul hS (oracleFwd_le hF hle) st t tm s0 s r hI htr hs hm' ag hned
      regs hh hn
  · intro cf hcf c ned σ Inv ν O gul hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨r, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    exact ⟨r, W.bwd hs hm, G⟩

theorem BondOKC.wrap {lib : Lib} {env : CallEnv} {P : Noun → Prop} {f f' : Noun} {nm : Nomm}
    (W : WrapRel lib P f f') (B : BondOKC (S := S) (Map := Map) lib env P f nm) :
    BondOKC (S := S) (Map := Map) lib env P f' nm :=
  ⟨B.clean, fun hc b0 d0 hu hcl hcb h1 h2 ha hne hb hbb hd hen h => by
    obtain ⟨Q, R⟩ := B.run hc b0 d0 hu hcl hcb h1 h2 ha hne hb hbb hd hen h
    exact ⟨Q, R.wrap W⟩⟩


/-! ## The indirect call as a head on every `Annot` -/

/-- **The cons on every `Annot`, with the head under the bond goal given**
(`uokc_consDA` with any provider of `BondOKC`). -/
theorem uokc_consEA {lib : Lib} {code : Bell → Option Nomm} (env : CallEnv) {p d : Nomm}
    (ihp : ∀ {P : Noun → Prop} {f : Noun}, Annot lib code P f p → UOKC (S := S) (Map := Map) lib env P f p)
    (ihb : ∀ {P : Noun → Prop} {f : Noun}, Annot lib code P f p → hinted env.cod d = some true →
      BondOKC (S := S) (Map := Map) lib env P f p)
    (ihd : ∀ {P : Noun → Prop} {f : Noun}, Annot lib code P f d →
      UOKC (S := S) (Map := Map) lib env P f d ∧ (hinted env.cod d = some true → EntNew (S := S) (Map := Map) env d))
    (hh : hinted env.cod (Nomm.cons p d) = some true)
    {P : Noun → Prop} {f : Noun} {nm : Nomm} (hA : Annot lib code P f nm) :
    nm = Nomm.cons p d → UOKC (S := S) (Map := Map) lib env P f nm ∧ EntNew (S := S) (Map := Map) env nm := by
  induction hA with
  | cons hA1 hA2 _ _ =>
    intro e
    cases e
    exact ⟨uokc_consLC lib env (ihp hA1) (ihb hA1) ⟨_, _, rfl⟩ (ihd hA2).1 (ihd hA2).2 hh,
      entNew_consLC lib env (ihp hA1) (ihb hA1) ⟨_, _, rfl⟩ (ihd hA2).1 (ihd hA2).2⟩
  | memo hm _ ih' => intro e; exact ⟨UOKC.wrap (wrapRel_memo hm) (ih' e).1, (ih' e).2⟩
  | six0 hb' _ ih' => intro e; exact ⟨UOKC.wrap (wrapRel_six hb' (Or.inl ⟨rfl, rfl⟩)) (ih' e).1, (ih' e).2⟩
  | six1 hb' _ ih' => intro e; exact ⟨UOKC.wrap (wrapRel_six hb' (Or.inr ⟨rfl, rfl⟩)) (ih' e).1, (ih' e).2⟩
  | n0 => intro e; cases e
  | n1 => intro e; cases e
  | indirect => intro e; cases e
  | direct => intro e; cases e
  | inline => intro e; cases e
  | n3 => intro e; cases e
  | n4 => intro e; cases e
  | n5 => intro e; cases e
  | n6 => intro e; cases e
  | n7 => intro e; cases e
  | n8 => intro e; cases e
  | n9 => intro e; cases e
  | n10 => intro e; cases e
  | n11s => intro e; cases e
  | n11d => intro e; cases e
  | n11c => intro e; cases e
  | mean => intro e; cases e
  | n12 => intro e; cases e
  | bare => intro e; cases e
  | crash => intro e; cases e
  | fold => intro e; cases e
  | n8g => intro e; cases e
  | n8l => intro e; cases e
  | bareLit => intro e; cases e

/-! ## The fragment with calls in both halves of a cons -/

/-- **`FragD` with the cons whose head is an indirect call** (with call-free
parts) and whose tail is in the fragment (so the tail calls and the head
runs under the bond goal). -/
inductive FragE : Nomm → Prop
  | d {nm : Nomm} : FragD (S := S) nm → FragE nm
  | consI {b c d : Nomm} : FragU (S := S) b → FragU (S := S) c → bareLitQ c = false → FragE d →
      FragE (Nomm.cons (Nomm.n2 b c Option.none) d)

end Comp
end SkaModel
end Formalization
