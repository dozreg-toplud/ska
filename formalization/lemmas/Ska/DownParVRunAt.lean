import lemmas.Ska.DownParVRunAsk
import lemmas.Ska.DownParVRunCoerce
import lemmas.Ska.DownParTreeJoin
import lemmas.Ska.DownParTreeLeap
import lemmas.Ska.DownParTreeLeaf

/-!
# `RunEndDPV` assembled from the steps at `DI` (track C9h)

`runEndDPV_of` (`Ska/DownParVRunCoerce.lean`) gives `RunEndDPV` from the bundle `KUStepsGS` at `DI`, and
`kuStepsGS_of` (`Ska/RawInvCLKUStack.lean`) builds the bundle from one premise per step.  Here every premise
that is a theorem is plugged in: the laws `di_leap`, `di_drop`; `di_same`, `di_forl`, `di_fork`,
`di_forkSure`, `di_softBond`, `di_meanBond`, `di_hop`, `di_tail` (tracks C9 to C9f); the tree steps of tracks
C10 and C10b (`di_past`, `di_copy`, `di_split`, `di_into`, `di_simpleNext`, `di_pastIf`, `di_lazyBound`,
`di_copyAll`, `di_leaf`, `di_pastFork`, `di_hopJoin`); the soft asks `di_kerf`, `di_lazyShut`, `di_mede`
(track C9g).  What is open is asked by name:

* `DICollapse`: `+collapse-lazy-atom` keeps `DI` (`hcollapse`);
* `DISect Ck`: `+sect` keeps `DI` (`hsect`), at a ghost type `Γ` whose ghosts record conds (`Ck`);
* `DIRst Ck` and `hck`: a ghost may record the cond where a `%6` branch starts, and some ghost records each
  cond (`hrst`, `hck`).

* **`runEndDPV_at`**: `RunEndDPV` from those four.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`hcollapse` at `DI`** (open, track C9g section 3): `+collapse-lazy-atom` keeps `DI` on the top goal. -/
def DICollapse (Γ : Type) : Prop :=
  ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    LL nex.laz s.g → collapseLazyAtomLS nex s = some (x, s') → DI ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
    DI ((nex.goal, R, γ) :: Gs) s'

/-- **`hsect` at `DI`** (open, track C9 7.4): `+sect` keeps `DI`, reading the conds its branch ghosts
recorded (`Ck`). -/
def DISect {Γ : Type} (Ck : Γ → Map (Nat × List Nat) → Prop) : Prop :=
  ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s', Ck γ1 cb → Ck γ0 cw →
    liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (x, s') →
    DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
    DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s'

/-- **`hrst` at `DI`** (open with `DISect`): the top ghost may be replaced by one that records the
state's cond. -/
def DIRst {Γ : Type} (Ck : Γ → Map (Nat × List Nat) → Prop) : Prop :=
  ∀ (g : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map), DI ((g, R, γ) :: Gs) s →
    ∃ γ', DI ((g, R, γ') :: Gs) s ∧ Ck γ' s.g.cond

/-- **`RunEndDPV` assembled** (track C9h): `runEndDPV_of` at `kuStepsGS_of` with every premise that is a
theorem plugged in; it asks only the open ones, `DICollapse`, `DISect`, `DIRst` and `hck`, at a ghost type
`Γ` with an element `γ`. -/
theorem runEndDPV_at {Γ : Type} {Ck : Γ → Map (Nat × List Nat) → Prop} (γ : Γ)
    (hcollapse : DICollapse (S := S) (Map := Map) Γ) (hsect : DISect (S := S) Ck) (hrst : DIRst (S := S) Ck)
    (hck : ∀ (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' c) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape} :
    RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_of (kuStepsGS_of (DI := DI) (Rq := fun _ => []) (Ck := Ck)
    di_same
    (fun _ _ _ _ _ _ _ hn _ _ _ ho e D gx => di_forl hn ho e D gx)
    (fun nex R γ Gs s x s' hll e D gx => hcollapse nex R γ Gs s x s' hll e D gx)
    di_past di_copy di_tail di_split di_into di_simpleNext di_pastIf di_lazyBound di_copyAll di_leaf
    di_hop di_fork
    (fun laz th R γ Gs hth _ s x s' e D gx => di_forkSure laz th R γ Gs hth s x s' e D gx)
    hsect di_hopJoin di_pastFork
    (fun o laz l0 R γ Gs s x s' hll e D _ => di_lazyShut o laz l0 R γ Gs s x s' hll e D)
    (fun nex R γ Gs hth s x s' hll e D _ => di_kerf nex R γ Gs hth s x s' hll e D)
    (fun nex region R γ Gs hn s x s' e D _ => di_softBond nex region R γ Gs hn s x s' e D)
    (fun prol b subNed t aux region R γ Gs s x s' e D _ => di_meanBond prol b subNed t aux region R γ Gs s x s' e D)
    (fun th som laz R γ Gs hth s o s' e D _ => di_mede th som laz R γ Gs hth s o s' e D)
    di_leap
    (fun laz th R γ Gs s _ D => di_drop laz th R γ Gs s D)
    hrst hck) γ

#check @DICollapse
#check @DISect
#check @DIRst
#check @runEndDPV_at
#print axioms runEndDPV_at

end Raw
end SkaModel
end Formalization
