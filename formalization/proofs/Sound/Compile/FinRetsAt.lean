import proofs.Sound.Compile.FinEnvTab
import proofs.Sound.Rets.RetsSound
import proofs.Sound.Run.RetsAt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # P1 in the words of the laws of `+run`

The theorem about the shapes (`RetsSound`, `proofs/Sound/Rets/RetsSound.lean`: every product of a function has
the pairs of its shape) is stated on `+mink`.  The laws of `+run` take it on a run of the code table: `EnvRets`
for a table of shapes (the field `rets` of `EnvOK`, `proofs/Sound/Run/RunDirect.lean`) and `RetsAt` for one bell
(`proofs/Sound/Run/RetsAt.lean`).

* `envRets_of_sound`: a table whose entries are true is `EnvRets` on a code table that is `CodeOK`: the component
  `rets` that every builder of `EnvOK` owes.
* `Drv.retsAt_mine`: the shape `mine` of a member compile of the driver (`Drv.mineOf`, the entry of the member's
  own bell) is true of the member's products: what turns the shape check at a return into no check.
* `Drv.rets_mine_annot`: the same on a run of the nomm that `+inlined` gives (the premise `hrm` of the laws that
  give (FIN) at a member). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **(O7) The field `rets` of `EnvOK`**: a table of shapes whose entries are true (P1) is `EnvRets` on a code
table that is `CodeOK`. -/
theorem envRets_of_sound {code : Bell → Option Nomm} (hc : CodeOK libT code) {rets : Bell → Option Rets}
    (hs : RetsAllSound libT rets) (gul : Noun) : EnvRets (libS := libS) rets code gul :=
  fun b _ hb _ hnb x hx m t v h => retsSound_nomm hc (hs b _ hb) hnb gul x hx m t v h

/-- **(O4) The shape `mine` of a member is true of the member's own products**: `mine.gen` is the entry of the
bell in the driver's `rets.cache` (`Drv.mineOf`). -/
theorem Drv.retsAt_mine {code : Bell → Option Nomm} (hc : CodeOK libT code) {c : Drv.Cache}
    (hs : RetsAllSound libT (Drv.get c.rets)) {b : Bell} {mi : Rets} (hm : Drv.mineOf c b = some mi) (gul : Noun) :
    RetsAt (libS := libS) code b mi gul :=
  envRets_of_sound hc hs gul b mi hm

/-- **The shape `mine` of a member is true of the products of the nomm that the member compile compiles**: the
nomm that `+inlined` gives stands for the formula of the bell (`Annot`), and the shape is the entry of the bell in
the driver's `rets.cache`.  It is the premise `hrm` of the laws of `Sound/Compile` that give (FIN) at a member
(`fin_of_leaves1`, `fin_of_sim`, `fin_of_pre`). -/
theorem Drv.rets_mine_annot {code : Bell → Option Nomm} (hc : CodeOK libT code) {c : Drv.Cache}
    (hs : RetsAllSound libT (Drv.get c.rets)) {b : Bell} {mi : Rets} (hm : Drv.mineOf c b = some mi) {nm : Nomm}
    (hA : Annot libT code (SkaModel.Fits b.less) b.fol nm) (gul : Noun) :
    ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (mi.parts v).isSome = true :=
  fun subj hx fuel trace v h => retsSound_annot hc (hs b mi hm) hA gul subj hx fuel trace v h

end Formalization.SkaModel.RunSpec
