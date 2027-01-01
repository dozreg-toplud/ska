import proofs.Total.ShapeRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The static predicates over a nomm do not read `mine`

As `proofs/Sound/Run/RunMine.lean`, for the predicates of `Total` that walk a nomm: (CALLED) in its two forms
(`Called`, `CalledM`), (SOF) (`SofOK`), and for `+run-shape` (S-STATIC) and (S-CALLED) (`ShOK`, `CalledS`).  The
driver compiles a member in `(Drv.envOf ..).withMine r` and `(Drv.senvOf ..).withMine r`; these lemmas carry the
statics of `Drv.envOf ..` and `Drv.senvOf ..` over.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.RunSpec

@[simp] theorem sofOK_withMine (env : CallEnv) (r : Rets) (snd : Nomm → NeedOrd → Bool) :
    SofOK (env.withMine r) snd ↔ SofOK env snd := Iff.rfl

/-- (CALLED) of the environment with `mine` set. -/
theorem called_withMine (env : CallEnv) (r : Rets) : ∀ nm : Nomm, Called (env.withMine r) nm ↔ Called env nm
  | Nomm.cons p q => and_congr (called_withMine env r p) (called_withMine env r q)
  | Nomm.n0 _ => Iff.rfl
  | Nomm.n1 _ => Iff.rfl
  | Nomm.n2 p q _ => and_congr Iff.rfl (and_congr (called_withMine env r p) (called_withMine env r q))
  | Nomm.n3 p => called_withMine env r p
  | Nomm.n4 p => called_withMine env r p
  | Nomm.n5 p q => and_congr (called_withMine env r p) (called_withMine env r q)
  | Nomm.n6 p q s =>
    and_congr (called_withMine env r p) (and_congr (called_withMine env r q) (called_withMine env r s))
  | Nomm.n7 p q => and_congr (called_withMine env r p) (called_withMine env r q)
  | Nomm.n10 _ v q => and_congr (called_withMine env r v) (called_withMine env r q)
  | Nomm.n11s _ q _ => called_withMine env r q
  | Nomm.n11d _ h q _ => and_congr (called_withMine env r h) (called_withMine env r q)
  | Nomm.n12 p q => and_congr (called_withMine env r p) (called_withMine env r q)
  | Nomm.mean p _ q _ _ => and_congr Iff.rfl (and_congr (called_withMine env r p) (called_withMine env r q))

theorem Called.withMine {env : CallEnv} {nm : Nomm} (h : Called env nm) (r : Rets) : Called (env.withMine r) nm :=
  (called_withMine env r nm).mpr h

/-- (CALLED) at mono `&` of the environment with `mine` set. -/
theorem calledM_withMine (env : CallEnv) (r : Rets) : ∀ nm : Nomm, CalledM (env.withMine r) nm ↔ CalledM env nm
  | Nomm.cons p q => and_congr (calledM_withMine env r p) (calledM_withMine env r q)
  | Nomm.n0 _ => Iff.rfl
  | Nomm.n1 _ => Iff.rfl
  | Nomm.n2 p q _ => and_congr Iff.rfl (and_congr (calledM_withMine env r p) (calledM_withMine env r q))
  | Nomm.n3 p => calledM_withMine env r p
  | Nomm.n4 p => calledM_withMine env r p
  | Nomm.n5 p q => and_congr (calledM_withMine env r p) (calledM_withMine env r q)
  | Nomm.n6 p q s =>
    and_congr (calledM_withMine env r p) (and_congr (calledM_withMine env r q) (calledM_withMine env r s))
  | Nomm.n7 p q => and_congr (calledM_withMine env r p) (calledM_withMine env r q)
  | Nomm.n10 _ v q => and_congr (calledM_withMine env r v) (calledM_withMine env r q)
  | Nomm.n11s _ q _ => calledM_withMine env r q
  | Nomm.n11d _ h q _ => and_congr (calledM_withMine env r h) (calledM_withMine env r q)
  | Nomm.n12 p q => and_congr (calledM_withMine env r p) (calledM_withMine env r q)
  | Nomm.mean p _ q _ _ => and_congr (calledM_withMine env r p) (calledM_withMine env r q)

theorem CalledM.withMine {env : CallEnv} {nm : Nomm} (h : CalledM env nm) (r : Rets) :
    CalledM (env.withMine r) nm :=
  (calledM_withMine env r nm).mpr h

@[simp] theorem bellOK_withMine (env : ShapeEnv) (r : Rets) (b : Bell) :
    BellOK (env.withMine r) b ↔ BellOK env b := Iff.rfl

@[simp] theorem meanOK_withMine (env : ShapeEnv) (r : Rets) (b : Bell) (k : Option Noun) :
    MeanOK (env.withMine r) b k ↔ MeanOK env b k := Iff.rfl

@[simp] theorem sndS_withMine (env : ShapeEnv) (r : Rets) (x : Nomm) :
    SndS (env.withMine r) x ↔ SndS env x := Iff.rfl

/-- (S-STATIC) of the environment with `mine` set. -/
theorem shOK_withMine (env : ShapeEnv) (r : Rets) : ∀ nm : Nomm, ShOK (env.withMine r) nm ↔ ShOK env nm
  | Nomm.cons p q => and_congr (shOK_withMine env r p) (shOK_withMine env r q)
  | Nomm.n0 _ => Iff.rfl
  | Nomm.n1 _ => Iff.rfl
  | Nomm.n2 p q _ => and_congr Iff.rfl (and_congr (shOK_withMine env r p) (shOK_withMine env r q))
  | Nomm.n3 p => shOK_withMine env r p
  | Nomm.n4 p => shOK_withMine env r p
  | Nomm.n5 p q => and_congr (shOK_withMine env r p) (shOK_withMine env r q)
  | Nomm.n6 p q s => and_congr (shOK_withMine env r p) (and_congr (shOK_withMine env r q) (shOK_withMine env r s))
  | Nomm.n7 p q => and_congr (shOK_withMine env r p) (shOK_withMine env r q)
  | Nomm.n10 _ v q => and_congr Iff.rfl (and_congr (shOK_withMine env r v) (shOK_withMine env r q))
  | Nomm.n11s _ q _ => and_congr Iff.rfl (shOK_withMine env r q)
  | Nomm.n11d _ h q _ => and_congr Iff.rfl (and_congr (shOK_withMine env r h) (shOK_withMine env r q))
  | Nomm.n12 p q => and_congr (shOK_withMine env r p) (shOK_withMine env r q)
  | Nomm.mean p _ q _ _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (shOK_withMine env r p) (shOK_withMine env r q))))

theorem ShOK.withMine {env : ShapeEnv} {nm : Nomm} (h : ShOK env nm) (r : Rets) : ShOK (env.withMine r) nm :=
  (shOK_withMine env r nm).mpr h

/-- (S-CALLED) of the environment with `mine` set. -/
theorem calledS_withMine (env : ShapeEnv) (r : Rets) : ∀ nm : Nomm, CalledS (env.withMine r) nm ↔ CalledS env nm
  | Nomm.cons p q => and_congr (calledS_withMine env r p) (calledS_withMine env r q)
  | Nomm.n0 _ => Iff.rfl
  | Nomm.n1 _ => Iff.rfl
  | Nomm.n2 p q _ => and_congr Iff.rfl (and_congr (calledS_withMine env r p) (calledS_withMine env r q))
  | Nomm.n3 p => calledS_withMine env r p
  | Nomm.n4 p => calledS_withMine env r p
  | Nomm.n5 p q => and_congr (calledS_withMine env r p) (calledS_withMine env r q)
  | Nomm.n6 p q s =>
    and_congr (calledS_withMine env r p) (and_congr (calledS_withMine env r q) (calledS_withMine env r s))
  | Nomm.n7 p q => and_congr (calledS_withMine env r p) (calledS_withMine env r q)
  | Nomm.n10 _ v q => and_congr (calledS_withMine env r v) (calledS_withMine env r q)
  | Nomm.n11s _ q _ => calledS_withMine env r q
  | Nomm.n11d _ h q _ => and_congr (calledS_withMine env r h) (calledS_withMine env r q)
  | Nomm.n12 p q => and_congr (calledS_withMine env r p) (calledS_withMine env r q)
  | Nomm.mean p _ q _ _ => and_congr Iff.rfl (and_congr (calledS_withMine env r p) (calledS_withMine env r q))

theorem CalledS.withMine {env : ShapeEnv} {nm : Nomm} (h : CalledS env nm) (r : Rets) :
    CalledS (env.withMine r) nm :=
  (calledS_withMine env r nm).mpr h

end Formalization.SkaModel.Total
