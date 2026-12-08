import lemmas.Glue.NeedCover

/-! # `NeedCover` where `+run-shape` drops nothing (track SR4, README Gaps 38)

The fall's contract needs F2 with fuel: the forward half asks the rebuilt run to end within the
subject's fuel (`Glue/SoftReadsFuel.lean`, `rebuild_ends_of_contractFwdAt`).  `NeedCover` is false fuel
for fuel where `+run-shape` drops a call to a pure callee whose product is not used (line 4474,
`not_needCover_drop`) and where it takes a `%mean` clue's need off as a known constant of a pure call
(`meanKonstS`).  Both read the callee's `pure` flag, so:

* `impureEnv env`: the environment with every known callee impure (`impureEnv_pure`): its run drops no
  call and takes off no clue.
* **`DropFree env sup nm st cape`** (a Bool, EXECUTABLE): the may need of the bell's run reads at least
  what the may need of the impure run reads (`coverLe`): whatever the run drops, the impure run does not
  read either.
* **`NeedCoverImp`** (kind C, OPEN, not executable): `NeedCover` at the may need of the IMPURE run.  No
  drop and no known clue are left in it; its proof is the induction over `runShape` (track SR3 7.2)
  with the callees' needs covering the callees (the table's induction, where every member's run is
  drop-free too).
* **`needCover_of_dropFree`**: `NeedCover` at the may need of the bell's run from `DropFree` and
  `NeedCoverImp`; **`rebuildMink_of_dropFree`**: F2 at the pessimized need (with SR3's
  `rebuildMink_of_may`).
* The witness: **`not_dropFree_drop`**, `DropFree` is false on SR3's `dropF` (the drop is caught: the
  may need is `%none`, the impure one `%this`, `dropMayImp`), and at `%this` `NeedCover` holds
  (**`needCover_this`**).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Compiler

/-- **The environment with every known callee impure**: `+run-shape` then drops no call (`drop` asks a
pure callee) and takes off no `%mean` clue (`meanKonstS` asks one). -/
def impureEnv (env : ShapeEnv) : ShapeEnv :=
  { env with pure := fun b => (env.pure b).map fun _ => false }

theorem impureEnv_pure (env : ShapeEnv) (b : Bell) : (impureEnv env).pure b ≠ some true := by
  simp only [impureEnv]
  cases env.pure b <;> simp

/-- **Where no callee is pure, the impure environment is the environment.** -/
theorem impureEnv_eq {env : ShapeEnv} (hp : ∀ b, env.pure b ≠ some true) : impureEnv env = env := by
  obtain ⟨need, sure, jet, pure, cod⟩ := env
  show ShapeEnv.mk need sure jet (fun b => (pure b).map fun _ => false) cod = ShapeEnv.mk need sure jet pure cod
  congr 1
  funext b
  have hb : pure b ≠ some true := hp b
  cases e : pure b with
  | none => rfl
  | some v =>
    cases v with
    | false => rfl
    | true => exact absurd e hb

section
variable {S : Type} [HoonSet S]

/-- The may need of the run of `+run-shape` from `%done`. -/
def mayOfRun (env : ShapeEnv) (sup : Option Nomm) (nm : Nomm) (st : RSt S) (cape : Cape) : Option NeedOrd :=
  (runShape env sup nm GoalS.done st).bind fun p => lazeMay p.1 cape

/-- **DROP-FREE** (a Bool, executable): the may need of the run reads at least what the may need of the
run with every callee impure reads. -/
def DropFree (env : ShapeEnv) (sup : Option Nomm) (nm : Nomm) (st : RSt S) (cape : Cape) : Bool :=
  match mayOfRun env sup nm st cape, mayOfRun (impureEnv env) sup nm st cape with
  | some m, some m' => coverLe m m'
  | _, _ => false

/-- **`NeedCover` AT THE IMPURE RUN** (kind C, OPEN, not executable): at the may need of the run of
`+run-shape` with every callee impure, `+mink` on `f` gives one result, fuel for fuel, on two subjects
of `k` that differ only where the need reads nothing.  Neither a dropped call nor a known clue is left;
the proof is the induction over `runShape` with the callees' needs covering the callees. -/
def NeedCoverImp (lib : Lib) (k : Sock) (f : Noun) (env : ShapeEnv) (sup : Option Nomm) (nm : Nomm)
    (st : RSt S) : Prop :=
  ∀ m, mayOfRun (impureEnv env) sup nm st (sockCape k) = some m → NeedCover lib k m f

/-- **`NeedCover` AT THE MAY NEED OF A DROP-FREE RUN** from `NeedCover` at the impure run. -/
theorem needCover_of_dropFree {lib : Lib} {k : Sock} {f : Noun} {env : ShapeEnv} {sup : Option Nomm}
    {nm : Nomm} {st : RSt S} {m : NeedOrd} (hD : DropFree env sup nm st (sockCape k) = true)
    (hm : mayOfRun env sup nm st (sockCape k) = some m) (hI : NeedCoverImp lib k f env sup nm st) :
    NeedCover lib k m f := by
  unfold DropFree at hD
  rw [hm] at hD
  cases e : mayOfRun (impureEnv env) sup nm st (sockCape k) with
  | none => rw [e] at hD; cases hD
  | some m' => rw [e] at hD; exact needCover_mono hD (hI m' e)

/-- **A run whose environment has no pure callee is drop-free** (wherever the run gives a may need), and
`NeedCoverImp` there is `NeedCover` at the run's own may need. -/
theorem dropFree_of_noPure {env : ShapeEnv} {sup : Option Nomm} {nm : Nomm} {st : RSt S} {cape : Cape}
    {m : NeedOrd} (hp : ∀ b, env.pure b ≠ some true) (hm : mayOfRun env sup nm st cape = some m) :
    DropFree env sup nm st cape = true := by
  unfold DropFree
  rw [impureEnv_eq hp, hm]
  exact coverLe_refl m

end

/-- **F2 AT THE PESSIMIZED NEED OF A DROP-FREE RUN** (SR3's `rebuildMink_of_may` after
`needCover_of_dropFree`): the plain need `bakeNeedOrd c b.less` of the sweeps' compile (either mode),
its kept join as `finish` takes it, `DropFree` (executed) and `NeedCoverImp` (open). -/
theorem rebuildMink_of_dropFree {lib : Lib} {b : Bell} {env : ShapeEnv} {sup : Option Nomm} {nm : Nomm}
    {st st1 : RSt CSet} {l : Laze CSet} (hN : NeedNormal env)
    (h : runShape env sup nm GoalS.done st = some (l, st1)) {mode : SccLoop.Mode} {c m old : NeedOrd}
    {less : Cape} (hc : SccLoop.collapseOf mode l (sockCape b.less) = some c)
    (hm : lazeMay l (sockCape b.less) = some m) (hD : DropFree env sup nm st (sockCape b.less) = true)
    (hI : NeedCoverImp lib b.less b.fol env sup nm st) :
    RebuildMink lib b (bakeNeedOrd c b.less) (msgOrdKept (bakeNeedOrd c b.less) old less) :=
  rebuildMink_of_may hN h hc hm (needCover_of_dropFree hD (by unfold mayOfRun; rw [h]; exact hm) hI)

/-! ## The witness: the drop is caught -/

/-- **`NeedCover` at `%this`**: two subjects that differ nowhere. -/
theorem needCover_this (lib : Lib) (k : Sock) (f : Noun) : NeedCover lib k NeedOrd.this f :=
  fun _ _ _ _ hd _ _ _ => by simp only [Diff] at hd; rw [hd]

/-- **On SR3's `dropF` the may need is `%none`, the impure one `%this`.** -/
theorem dropMayImp :
    mayOfRun (S := DropSet) dropEnv Option.none dropNomm ⟨0, HoonSet.empty⟩ Cape.no = some NeedOrd.none ∧
    mayOfRun (S := DropSet) (impureEnv dropEnv) Option.none dropNomm ⟨0, HoonSet.empty⟩ Cape.no
      = some NeedOrd.this := by
  constructor <;> rfl

/-- **`DropFree` catches the drop**: false on `dropF`, whose `NeedCover` at the may need is false
(`not_needCover_drop`) while it holds at the impure may need (`needCover_this`). -/
theorem not_dropFree_drop :
    DropFree (S := DropSet) dropEnv Option.none dropNomm ⟨0, HoonSet.empty⟩ Cape.no = false := by
  unfold DropFree
  rw [dropMayImp.1, dropMayImp.2]
  rfl

#check @impureEnv
#check @impureEnv_pure
#check @impureEnv_eq
#check @dropFree_of_noPure
#check @mayOfRun
#check @DropFree
#check @NeedCoverImp
#check @needCover_of_dropFree
#check @rebuildMink_of_dropFree
#check @needCover_this
#check @dropMayImp
#check @not_dropFree_drop
#print axioms needCover_of_dropFree
#print axioms rebuildMink_of_dropFree
#print axioms not_dropFree_drop
#print axioms dropFree_of_noPure

end Glue
end SkaModel
end Formalization
