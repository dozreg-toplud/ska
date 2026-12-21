import lemmas.Total.RetMono
import lemmas.Total.FinStraight

/-! # `+compile-unary` returns (track TOT, run eleven, 2026-12-21)

The code by subject of a function (`+compile-unary`, Hoon 3416 to 3446 of `desk/lib/nock-compilation.hoon`):
`+run` at mono `&` toward `[%done ~]` from the bunt of `line-short` (3440), `+kerf` of the `next` (3443),
`+to-straight` of `[%next [[this+sub ~] ~] ~ o]` (3445).  The model is `unaryDone` of `lemmas/Fin/FinMono.lean`;
`unaryText` below is its text (`unaryDone_eq` of `UnaryDone.lean`, by `rfl`), so that this file does not import
`lemmas/Fin`.

* the run returns: `runBodyM_ret` (`RetMono.lean`), under (HINTED), (CALLED) in the form `CalledM`, (N10-AXIS);
* `+kerf` returns: `kerfS_blk`, from the bundle that the run hands back (`Fresh`, `GoalOK`), and the block it
  emits is a block (no state of this compile drops code: `drop` of `gen0` is `|` and every frame keeps it);
* `+to-straight` returns: `toStraightF_ret` under `StraightPre` of the graph behind `+kerf`; the need
  `[%this sub]` has no `%lax`.  `StraightPre` is the hypothesis (U-STRAIGHT) below, its clause `blk` proved.

What `+compile-unary` does that `finish` of `member` does not: nothing.  It has no `+shape-collapse`, no
`+bake-need`, no `+coerce-lazy`, no `+soft-done`, no pessimized shape: one `+kerf` in their place.  And no soft
call is open behind it (`unary_noSoft`): `soft.gen` and `sofp.gen` are the empty maps of `gen0`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- **`+kerf` returns**, the label it hands back is the block it emitted first, and that block is there. -/
theorem kerfS_blk {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz) :
    Ret (kerfS nex : CMS TM (Nat × Nat)) s (fun r s' => KeepsM s s' ∧ r.1 = s.g.bo ∧ Blk s'.g r.1) := by
  unfold kerfS
  refine Ret.bind (emitS_ret _ s) fun o s1 h => ?_
  obtain ⟨rfl, k1, hb1, hre1, hbo1⟩ := h
  refine Ret.bind (kernS_keeps (hg.keepL k1) hb1 (by rw [k1.sofp]; exact (hf _ (Nat.le_refl _)).1))
    fun r s2 h2 => ?_
  exact Ret.pure ⟨k1.keepsM.trans h2.1, rfl, hb1.keep h2.1.g.keep⟩

/-- The text of `unaryDone` (`lemmas/Fin/FinMono.lean`). -/
def unaryText (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Straight TM) :=
  (runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, s1) =>
    (kerfS nex s1).bind fun ((o, sub), s2) => toStraightF s2.g.cond s2.g.blocks (Need.this sub) o

/-- **(U-STRAIGHT)**: the block graph behind `+kerf` of `+compile-unary` has `StraightPre` at the block of
`+kerf`, given that this block is there (which is proved).  The clauses left: `ChaseOK` (`tgt`, `bom`, `acyc`),
`arity`, `nolti`, `entry`, `zero`.  Executed: rows `unaryCh*` of harness HT1. -/
def UnaryStraight (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (nex : NextL LS) (s1 : GenSf TM) (o sub : Nat) (s2 : GenSf TM),
    runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    kerfS nex s1 = some ((o, sub), s2) → (HoonMap.get s2.g.blocks o).isSome = true → StraightPre s2.g o

section

variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}

/-- **No soft call at mono `&`**: behind the run of `+compile-unary` and behind its `+kerf`, `soft.gen` and
`sofp.gen` are the empty maps.  (The model's run at mono `&` is a lifted run in `CM`; `+kerf` at a state where
no label names a part is one too, `kerfS_lift`.) -/
theorem unary_noSoft {nex : NextL LS} {s1 s2 : GenSf TM} {r : Nat × Nat}
    (e1 : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (e2 : kerfS nex s1 = some (r, s2)) :
    s1.soft = HoonMap.empty ∧ s1.sofp = HoonMap.empty ∧ s2.soft = HoonMap.empty ∧ s2.sofp = HoonMap.empty := by
  have e1' : Comp.liftS (runLCHR env snd true Option.none nm CGoalL.done []) (GenSf.ofGen gen0) =
      some (nex, s1) := e1
  have a1 : s1.soft = HoonMap.empty := (liftS_soft e1').1
  have b1 : s1.sofp = HoonMap.empty := liftS_sofp e1'
  have hs1 : NoPart s1 := fun l => by rw [b1]; exact HoonMap.get_empty l
  rw [kerfS_lift nex s1 hs1] at e2
  exact ⟨a1, b1, (liftS_soft e2).1.trans a1, (liftS_sofp e2).trans b1⟩

/-- **`+compile-unary` returns** (the text of `unaryDone`), under the statics of the run at mono `&` and
(U-STRAIGHT). -/
theorem unaryText_ret (hsnd : SndOK snd) (hh : Hinted env.cod nm) (hc : CalledM env nm) (hx : Axis10 nm)
    (hstr : UnaryStraight env snd nm) : (unaryText env snd nm).isSome = true := by
  obtain ⟨nex, s1, e1, post⟩ := runBodyM_ret hsnd hh hc hx
  obtain ⟨⟨o, sub⟩, s2, e2, k, -, hb⟩ := kerfS_blk post.fresh post.need
  have hd : s2.g.drop = false := by
    rw [k.g.keep.drop, post.keeps.g.keep.drop]; rfl
  have hblk : (HoonMap.get s2.g.blocks o).isSome = true :=
    hb.elim (fun h => by rw [hd] at h; cases h) id
  have hst := toStraightF_ret (hstr nex s1 o sub s2 e1 e2 hblk) (ned := Need.this sub) rfl
  unfold unaryText
  rw [e1]
  show ((kerfS nex s1).bind fun (x : (Nat × Nat) × GenSf TM) =>
    toStraightF x.2.g.cond x.2.g.blocks (Need.this x.1.2) x.1.1).isSome = true
  rw [e2]
  exact hst

end

end Formalization.SkaModel.Total
