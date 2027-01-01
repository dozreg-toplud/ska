import proofs.Total.TermKerf
import proofs.Total.DoxLest

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+compile-unary` returns

The code by subject of a function (`+compile-unary`, Hoon 4063 to 4093 of `desk/lib/nock-compilation.hoon`):
`+run` at mono `&` toward `[%done ~]` from the bunt of `line-short` (4087), `+kerf` of the `next` (4090),
`+to-straight` of `[%next [[this+sub ~] ~] ~ o]` (3531).  The model is `unaryDone` of `proofs/Sound/Compile/FinMono.lean`;
`unaryText` below is its text (`unaryDone_eq` of `UnaryDone.lean`, by `rfl`), so that this file does not import
`proofs/Sound/Compile`.

* the run returns: `runBodyM_ret` (`RetMono.lean`), under (HINTED), (CALLED) in the form `CalledM`, (N10-AXIS);
* `+kerf` returns: `kerfS_blk`, from the bundle that the run hands back (`Fresh`, `GoalOK`), and the block it
  emits is a block (no state of this compile drops code: `drop` of `gen0` is `|` and every frame keeps it);
* `+to-straight` returns: `toStraightF_ret` under `StraightPre` of the graph behind `+kerf`; the need `[%this sub]`
  has no `%lax`.  `StraightPre` is the clause (U-STRAIGHT) below.  It is a theorem (`unaryStraight`), from (TERM) of
  the state (`TermOK`, `Term.lean`: every frame of the run keeps it, and it holds of `gen0`) and from what `+kerf`
  leaves of the terminators (`kerf_retF`, `TermKerf.lean`).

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
theorem kerfS_blk {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz) (hth : ThOK s nex.th) :
    Ret (kerfS nex : CMS TM (Nat × Nat)) s (fun r s' => KeepsM s s' ∧ r.1 = s.g.bo ∧ Blk s'.g r.1) := by
  unfold kerfS
  refine Ret.bind (emitS_ret _ s hth.hop) fun o s1 h => ?_
  obtain ⟨rfl, k1, hb1, hre1, hbo1⟩ := h
  refine Ret.bind (kernS_keeps (hg.keepL k1) hb1 (by rw [k1.sofp]; exact (hf _ (Nat.le_refl _)).1))
    fun r s2 h2 => ?_
  exact Ret.pure ⟨k1.keepsM.trans h2.1, rfl, hb1.keep h2.1.g.keep⟩

/-- The text of `unaryDone` (`proofs/Sound/Compile/FinMono.lean`). -/
def unaryText (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Straight TM) :=
  (runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, s1) =>
    (kerfS nex s1).bind fun ((o, sub), s2) => toStraightF s2.g.cond s2.g.blocks (Need.this sub) o

/-- **(U-STRAIGHT)**: the block graph behind `+kerf` of `+compile-unary` has `StraightPre` at the block of
`+kerf`, given that this block is there.  Proved under the statics of
the run: `unaryStraight` below. -/
def UnaryStraight (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (nex : NextL LS) (s1 : GenSf TM) (o sub : Nat) (s2 : GenSf TM),
    runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    kerfS nex s1 = some ((o, sub), s2) → (HoonMap.get s2.g.blocks o).isSome = true → StraightPre s2.g o

section

variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}

/-- **No soft call at mono `&`**: behind the run of `+compile-unary` and behind its `+kerf`, `soft.gen` and
`sofp.gen` are the empty maps.  (The model's run at mono `&` is a lifted run in `CM`; `+kerf` at a state where
no label names a part is one too, `kerfS_lift`.) -/
theorem unary_noSoft {nex : NextL LS} {s1 s2 : GenSf TM} {r : Nat × Nat}
    (e1 : runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (e2 : kerfS nex s1 = some (r, s2)) :
    s1.soft = HoonMap.empty ∧ s1.sofp = HoonMap.empty ∧ s2.soft = HoonMap.empty ∧ s2.sofp = HoonMap.empty := by
  have e1' : Comp.liftS (runLCHR env snd true nm CGoalL.done []) (GenSf.ofGen gen0) =
      some (nex, s1) := e1
  have a1 : s1.soft = HoonMap.empty := (liftS_soft e1').1
  have b1 : s1.sofp = HoonMap.empty := liftS_sofp e1'
  have hs1 : NoPart s1 := fun l => by rw [b1]; exact HoonMap.get_empty l
  rw [kerfS_lift nex s1 hs1] at e2
  exact ⟨a1, b1, (liftS_soft e2).1.trans a1, (liftS_sofp e2).trans b1⟩

/-- (TERM) of the first state of a compile. -/
theorem termOK_gen0 : TermOK (GenSf.ofGen (gen0 : Gen TM)).g := TermB.empty (Nat.succ_pos 0)

/-- **(U-STRAIGHT) is a theorem** under the statics of the run at mono `&`: (TERM) holds of `gen0`, the run and
`+kerf` keep it, and nothing jumps to the block of `+kerf`, whose label is the `bo-gen` of the state before
it. -/
theorem unaryStraight (hsnd : SndOK snd) (hh : Hinted env.cod nm) (hc : CalledM env nm) (hx : Axis10 nm) :
    UnaryStraight env snd nm := by
  intro nex s1 o sub s2 e1 e2 hblk
  obtain ⟨nex', s1', e1', post⟩ := runBodyM_ret hsnd hh hc hx
  rw [e1] at e1'; cases e1'
  have hs1 : NoPart s1 := fun l => by rw [(unary_noSoft e1 e2).2.1]; exact HoonMap.get_empty l
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  obtain ⟨p, g2, eq, kR, hp, hb, hfin, hown⟩ := kerf_retF (nex := nex) post.need.look0L post.need.regsL
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).2.1.blk)
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).1) post.th.hop
  have e2' : kerfS nex s1 = some (p, ⟨g2, s1.soft, s1.sofp⟩) := by
    rw [kerfS_lift nex s1 hs1]; simp [Comp.liftS, eq]
  rw [e2] at e2'; cases e2'
  cases hp
  have T2 : TermOK g2 := kR.keep.term T1
  have hd2 : g2.drop = false := by rw [kR.keep.drop]; exact hd1
  refine straightPre_of_term T2 hblk fun k b hk => ?_
  -- a target and a `%bom` label of a block of the run is a block of the run, below its `bo-gen`
  have oldT : ∀ k0 b0, HoonMap.get s1.g.blocks k0 = some b0 →
      (∀ t ∈ finTargets b0.fin, t ≠ s1.g.bo) ∧ bomLabel b0.fin ≠ some s1.g.bo := fun k0 b0 h0 =>
    ⟨fun t ht e => (by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((T1.loc.fin k0 b0 h0).tgt t ht)
      have := (T1.loc.lab t x hx).2
      omega), fun e => (by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((T1.loc.fin k0 b0 h0).bom _ e)
      have := (T1.loc.lab _ x hx).2
      omega)⟩
  by_cases ek : k = s1.g.bo
  · subst ek
    have hf := (hown.resolve_left (by rw [hd2]; exact Bool.false_ne_true)) b hk
    rw [hf]
    refine ⟨fun t ht e => ?_, by simp [bomLabel]⟩
    have et : t = nex.th.there := List.mem_singleton.1 ht
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      (post.th.blk.resolve_left (by rw [hd1]; exact Bool.false_ne_true))
    have := (T1.loc.lab _ x hx).2
    omega
  · obtain ⟨b0, h0, ef⟩ := hfin k b hk ek
    rw [← ef]; exact oldT k b0 h0

/-- **`+compile-unary` returns** (the text of `unaryDone`), under the statics of the run at mono `&` and nothing
else. -/
theorem unaryText_ret (hsnd : SndOK snd) (hh : Hinted env.cod nm) (hc : CalledM env nm) (hx : Axis10 nm) :
    (unaryText env snd nm).isSome = true := by
  have hstr := unaryStraight hsnd hh hc hx
  obtain ⟨nex, s1, e1, post⟩ := runBodyM_ret hsnd hh hc hx
  obtain ⟨⟨o, sub⟩, s2, e2, k, -, hb⟩ := kerfS_blk post.fresh post.need post.th
  have hd : s2.g.drop = false := by
    rw [k.g.keep.drop, post.keeps.g.keep.drop]; rfl
  have hblk : (HoonMap.get s2.g.blocks o).isSome = true :=
    hb.elim (fun h => by rw [hd] at h; cases h) id
  have i1 := ((RW.ok_runModel (RW.envR_parOf true env) rfl nm CGoalL.done []).keep _ nex s1 e1
    ⟨RW.BlocksOK.empty _, RW.SoftsOK.empty _⟩).1
  have i2 : RW.BlocksOK (RW.parOf true env) s2.g.blocks := ((RW.ok_kerfS nex (RW.OkTriv.triv _ _)).keep s1 _ s2 e2 i1).1.1
  have hst := toStraightF_ret (hstr nex s1 o sub s2 e1 e2 hblk) (doxLest_of i2) (ned := Need.this sub) rfl
  unfold unaryText
  rw [e1]
  show ((kerfS nex s1).bind fun (x : (Nat × Nat) × GenSf TM) =>
    toStraightF x.2.g.cond x.2.g.blocks (Need.this x.1.2) x.1.1).isSome = true
  rw [e2]
  exact hst

end

end Formalization.SkaModel.Total
