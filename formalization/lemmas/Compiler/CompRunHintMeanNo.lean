import lemmas.Compiler.CompRunHintMean

/-!
# The case `%mean` of `+run`: the branch `NO` on a constant (README Gaps 25)

At `mono` `&` the branch `NO` of `crKmean` runs only on a constant
(`konst` `[~ n]`, `cmTest` takes `YES` otherwise); at `mono` `|` it runs always, and on a
constant it is the same text.  (K16) The parts are over a run state `M : RunSt` (`CompRunSt.lean`):
`MT` gives the shape `CompRunAtXT`, `MS` the soft shape, and `mono` is the free flag of the subject.  Then `b-ned` is
`[%none ~]`, `+need-ord-alloc-regs` allocates no register, the ops are
`[%hcp n body]`/`[%hce n body]`, and the soft calls (`+soft-new`,
`+soft-bond`) run only when `+sound p [%none ~]` is `|`, where the model
`runLCHR` is `none`: with `snd p [%none ~]` (which `+sound-far` always
gives, `CompRunHintMeanCheck.lean`, `konstOK`) they are never reached and
need no link.  The parts, from the last (nouns `cmN11` to `cmNo`,
`tools/gen/runhintm.py`), each against any model `R` of `p` and `q`:

* `cm_n11`: `$` of `p` under `[%next (lazy-from-need sub-ned) ~ prol]`,
  then `+copy` with the bound need;
* `cm_n10`: the push of `nex-arg`: `+lazy-from-need`, `+sound p b-ned`
  (`SoundAt`), then `cm_n11`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

variable {ctx : Noun}

/-- The goal of the trap: `[%next (lazy-from-need sub-ned) ~ prol]`. -/
noncomputable abbrev cmGoal (ned : Need) (prol : Nat) : CGoalL CSet :=
  CGoalL.next (Lazy.ofSure ⟨ned, HoonSet.empty⟩) (jmp0 prol)

theorem cm_goal_noun (ned : Need) (prol : Nat) : (cmGoal ned prol).toNoun
    = C (A 0x7478656e) (C (C (C ned.toNoun (A 0)) (C (A 0) (A 0))) (C (A 0) (A prol))) := by
  simp [CGoalL.toNoun, Lazy.toNoun_ofSure, lazyNoun, Sure.toNoun, HoonSet.toNoun_empty, Jmp.toNoun, jmp0, listNoun]

/-- `nex-arg` on the branch `+sound` yes: `[(lazy-from-need sub-ned) ~ prol]`. -/
noncomputable abbrev cmArg0 (ned : Need) (prol : Nat) : NextL CSet := ⟨Lazy.ofSure ⟨ned, HoonSet.empty⟩, jmp0 prol⟩

/-- The model from the run of `p` on, under the goal of `nex-arg` (track K45: `ga` is a parameter;
it is `cmArg0 sub-ned prol` at `+sound` yes and what `+soft-bond` returns at `+sound` no). -/
noncomputable def cmTail11 (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (p : Nomm)
    (ga : NextL CSet) (laz : Lazy CSet) (region : List Nat) : M.M (NextL CSet) := do
  let nexTrap ← R p ga.goal region
  M.lift (copyL nexTrap laz)

/-- The bottom of the stack of `crKmean`'s pushes: `sub-ned`, `b-ned`,
`konst`, then the subject of `$`. -/
abbrev cmSubj (subnedN bnedN KV mono nommN goalN regionN sup : Noun) (g : Gen (TreapMap mugF)) (x : GenRest)
    (ctx : Noun) : Noun :=
  C subnedN (C bnedN (C KV (crSubj mono nommN goalN regionN sup (compCore g x ctx))))

/-- The subject at the push of `nex-arg`: `prol`, `nex-fol2`, `nex-fol1`, `epil`, two more pushes,
the ops, `sub-v`, then `cmSubj`. -/
abbrev cmSubjA (prol : Nat) (nF2N nF1N epilN n5N n4N opsN subvN subnedN bnedN KV mono nommN goalN regionN sup : Noun)
    (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) : Noun :=
  C (A prol) (C nF2N (C nF1N (C epilN (C n5N (C n4N (C opsN (C subvN
    (cmSubj subnedN bnedN KV mono nommN goalN regionN sup g x ctx))))))))

/-- **From the run of `p` on**: `p` under the goal of `nex-arg` (any `ga`, track K45), then `+copy`
with the bound need. -/
theorem cm_n11 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (region : List Nat)
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (mono goalN sup KV nF1N epilN n5N n4N opsN subvN subnedN bnedN : Noun)
    (ga nF2 : NextL CSet) (prol : Nat)
    (hp : LinkM M R ctx X Y p ga.goal region s)
    (hcp : ∀ n s', R p ga.goal region s = some (n, s') → CopyH (M.g s').re n.laz nF2.laz)
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C ga.goal.toNoun (cmSubjA prol nF2.goal.toNoun nF1N epilN n5N n4N opsN subvN subnedN bnedN KV
        mono (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s) x ctx)) cmN11
      = (cmTail11 M R p ga nF2.laz region s).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨x2, hy2, hp1⟩ := hp x mono sup hx hX
  refine ⟨x2, hy2, ?_⟩
  simp only [crSubj, compCore, cr_next_nounL] at hp1
  have hD2 := comp_cp_at
  simp only [cmSubjA, cmSubj, crSubj, compCore, cr_next_nounL]
  cases e1 : R p ga.goal region s with
  | none =>
    rw [e1] at hp1
    generalize comp.door = Dr at hp1 hD2 ⊢
    unfold cmN11
    simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, hp1, cmTail11, bind, StateT.bind, e1]
  | some r1 =>
    obtain ⟨n1, s8⟩ := r1
    have hcpy := comp_copy_all h7 (M.out s8 x2) (M.g s8) n1 nF2.laz (hcp n1 s8 e1)
    simp only [compCore, cr_next_nounL] at hcpy
    rw [e1] at hp1
    simp only [Option.map_some, cr_next_nounL] at hp1
    generalize comp.door = Dr at hp1 hD2 hcpy ⊢
    unfold cmN11
    simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, hp1, cmTail11, bind, StateT.bind, e1, hD2, cr_cp_arm, hcpy,
      RunSt.lift_apply, M.g_up, M.out_up, Function.comp_def]

/-- **The push of `nex-arg` at `+sound` yes**, at any `b-ned` (K44) on any run state:
`+lazy-from-need` of `sub-ned`, the test `+sound p b-ned` (`SoundAt`, `&` by `hsp`): `nex-arg` is
`cmArg0 sub-ned prol` and the state stays. -/
theorem cm_arg_yes (M : RunSt) (h7 : slot? 7 ctx = some compK) {snd : Nomm → NeedOrd → Bool} (p q : Nomm)
    (b : Bell) (body : Noun) (k : Option Noun) (region : List Nat) (x : GenRest) (s : M.σ)
    (mono goalN sup KV nF2N nF1N epilN n5N n4N opsN subvN : Noun) (ned : Need) (bned : NeedOrd) (prol : Nat)
    (hs : SoundAt ctx snd p) (hsp : snd p bned = true) :
    nock (cmSubjA prol nF2N nF1N epilN n5N n4N opsN subvN ned.toNoun bned.toNoun KV
        mono (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s) x ctx) cmArg
      = some (C (cmArg0 ned prol).goal.toNoun (genNoun (M.g s) x)) := by
  have h15 := cr_ctx15 h7
  have hsn := hs (M.g s) x bned
  rw [hsp] at hsn
  have hS := comp_sound_at
  simp only [cmSubjA, crSubj, compCore, cmSubj, Nomm.toNoun, NextL.goal, cm_goal_noun] at hsn ⊢
  generalize comp.door = Dr at hsn hS ⊢
  nock_open cmArg
  simp [nock_exec, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hS, snd_arm, hsn, loob]

/-- **From the push of `nex-arg` on** (track K45: AGAINST ANY STEP `a` of the model that the push
`cmArg` runs as, `hA`, with the rest after it `fx`; it was the step of `+sound` yes, `cm_arg_yes`,
which is the instance `a := pure (cmArg0 sub-ned prol)`, `fx := fun _ => x`): the new `gen`, then
`cm_n11` under the goal the step returns. -/
theorem cm_n10 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (p q : Nomm)
    (b : Bell) (body : Noun)
    (k : Option Noun) (region : List Nat) (x : GenRest) (s : M.σ) (hx : M.pre s x)
    (mono goalN sup KV nF1N epilN n5N n4N opsN subvN subnedN bnedN : Noun) (nF2 : NextL CSet)
    (prol : Nat) (a : M.M (NextL CSet)) (fx : M.σ → GenRest)
    (hA : nock (cmSubjA prol nF2.goal.toNoun nF1N epilN n5N n4N opsN subvN subnedN bnedN KV
        mono (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s) x ctx) cmArg
      = (a s).map fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (fx r.2)))
    (hfx : ∀ ga s', a s = some (ga, s') → M.pre s' (fx s') ∧ X (fx s') mono sup ∧ Y x (fx s'))
    (hYk : YOkM M X Y)
    (hp : ∀ ga s', a s = some (ga, s') → LinkM M R ctx X Y p ga.goal region s')
    (hcp : ∀ ga s' n s'', a s = some (ga, s') → R p ga.goal region s' = some (n, s'') →
      CopyH (M.g s'').re n.laz nF2.laz) :
    ∃ x', Y x x' ∧ nock (cmSubjA prol nF2.goal.toNoun nF1N epilN n5N n4N opsN subvN subnedN bnedN KV
        mono (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s) x ctx) cmN10
      = ((a >>= fun ga => cmTail11 M R p ga nF2.laz region) s).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  cases ea : a s with
  | none =>
    refine ⟨x, hYk.refl x, ?_⟩
    rw [ea] at hA
    simp only [Option.map_none] at hA
    unfold cmN10
    simp [nock_exec, hA, bind, StateT.bind, ea]
  | some r =>
    obtain ⟨ga, s1⟩ := r
    obtain ⟨hx1, hX1, hy1⟩ := hfx ga s1 ea
    rw [ea] at hA
    simp only [Option.map_some] at hA
    obtain ⟨x2, hy2, ht⟩ := cm_n11 M h7 p q b body k region (fx s1) s1 hx1 mono goalN sup KV nF1N epilN n5N n4N opsN
      subvN subnedN bnedN ga nF2 prol (hp ga s1 ea) (fun n s'' e => hcp ga s1 n s'' ea e) hX1
    refine ⟨x2, hYk.trans hy1 hy2, ?_⟩
    simp only [cmSubjA, cmSubj, crSubj, compCore] at hA ht ⊢
    generalize comp.door = Dr at hA ht ⊢
    unfold cmN10
    simp [nock_exec, hA, ht, bind, StateT.bind, ea]

/-- **What the chain takes of the push of `nex-arg`** (track K46): the model's step `arg` (of
`sub-ned`, `epil`, `there.then.nex-fol2`, `prol`) is what the generated noun `cmArg` runs as, at
every state and every rest the state fits, with a rest after it (`fx`) that fits the state the step
leaves, keeps `X` and is `Y`-related to the start.  These are `hA` and `hfx` of `cm_n10`; they are
not a conjunct of `CmRest` because they speak of the nouns of the pushes (`KV`, the ops, `sub-v`),
which the parts that give `CmRest` (`cmRest_of`) do not know. -/
def CmArgOk (M : RunSt) (ctx : Noun) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop)
    (nommN bnedN : Noun) (region : List Nat) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) : Prop :=
  ∀ (ned : Need) (epil prol : Nat) (nF2 : NextL CSet) (s : M.σ) (x : GenRest)
    (mono goalN sup KV nF1N n5N n4N opsN subvN : Noun), M.pre s x → X x mono sup →
    ∃ fx : M.σ → GenRest,
      nock (cmSubjA prol nF2.goal.toNoun nF1N (A epil) n5N n4N opsN subvN ned.toNoun bnedN KV
          mono nommN goalN (listNoun A region) sup (M.g s) x ctx) cmArg
        = (arg ned epil nF2.th.there prol s).map (fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (fx r.2))) ∧
      ∀ ga s', arg ned epil nF2.th.there prol s = some (ga, s') →
        M.pre s' (fx s') ∧ X (fx s') mono sup ∧ Y x (fx s')

/-- The step of `+sound` yes, `pure (cmArg0 sub-ned prol)`, meets `CmArgOk` on any run state
(`cm_arg_yes`): the state and the rest stay. -/
theorem cmArgOk_yes (M : RunSt) (h7 : slot? 7 ctx = some compK) {snd : Nomm → NeedOrd → Bool}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y) (p q : Nomm) (b : Bell)
    (body : Noun) (k : Option Noun) (region : List Nat) (bned : NeedOrd) (hs : SoundAt ctx snd p)
    (hsp : snd p bned = true) :
    CmArgOk M ctx X Y (Nomm.mean p b q body k).toNoun bned.toNoun region
      (fun ned _ _ prol => pure (cmArg0 ned prol)) := by
  intro ned epil prol nF2 s x mono goalN sup KV nF1N n5N n4N opsN subvN hx hX
  refine ⟨fun _ => x, ?_, fun ga s' e => ?_⟩
  · exact cm_arg_yes M h7 p q b body k region x s mono goalN sup KV nF2.goal.toNoun nF1N (A epil) n5N n4N opsN subvN
      ned bned prol hs hsp
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hx, hX, hYk.refl _⟩

/-! ## From the run of `q` -/

/-- The blobs of the epilogue and the prologue, over the op (track K45: a constant has
`[%hce n body]` / `[%hcp n body]`, a computed trap `[%hme b sub-v body]` / `[%hmp b sub-v body]`). -/
abbrev cmEpil (eop : Pole) (th : Jmp) : Blob := ⟨[], [eop], Termin.hop th⟩
abbrev cmProl (pop : Pole) (th : Jmp) : Blob := ⟨[], [pop], Termin.hop th⟩

/-- `[prol-op epil-op]`. -/
abbrev cmOps (pop eop : Pole) : Noun := C pop.toNoun eop.toNoun

/-- The model from the run of `q` on.  Track K46: the push of `nex-arg` is the step `arg` (of
`sub-ned`, `epil`, `there.then.nex-fol2`, `prol`); it was `pure (cmArg0 ned prol)`, the step of
`+sound` yes. -/
noncomputable def cmTail7 (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm)
    (pop : Pole) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) (ned : Need) (laz : Lazy CSet) (epil : Nat)
    (region : List Nat) : M.M (NextL CSet) := do
  let nexFol1 ← R q (CGoalL.next laz (jmp0 epil)) region
  let nexFol2 ← M.lift (lazyBound nexFol1 region)
  let prol ← M.lift (emit (cmProl pop nexFol2.th))
  let ga ← arg ned epil nexFol2.th.there prol
  cmTail11 M R p ga nexFol2.laz region

/-- **What the part from the run of `q` takes**: the link of `q` at its goal,
the link of `p` after `+lazy-bound`, the prologue and the step `arg`, at the goal and the state
the step returns (track K46), and the `CopyH` of the `+copy`. -/
def CmRest (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (p q : Nomm) (pop : Pole)
    (arg : Need → Nat → Nat → Nat → M.M (NextL CSet))
    (region : List Nat) (ned : Need) (laz : Lazy CSet) (epil : Nat) (s4 : M.σ) : Prop :=
  LinkM M R ctx X Y q (CGoalL.next laz (jmp0 epil)) region s4 ∧
  (∀ n1 s5 n2 g6 ga s7, R q (CGoalL.next laz (jmp0 epil)) region s4 = some (n1, s5) →
    lazyBound n1 region (M.g s5) = some (n2, g6) →
    arg ned epil n2.th.there g6.bo (M.up s5 (cfEmitG (cmProl pop n2.th) g6)) = some (ga, s7) →
    LinkM M R ctx X Y p ga.goal region s7) ∧
  (∀ n1 s5 n2 g6 ga s7 n3 s8, R q (CGoalL.next laz (jmp0 epil)) region s4 = some (n1, s5) →
    lazyBound n1 region (M.g s5) = some (n2, g6) →
    arg ned epil n2.th.there g6.bo (M.up s5 (cfEmitG (cmProl pop n2.th) g6)) = some (ga, s7) →
    R p ga.goal region s7 = some (n3, s8) →
    CopyH (M.g s8).re n3.laz n2.laz)

/-- **From the run of `q` on**: `q`, `+lazy-bound`, the prologue, `cm_n10`.  Track K44: at any
`b-ned`; the two ops are parameters (`cmOps pop eop`, track K45); track K46: against any step `arg`
of the push of `nex-arg` with `CmArgOk` (it was the step of `+sound` yes, the instance
`cmArgOk_yes`). -/
theorem cm_n7 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (pop eop : Pole) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) (region : List Nat)
    (x : GenRest) (s4 : M.σ) (hx : M.pre s4 x)
    (mono goalN sup KV n4N subvN : Noun) (ned : Need) (bned : NeedOrd) (nex5 : NextL CSet) (epil : Nat)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hA : CmArgOk M ctx X Y (Nomm.mean p b q body k).toNoun bned.toNoun region arg)
    (hR : CmRest M R ctx X Y p q pop arg region ned nex5.laz epil s4) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (A epil) (C nex5.goal.toNoun (C n4N (C (cmOps pop eop) (C subvN (cmSubj ned.toNoun bned.toNoun KV mono
      (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s4) x ctx)))))) cmN7
      = (cmTail7 M R p q pop arg ned nex5.laz epil region s4).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  obtain ⟨hq, hp, hcp⟩ := hR
  obtain ⟨x1, hy1, hq1⟩ := hq x mono sup hx hX
  simp only [crSubj, compCore, cgl_next_noun, cr_jmp0] at hq1
  have hD1 := comp_lb_at
  have hD2 := comp_emit_at
  simp only [cmSubj, crSubj, compCore, cr_next_nounL, cmOps]
  cases e1 : R q (CGoalL.next nex5.laz (jmp0 epil)) region s4 with
  | none =>
    refine ⟨x1, hy1, ?_⟩
    rw [e1] at hq1
    generalize comp.door = Dr at hq1 hD1 hD2 ⊢
    nock_open cmN7
    simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, hq1, cmTail7, bind, StateT.bind, e1]
  | some r1 =>
    obtain ⟨n1, s5⟩ := r1
    obtain ⟨hx1, hX1, hy1'⟩ := hYk.step s5 hx hX hy1
    rw [e1] at hq1
    simp only [Option.map_some, cr_next_nounL] at hq1
    have hlb := comp_lazy_bound hc (M.out s5 x1) (M.g s5) n1 region
    simp only [compCore, cr_next_nounL] at hlb
    cases e2 : lazyBound (S := CSet) (Map := TreapMap mugF) n1 region (M.g s5) with
    | none =>
      refine ⟨x1, hy1, ?_⟩
      rw [e2] at hlb
      generalize comp.door = Dr at hq1 hD1 hD2 hlb ⊢
      nock_open cmN7
      simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, hq1, cmTail7, bind, StateT.bind, e1, hD1, lb_arm, hlb, e2,
        RunSt.lift_apply]
    | some r2 =>
      obtain ⟨n2, g6⟩ := r2
      rw [e2] at hlb
      simp only [Option.map_some, cr_next_nounL] at hlb
      have he := cf_emit (x := M.out s5 x1) hc g6 (cmProl pop n2.th)
      simp only [cmProl, Blob.toNoun, listNoun, Termin.toNoun, Tag.hop] at he
      have hx5 : M.pre (M.up s5 (cfEmitG (cmProl pop n2.th) g6)) (M.out s5 x1) := by rw [M.pre_up]; exact hx1
      obtain ⟨fx, hAe, hfx⟩ := hA ned epil g6.bo n2 (M.up s5 (cfEmitG (cmProl pop n2.th) g6)) (M.out s5 x1) mono goalN
        sup KV n1.goal.toNoun nex5.goal.toNoun n4N (cmOps pop eop) subvN hx5 hX1
      obtain ⟨x2, hy2, ht⟩ := cm_n10 M h7 p q b body k region (M.out s5 x1) (M.up s5 (cfEmitG (cmProl pop n2.th) g6))
        hx5 mono goalN sup KV n1.goal.toNoun (A epil) nex5.goal.toNoun n4N (cmOps pop eop) subvN ned.toNoun
        bned.toNoun n2 g6.bo (arg ned epil n2.th.there g6.bo) fx hAe hfx hYk
        (fun ga s' e => hp n1 s5 n2 g6 ga s' e1 e2 e)
        (fun ga s' n' s'' e e' => hcp n1 s5 n2 g6 ga s' n' s'' e1 e2 e e')
      refine ⟨x2, hYk.trans hy1' hy2, ?_⟩
      simp only [cmSubjA, cmSubj, crSubj, compCore, cr_next_nounL, Nomm.toNoun, cmOps,
        M.g_up] at ht
      generalize comp.door = Dr at hq1 hD1 hD2 hlb he ht ⊢
      nock_open cmN7
      simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, hq1, cmTail7, bind, StateT.bind, e1, hD1, lb_arm, hlb, e2,
        hD2, comp_emit_arm, he, cf_emit_g, ht, RunSt.lift_apply, M.g_up, M.out_up, M.up_up]

/-! ## From `+past-if` -/

/-- The model from `+past-if` on. -/
noncomputable def cmFrom (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet))
    (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (pop eop : Pole) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet))
    (ned : Need) (region : List Nat) (nex : NextL CSet) : M.M (NextL CSet) := do
  let nex ← M.lift (pastIfL snd nex q region)
  let epil ← M.lift (emit (cmEpil eop nex.th))
  cmTail7 M R p q pop arg ned nex.laz epil region

/-- **From `+past-if` on**: `+past-if`, the epilogue, `cm_n7`. -/
theorem cm_n5 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {snd : Nomm → NeedOrd → Bool} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (pop eop : Pole) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) (region : List Nat)
    (x : GenRest) (s1 : M.σ) (hx : M.pre s1 x)
    (mono goalN sup KV subvN : Noun) (ned : Need) (bned : NeedOrd) (nex4 : NextL CSet)
    (hsq : SoundAt ctx snd q)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hA : CmArgOk M ctx X Y (Nomm.mean p b q body k).toNoun bned.toNoun region arg)
    (hR : ∀ nex5 g2, pastIfL snd nex4 q region (M.g s1) = some (nex5, g2) →
      CmRest M R ctx X Y p q pop arg region ned nex5.laz g2.bo (M.up s1 (cfEmitG (cmEpil eop nex5.th) g2)))
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex4.goal.toNoun (C (cmOps pop eop) (C subvN (cmSubj ned.toNoun bned.toNoun KV mono
      (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s1) x ctx)))) cmN5
      = (cmFrom M R snd p q pop eop arg ned region nex4 s1).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hpi := comp_past_if h7 x (M.g s1) nex4 q region hsq
  simp only [cmSubj, crSubj, compCore, cr_next_nounL, cmOps] at hpi ⊢
  have hD1 := comp_past_if_at
  have hD2 := comp_emit_at
  cases e1 : pastIfL snd nex4 q region (M.g s1) with
  | none =>
    refine ⟨x, hYk.refl x, ?_⟩
    rw [e1] at hpi
    generalize comp.door = Dr at hpi hD1 hD2 ⊢
    nock_open cmN5
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pi_arm, hpi, cmFrom, bind, StateT.bind, e1, RunSt.lift_apply]
  | some r =>
    obtain ⟨nex5, g2⟩ := r
    rw [e1] at hpi
    simp only [Option.map_some, cr_next_nounL] at hpi
    have he := cf_emit (x := x) hc g2 (cmEpil eop nex5.th)
    simp only [cmEpil, Blob.toNoun, listNoun, Termin.toNoun, Tag.hop] at he
    obtain ⟨x1, hy1, ht⟩ := cm_n7 M h7 p q b body k pop eop arg region x
      (M.up s1 (cfEmitG (cmEpil eop nex5.th) g2))
      (by rw [M.pre_up]; exact hx) mono goalN sup KV nex4.goal.toNoun subvN ned bned nex5
      g2.bo hYk hA (hR nex5 g2 e1) hX
    refine ⟨x1, hy1, ?_⟩
    simp only [cmSubj, crSubj, compCore, cr_next_nounL, Nomm.toNoun, cmOps,
      M.g_up] at ht
    generalize comp.door = Dr at hpi hD1 hD2 he ht ⊢
    nock_open cmN5
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pi_arm, hpi, hD2, comp_emit_arm, he, ht, cmFrom, bind,
      StateT.bind, e1, cf_emit_g, RunSt.lift_apply, M.g_up, M.up_up]

/-! ## The branch from its start -/

/-- The op of the prologue (`pro`) or of the epilogue: of a constant `n` `[%hcp n body]` /
`[%hce n body]`, of a computed trap `[%hmp b sub-v body]` / `[%hme b sub-v body]`. -/
def cmOp (pro : Bool) (konst : Option Noun) (b : Bell) (subV : List Nat) (body : Noun) : Pole :=
  match konst, pro with
  | some n, true => Pole.hcp n body
  | some n, false => Pole.hce n body
  | Option.none, true => Pole.hmp b subV body
  | Option.none, false => Pole.hme b subV body

/-- **What the head takes** (track K45): on a constant `b-ned` is `[%none ~]` and the rest stays;
with no constant it is what `+callee-need` of the trap's bell returns, which may compile the
callee and so move the rest from `x` to `x0` (`cne_stepR` gives it from `RinAt` and `NeedStep`). -/
def CmNeed (ctx : Noun) (konst : Option Noun) (b : Bell) (bned : NeedOrd) (g : Gen (TreapMap mugF))
    (x x0 : GenRest) : Prop :=
  match konst with
  | some _ => bned = NeedOrd.none ∧ x0 = x
  | Option.none => nock (C cneBat (C b.toNoun (compCore g x ctx))) cneBat = some (C bned.toNoun (genNoun g x0))

/-- The model of the branch from its start: `+need-ord-alloc-regs` of `b-ned`, `+simple-next`,
then `cmFrom` with the ops of `konst` over the registers of `sub-ned` and the step `arg` of the
push of `nex-arg` (track K46). -/
noncomputable def cmCase (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet))
    (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (b : Bell) (body : Noun) (konst : Option Noun) (bned : NeedOrd)
    (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) (goal : CGoalL CSet) (region : List Nat) :
    M.M (NextL CSet) := do
  let subNed ← M.lift (needOrdAllocRegs bned)
  let nex ← M.lift (simpleNextL goal)
  cmFrom M R snd p q (cmOp true konst b (flattenNeed subNed) body) (cmOp false konst b (flattenNeed subNed) body)
    arg subNed region nex

/-- **The branch `NO`** (track K45: over the head; it was on a constant, which is the instance
`konst := some n`, `bned := [%none ~]`, `x0 := x`): `b-ned` (`[%none ~]`, or `+callee-need` of the
trap's bell: `CmNeed`), `+need-ord-alloc-regs`, `+flatten-need`, the two ops (`cmOp`),
`+simple-next`, `cm_n5`.  The rest after the head is `x0`.  Track K46: at either answer of
`+sound p b-ned`, against the step `arg` of the push with `CmArgOk`. -/
theorem cm_no (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {snd : Nomm → NeedOrd → Bool} (p q : Nomm) (b : Bell) (body : Noun)
    (k konst : Option Noun) (bned : NeedOrd) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) (goal : CGoalL CSet)
    (region : List Nat) (x x0 : GenRest) (s : M.σ)
    (hx0 : M.pre s x0) (mono sup : Noun) (hne : CmNeed ctx konst b bned (M.g s) x x0)
    (hsq : SoundAt ctx snd q)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hA : CmArgOk M ctx X Y (Nomm.mean p b q body k).toNoun bned.toNoun region arg)
    (hR : ∀ subNed g0 nex4 g1 nex5 g2, needOrdAllocRegs bned (M.g s) = some (subNed, g0) →
      simpleNextL goal g0 = some (nex4, g1) → pastIfL snd nex4 q region g1 = some (nex5, g2) →
      CmRest M R ctx X Y p q (cmOp true konst b (flattenNeed subNed) body) arg region subNed nex5.laz g2.bo
        (M.up s (cfEmitG (cmEpil (cmOp false konst b (flattenNeed subNed) body) nex5.th) g2)))
    (hX0 : X x0 mono sup) :
    ∃ x', Y x0 x' ∧ nock (C (unitNoun id konst) (crSubj mono (Nomm.mean p b q body k).toNoun goal.toNoun
      (listNoun A region) sup (compCore (M.g s) x ctx))) cmNo
      = (cmCase M R snd p q b body konst bned arg goal region s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hD1 := cne_at
  have hD2 := noar_at
  have hD3 := comp_fn_at
  have hnoar := noar_gate ctx x0 bned (M.g s)
  simp only [cmCase, bind, StateT.bind, RunSt.lift_apply]
  -- the head: on a constant no call (the dummy `hne` keeps the two cases one text)
  rcases (show konst = Option.none ∨ ∃ n, konst = some n by cases konst <;> simp) with hkc | ⟨n, hkc⟩
  all_goals first
    | (guard_hyp hkc : konst = Option.none
       simp only [CmNeed, hkc] at hne)
    | (obtain ⟨hb, hxe⟩ := (show bned = NeedOrd.none ∧ x0 = x by simpa only [CmNeed, hkc] using hne)
       rw [← hxe]
       have hne : C (A 0x656e6f6e) (A 0) = bned.toNoun := by rw [hb]; simp [NeedOrd.toNoun, Tag.none])
  all_goals (
    cases ea : needOrdAllocRegs bned (M.g s) with
    | none =>
      refine ⟨x0, hYk.refl x0, ?_⟩
      rw [ea] at hnoar
      simp only [Option.map_none] at hnoar
      simp only [crSubj, compCore, Nomm.toNoun, hkc, unitNoun, id] at hne hnoar ⊢
      generalize comp.door = Dr at hne hnoar hD1 hD2 hD3 ⊢
      nock_open cmNo
      simp [nock_exec, crSubj, Nomm.toNoun, hD1, hne, hD2, noarHint, h7, hnoar, NeedOrd.toNoun, Need.toNoun, Tag.none]
    | some r0 =>
      obtain ⟨subNed, g0⟩ := r0
      rw [ea] at hnoar
      simp only [Option.map_some] at hnoar
      have hfn := comp_flatten_need hc (genNoun g0 x0) subNed
      have hsn := comp_simple_next hc x0 g0 goal mono (Nomm.mean p b q body k).toNoun (listNoun A region) sup
      cases e : simpleNextL (S := CSet) (Map := TreapMap mugF) goal g0 with
      | none =>
        refine ⟨x0, hYk.refl x0, ?_⟩
        rw [e] at hsn
        simp only [Option.map_none] at hsn
        simp only [crSubj, compCore, Nomm.toNoun, hkc, unitNoun, id] at hne hsn hnoar hfn ⊢
        generalize comp.door = Dr at hne hsn hnoar hD1 hD2 hD3 hfn ⊢
        nock_open cmNo
        simp [nock_exec, crSubj, Nomm.toNoun, hD1, hne, hsn, cr_bat_sn, hD2, noarHint, h7, hnoar, hD3, comp_fn_arm, hfn,
          NeedOrd.toNoun, Need.toNoun, Tag.none, cmN4, e, M.g_up, M.up_up]
      | some r =>
        obtain ⟨nex4, g1⟩ := r
        rw [e] at hsn
        simp only [Option.map_some] at hsn
        obtain ⟨x1, hy1, hk⟩ := cm_n5 M h7 p q b body k (cmOp true konst b (flattenNeed subNed) body)
          (cmOp false konst b (flattenNeed subNed) body) arg region x0 (M.up s g1) (by rw [M.pre_up]; exact hx0) mono
          goal.toNoun sup (unitNoun id konst) (listNoun A (flattenNeed subNed)) subNed bned nex4 hsq hYk hA
          (fun nex5 g2 e1 => by
            rw [M.up_up]
            exact hR subNed g0 nex4 g1 nex5 g2 ea e (by rw [M.g_up] at e1; exact e1)) hX0
        refine ⟨x1, hy1, ?_⟩
        simp only [cmSubj, crSubj, compCore, Nomm.toNoun, cmOps, hkc, cmOp, Pole.toNoun, Tag.hcp, Tag.hce, Tag.hmp,
          Tag.hme, M.g_up, unitNoun, id] at hne hsn hk hnoar hfn ⊢
        generalize comp.door = Dr at hne hsn hk hnoar hD1 hD2 hD3 hfn ⊢
        nock_open cmNo
        simp [nock_exec, crSubj, Nomm.toNoun, hD1, hne, hsn, cr_bat_sn, hD2, noarHint, h7, hnoar, hD3, comp_fn_arm,
          hfn, NeedOrd.toNoun, Need.toNoun, Tag.none, hk, Tag.hcp, Tag.hce, Tag.hmp, Tag.hme, cmN4, e, M.g_up,
          M.up_up, hkc, cmOp])

end Compiler
end Formalization

#check @Formalization.Compiler.cm_n10
#check @Formalization.Compiler.cm_n11
#check @Formalization.Compiler.cm_arg_yes
#check @Formalization.Compiler.cm_n7
#check @Formalization.Compiler.cm_n5
#check @Formalization.Compiler.cm_no
#check @Formalization.Compiler.cmCase
#check @Formalization.Compiler.CmNeed
#check @Formalization.Compiler.cmOp
#check @Formalization.Compiler.CmArgOk
#check @Formalization.Compiler.cmArgOk_yes
#check @Formalization.Compiler.CmRest
#check @Formalization.Compiler.cmTail7
#check @Formalization.Compiler.cmFrom
#print axioms Formalization.Compiler.cm_no
#print axioms Formalization.Compiler.cm_n10
