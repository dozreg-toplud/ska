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

/-- The model from the run of `p` on. -/
noncomputable def cmTail11 (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (p : Nomm)
    (ned : Need) (laz : Lazy CSet) (prol : Nat) (region : List Nat) : M.M (NextL CSet) := do
  let nexTrap ← R p (cmGoal ned prol) region
  M.lift (copyL nexTrap laz)

/-- The bottom of the stack of `crKmean`'s pushes: `sub-ned`, `b-ned`,
`konst`, then the subject of `$`. -/
abbrev cmSubj (subnedN bnedN KV mono nommN goalN regionN sup : Noun) (g : Gen (TreapMap mugF)) (x : GenRest)
    (ctx : Noun) : Noun :=
  C subnedN (C bnedN (C KV (crSubj mono nommN goalN regionN sup (compCore g x ctx))))

/-- **From the run of `p` on**: `p` under `[%next (lazy-from-need sub-ned) ~
prol]`, then `+copy` with the bound need. -/
theorem cm_n11 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (region : List Nat)
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (mono goalN sup KV nF1N epilN n5N n4N opsN subvN bnedN : Noun)
    (ned : Need) (nF2 : NextL CSet) (prol : Nat)
    (hp : LinkM M R ctx X Y p (cmGoal ned prol) region s)
    (hcp : ∀ n s', R p (cmGoal ned prol) region s = some (n, s') → CopyH (M.g s').re n.laz nF2.laz)
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (cmGoal ned prol).toNoun (C (A prol) (C nF2.goal.toNoun (C nF1N (C epilN (C n5N (C n4N (C opsN
      (C subvN (cmSubj ned.toNoun bnedN KV mono (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup
        (M.g s) x ctx)))))))))) cmN11
      = (cmTail11 M R p ned nF2.laz prol region s).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨x2, hy2, hp1⟩ := hp x mono sup hx hX
  refine ⟨x2, hy2, ?_⟩
  simp only [crSubj, compCore] at hp1
  have hD2 := comp_cp_at
  simp only [cmSubj, crSubj, compCore, cr_next_nounL]
  cases e1 : R p (cmGoal ned prol) region s with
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

/-- **From the push of `nex-arg` on**: `+lazy-from-need` of `sub-ned`,
`+sound p b-ned` (`&` by `hsp`), then `cm_n11`.  Track K44: AT ANY `b-ned` (it was at `[%none ~]`,
the need of a constant): this is the branch `+sound` YES of a `%mean` with a computed trap too,
whose `b-ned` is the need of the trap's bell (`+callee-need`) and whose `sub-ned` carries its
registers; the constant is the instance `bned := NeedOrd.none` (`cm_n7`). -/
theorem cm_n10 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {snd : Nomm → NeedOrd → Bool} (p q : Nomm)
    (b : Bell) (body : Noun)
    (k : Option Noun) (region : List Nat) (x : GenRest) (s : M.σ) (hx : M.pre s x)
    (mono goalN sup KV nF1N epilN n5N n4N opsN subvN : Noun) (ned : Need) (bned : NeedOrd) (nF2 : NextL CSet)
    (prol : Nat)
    (hs : SoundAt ctx snd p) (hsp : snd p bned = true)
    (hp : LinkM M R ctx X Y p (cmGoal ned prol) region s)
    (hcp : ∀ n s', R p (cmGoal ned prol) region s = some (n, s') → CopyH (M.g s').re n.laz nF2.laz)
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (A prol) (C nF2.goal.toNoun (C nF1N (C epilN (C n5N (C n4N (C opsN
      (C subvN (cmSubj ned.toNoun bned.toNoun KV mono (Nomm.mean p b q body k).toNoun goalN
        (listNoun A region) sup (M.g s) x ctx))))))))) cmN10
      = (cmTail11 M R p ned nF2.laz prol region s).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  have h15 := cr_ctx15 h7
  obtain ⟨x2, hy2, ht⟩ := cm_n11 M h7 p q b body k region x s hx mono goalN sup KV nF1N epilN n5N n4N opsN subvN
    bned.toNoun ned nF2 prol hp hcp hX
  refine ⟨x2, hy2, ?_⟩
  have hsn := hs (M.g s) x bned
  rw [hsp] at hsn
  rw [cm_goal_noun] at ht
  have hS := comp_sound_at
  simp only [crSubj, compCore, cmSubj, Nomm.toNoun] at ht hsn ⊢
  generalize comp.door = Dr at ht hsn hS ⊢
  nock_open cmN10
  simp [nock_exec, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hS, snd_arm, hsn, loob, ht]

/-! ## From the run of `q` -/

/-- The blobs of the epilogue and the prologue of a constant. -/
abbrev cmEpil (n body : Noun) (th : Jmp) : Blob := ⟨[], [Pole.hce n body], Termin.hop th⟩
abbrev cmProl (n body : Noun) (th : Jmp) : Blob := ⟨[], [Pole.hcp n body], Termin.hop th⟩

/-- `[prol-op epil-op]` of a constant. -/
abbrev cmOps (n body : Noun) : Noun := C (Pole.hcp n body).toNoun (Pole.hce n body).toNoun

/-- The model from the run of `q` on. -/
noncomputable def cmTail7 (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm)
    (n body : Noun) (ned : Need) (laz : Lazy CSet) (epil : Nat) (region : List Nat) :
    M.M (NextL CSet) := do
  let nexFol1 ← R q (CGoalL.next laz (jmp0 epil)) region
  let nexFol2 ← M.lift (lazyBound nexFol1 region)
  let prol ← M.lift (emit (cmProl n body nexFol2.th))
  cmTail11 M R p ned nexFol2.laz prol region

/-- **What the part from the run of `q` takes**: the link of `q` at its goal,
the link of `p` at its goal after `+lazy-bound` and the prologue, the
`CopyH` of the `+copy`. -/
def CmRest (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (p q : Nomm) (n body : Noun)
    (region : List Nat) (ned : Need) (laz : Lazy CSet) (epil : Nat) (s4 : M.σ) : Prop :=
  LinkM M R ctx X Y q (CGoalL.next laz (jmp0 epil)) region s4 ∧
  (∀ n1 s5 n2 g6, R q (CGoalL.next laz (jmp0 epil)) region s4 = some (n1, s5) →
    lazyBound n1 region (M.g s5) = some (n2, g6) →
    LinkM M R ctx X Y p (cmGoal ned g6.bo) region (M.up s5 (cfEmitG (cmProl n body n2.th) g6))) ∧
  (∀ n1 s5 n2 g6 n3 s8, R q (CGoalL.next laz (jmp0 epil)) region s4 = some (n1, s5) →
    lazyBound n1 region (M.g s5) = some (n2, g6) →
    R p (cmGoal ned g6.bo) region (M.up s5 (cfEmitG (cmProl n body n2.th) g6)) = some (n3, s8) →
    CopyH (M.g s8).re n3.laz n2.laz)

/-- **From the run of `q` on**: `q`, `+lazy-bound`, the prologue, `cm_n10`.  Track K44: at any
`b-ned` with `+sound p b-ned` yes (`bned`; the constant is the instance `NeedOrd.none`, `cm_no`);
the two ops are still the constant's (`cmOps n body`). -/
theorem cm_n7 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {snd : Nomm → NeedOrd → Bool} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (n : Noun) (region : List Nat) (x : GenRest) (s4 : M.σ) (hx : M.pre s4 x)
    (mono goalN sup KV n4N subvN : Noun) (ned : Need) (bned : NeedOrd) (nex5 : NextL CSet) (epil : Nat)
    (hs : SoundAt ctx snd p) (hsp : snd p bned = true)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hR : CmRest M R ctx X Y p q n body region ned nex5.laz epil s4) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (A epil) (C nex5.goal.toNoun (C n4N (C (cmOps n body) (C subvN (cmSubj ned.toNoun bned.toNoun KV mono
      (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s4) x ctx)))))) cmN7
      = (cmTail7 M R p q n body ned nex5.laz epil region s4).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  obtain ⟨hq, hp, hcp⟩ := hR
  obtain ⟨x1, hy1, hq1⟩ := hq x mono sup hx hX
  simp only [crSubj, compCore, cgl_next_noun, cr_jmp0] at hq1
  have hD1 := comp_lb_at
  have hD2 := comp_emit_at
  simp only [cmSubj, crSubj, compCore, cr_next_nounL, cmOps, Pole.toNoun, Tag.hcp, Tag.hce]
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
      have he := cf_emit (x := M.out s5 x1) hc g6 (cmProl n body n2.th)
      simp only [cmProl, Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.hcp] at he
      obtain ⟨x2, hy2, ht⟩ := cm_n10 M h7 p q b body k region (M.out s5 x1) (M.up s5 (cfEmitG (cmProl n body n2.th) g6))
        (by rw [M.pre_up]; exact hx1) mono goalN sup KV n1.goal.toNoun (A epil)
        nex5.goal.toNoun n4N (cmOps n body) subvN ned bned n2 g6.bo hs hsp (hp n1 s5 n2 g6 e1 e2)
        (fun n' s' e => hcp n1 s5 n2 g6 n' s' e1 e2 e) hX1
      refine ⟨x2, hYk.trans hy1' hy2, ?_⟩
      simp only [cmSubj, crSubj, compCore, cr_next_nounL, Nomm.toNoun, cmOps, Pole.toNoun, Tag.hcp, Tag.hce,
        M.g_up] at ht
      generalize comp.door = Dr at hq1 hD1 hD2 hlb he ht ⊢
      nock_open cmN7
      simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, hq1, cmTail7, bind, StateT.bind, e1, hD1, lb_arm, hlb, e2,
        hD2, comp_emit_arm, he, cf_emit_g, ht, RunSt.lift_apply, M.g_up, M.out_up, M.up_up]

/-! ## From `+past-if` -/

/-- The model from `+past-if` on. -/
noncomputable def cmFrom (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet))
    (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (n body : Noun) (ned : Need) (region : List Nat) (nex : NextL CSet) :
    M.M (NextL CSet) := do
  let nex ← M.lift (pastIfL snd nex q region)
  let epil ← M.lift (emit (cmEpil n body nex.th))
  cmTail7 M R p q n body ned nex.laz epil region

/-- **From `+past-if` on**: `+past-if`, the epilogue, `cm_n7`. -/
theorem cm_n5 (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {snd : Nomm → NeedOrd → Bool} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (n : Noun) (region : List Nat) (x : GenRest) (s1 : M.σ) (hx : M.pre s1 x)
    (mono goalN sup KV subvN : Noun) (ned : Need) (bned : NeedOrd) (nex4 : NextL CSet)
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p) (hsp : snd p bned = true)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hR : ∀ nex5 g2, pastIfL snd nex4 q region (M.g s1) = some (nex5, g2) →
      CmRest M R ctx X Y p q n body region ned nex5.laz g2.bo (M.up s1 (cfEmitG (cmEpil n body nex5.th) g2)))
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex4.goal.toNoun (C (cmOps n body) (C subvN (cmSubj ned.toNoun bned.toNoun KV mono
      (Nomm.mean p b q body k).toNoun goalN (listNoun A region) sup (M.g s1) x ctx)))) cmN5
      = (cmFrom M R snd p q n body ned region nex4 s1).map fun p =>
          C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hpi := comp_past_if h7 x (M.g s1) nex4 q region hsq
  simp only [cmSubj, crSubj, compCore, cr_next_nounL, cmOps, Pole.toNoun, Tag.hcp, Tag.hce] at hpi ⊢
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
    have he := cf_emit (x := x) hc g2 (cmEpil n body nex5.th)
    simp only [cmEpil, Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.hce] at he
    obtain ⟨x1, hy1, ht⟩ := cm_n7 M h7 p q b body k n region x (M.up s1 (cfEmitG (cmEpil n body nex5.th) g2))
      (by rw [M.pre_up]; exact hx) mono goalN sup KV nex4.goal.toNoun subvN ned bned nex5
      g2.bo hs hsp hYk (hR nex5 g2 e1) hX
    refine ⟨x1, hy1, ?_⟩
    simp only [cmSubj, crSubj, compCore, cr_next_nounL, Nomm.toNoun, cmOps, Pole.toNoun, Tag.hcp, Tag.hce,
      M.g_up] at ht
    generalize comp.door = Dr at hpi hD1 hD2 he ht ⊢
    nock_open cmN5
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pi_arm, hpi, hD2, comp_emit_arm, he, ht, cmFrom, bind,
      StateT.bind, e1, cf_emit_g, RunSt.lift_apply, M.g_up, M.up_up]

/-! ## The branch from its start -/

/-- **The branch `NO` on a constant `n`**: `b-ned` `[%none ~]`,
`+need-ord-alloc-regs` (no register), `+flatten-need`, the ops `[%hcp n
body]`/`[%hce n body]`, `+simple-next`, `cm_n5`. -/
theorem cm_no (M : RunSt) (h7 : slot? 7 ctx = some compK) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {snd : Nomm → NeedOrd → Bool} (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (n : Noun) (goal : CGoalL CSet) (region : List Nat) (x : GenRest) (s : M.σ) (hx : M.pre s x)
    (mono sup : Noun)
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p) (hsp : snd p NeedOrd.none = true)
    {Y : GenRest → GenRest → Prop} (hYk : YOkM M X Y)
    (hR : ∀ nex4 g1 nex5 g2, simpleNextL goal (M.g s) = some (nex4, g1) → pastIfL snd nex4 q region g1 = some (nex5, g2) →
      CmRest M R ctx X Y p q n body region Need.none nex5.laz g2.bo (M.up s (cfEmitG (cmEpil n body nex5.th) g2)))
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (C (A 0) n) (crSubj mono (Nomm.mean p b q body k).toNoun goal.toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx))) cmNo
      = ((M.lift (simpleNextL goal) >>= cmFrom M R snd p q n body Need.none region) s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hsn := comp_simple_next hc x (M.g s) goal mono (Nomm.mean p b q body k).toNoun (listNoun A region) sup
  have hD2 := noar_at
  have hD3 := comp_fn_at
  simp only [bind, StateT.bind, RunSt.lift_apply]
  cases e : simpleNextL (S := CSet) (Map := TreapMap mugF) goal (M.g s) with
  | none =>
    have hnoar := noar_gate ctx x NeedOrd.none (M.g s)
    have hfn := comp_flatten_need hc (genNoun (M.g s) x) Need.none
    refine ⟨x, hYk.refl x, ?_⟩
    rw [e] at hsn
    simp only [Option.map_none] at hsn
    simp only [crSubj, compCore, needOrdAllocRegs, pure, StateT.pure, Option.map_some, NeedOrd.toNoun, Need.toNoun,
      Tag.none, Nomm.toNoun] at hsn hnoar hfn ⊢
    generalize comp.door = Dr at hsn hnoar hD2 hD3 hfn ⊢
    nock_open cmNo
    simp [nock_exec, crSubj, Nomm.toNoun, hsn, cr_bat_sn, hD2, noarHint, h7, hnoar, hD3, comp_fn_arm, hfn,
      NeedOrd.toNoun, Need.toNoun, Tag.none, cmN4]
  | some r =>
    obtain ⟨nex4, g1⟩ := r
    have hnoar := noar_gate ctx x NeedOrd.none (M.g s)
    have hfn := comp_flatten_need hc (genNoun (M.g s) x) Need.none
    rw [e] at hsn
    simp only [Option.map_some] at hsn
    obtain ⟨x1, hy1, hk⟩ := cm_n5 M h7 p q b body k n region x (M.up s g1) (by rw [M.pre_up]; exact hx) mono
      goal.toNoun sup (C (A 0) n)
      (listNoun A (flattenNeed Need.none)) Need.none NeedOrd.none nex4 hsq hs hsp hYk
      (fun nex5 g2 e1 => by
        rw [M.up_up]
        exact hR nex4 g1 nex5 g2 e (by rw [M.g_up] at e1; exact e1)) hX
    refine ⟨x1, hy1, ?_⟩
    simp only [cmSubj, crSubj, compCore, Nomm.toNoun, cmOps, Pole.toNoun, Tag.hcp, Tag.hce, M.g_up] at hsn hk
    simp only [crSubj, compCore, needOrdAllocRegs, pure, StateT.pure, Option.map_some, NeedOrd.toNoun, Need.toNoun,
      Tag.none] at hnoar hfn hk ⊢
    generalize comp.door = Dr at hsn hk hnoar hD2 hD3 hfn ⊢
    nock_open cmNo
    simp [nock_exec, crSubj, Nomm.toNoun, hsn, cr_bat_sn, hD2, noarHint, h7, hnoar, hD3, comp_fn_arm, hfn,
      NeedOrd.toNoun, Need.toNoun, Tag.none, hk, Tag.hcp, Tag.hce, cmN4]

end Compiler
end Formalization

#check @Formalization.Compiler.cm_n10
#check @Formalization.Compiler.cm_n7
#check @Formalization.Compiler.cm_n5
#print axioms Formalization.Compiler.cm_no
#print axioms Formalization.Compiler.cm_n10
