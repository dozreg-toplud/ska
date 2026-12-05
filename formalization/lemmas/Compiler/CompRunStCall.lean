import lemmas.Compiler.CompRunStCons
import lemmas.Compiler.CompRunTCallQ

/-! # The tail of a direct call of `+run` on any run state `M : RunSt` (track K49)

The last four steps of every branch of the direct call (lines 4081 to 4091 of
`desk/lib/nock-compilation.hoon`): the formula `q` under the bunt need unless `+safe-fol-fol`
holds of it, `+past` over `p`, the subject `p` under the need of the callee with the `then` of that
`+past`, `+copy`.  Until this track the soft chain (`crd_from7NTS` .. `comp_run_n2_softTailR`) had
these steps against a run `R` in the plain monad (`crdTailMR R`, `crd_ctailRTQ`), which is right
only where `p` and `q` do not read `soft.gen`: `q` skipped and `p = [%0 1]`.  Here the two runs are
functions on the state of the model, so a part that reads `soft.gen` (any nomm of the class) is a
run like any other.

* `callFqM`, `callTailM`: the model text (at `MS` it is the tail of `callLS`, by `rfl`);
* `linkM_callFq`: the first push (`crDKc10`), the proof of `crd_cnfRTQ`;
* **`linkM_callTail`**: the pill's tail `crDKr10` against `callTailM`, the proof of `crd_ctailRTQ`
  with the state threaded as in `linkM_indTail`;
* track K52: both OVER A FLAG `dr` (`callFqF`, `callTailF`, `callSubj`, `CallDrop`): at `true` they
  are the tail of the DROPPED call (`crDNf`, `crDDrop` on `[& ..]`, the proofs of `crd_nfRT`,
  `crd_dropRT`), which until then was linked against the plain model only;
* `callFqM_res`: what the run of `q` returns.

GENERALIZE, DO NOT COPY: `crd_cnfRTQ` / `crd_ctailRTQ` are these two at `MT` in content; their file
is written by a generator (`tools/gen/tailq.py`) below `CompRunSt*`, so they are not made
instances here (as K47 and K48 said of their T lemmas). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- The run of the formula `q` of a direct call on `M`: skipped under `+safe-fol-fol`. -/
noncomputable def callFqM (M : RunSt) (rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (q : Nomm) (th : Jmp)
    (region : List Nat) : M.M (NextL CSet) :=
  if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, th⟩ else rq (CGoalL.next (Lazy.ofSure Sure.bunt) th) region

/-- **The tail of a direct call on `M`**: `q` (`callFqM`), `+past` over `p`, `p` under the need
`nexA.laz` of the callee, `+copy`. -/
noncomputable def callTailM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (nexA : NextL CSet) (region : List Nat) : M.M (NextL CSet) := do
  let nexFol ← callFqM M rq q nexA.th region
  let nexFol ← M.lift (pastL cd nexFol p region)
  let nexSub ← rp (CGoalL.next nexA.laz nexFol.th) region
  M.lift (copyL nexSub nexFol.laz)

/-! ## The two pill texts of the tail (track K52)

The tail stands at two places of the direct call's Hoon: after the block of a call that is made
(line 4081, the pill's `crDKr10`, on the subject with the nine pushes of the call, `crdS9`) and
after the test of the DROPPED call (line 3966, the pill's `crDDrop`, on the subject with the one
push of the flag `pure`).  The model text is the same (`callTailM`; at the dropped call the need of
the callee is the bunt and the `then` is the goal's).  The flag `dr` chooses the text: `false` the
call that is made, `true` the dropped one. -/

/-- The pill's formula of the first push (the run of `q`). -/
def callFqF : Bool → Noun
  | false => crDKc10
  | true => crDNf

/-- The pill's formula of the tail. -/
def callTailF : Bool → Noun
  | false => crDKr10
  | true => crDDrop

/-- The subject the tail runs on: the nine pushes of a call that is made (the need of the callee
first), or the flag `pure` (`&`) of the dropped call. -/
def callSubj : Bool → Noun → Noun → Noun → Noun → Noun → Noun → Noun → Noun → Noun → Noun → Noun → Noun
  | false, G, V8, V7, V6, V5, V4, V3, V2, V1, PV, S => crdS9 G V8 V7 V6 V5 V4 V3 V2 V1 PV S
  | true, _, _, _, _, _, _, _, _, _, _, S => C (A 0) S

/-- What the dropped call asks of the model's arguments: the need of the callee is the bunt, and
the `then` is read from the goal of `+run` (a `%next`: the test of the drop passed). -/
def CallDrop (dr : Bool) (nexA : NextL CSet) (goalN : Noun) : Prop :=
  dr = true → nexA.laz = Lazy.ofSure Sure.bunt ∧ ∃ laz : Lazy CSet, goalN = (CGoalL.next laz nexA.th).toNoun

theorem callDrop_false (nexA : NextL CSet) (goalN : Noun) : CallDrop false nexA goalN :=
  fun h => Bool.noConfusion h

/-- The first push of the tail on any run state (`crd_cnfRTQ`; at `dr = true` `crd_nfRT`): `q` is
skipped under `+safe-fol-fol` (state and rest kept) or run (`hq`). -/
theorem linkM_callFq (dr : Bool) (M : RunSt) (hout : ∀ s x, M.pre s x → M.out s x = x) (hYk : YOkM M X Y)
    (h7 : slot? 7 ctx = some compK) (rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm) (region : List Nat)
    (x : GenRest) (s1 : M.σ) (hx : M.pre s1 x) (mono I sup goalN : Noun) (nexA : NextL CSet)
    (hdr : CallDrop dr nexA goalN)
    (V8 V7 V6 V5 V4 V3 V2 V1 PV : Noun) (hX : X x mono sup)
    (hq : safeFolFol q = false →
      LinkM M (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure Sure.bunt) nexA.th) region s1) :
    ∃ x1, Y x x1 ∧ nock (callSubj dr nexA.goal.toNoun V8 V7 V6 V5 V4 V3 V2 V1 PV
      (crSubj mono (C (A 2) (C p.toNoun (C q.toNoun I))) goalN (listNoun A region) sup (compCore (M.g s1) x ctx)))
        (callFqF dr)
      = (callFqM M rq q nexA.th region s1).map fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x1)) := by
  have h63 := crd_ctx63 h7
  have hsa : slot? armtab.«s8/safe-fol-fol».cax ana = some safe_fol_fol.arm := safe_fol_fol.arm_at
  have hsf := safe_fol_fol_pill q
  cases hs : safeFolFol q with
  | true =>
    refine ⟨x, hYk.refl x, ?_⟩
    have e : callFqM M rq q nexA.th region s1 = some (⟨Lazy.ofSure Sure.bunt, nexA.th⟩, s1) := by
      simp only [callFqM, hs, if_true]; rfl
    simp only [e, Option.map_some]
    rw [hout s1 x hx]
    cases dr with
    | false =>
      simp only [callFqF, callSubj]
      unfold crDKc10
      simp only [crSubj, compCore]
      generalize comp.door = Dr
      simp [nock_exec, h63, hsa, safe_fol_fol_arm, hsf, hs, loob, pure, StateT.pure, cr_next_nounL, cr_bunt_noun]
    | true =>
      obtain ⟨-, laz, rfl⟩ := hdr rfl
      simp only [callFqF, callSubj]
      rw [cgl_next_noun]
      unfold crDNf
      simp only [crSubj, compCore]
      generalize comp.door = Dr
      simp [nock_exec, h63, hsa, safe_fol_fol_arm, hsf, hs, loob, pure, StateT.pure, cr_next_nounL, cr_bunt_noun]
  | false =>
    obtain ⟨x1, hy, hq1⟩ := hq hs x mono sup hx hX
    refine ⟨x1, hy, ?_⟩
    have e : callFqM M rq q nexA.th region s1 = rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexA.th) region s1 := by
      simp only [callFqM, hs, Bool.false_eq_true, if_false]
    rw [e]
    rw [cgl_next_noun, cr_bunt_noun] at hq1
    cases dr with
    | false =>
      simp only [callFqF, callSubj]
      rw [cr_next_nounL]
      unfold crDKc10
      simp only [crSubj, compCore] at hq1 ⊢
      generalize comp.door = Dr at hq1 ⊢
      simp [nock_exec, h63, hsa, safe_fol_fol_arm, hsf, hs, loob, cr_bat_dol, hq1]
    | true =>
      obtain ⟨-, laz, rfl⟩ := hdr rfl
      simp only [callFqF, callSubj]
      rw [cgl_next_noun]
      unfold crDNf
      simp only [crSubj, compCore] at hq1 ⊢
      generalize comp.door = Dr at hq1 ⊢
      simp [nock_exec, h63, hsa, safe_fol_fol_arm, hsf, hs, loob, cr_bat_dol, hq1]

/-- **The tail of a direct call, on any run state** (the proof of `crd_ctailRTQ`, the state
threaded as in `linkM_indTail`): the pill's tail against the model text `callTailM`.  `q` from
the rest `x` (only when it runs), `+past` at the rest it leaves, `p` from there, `+copy`.
Track K52: OVER THE FLAG `dr`, in place.  At `false` it is the tail of a call that is made (the
pill's `crDKr10` on `crdS9 ..`, the statement as it was); at `true` the tail of the DROPPED call
(`crDDrop` on `[& ..]`, the proof of `crd_dropRT`), where the need of the callee is the bunt and the
`then` is the goal's (`CallDrop`).  The proof is one; it splits where the pill's text is opened. -/
theorem linkM_callTail (dr : Bool) (M : RunSt) (hout : ∀ s x, M.pre s x → M.out s x = x) (hYk : YOkM M X Y)
    (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool)
    (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm) (hpn : PastAt ctx cd p) (region : List Nat)
    (x : GenRest) (s1 : M.σ) (hx : M.pre s1 x) (mono I sup goalN : Noun) (nexA : NextL CSet)
    (hdr : CallDrop dr nexA goalN)
    (V8 V7 V6 V5 V4 V3 V2 V1 PV : Noun) (hX : X x mono sup)
    (hq : safeFolFol q = false →
      LinkM M (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure Sure.bunt) nexA.th) region s1)
    (hp : ∀ nexF s2 nexF' g3, callFqM M rq q nexA.th region s1 = some (nexF, s2) →
      pastL cd nexF p region (M.g s2) = some (nexF', g3) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next nexA.laz nexF'.th) region (M.up s2 g3))
    (hcp : ∀ nexF s2 nexF' g3 nexS s4, callFqM M rq q nexA.th region s1 = some (nexF, s2) →
      pastL cd nexF p region (M.g s2) = some (nexF', g3) →
      rp (CGoalL.next nexA.laz nexF'.th) region (M.up s2 g3) = some (nexS, s4) →
      CopyH (M.g s4).re nexS.laz nexF'.laz) :
    ∃ x', Y x x' ∧ nock (callSubj dr nexA.goal.toNoun V8 V7 V6 V5 V4 V3 V2 V1 PV
      (crSubj mono (C (A 2) (C p.toNoun (C q.toNoun I))) goalN (listNoun A region) sup (compCore (M.g s1) x ctx)))
        (callTailF dr)
      = (callTailM M cd rp rq p q nexA region s1).map
          fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  obtain ⟨x1, hy1, hnf⟩ := linkM_callFq dr M hout hYk h7 rq p q region x s1 hx mono I sup goalN nexA hdr V8 V7 V6 V5 V4
    V3 V2 V1 PV hX hq
  have hD1 := cr_past_at
  have hD2 := comp_cp_at
  have hbu : dr = true → nexA.laz.toNoun = C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)) := fun h => by
    rw [(hdr h).1, cr_bunt_noun]
  cases eq : callFqM M rq q nexA.th region s1 with
  | none =>
    rw [eq] at hnf
    refine ⟨x1, hy1, ?_⟩
    cases dr <;> simp only [callFqF, callTailF, callSubj, crSubj, compCore, crdS9, cr_next_nounL] at hnf ⊢ <;>
      generalize comp.door = Dr at hnf hD1 hD2 ⊢
    · unfold crDKr10
      simp [nock_exec, hnf, callTailM, bind, StateT.bind, eq]
    · unfold crDDrop
      simp [nock_exec, hnf, callTailM, bind, StateT.bind, eq]
  | some r =>
    obtain ⟨nexF, s2⟩ := r
    rw [eq] at hnf
    simp only [Option.map_some, cr_next_nounL] at hnf
    obtain ⟨hx2, hX2, hY2⟩ := hYk.step s2 hx hX hy1
    have hpa := hpn (M.out s2 x1) (M.g s2) nexF region
    simp only [cr_next_nounL, compCore] at hpa
    cases e3 : pastL (S := CSet) (Map := TreapMap mugF) cd nexF p region (M.g s2) with
    | none =>
      rw [e3] at hpa
      refine ⟨x1, hy1, ?_⟩
      cases dr <;> simp only [callFqF, callTailF, callSubj, crSubj, compCore, crdS9, cr_next_nounL] at hnf ⊢ <;>
        generalize comp.door = Dr at hnf hD1 hD2 hpa ⊢
      · unfold crDKr10 crDKr11 crDKc11
        simp [nock_exec, crSubj, Nomm.toNoun, hnf, callTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
          cr_past_arm, hpa, eq, e3]
      · unfold crDDrop crDD1 crDD2 crDD3
        simp [nock_exec, crSubj, Nomm.toNoun, hnf, callTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
          cr_past_arm, hpa, eq, e3]
    | some r3 =>
      obtain ⟨nexF', g3⟩ := r3
      rw [e3] at hpa
      simp only [Option.map_some, cr_next_nounL] at hpa
      obtain ⟨x2, hy2, hp1⟩ := hp nexF s2 nexF' g3 eq e3 (M.out s2 x1) mono sup (by rw [M.pre_up]; exact hx2) hX2
      rw [cgl_next_noun] at hp1
      simp only [crSubj, compCore, M.g_up] at hp1
      refine ⟨x2, hYk.trans hY2 hy2, ?_⟩
      cases eq2 : rp (CGoalL.next nexA.laz nexF'.th) region (M.up s2 g3) with
      | none =>
        rw [eq2] at hp1
        cases dr with
        | false =>
          simp only [callFqF, callTailF, callSubj, crSubj, compCore, crdS9, cr_next_nounL] at hnf ⊢
          generalize comp.door = Dr at hnf hD1 hD2 hpa hp1 ⊢
          unfold crDKr10 crDKr11 crDKc11 crDKr12 crDKc12
          simp [nock_exec, crSubj, Nomm.toNoun, hnf, callTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
            cr_past_arm, hpa, cr_bat_dol, hp1, eq, e3, eq2]
        | true =>
          rw [hbu rfl] at hp1
          simp only [callFqF, callTailF, callSubj, crSubj, compCore, crdS9, cr_next_nounL] at hnf ⊢
          generalize comp.door = Dr at hnf hD1 hD2 hpa hp1 ⊢
          unfold crDDrop crDD1 crDD2 crDD3
          simp [nock_exec, crSubj, Nomm.toNoun, hnf, callTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
            cr_past_arm, hpa, cr_bat_dol, hp1, eq, e3, eq2]
      | some r' =>
        obtain ⟨nexS, s4⟩ := r'
        rw [eq2] at hp1
        simp only [Option.map_some, cr_next_nounL] at hp1
        have hcpy := comp_copy_all h7 (M.out s4 x2) (M.g s4) nexS nexF'.laz (hcp nexF s2 nexF' g3 nexS s4 eq e3 eq2)
        simp only [compCore, cr_next_nounL] at hcpy
        cases e5 : copyL (S := CSet) (Map := TreapMap mugF) nexS nexF'.laz (M.g s4) <;>
          rw [e5] at hcpy <;>
          cases dr with
          | false =>
            simp only [callFqF, callTailF, callSubj, crSubj, compCore, crdS9, cr_next_nounL] at hnf ⊢
            generalize comp.door = Dr at hnf hD1 hD2 hpa hp1 hcpy ⊢
            unfold crDKr10 crDKr11 crDKc11 crDKr12 crDKc12 crDKr13 crDKc13 crDKr14
            simp [nock_exec, crSubj, Nomm.toNoun, hnf, callTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
              cr_past_arm, hpa, cr_bat_dol, hp1, eq, e3, eq2, hD2, cr_cp_arm, hcpy, e5, cr_next_nounL, M.g_up,
              M.out_up, Function.comp_def]
          | true =>
            rw [hbu rfl] at hp1
            simp only [callFqF, callTailF, callSubj, crSubj, compCore, crdS9, cr_next_nounL] at hnf ⊢
            generalize comp.door = Dr at hnf hD1 hD2 hpa hp1 hcpy ⊢
            unfold crDDrop crDD1 crDD2 crDD3
            simp [nock_exec, crSubj, Nomm.toNoun, hnf, callTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
              cr_past_arm, hpa, cr_bat_dol, hp1, eq, e3, eq2, hD2, cr_cp_arm, hcpy, e5, cr_next_nounL, M.g_up,
              M.out_up, Function.comp_def]

/-- **What the run of `q` returns** (`GRes`): its goal as it is under `+safe-fol-fol`, the result
of the run otherwise. -/
theorem callFqM_res {M : RunSt} {rq : CGoalL CSet → List Nat → M.M (NextL CSet)} {q : Nomm} {th : Jmp}
    {region : List Nat} {s s' : M.σ} {nexF : NextL CSet}
    (hres : safeFolFol q = false → ∀ goal s nex s', GInv (M.g s) goal → rq goal region s = some (nex, s') →
      GRes (M.g s) goal (M.g s') nex)
    (iq : GInv (M.g s) (CGoalL.next (Lazy.ofSure Sure.bunt) th))
    (e : callFqM M rq q th region s = some (nexF, s')) :
    GRes (M.g s) (CGoalL.next (Lazy.ofSure Sure.bunt) th) (M.g s') nexF := by
  cases hs : safeFolFol q with
  | true =>
    simp only [callFqM, hs, if_true] at e
    have e' : some ((⟨Lazy.ofSure Sure.bunt, th⟩ : NextL CSet), s) = some (nexF, s') := e
    cases e'
    refine ⟨Nat.le_refl _, Nat.le_refl _, iq, fun r hr => ?_⟩
    have hr' : r ∈ lregs (Lazy.ofSure (Sure.bunt : Sure CSet)) := hr
    rw [lregs_bunt] at hr'
    cases hr'
  | false =>
    simp only [callFqM, hs, Bool.false_eq_true, if_false] at e
    exact hres hs _ _ _ _ iq e

end Compiler
end Formalization

#check @Formalization.Compiler.callFqM
#check @Formalization.Compiler.callTailM
#check @Formalization.Compiler.callFqF
#check @Formalization.Compiler.callTailF
#check @Formalization.Compiler.callSubj
#check @Formalization.Compiler.CallDrop
#check @Formalization.Compiler.callDrop_false
#check @Formalization.Compiler.linkM_callFq
#check @Formalization.Compiler.linkM_callTail
#check @Formalization.Compiler.callFqM_res
#print axioms Formalization.Compiler.linkM_callTail
