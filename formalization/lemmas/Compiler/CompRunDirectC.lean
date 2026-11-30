import lemmas.Compiler.CompRunDirectKN
import lemmas.Compiler.CompRunDirect
import lemmas.Compiler.CompSccIn

/-!
# The direct call of the case `%2` of `+run`: the call that emits a block

README Gaps 19.  The parts of `crDCall` (cut in `CompRunDirectKN.lean`),
each against the model `callL` of `Ska/CompCall.lean` with `info = some (b,
~)`, `mono` `|`, no ring and `sof` false:

* `RunAt`: one instance of the run link (fixed `x`, `mono`, `sup`);
  `CompRunAtR` is `RunAt` for every `x` with `NoSoft`, `mono` and `sup`
  (`cra_runAt`).  `CompRunAtM`: the link at `mono` `|` (`A 1`) and the `sup`
  of the model (`unitNoun Nomm.toNoun msup`), for every `x` with `NoSoft`
  and the environment `E x`; `CompRunAtR` gives it (`cram_of_r`).
* `crd_cnf`, `crd_ctail`: the tail of the call (steps `10` to `14`): the run
  of `q` under `+safe-fol-fol` for `[%next *need-lazy then.nex-arg]`,
  `+past`, the run of `p` for `[%next laz.nex-arg then.nex-fol]`, `+copy`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-! ## The statement -/

/-- **One instance of the run link**: the `$` arm of `+run` on the noun of a
nomm and a goal, with the rest `x` of the state, `mono` and `sup` fixed, is
`runLC env msup`. -/
def RunAt (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (x : GenRest) (mono sup : Noun) (n : Nomm)
    (goal : CGoalL CSet) (region : List Nat) (g : Gen (TreapMap mugF)) : Prop :=
  nock (crSubj mono n.toNoun goal.toNoun (listNoun A region) sup (compCore g x ctx)) crDol
    = (runLC env msup n goal region g).map fun p => C p.1.goal.toNoun (genNoun p.2 x)

/-- **The run link at `mono` `|`** (`A 1`, the n-ary versions of
`+compile-scc-in`) with the Hoon's `sup` the noun of the model's `msup`, for
every rest `x` of the state with an empty `soft` that meets `E` (what the
direct call reads of `cache` and of the context: `CallNoun`). -/
def CompRunAtM (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (E : GenRest → Prop) (n : Nomm)
    (goal : CGoalL CSet) (region : List Nat) (g : Gen (TreapMap mugF)) : Prop :=
  ∀ x : GenRest, x.NoSoft → E x → RunAt env msup ctx x (A 1) (unitNoun Nomm.toNoun msup) n goal region g

/-! ## The tail: steps `10` to `14` -/

/-- The subject of step `10`: `nex-arg` on the eight values pushed after
`callee-pure` (`rin`, `b-ned`, `sub-ned`, `sub-v`, `b-sur`, `sof`,
`call-blocks`, `[sub-ned call-block]`). -/
abbrev crdS9 (NA V8 V7 V6 V5 V4 V3 V2 V1 PV S : Noun) : Noun :=
  C NA (C V8 (C V7 (C V6 (C V5 (C V4 (C V3 (C V2 (C V1 (C PV S)))))))))

/-! ## Step `7`: the call blocks, `mono` `|`, no key, no ring, `sof` `|` -/

/-- The subject of step `7`: `sof` (`|`), `b-sur`, `sub-v`, `sub-ned`,
`b-ned`, `rin` (`~`), `callee-pure` on the subject of `$`. -/
abbrev crdS6 (V5 SV SN V2 PV S : Noun) : Noun :=
  C (A 1) (C V5 (C SV (C SN (C V2 (C (A 0) (C PV S))))))

/-- The noun of a direct call with no memo key. -/
abbrev crdN (p q : Nomm) (b : Bell) : Noun := C (A 2) (C p.toNoun (C q.toNoun (C (A 0) (C b.toNoun (A 0)))))

/-- The tail of the noun of a goal. -/
noncomputable def crdGoalT : CGoalL CSet → Noun
  | CGoalL.pick z o => C z.toNoun o.toNoun
  | CGoalL.done => A 0
  | CGoalL.next laz th => C laz.toNoun th.toNoun

/-- The model of step `7` (`callL`): under `%done` one block `[~ ~ %jmp b
sub-v]`; otherwise `+simple-next`, `+kerf` and `[~ [%cal b sub-v pro]~ %hop
~ out]`. -/
noncomputable def crdBlockM (b : Bell) (subV : List Nat) : CGoalL CSet → CM (TreapMap mugF) Nat
  | CGoalL.done => emit ⟨[], [], Termin.jmp b subV⟩
  | g => do
      let nex ← simpleNextL g
      let (out, pro) ← kerf nex
      emit ⟨[], [Pole.cal b subV pro], Termin.hop (jmp0 out)⟩

/-- **Step `7` under `%done`**: the test of `%done` with no key, `mono` `|`,
one `+emit` of `[~ ~ (jump-op ~)]` (`[%jmp b sub-v]`, no ring), the `=?` of
`sof` (`|`, the state kept). -/
theorem crd_blk_done (hc : CompIn ctx) (x : GenRest) (V5 V2 PV : Noun) (subNed : Need) (p q : Nomm) (b : Bell)
    (region : List Nat) (sup : Noun) (g : Gen (TreapMap mugF)) :
    nock (crdS6 V5 (listNoun A (flattenNeed subNed)) subNed.toNoun V2 PV
      (crSubj (A 1) (crdN p q b) (CGoalL.done : CGoalL CSet).toNoun (listNoun A region) sup (compCore g x ctx)))
      crDKc7
      = (crdBlockM b (flattenNeed subNed) CGoalL.done g).map fun p => C (A p.1) (genNoun p.2 x) := by
  have he := cf_emit (x := x) hc g ⟨[], [], Termin.jmp b (flattenNeed subNed)⟩
  simp only [Blob.toNoun, listNoun, Termin.toNoun, Tag.jmp] at he
  have hD := comp_emit_at
  simp only [crdBlockM, cf_emit_g, Option.map_some]
  simp only [crSubj, compCore] at he ⊢
  generalize comp.door = Dr at he hD ⊢
  unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7D crD7Ur0 crD7Uc0 crD7Ur1
  simp [nock_exec, CGoalL.toNoun, hD, comp_emit_arm, he]

theorem crd_blob_cal (b : Bell) (v : List Nat) (d t : Nat) :
    Blob.toNoun ⟨[], [Pole.cal b v d], Termin.hop (jmp0 t)⟩
      = C (A 0) (C (C (C (A 0x6c6163) (C b.toNoun (C (listNoun A v) (A d)))) (A 0)) (C (A 0x706f68) (C (A 0) (A t)))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.cal, Jmp.toNoun, jmp0]

/-- **Step `7` on a `%next` or `%pick` goal**: the test of `%done` fails,
`+simple-next` (`comp_simple_next`), `+kerf` (`comp_kerf_all`), `mono` `|`,
one `+emit` of `[~ [(call-op ~ pro)]~ %hop ~ out]` (`[%cal b sub-v pro]`, no
ring), the `=?` of `sof` (`|`). -/
theorem crd_blk_next (h7 : slot? 7 ctx = some compK) (x : GenRest) (hx : x.NoSoft) (V5 V2 PV : Noun)
    (subNed : Need) (p q : Nomm) (b : Bell) (region : List Nat) (sup : Noun) (goal : CGoalL CSet)
    (hgd : goal ≠ CGoalL.done) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    nock (crdS6 V5 (listNoun A (flattenNeed subNed)) subNed.toNoun V2 PV
      (crSubj (A 1) (crdN p q b) goal.toNoun (listNoun A region) sup (compCore g x ctx))) crDKc7
      = (crdBlockM b (flattenNeed subNed) goal g).map fun p => C (A p.1) (genNoun p.2 x) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  have hmod : crdBlockM b (flattenNeed subNed) goal = (do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      emit ⟨[], [Pole.cal b (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ : CM (TreapMap mugF) Nat) := by
    cases goal with
    | done => exact absurd rfl hgd
    | _ => rfl
  have htd : ∃ k, goal.toNoun = C (A k) (crdGoalT goal) ∧ k ≠ 0x656e6f64 := by
    cases goal with
    | done => exact absurd rfl hgd
    | next laz th => exact ⟨_, rfl, by decide⟩
    | pick z o => exact ⟨_, rfl, by decide⟩
  obtain ⟨k, hk, hkd⟩ := htd
  have hkd' : (0x656e6f64 : Nat) ≠ k := fun h => hkd h.symm
  have hsn := comp_simple_next hc x g goal (A 1) (crdN p q b) (listNoun A region) sup
  rw [hmod, bind_apply]
  simp only [crSubj, compCore] at hsn ⊢
  cases e : simpleNextL (S := CSet) (Map := TreapMap mugF) goal g with
  | none =>
    rw [e] at hsn
    simp only [Option.map_none] at hsn
    rw [hk] at hsn ⊢
    generalize comp.door = Dr at hsn ⊢
    unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0
    simp [nock_exec, crdS6, hsn, cr_bat_sn, hkd, hkd']
  | some r =>
    obtain ⟨nex0, g1⟩ := r
    rw [e] at hsn
    simp only [Option.map_some] at hsn
    obtain ⟨-, -, ⟨⟨lnb, -⟩, d1, -⟩, -⟩ := simpleNextL_res hinv e
    have hkf := comp_kerf_all hc hl hm x g1 nex0 (walk_mdP hx g1.bo (lall_mono (fun _ hs => hs.1) lnb))
    have hD1 := comp_kerf_at
    have hD3 := comp_emit_at
    rw [cr_next_nounL] at hsn
    simp only [compCore] at hkf
    cases ek : kerf nex0 g1 with
    | none =>
      rw [ek] at hkf
      rw [hk] at hsn ⊢
      generalize comp.door = Dr at hsn hkf hD1 hD3 ⊢
      unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1
      simp [nock_exec, crdS6, hsn, cr_bat_sn, hkd, hkd', hD1, comp_kerf_arm, hkf, bind, StateT.bind, ek]
    | some r2 =>
      obtain ⟨⟨out, pro⟩, g2⟩ := r2
      rw [ek] at hkf
      simp only [Option.map_some] at hkf
      have he := cf_emit (x := x) hc g2 ⟨[], [Pole.cal b (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩
      rw [crd_blob_cal] at he
      rw [hk] at hsn ⊢
      generalize comp.door = Dr at hsn hkf hD1 hD3 he ⊢
      unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1 crD7Ne crD7Vr0 crD7Vc0 crD7Vr1
      simp [nock_exec, crdS6, hsn, cr_bat_sn, hkd, hkd', hD1, comp_kerf_arm, hkf, bind, StateT.bind, ek, hD3, comp_emit_arm,
        he, cf_emit_g]

/-! ## Steps `7` to `14` -/

/-- The `next` of the argument: `[%next (lazy-from-need sub-ned) ~ call-block]`. -/
noncomputable def crdArg (subNed : Need) (cb : Nat) : NextL CSet := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩

theorem crd_arg_noun (subNed : Need) (cb : Nat) :
    (crdArg subNed cb).goal.toNoun
      = C (A 0x7478656e) (C (C (C subNed.toNoun (A 0)) (C (A 0) (A 0))) (C (A 0) (A cb))) := by
  simp [crdArg, cr_next_nounL, Lazy.toNoun_ofSure, lazyNoun, Sure.toNoun, HoonSet.toNoun_empty, Jmp.toNoun,
    jmp0, listNoun]

/-! ## Steps `1` to `6`, under the hypotheses on the rest of the compiler -/

/-- The battery of the gate `+callee-need` (door arm `221180`). -/
noncomputable def cneBat : Noun := (slot? 29 ((slot? 221180 comp.door).getD (A 0))).getD (A 0)

theorem cne_at : slot? 221180 comp.door
    = some (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) cneBat) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- The battery of the gate `+callee-sure` (door arm `4060`). -/
noncomputable def csuBat : Noun := (slot? 29 ((slot? 4060 comp.door).getD (A 0))).getD (A 0)

theorem csu_at : slot? 4060 comp.door
    = some (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) csuBat) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- **What the call reads of the rest of the compiler, as nouns** (README
Gaps 19), for the callee `b` with no key, `nb` its need in the model
(`env.need b = some nb`), `sur` what `+callee-sure` returns:
* `cole`: `call.cole.jets.long-ska` (axis `6846` of the context) has no
  entry for `b` (the model's `env.ring b = none`);
* `hot`: `jets-hot` (axis `54`) is there (`biff` builds its `get` gate);
* `need`: `+callee-need` returns `nb` and leaves the state as it is, on
  every state with this rest `x` (it reads `cache`, which `x` holds);
* `sure`: `+callee-sure` (`gut:by` of `sure.cache`) returns `sur`;
* `sof`: the push of `sof` is `|` (the model's `env.sof … = false`), on
  every state, `sub-ned`, `sub-v`, `callee-pure`, goal and region: it reads
  none of them. -/
structure CallNoun (msup : Option Nomm) (ctx : Noun) (p q : Nomm) (b : Bell) (nb : NeedOrd) (sur : Noun)
    (x : GenRest) : Prop where
  cole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0)
  hot : ∃ jh, slot? 54 ctx = some jh
  need : ∀ g : Gen (TreapMap mugF),
    nock (C cneBat (C b.toNoun (compCore g x ctx))) cneBat = some (C nb.toNoun (genNoun g x))
  sure : ∀ g : Gen (TreapMap mugF), nock (C csuBat (C b.toNoun (compCore g x ctx))) csuBat = some sur
  sof : ∀ (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun),
    nock (C sur (C SV (C SN (C nb.toNoun (C (A 0) (C PV (crSubj (A 1) (crdN p q b) goalN regionN
      (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some (A 1)

/-! ## The drop test where it fails, the model, the call -/

/-- Whether the call is dropped (`callL`): a pure callee on a `%next` goal
whose need asks nothing. -/
noncomputable def crdDrop (pu : Bool) : CGoalL CSet → Bool
  | CGoalL.next laz _ => pu && Lazy.noneEquivalentL laz
  | _ => false

/-- **The test of the drop on every goal**: `&(callee-pure ?=(%next -.goal)
(none-equivalent laz.goal))` is `crdDrop`; on `%done` and `%pick` it fails at
`?=(%next -.goal)`, on an impure callee at `callee-pure`. -/
theorem crd_test_all (h7 : slot? 7 ctx = some compK) (N mono region sup : Noun) (pu : Bool) (goal : CGoalL CSet)
    (g : Gen (TreapMap mugF)) (x : GenRest) :
    nock (C (loob pu) (crSubj mono N goal.toNoun region sup (compCore g x ctx))) crDTest
      = some (loob (crdDrop pu goal)) := by
  cases pu with
  | true =>
    cases goal with
    | next laz th => exact crd_test h7 N mono region sup laz th g x
    | done => unfold crDTest; simp [nock_exec, crSubj, CGoalL.toNoun, crdDrop, loob]
    | pick z o => unfold crDTest; simp [nock_exec, crSubj, CGoalL.toNoun, crdDrop, loob]
  | false =>
    unfold crDTest
    cases goal <;> simp [nock_exec, crSubj, CGoalL.toNoun, crdDrop, loob]

end Compiler
end Formalization
