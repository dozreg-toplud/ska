import lemmas.Link.State.FastCrash

/-!
# The roll of a `%fast` poke where it RETURNS (track FAST, run one, 2026-12-24)

`lemmas/Link/State/FastCrash.lean` (track RT) assembles the roll of `+register-template` over `p.ovo` on the side
where the model's roll is `none` (`FastC.fold_fails`).  Here is the other side, in the form track GATE asked for
(`S/gate/CALLEE-TEXTS.md`, G8):

* **`fold_some`**, **`fold_some0`**: where `Total.fastRoll` returns registrations, the fold of the step gate's own
  Nock (`FastC.stepN`: the gate of `+register-template` slammed on `[pax tem ~ reg]`, context the pill's `ana`)
  over the list returns their noun.  No side condition: the step link `FastC.stepN_some` has none.
* **`fsBunt_some`**: the bunt of the sample of the step gate (`[[pax=path tem=sock] =_reg]`, Hoon 10039) returns
  `[[~ [| ~]] reg]`: the molds `path` (arm 0x2fbe of layer two) and `sock` (arm 11 of the core `FastM.k11`) on their
  own bunts.
* `rgn_roll`: the registrations that the roll returns have `Total.RGN` (the side condition of the links of
  `+ska-cole-restore`, `+dif-ju`, `+uni-ju`), from the invariant of the state.

All in plain `nock`, at nouns of the pill.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Fast

open Nock Pill Hoon SkaModel Formalization.SkaModel.Total Formalization.Compiler
open Formalization.Compiler.FastC Formalization.Compiler.FastM
open Formalization.SkaModel.Frame Formalization.SkaModel.Top

/-! ## The fold -/

/-- **Where the model's roll returns, the fold of the step gate's Nock returns the noun of its registrations.** -/
theorem fold_some : ∀ (l : List Noun) (reg reg' : Regs), fastRoll (listN l) reg = some reg' →
    l.foldlM (fun acc x => stepN x acc) reg.toNoun = some reg'.toNoun
  | [], reg, reg', h => by
    have h' : fastRoll (A 0) reg = some reg' := h
    simp only [fastRoll, if_true, Option.some.injEq] at h'
    subst h'
    rfl
  | Noun.atom a :: l, reg, reg', h => by
    have h' : fastRoll (C (A a) (listN l)) reg = some reg' := h
    simp [fastRoll] at h'
  | Noun.cell pax tem :: l, reg, reg', h => by
    have h' : fastRoll (C (C pax tem) (listN l)) reg = some reg' := h
    simp only [fastRoll] at h'
    split at h'
    · cases hk : sockOfNoun? tem with
      | none => rw [hk] at h'; cases h'
      | some k =>
        rw [hk] at h'
        simp only [Option.bind_some] at h'
        cases hr : registerTemplateN pax k (A 0) reg with
        | none => rw [hr] at h'; cases h'
        | some r1 =>
          rw [hr] at h'
          simp only [Option.bind_some] at h'
          rw [List.foldlM_cons, stepN_some hk hr]
          exact fold_some l r1 reg' h'
    · cases h'

/-- The noun of the registrations that the roll starts from is what the Nock of the branch builds. -/
theorem fastReg0_toNoun (st : SX) (rs : Bool) :
    (fastReg0 st rs).toNoun = reg0N rs st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms := by
  unfold fastReg0 reg0N
  cases rs <;> rfl

/-- **The returning roll of a `%fast` poke** (GATE's G8): from the registrations that the Nock of the branch
builds, the fold of the step gate's Nock returns the noun of the model's registrations. -/
theorem fold_some0 (st : SX) (rs : Bool) (l : List Noun) (reg' : Regs)
    (h : fastRoll (listN l) (fastReg0 st rs) = some reg') :
    l.foldlM (fun acc x => stepN x acc)
      (reg0N rs st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms) = some reg'.toNoun := by
  rw [← fastReg0_toNoun]
  exact fold_some l _ reg' h

/-- A list on which the roll returns is the noun of a list. -/
theorem roll_list {p : Noun} {reg reg' : Regs} (h : fastRoll p reg = some reg') : ∃ l, p = listN l :=
  fastShape_list p (fastRoll_shape p reg reg' h)

/-- **The registrations that the roll returns have `RGN`**, from the invariant of the state. -/
theorem rgn_roll {st : SX} (hI : InvP st) (rs : Bool) {p : Noun} {reg' : Regs}
    (h : fastRoll p (fastReg0 st rs) = some reg') : RGN reg' :=
  fastRoll_keep p _ reg' (rgn_fastReg0 hI rs) h

/-! ## The bunt of the sample of the step gate -/

/-- The arm `path` of layer two. -/
noncomputable def pathArm : Noun := (slot? 0x2fbe layer2).getD (A 0)
/-- The battery of the mold `path`. -/
noncomputable def pathBat : Noun := (slot? 29 pathArm).getD (A 0)

theorem layer2_pathArm : slot? 0x2fbe layer2 = some pathArm := by kernel_rfl
theorem pathArm_eq : pathArm = gateArmS (A 0) pathBat := by kernel_rfl
theorem pathBat_eq : pathBat = C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407)
    (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 0xbefd)
    (C (A 0) (A 1))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14)))
    (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))) := by kernel_rfl

theorem layer2_k16 : slot? 3 layer2 = some k16 := by kernel_rfl
theorem layer2_knot : slot? 0xbefd layer2 = some (gateArmS (A 0) knotBat) := by kernel_rfl
theorem fsBunt_eq : fsBunt = C (C (C (A 7) (C (C (A 9) (C (A 0x2fbe) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2)
    (C (A 0) (A 1)))))) (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))
    (C (A 0) (A 2)) := by kernel_rfl

/-- The core of the molds `sock` and `cape` is axis 15 of the compiler's core `ana`. -/
theorem ana_k11 : slot? 15 ana = some k11 := by kernel_rfl

/-- **The mold `path` on its bunt `~`** returns `~`. -/
theorem pathBat_nil : nock (C pathBat (C (A 0) layer2)) pathBat = some (A 0) := by
  have hl := listM_run (c16 := k16) (ibat := knotBat) (isam := A 0) (ictx := layer2) k16_list
    (knotM_run layer2) (A 0)
  conv => lhs; arg 2; rw [pathBat_eq]
  simp [nock_exec, layer2_k16, k16_list, listArm_run, lbBat_run, layer2_knot, gateArmS_run, hl, listMap]

/-- **The mold `sock` on its bunt `[| ~]`** returns it. -/
theorem sockBat_bunt : nock (C sockBat (C (C (A 1) (A 0)) k11)) sockBat = some (C (A 1) (A 0)) := by
  rw [sockM_run k11_cape]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The bunt of the sample of the step gate returns** `[[~ [| ~]] reg]`, `reg` the head of the subject
(GATE's G8, second half). -/
theorem fsBunt_some (S2 reg : Noun) (hL : slot? 0x3ffffff S2 = some layer2) (hS : slot? 0x1ffff S2 = some k11)
    (h2 : slot? 2 S2 = some reg) : nock S2 fsBunt = some (C (C (A 0) (C (A 1) (A 0))) reg) := by
  rw [fsBunt_eq]
  simp [nock_exec, hL, hS, h2, layer2_pathArm, pathArm_eq, k11_sock, gateArmS_run, pathBat_nil, sockBat_bunt]

end Fast
end Link
end Formalization

#print axioms Formalization.Link.Fast.fold_some
#print axioms Formalization.Link.Fast.fold_some0
#print axioms Formalization.Link.Fast.rgn_roll
#print axioms Formalization.Link.Fast.fsBunt_some
