import lemmas.Fin.FinCoBlock
import lemmas.RunS.RunSoftLeaves

/-!
# The adapters of the soft-call track's theorems (track FIN, run five, task 5)

One adapter lemma per law of the soft-call track that `lemmas/Fin` reads, at the states of a compile
(`MemberSteps`), and the tops restated without the hypothesis that the adapter discharges.

* `MemberSteps.runLeaves_of`: THE ADAPTER of `run_leaves` (`RunS/RunSoftLeaves.lean`): the three leaves
  `RunLeaves` at the state behind `+run`, from the state that a compile starts from.
* `fin_of_run`, `fin_of_run_pes`: `fin_of_s1_block`, `fin_of_s1_pes_block` (`Fin/FinCoBlock.lean`) without `L`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The label 0 is no jump target of the state that a compile starts from: it has no block and no soft call. -/
theorem noJmp_gen0 (t : Nat) : NoJmp (GenSf.ofGen (gen0 : Gen TM)) t :=
  ⟨fun o b hb => (by
      rw [show HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).g.blocks o = none from HoonMap.get_empty o] at hb
      cases hb),
    fun o e he => (by
      rw [show HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).soft o = none from HoonMap.get_empty o] at he
      cases he)⟩

/-- **THE ADAPTER of `run_leaves`** (`RunS/RunSoftLeaves.lean`, the soft-call track): the three leaves of
`RunLeaves` at the state behind `+run` of a compile.  The compile starts from `gen0`, where `bo-gen` is 1 and
nothing jumps. -/
theorem MemberSteps.runLeaves_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) : RunLeaves S.s1 S.nex.th.there := by
  obtain ⟨h0, hth, hpl⟩ := run_leaves env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) S.s1 [] S.nex S.run
    stOK_gen0 ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (Nat.succ_pos 0) (noJmp_gen0 0)
  exact ⟨h0, hth, hpl⟩

/-- **(FIN) from the state behind `+run`, the leaves discharged, (COERCE) owed at soft labels only.**  What it
takes beside `Cls`: (LAXFLAT) at the sure part and the entries of the need handed back, (CAPE-NORM) for the cape
of the bell, `CoerceSim` where `then.nex` or an entry is at a soft label, `S1Pre` at s1, and that the checked walk
does not fail. -/
theorem fin_of_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true)
    (hSimS : ¬ (HoonMap.get S.s1.sofp S.nex.th.there = none ∧
        ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none) → CoerceSim b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true) :
    Fin env code b nm str :=
  fin_of_s1_block env snd code b nm hc hen hsr hcl S (S.runLeaves_of hc hen hsr hcl) hl0 hle hcn hSimS h1 hT

/-- **(FIN) at a pessimized shape, from the state behind `+run`, the leaves discharged, (COERCE) owed at soft
labels only.** -/
theorem fin_of_run_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str)
    (hl0 : laxFlat S.nex.laz.sure.ned = true)
    (hle : ∀ e ∈ S.nex.laz.ents, laxFlat e.sure.ned = true)
    (hcn : capeNorm S.cape = true)
    (hSimS : ¬ (HoonMap.get S.s1.sofp S.nex.th.there = none ∧
        ∀ e ∈ S.nex.laz.ents, HoonMap.get S.s1.sofp e.o = none) → CoerceSim b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    Fin env code b nm str :=
  fin_of_s1_pes_block env snd code b nm hc hen hsr hcl S (S.runLeaves_of hc hen hsr hcl) hl0 hle hcn hSimS h1 hT
    hcb hnb

end Formalization.SkaModel.RunSpec
