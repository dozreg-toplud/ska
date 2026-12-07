import lemmas.Ska.OptDownPar
import lemmas.Ska.RawStRun

/-!
# `DPV`: `DownPar` with virtual parameters (track C2)

`Opt.DownPar bl`: no argument register of a jump is a parameter of a block reachable from the jump's
target.  The run of `runLCS2` grows the code backwards and later puts definitions BELOW old jumps
(`+insert-hop`'s join takes the registers of the sure need of the lazy entry it is spliced into,
`+soft-done`'s merges the req needs of a soft call).  `DownParV bl V` names them: the registers `V z`
are parameters of the label `z` too ("virtual parameters": the definitions to come).  Executed in
`checks/Ska/DownParV.lean` / `DownParRunCheck.lean` (with the ops' destinations as well).

* `DownParV`, `SafeV`; `downPar_of_downParV` and `downParV_nil_iff`: `Opt.DownPar` is the instance at
  `V = fun _ => []`.
* `DownParV.up`: a virtual parameter may move to a label above (a label reached by a jump reaches
  the old one), or be dropped; labels no jump reaches do not count.
* `rfrom_sameAt`, **`downParV_grow`**: a step that keeps the parameters and the end of every old block
  and of every old jump target (`Raw.SameAt`) keeps `DownParV` when its new blocks' jumps are safe;
  `downParV_quiet`: a `Quiet` step (no new label).
* `safeV_nil`, `safeV_fresh`: a jump that passes nothing, or registers no parameter below reaches.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- No argument of `J` is a parameter or a virtual parameter (`V`) of a label reachable from its
target. -/
def SafeV (bl : Map Blob) (V : Nat → List Nat) (J : Jmp) : Prop :=
  ∀ r, some r ∈ J.args → ∀ z, RFrom bl J.there z → r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par

/-- **`DPV`: no jump passes a parameter or a virtual parameter of a label below its target.** -/
def DownParV (bl : Map Blob) (V : Nat → List Nat) : Prop :=
  ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → SafeV bl V j

theorem downPar_of_downParV {bl : Map Blob} {V : Nat → List Nat} (h : DownParV bl V) : DownPar bl :=
  fun y b j hb hj r hr z bz hz hbz => (h y b j hb hj r hr z hz).2 bz hbz

/-- **`DownPar` is `DownParV` at no virtual parameter.** -/
theorem downParV_nil_iff {bl : Map Blob} : DownParV bl (fun _ => []) ↔ DownPar bl :=
  ⟨downPar_of_downParV, fun h y b j hb hj r hr z hz =>
    ⟨List.not_mem_nil, fun bz hbz => h y b j hb hj r hr z bz hz hbz⟩⟩

/-- A label below the target of some jump. -/
def Reached (bl : Map Blob) (z : Nat) : Prop :=
  ∃ y b j, HoonMap.get bl y = some b ∧ j ∈ getJmps b.fin ∧ RFrom bl j.there z

/-- **Virtual parameters move up**: at a label some jump reaches, each register of `V'` is in `V`
at a label below it. -/
theorem DownParV.up {bl : Map Blob} {V V' : Nat → List Nat} (h : DownParV bl V)
    (hv : ∀ z r, Reached bl z → r ∈ V' z → ∃ z', RFrom bl z z' ∧ r ∈ V z') : DownParV bl V' := by
  intro y b j hb hj r hr z hz
  refine ⟨fun hm => ?_, (h y b j hb hj r hr z hz).2⟩
  obtain ⟨z', hz', hm'⟩ := hv z r ⟨y, b, j, hb, hj, hz⟩ hm
  exact (h y b j hb hj r hr z' (hz.trans hz')).1 hm'

theorem DownParV.mono {bl : Map Blob} {V V' : Nat → List Nat} (h : DownParV bl V)
    (hv : ∀ z r, r ∈ V' z → r ∈ V z) : DownParV bl V' :=
  h.up fun z r _ hm => ⟨z, RFrom.refl _, hv z r hm⟩

/-- A path from a label that kept its block (or its lack of one), through blocks that keep their
ends, is a path of the old blocks, and ends at such a label. -/
theorem rfrom_sameAt {bl bl' : Map Blob}
    (hn : ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → SameAt j.there bl bl') :
    ∀ x z, RFrom bl' x z → SameAt x bl bl' → RFrom bl x z ∧ SameAt z bl bl' := by
  intro x z h
  induction h with
  | refl x => exact fun hs => ⟨RFrom.refl _, hs⟩
  | @step x z b' j hb' hj _ ih =>
    intro hs
    cases hbx : HoonMap.get bl x with
    | none => rw [hs.2 hbx] at hb'; cases hb'
    | some b =>
      obtain ⟨b'', hb'', -, hf⟩ := hs.1 b hbx
      rw [hb'] at hb''; cases hb''
      rw [hf] at hj
      obtain ⟨r1, r2⟩ := ih (hn x b j hbx hj)
      exact ⟨RFrom.step hbx hj r1, r2⟩

/-- **A step that keeps every old block and every old jump target keeps `DPV`**, when the jumps of
its new blocks are safe and the virtual parameters at the kept labels do not grow. -/
theorem downParV_grow {bl bl' : Map Blob} {V V' : Nat → List Nat} (hd : DownParV bl V)
    (hk : ∀ x b, HoonMap.get bl x = some b → SameAt x bl bl')
    (hn : ∀ y b j, HoonMap.get bl y = some b → j ∈ getJmps b.fin → SameAt j.there bl bl')
    (hv : ∀ z, SameAt z bl bl' → ∀ r ∈ V' z, r ∈ V z)
    (hnew : ∀ y b' j, HoonMap.get bl' y = some b' → HoonMap.get bl y = Option.none → j ∈ getJmps b'.fin →
      SafeV bl' V' j) :
    DownParV bl' V' := by
  intro y b' j hb' hj
  cases hby : HoonMap.get bl y with
  | none => exact hnew y b' j hb' hby hj
  | some b =>
    obtain ⟨b'', hb'', -, hf⟩ := (hk y b hby).1 b hby
    rw [hb'] at hb''; cases hb''
    rw [hf] at hj
    intro r hr z hz
    obtain ⟨hz0, hsz⟩ := rfrom_sameAt hn _ _ hz (hn y b j hby hj)
    obtain ⟨h1, h2⟩ := hd y b j hby hj r hr z hz0
    refine ⟨fun hm => h1 (hv z hsz r hm), fun bz hbz => ?_⟩
    cases hbz0 : HoonMap.get bl z with
    | none => rw [hsz.2 hbz0] at hbz; cases hbz
    | some bz0 =>
      obtain ⟨bz1, hbz1, hp1, -⟩ := hsz.1 bz0 hbz0
      rw [hbz] at hbz1; cases hbz1
      rw [hp1]; exact h2 bz0 hbz0

/-- A jump that passes no register is safe. -/
theorem safeV_nil {bl : Map Blob} {V : Nat → List Nat} {J : Jmp} (h : ∀ r, some r ∉ J.args) : SafeV bl V J :=
  fun r hr => absurd hr (h r)

/-- A jump whose registers are at least `R` is safe where every parameter and virtual parameter below
its target is below `R`. -/
theorem safeV_fresh {bl : Map Blob} {V : Nat → List Nat} {J : Jmp} {R : Nat} (hR : ∀ r, some r ∈ J.args → R ≤ r)
    (hlt : ∀ z, RFrom bl J.there z → (∀ p ∈ V z, p < R) ∧ ∀ bz, HoonMap.get bl z = some bz → ∀ p ∈ bz.par, p < R) :
    SafeV bl V J := fun r hr z hz =>
  ⟨fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hR r hr) ((hlt z hz).1 r hm)),
    fun bz hbz hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hR r hr) ((hlt z hz).2 bz hbz r hm))⟩

/-- Every label of a block is below `bo`. -/
def LabLt (g : Comp.Gen Map) : Prop := ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo

/-- **A `Quiet` step keeps every label**: its block's parameters and end, or its lack of a block. -/
theorem sameAt_of_quiet {g g' : Comp.Gen Map} (hq : Quiet g g') (hl : LabLt g) (x : Nat) :
    SameAt x g.blocks g'.blocks :=
  ⟨fun b hb => hq.1.keep x b (hl x b hb) hb, fun hn => by
    cases h' : HoonMap.get g'.blocks x with
    | none => rfl
    | some b' =>
      rcases hq.1.new x b' h' with ⟨b, hb, -⟩ | ⟨l, u, -⟩
      · rw [hn] at hb; cases hb
      · rw [hq.2] at u; omega⟩

/-- **A `Quiet` step keeps `DPV`** when the virtual parameters do not grow. -/
theorem downParV_quiet {g g' : Comp.Gen Map} {V V' : Nat → List Nat} (hd : DownParV g.blocks V)
    (hq : Quiet g g') (hl : LabLt g) (hv : ∀ z, ∀ r ∈ V' z, r ∈ V z) : DownParV g'.blocks V' :=
  downParV_grow hd (fun x _ _ => sameAt_of_quiet hq hl x) (fun y _ j _ _ => sameAt_of_quiet hq hl j.there)
    (fun z _ => hv z) fun y b' j hb' hn _ => by rw [(sameAt_of_quiet hq hl y).2 hn] at hb'; cases hb'

#check @downPar_of_downParV
#check @downParV_nil_iff
#check @DownParV.up
#check @downParV_grow
#check @safeV_fresh
#check @downParV_quiet

end Raw
end SkaModel
end Formalization
