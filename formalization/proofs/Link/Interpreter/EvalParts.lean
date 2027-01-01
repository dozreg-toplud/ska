import proofs.Link.Hoon.Lists
import proofs.Link.Hoon.Layer2
import proofs.generated.Pill.Cuts
import proofs.generated.Pill.Arm.Snag
import proofs.Model.Ska.Types

/-!
# The products in parts: `+eval-parts`, `+eval-box`, `+snag`

    ++  eval-box
      |=  [sap=rets v=(list *)]
      ^-  *
      =<  -
      |-  ^-  [* (list *)]
      ?~  sap
        ?>  ?=(^ v)
        [i.v t.v]
      =^  h  v  $(sap p.sap)
      =^  t  v  $(sap q.sap)
      [[h t] v]

    ++  eval-parts
      |=  [sap=rets w=*]
      ^-  (list *)
      ?~  sap  ~[w]
      ?>  ?=(^ w)
      (weld $(sap p.sap, w -.w) $(sap q.sap, w +.w))

`+eval-blob` calls them on the library core of the compiler, the core at axis `15` of the core of `+poke`
(`lib4`): the gate of `+eval-parts` is `Rets.parts`, the gate of `+eval-box` is `Rets.box`
(`proofs/Model/Ska/Types.lean`).  The nouns `evalPartsBat`, `evalPartsArm`, `evalBoxTrap`, `evalBoxBat`,
`evalBoxArm` are cuts of `proofs/generated/Pill/Cuts.lean`.  `+snag` of layer 2 is `l[n]?`.
-/

namespace Formalization
namespace Hoon

open Nock Pill

@[nock_exec] theorem snag_arm (c : Noun) :
    nock c snag.arm = some (C snag.battery (C (C (A 0) (A 0)) c)) := by
  nock_open snag.arm; simp only [nock_exec]

theorem snag_loop (bat t : Noun) (ht : DecIn t) : ∀ (l : List Noun) (n : Nat),
    nock (C snag.loop (C snag.battery (C (C (A n) (listN l)) (C bat t)))) snag.loop = l[n]? := by
  intro l
  induction l with
  | nil =>
    intro n
    nock_open snag.loop
    simp [nock_exec]
  | cons y ys ih =>
    intro n
    cases n with
    | zero =>
      nock_open snag.loop
      simp [nock_exec]
    | succ n =>
      nock_open snag.loop
      simp [nock_exec, ht, dec_gate t (n + 1) (by omega), ih n]

/-- Slamming the `+snag` gate on an index `n` and a list: the element, a crash past the end. -/
theorem snag_gate (c : Noun) (hc : Below DecIn c) (n : Nat) (l : List Noun) :
    nock (C snag.battery (C (C (A n) (listN l)) c)) snag.battery = l[n]? := by
  obtain ⟨bat, t, rfl, ht⟩ := hc.elim
  nock_open snag.battery
  simp only [nock_exec, snag_loop bat t ht l n]

end Hoon

namespace Compiler

open Nock Pill SkaModel Hoon

/-- The library core of the pill's compiler: the core at axis `15` of the core of `+poke`, where `+eval-blob`
pulls `+eval-parts` and `+eval-box`. -/
def lib4 : Noun := (slot? 15 cor).getD (A 0)

theorem cor_lib4 : slot? 15 cor = some lib4 := by kernel_rfl

/-- Layer 2 of `hoon.hoon` under the library core, where `+eval-parts` pulls `+weld`. -/
theorem lib4_layer2 : slot? 262143 lib4 = some layer2 := by kernel_rfl

theorem lib4_evalParts : slot? armtab.«s4/eval-parts».cax lib4 = some evalPartsArm := by kernel_rfl

theorem lib4_evalBox : slot? armtab.«s4/eval-box».cax lib4 = some evalBoxArm := by kernel_rfl

@[nock_exec] theorem eval_parts_arm (c : Noun) :
    nock c evalPartsArm = some (C evalPartsBat (C (C (A 0) (A 0)) c)) := by
  nock_open evalPartsArm; simp only [nock_exec]

@[nock_exec] theorem eval_box_arm (c : Noun) :
    nock c evalBoxArm = some (C evalBoxBat (C (C (A 0) (A 0)) c)) := by
  nock_open evalBoxArm; simp only [nock_exec]

/-- **The gate of `+eval-parts` is `Rets.parts`**, in a context that has layer 2 where the pill's library core
has it: the parts in the order of the registers, a crash on an atom where the shape has a pair. -/
theorem eval_parts_gate (ctx : Noun) (hl2 : slot? 262143 ctx = some layer2) : ∀ (sap : Rets) (w : Noun),
    nock (C evalPartsBat (C (C sap.toNoun w) ctx)) evalPartsBat = (sap.parts w).map listN
  | Rets.one, w => by
    nock_open evalPartsBat
    simp [nock_exec, Rets.toNoun, Rets.parts, listN]
  | Rets.pair p q, Noun.atom a => by
    nock_open evalPartsBat
    simp [nock_exec, Rets.toNoun, Rets.parts, Tag.formC]
  | Rets.pair p q, Noun.cell h t => by
    have e1 := eval_parts_gate ctx hl2 p h
    have e2 := eval_parts_gate ctx hl2 q t
    nock_open evalPartsBat
    rcases h1 : p.parts h with _ | a
    · rw [h1] at e1
      simp [nock_exec, Rets.toNoun, Rets.parts, Tag.formC, hl2, weld.arm_at, weld_arm, e1, h1]
    rcases h2 : q.parts t with _ | b
    · rw [h1] at e1; rw [h2] at e2
      simp [nock_exec, Rets.toNoun, Rets.parts, Tag.formC, hl2, weld.arm_at, weld_arm, e1, e2, h1, h2]
    rw [h1] at e1; rw [h2] at e2
    simp only [Option.map_some] at e1 e2
    simp [nock_exec, Rets.toNoun, Rets.parts, Tag.formC, hl2, weld.arm_at, weld_arm, weld_gate_list, e1, e2,
      h1, h2]

/-- The trap of `+eval-box` is `Rets.boxGo`: the noun of the shape and the values left, a crash on a list that
is too short.  `B` is the battery of the gate around it, `c` the gate's context. -/
theorem eval_box_trap (B c : Noun) : ∀ (sap : Rets) (v : List Noun),
    nock (C evalBoxTrap (C B (C (C sap.toNoun (listN v)) c))) evalBoxTrap
      = (sap.boxGo v).map fun r => C r.1 (listN r.2)
  | Rets.one, [] => by
    nock_open evalBoxTrap
    simp [nock_exec, Rets.toNoun, Rets.boxGo, listN]
  | Rets.one, x :: xs => by
    nock_open evalBoxTrap
    simp [nock_exec, Rets.toNoun, Rets.boxGo, listN]
  | Rets.pair p q, v => by
    have e1 := eval_box_trap B c p v
    rcases h1 : p.boxGo v with _ | ⟨h, v1⟩
    · rw [h1] at e1
      nock_open evalBoxTrap
      simp [nock_exec, Rets.toNoun, Rets.boxGo, Tag.formC, e1, h1]
    have e2 := eval_box_trap B c q v1
    rw [h1] at e1
    simp only [Option.map_some] at e1
    rcases h2 : q.boxGo v1 with _ | ⟨t, v2⟩
    · rw [h2] at e2
      nock_open evalBoxTrap
      simp [nock_exec, Rets.toNoun, Rets.boxGo, Tag.formC, e1, e2, h1, h2]
    rw [h2] at e2
    simp only [Option.map_some] at e2
    nock_open evalBoxTrap
    simp [nock_exec, Rets.toNoun, Rets.boxGo, Tag.formC, e1, e2, h1, h2]

/-- **The gate of `+eval-box` is `Rets.box`**: the parts consed by the shape. -/
theorem eval_box_gate (c : Noun) (sap : Rets) (v : List Noun) :
    nock (C evalBoxBat (C (C sap.toNoun (listN v)) c)) evalBoxBat = sap.box v := by
  have e := eval_box_trap evalBoxBat c sap v
  nock_open evalBoxBat
  rcases h : sap.boxGo v with _ | ⟨w, v'⟩
  · rw [h] at e
    simp [nock_exec, Rets.box, e, h]
  · rw [h] at e
    simp only [Option.map_some] at e
    simp [nock_exec, Rets.box, e, h]

end Compiler
end Formalization
