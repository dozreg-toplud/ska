import lemmas.Compiler.PokeLinkRestNew
import lemmas.Compiler.PokeLinkColeTotal

/-!
# The gate `jetted` of `+ska-poke`, linked (track P, README Gaps 23)

```hoon
=/  jetted
  |=  c=bell
  ^-  ?
  ?|  (~(has by call.cole.jets.lon) c)
      ?=(^ (cole-match c ?~(d=(dat c) & seek.u.d) core.regs arms.regs hot))
  ==
```
(lines 1863 to 1868).  **`jetLinkAt_of`**: `JetLinkAt` (`Compiler/PokeLinkRest.lean`) at any
`jt` that is, on every bell, "`c` is a key of `call.cole` of the old jets, or the pill's
`+cole-match` (`coleMatchP`) of `c` at its `seek` (`&` with no datum) on `core.regs`,
`arms.regs` and `hot` answers a cell", where `call.cole` is a map, `core.regs` a jug of sets
of tidy sock cells with path keys, `arms.regs` a jug of sets and `hot` a set.  The pieces:
`has:by` (`has_gate`), the gate `dat` (`datLinkAt`), and `+cole-match`, which returns on a
bell with a tidy code requirement (`coleMatchP_ans`, `Compiler/PokeLinkColeTotal.lean`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM FinMap

section Jetted

variable (root : Ident) (r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN : Noun)
  (gr : Callgraph FinMap × Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)

set_option maxHeartbeats 8000000 in
/-- **`JetLinkAt`**: the gate `jetted` slammed on a bell with a tidy code requirement. -/
theorem jetLinkAt_of (ro co ba ar nw pd ca bk : Noun) (jt : Bell → Bool)
    (hreg : gr.2 = C ro (C co (C ba (C ar nw)))) (hj : jRest = C pd (C ca bk))
    (hca : IsMap mugF ca) (hco : JugSets co) (hk : PathKeys co) (hte : JugElems TidyCell co) (har : JugSets ar)
    (hhot : IsSet mugF hotN)
    (hjt : ∀ b : Bell, jt b = ((match getF mugF b.toNoun ca with
        | some (Noun.cell _ _) => true
        | _ => false) ||
      (match coleMatchP b.toNoun (((pokeDatF r.2.1 r.2.2.1 b).map fun d => d.seek.toNoun).getD (A 0)) co ar hotN with
        | some (Noun.cell _ _) => true
        | _ => false))) :
    JetLinkAt root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r jt := by
  intro b hb
  rw [hjt b]
  obtain ⟨g1, g2⟩ := gr
  simp only at hreg
  subst hreg hj
  by_cases hx : ∃ v, Get ca b.toNoun v
  · obtain ⟨v, hv⟩ := hx
    have hg := getF_some (mug := mugF) hca hv
    have hhas := has_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b.toNoun ca _ hg
    rw [hg]
    unfold srJetBat
    simp only [Bell.toNoun] at hhas
    simp [srS0, spAfter, spT0, nock_exec, ana_l2, by.arm_at, by_arm, by.has.arm_at, has_arm, hhas, Bell.toNoun, loob]
  · have hg := getF_none (mug := mugF) hca (fun v hv => hx ⟨v, hv⟩)
    have hhas := has_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ b.toNoun ca _ hg
    have hdat := datLinkAt root r1 r2 r3 r4 (C pd (C ca bk)) codeN callsN varsN seekN hotN (g1, C ro (C co (C ba (C ar nw))))
      r b
    rw [hg]
    simp only [Bell.toNoun] at hhas hdat
    cases hd : pokeDatF r.2.1 r.2.2.1 b with
    | none =>
      rw [hd] at hdat
      simp only [srS0, spAfter, spT0, unitNoun] at hdat
      have hcm := coleMatchP_ans b Cape.yes co ar hotN hb hco hk hte har hhot
      simp only [Option.map_none, Option.getD_none]
      rcases hcm with hcm | ⟨n, hcm⟩ <;>
      · have e0 : (Cape.yes).toNoun = A 0 := rfl
        rw [e0] at hcm
        simp only [hcm, Bool.false_or, Bool.false_eq_true, if_false, if_true]
        simp [coleMatchP, coleMatchCall, nock_exec, ana_cmArm, cmArm_eq, Bell.toNoun] at hcm
        unfold srJetBat
        simp [srS0, spAfter, spT0, datG, nock_exec, ana_l2, by.arm_at, by_arm, by.has.arm_at, has_arm, hhas, loob,
          hdat, unitNoun, ana_cmArm, cmArm_eq, hcm, eqCode, Ring.toNoun, Bell.toNoun]
    | some d =>
      rw [hd] at hdat
      simp only [srS0, spAfter, spT0, unitNoun, FDatum.toNoun] at hdat
      have hcm := coleMatchP_ans b d.seek co ar hotN hb hco hk hte har hhot
      simp only [Option.map_some, Option.getD_some]
      rcases hcm with hcm | ⟨n, hcm⟩ <;>
      · simp only [hcm, Bool.false_or, Bool.false_eq_true, if_false, if_true]
        simp [coleMatchP, coleMatchCall, nock_exec, ana_cmArm, cmArm_eq, Bell.toNoun] at hcm
        unfold srJetBat
        simp [srS0, spAfter, spT0, datG, nock_exec, ana_l2, by.arm_at, by_arm, by.has.arm_at, has_arm, hhas, loob,
          hdat, unitNoun, FDatum.toNoun, ana_cmArm, cmArm_eq, hcm, eqCode, Ring.toNoun, Bell.toNoun]

end Jetted

end Compiler
end Formalization
