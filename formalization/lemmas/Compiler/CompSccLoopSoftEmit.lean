import lemmas.Compiler.CompSccLoopSoftEmitCut
import lemmas.Compiler.CompSccLoopSoft

/-! # `+soft-emit` in the pill, first steps (README Gaps 21.17)

* `se_slam`: `seCall e` on the core runs `seBat` on `[seBat [e core]]`.
* **`se_nil`**: on a soft call with no requirement, `+soft-emit` gives back `gen`
  (`softEmitT`'s first case). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-- The slam of `+soft-emit`: the gate's battery on `[seBat [e core]]`. -/
theorem se_slam (g : Gen (TreapMap mugF)) (x : GenRest) (ctx e : Noun) :
    nock (compCore g x ctx) (seCall e) = nock (C seBat (C e (compCore g x ctx))) seBat := by
  have hA := se_at
  simp only [seCall, compCore] at hA ⊢
  generalize comp.door = Dr at hA
  generalize genNoun g x = GN
  simp [nock_exec, seArm, seBunt, hA]

/-- **`+soft-emit` on a soft call with no requirement** gives back `gen`. -/
theorem se_nil (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) (o : Nat) (s : SoftCall)
    (h : s.req = []) :
    nock (compCore g x ctx) (seCall (C (A o) (Compiler.SoftCall.toNoun s))) = some (genNoun g x) := by
  rw [se_slam]
  simp only [compCore]
  generalize comp.door = Dr
  generalize genNoun g x = GN
  simp [nock_exec, seBat, seT0, seNil, Compiler.SoftCall.toNoun, h]

/-- **After the pushes**: the `?>` on the head block (`[~ * %hop ~ *]`), the `=.  ops  (weld body.hed
ops)` (track L1: the immediates `+crash-need` put in the head come first), then `?~  tries`: on
`tries` `~` the `+emir` of the ops into the head block; on any other `tries` the try path
`seTryPath`, with `body.hed ++ ops` in the place of `ops`. -/
theorem se_end (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) (hc : CompIn ctx) (o : Nat) (s : SoftCall)
    (hd : Blob) (TR : Noun) (ops : List Pole) (CUT AXS : Noun) (hp : hd.par = []) (t : Jmp)
    (hf : hd.fin = Termin.hop t) (ht : t.args = []) :
    nock (C hd.toNoun (C TR (C (listNoun Pole.toNoun ops) (C CUT (C AXS (C seBat
      (C (C (A o) (Compiler.SoftCall.toNoun s)) (compCore g x ctx))))))))
      (C (A 6) (C seHedT (C (C (A 7) (C seOpsW (C (A 6) (C seTriesT (C seEmir seTryPath))))) (C (A 0) (A 0)))))
      = if TR = A 0 then (emir s.head ⟨[], hd.body ++ ops, hd.fin⟩ g).map fun p => genNoun p.2 x
        else nock (C hd.toNoun (C TR (C (listNoun Pole.toNoun (hd.body ++ ops)) (C CUT (C AXS (C seBat
          (C (C (A o) (Compiler.SoftCall.toNoun s)) (compCore g x ctx)))))))) seTryPath := by
  have he := comp_emir (ctx := ctx) x hc g s.head ⟨[], hd.body ++ ops, hd.fin⟩
  have hA := comp_emir_at
  obtain ⟨par, body, fin⟩ := hd
  simp only at hp hf ⊢
  subst hp hf
  obtain ⟨args, there⟩ := t
  simp only at ht
  subst ht
  have hW := weld_gate_list layer2 (body.map Pole.toNoun) (ops.map Pole.toNoun)
  simp only [compCore, Blob.toNoun, cd_listNoun_listN, List.map_append, List.map_nil] at he hW ⊢
  generalize comp.door = Dr at he hA ⊢
  generalize genNoun g x = GN at he ⊢
  have hl0 : listN ([] : List Noun) = A 0 := rfl
  simp only [Termin.toNoun, Jmp.toNoun, cd_listNoun_listN, List.map_nil, Tag.hop, hl0] at he ⊢
  generalize (emir s.head ⟨[], body ++ ops, Termin.hop ⟨[], there⟩⟩ g).map (fun p => genNoun p.2 x) = R at he ⊢
  generalize body.map Pole.toNoun = BL at he hW ⊢
  generalize ops.map Pole.toNoun = OL at he hW ⊢
  by_cases e : TR = A 0
  · subst e
    simp [nock_exec, seHedT, seOpsW, seTriesT, seEmir, Compiler.SoftCall.toNoun, hA, comp_emir_arm, he, hc,
      weld_arm, weld.arm_at, hW]
  · have e' : ¬ (A 0 = TR) := fun h => e h.symm
    simp [nock_exec, seHedT, seOpsW, seTriesT, e, e', eqCode, hc, weld_arm, weld.arm_at, hW]

end Compiler
end Formalization
