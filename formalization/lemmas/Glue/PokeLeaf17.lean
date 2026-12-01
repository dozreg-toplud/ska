import lemmas.Glue.Instance17
import lemmas.Glue.BakeLeaf
import lemmas.Compiler.PokeLinkJetted
import lemmas.Compiler.PokeLinkSrEnd
import lemmas.Compiler.PokeLinkAnaRegs
import lemmas.Compiler.RegisterFastPost

/-!
# The poke leaf `hSp` of `full17_inst` from `AnaRegsGood` alone (track P, README Gaps 23)

`hSp : SpLeavesReach envP jetP true false bakeFuel` asked three things: `BakeLinkAt`, `SrEndAt`
and `AnaRegsGood`.  `BakeLinkAt` is a theorem from `JetLinkAt` (`Glue/BakeLeaf.lean`).  Here,
at every reached `PGood9` state and the route's `jetP` (`Glue/Instance17.lean`):

* **`jetLinkAt_reach`**: `JetLinkAt` at the model's `jetted`, by `jetLinkAt_of`
  (`Compiler/PokeLinkJetted.lean`); the jets noun has its maps (`PGood.maps`), `jets-hot` is
  `~` (`PGood9.hot`, `keyRaw_hot0`), and the regs after the analysis are `RegsOK`;
* **`srEndAt_reach`**: the `SrEndAt` clause, by `srEndAt_jetsOfP` (`Compiler/PokeLinkSrEnd.lean`);
  the variants of `baked` are tidy (`bakeGraph_tidy`, `pokeBakeOK`);
* **`spJetReach_of`**: `SpJetReach env jetP` from `AnaRegsGood env`;
* **`spLeavesReach17_of`**: `hSp` from `AnaRegsGood envP`;
* **`spLeavesReach17_of_fast`**: `hSp` from `RegFastKeep RegsOK`, a fact of the pill's
  `+register-fast` alone (`anaRegsGood_of_fast`);
* **`spLeavesReach17`**: `hSp`, with no hypothesis (`regFast_keeps_ok`,
  `Compiler/RegisterFastPost.lean`).

So the poke side of `full17_inst` asks nothing of `+ska-poke` any more: `hSp` is
`spLeavesReach17`.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan

/-- `jetP` on a jets noun and regs with their shapes. -/
theorem jetP_shape (hot r1 r2 r3 r4 pd ca bk ro co ba ar nw : Noun) (dat : Bell → Option Datum) (b : Bell) :
    jetP hot (C r1 (C r2 (C r3 (C r4 (C pd (C ca bk)))))) dat (C ro (C co (C ba (C ar nw)))) b =
      ((match getF mugF b.toNoun ca with
        | some (Noun.cell _ _) => true
        | _ => false) ||
      (match coleMatchP b.toNoun (((dat b).map fun d => d.seek.toNoun).getD (A 0)) co ar hot with
        | some (Noun.cell _ _) => true
        | _ => false)) := rfl

/-- **`JetLinkAt` at a reached state**: the gate `jetted` of `+ska-poke`, slammed on a bell
with a tidy code requirement, is the model's `jetP`, where the regs after the analysis are
`RegsOK`. -/
theorem jetLinkAt_reach {env : Env Noun} (st : PSt) (hg : PGood9 OptTotal st) (s f r1 r2 r3 r4 jRest key : Noun)
    (hj : st.jets = C r1 (C r2 (C r3 (C r4 jRest)))) (hk : keyRaw (enc flagsOf st) = some key)
    (codeN callsN seekN : Noun) (n : Nat) (gr : Callgraph FinMap × Noun)
    (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun) (reg : Noun)
    (hcg : Ana.skaCallgraph env n (Sock.mk Cape.yes s, f) st.long.memo reg = some gr)
    (hsp : Ana.skaPoke env n (Sock.mk Cape.yes s, f) st.long.memo reg = some r) (hok : RegsOK r.2.2.2.2) :
    JetLinkAt (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN key
      gr r (spE jetP true false st (Sock.mk Cape.yes s, f) r).jetted := by
  have hkey : key = A 0 := by
    have h := keyRaw_hot0 flagsOf st hg.hot
    rw [hk] at h
    exact Option.some.inj h
  subst hkey
  obtain ⟨x1, x2, x3, x4, pd, ca, bk, hx, -, -, -, -, -, hca, -⟩ :=
    hg.good8.good7.good6.good5.good4.good3.good2.good.maps
  rw [hj] at hx
  simp only [Noun.cell.injEq] at hx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
  have hgr : gr.2 = r.2.2.2.2 := (skaPoke_regs hcg hsp).symm
  obtain ⟨ro, co, ba, ar, nw, hreg, -, hco, -, har, hpk, -, -, hte⟩ := hok
  refine jetLinkAt_of _ r1 r2 r3 r4 _ codeN callsN _ seekN (A 0) gr r ro co ba ar nw pd ca bk _
    (hgr.trans hreg) rfl hca hco hpk hte har IsMap.nil fun b => ?_
  show jetP st.hot st.jets (pokeDat r.2.1 r.2.2.1) r.2.2.2.2 b = _
  rw [hj, hreg, hg.hot, jetP_shape, pokeDat_eq, Option.map_map]
  rfl

/-- **The `SrEndAt` clause at a reached state**, where the regs after the analysis are `RegsOK`. -/
theorem srEndAt_reach {env : Env Noun} (st : PSt) (hg : PGood9 OptTotal st) (s f r1 r2 r3 r4 jRest key : Noun)
    (hj : st.jets = C r1 (C r2 (C r3 (C r4 jRest)))) (hk : keyRaw (enc flagsOf st) = some key) (n : Nat)
    (gr : Callgraph FinMap × Noun)
    (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun) (reg : Noun)
    (hcg : Ana.skaCallgraph env n (Sock.mk Cape.yes s, f) st.long.memo reg = some gr)
    (hsp : Ana.skaPoke env n (Sock.mk Cape.yes s, f) st.long.memo reg = some r)
    (ro co ba ar nw pd cole nco pd' : Noun) (hreg : r.2.2.2.2 = C ro (C co (C ba (C ar nw)))) (hok : RegsOK r.2.2.2.2)
    (hjr : jRest = C pd cole) (hnco : newCoresO nw = some nco) (hpd : uniJuO pd nco = some pd')
    (bg : FinMap Bell (VarEntry FinMap) × FinMap Bell (FinMap Bell Unit))
    (hbg : bakeGraph (spE jetP true false st (Sock.mk Cape.yes s, f) r)
      (bakeFuel (spE jetP true false st (Sock.mk Cape.yes s, f) r)) = some bg) :
    SrEndAt (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest (codeNoun flagsOf st.long.code)
      (st.long.vars.toNoun FinMap.setNoun) key gr r flagsOf st.long.code (newCode st.long.code bg.1)
      (bg.1.toNoun varEntryNoun) (bg.2.toNoun FinMap.setNoun)
      (jetsOfP st.hot st.jets r.2.2.2.2 st.long (spL st r bg)) (newOfP r.2.2.2.2) nco
      (C ro (C co (C ba (C ar (C pd' cole))))) := by
  have hkey : key = A 0 := by
    have h := keyRaw_hot0 flagsOf st hg.hot
    rw [hk] at h
    exact Option.some.inj h
  subst hkey
  have hm := hg.good8.good7.good6.good5.good4.good3.good2.good.maps
  have hbs := hg.good8.good7.backSets
  rw [hj] at hm hbs
  obtain ⟨x1, x2, x3, x4, xpd, ca, bk, hx, -⟩ := id hm
  rw [hjr] at hx
  simp only [Noun.cell.injEq] at hx
  obtain ⟨-, -, -, -, -, rfl⟩ := hx
  have hgr : gr.2 = r.2.2.2.2 := (skaPoke_regs hcg hsp).symm
  obtain ⟨pr, dats, memo', rd, reg'⟩ := r
  have hE : BakeEnvOK (spE jetP true false st (Sock.mk Cape.yes s, f) (pr, dats, memo', rd, reg')) :=
    pokeBakeOK (jet := jetP) (fold := true) (frozen := false) (fuel := fun _ _ _ _ => n) (regOf := fun _ : Noun => reg)
      s f st.long st.jets st.hot pr dats memo' rd reg' (hg.good8.invK Hoon.libZ).1 hsp
  have htidy := bakeGraph_tidy hE hbg
  have h := srEndAt_jetsOfP (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest (codeNoun flagsOf st.long.code)
    (st.long.vars.toNoun FinMap.setNoun) (A 0) gr (pr, dats, memo', rd, reg') flagsOf st.long.code bg.1
    (bg.1.toNoun varEntryNoun) (bg.2.toNoun FinMap.setNoun) nco ro co ba ar nw pd ca bk pd' st.long
    (spL st (pr, dats, memo', rd, reg') bg) (hgr.trans hreg) (hgr ▸ hok) hjr hm hbs hnco hpd IsMap.nil htidy rfl rfl
  rw [hgr, ← hj] at h
  rw [hg.hot]
  exact h

/-- **`SpJetReach env jetP` from `AnaRegsGood env`**: the link of the gate `jetted` and the jets
tail hold at every reached `PGood9` state. -/
theorem spJetReach_of {env : Env Noun} (hRG : AnaRegsGood env) : SpJetReach env jetP where
  leaves := fun st s f₁ f₂ r1 r2 r3 r4 jRest key _ hg hj hk n gr r hcg hsp => by
    have hok := (hRG n _ _ _ r (regsOK_start hg.good8.good7 hj) ⟨r1, r2, r3, r4, A 0, rfl, A 0, rfl⟩ hsp).1
    exact ⟨jetLinkAt_reach st hg s (C f₁ f₂) r1 r2 r3 r4 jRest key hj hk _ _ _ n gr r _ hcg hsp hok,
      fun ro co ba ar nw pd cole nco pd' hreg hok' hjr hnco hpd bg hbg =>
        srEndAt_reach st hg s (C f₁ f₂) r1 r2 r3 r4 jRest key hj hk n gr r _ hcg hsp ro co ba ar nw pd cole nco pd'
          hreg hok' hjr hnco hpd bg hbg⟩
  regs := hRG

/-- **The poke leaf `hSp` of `full17_inst`** from `AnaRegsGood envP`. -/
theorem spLeavesReach17_of (hRG : AnaRegsGood envP) : SpLeavesReach envP jetP true false bakeFuel :=
  spLeavesReach_of_jet (spJetReach_of hRG)

/-- **The poke leaf `hSp` of `full17_inst` from one fact of the pill's `+register-fast`**: every
return of the gate from `RegsOK` registrations has `RegsOK` registrations (`anaRegsGood_of_fast`,
`Compiler/PokeLinkAnaRegs.lean`). -/
theorem spLeavesReach17_of_fast (hK : RegFastKeep RegsOK) : SpLeavesReach envP jetP true false bakeFuel :=
  spLeavesReach17_of (anaRegsGood_of_fast envP rfl hK)

/-- **The poke leaf `hSp` of `full17_inst`, with no hypothesis**: `RegFastKeep RegsOK` is
`regFast_keeps_ok` (`Compiler/RegisterFastPost.lean`).  This term discharges the argument `hSp`
of `full17_inst`. -/
theorem spLeavesReach17 : SpLeavesReach envP jetP true false bakeFuel :=
  spLeavesReach17_of_fast regFast_keeps_ok

end Glue
end SkaModel
end Formalization
