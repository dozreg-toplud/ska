import lemmas.Glue.PokeDireReach
import lemmas.Compiler.BakeFinal

/-!
# The leaf `SpLeavesReach` without `BakeLinkAt` (track P, README Gaps 23)

`hSp.leaves` of `full17_inst` asks, at every reached `PGood9` state, `BakeLinkAt` (the pill's
`+bake-graph` is the model's `bakeGraph`) and `SrEndAt`.  `BakeLinkAt` is now a theorem from the
link of ONE gate, `jetted` (`JetLinkAt`, `Compiler/PokeLinkRest.lean`):

* **`bakeLinkAt_reach`**: at a state whose `long` satisfies `InvB` (every reached `PGood9`
  state), for the result `r` of the analysis, `JetLinkAt` at the model's `jetted` gives
  `BakeLinkAt` at the route's environment `spE jet & | st root r` and the fuel `bakeFuel`.
  The datums' `NoAx0` is `poke_datFacts`, the gate `dat` is `datLinkAt`.
* `SpJetAt8`, `SpJetReach`: `SpLeavesAt8`, `SpLeavesReach` with `JetLinkAt` in the place of
  `BakeLinkAt`; **`spLeavesReach_of_jet`**: `SpLeavesReach env jet & | bakeFuel` from it.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan

/-- **`BakeLinkAt` at a state with `InvB`, from the link of the gate `jetted`.** -/
theorem bakeLinkAt_reach {lib : Lib} {env : Env Noun}
    (jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool) (st : PSt) (hI : InvB lib st.long)
    (s f r1 r2 r3 r4 jRest codeN callsN seekN hotN reg : Noun) (n : Nat) (gr : Callgraph FinMap × Noun)
    (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)
    (hsp : Ana.skaPoke env n (Sock.mk Cape.yes s, f) st.long.memo reg = some r)
    (hjet : JetLinkAt (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest codeN callsN (st.long.vars.toNoun FinMap.setNoun)
      seekN hotN gr r (spE jet true false st (Sock.mk Cape.yes s, f) r).jetted) :
    BakeLinkAt (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN hotN
      gr r (spE jet true false st (Sock.mk Cape.yes s, f) r)
      (bakeFuel (spE jet true false st (Sock.mk Cape.yes s, f) r)) := by
  obtain ⟨pr, dats, memo', rd, reg'⟩ := r
  have hn : NoAx0Dat (spE jet true false st (Sock.mk Cape.yes s, f) (pr, dats, memo', rd, reg')) :=
    (poke_datFacts (jet := jet) (fold := true) (frozen := false) (j := st.jets) (hot := st.hot) hI hsp).2.2
  have hE : BakeEnvOK (spE jet true false st (Sock.mk Cape.yes s, f) (pr, dats, memo', rd, reg')) :=
    pokeBakeOK (jet := jet) (fold := true) (frozen := false) (fuel := fun _ _ _ _ => n) (regOf := fun _ : Noun => reg)
      s f st.long st.jets st.hot pr dats memo' rd reg' hI hsp
  exact bakeLinkAt_of (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest codeN callsN seekN hotN gr (pr, dats, memo', rd, reg')
    (spE jet true false st (Sock.mk Cape.yes s, f) (pr, dats, memo', rd, reg')) rfl rfl rfl rfl hn hE hI.varsTidy hjet

/-- `SpLeavesAt8` at `fold = &`, `frozen = |` and the fuel `bakeFuel`, with the link of the
gate `jetted` (`JetLinkAt` at the model's `jetted`) in the place of `BakeLinkAt`. -/
def SpJetAt8 (env : Env Noun) (jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool)
    (jetsOf : Noun → Noun → Noun → LongB FinMap → LongB FinMap → Noun) (newOf : Noun → Noun)
    (st : PSt) (s f r1 r2 r3 r4 jRest key : Noun) : Prop :=
  ∀ n gr r, Ana.skaCallgraph env n (Sock.mk Cape.yes s, f) st.long.memo (C r1 (C r2 (C r3 (C r4 (A 0))))) = some gr →
    Ana.skaPoke env n (Sock.mk Cape.yes s, f) st.long.memo (C r1 (C r2 (C r3 (C r4 (A 0))))) = some r →
    JetLinkAt (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest (codeNoun flagsOf st.long.code)
        (st.long.code.toNoun fun e => FinMap.setNoun e.calls) (st.long.vars.toNoun FinMap.setNoun)
        (st.long.code.toNoun fun e => e.seek.toNoun) key gr r
        (spE jet true false st (Sock.mk Cape.yes s, f) r).jetted ∧
    ∀ ro co ba ar nw pd cole nco pd', r.2.2.2.2 = C ro (C co (C ba (C ar nw))) → RegsOK r.2.2.2.2 →
      jRest = C pd cole → newCoresO nw = some nco → uniJuO pd nco = some pd' →
      ∀ bg, bakeGraph (spE jet true false st (Sock.mk Cape.yes s, f) r)
        (bakeFuel (spE jet true false st (Sock.mk Cape.yes s, f) r)) = some bg →
      SrEndAt (Sock.mk Cape.yes s, f) r1 r2 r3 r4 jRest (codeNoun flagsOf st.long.code)
        (st.long.vars.toNoun FinMap.setNoun) key gr r flagsOf st.long.code (newCode st.long.code bg.1)
        (bg.1.toNoun varEntryNoun) (bg.2.toNoun FinMap.setNoun)
        (jetsOf st.hot st.jets r.2.2.2.2 st.long (spL st r bg)) (newOf r.2.2.2.2) nco
        (C ro (C co (C ba (C ar (C pd' cole)))))

/-- **`SpLeavesAt8` from `SpJetAt8`** at a state with `InvB`. -/
theorem spLeavesAt8_of_jet {lib : Lib} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {jetsOf : Noun → Noun → Noun → LongB FinMap → LongB FinMap → Noun} {newOf : Noun → Noun}
    {st : PSt} (hI : InvB lib st.long) {s f r1 r2 r3 r4 jRest key : Noun}
    (h : SpJetAt8 env jet jetsOf newOf st s f r1 r2 r3 r4 jRest key) :
    SpLeavesAt8 env jet true false bakeFuel jetsOf newOf st s f r1 r2 r3 r4 jRest key := by
  intro n gr r hcg hsp
  obtain ⟨hj, hT⟩ := h n gr r hcg hsp
  exact ⟨bakeLinkAt_reach jet st hI s f r1 r2 r3 r4 jRest _ _ _ key _ n gr r hsp hj, hT⟩

/-- **What `hSp` asks once `+bake-graph` is linked**: at every reached `PGood9` state the link
of the gate `jetted` and the jets tail (`SpJetAt8`), and `AnaRegsGood`. -/
structure SpJetReach (env : Env Noun) (jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool) :
    Prop where
  leaves : ∀ (st : PSt) s f₁ f₂ r1 r2 r3 r4 jRest key, PokeReach (enc flagsOf st) → PGood9 OptTotal st →
    st.jets = C r1 (C r2 (C r3 (C r4 jRest))) → keyRaw (enc flagsOf st) = some key →
    SpJetAt8 env jet jetsOfP newOfP st s (C f₁ f₂) r1 r2 r3 r4 jRest key
  regs : AnaRegsGood env

/-- **`SpLeavesReach` from the link of the gate `jetted`** (and the jets tail): `BakeLinkAt`
is no hypothesis any more. -/
theorem spLeavesReach_of_jet {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} (h : SpJetReach env jet) :
    SpLeavesReach env jet true false bakeFuel where
  leaves := fun st s f₁ f₂ r1 r2 r3 r4 jRest key hr hg hj hk =>
    spLeavesAt8_of_jet (lib := Hoon.libZ) (hg.good8.invK Hoon.libZ).1 (h.leaves st s f₁ f₂ r1 r2 r3 r4 jRest key hr hg hj hk)
  regs := h.regs

end Glue
end SkaModel
end Formalization
