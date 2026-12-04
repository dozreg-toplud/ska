import lemmas.Glue.SccFinalOf
import lemmas.Glue.TabOf

/-!
# What `FinTabOK.fix` asks of the final data of the pill's pass (track I14, LEDGER 10 rows 17, 18)

`sccFinal_of_cases` (`Glue/SccFinalOf.lean`) gives `SccFinal ArP F ..` for the data `F := FinS2 D`
of the pill's final pass: since track I14 the environment of a member's `%done` compile is the
environment of the views at the state `passAt .. sw pre` of the MODEL's final pass (`sw` the state
the model's sweeps leave from the start state `D` admits, `pre` the members before it).  Track M
proves the field `fix` of `FinTabOK` at the table `tabOf cf` for the data `finT cf` of the TABLE
model (`tabOf_fix`).  The two meet in one statement of the models alone:

* `FinBridge cf D I`: at a state of `I`, the final data of the pill's pass is the table model's.
  It is NOT proved.  It is a NAMED LEAF, a property of the two models with no Nock in it.
* **`fix_of_bridge`**: the conclusion of `FinTabOK.fix` at `T := tabOf cf`, `F := FinS2 D`, from
  `FinBridge` and the premises of `tabOf_fix`.

What `FinBridge` needs, by the definitions (`FinS2`, `FinAt`, `envDoneS2`; `finT`, `envFinT`,
`ordT`, `TabSrc.views`, `TabSrc.pes`), for the SCC of `b` at `L := st.long`:

1. `D` admits only the table's configuration: `r.scc = sccL L b`, `r.info = infoT cf L` at the
   members (the nomm of `+inlined` with no hot jet, the fuel `cf` of `+shape-collapse`), `xs = xT L`,
   `order = dfsOrder (kidsT L b) (sccL L b)`, `kids = kidsT L b`, and `r.env` is `envSofT cf L b`
   with the rings of `call.cole` (`ringOf (coleP st.jets)`).
2. `D`'s start state has no `ml` and, at the members, no `sure` (as `St.empty`: `LoopHyp.ml0`, and
   `LoopHyp.sure0` with `LoopHyp.fresh`), so that `sweepsOf` from it is `sweepsOf` from `St.empty`
   in `ml` and `sure` (`member` reads nothing else: `member_congr`).
3. The sweeps and the `%done` compile's OUTPUT (`need-new`, `sur`) do not read the rings of the
   environment (track M's L3; the sweeps run `+run-shape`, which has no ring): then the model's
   pass at `r.env` is the table's pass at `envSofT`, `passAt .. sw pre` is the state the table's
   final pass has reached before `b`, and its views are `TabSrc.views` (the ghost `rd` of the
   final state at `b`, for a `r.scc` without repeats: it is `~(tap in scc)`).
4. `ord = ordT cf L b`: `ordT` runs `runLCS2` at `envFinT` WITHOUT rings and `FinAt` runs it with
   the rings: again L3, for `laz` of the run.
5. `pes = TabSrc.pes`: the table's is `finPes` of its final state at `b`, `FinAt`'s is `pesOf` at
   the entry of the member in the state before its compile: one lemma on `finPes` after `member`,
   once 3 holds.
6. `inlP L st.jets st.hot b = some nm` from `r.info b = ⟨nm, ..⟩` (`infoT`: `inlOf L (fun _ => false)`;
   at a state where `jets-hot` is `~`, `Rd17`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **NAMED LEAF (a property of the models alone): the final data of the pill's pass is the table
model's.**  At a state of `I`, whatever `FinS2 D` admits (the data of a member's `%done` compile on
its state of the model's final pass, from the state the model's sweeps left), `finT cf` admits. -/
def FinBridge (cf : Nat) (D : PSt → RealCfg → ShapeX → List Noun → (Noun → List Noun) → St Noun NeedOrd → Prop)
    (I : PSt → Prop) : Prop :=
  ∀ (st : PSt) b env nm ord pes, I st → FinS2 D st b env nm ord pes → finT cf st b env nm ord pes

/-- **`FinTabOK.fix` at `tabOf cf` for the data of the pill's pass**, from `FinBridge` and the
premises of track M's `tabOf_fix` (the table answers at `b`, `b` is in its own SCC, the final pass
moves no entry (`FinalStillT`), and the invariants of the code table). -/
theorem fix_of_bridge {cf : Nat} {D : PSt → RealCfg → ShapeX → List Noun → (Noun → List Noun) → St Noun NeedOrd → Prop}
    {I : PSt → Prop} (hB : FinBridge cf D I) (st : PSt) (b : Bell) (hi : I st) {s : St Noun NeedOrd}
    (hs : tabSt cf st.long b = some s) (hb : b.toNoun ∈ sccL st.long b)
    (hL1 : doneT st.long b = false → FinalStillT cf st.long b)
    (env : Comp.CallEnv) (nm : Nomm) (ord : NeedOrd) (pes : Option NeedOrd) (hF : FinS2 D st b env nm ord pes)
    (hC : CodeClosed st.long.code) (hI : InfoCalls st.long.code) (hT : TrapCalls st.long.code) :
    inlP st.long st.jets st.hot b = some nm ∧ (tabOf cf).ord st.long st.hot b = ord ∧
    (tabOf cf).pes st.long st.hot b = pes ∧ (pes ≠ none → env.ring b = ringOf (coleP st.jets) b) ∧
    Comp.EnvOn false env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) ((tabOf cf).need st.long st.hot)
      ((tabOf cf).sure st.long st.hot) ((tabOf cf).sof st.long st.hot b)) nm ∧
    ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c :=
  tabOf_fix cf st b hs hb hL1 env nm ord pes (hB st b env nm ord pes hi hF) hC hI hT

end Glue
end SkaModel
end Formalization
