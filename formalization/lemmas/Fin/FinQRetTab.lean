import lemmas.Fin.FinQRetInv
import lemmas.Fin.FinInline
import lemmas.Total.CodeClosed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (Q-RET) at the tables of the pokes: `CodeOKS`, `FolOK`, `InlAnnot` are theorems (track FIN, run fifteen)

`lemmas/Total` is imported READ ONLY: the poke model walked here is the totality track's own (`pokeSF A opt` on
`CSt M TM (JX M R) H (CRX M)`, `lemmas/Total/PokeFuel.lean`), whose scan arm `scanArmX` IS `skaPokeB` on `LongB M`
(`lemmas/Total/ScanLoop.lean`), the model the port of (Q-RET) walks (`FinQRetInv.lean`).  So there is ONE poke
model and nothing to tie.

EVERYTHING HERE IS ABOUT THE FIXED `+safe-fol-fol` (the Hoon round of 2026-12-22, `[%0 @]  !=(0 p.nomm)`).  On the
Hoon before the round `CodeOKS` is false at a reached state (witness in the header of `FinQRetInv.lean` and in the
report's section 72.4: `fol = [2 [[1 1] [0 3]] [1 g]]`, `g = [2 [0 1] 6 [0 2] [1 0 3] 0 0]`).

* `invK_scanArmX`: the scan arm of `%full` keeps `InvK` (its root `[&+s f]` is well formed, normal, tidy and not
  `%void`).
* **`invK_pokeSF`**: EVERY poke (`%full`, `%dire`, `%jets`, `%fast`) of arms whose `skaPoke` is `scanArmX ..`
  keeps `InvK lib st.long`: only `%full` writes `long`, through the scan.  No hypothesis on the state beside `InvK`.
* **`invK_reachI`**: `InvK` holds of every state of the model-level reach (`ReachI`, the model of `Reach` of
  `core/Statement.lean`: `%full` and `%fast` from outside, `+eval-top`, `+eval-mook`) from a state where it holds.
* **`invK_reachI_armsI`**, **`codeOKS_reachI`**: at the totality track's instance `armsI` from the empty state
  `emptyN hot`: NO hypothesis.
* At the tables of the driver (`tabX`, `tabX0`, whose `code` is `realOf L.code`), with `lib := libT`:
  **`codeOKS_tabX`**, **`folOK_tabX`**, **`inlAnnot_tabX0`**, **`inlAnnot_tabX`** (the last under `InlInv` and
  `SccT`, the two hypotheses of the totality track's `tabX_eq`: `InlInv` is the clause `inl` of `InvX`, `SccT` is
  `sccX_sccT`).
-/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Total
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The pokes keep `InvK` -/

/-- **The scan arm of `%full` keeps `InvK`**, at any fuels. -/
theorem invK_scanArmX {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hK : InvK lib L) (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) : InvK lib r.2.1 := by
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  exact invK_skaPokeB env hK (wf_root s) (normSock_yes s) hroot (tidy_root s) hk

/-- **Every poke keeps `InvK` of `long`**, on any arms whose `skaPoke` is the scan arm `scanArmX ..` (the totality
track's `armsX`, `armsXC`, `armsN`, `armsI`: by `rfl`), with any `+optimize`.  Only `%full` writes `long`.  A
theorem about the FIXED `+safe-fol-fol` (see the file's header). -/
theorem invK_pokeSF {A : Arms M TM (JX M R) H (CRX M)} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (opt : Straight TM → Option (Straight TM))
    {lib : Lib} {st : CSt M TM (JX M R) H (CRX M)} {ov : Ovum} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hK : InvK lib st.long)
    (hp : pokeSF A opt st ov = some (out, st')) : InvK lib st'.long := by
  cases ov with
  | full s f =>
    simp only [pokeSF] at hp
    obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
    rw [hA] at hk
    have hK' := invK_scanArmX hK hk
    split at hp
    · cases hp; exact hK'
    · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
      cases hp2
      rw [step_long hp1]; exact hK'
  | dire b m =>
    simp only [pokeSF] at hp
    obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    rw [step_long hp1]; exact hK
  | jets p =>
    simp only [pokeSF] at hp
    obtain ⟨q, -, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact hK
  | fast r p =>
    rw [fast_long hp]; exact hK

/-- **`InvK` holds of every state of the model-level reach** from a state where it holds: `%full` and `%fast`
pokes from outside and runs of `+eval-top` and `+eval-mook` (`ReachI`, `lemmas/Ska/Statements.lean`; the walk is
the totality track's `reachI_keeps`).  The library `lib0` of the interpreter and the library `lib` of the
annotation are independent. -/
theorem invK_reachI {A : Arms M TM (JX M R) H (CRX M)} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (opt : Straight TM → Option (Straight TM))
    (lib0 : Lib) {lib : Lib} {st₀ st : CSt M TM (JX M R) H (CRX M)} (h₀ : InvK lib st₀.long)
    (h : ReachI lib0 (pokeSF A opt) st₀ st) : InvK lib st.long :=
  reachI_keeps (Inv := fun st => InvK lib st.long) lib0
    ⟨fun _ _ _ _ _ hI hp => invK_pokeSF hA opt hI hp, fun _ _ _ _ _ hI hp => invK_pokeSF hA opt hI hp⟩
    (fun _ _ _ _ _ hI hp => invK_pokeSF hA opt hI hp) h₀ h

/-- **`InvK` at every state the totality track's instance reaches from the empty state**: no hypothesis. -/
theorem invK_reachI_armsI (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) (lib0 lib : Lib) (hot : H)
    {st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h : ReachI lib0 (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) st) : InvK lib st.long :=
  invK_reachI (A := armsI A0 env fold frozen) (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
    (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) rfl opt lib0 (invK_empty lib) h

/-- **(Q-RET) is a theorem at every state the pokes of the top statement reach**: `CodeOKS` of the code table,
for every library.  About the FIXED `+safe-fol-fol`; false on the Hoon before the round of 2026-12-22. -/
theorem codeOKS_reachI (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) (lib0 lib : Lib) (hot : H)
    {st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h : ReachI lib0 (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) st) :
    Drv.CodeOKS lib (realOf st.long.code) :=
  (invK_reachI_armsI A0 env fold frozen opt lib0 lib hot h).codeOKS

/-! ## At the tables of the driver -/

/-- `CodeOKS` of the table of the driver read off the state. -/
theorem codeOKS_tabX {lib : Lib} {L : LongB M} (hK : InvK lib L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    Drv.CodeOKS lib (tabX fS L j sccs scc inl).code := hK.codeOKS

/-- (FOL) of the table of the driver. -/
theorem folOK_tabX {L : LongB M} (hK : InvK libT L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    FolOK (gul := gul) (tabX fS L j sccs scc inl).code := (codeOKS_tabX hK fS j sccs scc inl).folOK

/-- (INLINE) of the table whose `inl` is the model of `+inlined` computed at every bell. -/
theorem inlAnnot_tabX0 {L : LongB M} (hK : InvK libT L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) : Drv.InlAnnot (tabX0 fS L j sccs scc) :=
  Drv.inlAnnot_withInl (T := tab0X L j) _ _ hK.codeOKS

/-- **(INLINE) of the table of the driver read off the state** (`inl.cache` first), under the invariant of
`inl.cache` (`InlInv`: the clause `inl` of the totality track's `InvX`) and `SccT` (its `sccX_sccT`). -/
theorem inlAnnot_tabX {L : LongB M} (hK : InvK libT L) {fS : SccFuel M} {j : JX M R}
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl)
    (hT : SccT L.code (sccX fS L sccs scc)) : Drv.InlAnnot (tabX fS L j sccs scc inl) := by
  rw [tabX_eq hi hT]; exact inlAnnot_tabX0 hK fS j sccs scc

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.invK_pokeSF
#print axioms Formalization.SkaModel.QRet.invK_reachI
#print axioms Formalization.SkaModel.QRet.invK_reachI_armsI
#print axioms Formalization.SkaModel.QRet.codeOKS_reachI
#print axioms Formalization.SkaModel.QRet.codeOKS_tabX
#print axioms Formalization.SkaModel.QRet.folOK_tabX
#print axioms Formalization.SkaModel.QRet.inlAnnot_tabX0
#print axioms Formalization.SkaModel.QRet.inlAnnot_tabX
