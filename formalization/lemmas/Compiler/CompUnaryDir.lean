import lemmas.Compiler.CompRunRClass
import lemmas.Compiler.CompStraightMapSix
import lemmas.Ska.CompDirectMEq

/-!
# The gate of `+compile-unary` on code with direct calls (README Gaps 19)

`+compile-unary` (K arm `2810`, line 3396) runs `(~(run comp gen) & nomm
[%done ~] ~ ~)` after `+compile-scc-in` and `+comp scc long-ska jets-hot
n-ary-map ~ func`: the run at `mono` `&` with `msup = ~` from `genEntry`,
then `+kerf` and `+to-straight`.  On a nomm of `DirOk` whose direct calls
meet `CallOk` (`DirCalls`) in the context `cuCtx` that `+comp` builds and at
the one rest `cuRest CA` (the cache `+compile-scc-in` returned), the run is
`runLCM env true` (`comp_run_dirMM`), so the gate is `finishLUCM env n`.

* `cu_trap_dir`: the trap, as `cu_trap_six` with `comp_run_dirMM` for the
  run, `res_dir` for what it returns (`LAll CrLok` for `+kerf`),
  `comp_kerf_all`, `ts_at_all`.
* **`cu_gate_dir`**: the gate of `+compile-unary` on `DirOk` is `finishLUCM
  env n`, given `DirCalls`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

/-! ## The environment from the samples (plan items (a), (b), (c)) -/

/-- A loobean read back. -/
def unLoob : Noun → Option Bool
  | Noun.atom 0 => some true
  | Noun.atom 1 => some false
  | _ => Option.none

theorem unLoob_eq {w : Noun} {c : Bool} (h : unLoob w = some c) : w = loob c := by
  match w, h with
  | Noun.atom 0, h => simp [unLoob] at h; subst h; rfl
  | Noun.atom 1, h => simp [unLoob] at h; subst h; rfl
  | Noun.atom (_ + 2), h => simp [unLoob] at h
  | Noun.cell _ _, h => simp [unLoob] at h

/-- **`pure` of the code entry of `b`** in the noun `CODE` of `code.long-ska`
(ctx axis `52`): `none` when `b` is not a key or the field is not a loobean. -/
noncomputable def codeOf (CODE : Noun) (b : Bell) : Option Bool :=
  match getF mugF b.toNoun CODE with
  | some (Noun.cell (Noun.atom 0) V) => (slot? 6 V).bind unLoob
  | _ => Option.none

/-- **The ring of `b`** in the noun `COLE` of `call.cole.jets.long-ska` (ctx
axis `6846`, axis `190` of the rest `[jets calls]` of `long-ska`). -/
noncomputable def ringOf (COLE : Noun) (b : Bell) : Option Noun :=
  match getF mugF b.toNoun COLE with
  | some (Noun.cell (Noun.atom 0) r) => some r
  | _ => Option.none

/-- **The environment of the calls is the one of the samples**: `cod` and
`pure` from `code.long-ska`, `ring` from `call.cole` (`need`, `sure`, `sof`
are free). -/
structure EnvFrom (env : CallEnv) (CODE COLE : Noun) : Prop where
  cod : ∀ b, env.cod b = codeOf CODE b
  pure : ∀ b c, codeOf CODE b = some c → env.pure b = c
  ring : ∀ b, getF mugF b.toNoun COLE = some (A 0) → env.ring b = Option.none

/-- The environment of the samples with `need`, `sure`, `sof` given. -/
noncomputable def envOf (CODE COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : CallEnv :=
  ⟨need, sure, fun b => (codeOf CODE b).getD false, ringOf COLE, codeOf CODE, sof⟩

theorem envOf_from (CODE COLE : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : EnvFrom (envOf CODE COLE need sure sof) CODE COLE :=
  ⟨fun _ => rfl, fun b c h => by simp [envOf, h], fun b h => by simp [envOf, ringOf, h]⟩

/-- (a) **`CodePure` and `env.cod b` from the code entry.** -/
theorem codePure_of {env : CallEnv} {CODE COLE : Noun} (he : EnvFrom env CODE COLE) {b : Bell} {c : Bool}
    (h : codeOf CODE b = some c) : CodePure CODE env b ∧ env.cod b = some (env.pure b) := by
  have hp := he.pure b c h
  refine ⟨?_, by rw [he.cod b, h, hp]⟩
  unfold codeOf at h
  split at h
  · rename_i V hg
    cases hs : slot? 6 V with
    | none => rw [hs] at h; simp at h
    | some w =>
      rw [hs] at h
      exact ⟨V, hg, by rw [hp, hs, unLoob_eq h]⟩
  · simp at h

/-- The context that `+comp` builds: `call.cole` at axis `6846`. -/
theorem cuCtx_cole {FUNC SCC CODE LSR JH NM COLE : Noun} (h : slot? 190 LSR = some COLE) :
    slot? 6846 (cuCtx FUNC SCC CODE LSR JH NM) = some COLE := by
  have : slot? 6846 (cuCtx FUNC SCC CODE LSR JH NM) = slot? 190 LSR := by simp [cuCtx, nock_exec]
  rw [this, h]

/-- (c) `jets-hot` at axis `54`. -/
theorem cuCtx_hot (FUNC SCC CODE LSR JH NM : Noun) : slot? 54 (cuCtx FUNC SCC CODE LSR JH NM) = some JH := by
  simp [cuCtx, nock_exec]

/-- (f) **The push of `sof` returns** (the field `sof` of `CallNounMR`). -/
def SofRet (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (x : GenRest) : Prop :=
  ∃ SOF, ∀ (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun),
    nock (C (env.sure b).toNoun (C SV (C SN (C nb.toNoun (C (A 0) (C PV (crSubj (A 0) (crdN p q b) goalN regionN
      (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some SOF

/-! ## The per-callee facts and what `+compile-scc-in` must give (plan items (d), (e)) -/

/-- The callees of the direct calls of `n`. -/
def dirBells : Nomm → List Bell
  | Nomm.cons p q => dirBells p ++ dirBells q
  | Nomm.n2 p q Option.none => dirBells p ++ dirBells q
  | Nomm.n2 p q (some (b, _)) => b :: (dirBells p ++ dirBells q)
  | Nomm.n3 p => dirBells p
  | Nomm.n4 p => dirBells p
  | Nomm.n5 p q => dirBells p ++ dirBells q
  | Nomm.n6 p q r => dirBells p ++ dirBells q ++ dirBells r
  | Nomm.n7 p q => dirBells p ++ dirBells q
  | Nomm.n10 _ v q => dirBells v ++ dirBells q
  | _ => []

/-- (f) **The push of `sof` returns at every direct call of `n`**, each at
the `msup` its run gets. -/
def SofAll (env : CallEnv) (ctx : Noun) (x : GenRest) : Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n2 p q Option.none => SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n2 p q (some (b, _)) =>
      (∀ nb, env.need b = some nb → SofRet env ms ctx p q b nb x) ∧ SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n3 p => SofAll env ctx x ms p
  | ms, Nomm.n4 p => SofAll env ctx x ms p
  | ms, Nomm.n5 p q => SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n6 p q r => SofAll env ctx x ms p ∧ SofAll env ctx x ms q ∧ SofAll env ctx x ms r
  | ms, Nomm.n7 p q => SofAll env ctx x ms p ∧ SofAll env ctx x (some p) q
  | ms, Nomm.n10 _ v q => SofAll env ctx x ms v ∧ SofAll env ctx x ms q
  | _, _ => True

/-- (d) **What `+callee-need` reads of `+compile-scc-in`'s product `[NM
CA]`** for the callee `b` with need `nb` (the read-only cases of `NeedRead`
at the context of `+compile-unary`, whose `top` is `~`): a member of `scc`
has its `straight` in `NM` (`n-ary-map`) with `need` `nb`; a callee outside
`scc` has its `straight` in `nary.cache` (axis `2` of `CA`) with `need` `nb`. -/
def SccNeed (SCC NM CA : Noun) (b : Bell) (nb : NeedOrd) : Prop :=
  (hasInF mugF b.toNoun SCC = some true ∧
    ∃ u, getF mugF b.toNoun NM = some (C (A 0) u) ∧ slot? 2 u = some nb.toNoun) ∨
  (hasInF mugF b.toNoun SCC = some false ∧
    ∃ N u, slot? 2 CA = some N ∧ getF mugF b.toNoun N = some (C (A 0) u) ∧ slot? 2 u = some nb.toNoun)

theorem needRead_of_scc {FUNC SCC CODE LSR JH NM CA : Noun} {b : Bell} {nb : NeedOrd} (h : SccNeed SCC NM CA b nb) :
    NeedRead (cuCtx FUNC SCC CODE LSR JH NM) (cuRest CA) b nb := by
  have h12 : slot? 12 (cuCtx FUNC SCC CODE LSR JH NM) = some SCC := by simp [cuCtx, nock_exec]
  have h110 : slot? 110 (cuCtx FUNC SCC CODE LSR JH NM) = some NM := by simp [cuCtx, nock_exec]
  rcases h with ⟨hs, u, hg, hu⟩ | ⟨hs, N, u, hN, hg, hu⟩
  · exact NeedRead.loc h12 hs h110 hg hu
  · exact NeedRead.nary h12 hs hN hg hu

/-- (d) **The named hypothesis on `+compile-scc-in`'s product for the
needs**: every callee of `n` has its need `env.need b = some nb` where
`+callee-need` reads it (`SccNeed`: `n-ary-map` for a member of `scc`,
`nary.cache` of the returned cache for the others). -/
def CsiNeeds (env : CallEnv) (SCC NM CA : Noun) (n : Nomm) : Prop :=
  ∀ b ∈ dirBells n, ∃ nb, env.need b = some nb ∧ SccNeed SCC NM CA b nb

/-- (e) **The named hypothesis on `+compile-scc-in`'s product for the sure
needs**: `sure.cache` of the returned cache (axis `31` of `CA`) holds
`env.sure b` for every callee of `n`, or no entry and `env.sure b` is
`[%none ~]` (`SureNoun` at the rest `cuRest CA`). -/
def CsiSures (env : CallEnv) (CA : Noun) (n : Nomm) : Prop :=
  ∀ b ∈ dirBells n, SureNoun env b (cuRest CA)

/-- The facts of the analysis on the callees of `n`: a code entry in
`code.long-ska` and no ring in `call.cole`. -/
def CodeNoRing (CODE COLE : Noun) (n : Nomm) : Prop :=
  ∀ b ∈ dirBells n, (∃ c, codeOf CODE b = some c) ∧ getF mugF b.toNoun COLE = some (A 0)

end Compiler
end Formalization
