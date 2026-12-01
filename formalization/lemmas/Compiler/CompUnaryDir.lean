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

/-- **The trap of `+compile-unary` on `DirOk`**: if `+compile-scc-in` returns
`[NM CA]`, `code` holds the nomm `n` at `func` and every direct call of `n`
meets `CallOk` at the rest `cuRest CA`, the trap returns `[[straight NM] CA]`
with `straight` the noun of `finishLUCM env n`, and crashes when that is
`none`. -/
theorem cu_trap_dir (FUNC SCC CODE LSR JH CACHE NM CA V : Noun) (env : CallEnv) (n : Nomm) (hn : DirOk n = true)
    (hd : DirCalls env CODE (cuCtx FUNC SCC CODE LSR JH NM) (· = cuRest CA) Option.none n)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun) :
    nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuTrap
      = (finishLUCM (S := CSet) (Map := TreapMap mugF) env n).map fun st => C (C st.toNoun NM) CA := by
  have h7 : slot? 7 (cuCtx FUNC SCC CODE LSR JH NM) = some compK := rfl
  have hcode : slot? 52 (cuCtx FUNC SCC CODE LSR JH NM) = some CODE := by simp [cuCtx, nock_exec]
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill _ h7
  have hrun := comp_run_dirMM h7 hcode env (· = cuRest CA) n hn Option.none [] hd (CGoal.toL CGoal.done) genEntry
    (show genEntry.drop = false from rfl) (cuRest CA) (cu_entry_nosoft CA) rfl
  simp only [RunAtR, unitNoun] at hrun
  have hres := res_dir h7 hcode env (· = cuRest CA) n hn Option.none [] hd
  rw [cu_trap_entry FUNC SCC CODE LSR JH CACHE NM CA hcsi,
    cu_trap_run FUNC SCC CODE LSR JH CACHE NM CA V n hgot hv, hrun]
  have hf : finishLUCM (S := CSet) (Map := TreapMap mugF) env n
      = ((runLCM env true Option.none n (CGoal.toL (CGoal.done : CGoal CSet)) [] genEntry).bind
          fun p => kerf p.1 p.2).bind
          fun q => toStraightF q.2.cond q.2.blocks (Need.this q.1.2) q.1.1 := by
    rw [Option.bind_assoc]; rfl
  rw [hf]
  cases e : runLCM (S := CSet) (Map := TreapMap mugF) env true Option.none n (CGoal.toL (CGoal.done : CGoal CSet)) []
      genEntry with
  | none => simp
  | some p =>
    obtain ⟨nex, g1⟩ := p
    obtain ⟨-, -, hG, -⟩ := hres CGoalL.done genEntry g1 nex rfl e
    simp only [NextL.goal, GInv] at hG
    have hlok : LAll CrLok nex.laz := lall_mono (fun s h => h.1) hG.1.1
    have hk := comp_kerf_all hc hl hm (cuRest CA) g1 nex (walk_mdP (cu_entry_nosoft CA) g1.bo hlok)
    simp only [compCore] at hk
    simp only [Option.bind_some, Option.map_some, NextL.goal, CGoalL.toNoun]
    rw [cu_trap_kerf, hk]
    cases e2 : kerf nex g1 with
    | none => simp
    | some q =>
      obtain ⟨⟨o, sub⟩, g2⟩ := q
      have h : nock (C tsBat (C (tsSampleN (A o) (C (A 0x73696874) (A sub)))
            (C comp.door (C (genNoun g2 (cuRest CA)) (cuCtx FUNC SCC CODE LSR JH NM))))) tsBat
          = (toStraightF g2.cond g2.blocks (Need.this sub) o).map Straight.toNoun :=
        ts_at_all h7 g2 (cuRest CA) o (Need.this sub) (by simp [flattenNeed, isRun])
      simp only [Option.map_some, Option.bind_some]
      unfold cuS4
      rw [cu_trap_end, tsSample_eq, h, cu_gen_cache]
      cases toStraightF g2.cond g2.blocks (Need.this sub) o <;> rfl

/-- **The gate of `+compile-unary` on `DirOk`** (plan item 0 of README Gaps
19): `finishLUCM env n`, the whole-subject code with the direct calls
through `+mono-try-call`, given `DirCalls` at the rest `cuRest CA`. -/
theorem cu_gate_dir (FUNC SCC CODE LSR JH CACHE NM CA V : Noun) (env : CallEnv) (n : Nomm) (hn : DirOk n = true)
    (hd : DirCalls env CODE (cuCtx FUNC SCC CODE LSR JH NM) (· = cuRest CA) Option.none n)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun) :
    nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
      = (finishLUCM (S := CSet) (Map := TreapMap mugF) env n).map fun st => C (C st.toNoun NM) CA := by
  rw [cu_gate_rp, ← cu_trap_dir FUNC SCC CODE LSR JH CACHE NM CA V env n hn hd hcsi hgot hv]
  apply Option.ext
  intro y
  rw [cu_rp_iff]
  have hk : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) rpK
      = nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuTrap := by
    unfold cuTC
    simp [rpK, nock_exec]
  rw [hk]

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

/-- (f) **The push of `sof` returns** (the field `sof` of `CallNounM`), at the memo key `key`
(default `~`) of the call. -/
def SofRet (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (x : GenRest) (key : Option Noun := Option.none) : Prop :=
  ∃ SOF, ∀ (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun),
    nock (C (env.sure b).toNoun (C SV (C SN (C nb.toNoun (C (A 0) (C PV (crSubj (A 0) (crdN p q b (unitNoun id key))
      goalN regionN (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some SOF

/-- **What one direct call still takes**, at the rest `x`: the callee has a
code entry in `code.long-ska` (`codeOf`, a fact of the analysis), no ring in
`call.cole`, and its need `nb` (`env.need b`), read by `+callee-need` in a
read-only case (`NeedRead`), `sure.cache` (`SureNoun`), the push of `sof`
returns (`SofRet`) at the call's memo key `key` (default `~`), on the need `b-ned` takes
there (`memoNeed`: `this` on a cell key). -/
def CallS (env : CallEnv) (CODE COLE ctx : Noun) (x : GenRest) (msup : Option Nomm) (p q : Nomm) (b : Bell)
    (key : Option Noun := Option.none) : Prop :=
  (∃ c, codeOf CODE b = some c) ∧ getF mugF b.toNoun COLE = some (A 0) ∧
    ∃ nb, env.need b = some nb ∧ NeedRead ctx x b nb ∧ SureNoun env b x ∧
      ∀ nb', memoNeed key (some nb) = some nb' → SofRet env msup ctx p q b nb' x key

/-- **`b-ned` at the memo key from `+callee-need` read only** (`NeedRead`): on a cell key `this`
with the rest kept, else the read gate. -/
theorem keyNeed_of_read {ctx : Noun} (h7 : slot? 7 ctx = some compK) {key : Option Noun} {b : Bell}
    {nb nb' : NeedOrd} {x : GenRest} (hcole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0))
    (hhot : ∃ jh, slot? 54 ctx = some jh) (hr : NeedRead ctx x b nb) (hm : memoNeed key (some nb) = some nb') :
    KeyNeed ctx key b nb' x x := by
  rcases key with _ | (a | ⟨kh, kt⟩) <;> simp only [memoNeed, Option.some.injEq] at hm <;> subst hm
  · exact cne_read h7 b nb x hcole hhot hr
  · exact cne_read h7 b nb x hcole hhot hr
  · exact And.intro rfl rfl

/-- **`CallOk` from `CallS`**, at the call's memo key, in a context with `call.cole` the noun
`COLE` and `jets-hot` present, for an environment of the samples. -/
theorem callOk_of_s {ctx : Noun} (h7 : slot? 7 ctx = some compK) {env : CallEnv} {CODE COLE : Noun}
    (he : EnvFrom env CODE COLE) (hcl : slot? 6846 ctx = some COLE) (hhot : ∃ jh, slot? 54 ctx = some jh)
    {x0 : GenRest} {msup : Option Nomm} {p q : Nomm} {b : Bell} {key : Option Noun}
    (h : CallS env CODE COLE ctx x0 msup p q b key) : CallOk env CODE ctx (· = x0) msup p q b key := by
  obtain ⟨⟨c, hc⟩, hri, nb, hnb, hnr, hsu, hsof⟩ := h
  obtain ⟨hcd, hcod⟩ := codePure_of he hc
  obtain ⟨nb', hm⟩ : ∃ nb', memoNeed key (some nb) = some nb' := by
    rcases key with _ | (a | ⟨kh, kt⟩) <;> exact ⟨_, rfl⟩
  obtain ⟨SOF, hs⟩ := hsof nb' hm
  refine ⟨hcd, hcod, he.ring b hri, nb', by rw [hnb]; exact hm, fun x hx => ?_⟩
  subst hx
  exact ⟨_, SOF, ⟨⟨COLE, hcl, hri⟩, hhot, keyNeed_of_read h7 ⟨COLE, hcl, hri⟩ hhot hnr hm,
    csu_gate (comp_ctx_pill ctx h7).1 env b _ hsu, hs⟩⟩

/-- **`CallS` of every direct call**, each at the `msup` its run gets. -/
def DirCallsS (env : CallEnv) (CODE COLE ctx : Noun) (x : GenRest) : Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => DirCallsS env CODE COLE ctx x ms p ∧ DirCallsS env CODE COLE ctx x ms q
  | ms, Nomm.n2 p q Option.none => DirCallsS env CODE COLE ctx x ms p ∧ DirCallsS env CODE COLE ctx x ms q
  | ms, Nomm.n2 p q (some (b, k)) =>
      CallS env CODE COLE ctx x ms p q b k ∧ DirCallsS env CODE COLE ctx x ms p ∧ DirCallsS env CODE COLE ctx x ms q
  | ms, Nomm.n3 p => DirCallsS env CODE COLE ctx x ms p
  | ms, Nomm.n4 p => DirCallsS env CODE COLE ctx x ms p
  | ms, Nomm.n5 p q => DirCallsS env CODE COLE ctx x ms p ∧ DirCallsS env CODE COLE ctx x ms q
  | ms, Nomm.n6 p q r =>
      DirCallsS env CODE COLE ctx x ms p ∧ DirCallsS env CODE COLE ctx x ms q ∧ DirCallsS env CODE COLE ctx x ms r
  | ms, Nomm.n7 p q => DirCallsS env CODE COLE ctx x ms p ∧ DirCallsS env CODE COLE ctx x (some p) q
  | ms, Nomm.n10 _ v q => DirCallsS env CODE COLE ctx x ms v ∧ DirCallsS env CODE COLE ctx x ms q
  | _, _ => True

theorem dirCalls_of_s {ctx : Noun} (h7 : slot? 7 ctx = some compK) {env : CallEnv} {CODE COLE : Noun}
    (he : EnvFrom env CODE COLE) (hcl : slot? 6846 ctx = some COLE) (hhot : ∃ jh, slot? 54 ctx = some jh)
    {x0 : GenRest} : ∀ (ms : Option Nomm) (n : Nomm), DirCallsS env CODE COLE ctx x0 ms n →
      DirCalls env CODE ctx (· = x0) ms n
  | ms, Nomm.cons p q, h => ⟨dirCalls_of_s h7 he hcl hhot ms p h.1, dirCalls_of_s h7 he hcl hhot ms q h.2⟩
  | _, Nomm.n0 _, _ => trivial
  | _, Nomm.n1 _, _ => trivial
  | ms, Nomm.n2 p q Option.none, h => ⟨dirCalls_of_s h7 he hcl hhot ms p h.1, dirCalls_of_s h7 he hcl hhot ms q h.2⟩
  | ms, Nomm.n2 p q (some (b, _)), h =>
    ⟨callOk_of_s h7 he hcl hhot h.1, dirCalls_of_s h7 he hcl hhot ms p h.2.1, dirCalls_of_s h7 he hcl hhot ms q h.2.2⟩
  | ms, Nomm.n3 p, h => dirCalls_of_s h7 he hcl hhot ms p h
  | ms, Nomm.n4 p, h => dirCalls_of_s h7 he hcl hhot ms p h
  | ms, Nomm.n5 p q, h => ⟨dirCalls_of_s h7 he hcl hhot ms p h.1, dirCalls_of_s h7 he hcl hhot ms q h.2⟩
  | ms, Nomm.n6 p q r, h =>
    ⟨dirCalls_of_s h7 he hcl hhot ms p h.1, dirCalls_of_s h7 he hcl hhot ms q h.2.1,
      dirCalls_of_s h7 he hcl hhot ms r h.2.2⟩
  | ms, Nomm.n7 p q, h => ⟨dirCalls_of_s h7 he hcl hhot ms p h.1, dirCalls_of_s h7 he hcl hhot (some p) q h.2⟩
  | ms, Nomm.n10 _ v q, h => ⟨dirCalls_of_s h7 he hcl hhot ms v h.1, dirCalls_of_s h7 he hcl hhot ms q h.2⟩
  | _, Nomm.n11s _ _ _, _ => trivial
  | _, Nomm.n11d _ _ _ _, _ => trivial
  | _, Nomm.n12 _ _, _ => trivial
  | _, Nomm.mean _ _ _ _ _, _ => trivial

/-- **The gate of `+compile-unary` on `DirOk`, with the environment of the
samples** (plan items 0, (a), (b), (c) of README Gaps 19): `env` has `cod`,
`pure` of `code.long-ska` and `ring` of `call.cole` (`EnvFrom`; `envOf`), and
every direct call has `CallS` at the rest `cuRest CA`: a code entry, no ring,
`NeedRead`, `SureNoun`, `SofRet`. -/
theorem cu_gate_dir_s (FUNC SCC CODE LSR JH CACHE NM CA V COLE : Noun) (env : CallEnv) (n : Nomm)
    (hn : DirOk n = true) (he : EnvFrom env CODE COLE) (hcl : slot? 190 LSR = some COLE)
    (hd : DirCallsS env CODE COLE (cuCtx FUNC SCC CODE LSR JH NM) (cuRest CA) Option.none n)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun) :
    nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
      = (finishLUCM (S := CSet) (Map := TreapMap mugF) env n).map fun st => C (C st.toNoun NM) CA :=
  cu_gate_dir FUNC SCC CODE LSR JH CACHE NM CA V env n hn
    (dirCalls_of_s rfl he (cuCtx_cole hcl) ⟨JH, cuCtx_hot FUNC SCC CODE LSR JH NM⟩ Option.none n hd) hcsi hgot hv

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

/-- The callee `b` of a direct call at the memo key `k`, when `+run` reads its need there: at every
key but a cell (`?:  ?=([~ ^] key)  [this+~ gen]`: a cell key is persistent memoization, the call
is a `%csm` on the whole subject and `+callee-need` is not called). -/
def keyHead (b : Bell) : Option Noun → List Bell
  | some (Noun.cell _ _) => []
  | _ => [b]

/-- **The callees of the direct calls of `n` whose need the compiler reads**: `dirBells` without
the calls at a cell key (a callee called only there is not compiled, `tools/hoon/memomiss.hoon`,
`memoscc.hoon` `%sd`). -/
def keyBells : Nomm → List Bell
  | Nomm.cons p q => keyBells p ++ keyBells q
  | Nomm.n2 p q Option.none => keyBells p ++ keyBells q
  | Nomm.n2 p q (some (b, k)) => keyHead b k ++ (keyBells p ++ keyBells q)
  | Nomm.n3 p => keyBells p
  | Nomm.n4 p => keyBells p
  | Nomm.n5 p q => keyBells p ++ keyBells q
  | Nomm.n6 p q r => keyBells p ++ keyBells q ++ keyBells r
  | Nomm.n7 p q => keyBells p ++ keyBells q
  | Nomm.n10 _ v q => keyBells v ++ keyBells q
  | _ => []

theorem keyHead_of_ne {b : Bell} {k : Option Noun} (hk : ∀ c d, k ≠ some (C c d)) : keyHead b k = [b] := by
  rcases k with _ | (a | ⟨c, d⟩)
  · rfl
  · rfl
  · exact absurd rfl (hk c d)

theorem keyHead_sub {b b' : Bell} {k : Option Noun} (h : b' ∈ keyHead b k) : b' = b := by
  rcases k with _ | (a | ⟨c, d⟩) <;> simp_all [keyHead]

/-- A callee whose need the compiler reads is a direct callee. -/
theorem keyBells_sub : ∀ (n : Nomm) {b : Bell}, b ∈ keyBells n → b ∈ dirBells n
  | Nomm.cons p q, b, h => by
    simp only [keyBells, dirBells, List.mem_append] at h ⊢
    exact h.imp (keyBells_sub p) (keyBells_sub q)
  | Nomm.n0 _, _, h => by simp [keyBells] at h
  | Nomm.n1 _, _, h => by simp [keyBells] at h
  | Nomm.n2 p q Option.none, b, h => by
    simp only [keyBells, dirBells, List.mem_append] at h ⊢
    exact h.imp (keyBells_sub p) (keyBells_sub q)
  | Nomm.n2 p q (some (b0, k)), b, h => by
    simp only [keyBells, dirBells, List.mem_append, List.mem_cons] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (keyHead_sub h)
    · exact Or.inr (Or.inl (keyBells_sub p h))
    · exact Or.inr (Or.inr (keyBells_sub q h))
  | Nomm.n3 p, b, h => keyBells_sub p h
  | Nomm.n4 p, b, h => keyBells_sub p h
  | Nomm.n5 p q, b, h => by
    simp only [keyBells, dirBells, List.mem_append] at h ⊢
    exact h.imp (keyBells_sub p) (keyBells_sub q)
  | Nomm.n6 p q r, b, h => by
    simp only [keyBells, dirBells, List.mem_append] at h ⊢
    exact h.imp (Or.imp (keyBells_sub p) (keyBells_sub q)) (keyBells_sub r)
  | Nomm.n7 p q, b, h => by
    simp only [keyBells, dirBells, List.mem_append] at h ⊢
    exact h.imp (keyBells_sub p) (keyBells_sub q)
  | Nomm.n10 _ v q, b, h => by
    simp only [keyBells, dirBells, List.mem_append] at h ⊢
    exact h.imp (keyBells_sub v) (keyBells_sub q)
  | Nomm.n11s _ _ _, _, h => by simp [keyBells] at h
  | Nomm.n11d _ _ _ _, _, h => by simp [keyBells] at h
  | Nomm.n12 _ _, _, h => by simp [keyBells] at h
  | Nomm.mean _ _ _ _ _, _, h => by simp [keyBells] at h

/-- (f) **The push of `sof` returns at every direct call of `n`**, each at
the `msup` its run gets. -/
def SofAll (env : CallEnv) (ctx : Noun) (x : GenRest) : Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n2 p q Option.none => SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n2 p q (some (b, k)) =>
      (∀ nb, memoNeed k (env.need b) = some nb → SofRet env ms ctx p q b nb x k) ∧ SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n3 p => SofAll env ctx x ms p
  | ms, Nomm.n4 p => SofAll env ctx x ms p
  | ms, Nomm.n5 p q => SofAll env ctx x ms p ∧ SofAll env ctx x ms q
  | ms, Nomm.n6 p q r => SofAll env ctx x ms p ∧ SofAll env ctx x ms q ∧ SofAll env ctx x ms r
  | ms, Nomm.n7 p q => SofAll env ctx x ms p ∧ SofAll env ctx x (some p) q
  | ms, Nomm.n10 _ v q => SofAll env ctx x ms v ∧ SofAll env ctx x ms q
  | _, _ => True

/-- What a callee takes, whatever call it is at: a code entry, no ring, its
need read by `+callee-need`, `sure.cache`. -/
def BellFacts (env : CallEnv) (CODE COLE ctx : Noun) (x : GenRest) (b : Bell) : Prop :=
  (∃ c, codeOf CODE b = some c) ∧ getF mugF b.toNoun COLE = some (A 0) ∧
    ∃ nb, env.need b = some nb ∧ NeedRead ctx x b nb ∧ SureNoun env b x

theorem dirCallsS_of {env : CallEnv} {CODE COLE ctx : Noun} {x : GenRest} :
    ∀ (ms : Option Nomm) (n : Nomm), (∀ b ∈ dirBells n, BellFacts env CODE COLE ctx x b) → SofAll env ctx x ms n →
      DirCallsS env CODE COLE ctx x ms n
  | ms, Nomm.cons p q, hb, hs => by
    simp only [dirBells, List.mem_append] at hb; simp only [SofAll] at hs
    exact ⟨dirCallsS_of ms p (fun b h => hb b (Or.inl h)) hs.1, dirCallsS_of ms q (fun b h => hb b (Or.inr h)) hs.2⟩
  | _, Nomm.n0 _, _, _ => trivial
  | _, Nomm.n1 _, _, _ => trivial
  | ms, Nomm.n2 p q Option.none, hb, hs => by
    simp only [dirBells, List.mem_append] at hb; simp only [SofAll] at hs
    exact ⟨dirCallsS_of ms p (fun b h => hb b (Or.inl h)) hs.1, dirCallsS_of ms q (fun b h => hb b (Or.inr h)) hs.2⟩
  | ms, Nomm.n2 p q (some (b0, k)), hb, hs => by
    simp only [dirBells, List.mem_cons, List.mem_append] at hb; simp only [SofAll] at hs
    obtain ⟨hc, hr, nb, hnb, hn, hsu⟩ := hb b0 (Or.inl rfl)
    exact ⟨⟨hc, hr, nb, hnb, hn, hsu, fun nb' hm => hs.1 nb' (by rw [hnb]; exact hm)⟩,
      dirCallsS_of ms p (fun b h => hb b (Or.inr (Or.inl h))) hs.2.1,
      dirCallsS_of ms q (fun b h => hb b (Or.inr (Or.inr h))) hs.2.2⟩
  | ms, Nomm.n3 p, hb, hs => dirCallsS_of ms p hb hs
  | ms, Nomm.n4 p, hb, hs => dirCallsS_of ms p hb hs
  | ms, Nomm.n5 p q, hb, hs => by
    simp only [dirBells, List.mem_append] at hb; simp only [SofAll] at hs
    exact ⟨dirCallsS_of ms p (fun b h => hb b (Or.inl h)) hs.1, dirCallsS_of ms q (fun b h => hb b (Or.inr h)) hs.2⟩
  | ms, Nomm.n6 p q r, hb, hs => by
    simp only [dirBells, List.mem_append] at hb; simp only [SofAll] at hs
    exact ⟨dirCallsS_of ms p (fun b h => hb b (Or.inl (Or.inl h))) hs.1,
      dirCallsS_of ms q (fun b h => hb b (Or.inl (Or.inr h))) hs.2.1,
      dirCallsS_of ms r (fun b h => hb b (Or.inr h)) hs.2.2⟩
  | ms, Nomm.n7 p q, hb, hs => by
    simp only [dirBells, List.mem_append] at hb; simp only [SofAll] at hs
    exact ⟨dirCallsS_of ms p (fun b h => hb b (Or.inl h)) hs.1,
      dirCallsS_of (some p) q (fun b h => hb b (Or.inr h)) hs.2⟩
  | ms, Nomm.n10 _ v q, hb, hs => by
    simp only [dirBells, List.mem_append] at hb; simp only [SofAll] at hs
    exact ⟨dirCallsS_of ms v (fun b h => hb b (Or.inl h)) hs.1, dirCallsS_of ms q (fun b h => hb b (Or.inr h)) hs.2⟩
  | _, Nomm.n11s _ _ _, _, _ => trivial
  | _, Nomm.n11d _ _ _ _, _, _ => trivial
  | _, Nomm.n12 _ _, _, _ => trivial
  | _, Nomm.mean _ _ _ _ _, _, _ => trivial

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

/-- **The gate of `+compile-unary` on `DirOk` with direct calls** (README
Gaps 19): `finishLUCM env n`, for `env` of the samples (`EnvFrom`), given
on the state nouns the code entry of `func` (`hgot`, `hv`), `call.cole`
(`hcl`) and `CodeNoRing`; on the class `DirOk`; from `+compile-scc-in`'s
product `[NM CA]` (`hcsi`) the named `CsiNeeds` and `CsiSures`; and that the
push of `sof` returns at every call (`SofAll`, item (f)). -/
theorem cu_gate_dir_csi (FUNC SCC CODE LSR JH CACHE NM CA V COLE : Noun) (env : CallEnv) (n : Nomm)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcl : slot? 190 LSR = some COLE) (hcr : CodeNoRing CODE COLE n)
    (hn : DirOk n = true) (he : EnvFrom env CODE COLE)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (hneed : CsiNeeds env SCC NM CA n) (hsure : CsiSures env CA n)
    (hsof : SofAll env (cuCtx FUNC SCC CODE LSR JH NM) (cuRest CA) Option.none n) :
    nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
      = (finishLUCM (S := CSet) (Map := TreapMap mugF) env n).map fun st => C (C st.toNoun NM) CA :=
  cu_gate_dir_s FUNC SCC CODE LSR JH CACHE NM CA V COLE env n hn he hcl
    (dirCallsS_of Option.none n (fun b hb => by
      obtain ⟨hc, hr⟩ := hcr b hb
      obtain ⟨nb, hnb, hs⟩ := hneed b hb
      exact ⟨hc, hr, nb, hnb, needRead_of_scc hs, hsure b hb⟩) hsof) hcsi hgot hv

end Compiler
end Formalization
