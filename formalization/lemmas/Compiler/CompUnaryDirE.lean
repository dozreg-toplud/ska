import lemmas.Compiler.CompUnaryDirT
import lemmas.Compiler.CompSofCode

/-!
# The per-call facts discharged from the cache (README Gaps 19 (g))

The invariant on rests is chosen once: `AgreeE env x` (no soft; `cache` is
`[nary mono sccs inl sure]` with `nary.cache` and `sure.cache` maps; every
entry of `nary.cache` has the need `env.need b` and an entry in `sure.cache`;
every entry of `sure.cache` is `env.sure b`), and `EnvE env x0 x` is
`AgreeE env x` with `Ext x0 x` from the rest `x0` the run starts at.

* `agreeE_ext`: `AgreeE` at the new rest is all an `Ext` step must show to be an
  `ExtE (EnvE env x0)` step.
* `sureNoun_ext`: `SureNoun` at `x0` (an entry, or none with `env.sure b` the
  `%none` need) holds at every later rest with `AgreeE`.
* `CalleeCompiled env ctx b nb`: what the compile of a miss must give (the
  gates of `+scc-of` and `+compile-scc-in`, `CccMiss`, a cache `CA'` that
  extends the old one, keeps `AgreeE`, and holds the entry of `b`).
* `CallAt`: a callee readable at `x0` (`NeedRead` and `SureNoun` there: what
  `CsiNeeds`, `CsiSures` give), or outside the SCC with `CalleeCompiled`.
* **`callOkT_of_E`**: `CallOkT` of one call at any memo key from `CallAt`, the
  code entry, no ring, and the push of `sof` at every rest (on a hit `x' = x`;
  on a miss the rest `CalleeCompiled` gives); on a cell key no fact of the
  callee's need (`b-ned` is `this+~`, `sureNoun_agree`).
* `dirCallsT_of_E`, **`cu_gate_dirE`**: the gate of `+compile-unary` with
  the per-call facts down to `AgreeE` at the start, `CallAt` per callee, and
  the facts of the code table.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- **The invariant on rests** (README Gaps 19 (g)): no soft; `cache` is
`[nary mono sccs inl sure]` with `nary.cache` and `sure.cache` maps, every
entry of `nary.cache` has the need `env.need b` (axis `2` of the `straight`)
and an entry in `sure.cache`, every entry of `sure.cache` is `env.sure b`
and has a key of `nary.cache` (so a miss in `nary.cache` is a miss in
`sure.cache` too). -/
def AgreeE (env : CallEnv) (x : GenRest) : Prop :=
  x.NoSoft ∧ ∃ NR MO SC INL SU, x.cache = cacheN NR MO SC INL SU ∧ IsMap mugF NR ∧ IsMap mugF SU ∧
    (∀ (b : Bell) u, getF mugF b.toNoun NR = some (C (A 0) u) →
      (∃ nb, env.need b = some nb ∧ slot? 2 u = some nb.toNoun) ∧ ∃ v, getF mugF b.toNoun SU = some (C (A 0) v)) ∧
    (∀ (b : Bell) v, getF mugF b.toNoun SU = some (C (A 0) v) →
      v = (env.sure b).toNoun ∧ ∃ u, getF mugF b.toNoun NR = some (C (A 0) u))

/-- `AgreeE`, `Ext` from the rest `x0` the run starts at, and a predicate
`R` on rests that every compile of a miss keeps (for a one-bell callee: the
`sccs` cache and the `inl` entries, `Compiler/CompSccOfOne.lean`). -/
def EnvE (env : CallEnv) (R : GenRest → Prop) (x0 x : GenRest) : Prop := AgreeE env x ∧ Ext x0 x ∧ R x

/-- **An `Ext` step whose new rest has `AgreeE` keeps `EnvE`**. -/
theorem agreeE_ext {env : CallEnv} {R : GenRest → Prop} {x0 x y : GenRest} (he : Ext x y) (hA : AgreeE env y)
    (hR : R y) : ExtE (EnvE env R x0) x y :=
  ⟨he, fun h => ⟨hA, ext_trans h.2.1 he, hR⟩⟩

/-- A map lookup is a hit or a miss. -/
theorem getF_cases {M k : Noun} (hm : IsMap mugF M) :
    getF mugF k M = some (A 0) ∨ ∃ u, getF mugF k M = some (C (A 0) u) := by
  by_cases h : ∃ v, Get M k v
  · obtain ⟨v, hg⟩ := h
    exact Or.inr ⟨v, getF_some hm hg⟩
  · exact Or.inl (getF_none hm fun v hg => h ⟨v, hg⟩)

/-- **`SureNoun` is kept along `Ext` under `AgreeE`**: an entry stays, and a
callee with no entry and the `%none` need either still has none or gets an
entry that agrees, so `%none`. -/
theorem sureNoun_ext {env : CallEnv} {b : Bell} {x0 x : GenRest} (h : SureNoun env b x0) (he : Ext x0 x)
    (hA : AgreeE env x) : SureNoun env b x := by
  obtain ⟨S, hS, hg⟩ := h
  rcases hg with hg | ⟨-, hn⟩
  · exact sureNoun_of_hit (sureHit_ext ⟨S, hS, hg⟩ he)
  · obtain ⟨-, NR, MO, SC, INL, SU, hc, -, hsu, -, hag⟩ := hA
    have h31 : slot? 31 x.cache = some SU := by rw [hc]; simp [cacheN, nock_exec]
    refine ⟨SU, h31, ?_⟩
    rcases getF_cases (k := b.toNoun) hsu with h0 | ⟨v, hv⟩
    · exact Or.inr ⟨h0, hn⟩
    · exact Or.inl (by rw [hv, (hag b v hv).1])

/-- **A hit in `nary.cache` under `AgreeE`**: `NeedRead` (the case `nary`)
and `SureNoun` (the entry in `sure.cache`). -/
theorem hit_of_agree {ctx : Noun} {env : CallEnv} {b : Bell} {nb : NeedOrd} {x : GenRest} {S : Noun}
    (hS : slot? 12 ctx = some S) (hin : hasInF mugF b.toNoun S = some false) (hnb : env.need b = some nb)
    (hA : AgreeE env x) {NR u : Noun} (hNR : slot? 2 x.cache = some NR)
    (hu : getF mugF b.toNoun NR = some (C (A 0) u)) : NeedRead ctx x b nb ∧ SureNoun env b x := by
  obtain ⟨-, NR', MO, SC, INL, SU, hc, -, -, hag, hsa⟩ := hA
  have h2 : NR' = NR := by rw [hc] at hNR; simpa [cacheN, nock_exec] using hNR
  subst h2
  obtain ⟨⟨nb', hnb', hu'⟩, v, hv⟩ := hag b u hu
  rw [hnb] at hnb'
  cases hnb'
  refine ⟨NeedRead.nary hS hin hNR hu hu', SU, by rw [hc]; simp [cacheN, nock_exec], Or.inl ?_⟩
  rw [hv, (hsa b v hv).1]

/-- **What the compile of a miss must give** (the named hypothesis per
callee outside the SCC): at a rest with `AgreeE` whose cache is
`[NR MO SC RS]` with no entry for `b` in `NR`, the gates of `+scc-of` and
`+compile-scc-in` on the subjects of the miss (`CccMiss`) with a cache
`CA'` that extends the old one (`Ext`), keeps `AgreeE`, and has the entry
of `b` in `nary.cache`; at a rest with `R` it gives `R`. -/
def CalleeCompiled (env : CallEnv) (R : GenRest → Prop) (ctx : Noun) (b : Bell) (nb : NeedOrd) : Prop :=
  ∀ (x : GenRest) (NR MO SC RS : Noun), AgreeE env x → R x → x.cache = C NR (C MO (C SC RS)) →
    getF mugF b.toNoun NR = some (A 0) →
    ∃ CA', CccMiss ctx b nb NR MO SC RS x.soft x.sofs CA' ∧ Ext x ⟨CA', x.soft, x.sofs⟩ ∧
      AgreeE env ⟨CA', x.soft, x.sofs⟩ ∧ R ⟨CA', x.soft, x.sofs⟩ ∧
      ∃ N' u, slot? 2 CA' = some N' ∧ getF mugF b.toNoun N' = some (C (A 0) u)

/-- **What one callee takes**: readable at the start `x0` (`NeedRead` and
`SureNoun` there), or outside the SCC with `CalleeCompiled`. -/
def CallAt (env : CallEnv) (R : GenRest → Prop) (ctx : Noun) (x0 : GenRest) (b : Bell) (nb : NeedOrd) : Prop :=
  (NeedRead ctx x0 b nb ∧ SureNoun env b x0) ∨
    (∃ S, slot? 12 ctx = some S ∧ hasInF mugF b.toNoun S = some false ∧ CalleeCompiled env R ctx b nb)

/-- **`+callee-sure` returns at every rest with `AgreeE`**: the entry of `b` (then `env.sure b`)
or `[%none ~]` (`+gut`), so `SureNoun` holds of `env` with `sure` changed at most.  On a cell key
this is all the call reads of the callee (`tools/hoon/memomiss.hoon`). -/
theorem sureNoun_agree {env : CallEnv} {b : Bell} {x : GenRest} (hA : AgreeE env x) :
    ∃ env' : CallEnv, SureNoun env' b x := by
  obtain ⟨-, NR, MO, SC, INL, SU, hc, -, hsu, -, hag⟩ := hA
  have h31 : slot? 31 x.cache = some SU := by rw [hc]; simp [cacheN, nock_exec]
  rcases getF_cases (k := b.toNoun) hsu with h0 | ⟨v, hv⟩
  · exact ⟨{ env with sure := fun _ => NeedOrd.none }, SU, h31, Or.inr ⟨h0, rfl⟩⟩
  · exact ⟨env, SU, h31, Or.inl (by rw [hv, (hag b v hv).1])⟩

/-- `KeyNeed` on a key that is not a cell (`~` or an atom) is `+callee-need`. -/
theorem keyNeed_of_cne {ctx : Noun} {key : Option Noun} {b : Bell} {nb : NeedOrd} {x x' : GenRest}
    (hk : ∀ c d, key ≠ some (C c d))
    (h : ∀ g : Gen (TreapMap mugF), nock (C cneBat (C b.toNoun (compCore g x ctx))) cneBat
      = some (C nb.toNoun (genNoun g x'))) : KeyNeed ctx key b nb x x' := by
  rcases key with _ | (a | ⟨c, d⟩)
  · exact h
  · exact h
  · exact absurd rfl (hk c d)

/-- **`CallOkT` of one call at the memo key `key`, discharged** at `E = EnvE env x0` and
`Y = ExtE (EnvE env x0)`: the code entry, no ring, and, on a key that is not a cell, the need `nb`,
`CallAt` and the push of `sof` at `~` (on a hit `x' = x`; on a miss the rest `CalleeCompiled`
gives).  On a memo key the push is `|` (`sof_key`); on a cell key `b-ned` is `this+~` with the
rest kept, and `+callee-sure` reads `sure.cache` (`sureNoun_agree`): no fact of the callee's need. -/
theorem callOkT_of_E {ctx : Noun} (h7 : slot? 7 ctx = some compK) {env : CallEnv} {cod : Noun} {x0 : GenRest}
    {R : GenRest → Prop} {msup : Option Nomm} {p q : Nomm} {b : Bell} {nb : NeedOrd} {key : Option Noun}
    (hcd : CodePure cod env b) (hc : env.cod b = some (env.pure b)) (hri : env.ring b = Option.none)
    (hcole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0))
    (hhot : ∃ jh, slot? 54 ctx = some jh) (hsof : key = Option.none → ∀ x, SofRet env msup ctx p q b nb x)
    (hna : (∀ c d, key ≠ some (C c d)) → env.need b = some nb ∧ CallAt env R ctx x0 b nb) :
    CallOkT env cod ctx (EnvE env R x0) (ExtE (EnvE env R x0)) msup p q b key := by
  have hsoK : ∀ x, SofRet env msup ctx p q b nb x key := fun x => by
    cases key with
    | none => exact hsof rfl x
    | some k => exact ⟨loob false, fun g => sof_key k _ _ _ nb msup p q b g x⟩
  by_cases hkc : ∃ c d, key = some (C c d)
  · obtain ⟨c, d, rfl⟩ := hkc
    refine ⟨hcd, hc, hri, NeedOrd.this, rfl, fun x _ hE => ?_⟩
    obtain ⟨env', hsn⟩ := sureNoun_agree (b := b) hE.1
    have hm : CallNounM msup ctx p q b NeedOrd.this (env'.sure b).toNoun x (A 0) (loob false) (some (C c d)) :=
      ⟨hcole, hhot, ⟨rfl, rfl⟩, csu_gate (comp_ctx_pill ctx h7).1 env' b x hsn,
        fun g => sof_key (C c d) _ _ _ _ msup p q b g x⟩
    exact ⟨x, _, _, ⟨ext_refl x, id⟩, callNounMT_of_m hm, hm⟩
  have hk : ∀ c d, key ≠ some (C c d) := fun c d e => hkc ⟨c, d, e⟩
  obtain ⟨hnb, hca⟩ := hna hk
  have hmn : memoNeed key (env.need b) = some nb := by
    rcases key with _ | (a | ⟨c, d⟩)
    · exact hnb
    · exact hnb
    · exact absurd rfl (hk c d)
  have hcsu := fun x hs => csu_gate (comp_ctx_pill ctx h7).1 env b x hs
  refine ⟨hcd, hc, hri, nb, hmn, fun x _ hE => ?_⟩
  have hit : NeedRead ctx x b nb → SureNoun env b x → ∃ x' sur SOF, ExtE (EnvE env R x0) x x' ∧
      CallNounMT msup ctx p q b nb sur x x' (A 0) SOF key ∧ CallNounM msup ctx p q b nb sur x' (A 0) SOF key := by
    intro hr hs
    obtain ⟨SOF, hso⟩ := hsoK x
    have hm : CallNounM msup ctx p q b nb _ x (A 0) SOF key :=
      ⟨hcole, hhot, keyNeed_of_cne hk (cne_read h7 b nb x hcole hhot hr), hcsu x hs, hso⟩
    exact ⟨x, _, SOF, ⟨ext_refl x, id⟩, callNounMT_of_m hm, hm⟩
  rcases hca with ⟨hr, hs⟩ | ⟨S, hS, hin, hcc⟩
  · exact hit (needRead_ext hr hE.2.1) (sureNoun_ext hs hE.2.1 hE.1)
  · obtain ⟨_, NR, MO, SC, INL, SU, hcx, hnm, -⟩ := hE.1
    have hNR : slot? 2 x.cache = some NR := by rw [hcx]; simp [cacheN, nock_exec]
    rcases getF_cases (k := b.toNoun) hnm with h0 | ⟨u, hu⟩
    · obtain ⟨CA', hmiss, hext, hA', hR', N', u', hN', hu'⟩ := hcc x NR MO SC (C INL SU) hE.1 hE.2.2 hcx h0
      obtain ⟨hr', hs'⟩ := hit_of_agree hS hin hnb hA' hN' hu'
      obtain ⟨SOF, hso⟩ := hsoK ⟨CA', x.soft, x.sofs⟩
      refine ⟨_, _, SOF, agreeE_ext hext hA' hR', ⟨hcole, hhot, keyNeed_of_cne hk
        (cne_step h7 b nb x _ hcole hhot (NeedStep.miss hS hin hcx h0 hmiss)), hcsu _ hs', hso⟩,
        ⟨hcole, hhot, keyNeed_of_cne hk (cne_read h7 b nb _ hcole hhot hr'), hcsu _ hs', hso⟩⟩
    · obtain ⟨hr, hs⟩ := hit_of_agree hS hin hnb hE.1 hNR hu
      exact hit hr hs

/-- **`DirCallsT` at `EnvE` from the callees' facts** and the push of `sof` at every rest: every
direct callee has a code entry and no ring in `call.cole`; a callee whose need the call reads
(`keyBells`: called at a key that is not a cell) has its need and `CallAt` at the start.  A callee
called only at a cell key is asked nothing more: there `b-ned` is `this` and the call reads only
`sure.cache` (`callOkT_of_E`; `tools/hoon/memomiss.hoon`, `memoscc.hoon`). -/
theorem dirCallsT_of_E {ctx : Noun} (h7 : slot? 7 ctx = some compK) {env : CallEnv} {CODE COLE : Noun}
    (he : EnvFrom env CODE COLE) (hcl : slot? 6846 ctx = some COLE) (hhot : ∃ jh, slot? 54 ctx = some jh)
    {R : GenRest → Prop} {x0 : GenRest} : ∀ (ms : Option Nomm) (n : Nomm), DirOk n = true →
      (∀ b ∈ dirBells n, (∃ c, codeOf CODE b = some c) ∧ getF mugF b.toNoun COLE = some (A 0)) →
      (∀ b ∈ keyBells n, ∃ nb, env.need b = some nb ∧ CallAt env R ctx x0 b nb) →
      (∀ x, SofAll env ctx x ms n) → DirCallsT env CODE ctx (EnvE env R x0) (ExtE (EnvE env R x0)) ms n
  | ms, Nomm.cons p q, hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    exact ⟨dirCallsT_of_E h7 he hcl hhot ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hk b (Or.inl h))
        fun x => (hs x).1,
      dirCallsT_of_E h7 he hcl hhot ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hk b (Or.inr h))
        fun x => (hs x).2⟩
  | _, Nomm.n0 _, _, _, _, _ => trivial
  | _, Nomm.n1 _, _, _, _, _ => trivial
  | ms, Nomm.n2 p q Option.none, hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    exact ⟨dirCallsT_of_E h7 he hcl hhot ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hk b (Or.inl h))
        fun x => (hs x).1,
      dirCallsT_of_E h7 he hcl hhot ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hk b (Or.inr h))
        fun x => (hs x).2⟩
  | ms, Nomm.n2 p q (some (b0, k)), hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_cons, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    obtain ⟨⟨c, hc⟩, hr⟩ := hb b0 (Or.inl rfl)
    obtain ⟨hcd, hcod⟩ := codePure_of he hc
    refine ⟨?_,
      dirCallsT_of_E h7 he hcl hhot ms p hn.1 (fun b h => hb b (Or.inr (Or.inl h)))
        (fun b h => hk b (Or.inr (Or.inl h))) fun x => (hs x).2.1,
      dirCallsT_of_E h7 he hcl hhot ms q hn.2 (fun b h => hb b (Or.inr (Or.inr h)))
        (fun b h => hk b (Or.inr (Or.inr h))) fun x => (hs x).2.2⟩
    by_cases hkc : ∃ c d, k = some (C c d)
    · obtain ⟨c, d, rfl⟩ := hkc
      exact callOkT_of_E (nb := NeedOrd.this) h7 hcd hcod (he.ring b0 hr) ⟨COLE, hcl, hr⟩ hhot
        (fun e => by cases e) (fun h => absurd rfl (h c d))
    · have hk' : ∀ c d, k ≠ some (C c d) := fun c d e => hkc ⟨c, d, e⟩
      obtain ⟨nb, hnb, hca⟩ := hk b0 (Or.inl (by rw [keyHead_of_ne hk']; exact List.mem_singleton_self _))
      exact callOkT_of_E h7 hcd hcod (he.ring b0 hr) ⟨COLE, hcl, hr⟩ hhot
        (fun e x => by subst e; exact (hs x).1 nb hnb) (fun _ => ⟨hnb, hca⟩)
  | ms, Nomm.n3 p, hn, hb, hk, hs => dirCallsT_of_E h7 he hcl hhot ms p hn hb hk hs
  | ms, Nomm.n4 p, hn, hb, hk, hs => dirCallsT_of_E h7 he hcl hhot ms p hn hb hk hs
  | ms, Nomm.n5 p q, hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    exact ⟨dirCallsT_of_E h7 he hcl hhot ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hk b (Or.inl h))
        fun x => (hs x).1,
      dirCallsT_of_E h7 he hcl hhot ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hk b (Or.inr h))
        fun x => (hs x).2⟩
  | ms, Nomm.n6 p q r, hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    exact ⟨dirCallsT_of_E h7 he hcl hhot ms p hn.1.1 (fun b h => hb b (Or.inl (Or.inl h)))
        (fun b h => hk b (Or.inl (Or.inl h))) fun x => (hs x).1,
      dirCallsT_of_E h7 he hcl hhot ms q hn.1.2 (fun b h => hb b (Or.inl (Or.inr h)))
        (fun b h => hk b (Or.inl (Or.inr h))) fun x => (hs x).2.1,
      dirCallsT_of_E h7 he hcl hhot ms r hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hk b (Or.inr h))
        fun x => (hs x).2.2⟩
  | ms, Nomm.n7 p q, hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    exact ⟨dirCallsT_of_E h7 he hcl hhot ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hk b (Or.inl h))
        fun x => (hs x).1,
      dirCallsT_of_E h7 he hcl hhot (some p) q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hk b (Or.inr h))
        fun x => (hs x).2⟩
  | ms, Nomm.n10 _ v q, hn, hb, hk, hs => by
    simp only [DirOk, Bool.and_eq_true] at hn
    simp only [dirBells, List.mem_append] at hb; simp only [keyBells, List.mem_append] at hk
    simp only [SofAll] at hs
    exact ⟨dirCallsT_of_E h7 he hcl hhot ms v hn.1.2 (fun b h => hb b (Or.inl h)) (fun b h => hk b (Or.inl h))
        fun x => (hs x).1,
      dirCallsT_of_E h7 he hcl hhot ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hk b (Or.inr h))
        fun x => (hs x).2⟩
  | _, Nomm.n11s _ _ _, _, _, _, _ => trivial
  | _, Nomm.n11d _ _ _ _, _, _, _, _ => trivial
  | _, Nomm.n12 _ _, _, _, _, _ => trivial
  | _, Nomm.mean _ _ _ _ _, _, _, _, _ => trivial

/-- **A callee readable at the start from `+compile-scc-in`'s product**:
`SccNeed` (what `CsiNeeds` gives) and `SureNoun` at `cuRest CA` (what
`CsiSures` gives) are the first case of `CallAt`. -/
theorem callAt_of_scc {FUNC SCC CODE LSR JH NM CA : Noun} {env : CallEnv} {R : GenRest → Prop} {b : Bell}
    {nb : NeedOrd} (h : SccNeed SCC NM CA b nb) (hs : SureNoun env b (cuRest CA)) :
    CallAt env R (cuCtx FUNC SCC CODE LSR JH NM) (cuRest CA) b nb :=
  Or.inl ⟨needRead_of_scc h, hs⟩

/-- **The gate of `+compile-unary` on `DirOk` with the per-call facts
discharged from the cache** (README Gaps 19 (g)).  Hypotheses, in three
groups.  State nouns: the code entry of `func` (`hgot`, `hv`), `call.cole`
(`hcl`), `+compile-scc-in`'s product `[NM CA]` (`hcsi`), and the invariant
at its cache (`hE0 : AgreeE env (cuRest CA)`).  The class: `DirOk n`.  Facts
of the code table: `EnvFrom`, `CodeNoRing`, `CodeAna`.  Per callee of `n`:
its need and `CallAt` (readable at the start, from `CsiNeeds` and `CsiSures`,
or outside the SCC with `CalleeCompiled`), asked only of the callees whose need the call reads
(`keyBells`).  The product carries a cache `CA'`
that extends `CA` and has `AgreeE` (and `R`, when `R` held at `CA` and
every `CalleeCompiled` keeps it). -/
theorem cu_gate_dirE (FUNC SCC CODE LSR JH CACHE NM CA V COLE : Noun) (env : CallEnv) (R : GenRest → Prop) (n : Nomm)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcl : slot? 190 LSR = some COLE)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (hE0 : AgreeE env (cuRest CA)) (hR0 : R (cuRest CA))
    (hn : DirOk n = true)
    (he : EnvFrom env CODE COLE) (hcr : CodeNoRing CODE COLE n) (hana : CodeAna CODE)
    (hcall : ∀ b ∈ keyBells n, ∃ nb, env.need b = some nb ∧
      CallAt env R (cuCtx FUNC SCC CODE LSR JH NM) (cuRest CA) b nb) :
    ∃ CA', Ext (cuRest CA) (cuRest CA') ∧ AgreeE env (cuRest CA') ∧ R (cuRest CA') ∧
      nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
        = (finishLUCM (S := CSet) (Map := TreapMap mugF) env n).map fun st => C (C st.toNoun NM) CA' := by
  have h7 : slot? 7 (cuCtx FUNC SCC CODE LSR JH NM) = some compK := rfl
  have harm : SofArms env CODE Option.none n :=
    sofArms_code (sfTable_code hana) Option.none n hn (fun b mem => by
      obtain ⟨c, hc⟩ := (hcr b mem).1
      obtain ⟨V', hg⟩ := entry_of_codeOf hc
      exact sofBell_code hana hg) (fun _ e => by cases e)
  have hsof : ∀ x, SofAll env (cuCtx FUNC SCC CODE LSR JH NM) x Option.none n := fun x =>
    sofAll_of_arms rfl (by simp [cuCtx, nock_exec]) he x Option.none n hn (fun b m => (hcr b m).1) harm
  have hd := dirCallsT_of_E h7 he (cuCtx_cole hcl) ⟨JH, cuCtx_hot FUNC SCC CODE LSR JH NM⟩ Option.none n hn
    hcr hcall hsof
  obtain ⟨CA', hx, hE, h⟩ := cu_gate_dirExt FUNC SCC CODE LSR JH CACHE NM CA V env n hn (EnvE env R (cuRest CA))
    ⟨hE0, ext_refl _, hR0⟩ hd hcsi hgot hv
  exact ⟨CA', hx, hE.1, hE.2.2, h⟩

/-- **The old hypotheses as the case with no miss**: with `CsiNeeds` and
`CsiSures` every callee is readable at the start. -/
theorem cu_gate_dirE_csi (FUNC SCC CODE LSR JH CACHE NM CA V COLE : Noun) (env : CallEnv) (n : Nomm)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcl : slot? 190 LSR = some COLE)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (hE0 : AgreeE env (cuRest CA)) (hn : DirOk n = true)
    (he : EnvFrom env CODE COLE) (hcr : CodeNoRing CODE COLE n) (hana : CodeAna CODE)
    (hneed : CsiNeeds env SCC NM CA n) (hsure : CsiSures env CA n) :
    ∃ CA', Ext (cuRest CA) (cuRest CA') ∧ AgreeE env (cuRest CA') ∧
      nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
        = (finishLUCM (S := CSet) (Map := TreapMap mugF) env n).map fun st => C (C st.toNoun NM) CA' := by
  obtain ⟨CA', hx, hA, -, h⟩ := cu_gate_dirE FUNC SCC CODE LSR JH CACHE NM CA V COLE env (fun _ => True) n hgot hv hcl
    hcsi hE0 trivial hn he hcr hana fun b hb => by
    obtain ⟨nb, hnb, hs⟩ := hneed b (keyBells_sub n hb)
    exact ⟨nb, hnb, callAt_of_scc hs (hsure b (keyBells_sub n hb))⟩
  exact ⟨CA', hx, hA, h⟩

end Compiler
end Formalization
