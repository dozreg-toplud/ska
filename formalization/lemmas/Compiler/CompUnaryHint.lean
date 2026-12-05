import lemmas.Compiler.CompUnaryDirG
import lemmas.Compiler.CompRunHintMeanClass
import lemmas.Compiler.CompMonoLinkSoft

/-!
# The gate of `+compile-unary` at a hinted key, threaded and through rings (track K, README Gaps 19 (h))

The trap and the gate of `+compile-unary` are proved once against `finishLUR R` of a run `R` with a
threaded part (`cu_trap_dirTG`, `cu_gate_dirTG`, `CompUnaryDirG.lean`).  The hint-free keys take
`R = runLCMR env true ~` (`comp_run_dirTG`); here the hinted keys take the hinted run through rings
`R = runLCHR env snd true ~` (`Ska/CompRingRunH.lean`), the part from the hinted class with `%mean`
(`comp_run_hint_anaM`: threaded, a call may miss and its callee may have a ring, K13).

* `finishLUCH_run`: `finishLUCH` is `finishLUR` at the old hinted run `runLCH env snd true ~`
  (the no-ring instance of `runLCHR`: `finishLUR_noRing`).
* **`cu_gate_hintM`**: on a nomm of `HintOkM` whose direct calls (under hints too, at any memo key)
  meet `CallOkTG` (`HintCallsM .. E Y`, any `Y` with `YOk`), with `CodeAna` of the code table, the
  pill's `+compile-unary` is `finishLUR (runLCHR env (sfSnd CODE) true ~) n` with the cache the run
  leaves (`Y (cuRest CA) x'`).  The old statement (no miss, no ring, `finishLUCH`) is the instance
  `Y = (· = ·)`, `callOkTG_of_T`, `finishLUR_noRing`.
* `hintKeyBells` (the callees whose need the call reads, under hints too: `keyBells` with the hint
  cases), `meanBells` (the trap bells of the constant `%mean`s), `hintBells_sub_infos` (every callee
  under a hint is a `%2` info bell, so it has a code entry in a closed table).
* `hintSoundM_of_ana` (K21): `HintSoundM .. (sfSnd CODE)` from `CodeAna`, at either `mono`.
* **`hintCallsM_of_E`** (K21: ONE recursion over `mono`, any `E`, `Y`): `HintCallsM mo` from the
  callees' facts (`F` at every callee of `hintBells`, `K` at every callee of `hintKeyBells`), the
  code entries of the constant `%mean` traps, at `|` `HintNoSoft` (`sof` false at every direct call
  with no memo key, a constant at every `%mean`), and the per-call step as a hypothesis.  The step
  at `&` on `EnvE` / `ExtE` is `callOkTG_of_ana` (through rings: the code entry, `RingAtG`, the ring
  equation, the need and `CallAt`; the push of `sof` at every rest from `CodeAna`, `sof_pushG`,
  `soundFarRet_of` on the hinted subject formula).
* **`cu_gate_hint_sccDS`**: the hinted twin of `cu_gate_dir_sccDS`: the gate with the misses
  discharged from the table of callees (`CalleeHSDS`, `AnyCalleeH` of `hintKeyBells`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.Comp SkaModel.SccLoop SkaModel.PokeM

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `finishLUCH` is `finishLUR` at the old hinted run `runLCH env snd true ~`. -/
theorem finishLUCH_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    finishLUCH (S := CSet) (Map := TreapMap mugF) env snd nm
      = finishLUR (S := CSet) (runLCH env snd true Option.none) nm := rfl

/-- **`HintSoundM` from the state's `CodeAna`** (K21), at either `mono`: on a nomm of `HintOkM`
whose direct calls have code entries (`HintCallsM mo`, any `E`, `Y`, `ms`), `+sound` is
`sfSnd cod` under every kept hint and at both parts of every `%mean` (`hintSound_of_tabM` on the
table `sfTable_code`, the callees' nomm entries by `entries_of_callsM`), and `sfSnd cod p [%none ~]`
holds at a `%mean` (`sfSnd_none`). -/
theorem hintSoundM_of_ana {ctx : Noun} (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (hana : CodeAna cod) {mo : Bool} {env : CallEnv} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop}
    (n : Nomm) (hn : HintOkM n = true) (ms : Option Nomm) (hd : HintCallsM mo env cod ctx E Y ms n) :
    HintSoundM env ctx (sfSnd cod) n :=
  hintSound_of_tabM h7 hcode (sfTable_code hana) n (noAx0_of_hintM n hn) (entries_of_callsM hana n hn ms hd)

/-- **The gate of `+compile-unary` at a hinted key, threaded, through rings** (`cu_gate_dirTG` at
the hinted run): a nomm of `HintOkM` whose direct calls meet `CallOkTG` (`HintCallsM`, the rest
predicate `E` true at the start, any `Y` with `YOk`), the code table with `CodeAna`; the result is
`finishLUR (runLCHR env (sfSnd CODE) true ~) n`, with the cache `x'.cache` the run leaves. -/
theorem cu_gate_hintM (FUNC SCC CODE LSR JH CACHE NM CA V : Noun) (env : CallEnv) (n : Nomm)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) (hY : ∀ msup, YOk (XM E msup) Y) (hE0 : E (cuRest CA))
    (hn : HintOkM n = true) (hana : CodeAna CODE)
    (hd : HintCallsM true env CODE (cuCtx FUNC SCC CODE LSR JH NM) E Y Option.none n) :
    ∃ x', Y (cuRest CA) x' ∧ nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
      = (finishLUR (S := CSet) (Map := TreapMap mugF) (runLCHR env (sfSnd CODE) true Option.none) n).map
          fun st => C (C st.toNoun NM) x'.cache := by
  have h7 : slot? 7 (cuCtx FUNC SCC CODE LSR JH NM) = some compK := rfl
  have hcode : slot? 52 (cuCtx FUNC SCC CODE LSR JH NM) = some CODE := by simp [cuCtx, nock_exec]
  exact cu_gate_dirTG FUNC SCC CODE LSR JH CACHE NM CA V env n E Y (hY Option.none) hE0
    (comp_run_hintM (mo := true) h7 hcode env (sfSnd CODE) E Y hY n hn Option.none [] hd
      (hintSoundM_of_ana h7 hcode hana n hn Option.none hd)) hcsi hgot hv

/-! ## The callees under hints -/

/-- **The callees of the direct calls of `n` whose need the compiler reads, under hints too**
(`keyBells` with the hint cases, as `hintBells` is `dirBells` with them). -/
def hintKeyBells : Nomm → List Bell
  | Nomm.cons p q => hintKeyBells p ++ hintKeyBells q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q Option.none => hintKeyBells p ++ hintKeyBells q
  | Nomm.n2 p q (some (b, k)) => keyHead b k ++ (hintKeyBells p ++ hintKeyBells q)
  | Nomm.n3 p => hintKeyBells p
  | Nomm.n4 p => hintKeyBells p
  | Nomm.n5 p q => hintKeyBells p ++ hintKeyBells q
  | Nomm.n6 p q r => hintKeyBells p ++ hintKeyBells q ++ hintKeyBells r
  | Nomm.n7 p q => hintKeyBells p ++ hintKeyBells q
  | Nomm.n10 _ v q => hintKeyBells v ++ hintKeyBells q
  | Nomm.n11s _ q _ => hintKeyBells q
  | Nomm.n11d _ h q _ => hintKeyBells h ++ hintKeyBells q
  | Nomm.n12 p q => hintKeyBells p ++ hintKeyBells q
  | Nomm.mean p _ q _ _ => hintKeyBells p ++ hintKeyBells q

/-- **The trap bells of the constant `%mean`s of `n`** (`k` is `some`: the compiler reads the code
entry of the trap's arm, `+mean-konst`). -/
def meanBells : Nomm → List Bell
  | Nomm.cons p q => meanBells p ++ meanBells q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q _ => meanBells p ++ meanBells q
  | Nomm.n3 p => meanBells p
  | Nomm.n4 p => meanBells p
  | Nomm.n5 p q => meanBells p ++ meanBells q
  | Nomm.n6 p q r => meanBells p ++ meanBells q ++ meanBells r
  | Nomm.n7 p q => meanBells p ++ meanBells q
  | Nomm.n10 _ v q => meanBells v ++ meanBells q
  | Nomm.n11s _ q _ => meanBells q
  | Nomm.n11d _ h q _ => meanBells h ++ meanBells q
  | Nomm.n12 p q => meanBells p ++ meanBells q
  | Nomm.mean p b q _ k => (if k.isSome then [b] else []) ++ (meanBells p ++ meanBells q)

/-- Every callee of a direct call, under hints too, is a `%2` info bell (so it has a code entry in
a closed table, `CodeClosed`). -/
theorem hintBells_sub_infos : ∀ (n : Nomm) (b : Bell), b ∈ hintBells n → b ∈ nommInfos n
  | Nomm.cons p q, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b)
  | Nomm.n0 _, _, h => by simp [hintBells] at h
  | Nomm.n1 _, _, h => by simp [hintBells] at h
  | Nomm.n2 p q Option.none, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact Or.inl (h.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b))
  | Nomm.n2 p q (some (b0, k)), b, h => by
    simp only [hintBells, nommInfos, List.mem_append, List.mem_cons, List.mem_singleton] at h ⊢
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl (hintBells_sub_infos p b h))
    · exact Or.inl (Or.inr (hintBells_sub_infos q b h))
  | Nomm.n3 p, b, h => hintBells_sub_infos p b h
  | Nomm.n4 p, b, h => hintBells_sub_infos p b h
  | Nomm.n5 p q, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b)
  | Nomm.n6 p q r, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (Or.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b)) (hintBells_sub_infos r b)
  | Nomm.n7 p q, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b)
  | Nomm.n10 _ v q, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos v b) (hintBells_sub_infos q b)
  | Nomm.n11s _ q _, b, h => hintBells_sub_infos q b h
  | Nomm.n11d _ hh q _, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos hh b) (hintBells_sub_infos q b)
  | Nomm.n12 p q, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b)
  | Nomm.mean p _ q _ _, b, h => by
    simp only [hintBells, nommInfos, List.mem_append] at h ⊢
    exact h.imp (hintBells_sub_infos p b) (hintBells_sub_infos q b)

/-! ## The calls of a hinted nomm, discharged from the cache -/

/-- **A per-call predicate through the recursion of the hinted class** (K25; `DirCallsP` of
`CompSccOfHeightS.lean` with the hint cases): `Q` at every direct call, under hints too, at the
`sup` its run gets and at its memo key; `M` at the trap bell and the constant of every `%mean`. -/
def HintAll (Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop) (M : Bell → Option Noun → Prop) :
    Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => HintAll Q M ms p ∧ HintAll Q M ms q
  | ms, Nomm.n2 p q Option.none => HintAll Q M ms p ∧ HintAll Q M ms q
  | ms, Nomm.n2 p q (some (b, k)) => Q ms p q b k ∧ HintAll Q M ms p ∧ HintAll Q M ms q
  | ms, Nomm.n3 p => HintAll Q M ms p
  | ms, Nomm.n4 p => HintAll Q M ms p
  | ms, Nomm.n5 p q => HintAll Q M ms p ∧ HintAll Q M ms q
  | ms, Nomm.n6 p q r => HintAll Q M ms p ∧ HintAll Q M ms q ∧ HintAll Q M ms r
  | ms, Nomm.n7 p q => HintAll Q M ms p ∧ HintAll Q M (some p) q
  | ms, Nomm.n10 _ v q => HintAll Q M ms v ∧ HintAll Q M ms q
  | ms, Nomm.n11s _ q _ => HintAll Q M ms q
  | ms, Nomm.n11d _ h q _ => HintAll Q M ms h ∧ HintAll Q M ms q
  | ms, Nomm.n12 p q => HintAll Q M ms p ∧ HintAll Q M ms q
  | ms, Nomm.mean p b q _ k => M b k ∧ HintAll Q M ms p ∧ HintAll Q M ms q
  | _, _ => True

/-- **No soft event at `mono` `|`** (K21; the model facts the n-ary class asks, K18 3.2): `sof` is
false at every direct call with no memo key, under hints too, at the `made` of the `sup` its run
gets and at the callee's need; and every `%mean` has a constant (`+mean-konst`).  It is `HintAll`
at these two predicates (K25). -/
def HintNoSoft (env : CallEnv) : Option Nomm → Nomm → Prop :=
  HintAll (fun ms p q b k => k = Option.none → ∀ nb, env.need b = some nb → env.sof (made p ms) p q b nb = false)
    (fun b k => (meanKonst env b k).isSome = true)

/-- **A nomm of the class with no `%mean`** (`HintOkC`) is in `HintOkM`, has no trap of a constant
`%mean`, and with no direct call (`hintBells n = []`) it has no soft event at `mono` `|`. -/
theorem noMean_of_okC : ∀ (n : Nomm), HintOkC n = true →
    HintOkM n = true ∧ meanBells n = [] ∧ ∀ (env : CallEnv) (ms : Option Nomm), hintBells n = [] → HintNoSoft env ms n := by
  intro n
  induction n with
  | n2 p q info ihp ihq =>
    rcases info with _ | ⟨b, k⟩ <;>
      simp_all [HintOkC, HintOkM, meanBells, hintBells, HintNoSoft, HintAll]
  | _ => simp_all [HintOkC, HintOkM, meanBells, hintBells, HintNoSoft, HintAll]

/-- **The per-call step at `mono` `&` on `EnvE`, through rings** (the step of `hintCallsM_of_E`
at `&`): the callee's code entry, `RingAtG` and the ring equation; on a key that is not a cell the
need and `CallAt` (readable at the start, or compiled by the call); the push of `sof` at every rest
from `CodeAna` (`sof_pushG`, `+sound-far` returning on the hinted subject formula). -/
theorem callOkTG_of_ana {ctx : Noun} (h7 : slot? 7 ctx = some compK) {env : CallEnv} {CODE COLE JH : Noun}
    (hcode : slot? 52 ctx = some CODE) (hana : CodeAna CODE)
    (he : EnvFrom env CODE COLE) (hcl : slot? 6846 ctx = some COLE)
    (hjh : slot? 54 ctx = some JH) {R : GenRest → Prop} {x0 : GenRest} (ms : Option Nomm) (p q : Nomm) (b0 : Bell)
    (k : Option Noun)
    (hb : (∃ c, codeOf CODE b0 = some c) ∧ RingAtG COLE JH b0 ∧ env.ring b0 = ringOf COLE b0)
    (hk : (∀ c d, k ≠ some (C c d)) → ∃ nb, env.need b0 = some nb ∧ CallAt env R ctx x0 b0 nb)
    (hcp : CallCode CODE env p) (hcq : CallCode CODE env q) (hsf : ∀ nb, SoundFarRet (made p ms) nb CODE) :
    CallOkTG env CODE ctx (EnvE env R x0) (ExtE (EnvE env R x0)) ms p q b0 k := by
  obtain ⟨⟨c, hc⟩, hrg, hre⟩ := hb
  obtain ⟨hcd, hcod⟩ := codePure_of he hc
  have hra := rinAt_of_ringAtG hcl hjh hrg
  rw [← hre] at hra
  have hro : RinOk (env.ring b0) := by rw [hre]; exact hrg.2.1
  obtain ⟨V, hg⟩ := entry_of_codeOf hc
  have hsb := sofBell_code hana hg
  by_cases hkc : ∃ c d, k = some (C c d)
  · obtain ⟨c, d, rfl⟩ := hkc
    exact callOkTG_of_E (nb := NeedOrd.this) h7 hcd hcod hro hra (fun e => by cases e)
      (fun h => absurd rfl (h c d))
  · have hk' : ∀ c d, k ≠ some (C c d) := fun c d e => hkc ⟨c, d, e⟩
    obtain ⟨nb, hnb, hca⟩ := hk hk'
    exact callOkTG_of_E h7 hcd hcod hro hra
      (fun e x => sof_pushG h7 hcode env ms p q b0 nb x _ hcp hcq (hsf nb) (needSoftRet_of nb (env.sure b0) hsb.2))
      (fun _ => ⟨hnb, hca⟩)

/-- **`HintCallsM` at either `mono` from the callees' facts, the per-call step a hypothesis**
(K21: one recursion over `mo`, any `E`, `Y`).  `F` holds at every callee of `hintBells` (it gives a
code entry), `K` at every callee whose need the call reads (`hintKeyBells`); every trap of a
constant `%mean` has its code entry; `msup`, if any, has `NoAx0` and callees with code entries; at
`mono` `|` every `%mean` has a constant and every direct call has a per-call fact `Q` (`HintAll`;
K25: `Q` is free, `HintNoSoft` is the instance "`sof` false at a call with no memo key"; at `|`
neither that nor the constant of a `%mean` is derivable).  The step `hstep` gets, for a direct
call, `F` and `K` of its callee, the code entries of the calls of both parts, `+sound-far`
returning on the hinted subject formula (from `CodeAna`), and at `|` the fact `Q` of the call.  At `&` on `EnvE` the step is
`callOkTG_of_ana` (the old statement of this lemma); at `|` on a nomm with no direct call it is
vacuous (`oneRunS_of_noCall`, through `oneRunS_of_step`, `CompSccOfSoftOneRun.lean`). -/
theorem hintCallsM_of_E {ctx : Noun} {mo : Bool} {env : CallEnv} {CODE : Noun} (hana : CodeAna CODE)
    {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} {F K : Bell → Prop}
    {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    (hF : ∀ b, F b → ∃ c, codeOf CODE b = some c)
    (hstep : ∀ (ms : Option Nomm) (p q : Nomm) (b : Bell) (k : Option Noun), F b →
      ((∀ c d, k ≠ some (C c d)) → K b) → CallCode CODE env p → CallCode CODE env q →
      (∀ nb, SoundFarRet (made p ms) nb CODE) →
      (mo = false → Q ms p q b k) →
      CallOkMo mo env CODE ctx E Y ms p q b k) :
    ∀ (ms : Option Nomm) (n : Nomm), HintOkM n = true →
      (∀ b ∈ hintBells n, F b) → (∀ b ∈ meanBells n, CodePure CODE env b) → (∀ b ∈ hintKeyBells n, K b) →
      (∀ m, ms = some m → Bake.NoAx0 m ∧ ∀ b ∈ hintBells m, ∃ c, codeOf CODE b = some c) →
      (mo = false → HintAll Q (fun b k => (meanKonst env b k).isSome = true) ms n) →
      HintCallsM mo env CODE ctx E Y ms n
  | ms, Nomm.cons p q, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2)⟩
  | _, Nomm.n0 _, _, _, _, _, _, _ => trivial
  | _, Nomm.n1 _, _, _, _, _, _, _ => trivial
  | ms, Nomm.n2 p q Option.none, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2)⟩
  | ms, Nomm.n2 p q (some (b0, k)), hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_cons, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    have P := hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inr (Or.inl h)))
      (fun b h => hm b (Or.inl h)) (fun b h => hk b (Or.inr (Or.inl h))) hms (fun e => (hns e).2.1)
    have Q := hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr (Or.inr h)))
      (fun b h => hm b (Or.inr h)) (fun b h => hk b (Or.inr (Or.inr h))) hms (fun e => (hns e).2.2)
    have ent : ∀ b, (∃ c, codeOf CODE b = some c) → ∃ m, nommOf CODE b = some m := fun b ⟨c, hc⟩ => by
      obtain ⟨V, hg⟩ := entry_of_codeOf hc
      exact (sofBell_code hana hg).1
    have hsf : ∀ nb, SoundFarRet (made p ms) nb CODE := fun nb => by
      rcases made_cases p ms with e | ⟨m, rfl, e⟩
      · rw [e]
        exact soundFarRet_of (sfClosed_of_table (sfTable_code hana) 3 p (sfNoAx0_of_noAx0 p (noAx0_of_hintM p hn.1))
          fun b mem => ent b (hF b (hb b (Or.inr (Or.inl (sfBells_hint p b mem)))))) nb
      · rw [e]
        exact soundFarRet_of (sfClosed_of_table (sfTable_code hana) 3 m (sfNoAx0_of_noAx0 m (hms m rfl).1)
          fun b mem => ent b ((hms m rfl).2 b (sfBells_hint m b mem))) nb
    exact ⟨hstep ms p q b0 k (hb b0 (Or.inl rfl))
        (fun hk' => hk b0 (Or.inl (by rw [keyHead_of_ne hk']; exact List.mem_singleton_self _)))
        (callCode_of_hintM (ctx := ctx) p hn.1 ms P) (callCode_of_hintM (ctx := ctx) q hn.2 ms Q) hsf
        (fun e => (hns e).1), P, Q⟩
  | ms, Nomm.n3 p, hn, hb, hm, hk, hms, hns => hintCallsM_of_E hana hF hstep ms p hn hb hm hk hms hns
  | ms, Nomm.n4 p, hn, hb, hm, hk, hms, hns => hintCallsM_of_E hana hF hstep ms p hn hb hm hk hms hns
  | ms, Nomm.n5 p q, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2)⟩
  | ms, Nomm.n6 p q r, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms p hn.1.1 (fun b h => hb b (Or.inl (Or.inl h)))
        (fun b h => hm b (Or.inl (Or.inl h))) (fun b h => hk b (Or.inl (Or.inl h))) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.1.2 (fun b h => hb b (Or.inl (Or.inr h)))
        (fun b h => hm b (Or.inl (Or.inr h))) (fun b h => hk b (Or.inl (Or.inr h))) hms (fun e => (hns e).2.1),
      hintCallsM_of_E hana hF hstep ms r hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2.2)⟩
  | ms, Nomm.n7 p q, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep (some p) q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) (fun m e => by cases e; exact ⟨noAx0_of_hintM p hn.1, fun b h => hF b (hb b (Or.inl h))⟩) (fun e => (hns e).2)⟩
  | ms, Nomm.n10 _ v q, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms v hn.1.2 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2)⟩
  | ms, Nomm.n11s _ q _, hn, hb, hm, hk, hms, hns => hintCallsM_of_E hana hF hstep ms q hn hb hm hk hms hns
  | ms, Nomm.n11d _ hh q _, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms hh hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2)⟩
  | ms, Nomm.n12 p q, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inl h)) (fun b h => hm b (Or.inl h))
        (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h)) (fun b h => hm b (Or.inr h))
        (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2)⟩
  | ms, Nomm.mean p b0 q _ k, hn, hb, hm, hk, hms, hns => by
    simp only [HintOkM, Bool.and_eq_true] at hn; simp only [HintAll] at hns
    simp only [hintBells, List.mem_append] at hb; simp only [meanBells, List.mem_append] at hm
    simp only [hintKeyBells, List.mem_append] at hk
    exact ⟨⟨fun hks => hm b0 (Or.inl (by simp [hks])), fun e => (hns e).1⟩,
      hintCallsM_of_E hana hF hstep ms p hn.1 (fun b h => hb b (Or.inl h))
        (fun b h => hm b (Or.inr (Or.inl h))) (fun b h => hk b (Or.inl h)) hms (fun e => (hns e).2.1),
      hintCallsM_of_E hana hF hstep ms q hn.2 (fun b h => hb b (Or.inr h))
        (fun b h => hm b (Or.inr (Or.inr h))) (fun b h => hk b (Or.inr h)) hms (fun e => (hns e).2.2)⟩

/-! ## The hinted gate with the misses discharged -/

/-- **The gate of `+compile-unary` at a hinted key, OVER THE KIND** (track K58: `cu_gate_hint_sccDS`
with the kind `MO0 : μ` of a `NestKind` in the place of the `mono.cache` noun; see
`cu_gate_dir_kind`): `hD0` the kind's `dec` of the cache after `+compile-scc-in`, `hkl` the kind's
leaf of every callee of `D`, and the cache the gate returns has the kind's `dec`. -/
theorem cu_gate_hint_kind (FUNC SCC CODE JETS CALLS JH CACHE NM CA V COLE SC0 : Noun) {μ : Type} [NestKind μ] (MO0 : μ)
    (env : CallEnv)
    (inl : Noun → Option Nomm) (n : Nomm) (ht : Noun → Nat) (D : Bell → Prop)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcl : slot? 190 (C JETS CALLS) = some COLE)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE (C JETS CALLS) JH CACHE)) cuCsi = some (C NM CA))
    (hE0 : AgreeE env (cuRest CA)) (hR0 : RK SC0 inl (cuRest CA)) (hD0 : NestKind.dec MO0 CA)
    (hn : HintOkM n = true) (he : EnvFrom env CODE COLE)
    (hcr : ∀ b ∈ hintBells n, (∃ c, codeOf CODE b = some c) ∧ RingAtG COLE JH b ∧ env.ring b = ringOf COLE b)
    (hmean : ∀ b ∈ meanBells n, ∃ c, codeOf CODE b = some c) (hana : CodeAna CODE)
    (hsg : SccsGood SC0) (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v)
    (hht : HtScc SC0 ht) (hT : ∀ b, D b → CalleeHSDS env SC0 MO0 CODE JETS CALLS JH inl ht D b)
    (hkl : ∀ b, D b → KindLeafAt MO0 env SC0 CODE JETS CALLS JH inl (Above ht (ht b.toNoun)) b)
    (hcal : ∀ b ∈ hintKeyBells n, AnyCalleeH env SCC D (cuCtx FUNC SCC CODE (C JETS CALLS) JH NM) (cuRest CA) b) :
    ∃ CA', Ext (cuRest CA) (cuRest CA') ∧ AgreeE env (cuRest CA') ∧ RK SC0 inl (cuRest CA') ∧ NestKind.dec MO0 CA' ∧
      nock (C cuGB (C (cuSam FUNC SCC CODE (C JETS CALLS) JH CACHE) compK)) cuGB
        = (finishLUR (S := CSet) (Map := TreapMap mugF) (runLCHR env (sfSnd CODE) true Option.none) n).map
            fun st => C (C st.toNoun NM) CA' := by
  have h7 : slot? 7 (cuCtx FUNC SCC CODE (C JETS CALLS) JH NM) = some compK := rfl
  have hcode : slot? 52 (cuCtx FUNC SCC CODE (C JETS CALLS) JH NM) = some CODE := by simp [cuCtx, nock_exec]
  have hd := hintCallsM_of_E (mo := true) hana (Q := fun _ _ _ _ _ => True)
    (F := fun b => (∃ c, codeOf CODE b = some c) ∧ RingAtG COLE JH b ∧ env.ring b = ringOf COLE b)
    (K := fun b => ∃ nb, env.need b = some nb ∧ CallAt env (RKD SC0 MO0 inl (fun _ => False))
      (cuCtx FUNC SCC CODE (C JETS CALLS) JH NM) (cuRest CA) b nb)
    (fun b h => h.1)
    (fun ms p q b k hb hk hcp hcq hsf _ => callOkTG_of_ana h7 hcode hana he (cuCtx_cole hcl)
      (cuCtx_hot FUNC SCC CODE (C JETS CALLS) JH NM) ms p q b k hb hk hcp hcq hsf)
    Option.none n hn hcr (fun b hb => by obtain ⟨c, hc⟩ := hmean b hb; exact (codePure_of he hc).1)
    (fun b hb => by
      rcases hcal b hb with ⟨nb, hnb, hr, hs⟩ | ⟨hout, hD, nb, hnb⟩
      · exact ⟨nb, hnb, Or.inl ⟨hr, hs⟩⟩
      · exact ⟨nb, hnb, Or.inr ⟨SCC, by simp [cuCtx, nock_exec], hout,
          calleeCompiled_heights0DS hsg hcj hht (fun b' hD' => calleeH_of_SDS hana hsg hht (hT b' hD')) hkl hD
            (ctxK_cu _ _ _ _ _ _ _) hnb⟩⟩)
    (fun m e => by cases e) (fun e => by cases e)
  have hE : EnvE env (RKD SC0 MO0 inl (fun _ => False)) (cuRest CA) (cuRest CA) :=
    ⟨hE0, ext_refl _, rKP_empty.2 hR0, hD0⟩
  obtain ⟨x', ⟨hext, hEE⟩, h⟩ := cu_gate_hintM FUNC SCC CODE (C JETS CALLS) JH CACHE NM CA V env n hgot hv hcsi
    (EnvE env (RKD SC0 MO0 inl (fun _ => False)) (cuRest CA)) (ExtE _) (yOk_extE _) hE hn hana hd
  have hx := ext_cuRest hext
  have hE' := hEE hE
  rw [hx] at hE' hext
  exact ⟨x'.cache, hext, hE'.1, rKP_empty.1 hE'.2.2.1, hE'.2.2.2, h⟩

/-- **The gate of `+compile-unary` at a hinted key with the misses discharged, through rings** (the
hinted twin of `cu_gate_dir_sccDS`): against `finishLUR (runLCHR env (sfSnd CODE) true ~) n`, the
callees' rings by their facts (`RingAtG` at every callee of `hintBells`), the misses by the table of
callees (`CalleeHSDS`) and `AnyCalleeH` of the callees whose need the call reads (`hintKeyBells`). -/
theorem cu_gate_hint_sccDS (FUNC SCC CODE JETS CALLS JH CACHE NM CA V COLE SC0 MO0 : Noun) (env : CallEnv)
    (inl : Noun → Option Nomm) (n : Nomm) (ht : Noun → Nat) (D : Bell → Prop)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcl : slot? 190 (C JETS CALLS) = some COLE)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE (C JETS CALLS) JH CACHE)) cuCsi = some (C NM CA))
    (hE0 : AgreeE env (cuRest CA)) (hR0 : RK SC0 inl (cuRest CA)) (hD0 : CacheDec MO0 CA)
    (hn : HintOkM n = true) (he : EnvFrom env CODE COLE)
    (hcr : ∀ b ∈ hintBells n, (∃ c, codeOf CODE b = some c) ∧ RingAtG COLE JH b ∧ env.ring b = ringOf COLE b)
    (hmean : ∀ b ∈ meanBells n, ∃ c, codeOf CODE b = some c) (hana : CodeAna CODE)
    (hsg : SccsGood SC0) (hcj : IsMap mugF CALLS ∧ ∀ k v, Get CALLS k v → IsSet mugF v)
    (hht : HtScc SC0 ht) (hT : ∀ b, D b → CalleeHSDS env SC0 MO0 CODE JETS CALLS JH inl ht D b)
    (hcal : ∀ b ∈ hintKeyBells n, AnyCalleeH env SCC D (cuCtx FUNC SCC CODE (C JETS CALLS) JH NM) (cuRest CA) b) :
    ∃ CA', Ext (cuRest CA) (cuRest CA') ∧ AgreeE env (cuRest CA') ∧ RK SC0 inl (cuRest CA') ∧ CacheDec MO0 CA' ∧
      nock (C cuGB (C (cuSam FUNC SCC CODE (C JETS CALLS) JH CACHE) compK)) cuGB
        = (finishLUR (S := CSet) (Map := TreapMap mugF) (runLCHR env (sfSnd CODE) true Option.none) n).map
            fun st => C (C st.toNoun NM) CA' :=
  cu_gate_hint_kind FUNC SCC CODE JETS CALLS JH CACHE NM CA V COLE SC0 MO0 env inl n ht D hgot hv hcl hcsi hE0 hR0 hD0
    hn he hcr hmean hana hsg hcj hht hT (fun _ _ => kindLeafAt_noun) hcal

end Compiler
end Formalization
