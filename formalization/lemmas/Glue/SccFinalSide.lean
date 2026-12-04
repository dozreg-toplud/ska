import lemmas.Glue.SccFinalOf

/-!
# The side facts of the loop gate's sample, derived (track I14, LEDGER 10 row 17)

`LoopHyp` (`Glue/SccFinalOf.lean`) extends `LoopSide`: eighteen facts about the nouns of the sample
of `+compile-scc-in`, the configuration and the start state.  Here ALL of them are derived, at the
start state `St.empty`, with no bell in progress (`P := fun _ => False`), at the environment
`r.env` and at a rest `x` whose cache is the sample's:

* **`loopSide_of`**: `LoopSide` from
  - the sample's sets (`SCC` a set of bells, `calls` a jug),
  - the choice of the configuration (`r.scc` the `+tap:in` of `SCC`, `kids` the lists of the pill's
    `kids`, `order` the DFS, `xs.cod` the nomms of the code noun),
  - the invariant of the cache the run starts from: `AgreeIP` (no bell in progress) and the
    rest predicate `RK` (`sccs` fixed, `nary` closed under `sccs`),
  - `sccs` good, with the entry `SCC` at ONE member that misses in `nary.cache`,
  - `call.cole` a map whose rings are ring nouns, and `r.env.ring` its reading.
  Every member then misses in `nary.cache` (`members_miss`) and in `sure.cache`
  (`sure_miss_of_agree`), so the start state of the model is the empty one.

What stays a leaf of `LoopHyp` after this file: `ranked`, `loop` (the case split against the
one-bell SCC), `sweepMay`, `sweepMust`, `doneCall`, `fdata`, `nested`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **THE SIDE FACTS of the loop gate's sample**, from the invariant of the cache, the `sccs`
entry of the SCC and the rings of `call.cole`. -/
theorem loopSide_of {snd : Nomm → NeedOrd → Bool} {SCC CODE JETS CALLS JH NARY CR : Noun} {r : RealCfg} {xs : ShapeX}
    {order : List Noun} {kids : Noun → List Noun} {SC0 : Noun} {inl : Noun → Option Nomm} {x : GenRest}
    {COLE k0 : Noun}
    (hS : IsSet mugF SCC) (hbell : ∀ k ∈ tapList SCC, ∃ b' : Bell, b'.toNoun = k)
    (hcalls : IsMap mugF CALLS) (hjug : ∀ k v, Get CALLS k v → IsSet mugF v)
    (hrs : r.scc = tapList SCC) (hkids : kids = kidsL (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)))
    (hord : order = dfsOrder kids r.scc) (hcod : xs.cod = nommOf CODE)
    (hxc : x.cache = C NARY CR)
    (hA : AgreeIP r.env (fun _ => False) x) (hRK : Compiler.RK SC0 inl x)
    (hsg : SccsGood SC0) (hk0 : k0 ∈ tapList SCC) (hsc : getF mugF k0 SC0 = some (C (A 0) SCC))
    (hm0 : getF mugF k0 NARY = some (A 0))
    (hcole : slot? 190 (C JETS CALLS) = some COLE) (hcm : IsMap mugF COLE)
    (hring : r.env.ring = ringOf COLE) (hrin : ∀ b, RinOk (ringOf COLE b)) :
    LoopSide snd SCC CODE JETS CALLS JH NARY CR r xs order kids r.env SC0 inl (fun _ => False) x
      (St.empty : St Noun NeedOrd) COLE := by
  obtain ⟨hns, NR, MO, SC, INL, SU, hc, hNR, hSU, hn, hsu⟩ := hA
  have hca : C NARY CR = cacheN NR MO SC INL SU := hxc.symm.trans hc
  have e1 : NARY = NR := by
    simp only [cacheN, Noun.cell.injEq] at hca; exact hca.1
  subst e1
  have hNC : SccClosed SC0 NARY := by
    obtain ⟨NR', h2, hcl⟩ := hRK.2
    rw [hc] at h2
    have : NR' = NARY := by simpa [cacheN, nock_exec] using h2.symm
    subst this; exact hcl
  have hmiss : ∀ k ∈ tapList SCC, getF mugF k NARY = some (A 0) := members_miss hsg hsc hNC hNR hm0
  have hfresh : ∀ k ∈ tapList SCC, ∀ N u, slot? 31 x.cache = some N → getF mugF k N ≠ some (C (A 0) u) :=
    sure_miss_of_agree (env := r.env) (P := fun _ => False) (S := SCC)
      ⟨hns, NARY, MO, SC, INL, SU, hc, hNR, hSU, hn, hsu⟩ (fun _ _ h => h)
      hbell (fun N hN k hk => by
        rw [hc] at hN
        have : N = NARY := by simpa [cacheN, nock_exec] using hN.symm
        subst this; exact hmiss k hk)
  have h31 : slot? 31 (C NARY CR) = some SU := by rw [hca]; simp [cacheN, nock_exec]
  refine
    { sam := ⟨hS, hcalls, hjug, hNR⟩
      miss := ⟨k0, hk0, hm0⟩
      cfg := ⟨hrs, hkids, hord⟩
      bell := hbell
      mem := fun b hb => hrs ▸ hb
      fresh := fun b hb => hfresh b (hrs ▸ hb)
      scc := hrs
      prog := fun _ _ h => h
      envEq := rfl
      ring := fun b => by rw [hring]; exact hrin b
      cole := hcole
      coleEnv := fun b => by rw [hring]; exact cole_ringOf hcm b
      set := fun k => ?_
      code := by rw [hcod]; exact codeNomms_nommOf CODE
      cell := fun CA hq => ?_
      ml0 := fun _ => rfl
      sure0 := ⟨SU, h31, fun b hb => Or.inr ⟨rfl, ?_⟩⟩
      q0 := ⟨?_, ?_, ?_, NARY, CR, rfl, hmiss⟩ }
  · obtain ⟨t, ht, htk⟩ := hasInF_spec mugF SCC k hS
    rw [ht, hrs]
    congr 1
    cases t with
    | true => exact (decide_eq_true ((mem_tapList_set hS k).2 (htk.1 rfl))).symm
    | false =>
      refine (decide_eq_false fun hk => ?_).symm
      have := htk.2 ((mem_tapList_set hS k).1 hk)
      cases this
  · obtain ⟨hA', -, -, NR', REST, rfl, -⟩ := hq
    obtain ⟨-, NR2, MO2, SC2, INL2, SU2, hc2, hNR2, -⟩ := hA'
    have : NR' = NR2 := by
      simp only [cacheN, Noun.cell.injEq] at hc2; exact hc2.1
    subst this
    exact ⟨NR', REST, rfl, hNR2⟩
  · rcases getF_cases (k := b) hSU with h | ⟨u, h⟩
    · exact h
    · exact absurd h (hfresh b (hrs ▸ hb) SU u (by rw [hxc]; exact h31))
  · have ex : (⟨C NARY CR, x.soft, x.sofs⟩ : GenRest) = x := by
      cases x; simp only at hxc; subst hxc; rfl
    rw [ex]
    exact ⟨hns, NARY, MO, SC, INL, SU, hc, hNR, hSU, hn, fun b v hg hP => hsu b v hg fun h => h⟩
  · have ex : (⟨C NARY CR, x.soft, x.sofs⟩ : GenRest) = x := by
      cases x; simp only at hxc; subst hxc; rfl
    rw [ex]; exact ext_refl x
  · have ex : (⟨C NARY CR, x.soft, x.sofs⟩ : GenRest) = x := by
      cases x; simp only at hxc; subst hxc; rfl
    rw [ex]; exact hRK

end Glue
end SkaModel
end Formalization
