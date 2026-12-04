import lemmas.Compiler.CompInlinedL3

/-!
# `+inlined`: the gate `hot` (track Q)

```hoon
=/  hot
  |=  c=bell
  ^-  ?
  ?=(^ (biff (~(get by call.cole.jets.long-ska) c) ~(get by jets-hot)))
```

`call.cole.jets.long-ska` is axis `126` of `jets.long-ska`.  `hotOf CALL JH c`
reads the ring of `c` in `CALL` and whether `jets-hot` has a driver for it.
`hotN_of`: the gate `hot` answers `hotOf` (`HotN`) on every gate core, when
the two maps are maps.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.Glue

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The test of the gate `hot` on the nouns: `c` has a ring in `CALL` and the
ring has a driver in `JH`. -/
def hotOf (CALL JH : Noun) (c : Bell) : Bool :=
  match getF mugF c.toNoun CALL with
  | some (.cell _ u) =>
    match getF mugF u JH with
    | some (.cell _ _) => true
    | _ => false
  | _ => false

/-- **The gate `hot` is `hotOf`.** -/
theorem hotN_of {CODE JETS CALLS CALL JH : Noun} (hc : slot? 126 JETS = some CALL) (h1 : IsMap mugF CALL)
    (h2 : IsMap mugF JH) : HotN (C CODE (C JETS CALLS)) JH (hotOf CALL JH) := by
  intro c B CA
  have hL := compK_layer2
  have hgc : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hb : inlHB = (slot? 29 inlHot).getD (A 0) := rfl
  have hHB : inlHB = C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 0x1fabe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1014))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2)))) := by
    kernel_rfl
  rw [hHB]
  obtain ⟨j1, j2, rfl⟩ : ∃ a b, JETS = C a b := by
    cases JETS with
    | atom _ => simp [nock_exec] at hc
    | cell a b => exact ⟨a, b, rfl⟩
  simp only [nock_exec] at hc
  rcases inl_getF_cases (k := c.toNoun) h1 with hg | ⟨u, hg⟩
  · have hG := get_gate layer2 hgc c.toNoun CALL _ hg
    have hv : hotOf CALL JH c = false := by simp [hotOf, hg]
    rw [hv]
    generalize compK = KC at hL ⊢
    simp [nock_exec, hL, biff.arm_at, biff_arm, by.arm_at, by_arm, by.get.arm_at, get_arm, hc, hG, loob]
  · have hG := get_gate layer2 hgc c.toNoun CALL _ hg
    rcases inl_getF_cases (k := u) h2 with hg2 | ⟨w, hg2⟩
    · have hG2 := get_gate layer2 hgc u JH _ hg2
      have hv : hotOf CALL JH c = false := by simp [hotOf, hg, hg2]
      rw [hv]
      generalize compK = KC at hL ⊢
      simp [nock_exec, hL, biff.arm_at, biff_arm, by.arm_at, by_arm, by.get.arm_at, get_arm, hc, hG, hG2, loob]
    · have hG2 := get_gate layer2 hgc u JH _ hg2
      have hv : hotOf CALL JH c = true := by simp [hotOf, hg, hg2]
      rw [hv]
      generalize compK = KC at hL ⊢
      simp [nock_exec, hL, biff.arm_at, biff_arm, by.arm_at, by_arm, by.get.arm_at, get_arm, hc, hG, hG2, loob]

/-! ## The whole: the pill half of `InlPill`, on the nouns -/

/-- An empty `inl.cache` is coherent. -/
theorem inlCoh_empty {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {hot single : Bell → Bool}
    {Q : Noun → Prop} {C1 C2 C3 SURE : Noun} (hq : Q C3) :
    InlCoh code calls hot single Q (cacheN C1 C2 C3 (A 0) SURE) :=
  ⟨C1, C2, C3, A 0, SURE, rfl, trivial, hq, IsMap.nil, fun b v h => by simp [getF] at h⟩

/-- **The pill's `+inlined` is `inlinedM`** (the pill half of `InlPill`, on
the nouns of one call): on a cache with `InlCoh`, whenever `inlinedM` with
`hot := hotOf CALL JH` returns `m` at some fuel, the gate (the slot
`inlBody` of `CompMember.lean`) returns `m` and a cache with `InlCoh`,
at every predicate `F` of the fields `nary`, `mono`, `sure` (K16: the gate writes only `inl`
and, through `+scc-of`, `sccs`; `inl_pill_keep` is the instance that names the kept fields).
Hypotheses: `code.long-ska` holds `code` (`CodeN`), `calls.long-ska`
answers `calls c c` (`CallsN`), `call.cole.jets.long-ska` (`CALL`) and
`jets-hot` are maps, and `+scc-of` answers `single` under an invariant `Q`
of `sccs` (`SccQ`). -/
theorem inl_pill_gate {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {Q : Noun → Prop} {F : Noun → Noun → Noun → Prop} {D : Bell → Prop} {CODE JETS CALLS CALL JH CA : Noun}
    (hcode : CodeN CODE code) (hcalls : CallsN CALLS calls) (hc : slot? 126 JETS = some CALL)
    (h1 : IsMap mugF CALL) (h2 : IsMap mugF JH) (hQ : SccQ CALLS single Q D)
    (hD : ∀ b nb, D b → code b = some nb → ∀ c ∈ callBells nb, D c)
    (hI : InlCoh code calls (hotOf CALL JH) single Q CA F) {fuel : Nat} {b : Bell} {m : Nomm} (hb : D b)
    (hm : inlinedM code calls (hotOf CALL JH) single fuel b = some m) :
    ∃ CA', InlCoh code calls (hotOf CALL JH) single Q CA' F ∧
      nock (C inlBody (C (C b.toNoun (C (C CODE (C JETS CALLS)) (C JH CA))) compK)) inlBody
        = some (C m.toNoun CA') := by
  rw [inlBody_eq]
  exact inl_gate_fuel hcode (hotN_of hc h1 h2) hcalls hQ hD fuel CA b m hI hb hm

/-- **Which cache fields `+inlined` keeps** (K16, read from the Hoon and proved of the pill): on
a cache `[NR MO SC INL SU]` with `InlCoh`, the gate returns `m` and `[NR MO SC' INL' SU]`: `nary`,
`mono` and `sure` are the same nouns, `sccs` is some `SC'` with the invariant `Q` (`+scc-of`
may add entries), and `inl` some `INL'`, with `InlCoh` again.  (`inl_pill_gate` at
`F := (· = NR ∧ · = MO ∧ · = SU)`.) -/
theorem inl_pill_keep {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {Q : Noun → Prop} {D : Bell → Prop} {CODE JETS CALLS CALL JH NR MO SC INL SU : Noun}
    (hcode : CodeN CODE code) (hcalls : CallsN CALLS calls) (hc : slot? 126 JETS = some CALL)
    (h1 : IsMap mugF CALL) (h2 : IsMap mugF JH) (hQ : SccQ CALLS single Q D)
    (hD : ∀ b nb, D b → code b = some nb → ∀ c ∈ callBells nb, D c)
    (hI : InlCoh code calls (hotOf CALL JH) single Q (cacheN NR MO SC INL SU)) {fuel : Nat} {b : Bell} {m : Nomm}
    (hb : D b) (hm : inlinedM code calls (hotOf CALL JH) single fuel b = some m) :
    ∃ SC' INL', InlCoh code calls (hotOf CALL JH) single Q (cacheN NR MO SC' INL' SU) ∧
      nock (C inlBody (C (C b.toNoun (C (C CODE (C JETS CALLS)) (C JH (cacheN NR MO SC INL SU)))) compK)) inlBody
        = some (C m.toNoun (cacheN NR MO SC' INL' SU)) := by
  obtain ⟨C1, C2, C3, C4, C5, he, -, hq, hmap, hcoh⟩ := hI
  obtain ⟨CA', ⟨D1, D2, D3, D4, D5, rfl, ⟨rfl, rfl, rfl⟩, hq', hmap', hcoh'⟩, hn⟩ :=
    inl_pill_gate (F := fun a b c => a = NR ∧ b = MO ∧ c = SU) hcode hcalls hc h1 h2 hQ hD
      ⟨C1, C2, C3, C4, C5, he, by
        simp only [cacheN, Noun.cell.injEq] at he
        exact ⟨he.1.symm, he.2.1.symm, he.2.2.2.2.symm⟩, hq, hmap, hcoh⟩ hb hm
  exact ⟨D3, D4, ⟨_, _, D3, D4, _, rfl, trivial, hq', hmap', hcoh'⟩, hn⟩

/-- **`+inlined` leaves `sccs.cache` as it is when it is closed under `calls`** (K17; the
invariant is CHECKED by execution, `tools/hoon/sccsclosed.py`).  On a cache `[NR MO SC INL SU]`
with `InlCoh` whose `sccs` noun `SC` is closed under `calls` (`SccsClosed`) and answers `single`
(`SccsSingle`), at a bell `b` with an entry in `SC`, with the bells of the direct calls of the
code among `calls` (`hinfo`: `InfoCalls`): the gate returns `m` and `[NR MO SC INL' SU]`, the
SAME `sccs` noun, with `InlCoh` again.  Every `+scc-of` of the walk takes its hit branch
(`sccQ_closed`); this is `inl_pill_keep` at `Q := (· = SC)` on the domain `SccsHas SC`. -/
theorem inl_pill_closed {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH NR MO SC INL SU : Noun}
    (hcode : CodeN CODE code) (hcalls : CallsN CALLS calls) (hc : slot? 126 JETS = some CALL)
    (h1 : IsMap mugF CALL) (h2 : IsMap mugF JH) (hs : SccsSingle single SC) (hcl : SccsClosed calls SC)
    (hinfo : ∀ b nb, code b = some nb → ∀ c ∈ callBells nb, calls b c = true)
    (hI : InlCoh code calls (hotOf CALL JH) single (· = SC) (cacheN NR MO SC INL SU)) {fuel : Nat} {b : Bell}
    {m : Nomm} (hb : SccsHas SC b) (hm : inlinedM code calls (hotOf CALL JH) single fuel b = some m) :
    ∃ INL', InlCoh code calls (hotOf CALL JH) single (· = SC) (cacheN NR MO SC INL' SU) ∧
      nock (C inlBody (C (C b.toNoun (C (C CODE (C JETS CALLS)) (C JH (cacheN NR MO SC INL SU)))) compK)) inlBody
        = some (C m.toNoun (cacheN NR MO SC INL' SU)) := by
  obtain ⟨SC', INL', hI', hn⟩ := inl_pill_keep hcode hcalls hc h1 h2 (sccQ_closed (CALLS := CALLS) hs)
    (sccsHas_calls hcl hinfo) hI hb hm
  have e : SC' = SC := by
    obtain ⟨C1, C2, C3, C4, C5, he, -, hq, -, -⟩ := hI'
    simp only [cacheN, Noun.cell.injEq] at he
    rw [he.2.2.1, hq]
  subst e
  exact ⟨INL', hI', hn⟩

end Compiler
end Formalization
