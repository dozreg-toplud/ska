import lemmas.Compiler.SkaPokeTop
import lemmas.Compiler.AnaRestSccsM

/-!
# (SP-REST) from the link of `+bake-graph` alone (track ANA, run two, 2026-12-24)

`Top.SpRestPays` (`SkaPokeTop.lean`) is the one-way link of the baking half `spRest` of `+ska-poke` against the
model's scan `scanX`.  Its parts (`AnaRest.lean`, `spRest_of_parts`): `BakeLinkAt` (pushes 0 to 6, track BAKE),
`NewCodeLinkAt` (push 7, `newCodeLinkAt`, run one), `LoopLinkAt` (pushes 8 and 9, `loopLinkAt`), `TailLinkAt`
(pushes 10 to 13 and the end, `tailLinkAt`).  Here they are put together:

* `mem_newPairs_flop`, **`gas_flop`**: the jug of the new registrations is the same from `new.regs` and from its
  flop (the pill builds `new-cores` from `new.regs`; the top's `pendFull` reads the product `(flop new.regs)`);
* **`spRest_core`**: `spRest` on its subject, from `BakeLinkAt` and the model's `bakeGraph`, `newSccs`, `sccLoopT`
  and `coleUpdate` returning;
* `BakePays`: the statement of track BAKE's `bakeLinkAt` (its file is on BAKE's branch), with the environment of
  `+bake-graph` of the scan as `pokeE` (BAKE's `bakeE`);
* **`spRestPays_of_bake : BakePays → Top.SpRestPays`**: the scan `scanX` unfolded into its four results, the
  subject `spAfter Regs.toNoun ..` identified with the noun-regs subject of the parts, the product with the
  bridge's `longNoun` of the state the scan writes;
* **`fullTop_of_bake`**: the top from (BAKE) and the three hypotheses of `Link.fullTopD`.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option maxRecDepth 100000

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Jug
open SkaModel.Frame

/-! ## The jug of the new registrations does not read their order -/

theorem mem_newPairs_flop : ∀ (n acc : Noun), NewTri n →
    ∀ p, p ∈ newPairs (flopN n acc) ↔ p ∈ newPairs n ∨ p ∈ newPairs acc
  | Noun.atom _, acc, _, p => by
    show p ∈ newPairs acc ↔ p ∈ ([] : List (Noun × Noun)) ∨ p ∈ newPairs acc
    simp
  | Noun.cell (Noun.cell pax (Noun.cell tem clue)) t, acc, h, p => by
    simp only [NewTri] at h
    have ih := mem_newPairs_flop t (C (C pax (C tem clue)) acc) h p
    show p ∈ newPairs (flopN t (C (C pax (C tem clue)) acc)) ↔ p ∈ (pax, tem) :: newPairs t ∨ p ∈ newPairs acc
    rw [ih]
    show p ∈ newPairs t ∨ p ∈ (pax, tem) :: newPairs acc ↔ _
    simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1
    · rintro ((h1 | h1) | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
  | Noun.cell (Noun.atom _) _, _, h, _ => by simp only [NewTri] at h
  | Noun.cell (Noun.cell _ (Noun.atom _)) _, _, h, _ => by simp only [NewTri] at h

theorem noEmp_gasA : ∀ (l : List (Noun × Noun)) (a : FinMap Noun (FinMap Noun Unit)),
    Link.Fast.NoEmp a → Link.Fast.NoEmp (gasJu a l)
  | [], _, h => h
  | p :: l, a, h => noEmp_gasA l (putJu a p.1 p.2) (Link.Fast.noEmp_putJu h p.1 p.2)

/-- **The jug of the new registrations from `(flop new.regs)` is the one from `new.regs`.** -/
theorem gas_flop (nw : Noun) (h : NewTri nw) :
    gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs (flopN nw (A 0))) =
      gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs nw) := by
  apply Link.Fast.jug_ext (noEmp_gasA _ _ Link.Fast.noEmp_empty) (noEmp_gasA _ _ Link.Fast.noEmp_empty)
  intro k v
  rw [memJu_gasJu, memJu_gasJu, mem_newPairs_flop nw (A 0) h]
  show _ ∨ ((k, v) ∈ newPairs nw ∨ (k, v) ∈ ([] : List (Noun × Noun))) ↔ _
  simp

/-! ## `spRest` from its parts, on the model's results -/

/-- **`spRest` on its subject**, from `BakeLinkAt` and the model's results: the bake `bg`, the list `sccs` of
`+tarjan`, the flags `fl'` of the SCC loop and the rings `cole'` of `+ska-cole-update`. -/
theorem spRest_core (root : Ident) (pend : Noun) (reg0 : Regs) (cole cole' : FinMap Bell Noun)
    (flags fl' : FinMap Bell (Bool × Bool)) (code : FinMap Bell (VarEntry FinMap))
    (vars : FinMap Bell (FinMap Bell Unit)) (gr1 : Callgraph FinMap)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs)
    (E : BEnv FinMap) (m : Nat) (bg : FinMap Bell (VarEntry FinMap) × FinMap Bell (FinMap Bell Unit))
    (sccs : List (FinMap Bell Unit))
    (hj : JugOK pend) (hR : RGN ra.2.2.2.2) (hT : NewTri ra.2.2.2.2.new)
    (hF0 : ∀ c, FinMap.get code c = none → Treap.get flags c = none)
    (hFt : ∀ c e, FinMap.get code c = some e → ∃ p, Treap.get flags c = some p)
    (hcole : ∀ b g, Treap.get cole b = some g → ∃ e, Treap.get code b = some e)
    (hbg : bakeGraph E m = some bg)
    (hB : BakeLinkAt root reg0.root reg0.core reg0.batt reg0.arms
      (C pend (C (FinMap.toNoun (fun x => x) cole) (backNoun cole)))
      (codeNoun (tabFlags fun c => Treap.get flags c) code) (code.toNoun fun e => FinMap.setNoun e.calls)
      (vars.toNoun FinMap.setNoun) (code.toNoun fun e => e.seek.toNoun) (A 0)
      (gr1, ra.2.2.2.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) E m)
    (hs : newSccs (newCode code bg.1) = some sccs)
    (hl : sccLoopT (realOf (addCode code (newCode code bg.1))) flags sccs = some fl')
    (hc : coleUpdate ra.2.2.2.2.core ra.2.2.2.2.arms (fun _ _ => false)
      ((Treap.rap (newCode code bg.1)).map fun p => (p.1, p.2.seek)) cole = some cole') :
    nock (srS0 root reg0.root reg0.core reg0.batt reg0.arms
        (C pend (C (FinMap.toNoun (fun x => x) cole) (backNoun cole)))
        (codeNoun (tabFlags fun c => Treap.get flags c) code) (code.toNoun fun e => FinMap.setNoun e.calls)
        (vars.toNoun FinMap.setNoun) (code.toNoun fun e => e.seek.toNoun) (A 0)
        (gr1, ra.2.2.2.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)) spRest =
      some (C (C (srRootN root (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)) (flopN ra.2.2.2.2.new (A 0)))
        (C (C ra.2.2.2.2.root (C ra.2.2.2.2.core (C ra.2.2.2.2.batt (C ra.2.2.2.2.arms
            (C (jugNoun (uniJu (jugOf pend)
              (gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs ra.2.2.2.2.new))))
            (C (FinMap.toNoun (fun x => x) cole') (backNoun cole')))))))
          (C (memoNoun ra.2.2.1)
            (C (codeNoun (tabFlags fun c => Treap.get fl' c) (addCode code (newCode code bg.1)))
              (C ((addCode code (newCode code bg.1)).toNoun fun e => FinMap.setNoun e.calls)
                (C (bg.2.toNoun FinMap.setNoun)
                  ((addCode code (newCode code bg.1)).toNoun fun e => e.seek.toNoun))))))) :=
  spRest_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ (tabFlags fun c => Treap.get fl' c) E m code bg _ _ hbg hB
    (newCodeLinkAt _ _ _ _ _ _ _ _ _ _ _ _ (tabFlags fun c => Treap.get flags c) code bg.1
      (bg.2.toNoun FinMap.setNoun))
    (loopLinkAt _ _ _ _ _ _ _ _ _ _ _ _ code bg.1 (bg.2.toNoun FinMap.setNoun) flags fl' sccs hF0 hFt hs hl)
    (tailLinkAt root reg0.root reg0.core reg0.batt reg0.arms pend _ _ cole cole' gr1 ra.2.2.2.2 _ _ code bg.1
      (bg.2.toNoun FinMap.setNoun) hR hT hj hcole hc)

/-! ## (SP-REST) from (BAKE) -/

/-- The environment of `+bake-graph` in the scan of a `%full` poke (track BAKE's `bakeE`). -/
noncomputable abbrev pokeE (st : SX) (sub f₁ f₂ : Noun)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs) : BEnv FinMap :=
  pokeEnv (jetX XN st.hot st.jets (pokeDat ra.2.1 ra.2.2.1) ra.2.2.2.2) true false st.long.vars
    (fullRoot sub f₁ f₂) ra.2.1 ra.2.2.1 ra.2.2.2.1

/-- **(BAKE)**: the statement of track BAKE's `bakeLinkAt` (pushes 0 to 6 of `spRest`: the gates `dat` and
`jetted`, the root bell and `+bake-graph`), under `InvP` and the analysis returning. -/
def BakePays : Prop :=
  ∀ (st : SX) (pend sub f₁ f₂ codeN callsN seekN : Noun) (n : Nat) (gr : Callgraph FinMap × Regs)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs),
    InvP st →
    Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr →
    Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra →
    BakeLinkAt (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
      (jRestN st.jets pend) codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN (A 0)
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)
      (pokeE st sub f₁ f₂ ra) (bakeFuel (pokeE st sub f₁ f₂ ra))

set_option maxHeartbeats 2000000 in
/-- **(SP-REST) from (BAKE)**: the link of the baking half of `+ska-poke`, with the link of `+bake-graph` as the
one hypothesis. -/
theorem spRestPays_of_bake (hB : BakePays) : SpRestPays := by
  intro st pend sub f₁ f₂ n gr ra res hj hok hinv hgr hra hs
  have hreg : ra.2.2.2.2 = gr.2 := by
    have h := hra
    unfold Ana.skaPoke at h
    rw [hgr, Option.bind_some] at h
    obtain ⟨pruned, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rd, -, h⟩ := Option.map_eq_some_iff.1 h
    rw [← h]
  obtain ⟨gr1, gr2⟩ := gr
  have hreg' : ra.2.2.2.2 = gr2 := hreg
  subst hreg'
  obtain ⟨hR, hT⟩ := tri_ana hinv rfl hra
  unfold scanX at hs
  obtain ⟨rb, hrb, hs⟩ := Option.bind_eq_some_iff.1 hs
  unfold skaPokeB at hrb
  rw [hra, Option.bind_some] at hrb
  obtain ⟨bg, hbg, hrb⟩ := Option.map_eq_some_iff.1 hrb
  subst hrb
  obtain ⟨sccs, hsc, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨fl', hfl, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨cole', hco, hres⟩ := Option.map_eq_some_iff.1 hs
  subst hres
  have hadd := newCodeOf_add st.long.code bg.1
  have hsc' : newSccs (newCode st.long.code bg.1) = some sccs := by
    rw [← hadd]
    exact hsc
  have hco' : coleUpdate ra.2.2.2.2.core ra.2.2.2.2.arms (fun _ _ => false)
      ((Treap.rap (newCode st.long.code bg.1)).map fun p => (p.1, p.2.seek)) st.jets.cole = some cole' := by
    rw [← hadd]
    exact hco
  have hF0 : ∀ c, FinMap.get st.long.code c = none → Treap.get st.jets.flags c = none := by
    intro c hc
    cases hf : Treap.get st.jets.flags c with
    | none => rfl
    | some p =>
      obtain ⟨e, he⟩ := hok.flagsIn c p hf
      rw [show Treap.get st.long.code c = none from hc] at he
      cases he
  have hcore := spRest_core (fullRoot sub f₁ f₂) pend st.jets.reg st.jets.cole cole' st.jets.flags fl' st.long.code
    st.long.vars gr1 ra (pokeE st sub f₁ f₂ ra) (bakeFuel (pokeE st sub f₁ f₂ ra)) bg sccs hj hR hT hF0 hok.flagsOn
    hok.coleIn hbg (hB st pend sub f₁ f₂ _ _ _ n (gr1, ra.2.2.2.2) ra hinv hgr hra) hsc' hfl hco'
  have esub : spAfter Total.Regs.toNoun (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt
      st.jets.reg.arms (jRestN st.jets pend) (lonRestN st.long st.jets) (A 0) (gr1, ra.2.2.2.2) ra =
      srS0 (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
        (C pend (C (FinMap.toNoun (fun x => x) st.jets.cole) (backNoun st.jets.cole)))
        (codeNoun (tabFlags fun c => Treap.get st.jets.flags c) st.long.code)
        (st.long.code.toNoun fun e => FinMap.setNoun e.calls) (st.long.vars.toNoun FinMap.setNoun)
        (st.long.code.toNoun fun e => e.seek.toNoun) (A 0)
        (gr1, ra.2.2.2.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) := by
    rw [tabFlags_eq]
    rfl
  rw [esub, hcore, tabFlags_eq, ← gas_flop _ hT]
  rfl

/-- **The top from (BAKE)**: `Ska.Full` from the link of `+bake-graph` and the three hypotheses of
`Link.fullTopD`. -/
theorem fullTop_of_bake (hB : BakePays) (hT : Formalization.Link.MonoTrapL) (hN : Formalization.Link.NaryBodyL)
    (hC : Formalization.Link.Fast.OptCoreOK) : Formalization.Ska.Full :=
  fullTopE (spRestPays_of_bake hB) hT hN hC

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.gas_flop
#print axioms Formalization.Compiler.AnaR.spRest_core
#print axioms Formalization.Compiler.AnaR.spRestPays_of_bake
#print axioms Formalization.Compiler.AnaR.fullTop_of_bake
