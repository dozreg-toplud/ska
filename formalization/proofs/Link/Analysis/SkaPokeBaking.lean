import proofs.Link.Analysis.SkaPokeLink
import proofs.Link.Analysis.AnaRestSccsM

/-!
# The link of the baking half of `+ska-poke`, from the link of `+bake-graph` alone

`Link.SkaPokeBakingLink` (`SkaPokeLink.lean`) is the one-way link of the baking half `spRest` of `+ska-poke` against the
model's scan `scanX`.  Its parts (`AnaRest.lean`, `spRest_of_parts`): `BakeLinkAt` (pushes 0 to 6, `bakeLinkAt` of `AnaBakeFinal.lean`),
`HeldsLinkAt` (push 7, `heldsLinkAt`), `NewCodeLinkAt` (push 8, `newCodeLinkAt`), `LoopLinkAt` (pushes 9 and 10,
`loopLinkAt`), `TailLinkAt` (pushes 11 to 15 and the end, `tailLinkAt`).  Here they are put together:

* `mem_newPairs_flop`, **`gas_flop`**: the jug of the new registrations is the same from `new.regs` and from its
  flop (the pill builds `new-cores` from `new.regs`; the model's `pendFull` reads the product `(flop new.regs)`);
* **`spRest_core`**: `spRest` on its subject, from `BakeLinkAt` and the model's `bakeGraph`, `heldGraph`, `newSccs`,
  `sccLoop` and `coleUpdate` returning;
* `BakeGraphLink`: the statement of the theorem `bakeLinkAt` (`AnaBakeFinal.lean`), with the environment of
  `+bake-graph` of the scan as `pokeE` (`bakeE` of that file).  `bakeGraphLink` of `SkaPokeLinkProved.lean` proves it;
* **`Link.skaPokeBakingLink_of_bakeGraphLink : Link.BakeGraphLink → Link.SkaPokeBakingLink`**: the scan `scanX` unfolded into its four results, the
  subject `spAfter Regs.toNoun ..` identified with the noun-regs subject of the parts, the product with the
  bridge's `longNoun` of the state the scan writes.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option maxRecDepth 100000

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.PokeF SkaModel.Total SkaModel.Top SkaModel.Jug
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

/-- The flop of the noun of `new.regs` is the noun of the reversed list. -/
theorem flopN_new (l : List (Pax × Tem × Noun)) :
    flopN (listNoun newNoun l) (A 0) = listNoun newNoun l.reverse := by
  rw [listNoun_map_listN, listNoun_map_listN, List.map_reverse]
  have e := flopN_append (l.map newNoun) []
  rw [List.append_nil] at e
  exact e

/-- **The jug of the new registrations from `(flop new.regs)` is the one from `new.regs`.** -/
theorem gas_flop (nw : Noun) (h : NewTri nw) :
    gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs (flopN nw (A 0))) =
      gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit)) (newPairs nw) := by
  apply Link.Fast.jug_ext (noEmp_gasA _ _ Link.Fast.noEmp_empty) (noEmp_gasA _ _ Link.Fast.noEmp_empty)
  intro k v
  rw [memJu_gasJu, memJu_gasJu, mem_newPairs_flop nw (A 0) h]
  show _ ∨ ((k, v) ∈ newPairs nw ∨ (k, v) ∈ ([] : List (Noun × Noun))) ↔ _
  simp

/-! ## The nouns of the table with the flags written -/

/-- A noun of the code table that does not read the flags is the same behind the write of the flags. -/
theorem setFlags_noun (G : FlagTab) (code : FinMap Bell (VarEntry FinMap)) (bs : List Bell)
    (g : VarEntry FinMap → Noun) (hg : ∀ e p, g { e with flags := p } = g e) :
    FinMap.toNoun g (setFlags G code bs) = FinMap.toNoun g code := by
  refine Link.finMap_noun_ext _ _ _ _ fun k => ?_
  show (Treap.get (setFlags G code bs) k).map g = (Treap.get code k).map g
  rw [get_setFlags]
  cases Treap.get code k with
  | none => rfl
  | some e => by_cases hm : k ∈ bs <;> simp [hm, hg]

/-- The code noun of the bridge is the code noun of the SCC loop at the flags of the entries. -/
theorem codeNoun_flagsOf (code : FinMap Bell (VarEntry FinMap)) :
    codeNoun (tabFlags (flagsOf code)) code = Frame.codeNoun code := by
  rw [tabFlags_eq]
  refine Link.finMap_noun_ext _ _ _ _ fun k => ?_
  show ((Treap.get code k).map fun e => C e.nomm.toNoun (flagsNoun (flagsOf code k))).map _ =
    ((Treap.get code k).map fun e => C e.nomm.toNoun (flagsNoun (some e.flags))).map _
  unfold flagsOf
  cases Treap.get code k with
  | none => rfl
  | some e => rfl

/-- **The code noun of the bridge behind the write of the flags `G`** is the code noun of the SCC loop at `G`, where
the table with the flags written has the flags `G`. -/
theorem codeNoun_setFlags {G : FlagTab} {code : FinMap Bell (VarEntry FinMap)} {bs : List Bell}
    (h : flagsOf (setFlags G code bs) = G) :
    Frame.codeNoun (setFlags G code bs) = codeNoun (tabFlags G) code := by
  rw [← codeNoun_flagsOf, h]
  refine Link.finMap_noun_ext _ _ _ _ fun k => ?_
  show ((Treap.get (setFlags G code bs) k).map fun e => C e.nomm.toNoun (tabFlags G (setFlags G code bs) k)).map _ =
    ((Treap.get code k).map fun e => C e.nomm.toNoun (tabFlags G code k)).map _
  rw [get_setFlags]
  cases Treap.get code k with
  | none => rfl
  | some e => by_cases hm : k ∈ bs <;> simp [hm, tabFlags]

/-! ## `spRest` from its parts, on the model's results -/

/-- **`spRest` on its subject**, from `BakeLinkAt` and the model's results: the bake `bg`, the product `helds` of `+held-graph`, the list `sccs` of
`+tarjan`, the flags `G` of the SCC loop and the rings `cole'` of `+ska-cole-update`. -/
theorem spRest_core (root : Ident) (pend : Noun) (reg0 : Regs) (cole cole' : FinMap Bell Ring)
    (G : FlagTab) (code : FinMap Bell (VarEntry FinMap))
    (vars : FinMap Bell (FinMap Bell Unit)) (gr1 : Callgraph FinMap)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs)
    (E : BEnv FinMap) (m : Nat) (bg : FinMap Bell (VarEntry FinMap) × FinMap Bell (FinMap Bell Unit))
    (sccs : List (FinMap Bell Unit)) (nh : Nat) (helds held : FinMap Bell (Cape × Cape))
    (hj : JugOK pend)
    (hcole : ∀ b g, Treap.get cole b = some g → ∃ e, Treap.get code b = some e)
    (hbg : bakeGraph E m = some bg)
    (hB : BakeLinkAt root reg0.root.jugNoun reg0.core.jugNoun reg0.batt.jugNoun reg0.arms.jugNoun
      (C pend (C (FinMap.toNoun Ring.toNoun cole) (backNoun cole)))
      (codeNoun (tabFlags (flagsOf code)) code) (code.toNoun fun e => FinMap.setNoun e.calls)
      (vars.toNoun FinMap.setNoun) (C (held.toNoun heldNoun) (code.toNoun fun e => e.seek.toNoun)) (C (A 0) (A 200000))
      (gr1, ra.2.2.2.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) E m)
    (hh : Held.heldGraph ⟨ra.2.2.2.1.less, root.2⟩ bg.1 nh = some helds)
    (hs : newSccs (newCode code bg.1) = some sccs)
    (hl : sccLoop (realOf (addCode code (newCode code bg.1))) (flagsOf code) (sccs.map rapKeys) = some G)
    (hc : coleUpdate (XN.core ra.2.2.2.2) (XN.arms ra.2.2.2.2) (fun _ _ => false)
      ((Treap.rap (newCode code bg.1)).map fun p => (p.1, p.2.seek)) cole = some cole') :
    nock (srS0 root reg0.root.jugNoun reg0.core.jugNoun reg0.batt.jugNoun reg0.arms.jugNoun
        (C pend (C (FinMap.toNoun Ring.toNoun cole) (backNoun cole)))
        (codeNoun (tabFlags (flagsOf code)) code) (code.toNoun fun e => FinMap.setNoun e.calls)
        (vars.toNoun FinMap.setNoun) (C (held.toNoun heldNoun) (code.toNoun fun e => e.seek.toNoun)) (C (A 0) (A 200000))
        (gr1, ra.2.2.2.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)) spRest =
      some (C (C (srRootN root (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)) (flopN (listNoun newNoun ra.2.2.2.2.new) (A 0)))
        (C (C ra.2.2.2.2.root.jugNoun (C ra.2.2.2.2.core.jugNoun (C ra.2.2.2.2.batt.jugNoun (C ra.2.2.2.2.arms.jugNoun
            (C (jugNoun (uniJu (jugOf pend)
              (gasJu (Treap.empty : FinMap Noun (FinMap Noun Unit))
                (newPairs (listNoun newNoun ra.2.2.2.2.new)))))
            (C (FinMap.toNoun Ring.toNoun cole') (backNoun cole')))))))
          (C (memoNoun ra.2.2.1)
            (C (codeNoun (tabFlags G) (addCode code (newCode code bg.1)))
              (C ((addCode code (newCode code bg.1)).toNoun fun e => FinMap.setNoun e.calls)
                (C (bg.2.toNoun FinMap.setNoun)
                  (C ((Held.heldAdd helds (newCode code bg.1) held).toNoun heldNoun)
                    ((addCode code (newCode code bg.1)).toNoun fun e => e.seek.toNoun)))))))) :=
  spRest_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ (tabFlags G) E m code bg _ _ _ _ hbg hB
    (heldsLinkAt _ _ _ _ _ _ _ _ _ _ _ _ _ bg.1 (bg.2.toNoun FinMap.setNoun) nh helds hh)
    (newCodeLinkAt _ _ _ _ _ _ _ _ _ _ _ _ (tabFlags (flagsOf code)) code bg.1 (helds.toNoun heldNoun)
      (bg.2.toNoun FinMap.setNoun))
    (loopLinkAt _ _ _ _ _ _ _ _ _ _ _ _ code bg.1 (helds.toNoun heldNoun) (bg.2.toNoun FinMap.setNoun) G sccs hs hl)
    (tailLinkAt root reg0.root.jugNoun reg0.core.jugNoun reg0.batt.jugNoun reg0.arms.jugNoun pend _ _ (A 200000) cole cole' gr1 ra.2.2.2.2 _ _ code bg.1
      helds held (bg.2.toNoun FinMap.setNoun) hj hcole hc)

/-! ## (SP-REST) from (BAKE) -/

/-- The environment of `+bake-graph` in the scan of a `%full` poke (`bakeE` of `AnaBakeFinal.lean`). -/
noncomputable abbrev pokeE (st : SX) (sub f₁ f₂ : Noun)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs) : BEnv FinMap :=
  pokeEnv (jetX XN st.hot st.jets (pokeDat ra.2.1 ra.2.2.1) ra.2.2.2.2) true false st.long.vars
    (fullRoot sub f₁ f₂) ra.2.1 ra.2.2.1 ra.2.2.2.1

/-- **(BAKE)**: the statement of the theorem `bakeLinkAt` (the first seven pushes of `spRest`: the gates `dat` and
`jetted`, the root bell and `+bake-graph`), under `InvP` and the analysis returning. -/
def _root_.Formalization.Link.BakeGraphLink : Prop :=
  ∀ (st : SX) (pend sub f₁ f₂ codeN callsN seekN : Noun) (n : Nat) (gr : Callgraph FinMap × Regs)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs),
    InvP st →
    Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr →
    Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra →
    BakeLinkAt (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun st.jets.reg.arms.jugNoun
      (jRestN st.jets pend) codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN (C (A 0) (A 200000))
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)
      (pokeE st sub f₁ f₂ ra) (bakeFuel (pokeE st sub f₁ f₂ ra))

set_option maxHeartbeats 2000000 in
/-- **(SP-REST) from (BAKE)**: the link of the baking half of `+ska-poke`, with the link of `+bake-graph` as the
one hypothesis. -/
theorem _root_.Formalization.Link.skaPokeBakingLink_of_bakeGraphLink (hB : Link.BakeGraphLink) :
    Link.SkaPokeBakingLink := by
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
  obtain ⟨L', reg', sccs, G, cole', hk, hsc, hfl, hco, e1, e2, e3⟩ := scanX_some hs
  have hhd := scanX_held hs
  have hfo := skaPokeB_flagsOf hk hsc hfl
  unfold skaPokeB at hk
  rw [hra, Option.bind_some] at hk
  obtain ⟨bg, hbg, hk⟩ := Option.map_eq_some_iff.1 hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨hr1, rfl, rfl⟩ := hk
  obtain ⟨r1, rL, rj, rn⟩ := res
  dsimp only at e1 e2 e3 hr1 hsc hfl hco hfo hhd
  obtain ⟨hdr, ehd⟩ : ∃ x, x = rj.held := ⟨_, rfl⟩
  rw [← ehd] at e2 hhd
  clear ehd hs
  unfold Held.pokeHeld at hhd
  rw [hra, Option.bind_some] at hhd
  obtain ⟨bg', hbg', hhd⟩ := Option.bind_eq_some_iff.1 hhd
  obtain ⟨helds, hhel, hadh⟩ := Option.map_eq_some_iff.1 hhd
  have ebg : bg = bg' := Option.some.inj (hbg.symm.trans hbg')
  subst ebg hadh
  subst e1 e2 e3 hr1
  have hadd := newCodeOf_add st.long.code bg.1
  have hsc' : newSccs (newCode st.long.code bg.1) = some sccs := by
    rw [← hadd]
    exact hsc
  have hco' : coleUpdate (XN.core ra.2.2.2.2) (XN.arms ra.2.2.2.2) (fun _ _ => false)
      ((Treap.rap (newCode st.long.code bg.1)).map fun p => (p.1, p.2.seek)) st.jets.cole = some cole' := by
    rw [← hadd]
    exact hco
  have hcore := spRest_core (fullRoot sub f₁ f₂) pend st.jets.reg st.jets.cole cole' G st.long.code
    st.long.vars gr1 ra (pokeE st sub f₁ f₂ ra) (bakeFuel (pokeE st sub f₁ f₂ ra)) bg sccs _ helds st.jets.held hj
    hok.coleIn hbg (hB st pend sub f₁ f₂ _ _ _ n (gr1, ra.2.2.2.2) ra hinv hgr hra) hhel hsc' hfl hco'
  have esub : spAfter Total.Regs.toNoun (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun
      st.jets.reg.arms.jugNoun (jRestN st.jets pend) (lonRestN st.long st.jets) (C (A 0) (A 200000)) (gr1, ra.2.2.2.2) ra =
      srS0 (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun st.jets.reg.arms.jugNoun
        (C pend (C (FinMap.toNoun Ring.toNoun st.jets.cole) (backNoun st.jets.cole)))
        (codeNoun (tabFlags (flagsOf st.long.code)) st.long.code)
        (st.long.code.toNoun fun e => FinMap.setNoun e.calls) (st.long.vars.toNoun FinMap.setNoun)
        (C (st.jets.held.toNoun heldNoun) (st.long.code.toNoun fun e => e.seek.toNoun)) (C (A 0) (A 200000))
        (gr1, ra.2.2.2.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) := by
    rw [codeNoun_flagsOf]
    rfl
  rw [esub, hcore, ← gas_flop _ (newTri_new _), flopN_new]
  have c1 := codeNoun_setFlags hfo
  have c2 := setFlags_noun G (addCode st.long.code (newCode st.long.code bg.1)) (sccs.map rapKeys).flatten
    (fun e => FinMap.setNoun e.calls) (fun _ _ => rfl)
  have c3 := setFlags_noun G (addCode st.long.code (newCode st.long.code bg.1)) (sccs.map rapKeys).flatten
    (fun e => e.seek.toNoun) (fun _ _ => rfl)
  show _ = some (C _ (C _ (C _ (C (Frame.codeNoun (setFlags G _ _))
    (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) (setFlags G _ _))
      (C _ (C _ (FinMap.toNoun (fun e => e.seek.toNoun) (setFlags G _ _)))))))))
  rw [c1, c2, c3]
  rfl

end AnaR
end Compiler
end Formalization
