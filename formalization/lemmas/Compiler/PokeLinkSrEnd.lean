import lemmas.Compiler.PokeLinkTailEnd
import lemmas.Compiler.PokeLinkColeTotal
import lemmas.Compiler.BakeTouch
import lemmas.Ska.BakeTotal

/-!
# The jets tail of `+ska-poke` linked: `SrEndAt` (track P, README Gaps 23)

`srEndAt_of` (`Compiler/PokeLinkColeUpd.lean`) reduces `SrEndAt` (`+flop` and
`+ska-cole-update` at the end of `+ska-poke`) to a gate fact of `+cole-match` and a fact of the
model: the `+rep:in` of the step gate over the keys of `new-code` answers, with the jets
`jetsOfP`.  Both are proved here.

* `bakeGraph_tidy`: every variant `+bake-graph` returns has a tidy code requirement (a bake is
  the code requirement of a bell with a datum, or made by `+norm-sock`: `bakes_norm`,
  `BakeEnvOK.tp`);
* `coleStepO_some`: the step gate of `+ska-cole-update` answers on a key of `seek` with a tidy
  code requirement (`coleMatchP_ans`: `+cole-match` returns `~` or `[~ ring]`);
* **`srEndAt_jetsOfP`**: `SrEndAt` at `jetsOfP` and `newOfP`, from `RegsOK` of the regs, the maps
  of the jets noun, `new-cores` and `+uni-ju` of the model, a set `hot`, and tidy variants.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM FinMap

/-- **Every variant `+bake-graph` returns has a tidy code requirement.** -/
theorem bakeGraph_tidy {E : BEnv FinMap} (hE : BakeEnvOK E) {n : Nat}
    {bg : FinMap Bell (VarEntry FinMap) × FinMap Bell (FinMap Bell Unit)} (h : bakeGraph E n = some bg) :
    ∀ v ve, Treap.get bg.1 v = some ve → Tidy v.less := by
  unfold bakeGraph at h
  obtain ⟨st, hst, hf⟩ := Option.bind_eq_some_iff.1 h
  intro v ve hv
  rcases (finalFold_spec E st _ _ _ _ _ hf).1 v ve hv with h0 | ⟨e, he, rfl, d, sites, hd, -⟩
  · simp [Treap.get_empty] at h0
  · have hs : Treap.get st.bak e.1 = some e.2 := rap_ok st.bak e he
    rcases bakes_norm hst e.1 e.2 hs with h1 | ⟨s0, h1⟩
    · show Tidy e.2
      rw [h1]
      exact (hE.tp e.1 d hd).1
    · exact tidy_normSockH h1

/-- A noun that `nounList?` reads is the noun of its list. -/
theorem listN_of_nounList? : ∀ {n : Noun} {l : List Noun}, nounList? n = some l → n = listN l
  | Noun.atom 0, l, h => by
    simp only [nounList?, Option.some.injEq] at h
    subst h; rfl
  | Noun.atom (_ + 1), _, h => by simp [nounList?] at h
  | Noun.cell i t, l, h => by
    simp only [nounList?, Option.map_eq_some_iff] at h
    obtain ⟨l', hl', rfl⟩ := h
    rw [listN_of_nounList? hl']
    rfl

/-- **The step gate of `+ska-cole-update` answers** on a bell with a tidy code requirement
that is a key of the table whose `seek` it reads, and keeps the cole pair. -/
theorem coleStepO_some (T : FinMap Bell (VarEntry FinMap)) (co ar hot : Noun) (hco : JugSets co)
    (hk : PathKeys co) (hte : JugElems TidyCell co) (har : JugSets ar) (hhot : IsSet mugF hot) (b : Bell)
    (e : VarEntry FinMap) (hb : Tidy b.less) (hg : FinMap.get T b = some e) {c : Noun} (hc : CoPair c) :
    ∃ out, coleStepO (T.toNoun fun e => e.seek.toNoun) co ar hot (TKey.enc b) c = some out ∧ CoPair out := by
  have hget := FinMap.getF_toNoun (fun e : VarEntry FinMap => e.seek.toNoun) T b
  rw [hg] at hget
  simp only [unitNoun] at hget
  have hen : (TKey.enc b : Noun) = b.toNoun := rfl
  rw [hen] at hget ⊢
  suffices h : ∃ out, coleStepO (T.toNoun fun e => e.seek.toNoun) co ar hot b.toNoun c = some out from by
    obtain ⟨out, ho⟩ := h
    exact ⟨out, ho, coleStepO_pair hc ho⟩
  rcases coleMatchP_ans b e.seek co ar hot hb hco hk hte har hhot with hcm | ⟨n, hcm⟩
  · exact ⟨c, by simp only [coleStepO, hget, hcm]⟩
  · obtain ⟨ca, bk, rfl, hca, hbk⟩ := hc
    obtain ⟨ca', h1, -, -⟩ := putF_spec mugF ca b.toNoun n.toNoun hca
    obtain ⟨bk', h2⟩ := juPutF_sets_some (b := n.toNoun) (c := b.toNoun) hbk
    refine ⟨C ca' bk', ?_⟩
    have hr : ∃ m : Ring, n.toNoun = m.toNoun := ⟨n, rfl⟩
    simp only [coleStepO, hget, hcm, colePutO, if_pos hr, h1, h2, Option.bind_some, Option.map_some]

section End

variable (root : Ident) (r1 r2 r3 r4 jRest codeN varsN hotN : Noun)
  (gr : Callgraph FinMap × Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)

/-- **`SrEndAt` at the model's jets `jetsOfP` and list `newOfP`**: the regs `RegsOK`, the jets
noun with its maps and `back` a jug of sets, `new-cores` and `+uni-ju` as the model computes
them, `hot` a set, and every variant of `baked` with a tidy code requirement. -/
theorem srEndAt_jetsOfP (fl : Flags) (code baked : FinMap Bell (VarEntry FinMap)) (bkN vr nco : Noun)
    (ro co ba ar nw pd ca bk pd' : Noun) (L L' : LongB FinMap)
    (hreg : gr.2 = C ro (C co (C ba (C ar nw)))) (hok : RegsOK gr.2) (hj : jRest = C pd (C ca bk))
    (hmaps : JetsMaps (C r1 (C r2 (C r3 (C r4 jRest))))) (hbs : BackSets (C r1 (C r2 (C r3 (C r4 jRest)))))
    (hnco : newCoresO nw = some nco) (hpd : uniJuO pd nco = some pd') (hhot : IsSet mugF hotN)
    (htidy : ∀ b e, FinMap.get baked b = some e → Tidy b.less)
    (hL : L.code = code) (hL' : L'.code = addCode code (newCode code baked)) :
    SrEndAt root r1 r2 r3 r4 jRest codeN varsN hotN gr r fl code (newCode code baked) bkN vr
      (jetsOfP hotN (C r1 (C r2 (C r3 (C r4 jRest)))) gr.2 L L') (newOfP gr.2) nco
      (C ro (C co (C ba (C ar (C pd' (C ca bk)))))) := by
  subst hj
  have hok' := hok
  rw [hreg] at hok'
  obtain ⟨ro', co', ba', ar', nw', he, -, hco, -, har, hk, -, -, hte⟩ := hok'
  simp only [Noun.cell.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  have hm0 := hmaps
  obtain ⟨x1, x2, x3, x4, xpd, xca, xbk, hx, -, -, -, -, -, hca, hbk⟩ := hmaps
  simp only [Noun.cell.injEq] at hx
  obtain ⟨-, -, -, -, -, rfl, rfl⟩ := hx
  have hbks : JugSets bk := ⟨hbk, hbs r1 r2 r3 r4 pd ca bk rfl⟩
  have hcp : CoPair (C ca bk) := ⟨ca, bk, rfl, hca, hbks⟩
  have hnl : ∃ l, nounList? nw = some l := by
    unfold newCoresO at hnco
    obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1 hnco
    exact ⟨l, hl⟩
  obtain ⟨l, hl⟩ := hnl
  have hnw : nw = listN l := listN_of_nounList? hl
  -- the fold of the step gate over the new keys answers
  have hQ : ∀ n ∈ preorder (FinMap.setNoun (newKeysM L L')),
      ∃ b : Bell, n = TKey.enc b ∧ Tidy b.less ∧ ∃ e, FinMap.get L'.code b = some e := by
    intro n hn
    obtain ⟨b, rfl, hnone, hsome⟩ := newKeys_nodes L L' n hn
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hsome
    refine ⟨b, rfl, ?_, e, he⟩
    rw [hL', ← tget_fin, addCode_get] at he
    rw [hL] at hnone
    rw [tget_fin, hnone] at he
    exact htidy b e he
  obtain ⟨cole', hrep, -⟩ := repO_some (coleStepO (L'.code.toNoun fun e => e.seek.toNoun) co ar hotN) CoPair
    (fun n => ∃ b : Bell, n = TKey.enc b ∧ Tidy b.less ∧ ∃ e, FinMap.get L'.code b = some e)
    (fun n acc hq hacc => by
      obtain ⟨b, rfl, hb, e, he⟩ := hq
      exact coleStepO_some L'.code co ar hotN hco hk hte har hhot b e hb he hacc)
    (FinMap.setNoun (newKeysM L L')) (Tree.of_isSet (FinMap.isSet_setNoun _)) (C ca bk) hQ hcp
  have hjets : jetsOfP hotN (C r1 (C r2 (C r3 (C r4 (C pd (C ca bk)))))) gr.2 L L' =
      C ro (C co (C ba (C ar (C pd' cole')))) := by
    unfold jetsOfP
    rw [if_pos ⟨hok, hm0, hbs⟩, hreg]
    simp only [jetsOfO, hnco, hpd, Option.bind_some, hrep, Option.map_some, Option.getD_some]
  refine srEndAt_of root r1 r2 r3 r4 _ codeN varsN hotN gr r fl code (newCode code baked) bkN vr _ _ nco
    ro co ba ar pd' (C ca bk) l (by rw [hreg, hnw]) ?_ (fun x _ sek => coleMatchP_ring x sek co ar hotN hco.1 hk)
    hcp ?_
  · rw [hreg]
    simp only [newOfP, hl, Option.map_some, Option.getD_some]
  · intro nb hset hhas
    have hnb : nb = FinMap.setNoun (newKeysM L L') := by
      apply setNoun_of_has _ hset
      intro kn
      rw [hhas]
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨k, e, hke, rfl, -⟩ := (FinMap.get_toNoun _ _ _ _).1 hv
        refine ⟨k, ?_, rfl⟩
        have hke' : FinMap.get (newCode code baked) k = some e := hke
        rw [newCode_getF] at hke'
        have hc0 : Treap.has code k = false := by
          cases hh : Treap.has code k
          · rfl
          · rw [hh] at hke'; simp at hke'
        have hcn : FinMap.get code k = none := by
          have : (FinMap.get code k).isSome = false := hc0
          cases hg : FinMap.get code k
          · rfl
          · rw [hg] at this; cases this
        rw [hc0] at hke'
        simp only [Bool.false_eq_true, if_false] at hke'
        rw [finHas_iff]
        show (if (FinMap.get L.code k).isNone && (FinMap.get L'.code k).isSome then some () else none) = some ()
        rw [hL, hL', hcn, ← tget_fin (addCode code (newCode code baked)), addCode_get, tget_fin, hcn]
        simp only [tget_fin, hke']
        rfl
      · rintro ⟨k, hk', rfl⟩
        rw [finHas_iff] at hk'
        have hk2 : (if (FinMap.get L.code k).isNone && (FinMap.get L'.code k).isSome then some () else none)
            = some () := hk'
        split at hk2
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          obtain ⟨hcn, hsm⟩ := hc
          rw [hL] at hcn
          rw [hL', ← tget_fin, addCode_get, tget_fin, hcn] at hsm
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hsm
          have hh : Treap.has code k = false := by
            show (FinMap.get code k).isSome = false
            rw [hcn]; rfl
          have hnc : FinMap.get (newCode code baked) k = some e := by
            rw [newCode_getF, hh]
            exact he
          exact ⟨varEntryNoun e, (FinMap.get_toNoun _ _ _ _).2 ⟨k, e, hnc, rfl, rfl⟩⟩
        · cases hk2
    rw [hnb, ← hL', hrep, hjets]
    rfl

end End

end Compiler
end Formalization
