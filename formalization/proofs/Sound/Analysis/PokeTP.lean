import proofs.Sound.Analysis.PokeConv
import proofs.Sound.Analysis.PassMeasureW

/-!
# A poke keeps its memo tidy (track F, Gaps 16)

`skaPoke_tpni`: the persistent memo after `+ska-poke` is `MemoTP` (tidy code
requirements and subject socks, loosely tidy products, normal maps) and
`MemoNI` (normal `indi`), and every datum of the poke has a tidy code
requirement, a loosely tidy product and a normal map, when the memo before
it was so.  A product is only loosely tidy (`TidyLoose`, `PassMeasureK.lean`)
because it may hold cells `[| |]`: the product of a cons of two unknown nouns
is `[[| |] 0 0]`.  The final graph of
`+ska-callgraph` is `GraphTP` (`skaCallgraph_tp`) and `GraphNI`
(`skaCallgraph_w`); the pruned graph is part of it; the new memo holds the
old entries and `+memo-final-entry` of pruned ones (`pokeMemo_spec`), whose
subject is `+app:ca` of a tidy sock (`tidy_app`).

These are the facts `InvB` carries for the memo (`InvB.tp`, `InvB.ni`), so
that the analysis of the next poke starts from them.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **`+ska-poke` keeps `MemoTP` and `MemoNI`**, and its datums have tidy
code requirements and loosely tidy products, from a root whose subject sock
is well formed, tidy and not `%void`. -/
theorem skaPoke_tpni (env : Env R) {n : Nat} {root : Ident} {memo memo' : Memo M} {reg reg' : R}
    {pruned : Callgraph M} {dats : M Bell (FDatum M)} {rd : FDatum M}
    (hmF : MemoWF memo) (hmT : MemoTP memo) (hmN : MemoNI memo)
    (hw : WellFormed root.1) (htd : Tidy root.1) (hv : root.1 ≠ Sock.void)
    (h : skaPoke env n root memo reg = some (pruned, dats, memo', rd, reg')) :
    MemoTP memo' ∧ MemoNI memo' ∧
      ∀ bl d, Treap.get dats bl = some d → Tidy d.less ∧ TidyLoose d.prod ∧ PiNorm d.map := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, regG⟩, hg, pr, hpr, rd', _, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hdats, hmemo, _, _⟩ := he
  subst hdats hmemo
  have hgT := skaCallgraph_tp env memo hmF hmT hw htd hg
  have hgN : GraphNI (gCore g) := by
    unfold skaCallgraph at hg
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hg
    obtain ⟨⟨low, st⟩, ha, rfl, _⟩ := hg
    exact (skaCallgraph_w env memo hmF hmT hmN hw htd hv ha).g_ni
  have psub := (pruneCallgraph_spec hpr).1
  have hP : ∀ i d, Treap.get pr i = some d →
      Tidy i.1 ∧ Tidy d.less ∧ TidyLoose d.prod ∧ PiNorm d.map ∧ NormCape d.indi := by
    intro i d hd
    have hg' : gCore g i = some d.core := by simp [gCore, psub i d hd]
    obtain ⟨a, b, c, e⟩ := hgT i d.core hg'
    exact ⟨a, b, c, e, hgN i d.core hg'⟩
  obtain ⟨d1, -, d3⟩ := pokeMemo_spec pr memo
  refine ⟨fun f ms s ent h1 h2 => ?_, fun f ms s ent h1 h2 => ?_, fun bl d hd => ?_⟩
  · rcases d3 f ms s ent h1 h2 with ⟨ms', e1, e2⟩ | ⟨i, d, hd, rfl, -⟩
    · exact hmT f ms' s _ e1 e2
    · obtain ⟨a, b, c, e, -⟩ := hP i d hd
      exact ⟨b, c, e, tidy_app _ a⟩
  · rcases d3 f ms s ent h1 h2 with ⟨ms', e1, e2⟩ | ⟨i, d, hd, rfl, -⟩
    · exact hmN f ms' s _ e1 e2
    · exact (hP i d hd).2.2.2.2
  · obtain ⟨i, hi, -⟩ := d1 bl d hd
    obtain ⟨-, b, c, e, -⟩ := hP i d hi
    exact ⟨b, c, e⟩

end Ana
end SkaModel
end Formalization
