import lemmas.Ska.OptKidPar
import lemmas.Ska.OptKidHops

/-!
# The robust kid through `+remove-hops` (track O50)

Track O48b stated the parameter rule in ROBUST form (`KidAtR`, `OptKidPar.lean`): at every world
`ExS bl ex S` (the level's excluded edges and the value edges of the join parameters `S`) a kid with the
parameter rule, or no kept path.  Here it goes over a pass that is a `KSim` (`OptKidSim.lean`), level by
level, so over `+remove-hops` (`kidAtR_hops`).

* **`KSim.kidAtR`**: given a world `S'` after, the world before excludes, besides `S'`'s images, the value
  edges of the joins that stay and keep no value edge after (`SS`).  Then an edge excluded before is
  excluded after (`SS` holds no merged edge: no edge enters the head of its own chain, `KSim.noBack`), a
  kept value edge into a join that stays leaves one kept after (what `Src.param` needs, `KSim.src`'s
  `hpar`), and a join merged into its one hop predecessor turns its parameter into a `%mov` (`Src.mov`).
  A block no kept path reaches before is one no kept path reaches after, or one with a kid
  (`KSim.keptLift`).
* **`KSim.deadHop`**: a merged hop excluded at level `k` leaves a block whose image dominates only blocks
  with a kid of level `k` after, and whose edges are excluded (`KSim.levels`' two side conditions, once).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

section
variable {bl bl' : Map Blob} {hd : Nat → Nat}

/-- **A hop excluded at level `k` is dead after**: below the image of its block every block has a kid of
level `k` and its edges excluded. -/
theorem KSim.deadHop (S : KSim bl bl' hd) {one : Bool} : ∀ (k P : Nat) (bP : Blob) (j : Jmp),
    Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j → ExN bl one cp k P j.there →
    ∀ G', Dom bl' (hd P) G' → KidAt bl' (ExN bl' one cp k) one false cp G' ∧ ∀ Y', ExN bl' one cp k G' Y'
  | 0, _, _, _, _, _, _, h => h.elim
  | k + 1, P, _, _, hRP, hbP, hf, hx => fun G' hd' => by
    have hK := kidAt_dom ((S.levels k).2 P hRP (kg_dead_hop hx hbP hf)) (dom_kept hd')
    exact ⟨kidAt_mono (fun P Y _ => exN_succ k P Y) (fun h => h) (fun h => absurd h Bool.false_ne_true) id hK,
      fun _ => Or.inl hK⟩

/-- **The robust kid goes over**, at every level (see the header). -/
theorem KSim.kidAtR (S : KSim bl bl' hd) {one : Bool} (k : Nat) {G : Nat} (hRG : Reach bl G)
    (h : KidAtR bl (ExN bl one cp k) one cp G) : KidAtR bl' (ExN bl' one cp k) one cp (hd G) := by
  intro S'
  have hE := (S.levels (one := one) (cp := cp) k).1
  let SS : Nat → Nat → Prop := fun J i => hd J = J ∧
    ∀ E' u', EdgeIn bl' J i E' (some u') → ExS bl' (ExN bl' one cp k) S' E' J
  have hSS : ∀ P bP j i, Reach bl P → HoonMap.get bl P = some bP → j ∈ getJmps bP.fin →
      hd j.there = hd P → ¬ SS j.there i := fun P bP j _ hRP hbP hj hh hS =>
    S.noBack P bP j hRP hbP hj (hh.symm.trans hS.1)
  have hexS : ∀ P Y, Reach bl P → ExS bl (ExN bl one cp k) SS P Y → ExS bl' (ExN bl' one cp k) S' (hd P) Y := by
    intro P Y hRP hx
    rcases hx with hx | ⟨i, u, hS, bP, j, -, hbP, hj, he, ha⟩
    · exact Or.inl (hE P Y hRP hx)
    · subst he
      rcases S.edge P bP j hRP hbP hj with ⟨-, b', hb', hf⟩ | ⟨hh, -⟩
      · exact hS.2 (hd P) u ⟨b', j, S.reach P hRP, hb', hf.1 j hj, rfl, ha⟩
      · exact absurd hS (hSS P bP j i hRP hbP hj hh)
  have hdK : ∀ P bP j, Reach bl P → HoonMap.get bl P = some bP → bP.fin = Termin.hop j →
      hd j.there = hd P → ExS bl (ExN bl one cp k) SS P j.there → ∀ G', Dom bl' (hd P) G' →
      KidAt bl' (ExS bl' (ExN bl' one cp k) S') one false cp G' ∧ ∀ Y', ExS bl' (ExN bl' one cp k) S' G' Y' := by
    intro P bP j hRP hbP hf hh hx G' hd'
    rcases hx with hx | ⟨i, -, hS, -⟩
    · obtain ⟨hK, hY⟩ := S.deadHop k P bP j hRP hbP hf hx G' hd'
      exact ⟨kidAt_mono (fun _ _ _ h => Or.inl h) (fun h => h) (fun h => absurd h Bool.false_ne_true) id hK,
        fun Y' => Or.inl (hY Y')⟩
    · exact absurd hS (hSS P bP j i hRP hbP (by rw [hf]; simp [getJmps]) hh)
  have hpar : true = true → ∀ J i E u, EdgeIn bl J i E (some u) → ¬ ExS bl (ExN bl one cp k) SS E J → hd J = J →
      ∃ E' u', EdgeIn bl' J i E' (some u') ∧ ¬ ExS bl' (ExN bl' one cp k) S' E' J := by
    intro _ J i E u hEd hn hJ
    refine Classical.byContradiction fun hno => hn (Or.inr ⟨i, u, ⟨hJ, fun E' u' hE' => ?_⟩, hEd⟩)
    exact Classical.byContradiction fun hx => hno ⟨E', u', hE', hx⟩
  have hK1 := fun P bP j a b c d e G' f => (hdK P bP j a b c d e G' f).1
  have hK2 := fun P bP j a b c d e G' Y' f => (hdK P bP j a b c d e G' f).2 Y'
  rcases h SS with hK | hno
  · exact Or.inl (S.kidAt hexS hK1 hK2 hpar hK hRG)
  · by_cases hKA : KidAt bl' (ExS bl' (ExN bl' one cp k) S') one true cp (hd G)
    · exact Or.inl hKA
    refine Or.inr fun ⟨π', hπ', hk'⟩ => hno ?_
    have hKA' : ¬ KidAt bl' (ExS bl' (ExN bl' one cp k) S') one false cp (hd G) := fun h' =>
      hKA (kidAt_mono (fun _ _ _ h => h) (fun h => h) (fun h => absurd h Bool.false_ne_true) id h')
    obtain ⟨π, hπ, -, hk⟩ := S.keptLift hexS hK1 hK2 hRG hKA' hπ' hk'
    exact ⟨π, hπ, hk⟩

end

section
variable {bl bl' : Map Blob} {rev : Map (List Nat)} {topo : List Nat}

/-- **`+remove-hops` keeps a robust kid at every bad block**, in either mode, at the level each had (a bad
block after holds a bad block before, `kh_bad`). -/
theorem kidAtR_hops {fuel : Nat} {ch : Bool} (hJ : TotInv bl) (hT : TopoInv bl topo rev)
    (h : removeHops fuel bl rev topo = some (ch, bl')) {one : Bool} {n : Nat}
    (hK : ∀ B, Reach bl B → BadAt n bl B → ∃ k, KidAtR bl (ExN bl one cp k) one cp B) :
    ∀ B, Reach bl' B → BadAt n bl' B → ∃ k, KidAtR bl' (ExN bl' one cp k) one cp B := by
  have hB := hops_blocks hT.1.1 hT.1.2.1 h
  obtain ⟨-, -, hA, -, -, -, -⟩ := totInv_iff.mp hJ
  intro B' hR hb
  obtain ⟨m, hRm, rfl, hbm⟩ := kh_bad hB hT hJ hR hb
  obtain ⟨k, hk⟩ := hK m hRm hbm
  exact ⟨k, (kh_ksim hB hT hA).kidAtR k hRm hk⟩

end

#check @KSim.deadHop
#check @KSim.kidAtR
#check @KSim.keptLift
#check @kidAtR_hops

end Opt
end SkaModel
end Formalization
