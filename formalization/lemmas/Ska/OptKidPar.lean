import lemmas.Ska.OptKidContra

/-!
# The parameter rule, robust (track O48b)

Track O44 found four real straights whose bad block no kid form covers (`checks/Ska/KidSearchCheck.lean`):
`+alias` decides the kid's test through `+param-info`, which skips an edge passing `~` (SSA's undef: it
agrees with every fact).  `Src`'s flag `pz` adds that rule (`Src.param`, `OptKidGate.lean`), and the walk
gives it at a join `J` only when it LISTS an edge passing a register there (`ParListed`): it may drop every
value edge into `J` for reasons no level records, and then `+param-info` meets the `~` edges alone and gives
nothing.  So the form a proof can use is ROBUST (`KidAtR`): the kid, or no kept path, at EVERY world that
excludes, besides `ex`, the value edges of any set `S` of join parameters.  The walk is one of them
(`kidAtR_dropped`: `S` the parameters whose value edges it does not list), and the form is antitone in `ex`
(`kidAtR_mono`: a parameter that loses its last kept value edge goes into `S`).  Executed (track O48b,
`checks/Ska/KidParRobust.lean`: `coverR`, every `S` of join parameters with a kept `~` and a kept value
edge, four deep): it holds wherever the plain rule does, on O44's four straights, `wits10`, the corpus at
every pass, and two searches of the real compiler.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **`ex` and the value edges of the join parameters `S`**: the edges `ex` excludes, and every edge into a
join `Y` passing a register at a parameter `k` with `S Y k`. -/
def ExS (bl : Map Blob) (ex : Nat → Nat → Prop) (S : Nat → Nat → Prop) (P Y : Nat) : Prop :=
  ex P Y ∨ ∃ k u, S Y k ∧ EdgeIn bl Y k P (some u)

/-- **ROBUST kid with the parameter rule** (track O48b): at every world `ExS bl ex S`, `G` is dominated by a
kid whose facts may use the parameter rule (`KidAt _ _ one true`), or no kept path reaches `G`.  `cp` (track
O50e): the facts may use COPY decisions (`Src.copy`). -/
def KidAtR (bl : Map Blob) (ex : Nat → Nat → Prop) (one cp : Bool) (G : Nat) : Prop :=
  ∀ S : Nat → Nat → Prop, KidAt bl (ExS bl ex S) one true cp G ∨
    ¬ ∃ π, BPath bl (G :: π) ∧ KeptPath (ExS bl ex S) (G :: π)

/-- A kid without the parameter rule is a robust one. -/
theorem kidAtR_of_kidAt {bl : Map Blob} {ex : Nat → Nat → Prop} {one : Bool} {G : Nat}
    (h : KidAt bl ex one false cp G) : KidAtR bl ex one cp G :=
  fun _ => Or.inl (kidAt_mono (fun _ _ _ hx => Or.inl hx) (fun h => h) (fun h => absurd h Bool.false_ne_true) id h)

/-- **The robust form is antitone** in the excluded edges and in the meet mode, and grows with the COPY
decision: a world of `ex'` is one of `ex` once the parameters that lose their last kept value edge join `S`. -/
theorem kidAtR_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} {one one' cp cp' : Bool}
    (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y) (hm : one' = true → one = true) (hc : cp = true → cp' = true)
    {G : Nat} (h : KidAtR bl ex one cp G) : KidAtR bl ex' one' cp' G := by
  intro S
  have hx : ∀ P Y, REdge bl P Y →
      ExS bl ex (fun J k => S J k ∨ ¬ ∃ E u, EdgeIn bl J k E (some u) ∧ ¬ ExS bl ex' S E J) P Y →
      ExS bl ex' S P Y := by
    intro P Y hR hx
    rcases hx with hx | ⟨k, u, hS', hE⟩
    · exact Or.inl (hex P Y hR hx)
    · rcases hS' with hS | hno
      · exact Or.inr ⟨k, u, hS, hE⟩
      · exact Classical.byContradiction fun hn => hno ⟨P, u, hE, hn⟩
  rcases h (fun J k => S J k ∨ ¬ ∃ E u, EdgeIn bl J k E (some u) ∧ ¬ ExS bl ex' S E J) with h | h
  · refine Or.inl (kidAt_mono hx hm (fun _ => ⟨rfl, fun J k E u hE hn => ?_⟩) hc h)
    exact Classical.byContradiction fun hno => hn (Or.inr ⟨k, u, Or.inr fun ⟨E', u', hE', hn'⟩ =>
      hno ⟨E', u', hE', hn'⟩, hE⟩)
  · exact Or.inr fun ⟨π, hπ, hk⟩ => h ⟨π, hπ, keptPath_mono hx hπ hk⟩

/-- **A kid of level `k + 1` is a robust kid at every level from `k` on** (so `RawLevelOneReads`'s new
hypothesis is weaker than its old one, `DeadN bl true 1`). -/
theorem kidAtR_of_deadN {bl : Map Blob} {one : Bool} {k G : Nat} (h : DeadN bl one cp ge (k + 1) G) {k' : Nat}
    (hk : k ≤ k') : KidAtR bl (ExN bl one cp ge k') one cp G :=
  kidAtR_mono (fun _ _ _ hx => kc_exN_le hk hx) (fun h => h) id (kidAtR_of_kidAt h)

/-- **Over the union of the levels, one level** (`kidAt_sup`'s robust form). -/
theorem kidAtR_sup {bl : Map Blob} {one : Bool} {G : Nat}
    (h : KidAtR bl (fun P Y => ∃ k, ExN bl one cp ge k P Y) one cp G) : ∃ k, KidAtR bl (ExN bl one cp ge k) one cp G := by
  obtain ⟨K, hK⟩ := exN_sup (bl := bl) (one := one) (cp := cp) (ge := ge)
  exact ⟨K, kidAtR_mono (fun P Y hE hx => let ⟨k, hk⟩ := hx; hK P Y hE k hk) (fun h => h) id h⟩

/-- **The walk of `+alias` drops a block with a robust kid** (track O48b): the world of the walk is `S` =
the join parameters whose value edges it does not list at the join's turn; there the excluded edges are
gone (`ExGone`) and a kept value edge means a listed one (`ParListed`), so `kid_dropped` applies with the
parameter rule (or no kept path reaches `G`, `kg_kept_drop`). -/
theorem kidAtR_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop} (hex : ExGone pick nargs bl topo rev ex)
    {one : Bool} {G : Nat} (h : KidAtR bl ex one cp G) {pre l : List Nat} {g : AGen Map}
    (hto : topo = pre ++ G :: l) (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) :
    g.rev G = [] ∧ G ≠ 0 := by
  have hnd : topo.Nodup := hT.1.1.1
  let SW : Nat → Nat → Prop := fun J k => ∀ preJ lJ gJ, topo = preJ ++ J :: lJ →
    aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ → ∀ p ∈ gJ.rev J, ∀ u, ¬ EdgeIn bl J k p (some u)
  have hex' : ExGone pick nargs bl topo rev (ExS bl ex SW) := by
    intro P Y pre' l' g' hto' hw' hx hp
    rcases hx with hx | ⟨k, u, hS, hE⟩
    · exact hex P Y pre' l' g' hto' hw' hx hp
    · exact hS pre' l' g' hto' hw' P hp u hE
  have hpl : true = true → ParListed pick nargs bl topo rev (ExS bl ex SW) := by
    intro _ J k E u hE hn preJ lJ gJ htoJ hwJ _
    have hS : ¬ SW J k := fun hS => hn (Or.inr ⟨k, u, hS, hE⟩)
    refine Classical.byContradiction fun hno => hS fun preJ' lJ' gJ' htoJ' hwJ' p hp u' hE' => ?_
    have e := kg_pre_eq (htoJ ▸ hnd) (htoJ.symm.trans htoJ')
    subst e
    rw [hwJ] at hwJ'
    cases hwJ'
    exact hno ⟨p, hp, u', hE'⟩
  rcases kidAtR_mono (fun _ _ _ h => h) (fun h => absurd h Bool.false_ne_true) id h SW with
    ⟨K, hd, hK⟩ | hk
  · exact kid_dropped hpick hD hT hex' hpl hK hd hto hw
  · exact kg_kept_drop hpick hD hT hex' (S := fun _ => False) (fun _ _ _ _ h => h.elim) _ G pre l g rfl hto hw
      fun π hπ hk' => (hk ⟨π, hπ, hk'⟩).elim

#check @ExS
#check @KidAtR
#check @ParListed
#check @ParKept
#check @kidAtR_of_kidAt
#check @kidAtR_mono
#check @kidAtR_sup
#check @kidAtR_of_deadN
#check @kidAtR_dropped
#check @kinv_param

end Opt
end SkaModel
end Formalization
