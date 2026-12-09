import lemmas.Ska.CompWalkU

/-!
# The spec of `+collapse-lazy-atom`: the laws that need `entries`, `ProxyFor`, `unproxy`

`CollapseSpec.lean` sits below `CompDown` (track M39); the laws of its records that read
`entries` (`CompNestCoerce`), `ProxyFor` (`CompWalkU`) or `unproxy` are here:
`visits_perm` (the visits are the root and the entries), `mem_visits`, `colRecs` (the records of
a walk from a goal's lazy tree), `ColWalk.proxyFor`, `ColWalk.src`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

mutual
/-- The visits are the root and the entries, in another order. -/
theorem visits_perm : ∀ (o : Nat) (l : Lazy S),
    (visits o l).Perm ((o, l.sure) :: (entries l).map fun e => (e.1, e.2.sure))
  | o, mk s fk bd => by
    simp only [visits, entries, sure_mk, List.map_append]
    exact (((visitsF_perm fk).append (visitsB_perm bd)).trans List.perm_append_comm).cons _

theorem visitsF_perm : ∀ (fk : List (ForkE S)),
    (visitsF fk).Perm ((forkEntries fk).map fun e => (e.1, e.2.sure))
  | [] => by simp [visitsF, forkEntries]
  | ((oy, y), (on, n)) :: rest => by
    simp only [visitsF, forkEntries, List.map_append, List.map_cons]
    exact ((visits_perm oy y).append (visits_perm on n)).append (visitsF_perm rest)

theorem visitsB_perm : ∀ (bd : List (Nat × Lazy S)),
    (visitsB bd).Perm ((bondEntries bd).map fun e => (e.1, e.2.sure))
  | [] => by simp [visitsB, bondEntries]
  | (o, l) :: rest => by
    simp only [visitsB, bondEntries, List.map_append, List.map_cons]
    exact (visits_perm o l).append (visitsB_perm rest)
end

theorem mem_visits {o : Nat} {l : Lazy S} {v : Nat × Sure S} :
    v ∈ visits o l ↔ v = (o, l.sure) ∨ ∃ e ∈ entries l, (e.1, e.2.sure) = v := by
  rw [(visits_perm o l).mem_iff, List.mem_cons, List.mem_map]

/-- The entries read the forks and the bonds only. -/
theorem entries_reSure (s : Sure S) (laz : Lazy S) : entries (mk s laz.fork laz.bond) = entries laz := by
  cases laz; rfl

section
variable {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)}

/-- **`cond` grew only by proxies for `r`.** -/
theorem ColWalk.proxyFor (W : ColWalk r there g g' vs) : ProxyFor r g g' := by
  refine ⟨⟨W.le, fun k => ?_⟩, fun k hk => ?_⟩
  · rcases W.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · exact Or.inl e
    · have := W.rng.2 v hv
      have := ((W.vis v hv).proxied h1 h2).2.1
      exact Or.inr ⟨by omega, by omega⟩
  · rcases W.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · exact absurd e hk
    · obtain ⟨-, -, tag, -, h6⟩ := (W.vis v hv).proxied h1 h2
      exact ⟨tag, h6⟩

/-- The source of a call that puts ops is `r`, or a proxy of `r` in the end's `cond`. -/
theorem ColWalk.src (W : ColWalk r there g g' vs) {v : ColV S} (hv : v ∈ vs) (hp : colPut r v.ned = true) :
    v.src = r ∨ (g.re ≤ v.src ∧ v.src < g'.re ∧ unproxy g'.cond v.src = r) := by
  rcases (W.vis v hv).src with ⟨e, -, -⟩ | ⟨h1, -, -, -, -⟩
  · exact Or.inl e
  · obtain ⟨e1, e2, tag, -, h6⟩ := (W.vis v hv).proxied h1 hp
    have := W.rng.2 v hv
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [e1]; simp [unproxy, h6]
end

/-- **The records of the walk of `collapse_spec`**: the root's at `there` with `%this r`, then one
per entry (their blocks a permutation of the entries'). -/
theorem colRecs {r there : Nat} {lok : S} {laz : Lazy S} {vs : List (ColV S)}
    (h : vs.map (fun v => (v.o, v.s)) = visits there (mk ⟨Need.this r, lok⟩ laz.fork laz.bond)) :
    ∃ v0 vs', vs = v0 :: vs' ∧ v0.o = there ∧ v0.s = ⟨Need.this r, lok⟩ ∧
      (vs'.map ColV.o).Perm ((entries laz).map Prod.fst) ∧
      (∀ e ∈ entries laz, ∃ w ∈ vs', w.o = e.1 ∧ w.s = e.2.sure) ∧
      (∀ w ∈ vs', ∃ e ∈ entries laz, w.o = e.1 ∧ w.s = e.2.sure) := by
  have P := visits_perm there (mk ⟨Need.this r, lok⟩ laz.fork laz.bond)
  rw [entries_reSure] at P
  rw [← h] at P
  cases vs with
  | nil => simp [visits] at h
  | cons v0 vs' =>
    simp only [visits, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    simp only [List.map_cons, sure_mk] at P
    rw [h1, h2] at P
    have P' := P.cons_inv
    refine ⟨v0, vs', rfl, h1, h2, ?_, fun e he => ?_, fun w hw => ?_⟩
    · have := P'.map Prod.fst
      simpa [List.map_map, Function.comp_def] using this
    · obtain ⟨w, hw, hw'⟩ := List.mem_map.mp (P'.mem_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
      simp only [Prod.mk.injEq] at hw'
      exact ⟨w, hw, hw'.1, hw'.2⟩
    · obtain ⟨e, he, he'⟩ := List.mem_map.mp (P'.mem_iff.mp (List.mem_map.mpr ⟨w, hw, rfl⟩))
      simp only [Prod.mk.injEq] at he'
      exact ⟨e, he, he'.1.symm, he'.2.symm⟩

end Comp
end SkaModel
end Formalization
