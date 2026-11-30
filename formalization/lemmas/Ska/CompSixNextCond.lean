import lemmas.Ska.CompSixNext
import lemmas.Ska.CompCond

/-!
# `%6` under a fork-free `%next`: no proxy register

`+proxy` is the only arm that writes `cond`, and `+sect` rewrites the
entries of `cond` that the branches made.  On a goal `%next` without forks
the case `%6` takes `sixNextSimple`, and when its branches and its test make
no proxy, `+sect` has nothing to thread: `made-0` and `made-1` are
`~(dif by c) c`, which has no keys (`keys_difM_self`), so the threading puts
every block back as it was and leaves `cond` (`sect_cond`).  `+fork-sure` and
`+copy-lazy` never write `cond` (`kc_forkSure`, `kc_copyL`).

`sixNextSimple_cond`: when the runs of the branches on fork-free `%next`
goals and the run of the test on `%pick` goals keep `cond`, and the
branches' needs have so few lazy blocks that `+lazy-shut` does not fire,
the case `%6` keeps `cond`.  So on this fragment `toStraightF` takes its
renaming path, as `runL_cond_frag6` gives it for `%done` and `%pick`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `~(dif by c) c` -/

theorem get_foldl_del {ν : Type} : ∀ (l : List Nat) (a : Map ν) (k : Nat),
    HoonMap.get (l.foldl HoonMap.del a) k = if k ∈ l then Option.none else HoonMap.get a k
  | [], a, k => by simp
  | x :: l, a, k => by
    rw [List.foldl_cons, get_foldl_del l, HoonMap.get_del]
    by_cases h1 : k ∈ l <;> by_cases h2 : k = x <;> simp [h1, h2]

/-- **`~(dif by c) c` has no keys.** -/
theorem keys_difM_self {ν : Type} (m : Map ν) : HoonMapKeys.keys (difM m m) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  rw [HoonMapKeys.mem_keys, difM, get_foldl_del] at hk
  split at hk
  · simp at hk
  · rename_i h; exact h ((HoonMapKeys.mem_keys m k).mpr hk)

/-! ## `+sect` without new proxies -/

/-- The end of `+sect`: the two checks of the arguments and the result. -/
theorem sect_tail {α : Type} {a b : Prop} [Decidable a] [Decidable b] {v : α} {g g' : Gen Map} {x : α}
    (h : (if a then (fun _ => Option.none : CM Map α) else if b then (fun _ => Option.none : CM Map α)
      else (pure v : CM Map α)) g = some (x, g')) : x = v ∧ g' = g := by
  revert h; split
  · intro h; cases h
  · split
    · intro h; cases h
    · intro h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩

/-- **`+sect` taken apart**: two blocks emitted and tagged, the threading
when not dropping, and the fork of the branches' needs at the two blocks. -/
theorem sect_apart {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {g g' : Gen Map} {lz : Lazy S} {yes nuh : Nat}
    (h : sect nex0 nex1 o0 o1 rb cb cw g = some ((lz, yes, nuh), g')) :
    ∃ rid g4, (∃ rest, rb = rid :: rest) ∧ g4.cond = g.cond ∧
      lz = mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] ∧
      (g4.drop = true → g' = g4) ∧
      (g4.drop = false → sectThread rid o0 o1 cb cw g4 = some ((), g')) := by
  unfold sect at h
  split at h
  · cases h
  · rename_i rid rest
    obtain ⟨_, g1, h1, h⟩ := bind_some h
    obtain ⟨_, g2, h2, h⟩ := bind_some h
    obtain ⟨_, g3, h3, h⟩ := bind_some h
    obtain ⟨_, g4, h4, h⟩ := bind_some h
    obtain ⟨g5, g5', h5, h⟩ := bind_some h
    simp only [get, Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    have c4 : g4.cond = g.cond := by
      rw [(KC.setTag' _ _).keep _ _ _ h4, (KC.setTag' _ _).keep _ _ _ h3, (KC.emit' _).keep _ _ _ h2,
        (KC.emit' _).keep _ _ _ h1]
    dsimp only at h
    refine ⟨rid, g4, ⟨rest, rfl⟩, c4, ?_⟩
    by_cases hd : g4.drop = true
    · rw [if_pos hd] at h
      obtain ⟨e, rfl⟩ := sect_tail h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, fun _ => rfl, fun h' => by rw [hd] at h'; cases h'⟩
    · rw [if_neg hd] at h
      obtain ⟨u, g6, h6, h⟩ := bind_some h
      obtain ⟨e, rfl⟩ := sect_tail h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, fun h' => absurd h' hd, fun _ => h6⟩

/-- **The fork `+sect` returns** is that of the branches' needs, at the two
blocks it emits. -/
theorem sect_lazy {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {g g' : Gen Map} {lz : Lazy S} {yes nuh : Nat}
    (h : sect nex0 nex1 o0 o1 rb cb cw g = some ((lz, yes, nuh), g')) :
    lz = mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] :=
  (sect_apart h).choose_spec.choose_spec.2.2.1

/-! ## `+fork-sure` and `+copy` -/

mutual
/-- **`+copy-lazy` keeps `cond`.** -/
theorem kc_copyLazyL (o : Nat) : ∀ (a b : Lazy S), KC (copyLazyL o a b : CM Map (Lazy S))
  | mk s1 f1 b1, second => by
    rw [copyLazyL]
    refine KC.bind' (kc_copyNeed _ _ _) fun a => ?_
    rcases a with ⟨ned, ops⟩
    refine KC.bind' (KC.addOps' _ _) fun _ => KC.bind' ?_ fun _ => KC.bind' ?_ fun _ => KC.pure' _
    · split
      · exact KC.pure' _
      · split
        · exact KC.pure' _
        · exact KC.bind' (kc_mergeForks _ f1) fun _ => KC.pure' _
    · split
      · exact KC.pure' _
      · split
        · exact KC.pure' _
        · exact KC.bind' (kc_mergeBonds _ b1) fun _ => KC.pure' _

theorem kc_mergeForks (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)),
    KC (mergeForks idx l : CM Map (List (ForkE S)))
  | [] => by rw [mergeForks]; exact KC.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [mergeForks]
    refine KC.bind' ?_ fun _ => KC.bind' (kc_mergeForks idx rest) fun _ => KC.pure' _
    split
    · exact KC.pure' _
    · split
      · exact KC.bind' (kc_copyLazyL oy y _) fun _ => KC.bind' (kc_copyLazyL on n _) fun _ => KC.pure' _
      · exact KC.fail

theorem kc_mergeBonds (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)),
    KC (mergeBonds idx l : CM Map (List (Nat × Lazy S)))
  | [] => by rw [mergeBonds]; exact KC.pure' _
  | (ob, l) :: rest => by
    rw [mergeBonds]
    refine KC.bind' ?_ fun _ => KC.bind' (kc_mergeBonds idx rest) fun _ => KC.pure' _
    split
    · exact KC.pure' _
    · exact KC.bind' (kc_copyLazyL ob l _) fun _ => KC.pure' _
end

theorem kc_copyL (first : NextL S) (second : Lazy S) : KC (copyL first second : CM Map (NextL S)) := by
  unfold copyL
  exact KC.bind' (KC.emit' _) fun _ => KC.bind' (kc_copyLazyL _ _ _) fun _ => KC.pure' _

/-! ## The case `%6` -/

end Comp
end SkaModel
end Formalization
