import lemmas.Run.Model.Ska.SccLoopSoftFin
import lemmas.Run.Model.Ska.CoerceSoft

/-!
# The soft tables as maps (track L2M)

Some model functions of the soft calls keep a table as an ASSOCIATION LIST (the first match is the last put)
where the Hoon has a map `(map @ ..)`.  The noun of a list is not the noun of a treap, so a link of such an arm
has no encoder equation to the list model.  Here each such function has a TWIN on the tree's map of atom keys
(the class `HoonMap`, at the instance `TreapMap Hoon.mugF` in the links, encoder `HoonMap.toNoun`), and a theorem
that relates the twin to the list model.  The model is not changed.

The relation is `MapOf m l`: the map answers every key as `List.lookup` of the list does.  It asks NOTHING of the
list (no order, duplicate keys allowed: `List.lookup` reads the first match, `+put:by` overwrites).

* `+soft-axes` (Hoon line 5684), model `softAxes` (`lemmas/Run/Model/Ska/SccLoopSoftFin.lean`), which WRITES the
  table: twin `softAxesT`; `softAxesT_rel`: from related tables the two crash together or return related tables.
  At the arm's entry (`=|  m`, `axe = 1`): `softAxesT_entry`.
* `+soft-cons` (Hoon line 5830), model `softConsM` (`lemmas/Run/Model/Ska/CoerceSoft.lean`), which only READS
  `tops`: twin `softConsT`; `softConsT_eq`: on related tables the two are EQUAL.  At its site in `+soft-emit`
  the table is `(malt l)`: `MapOf.malt` (the map of a list answers as the list flopped), `softConsT_malt`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-- The map `m` holds what the association list `l` holds: every key is answered as by `List.lookup`. -/
def MapOf {ν : Type} (m : Map ν) (l : List (Nat × ν)) : Prop := ∀ k, HoonMap.get m k = l.lookup k

theorem MapOf.empty {ν : Type} : MapOf (HoonMap.empty : Map ν) [] := by
  intro k; simp [HoonMap.get_empty]

/-- `+put:by` is a new first entry. -/
theorem MapOf.put {ν : Type} {m : Map ν} {l : List (Nat × ν)} (h : MapOf m l) (k : Nat) (v : ν) :
    MapOf (HoonMap.put m k v) ((k, v) :: l) := by
  intro k'
  rw [HoonMap.get_put, List.lookup_cons]
  by_cases hk : k' = k
  · simp [hk]
  · have : (k' == k) = false := by simpa using hk
    simp [hk, this, h k']

/-- `+gas:by`: the puts of a list in its order are the list flopped in front (the last put is read first). -/
theorem MapOf.gas {ν : Type} : ∀ (L : List (Nat × ν)) {m : Map ν} {l : List (Nat × ν)}, MapOf m l →
    MapOf (L.foldl (fun m p => HoonMap.put m p.1 p.2) m) (L.reverse ++ l)
  | [], m, l, h => by simpa using h
  | (k, v) :: L, m, l, h => by
      have := MapOf.gas L (h.put k v)
      simpa [List.foldl_cons, List.reverse_cons, List.append_assoc] using this

/-- `+malt`: the map of a list answers as the FLOPPED list does, whatever keys the list repeats. -/
theorem MapOf.malt {ν : Type} (L : List (Nat × ν)) :
    MapOf (L.foldl (fun m p => HoonMap.put m p.1 p.2) (HoonMap.empty : Map ν)) L.reverse := by
  simpa using MapOf.gas L (MapOf.empty (Map := Map))

/-- Two results of partial functions: both crash, or both return and the values are related. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | Option.none, Option.none => True
  | _, _ => False

theorem OptRel.bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option δ} (h : OptRel R x y) (hf : ∀ a b, R a b → OptRel Q (f a) (g b)) :
    OptRel Q (x.bind f) (y.bind g) := by
  cases x <;> cases y <;> simp [OptRel] at h ⊢
  exact hf _ _ h

/-! ## `+soft-axes` -/

/-- **`+soft-axes`** (Hoon line 5684) with the table as a map: the trap, at the axis `axe` and the table `m`. -/
def softAxesT : Need → Nat → Map Nat → Option (Map Nat)
  | Need.none, _, m => some m
  | Need.lax _ _ _ _, _, _ => Option.none
  | Need.this r, axe, m => some (HoonMap.put m r axe)
  | Need.pair h t, axe, m => (softAxesT h (Hoon.pegF axe 2) m).bind fun m => softAxesT t (Hoon.pegF axe 3) m
  | Need.both r h t, axe, m =>
      (softAxesT h (Hoon.pegF axe 2) (HoonMap.put m r axe)).bind fun m => softAxesT t (Hoon.pegF axe 3) m

/-- The twin and the list model, from related tables: both crash, or both return related tables. -/
theorem softAxesT_rel : ∀ (ned : Need) (axe : Nat) (m : Map Nat) (l : List (Nat × Nat)), MapOf m l →
    OptRel MapOf (softAxesT ned axe m) (softAxes ned axe l)
  | Need.none, _, m, l, h => by simpa [softAxesT, softAxes, OptRel] using h
  | Need.lax _ _ _ _, _, _, _, _ => by simp [softAxesT, softAxes, OptRel]
  | Need.this r, axe, m, l, h => by simpa [softAxesT, softAxes, OptRel] using h.put r axe
  | Need.pair p q, axe, m, l, h => by
      rw [softAxesT, softAxes]
      exact (softAxesT_rel p _ m l h).bind fun a b hab => softAxesT_rel q _ a b hab
  | Need.both r p q, axe, m, l, h => by
      rw [softAxesT, softAxes]
      exact (softAxesT_rel p _ _ _ (h.put r axe)).bind fun a b hab => softAxesT_rel q _ a b hab

/-- The arm: `=|  m`, `axe = 1`. -/
theorem softAxesT_entry (ned : Need) :
    OptRel MapOf (softAxesT ned 1 (HoonMap.empty : Map Nat)) (softAxes ned 1 []) :=
  softAxesT_rel ned 1 _ _ MapOf.empty

/-! ## `+soft-cons` -/

/-- **`+soft-cons`** (Hoon line 5830) with `tops` as a map: the trap, at the axis `axe`. -/
def softConsT (tops : Map Nat) : Need → Nat → Sock → CM Map (List SoftWalk × List Pole × Nat)
  | ned, axe, k => match HoonMap.get tops axe with
    | some r =>
      if needHasNone ned then do
        let res ← re
        pure ([(r, ned, k, res)], [], res)
      else pure ([], [], r)
    | Option.none => match ned with
      | Need.this r => pure ([], [], r)
      | Need.both r _ _ => pure ([], [], r)
      | Need.none => do
        let r ← re
        match k with
        | Sock.mk _ d => pure ([], [Pole.imm d r], r)
        | Sock.void => crashM
      | Need.lax _ _ _ _ => crashM
      | Need.pair h t => do
        let (wh, oh, rh) ← softConsT tops h (Hoon.pegF axe 2) (So.hed k)
        let (wt, ot, rt) ← softConsT tops t (Hoon.pegF axe 3) (So.tel k)
        let r ← re
        pure (wh ++ wt, oh ++ ot ++ [Pole.con rh rt r], r)

/-- On related tables the twin IS the list model (the table is only read). -/
theorem softConsT_eq (tops : Map Nat) (tom : List (Nat × Nat)) (h : MapOf tops tom) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), softConsT tops ned axe k = softConsM tom ned axe k := by
  intro ned
  induction ned with
  | pair p q ihp ihq =>
    intro axe k
    rw [softConsT, softConsM, h axe]
    cases tom.lookup axe with
    | some r => rfl
    | none => simp only [ihp, ihq]
  | none => intro axe k; rw [softConsT, softConsM, h axe]; cases tom.lookup axe <;> rfl
  | this r => intro axe k; rw [softConsT, softConsM, h axe]; cases tom.lookup axe <;> rfl
  | both r p q _ _ => intro axe k; rw [softConsT, softConsM, h axe]; cases tom.lookup axe <;> rfl
  | lax g r p q _ _ => intro axe k; rw [softConsT, softConsM, h axe]; cases tom.lookup axe <;> rfl

/-- **`+soft-cons` at its site in `+soft-emit`** (Hoon line 5538: `tom` is `(malt ..)` of a list): the twin on
the map of the list is the model on the list FLOPPED, which is how `softEmit` builds `tom`.  No condition on the
list: a key met twice is answered by its last entry on both sides. -/
theorem softConsT_malt (L : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock) :
    softConsT (L.foldl (fun m p => HoonMap.put m p.1 p.2) (HoonMap.empty : Map Nat)) ned axe k =
      softConsM L.reverse ned axe k :=
  softConsT_eq _ _ (MapOf.malt L) ned axe k

end Link
end Formalization

#print axioms Formalization.Link.softAxesT_entry
#print axioms Formalization.Link.softConsT_eq
#print axioms Formalization.Link.softConsT_malt
