import lemmas.Compiler.SkaCore
import lemmas.Compiler.TreapSet
import lemmas.Compiler.CapeSize
import lemmas.Hoon.SetFolds

/-!
# `+dirty`, `+sweep` and `+cull` of the core of `+ska-callgraph`

The arms `94`, `93` and `10` of the core `K` (`SkaCore.lean`), each against
its model in `Ska/Analysis.lean`, in every context `K` with `ana` at axis
`31`, through which they read the library's layers (`K_layer1`, `K_layer2`).

`+dirty` runs `~(any in callees:(git-g g.st m))` with a gate that slams
`+gte` of layer 1 on `chg` of `~(gut by ticks.st)`.  The gate crashes on a
noun that is no callee entry, so `+any:in` is taken here with a test that
holds only on the members of the set (`any_in_loop_on`), and the members of
the set's noun are the encoded entries (`mem_preorder_setNoun`), which gives
the `List.any` over `Treap.tap` of the model (`dirty_gate`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-! ## The layers through `ana` -/

/-- Layer 1 in the core `K`, through `ana` at its axis `31`. -/
theorem K_layer1 {K : Noun} (h : slot? 31 K = some ana) : slot? 262143 K = some layer1 := by
  have h' : slot? 31 K = slot? 1 ana := by rw [h]; rfl
  have := slot_spine (by omega) (by omega) h' 13
  simp only [show 2 ^ 13 * (31 + 1) - 1 = 262143 from rfl,
    show 2 ^ 13 * (1 + 1) - 1 = 16383 from rfl] at this
  rw [this]; exact ana_layer1

/-! ## `+gut:by` on a finite map -/

/-- `+gut:by` on the noun of a `FinMap`, with the noun of a default. -/
theorem gut_finMap {κ ν : Type} [DecidableEq κ] [TKey κ] (l2 : Noun)
    (hc : FallIn l2 ∧ SomeIn l2 ∧ GorIn mugF l2) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (d : ν) :
    nock (C by.gut.battery (C (C (TKey.enc k) (f d)) (C by.battery (C (m.toNoun f) l2)))) by.gut.battery
      = some (f ((m.get k).getD d)) := by
  have hg := FinMap.getF_toNoun f m k
  cases e : m.get k with
  | none =>
    rw [e] at hg
    simp only [unitNoun] at hg
    rw [gut_gate l2 hc _ _ _ _ hg (Or.inl rfl)]
    simp
  | some v =>
    rw [e] at hg
    simp only [unitNoun] at hg
    rw [gut_gate l2 hc _ _ _ _ hg (Or.inr ⟨_, rfl⟩)]
    simp

/-! ## `+any:in` with a test that holds on the members -/

/-- The loop of `+any:in`, with a gate whose test is known only on the
members of the set. -/
theorem any_in_loop_on (B ctx fp fs fc : Noun) (g : Noun → Bool) :
    ∀ (a : Noun), Tree a → (∀ x ∈ preorder a, nock (C fp (C x fc)) fp = some (loob (g x))) →
      nock (C in.any.loop (C in.any.battery (C (C fp (C fs fc)) (C B (C a ctx))))) in.any.loop
        = some (loob ((preorder a).any g)) := by
  intro a ha
  induction ha with
  | nil =>
    intro _
    nock_open in.any.loop
    simp [nock_exec, preorder]
  | @node n l r _ _ ihl ihr =>
    intro hg
    have hn := hg n (by simp [preorder])
    have hl := ihl (fun x hx => hg x (by simp [preorder, hx]))
    have hr := ihr (fun x hx => hg x (by simp [preorder, hx]))
    nock_open in.any.loop
    cases e1 : g n <;> cases e2 : (preorder l).any g <;> cases e3 : (preorder r).any g <;>
      rw [e1] at hn <;> rw [e2] at hl <;> rw [e3] at hr <;>
      simp [nock_exec, preorder, hn, hl, hr, e1, e2, e3, List.any_append, loob]

@[nock_exec] theorem any_in_arm (d : Noun) :
    nock d in.any.arm = some (C in.any.battery (C (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))) d)) := by
  nock_open in.any.arm; simp only [nock_exec]

/-- The gate of `+any:in` slammed on a gate whose test is known on the
members. -/
theorem any_in_gate_on (B ctx fp fs fc : Noun) (g : Noun → Bool) (a : Noun) (ha : Tree a)
    (hg : ∀ x ∈ preorder a, nock (C fp (C x fc)) fp = some (loob (g x))) :
    nock (C in.any.battery (C (C fp (C fs fc)) (C B (C a ctx)))) in.any.battery
      = some (loob ((preorder a).any g)) := by
  nock_open in.any.battery
  simp only [nock_exec, any_in_loop_on B ctx fp fs fc g a ha hg]

/-! ## The members of a set's noun -/

theorem mem_preorder_setNoun {κ : Type} [TKey κ] (m : FinMap κ Unit) (x : Noun) :
    x ∈ preorder m.setNoun ↔ ∃ k, m.1 k = some () ∧ x = TKey.enc k := by
  rw [mem_preorder_tapList, mem_tapList_set (FinMap.isSet_setNoun m), FinMap.has_setNoun]

/-- A `List.any` over the pre-order of a set's noun is the `List.any` over
`Treap.tap` of the set, for a test that decodes the members. -/
theorem any_preorder_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) (g : Noun → Bool)
    (p : κ → Bool) (hg : ∀ k, g (TKey.enc k) = p k) :
    (preorder m.setNoun).any g = (Treap.tap m).any fun e => p e.1 := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hgx⟩
    obtain ⟨k, hk, rfl⟩ := (mem_preorder_setNoun m x).1 hx
    exact ⟨(k, ()), (Treap.mem_tap m k ()).2 hk, by rw [← hg]; exact hgx⟩
  · rintro ⟨⟨k, u⟩, hk, hp⟩
    cases u
    exact ⟨TKey.enc k, (mem_preorder_setNoun m _).2 ⟨k, (Treap.mem_tap m k ()).1 hk, rfl⟩,
      by rw [hg]; exact hp⟩

/-! ## `+dirty` -/

/-- The test of `+dirty` on a callee entry: `(gte chg ran)`, with `chg` read
from `ticks` by `+gut:by`.  It reads `ran` at the head of its context, the
`ticks` of the state below it, and layers 1 and 2 through `ana`. -/
theorem dirty_test (ran : Nat) (dbat mN gN doneN orderN stkN nextN movedN tickN rest K : Noun)
    (hK : slot? 31 K = some ana) (ticks : FinMap Ident (Nat × Nat)) (ce : CalleeEntry) :
    nock (C ska_cg.dirty.gate (C ce.toNoun (C (A ran) (C dbat (C (C mN (C gN (C doneN (C orderN
      (C stkN (C nextN (C movedN (C tickN
        (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) rest))))))))) K)))))
      ska_cg.dirty.gate
      = some (loob (decide (ran ≤ (Treap.gut ticks ce.id (0, 0)).2))) := by
  have hl1 := K_layer1 hK
  have hl2 := K_layer2 hK
  have hgu : nock (C by.gut.battery (C (C (identNoun ce.id) (C (A 0) (A 0)))
      (C by.battery (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) layer2))))
      by.gut.battery = some (C (A (Treap.gut ticks ce.id (0, 0)).1) (A (Treap.gut ticks ce.id (0, 0)).2)) :=
    gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks ce.id (0, 0)
  have hgte := fun a b => gte_gate layer1 arith_layer1.2.2.2.1 a b
  nock_open ska_cg.dirty.gate
  simp [nock_exec, CalleeEntry.toNoun, hl1, hl2, by_arm, by.arm_at, by.gut.arm_at, gut_arm, hgu,
    gte.arm_at, gte_arm, hgte]

/-- `+dirty`: did the entry of a callee of `m` change since `m` last ran?
As `Ana.dirty`, on every state, in every context `K` with `ana` at axis
`31`. -/
theorem dirty_gate (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (m : Ident)
    (st : SkaState FinMap R) :
    nock (C ska_cg.dirty.battery (C (C (identNoun m) (st.toNoun regsNoun)) K)) ska_cg.dirty.battery
      = some (loob (Ana.dirty m st)) := by
  obtain ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ := st
  have hl2 := K_layer2 hK
  have hgg := git_g_pill g m
  have hgu : nock (C by.gut.battery (C (C (identNoun m) (C (A 0) (A 0)))
      (C by.battery (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) layer2))))
      by.gut.battery = some (C (A (Treap.gut ticks m (0, 0)).1) (A (Treap.gut ticks m (0, 0)).2)) :=
    gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks m (0, 0)
  generalize hd : Ana.gitG g m = d at hgg
  obtain ⟨dc, dn, dl, di, ds, dp, dm, da⟩ := d
  have hany := any_in_gate_on in.battery layer2 ska_cg.dirty.gate
    (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (A 0))))
    (C (A ((Treap.gut ticks m (0, 0)).1)) (C ska_cg.dirty.battery (C (C (identNoun m)
      (C (Treap.toNoun FDatum.toNoun g) (C (memoNoun done) (C (Treap.toNoun A order)
        (C (listNoun identNoun stk) (C (A next) (C (Treap.setNoun moved) (C (A tick)
          (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks)
            (C (regsNoun regs) stats.toNoun)))))))))) K)))
    (fun x => match (FinMap.decode? x : Option CalleeEntry) with
      | some ce => decide ((Treap.gut ticks m (0, 0)).1 ≤ (Treap.gut ticks ce.id (0, 0)).2)
      | none => false)
    (Treap.setNoun dc) (Tree.of_isSet (FinMap.isSet_setNoun dc)) (by
      intro x hx
      obtain ⟨ce, -, rfl⟩ := (mem_preorder_setNoun dc x).1 hx
      refine (dirty_test _ _ _ _ _ _ _ _ _ _ _ _ hK ticks ce).trans ?_
      simp only [FinMap.decode?_enc])
  have hp := any_preorder_setNoun dc
    (fun x => match (FinMap.decode? x : Option CalleeEntry) with
      | some ce => decide ((Treap.gut ticks m (0, 0)).1 ≤ (Treap.gut ticks ce.id (0, 0)).2)
      | none => false)
    (fun ce => decide ((Treap.gut ticks m (0, 0)).1 ≤ (Treap.gut ticks ce.id (0, 0)).2))
    (fun k => by simp only [FinMap.decode?_enc])
  rw [show Treap.setNoun dc = FinMap.setNoun dc from rfl, hp] at hany
  nock_open ska_cg.dirty.battery
  simp [nock_exec, SkaState.toNoun, hK, hl2, by_arm, by.arm_at, by.gut.arm_at, gut_arm, hgu,
    git_g.arm_at, git_g_arm, hgg, FDatum.toNoun, in_arm, in.arm_at, in.any.arm_at, any_in_arm, Ana.dirty, hd]
  exact hany

/-! ## Lists and sets as nouns -/

theorem listNoun_map_listN {α : Type} (f : α → Noun) : ∀ l : List α, listNoun f l = listN (l.map f)
  | [] => rfl
  | x :: l => by
    show C (f x) (listNoun f l) = appendN (f x :: l.map f) (A 0)
    rw [listNoun_map_listN f l]; rfl

theorem map_cell_inj (z : Noun) : ∀ l1 l2 : List Noun,
    l1.map (fun n => C n z) = l2.map (fun n => C n z) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq, Noun.cell.injEq, and_true] at h
    rw [h.1, map_cell_inj z l1 l2 h.2]

/-- `~(tap in ...)` of the noun of a set lists `Treap.tap` of the set. -/
theorem tapList_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) :
    tapList (FinMap.setNoun m) = (Treap.tap m).map fun e => TKey.enc e.1 := by
  apply map_cell_inj (A 0)
  rw [← tapList_toMap, FinMap.toMap_setNoun, FinMap.tapList_toNoun, List.map_map]
  rfl

theorem tap_in_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) :
    nock (C in.battery (C (Treap.setNoun m) layer2)) by.tap.arm
      = some (listN ((Treap.tap m).map fun e => TKey.enc e.1)) := by
  show nock (C in.battery (C (FinMap.setNoun m) layer2)) by.tap.arm = _
  rw [← tapList_setNoun, tap_arm, tap_loop, show A 0 = listN [] from rfl,
    tapF_list (Tree.of_isSet (FinMap.isSet_setNoun m)), List.append_nil]

theorem has_in_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) (k : κ) :
    nock (C in.has.battery (C (TKey.enc k) (C in.battery (C (Treap.setNoun m) layer2)))) in.has.battery
      = some (loob (Treap.has m k)) := by
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (FinMap.setNoun m) (TKey.enc k) (FinMap.isSet_setNoun m)
  show nock (C in.has.battery (C (TKey.enc k) (C in.battery (C (FinMap.setNoun m) layer2)))) in.has.battery = _
  rw [has_in_gate layer2 gorIn_morIn_layer2.1 _ _ t ht]
  congr 2
  apply Bool.eq_iff_iff.2
  rw [hiff, FinMap.has_setNoun]
  constructor
  · rintro ⟨k', h1, h2⟩
    rw [TKey.enc_inj _ _ h2.symm] at h1
    show (m.1 k).isSome = true
    rw [h1]; rfl
  · intro h
    refine ⟨k, ?_, rfl⟩
    show m.1 k = some ()
    revert h
    show (m.1 k).isSome = true → m.1 k = some ()
    cases m.1 k <;> simp

theorem put_in_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) (k : κ) :
    nock (C in.put.battery (C (TKey.enc k) (C in.battery (C (Treap.setNoun m) layer2)))) in.put.battery
      = some (Treap.setNoun (Treap.ins m k)) :=
  put_in_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.putInF_setNoun m k)

/-! ## `+sweep` -/

/-- The gate `kids` of `+sweep`: the identities of the callees of `i`, in the
order of `~(tap in ...)`, as `Ana.kids`.  Its context is the subject of
`+sweep`, `[sweep-battery [[id [was st]] K]]`. -/
theorem kids_gate (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (sbat idN wasN : Noun)
    (st : SkaState FinMap R) (i : Ident) :
    nock (C ska_cg.sweep.gate (C (identNoun i) (C sbat (C (C idN (C wasN (st.toNoun regsNoun))) K))))
      ska_cg.sweep.gate = some (listNoun identNoun (Ana.kids st i)) := by
  obtain ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ := st
  have hl2 := K_layer2 hK
  have hgg := git_g_pill g i
  generalize hd : Ana.gitG g i = d at hgg
  obtain ⟨dc, dn, dl, di, ds, dp, dm, da⟩ := d
  have htap := tap_in_setNoun dc
  have hturn := turn_gate layer2 homoIn_layer2 (C (A 0) (A 13))
    (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (A 0))))
    (C ska_cg.sweep.gate (C (identNoun i) (C sbat (C (C idN (C wasN
      (SkaState.toNoun regsNoun ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩))) K))))
    (fun x => match x with | Noun.cell _ b => b | _ => A 0)
    ((Treap.tap dc).map fun e => TKey.enc e.1) (by
      intro x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      simp [nock_exec, TKey.enc, CalleeEntry.toNoun])
  rw [List.map_map] at hturn
  have hk : Ana.kids ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ i
      = (Treap.tap dc).map fun e => e.1.id := by
    simp only [Ana.kids, hd]
  rw [hk, listNoun_map_listN, List.map_map]
  nock_open ska_cg.sweep.gate
  simp [nock_exec, SkaState.toNoun, hl2, hK, git_g.arm_at, git_g_arm, hgg, FDatum.toNoun, in_arm,
    in.arm_at, in.tap.arm_at, htap, turn.arm_at, turn_arm] at hturn ⊢
  rw [hturn]
  rfl

/-- The noun of the stack of `+sweep`, `(list [i=identity kids=(list identity)])`. -/
def stackNoun (l : List (Ident × List Ident)) : Noun :=
  listNoun (fun p => C (identNoun p.1) (listNoun identNoun p.2)) l

/-- The subject of `+sweep` as the gate `+sweep` of `K` is slammed. -/
noncomputable def sweepS0 (regsNoun : R → Noun) (K : Noun) (id : Ident) (was : FinMap Ident Unit)
    (st : SkaState FinMap R) : Noun :=
  C ska_cg.sweep.battery (C (C (identNoun id) (C (Treap.setNoun was) (st.toNoun regsNoun))) K)

/-- The subject of the loop of `+sweep`: `[loop [out [stack [seen [kids s0]]]]]`. -/
noncomputable def sweepSubj (regsNoun : R → Noun) (K : Noun) (id : Ident) (was : FinMap Ident Unit)
    (st : SkaState FinMap R) (seen : FinMap Ident Unit) (stack : List (Ident × List Ident))
    (out : List Ident) : Noun :=
  C ska_cg.sweep.loop (C (listNoun identNoun out) (C (stackNoun stack) (C (Treap.setNoun seen)
    (C (C ska_cg.sweep.gate (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (sweepS0 regsNoun K id was st)))
      (sweepS0 regsNoun K id was st)))))

/-- One turn of the loop of `+sweep`, with its calls to itself as `go`. -/
noncomputable def sweepStepH (st : SkaState FinMap R) (was : FinMap Ident Unit)
    (go : FinMap Ident Unit → List (Ident × List Ident) → List Ident → Option (List Ident)) :
    FinMap Ident Unit → List (Ident × List Ident) → List Ident → Option (List Ident)
  | _, [], out => some out.reverse
  | seen, (i, []) :: rest, out => go seen rest (i :: out)
  | seen, (i, k :: ks) :: rest, out =>
    if Treap.has seen k = true ∨ Treap.has was k = false then go seen ((i, ks) :: rest) out
    else go (Treap.ins seen k) ((k, kids st k) :: (i, ks) :: rest) out

theorem sweepLoop_succ (st : SkaState FinMap R) (was : FinMap Ident Unit) (n : Nat) :
    sweepLoop st was (n + 1) = sweepStepH st was (sweepLoop st was n) := by
  funext seen stack out
  match stack with
  | [] => rfl
  | (i, []) :: rest => rfl
  | (i, k :: ks) :: rest => rfl

theorem flop_listNoun (l : List Ident) :
    nock (C flop.battery (C (listNoun identNoun l) layer2)) flop.battery
      = some (listNoun identNoun l.reverse) := by
  rw [listNoun_map_listN, listNoun_map_listN, List.map_reverse]
  exact flop_gate layer2 homoIn_layer2 _

set_option maxHeartbeats 1000000 in
/-- One turn of the loop of `+sweep` over an evaluator `c` that is `nock` off
`FFar`, given what `c` returns on the loop's calls to itself. -/
theorem sweep_stepW (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident) (was : FinMap Ident Unit)
    (st : SkaState FinMap R)
    (go : FinMap Ident Unit → List (Ident × List Ident) → List Ident → Option (List Ident))
    (hgo : ∀ seen stack out, c (sweepSubj regsNoun K id was st seen stack out) ska_cg.sweep.loop
      = (go seen stack out).map (listNoun identNoun))
    (seen : FinMap Ident Unit) (stack : List (Ident × List Ident)) (out : List Ident) :
    nockW c (sweepSubj regsNoun K id was st seen stack out) ska_cg.sweep.loop
      = (sweepStepH st was go seen stack out).map (listNoun identNoun) := by
  have hl2 := K_layer2 hK
  have hkids := kids_gate regsNoun K hK ska_cg.sweep.battery (identNoun id) (Treap.setNoun was) st
  match stack with
  | [] =>
    nockW_open ska_cg.sweep.loop
    simp (disch := ffar_disch) [nock_exec, hcf, sweepSubj, stackNoun, listNoun, sweepStepH, hl2,
      flop.arm_at, flop_arm, flop_listNoun]
  | (i, []) :: rest =>
    have h1 := hgo seen rest (i :: out)
    simp only [sweepSubj, stackNoun, listNoun] at h1
    nockW_open ska_cg.sweep.loop
    simp (disch := ffar_disch) [nock_exec, hcf, sweepSubj, stackNoun, listNoun, sweepStepH, h1]
  | (i, k :: ks) :: rest =>
    have h1 := hgo seen ((i, ks) :: rest) out
    have h2 := hgo (Treap.ins seen k) ((k, kids st k) :: (i, ks) :: rest) out
    simp only [sweepSubj, sweepS0, stackNoun, listNoun] at h1 h2
    have hs := has_in_setNoun seen k
    have hw := has_in_setNoun was k
    have hp := put_in_setNoun seen k
    simp only [TKey.enc] at hs hw hp
    nockW_open ska_cg.sweep.loop
    cases e1 : Treap.has seen k <;> cases e2 : Treap.has was k <;>
      simp (disch := ffar_disch) [nock_exec, hcf, sweepSubj, sweepS0, stackNoun, listNoun, sweepStepH,
        hl2, in_arm, in.arm_at, in.has.arm_at, has_in_arm, hs, hw, in.put.arm_at, put_in_arm, hp, hkids,
        e1, e2, h1, h2]

/-- The loop of `+sweep` nested at most `j` deep, every other formula by
`nock`. -/
def evS : Nat → Noun → Noun → Option Noun
  | 0 => fun s f => if f = ska_cg.sweep.loop then none else nock s f
  | j + 1 => fun s f => if f = ska_cg.sweep.loop then nockW (evS j) s f else nock s f

theorem FFar.ne_sweep {f : Noun} (h : FFar f) : f ≠ ska_cg.sweep.loop :=
  fun e => h.2.2.2.2.2.2.2.1 (e ▸ rfl)

theorem evS_far (j : Nat) {s f : Noun} (h : FFar f) : evS j s f = nock s f := by
  cases j <;> simp only [evS, if_neg h.ne_sweep]

theorem evS_le_nock : ∀ (j : Nat) (s f : Noun), Below? (evS j s f) (nock s f)
  | 0, s, f => by
    by_cases h : f = ska_cg.sweep.loop
    · intro a ha; simp [evS, h] at ha
    · simp only [evS, if_neg h]; exact Below?.refl _
  | j + 1, s, f => by
    by_cases h : f = ska_cg.sweep.loop
    · simp only [evS, if_pos h]
      rw [nock_eq_nockW]
      exact nockW_mono (evS_le_nock j) s f
    · simp only [evS, if_neg h]; exact Below?.refl _

theorem iterN_le_evS : ∀ (j : Nat) (s f : Noun), Below? (iterN j s f) (evS j s f)
  | 0, _, _ => fun _ h => by simp [iterN] at h
  | j + 1, s, f => by
    by_cases h : f = ska_cg.sweep.loop
    · simp only [evS, if_pos h, iterN_succ]
      exact nockW_mono (iterN_le_evS j) s f
    · simp only [evS, if_neg h]; exact iterN_sound _ s f

/-- Under `evS j` the loop of `+sweep` computes `sweepLoop` at fuel `j`,
exactly. -/
theorem sweepE_is (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (was : FinMap Ident Unit) (st : SkaState FinMap R) :
    ∀ (j : Nat) (seen : FinMap Ident Unit) (stack : List (Ident × List Ident)) (out : List Ident),
    evS j (sweepSubj regsNoun K id was st seen stack out) ska_cg.sweep.loop
      = (sweepLoop st was j seen stack out).map (listNoun identNoun)
  | 0, _, _, _ => by simp [evS, sweepLoop]
  | j + 1, seen, stack, out => by
    simp only [evS, if_true]
    rw [sweep_stepW (evS j) (fun _ _ h => evS_far j h) regsNoun K hK id was st (sweepLoop st was j)
      (sweepE_is regsNoun K hK id was st j) seen stack out, sweepLoop_succ]

/-- The loop of `+sweep` returns exactly what `sweepLoop` returns at some
fuel. -/
theorem sweep_loop_iff (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (was : FinMap Ident Unit) (st : SkaState FinMap R) (seen : FinMap Ident Unit)
    (stack : List (Ident × List Ident)) (out : List Ident) (x : Noun) :
    nock (sweepSubj regsNoun K id was st seen stack out) ska_cg.sweep.loop = some x ↔
      ∃ n r, sweepLoop st was n seen stack out = some r ∧ x = listNoun identNoun r := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := iterN_complete h
    have he := iterN_le_evS j _ _ x hj
    rw [sweepE_is regsNoun K hK id was st j] at he
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 he
    exact ⟨j, r, hr, rfl⟩
  · rintro ⟨n, r, hr, rfl⟩
    have he := sweepE_is regsNoun K hK id was st n seen stack out
    rw [hr] at he
    exact evS_le_nock n _ _ _ he

/-- The set `[id ~ ~]`, for any type of keys (an identity: `TKey.enc id` is
`identNoun id`, `identEnc`). -/
theorem setNoun_single {κ : Type} [DecidableEq κ] [TKey κ] (id : κ) :
    Treap.setNoun (Treap.ins (Treap.empty : FinMap κ Unit) id) = C (TKey.enc id) (C (A 0) (A 0)) := by
  have h := FinMap.putInF_setNoun (FinMap.empty : FinMap κ Unit) id
  rw [FinMap.setNoun_empty] at h
  have h2 : putInF mugF (TKey.enc id) (A 0) = some (C (TKey.enc id) (C (A 0) (A 0))) := by
    simp [putInF]
  rw [h2] at h
  exact (Option.some.inj h).symm.trans rfl

/-- The key of an identity is its noun. -/
theorem identEnc (id : Ident) : (TKey.enc id : Noun) = identNoun id := rfl

/-- `+sweep` (arm `93` of `K`): the gate returns exactly what `Ana.sweep`
returns at some fuel, on every state, in every context `K` with `ana` at
axis `31`. -/
theorem sweep_gate (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (was : FinMap Ident Unit) (st : SkaState FinMap R) (x : Noun) :
    nock (sweepS0 regsNoun K id was st) ska_cg.sweep.battery = some x ↔
      ∃ n r, Ana.sweep n id was st = some r ∧ x = listNoun identNoun r := by
  have hkids := kids_gate regsNoun K hK ska_cg.sweep.battery (identNoun id) (Treap.setNoun was) st
  have hrun : nock (sweepS0 regsNoun K id was st) ska_cg.sweep.battery
      = nock (sweepSubj regsNoun K id was st (Treap.ins Treap.empty id) [(id, kids st id)] [])
          ska_cg.sweep.loop := by
    simp only [sweepSubj, stackNoun, listNoun, setNoun_single, identEnc]
    unfold sweepS0
    nock_open ska_cg.sweep.battery
    simp only [nock_exec, hkids]
  rw [hrun]
  exact sweep_loop_iff regsNoun K hK id was st _ _ _ x

/-! ## The loop `live` of `+cull` -/

/-- A loop formula `lf` nested at most `j` deep, every other formula by
`nock`; `evS` is the instance for the loop of `+sweep`. -/
def evOne (lf : Noun) : Nat → Noun → Noun → Option Noun
  | 0 => fun s f => if f = lf then none else nock s f
  | j + 1 => fun s f => if f = lf then nockW (evOne lf j) s f else nock s f

theorem evOne_far (lf : Noun) (hlf : ∀ f, FFar f → f ≠ lf) (j : Nat) {s f : Noun} (h : FFar f) :
    evOne lf j s f = nock s f := by
  cases j <;> simp only [evOne, if_neg (hlf f h)]

theorem evOne_le_nock (lf : Noun) : ∀ (j : Nat) (s f : Noun), Below? (evOne lf j s f) (nock s f)
  | 0, s, f => by
    by_cases h : f = lf
    · intro a ha; simp [evOne, h] at ha
    · simp only [evOne, if_neg h]; exact Below?.refl _
  | j + 1, s, f => by
    by_cases h : f = lf
    · simp only [evOne, if_pos h]
      rw [nock_eq_nockW]
      exact nockW_mono (evOne_le_nock lf j) s f
    · simp only [evOne, if_neg h]; exact Below?.refl _

theorem iterN_le_evOne (lf : Noun) : ∀ (j : Nat) (s f : Noun), Below? (iterN j s f) (evOne lf j s f)
  | 0, _, _ => fun _ h => by simp [iterN] at h
  | j + 1, s, f => by
    by_cases h : f = lf
    · simp only [evOne, if_pos h, iterN_succ]
      exact nockW_mono (iterN_le_evOne lf j) s f
    · simp only [evOne, if_neg h]; exact iterN_sound _ s f

/-- The subject of the loop `live` of `+cull`: `[loop [live [q [members c0]]]]`
with `c0 = [cull-battery [[id st] K]]`, the subject of `+cull`. -/
noncomputable def liveSubj (regsNoun : R → Noun) (K : Noun) (id : Ident) (st : SkaState FinMap R)
    (members : FinMap Ident Unit) (q : List Ident) (live : FinMap Ident Unit) : Noun :=
  C ska_cg.cull.loop (C (Treap.setNoun live) (C (listNoun identNoun q) (C (Treap.setNoun members)
    (C ska_cg.cull.battery (C (C (identNoun id) (st.toNoun regsNoun)) K)))))

/-- One turn of the loop `live`, with its calls to itself as `go`. -/
noncomputable def liveStepH (st : SkaState FinMap R) (members : FinMap Ident Unit)
    (go : List Ident → FinMap Ident Unit → Option (FinMap Ident Unit)) :
    List Ident → FinMap Ident Unit → Option (FinMap Ident Unit)
  | [], live => some live
  | i :: q, live =>
    if Treap.has live i = true ∨ Treap.has members i = false then go q live
    else go (q ++ kids st i) (Treap.ins live i)

theorem liveLoop_succ (st : SkaState FinMap R) (members : FinMap Ident Unit) (n : Nat) :
    liveLoop st members (n + 1) = liveStepH st members (liveLoop st members n) := by
  funext q live
  match q with
  | [] => rfl
  | i :: q => rfl

theorem slot_st_g (regsNoun : R → Noun) (st : SkaState FinMap R) :
    slot? 2 (st.toNoun regsNoun) = some (Treap.toNoun FDatum.toNoun st.g) := by
  simp [SkaState.toNoun, nock_exec]

set_option maxHeartbeats 1000000 in
/-- One turn of the loop `live` of `+cull` over an evaluator `c` that is
`nock` off `FFar`, given what `c` returns on the loop's calls to itself. -/
theorem live_stepW (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (st : SkaState FinMap R) (members : FinMap Ident Unit)
    (go : List Ident → FinMap Ident Unit → Option (FinMap Ident Unit))
    (hgo : ∀ q live, c (liveSubj regsNoun K id st members q live) ska_cg.cull.loop
      = (go q live).map Treap.setNoun)
    (q : List Ident) (live : FinMap Ident Unit) :
    nockW c (liveSubj regsNoun K id st members q live) ska_cg.cull.loop
      = (liveStepH st members go q live).map Treap.setNoun := by
  have hl2 := K_layer2 hK
  match q with
  | [] =>
    nockW_open ska_cg.cull.loop
    simp (disch := ffar_disch) [nock_exec, hcf, liveSubj, listNoun, liveStepH]
  | i :: q =>
    have h1 := hgo q live
    have h2 := hgo (q ++ kids st i) (Treap.ins live i)
    simp only [liveSubj] at h1 h2
    have hs := has_in_setNoun live i
    have hm := has_in_setNoun members i
    have hp := put_in_setNoun live i
    simp only [TKey.enc] at hs hm hp
    have hgg := git_g_pill st.g i
    have htap := tap_in_setNoun (Ana.gitG st.g i).callees
    have hturn : nock (C turn.battery (C (C (listN ((Treap.tap (Ana.gitG st.g i).callees).map
        fun e => TKey.enc e.1)) (C (C (A 0) (A 13)) (C (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (A 0))))
          (liveSubj regsNoun K id st members (i :: q) live)))) layer2)) turn.battery
        = some (listNoun identNoun (kids st i)) := by
      rw [turn_gate layer2 homoIn_layer2 _ _ _ (fun x => match x with | Noun.cell _ b => b | _ => A 0) _
        (by
          intro x hx
          obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
          simp [nock_exec, TKey.enc, CalleeEntry.toNoun]),
        List.map_map, Ana.kids, listNoun_map_listN, List.map_map]
      rfl
    simp only [liveSubj, listNoun] at hturn
    have hweld : nock (C weld.battery (C (C (listNoun identNoun q) (listNoun identNoun (kids st i)))
        layer2)) weld.battery = some (listNoun identNoun (q ++ kids st i)) := by
      rw [listNoun_map_listN, listNoun_map_listN, listNoun_map_listN, List.map_append]
      exact weld_gate_list layer2 _ _
    nockW_open ska_cg.cull.loop
    cases e1 : Treap.has live i <;> cases e2 : Treap.has members i <;>
      simp (disch := ffar_disch) [nock_exec, hcf, liveSubj, listNoun, liveStepH, hl2, hK, in_arm,
        in.arm_at, in.has.arm_at, has_in_arm, hs, hm, in.put.arm_at, put_in_arm, hp, e1, e2, h1, h2,
        slot_st_g, git_g.arm_at, git_g_arm, hgg, FDatum.toNoun, in.tap.arm_at, htap, turn.arm_at,
        turn_arm, hturn, weld.arm_at, weld_arm, hweld]

theorem FFar.ne_live {f : Noun} (h : FFar f) : f ≠ ska_cg.cull.loop :=
  fun e => h.2.2.2.2.2.2.2.2.1 (e ▸ rfl)

/-- Under `evOne` of the loop `live`, `j` deep, the loop computes `liveLoop`
at fuel `j`, exactly. -/
theorem liveE_is (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (st : SkaState FinMap R) (members : FinMap Ident Unit) :
    ∀ (j : Nat) (q : List Ident) (live : FinMap Ident Unit),
    evOne ska_cg.cull.loop j (liveSubj regsNoun K id st members q live) ska_cg.cull.loop
      = (liveLoop st members j q live).map Treap.setNoun
  | 0, _, _ => by simp [evOne, liveLoop]
  | j + 1, q, live => by
    simp only [evOne, if_true]
    rw [live_stepW (evOne ska_cg.cull.loop j)
      (fun _ _ h => evOne_far _ (fun _ h' => h'.ne_live) j h) regsNoun K hK id st members
      (liveLoop st members j) (liveE_is regsNoun K hK id st members j) q live, liveLoop_succ]

/-- The loop `live` of `+cull` returns exactly what `liveLoop` returns at
some fuel. -/
theorem live_loop_iff (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (st : SkaState FinMap R) (members : FinMap Ident Unit) (q : List Ident) (live : FinMap Ident Unit)
    (x : Noun) :
    nock (liveSubj regsNoun K id st members q live) ska_cg.cull.loop = some x ↔
      ∃ n r, liveLoop st members n q live = some r ∧ x = Treap.setNoun r := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := iterN_complete h
    have he := iterN_le_evOne ska_cg.cull.loop j _ _ x hj
    rw [liveE_is regsNoun K hK id st members j] at he
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 he
    exact ⟨j, r, hr, rfl⟩
  · rintro ⟨n, r, hr, rfl⟩
    have he := liveE_is regsNoun K hK id st members n q live
    rw [hr] at he
    exact evOne_le_nock _ n _ _ _ he

end Compiler
end Formalization
