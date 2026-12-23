import lemmas.Link.Mold.Ana
import lemmas.Link.State.Molds
import lemmas.Compiler.TreapSet
import lemmas.Compiler.CapeSize
import lemmas.Hoon.DelBy
import lemmas.Hoon.SetFolds
import lemmas.Pill.Arm.Ska_cg

/-!
# `+pop` and `+dirty` of the inner core of `+ska-callgraph` (helper k1)

The Nock of the two gates run by hand: a port of `pop_gate` (`lemmas/Compiler/SkaCore.lean`) and `dirty_gate`
(`lemmas/Compiler/SkaArms.lean`), whose modules are not live.  There the context `K` of the gate holds the WHOLE analysis core
`ana` at axis 31; a bell knows of it only what the gate runs, so here the part at 31 is any noun `x` with the
parts that are read: `+git-g` and the second layer of the library (`AnaIn`), `+mi` for `+pop`, the first layer for `+dirty`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock Pill SkaModel Hoon SkaModel.Ana Compiler

variable {R : Type}

/-- What `+pop` and `+dirty` read of the analysis core. -/
abbrev AnaIn (x : Noun) : Prop :=
  slot? 4 x = some git_g.arm ∧ slot? 8191 x = some layer2

theorem AnaIn.gitG {x : Noun} (h : AnaIn x) : GitGIn x :=
  ⟨layer2, h.2, by.arm_at, fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩

theorem AnaIn.miIn {x : Noun} (h : AnaIn x) : MiIn x := ⟨h.gitG, layer2, h.2, gorIn_morIn_layer2.2⟩

theorem K_layer2 {K x : Noun} (h : slot? 31 K = some x) (hx : AnaIn x) : slot? 131071 K = some layer2 :=
  (slot_part (b := 8191) (m := 131071) h (by rfl) (by rfl) (by rfl)).symm.trans hx.2

theorem identNoun_eq_iff (a b : Ident) : identNoun a = identNoun b ↔ a = b :=
  ⟨TKey.enc_inj a b, fun h => h ▸ rfl⟩

set_option maxHeartbeats 1000000 in
/-- `+pop`: the loop over the stack (`Ana.popGo`), which the gate runs by
kicking itself on the state it changed, on every stack `l` of the state.  It
reads `+git-g`, `+put:mi` and `+put:by`, `+del:by` of layer 2 through `ana` at
axis `31` of its context `K`. -/
theorem pop_gate (regsNoun : R → Noun) (K : Noun) {x : Noun} (hK : slot? 31 K = some x) (hx : AnaIn x) (hmx : slot? 84 x = some mi.arm) (id : Ident) :
    ∀ (l : List Ident) (st : SkaState FinMap R), st.stk = l →
    nock (C ska_cg.pop.battery (C (C (identNoun id) (st.toNoun regsNoun)) K)) ska_cg.pop.battery
      = (Ana.popGo id l st).map (SkaState.toNoun regsNoun)
  | [], st, hs => by
    obtain ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ := st
    simp only at hs; subst hs
    nock_open ska_cg.pop.battery
    simp [nock_exec, SkaState.toNoun, listNoun, Ana.popGo]
  | top :: rest, st, hs => by
    obtain ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ := st
    simp only at hs; subst hs
    have hl2 := K_layer2 hK hx
    have hgx := hx.1
    have hdo : nock (C by.del.battery (C (identNoun top) (C by.battery (C (Treap.toNoun A order) layer2))))
        by.del.battery = some (Treap.toNoun A (Treap.del order top)) :=
      del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun A order top)
    have hdt : nock (C by.del.battery (C (identNoun top) (C by.battery
        (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) layer2))))
        by.del.battery = some (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) (Treap.del ticks top)) :=
      del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun _ ticks top)
    have hgg := git_g_gate x hx.gitG g top
    have hpg : ∀ d' : FDatum FinMap, nock (C by.put.battery (C (C (identNoun top) d'.toNoun)
        (C by.battery (C (Treap.toNoun FDatum.toNoun g) layer2)))) by.put.battery
        = some (Treap.toNoun FDatum.toNoun (Treap.put g top d')) := fun d' =>
      put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun FDatum.toNoun g top d')
    have hpm := fun d' => mi_put_gate x hx.miIn done top d'
    have hsv : Sock.void.toNoun = A 0x64696f76 := rfl
    have hdun : Sock.dunno.toNoun = C (A 1) (A 0) := rfl
    have hsm : ∀ c n, (Sock.mk c n).toNoun = C c.toNoun n := fun _ _ => rfl
    generalize hd : Ana.gitG g top = d at hgg ⊢
    obtain ⟨dc, dn, dl, di, ds, dp, dm, da⟩ := d
    nock_open ska_cg.pop.battery
    cases dp with
    | void =>
      have h1 := hpg ⟨dc, dn, dl, di, ds, Sock.dunno, dm, da⟩
      have h2 := hpm ⟨dc, dn, dl, di, ds, Sock.dunno, dm, da⟩
      have ih := pop_gate regsNoun K hK hx hmx id rest ⟨Treap.put g top ⟨dc, dn, dl, di, ds, Sock.dunno, dm, da⟩, putMi done top ⟨dc, dn, dl, di, ds, Sock.dunno, dm, da⟩,
        Treap.del order top, rest, next, moved, tick, Treap.del ticks top, regs, stats⟩ rfl
      simp only [SkaState.toNoun] at ih
      simp only [FDatum.toNoun, hdun, hsv] at h1 h2 hgg ih
      by_cases ht : top = id
      · subst ht
        simp [nock_exec, SkaState.toNoun, listNoun, Ana.popGo, hK, hl2, by_arm, by.del.arm_at, hdo, hdt,
          hgx, git_g_arm, hgg, hd, by.put.arm_at, h1, hmx,
          mi_arm, mi.put.arm_at, mi_put_arm, h2, eqCode]
      · have h' : identNoun top ≠ identNoun id := fun e => ht ((identNoun_eq_iff _ _).1 e)
        simp [nock_exec, SkaState.toNoun, listNoun, Ana.popGo, hK, hl2, by_arm, by.del.arm_at, hdo, hdt,
          hgx, git_g_arm, hgg, hd, by.put.arm_at, h1, hmx,
          mi_arm, mi.put.arm_at, mi_put_arm, h2, eqCode, ht, h', ih]
    | mk c n =>
      have h1 := hpg ⟨dc, dn, dl, di, ds, Sock.mk c n, dm, da⟩
      have h2 := hpm ⟨dc, dn, dl, di, ds, Sock.mk c n, dm, da⟩
      have ih := pop_gate regsNoun K hK hx hmx id rest ⟨Treap.put g top ⟨dc, dn, dl, di, ds, Sock.mk c n, dm, da⟩, putMi done top ⟨dc, dn, dl, di, ds, Sock.mk c n, dm, da⟩,
        Treap.del order top, rest, next, moved, tick, Treap.del ticks top, regs, stats⟩ rfl
      simp only [SkaState.toNoun] at ih
      simp only [FDatum.toNoun, hsm] at h1 h2 hgg ih
      by_cases ht : top = id
      · subst ht
        simp [nock_exec, SkaState.toNoun, listNoun, Ana.popGo, hK, hl2, by_arm, by.del.arm_at, hdo, hdt,
          hgx, git_g_arm, hgg, hd, by.put.arm_at, h1, hmx,
          mi_arm, mi.put.arm_at, mi_put_arm, h2, eqCode]
      · have h' : identNoun top ≠ identNoun id := fun e => ht ((identNoun_eq_iff _ _).1 e)
        simp [nock_exec, SkaState.toNoun, listNoun, Ana.popGo, hK, hl2, by_arm, by.del.arm_at, hdo, hdt,
          hgx, git_g_arm, hgg, hd, by.put.arm_at, h1, hmx,
          mi_arm, mi.put.arm_at, mi_put_arm, h2, eqCode, ht, h', ih]

/-- `+pop` against `Ana.pop`. -/
theorem pop_gate' (regsNoun : R → Noun) (K : Noun) {x : Noun} (hK : slot? 31 K = some x) (hx : AnaIn x) (hmx : slot? 84 x = some mi.arm) (id : Ident)
    (st : SkaState FinMap R) :
    nock (C ska_cg.pop.battery (C (C (identNoun id) (st.toNoun regsNoun)) K)) ska_cg.pop.battery
      = (Ana.pop id st).map (SkaState.toNoun regsNoun) :=
  pop_gate regsNoun K hK hx hmx id st.stk st rfl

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
    {x : Noun} (hK : slot? 31 K = some x) (hx : AnaIn x) (hl1 : slot? 262143 K = some layer1) (ticks : FinMap Ident (Nat × Nat)) (ce : CalleeEntry) :
    nock (C ska_cg.dirty.gate (C ce.toNoun (C (A ran) (C dbat (C (C mN (C gN (C doneN (C orderN
      (C stkN (C nextN (C movedN (C tickN
        (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) rest))))))))) K)))))
      ska_cg.dirty.gate
      = some (loob (decide (ran ≤ (Treap.gut ticks ce.id (0, 0)).2))) := by
  have hl2 := K_layer2 hK hx
  have hgx := hx.1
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
theorem dirty_gate (regsNoun : R → Noun) (K : Noun) {x : Noun} (hK : slot? 31 K = some x) (hx : AnaIn x) (hl1 : slot? 262143 K = some layer1) (m : Ident)
    (st : SkaState FinMap R) :
    nock (C ska_cg.dirty.battery (C (C (identNoun m) (st.toNoun regsNoun)) K)) ska_cg.dirty.battery
      = some (loob (Ana.dirty m st)) := by
  obtain ⟨g, done, order, stk, next, moved, tick, ticks, regs, stats⟩ := st
  have hl2 := K_layer2 hK hx
  have hgx := hx.1
  have hgg := git_g_gate x hx.gitG g m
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
      intro y hy
      obtain ⟨ce, -, rfl⟩ := (mem_preorder_setNoun dc y).1 hy
      refine (dirty_test _ _ _ _ _ _ _ _ _ _ _ _ hK hx hl1 ticks ce).trans ?_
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
    hgx, git_g_arm, hgg, FDatum.toNoun, in_arm, in.arm_at, in.any.arm_at, any_in_arm, Ana.dirty, hd]
  exact hany

/-! ## In the form of the generated layer two -/

/-- The four parts, from their places in the context of the gate. -/
theorem anaIn_of {K : Noun} (h2 : slot? 131071 K = some layer2) (hg : slot? 124 K = some git_g.arm) :
    ∃ x, slot? 31 K = some x ∧ AnaIn x := by
  have hx : ∃ x, slot? 31 K = some x := by
    cases e : slot? 31 K with
    | some x => exact ⟨x, rfl⟩
    | none =>
      have h' : slot? 124 K = none := by
        have hp : axisPath 124 = some ([true, true, true, true] ++ [false, false]) := by rfl
        have hq : axisPath 31 = some [true, true, true, true] := by rfl
        simp only [slot?, hq] at e
        simp only [slot?, hp]
        rw [slotAtPath_append, e]; rfl
      rw [h'] at hg; cases hg
  obtain ⟨x, hx⟩ := hx
  exact ⟨x, hx, (slot_part (b := 4) (m := 124) hx (by rfl) (by rfl) (by rfl)).trans hg,
    (slot_part (b := 8191) (m := 131071) hx (by rfl) (by rfl) (by rfl)).trans h2⟩

theorem pop_l2 (lib : Lib) {ctx : Noun} (h2 : slot? 131071 ctx = some layer2)
    (hg : slot? 124 ctx = some git_g.arm) (hm : slot? 2004 ctx = some mi.arm) (id : Ident)
    (s r : SkaState FinMap Total.Regs) (e : Ana.pop id s = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ska_cg.pop.battery (C (C (identNoun id) (skaStateNoun s)) ctx)) ska_cg.pop.battery
      = some (Tone.zero (skaStateNoun r)) := by
  obtain ⟨x, hK, hx⟩ := anaIn_of h2 hg
  exact minkR_of_nock lib gul tr ((pop_gate' Total.Regs.toNoun ctx hK hx ((slot_part (b := 84) (m := 2004) hK (by rfl) (by rfl) (by rfl)).trans hm) id s).trans (by rw [e]; rfl))

theorem dirty_l2 (lib : Lib) {ctx : Noun} (h2 : slot? 131071 ctx = some layer2) (h1 : slot? 262143 ctx = some layer1)
    (hg : slot? 124 ctx = some git_g.arm) (m : Ident)
    (s : SkaState FinMap Total.Regs) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ska_cg.dirty.battery (C (C (identNoun m) (skaStateNoun s)) ctx)) ska_cg.dirty.battery
      = some (Tone.zero (flag (Ana.dirty m s))) := by
  obtain ⟨x, hK, hx⟩ := anaIn_of h2 hg
  exact minkR_of_nock lib gul tr (dirty_gate Total.Regs.toNoun ctx hK hx h1 m s)

end Link
end Formalization

#print axioms Formalization.Link.pop_l2
#print axioms Formalization.Link.dirty_l2
