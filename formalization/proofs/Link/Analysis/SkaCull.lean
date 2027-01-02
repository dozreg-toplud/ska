import proofs.Link.Analysis.SkaArms
import proofs.Link.Hoon.DifIn
import proofs.Link.Hoon.ListsMore
import proofs.Nock.KernelRfl

/-!
# `+cull` of the core of `+ska-callgraph`

The arm `10` of the core `K` (`SkaCore.lean`) against `Ana.cull`, in every
context `K` with `ana` at axis `31`.

```hoon
++  cull
  |=  [id=identity st=ska-state]
  ^-  ska-state
  =/  members=(set identity)  (silt (above id stk.st))
  =/  live=(set identity)  ...                      ::  the loop live
  =/  dead=(set identity)  (~(dif in members) live)
  ?:  =(~ dead)  st
  =.  culled.stats.st  (add culled.stats.st ~(wyt in dead))
  =.  stk.st  (skip stk.st ~(has in dead))
  =.  moved.st  (~(dif in moved.st) dead)
  %-  ~(rep in dead)
  |=  [i=identity =_st]
  %=  st
    order  (~(del by order.st) i)
    ticks  (~(del by ticks.st) i)
    g      (~(del by g.st) i)
  ==
```

The generated files name no noun of `+silt` (arm `767` of layer 2), so it is
defined here (`siltArm`, `silt_arm_at`, checked by the kernel).  `+silt` is `+gas:in` from `~`.
The sample of the gate of `+rep` is `[*identity st]`; the bunt of
`identity` is computed by the mold at arm `378` of the tail of `ana`
(`identBunt`; that the mold computes it is a hypothesis of `cull_runW`, `SkaAnalyze.lean`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-! ## `+silt` -/

/-- The battery of the gate `+silt`. -/
def siltBattery : Noun := C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))))

/-- The arm `+silt` of layer 2. -/
def siltArm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) siltBattery) (C (A 0) (A 1))))

theorem silt_arm_at : slot? 767 layer2 = some siltArm := by kernel_rfl

@[nock_exec] theorem silt_arm (d : Noun) : nock d siltArm = some (C siltBattery (C (A 0) d)) := by
  unfold siltArm; simp only [nock_exec]

theorem gas_in_gate (l : List Noun) (a out : Noun) (h : gasInF mugF a l = some out) :
    nock (C in.gas.battery (C (listN l) (C in.battery (C a layer2)))) in.gas.battery = some out := by
  nock_open in.gas.battery
  simp only [nock_exec, gas_in_loop layer2 gorIn_morIn_layer2 l a out h]

/-- `+silt` is `+gas:in` from the empty set. -/
theorem silt_gate (l : List Noun) (out : Noun) (h : gasInF mugF (A 0) l = some out) :
    nock (C siltBattery (C (listN l) layer2)) siltBattery = some out := by
  have hg := gas_in_gate l (A 0) out h
  unfold siltBattery
  simp [nock_exec, in_arm, in.arm_at, in.gas.arm_at, gas_in_arm, hg]

/-! ## Sets of identities as nouns -/

theorem get_foldl_ins : ∀ (l : List Ident) (m : FinMap Ident Unit) (k : Ident),
    Treap.get (l.foldl Treap.ins m) k = some () ↔ k ∈ l ∨ Treap.get m k = some ()
  | [], m, k => by simp
  | x :: l, m, k => by
    rw [List.foldl_cons, get_foldl_ins l (Treap.ins m x) k]
    show k ∈ l ∨ Treap.get (Treap.put m x ()) k = some () ↔ _
    rw [Treap.get_put]
    by_cases e : k = x
    · subst e; simp
    · simp [e]

/-- `+silt` of a list of identities is the noun of `Treap.silt`. -/
theorem silt_setNoun (l : List Ident) :
    gasInF mugF (A 0) (l.map identNoun) = some (Treap.setNoun (Treap.silt l : FinMap Ident Unit)) := by
  obtain ⟨out, h, hs, hh⟩ := gasInF_spec (mug := mugF) (l.map identNoun) (A 0) isSet_nil
  rw [h]
  congr 1
  apply isSet_ext hs (FinMap.isSet_setNoun _)
  intro kn
  rw [hh, FinMap.has_setNoun]
  have e := get_foldl_ins l Treap.empty
  simp only [Treap.get_empty] at e
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      exact ⟨k, (e k).2 (Or.inl hk), rfl⟩
    · exact absurd h not_has_atom
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ∈ l := by
      rcases (e k).1 hk with h | h
      · exact h
      · cases h
    exact Or.inl (List.mem_map.2 ⟨k, hk', rfl⟩)

theorem get_foldl_del (k : Ident) : ∀ (L : List (Ident × Unit)) (s : FinMap Ident Unit),
    Treap.get (L.foldl (fun s k => Treap.del s k.1) s) k
      = if k ∈ L.map Prod.fst then none else Treap.get s k
  | [], s => by simp
  | x :: L, s => by
    rw [List.foldl_cons, get_foldl_del k L, Treap.get_del]
    by_cases e : k = x.1
    · simp [e]
    · by_cases h : k ∈ L.map Prod.fst <;> simp [e, h]

theorem get_dif (a b : FinMap Ident Unit) (k : Ident) :
    Treap.get (Treap.dif a b) k = if Treap.has b k then none else Treap.get a k := by
  unfold Treap.dif
  rw [get_foldl_del]
  congr 1
  apply propext
  simp only [List.mem_map, Treap.has]
  constructor
  · rintro ⟨⟨k', u⟩, hk, rfl⟩
    cases u
    rw [(Treap.mem_tap b k' ()).1 hk]; rfl
  · intro h
    cases e : Treap.get b k with
    | none => rw [e] at h; cases h
    | some u => cases u; exact ⟨(k, ()), (Treap.mem_tap b k ()).2 e, rfl⟩

/-- `+dif:in` of two sets of identities is the noun of `Treap.dif`. -/
theorem dif_setNoun (a b : FinMap Ident Unit) :
    difInF mugF (Treap.setNoun a) (Treap.setNoun b) = some (Treap.setNoun (Treap.dif a b)) := by
  obtain ⟨out, h, hs, hh⟩ := difInF_spec (FinMap.isSet_setNoun b) _ (FinMap.isSet_setNoun a)
  show difInF mugF (FinMap.setNoun a) (FinMap.setNoun b) = _
  rw [h]
  congr 1
  apply isSet_ext hs (FinMap.isSet_setNoun _)
  intro kn
  rw [hh, FinMap.has_setNoun, FinMap.has_setNoun, FinMap.has_setNoun]
  have hd := get_dif a b
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hn⟩
    refine ⟨k, ?_, rfl⟩
    show Treap.get (Treap.dif a b) k = some ()
    rw [hd]
    have : Treap.has b k = false := by
      cases e : Treap.has b k
      · rfl
      · exfalso; apply hn
        refine ⟨k, ?_, rfl⟩
        simp only [Treap.has] at e
        cases e' : Treap.get b k with
        | none => rw [e'] at e; cases e
        | some u => cases u; exact e'
    rw [this]; exact hk
  · rintro ⟨k, hk, rfl⟩
    have hk' : Treap.get (Treap.dif a b) k = some () := hk
    rw [hd] at hk'
    cases e : Treap.has b k
    · rw [e] at hk'
      refine ⟨⟨k, hk', rfl⟩, ?_⟩
      rintro ⟨k', hk'', he⟩
      rw [← TKey.enc_inj _ _ he] at hk''
      have : Treap.has b k = true := by
        show (Treap.get b k).isSome = true
        rw [show Treap.get b k = b.1 k from rfl, hk'']; rfl
      rw [e] at this; cases this
    · rw [e] at hk'; simp at hk'

/-- The noun of a set is `~` exactly when the set is empty. -/
theorem setNoun_nil_iff (m : FinMap Ident Unit) : Treap.setNoun m = A 0 ↔ Treap.tap m = [] := by
  constructor
  · intro h
    have e := tapList_setNoun m
    rw [show FinMap.setNoun m = Treap.setNoun m from rfl, h] at e
    simp [tapList] at e
    exact e
  · intro h
    apply isSet_ext (FinMap.isSet_setNoun m) isSet_nil
    intro kn
    rw [FinMap.has_setNoun]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have := (Treap.mem_tap m k ()).2 hk
      rw [h] at this; cases this
    · intro h'; exact absurd h' not_has_atom

theorem preorder_toMap : ∀ a : Noun, preorder (toMap a) = (preorder a).map (fun n => C n (A 0))
  | Noun.atom k => by simp [preorder]
  | Noun.cell n (Noun.atom k) => by simp [preorder]
  | Noun.cell n (Noun.cell l r) => by
    rw [toMap_node]
    simp only [preorder, preorder_toMap l, preorder_toMap r, List.map_cons, List.map_append]

/-- The pre-order of `+rep` on the noun of a set lists `Treap.rap` of it. -/
theorem preorder_setNoun (m : FinMap Ident Unit) :
    preorder (Treap.setNoun m) = (Treap.rap m).map fun e => identNoun e.1 := by
  apply map_cell_inj (A 0)
  rw [← preorder_toMap, show Treap.setNoun m = FinMap.setNoun m from rfl, FinMap.toMap_setNoun,
    FinMap.preorder_toNoun, List.map_map]
  rfl

theorem length_preorder : ∀ a : Noun, (preorder a).length = (tapList a).length
  | Noun.atom k => by simp [preorder, tapList]
  | Noun.cell n (Noun.atom k) => by simp [preorder, tapList]
  | Noun.cell n (Noun.cell l r) => by
    simp only [preorder, tapList, List.length_cons, List.length_append, length_preorder l,
      length_preorder r]
    omega

theorem wyt_setNoun (m : FinMap Ident Unit) : (preorder (Treap.setNoun m)).length = Treap.wyt m := by
  rw [length_preorder, show Treap.setNoun m = FinMap.setNoun m from rfl, tapList_setNoun, List.length_map]
  rfl

/-! ## The bunt of `identity` -/

/-- The bunt of `identity`, as the mold at arm `378` of the tail of `ana`
computes it. -/
def identBunt : Noun := C (C (A 1) (A 0)) (C (A 0) (A 0))

/-- The formula of `+cull` that computes the bunt, kept whole so that `simp`
does not take it apart. -/
def buntF : Noun := C (A 7) (C (C (A 9) (C (A 378) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

/-! ## The gate of `+rep` -/

/-- What the gate of `+rep` in `+cull` does to the state for one member. -/
noncomputable def cullDel (st : SkaState FinMap R) (i : Ident) : SkaState FinMap R :=
  { st with order := Treap.del st.order i, ticks := Treap.del st.ticks i, kons := Treap.del st.kons i, g := Treap.del st.g i }

/-- The gate of `+rep` in `+cull`: three `+del:by`, on every state, in a
context `ctx` that holds layer 2 at its axis `0x3fffff`. -/
theorem cull_rep_gate (regsNoun : R → Noun) (ctx : Noun) (hl2 : slot? 0x3fffff ctx = some layer2)
    (i : Ident) (st : SkaState FinMap R) :
    nock (C ska_cg.cull.gate (C (C (identNoun i) (st.toNoun regsNoun)) ctx)) ska_cg.cull.gate
      = some ((cullDel st i).toNoun regsNoun) := by
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  have hdo : nock (C by.del.battery (C (identNoun i) (C by.battery (C (Treap.toNoun A order) layer2))))
      by.del.battery = some (Treap.toNoun A (Treap.del order i)) :=
    del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun A order i)
  have hdt : nock (C by.del.battery (C (identNoun i) (C by.battery
      (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) layer2))))
      by.del.battery = some (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) (Treap.del ticks i)) :=
    del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun _ ticks i)
  have hdg : nock (C by.del.battery (C (identNoun i) (C by.battery (C (Treap.toNoun FDatum.toNoun g) layer2))))
      by.del.battery = some (Treap.toNoun FDatum.toNoun (Treap.del g i)) :=
    del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun FDatum.toNoun g i)
  have hdk : nock (C by.del.battery (C (identNoun i) (C by.battery (C (Treap.toNoun Cape.toNoun kons) layer2))))
      by.del.battery = some (Treap.toNoun Cape.toNoun (Treap.del kons i)) :=
    del_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.delF_toNoun Cape.toNoun kons i)
  nock_open ska_cg.cull.gate
  simp [nock_exec, SkaState.toNoun, hl2, by_arm, by.arm_at, by.del.arm_at, hdo, hdt, hdg, hdk, cullDel]

/-- The loop of `+rep` with a gate known on the nodes of the tree and on the
accumulators `toN s`. -/
theorem rep_loop_on {σ : Type} (toN : σ → Noun) (gf : Noun → σ → σ) (B ctx bp e bc : Noun) :
    ∀ (a : Noun), Tree a → ∀ (s : σ),
    (∀ x ∈ preorder a, ∀ s, nock (C bp (C (C x (toN s)) bc)) bp = some (toN (gf x s))) →
    nock (C by.rep.loop (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))))
      by.rep.loop = some (toN ((preorder a).foldl (fun s x => gf x s) s)) := by
  intro a ha
  induction ha with
  | nil =>
    intro s _
    nock_open by.rep.loop
    simp [nock_exec, preorder]
  | @node n l r _ _ ihl ihr =>
    intro s hf
    have hn := hf n (by simp [preorder]) s
    have hl := ihl (gf n s) (fun x hx s => hf x (by simp [preorder, hx]) s)
    have hr := fun s' => ihr s' (fun x hx s => hf x (by simp [preorder, hx]) s)
    nock_open by.rep.loop
    simp [nock_exec, preorder, hn, hl, hr, List.foldl_append]

theorem rep_gate_on {σ : Type} (toN : σ → Noun) (gf : Noun → σ → σ) (B ctx bp e bc : Noun)
    (a : Noun) (ha : Tree a) (s : σ)
    (hf : ∀ x ∈ preorder a, ∀ s, nock (C bp (C (C x (toN s)) bc)) bp = some (toN (gf x s))) :
    nock (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))) by.rep.battery
      = some (toN ((preorder a).foldl (fun s x => gf x s) s)) := by
  nock_open by.rep.battery
  simp only [nock_exec, rep_loop_on toN gf B ctx bp e bc a ha s hf]

/-! ## The battery of `+cull` -/

theorem slot_K22 {K : Noun} (h : slot? 2 K = some ska_cg.k_bat) : slot? 22 K = some ska_cg.above.arm := by
  cases K with
  | atom n => simp [nock_exec] at h
  | cell b t =>
    have hb : b = ska_cg.k_bat := by simpa [nock_exec] using h
    subst hb
    simp only [nock_exec]

@[nock_exec] theorem above_arm (d : Noun) :
    nock d ska_cg.above.arm = some (C ska_cg.above.battery (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0)) d)) := by
  nock_open ska_cg.above.arm; simp only [nock_exec]

theorem K_tail63 {K : Noun} (h : slot? 31 K = some ana) : slot? 63 K = slot? 3 ana := by
  have h' : slot? 31 K = slot? 1 ana := by rw [h]; rfl
  have := slot_spine (by omega) (by omega) h' 1
  simp only [show 2 ^ 1 * (31 + 1) - 1 = 63 from rfl, show 2 ^ 1 * (1 + 1) - 1 = 3 from rfl] at this
  exact this

/-- The tail of `ana`. -/
noncomputable def anaTail : Noun := (slot? 3 ana).getD (A 0)

theorem ana_tail : slot? 3 ana = some anaTail := by kernel_rfl

theorem decode_ident (i : Ident) : (FinMap.decode? (identNoun i) : Option Ident) = some i :=
  FinMap.decode?_enc i

/-- One step of the `+rep` of `+cull` on a node of the set's noun. -/
noncomputable def cullStep (x : Noun) (s : SkaState FinMap R) : SkaState FinMap R :=
  match (FinMap.decode? x : Option Ident) with
  | some i => cullDel s i
  | none => s

theorem foldl_cullStep (dead : FinMap Ident Unit) (st0 : SkaState FinMap R) :
    (preorder (Treap.setNoun dead)).foldl (fun s x => cullStep x s) st0
      = (Treap.rap dead).foldl (fun st i => cullDel st i.1) st0 := by
  rw [preorder_setNoun, List.foldl_map]
  congr 1
  funext s e
  simp only [cullStep, show identNoun e.1 = TKey.enc e.1 from rfl, FinMap.decode?_enc]

/-- `+rep` of the gate of `+cull` over the noun of `dead`, in a context that
holds layer 2 at `0x3fffff`. -/
theorem cull_rep (regsNoun : R → Noun) (dead : FinMap Ident Unit) (st0 : SkaState FinMap R) (ctx : Noun)
    (hc : slot? 0x3fffff ctx = some layer2) :
    nock (C by.rep.battery (C (C ska_cg.cull.gate (C (C identBunt (st0.toNoun regsNoun)) ctx))
      (C in.battery (C (Treap.setNoun dead) layer2)))) by.rep.battery
      = some (((Treap.rap dead).foldl (fun st i => cullDel st i.1) st0).toNoun regsNoun) := by
  rw [rep_gate_on (SkaState.toNoun regsNoun) cullStep in.battery layer2 ska_cg.cull.gate identBunt ctx
    (Treap.setNoun dead) (Tree.of_isSet (FinMap.isSet_setNoun dead)) st0 (by
      intro x hx s
      rw [preorder_setNoun] at hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      rw [cull_rep_gate regsNoun ctx hc e.1 s]
      simp only [cullStep, show identNoun e.1 = TKey.enc e.1 from rfl, FinMap.decode?_enc]),
    foldl_cullStep]

/-- `+skip` of the stack with `~(has in dead)`. -/
theorem cull_skip (dead : FinMap Ident Unit) (stk : List Ident) :
    nock (C skip.battery (C (C (listNoun identNoun stk) (C in.has.battery (C (A 0)
      (C in.battery (C (Treap.setNoun dead) layer2))))) layer2)) skip.battery
      = some (listNoun identNoun (stk.filter (fun i => !Treap.has dead i))) := by
  rw [listNoun_map_listN, listNoun_map_listN, skip_gate layer2 in.has.battery (A 0)
    (C in.battery (C (Treap.setNoun dead) layer2))
    (fun x => match (FinMap.decode? x : Option Ident) with | some i => Treap.has dead i | none => false) _ (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      have h := has_in_setNoun dead i
      rw [show identNoun i = TKey.enc i from rfl, h, FinMap.decode?_enc])]
  simp [List.filter_map, Function.comp_def, decode_ident]

/-- The subject of `+cull` as its gate is slammed. -/
noncomputable def cullS0 (regsNoun : R → Noun) (K : Noun) (id : Ident) (st : SkaState FinMap R) : Noun :=
  C ska_cg.cull.battery (C (C (identNoun id) (st.toNoun regsNoun)) K)

/-- What `+cull` does after the loop `live`. -/
noncomputable def cullEnd (st : SkaState FinMap R) (members live : FinMap Ident Unit) : SkaState FinMap R :=
  let dead := Treap.dif members live
  if Treap.tap dead = [] then st else
  (Treap.rap dead).foldl (fun st i => cullDel st i.1)
    { st with stats := { st.stats with culled := st.stats.culled + Treap.wyt dead },
              stk := st.stk.filter (fun i => !Treap.has dead i), fam := famDrop st.fam ((Treap.tap dead).map (·.1)),
              moved := Treap.dif st.moved dead }

theorem cull_eq (n : Nat) (id : Ident) (st : SkaState FinMap R) :
    Ana.cull n id st = (Ana.above id st.stk).bind fun ab =>
      (liveLoop st (Treap.silt ab) n [id] Treap.empty).map (cullEnd st (Treap.silt ab)) := rfl

end Compiler
end Formalization
