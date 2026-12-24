import lemmas.Compiler.AnaRestSccs
import lemmas.Compiler.AnaRestLoop
import lemmas.Ska.TarjanSound
import lemmas.Total.ScanLoopRet

/-!
# Pushes 8 and 9 of `spRest` against the model: `LoopLinkAt` is a theorem (track ANA, run two, 2026-12-24)

`AnaRestSccs.lean` gives push 8 at the noun level: the pill's `+tarjan` on the jug of `new-code` returns the set
nouns of `tarjanM` of the jug's graph, a graph on NOUNS (`tjGraph (ncJugN nc)`).  The model of the scan
(`Total.newSccs`, `ScanLoop.lean`) runs `tarjanM` on a graph of BELLS (`newGraph nc`).  This file ties the two:

* `mapG`, `StRel`, **`tarjanM_map`**: `tarjanM` commutes with an injective renaming of the vertices (a simulation
  of `popLoop`, `enter`, `kidsLoop`, `connect`, `outer` on states related by the renaming);
* `onceK_id`, `newJug_eq`, **`tjGraph_new`**: the graph of the pill's jug is the model's graph with every bell
  replaced by its noun;
* `tjFin_sets`: the list noun `+tarjan` returns holds the set nouns of the model's components;
* **`sccsLinkAt`**: push 8 returns the noun of the model's `newSccs`;
* `cover_sccs`: the model's list covers `new-code` once (`TjSpec`, `newSccs_ret`);
* **`loopLinkAt`**: `LoopLinkAt` (`AnaRest.lean`: pushes 8 and 9) at the flags the model's `sccLoopT` leaves, from
  flags that are total on the old table and none elsewhere (`OkX.flagsOn`, `OkX.flagsIn`).
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option maxRecDepth 100000

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM SkaModel.Total Tarjan

/-! ## `tarjanM` under an injective renaming -/

section Rename

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- A graph with its vertices renamed. -/
def mapG (f : V → W) (G : Gr V) : Gr W := G.map fun p => (f p.1, p.2.map f)

/-- Two results that both crash, or both return related values. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem OptRel.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {o1 : Option α} {o2 : Option β}
    {k1 : α → Option γ} {k2 : β → Option δ} (h : OptRel R o1 o2)
    (hk : ∀ a b, R a b → OptRel S (k1 a) (k2 b)) : OptRel S (o1.bind k1) (o2.bind k2) := by
  cases o1 with
  | none =>
    cases o2 with
    | none => exact trivial
    | some b => exact False.elim h
  | some a =>
    cases o2 with
    | none => exact False.elim h
    | some b => exact hk a b h

theorem OptRel.map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {o1 : Option α} {o2 : Option β}
    {g1 : α → γ} {g2 : β → δ} (h : OptRel R o1 o2) (hg : ∀ a b, R a b → S (g1 a) (g2 b)) :
    OptRel S (o1.map g1) (o2.map g2) := by
  cases o1 with
  | none =>
    cases o2 with
    | none => exact trivial
    | some b => exact False.elim h
  | some a =>
    cases o2 with
    | none => exact False.elim h
    | some b => exact hg a b h

/-- The states of `+tarjan` on a graph and on its renaming. -/
structure StRel (f : V → W) (s : St V) (t : St W) : Prop where
  idx : t.idx = s.idx
  vis : ∀ x, t.vis (f x) = s.vis x
  stk : t.stk = s.stk.map f
  cur : ∀ x, t.cur (f x) = s.cur x
  fin : t.fin = s.fin.map (List.map f)

def ResRel (f : V → W) (a : Nat × St V) (b : Nat × St W) : Prop := b.1 = a.1 ∧ StRel f a.2 b.2

def PopRel (f : V → W) (a : List V × List V × (V → Bool)) (b : List W × List W × (W → Bool)) : Prop :=
  b.1 = a.1.map f ∧ b.2.1 = a.2.1.map f ∧ ∀ x, b.2.2 (f x) = a.2.2 x

theorem kidsOf_map {f : V → W} (hf : Function.Injective f) (G : Gr V) (v : V) :
    kidsOf (mapG f G) (f v) = (kidsOf G v).map f := by
  unfold kidsOf mapG
  rw [List.find?_map]
  have e : ((fun p : W × List W => decide (p.1 = f v)) ∘ fun p : V × List V => (f p.1, p.2.map f)) =
      fun p => decide (p.1 = v) := by
    funext p
    simp [hf.eq_iff]
  rw [e]
  cases G.find? (fun p => decide (p.1 = v)) <;> rfl

theorem popLoop_cons (v p : V) (stk out : List V) (cur : V → Bool) :
    popLoop v (p :: stk) out cur =
      if v = p then some (p :: out, stk, fun x => if x = p then false else cur x)
      else popLoop v stk (p :: out) (fun x => if x = p then false else cur x) := rfl

theorem popLoop_map {f : V → W} (hf : Function.Injective f) (v : V) :
    ∀ (stk out : List V) (cur : V → Bool) (cur' : W → Bool), (∀ x, cur' (f x) = cur x) →
      OptRel (PopRel f) (popLoop v stk out cur) (popLoop (f v) (stk.map f) (out.map f) cur')
  | [], _, _, _, _ => trivial
  | p :: stk, out, cur, cur', h => by
    have hc : ∀ x, (if f x = f p then false else cur' (f x)) = (if x = p then false else cur x) := by
      intro x
      by_cases hx : x = p
      · subst hx
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hx, if_neg (fun e => hx (hf e)), h x]
    rw [List.map_cons, popLoop_cons, popLoop_cons]
    by_cases hv : v = p
    · subst hv
      rw [if_pos rfl, if_pos rfl]
      exact ⟨rfl, rfl, hc⟩
    · rw [if_neg hv, if_neg (fun e => hv (hf e))]
      exact popLoop_map hf v stk (p :: out) _ _ hc

theorem enter_rel {f : V → W} (hf : Function.Injective f) (v : V) {a : St V} {a' : St W} (h : StRel f a a') :
    StRel f (enter v a) (enter (f v) a') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show a'.idx + 1 = a.idx + 1
    rw [h.idx]
  · intro x
    show (if f x = f v then some a'.idx else a'.vis (f x)) = if x = v then some a.idx else a.vis x
    by_cases hx : x = v
    · subst hx
      rw [if_pos rfl, if_pos rfl, h.idx]
    · rw [if_neg hx, if_neg (fun e => hx (hf e)), h.vis]
  · show f v :: a'.stk = (v :: a.stk).map f
    rw [h.stk]
    rfl
  · intro x
    show (if f x = f v then true else a'.cur (f x)) = if x = v then true else a.cur x
    by_cases hx : x = v
    · subst hx
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hx, if_neg (fun e => hx (hf e)), h.cur]
  · exact h.fin

theorem kidsLoop_some (G : Gr V) (rec : V → List V → St V → Option (Nat × St V)) (k : V) (ks : List V) (lo : Nat)
    (acc : St V) {ki : Nat} (hv : acc.vis k = some ki) :
    kidsLoop G rec (k :: ks) lo acc = kidsLoop G rec ks (if acc.cur k then min lo ki else lo) acc := by
  simp only [kidsLoop, hv]

theorem kidsLoop_none (G : Gr V) (rec : V → List V → St V → Option (Nat × St V)) (k : V) (ks : List V) (lo : Nat)
    (acc : St V) (hv : acc.vis k = none) :
    kidsLoop G rec (k :: ks) lo acc =
      (rec k (kidsOf G k) acc).bind fun r => kidsLoop G rec ks (min lo r.1) r.2 := by
  simp only [kidsLoop, hv]
  cases rec k (kidsOf G k) acc with
  | none => rfl
  | some r =>
    obtain ⟨lk, a1⟩ := r
    rfl

theorem kidsLoop_map {f : V → W} (hf : Function.Injective f) (G : Gr V)
    (rec : V → List V → St V → Option (Nat × St V)) (rec' : W → List W → St W → Option (Nat × St W))
    (hrec : ∀ k kids a a', StRel f a a' → OptRel (ResRel f) (rec k kids a) (rec' (f k) (kids.map f) a')) :
    ∀ (ks : List V) (lo : Nat) (a : St V) (a' : St W), StRel f a a' →
      OptRel (ResRel f) (kidsLoop G rec ks lo a) (kidsLoop (mapG f G) rec' (ks.map f) lo a')
  | [], lo, a, a', h => ⟨rfl, h⟩
  | k :: ks, lo, a, a', h => by
    rw [List.map_cons]
    cases hv : a.vis k with
    | some ki =>
      have hv' : a'.vis (f k) = some ki := by rw [h.vis, hv]
      rw [kidsLoop_some G rec k ks lo a hv, kidsLoop_some (mapG f G) rec' (f k) (ks.map f) lo a' hv', h.cur]
      exact kidsLoop_map hf G rec rec' hrec ks _ a a' h
    | none =>
      have hv' : a'.vis (f k) = none := by rw [h.vis, hv]
      rw [kidsLoop_none G rec k ks lo a hv, kidsLoop_none (mapG f G) rec' (f k) (ks.map f) lo a' hv',
        kidsOf_map hf]
      refine OptRel.bind (hrec k (kidsOf G k) a a' h) (fun r r' hr => ?_)
      obtain ⟨e, h1⟩ := hr
      rw [e]
      exact kidsLoop_map hf G rec rec' hrec ks _ r.2 r'.2 h1

theorem connect_succ (G : Gr V) (n : Nat) (v : V) (kids : List V) (acc : St V) :
    connect G (n + 1) v kids acc =
      (kidsLoop G (connect G n) kids acc.idx (enter v acc)).bind fun r =>
        if acc.idx = r.1 then
          (popLoop v r.2.stk [] r.2.cur).map fun q =>
            (r.1, { r.2 with stk := q.2.1, cur := q.2.2, fin := q.1 :: r.2.fin })
        else some r := by
  simp only [connect]
  cases kidsLoop G (connect G n) kids acc.idx (enter v acc) with
  | none => rfl
  | some r =>
    obtain ⟨lo, a1⟩ := r
    simp only [Option.bind_some]
    cases popLoop v a1.stk [] a1.cur with
    | none => rfl
    | some q =>
      obtain ⟨out, stk, cur⟩ := q
      rfl

theorem connect_map {f : V → W} (hf : Function.Injective f) (G : Gr V) :
    ∀ (n : Nat) (v : V) (kids : List V) (a : St V) (a' : St W), StRel f a a' →
      OptRel (ResRel f) (connect G n v kids a) (connect (mapG f G) n (f v) (kids.map f) a')
  | 0, _, _, _, _, _ => trivial
  | n + 1, v, kids, a, a', h => by
    have hk := kidsLoop_map hf G (connect G n) (connect (mapG f G) n)
      (fun k kids a a' h => connect_map hf G n k kids a a' h) kids a.idx (enter v a) (enter (f v) a')
      (enter_rel hf v h)
    rw [connect_succ, connect_succ, h.idx]
    refine OptRel.bind hk (fun r r' hr => ?_)
    obtain ⟨e, h1⟩ := hr
    rw [e, h1.stk]
    by_cases hi : a.idx = r.1
    · rw [if_pos hi, if_pos hi]
      refine OptRel.map (popLoop_map hf v r.2.stk [] r.2.cur r'.2.cur h1.cur) (fun q q' hq => ?_)
      refine ⟨rfl, ⟨h1.idx, h1.vis, hq.2.1, hq.2.2, ?_⟩⟩
      show q'.1 :: r'.2.fin = (q.1 :: r.2.fin).map (List.map f)
      rw [hq.1, h1.fin]
      rfl
    · rw [if_neg hi, if_neg hi]
      exact ⟨e, h1⟩

theorem outer_some (G : Gr V) (n : Nat) (v : V) (kids : List V) (rest : Gr V) (acc : St V) {i : Nat}
    (hv : acc.vis v = some i) : outer G n ((v, kids) :: rest) acc = outer G n rest acc := by
  simp only [outer, hv]

theorem outer_none (G : Gr V) (n : Nat) (v : V) (kids : List V) (rest : Gr V) (acc : St V)
    (hv : acc.vis v = none) :
    outer G n ((v, kids) :: rest) acc = (connect G n v kids acc).bind fun r => outer G n rest r.2 := by
  simp only [outer, hv]
  cases connect G n v kids acc with
  | none => rfl
  | some r =>
    obtain ⟨x, y⟩ := r
    rfl

theorem outer_map {f : V → W} (hf : Function.Injective f) (G : Gr V) (n : Nat) :
    ∀ (rest : Gr V) (a : St V) (a' : St W), StRel f a a' →
      OptRel (StRel f) (outer G n rest a) (outer (mapG f G) n (mapG f rest) a')
  | [], _, _, h => h
  | (v, kids) :: rest, a, a', h => by
    have e0 : mapG f ((v, kids) :: rest) = (f v, kids.map f) :: mapG f rest := rfl
    rw [e0]
    cases hv : a.vis v with
    | some i =>
      have hv' : a'.vis (f v) = some i := by rw [h.vis, hv]
      rw [outer_some G n v kids rest a hv, outer_some (mapG f G) n (f v) (kids.map f) (mapG f rest) a' hv']
      exact outer_map hf G n rest a a' h
    | none =>
      have hv' : a'.vis (f v) = none := by rw [h.vis, hv]
      rw [outer_none G n v kids rest a hv, outer_none (mapG f G) n (f v) (kids.map f) (mapG f rest) a' hv']
      refine OptRel.bind (connect_map hf G n v kids a a' h) (fun r r' hr => ?_)
      exact outer_map hf G n rest r.2 r'.2 hr.2

theorem fuelOf_map (f : V → W) (G : Gr V) : Tarjan.fuelOf (mapG f G) = fuelOf G := by
  unfold Tarjan.fuelOf mapG
  rw [List.length_map, List.map_map]
  have e : ((fun p : W × List W => p.2.length) ∘ fun p : V × List V => (f p.1, p.2.map f)) =
      fun p => p.2.length := by
    funext p
    simp
  rw [e]

/-- **`tarjanM` commutes with an injective renaming of the vertices.** -/
theorem tarjanM_map {f : V → W} (hf : Function.Injective f) (G : Gr V) :
    tarjanM (mapG f G) = (tarjanM G).map (List.map (List.map f)) := by
  cases G with
  | nil => rfl
  | cons p G' =>
    have hi : StRel f (St.init : St V) (St.init : St W) := ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
    have h := outer_map hf (p :: G') (Tarjan.fuelOf (p :: G')) (p :: G') St.init St.init hi
    show (outer (mapG f (p :: G')) (Tarjan.fuelOf (mapG f (p :: G'))) (mapG f (p :: G')) St.init).map St.fin =
      ((outer (p :: G') (Tarjan.fuelOf (p :: G')) (p :: G') St.init).map St.fin).map (List.map (List.map f))
    rw [fuelOf_map]
    revert h
    generalize outer (p :: G') (Tarjan.fuelOf (p :: G')) (p :: G') St.init = o1
    generalize outer (mapG f (p :: G')) (Tarjan.fuelOf (p :: G')) (mapG f (p :: G')) St.init = o2
    intro h
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some b => exact False.elim h
    | some a =>
      cases o2 with
      | none => exact False.elim h
      | some b =>
        have hf' : b.fin = a.fin.map (List.map f) := h.fin
        show some b.fin = some (a.fin.map (List.map f))
        rw [hf']

end Rename

/-! ## The graph of the pill's jug is the model's -/

theorem unit_ext {S S' : FinMap Bell Unit} (h : ∀ c, S.1 c = some () ↔ S'.1 c = some ()) : S = S' := by
  apply Subtype.ext
  funext c
  have hc := h c
  cases e : S.1 c with
  | none =>
    cases e' : S'.1 c with
    | none => rfl
    | some u => rw [e, e'] at hc; exact absurd (hc.2 rfl) (by simp)
  | some u => rw [e] at hc; exact (hc.1 rfl).symm

theorem get_siltB (l : List Bell) (b : Bell) :
    Treap.get (Treap.silt l : FinMap Bell Unit) b = some () ↔ b ∈ l := by
  constructor
  · intro h
    exact (mem_rap_silt l b).mp ((mem_rapKeys _ b).mpr ⟨(), h⟩)
  · intro h
    obtain ⟨v, hv⟩ := (mem_rapKeys _ b).mp ((mem_rap_silt (M := FinMap) l b).mpr h)
    exact hv

theorem silt_keysIn (nc : FinMap Bell (VarEntry FinMap)) (S : FinMap Bell Unit) :
    (Treap.silt ((tapKeys S).filter fun c => Treap.has nc c) : FinMap Bell Unit) = keysIn nc S := by
  apply unit_ext
  intro c
  have h1 := get_siltB ((tapKeys S).filter fun c => Treap.has nc c) c
  have h2 := keysIn_get nc S c
  refine Iff.trans h1 (Iff.trans ?_ h2.symm)
  rw [List.mem_filter, mem_tapKeys]
  constructor
  · rintro ⟨⟨u, hu⟩, hh⟩
    exact ⟨hu, (Treap.has_iff _ _).mp hh⟩
  · rintro ⟨hs, he⟩
    exact ⟨⟨(), hs⟩, (Treap.has_iff _ _).mpr he⟩

theorem newJug_eq (nc : FinMap Bell (VarEntry FinMap)) : newJug nc = ncJug nc := by
  apply Subtype.ext
  funext b
  show Treap.get (newJug nc) b = FinMap.get (ncJug nc) b
  rw [get_newJug]
  show (Treap.get nc b).map (fun e => (Treap.silt ((tapKeys e.calls).filter fun c => Treap.has nc c) :
    FinMap Bell Unit)) = (Treap.get nc b).map fun e => keysIn nc e.calls
  congr 1
  funext e
  exact silt_keysIn nc e.calls

theorem onceK_id : ∀ (G : Gr Bell), (G.map Prod.fst).Nodup → onceK G = G
  | [], _ => rfl
  | p :: G, h => by
    have h' : p.1 ∉ G.map Prod.fst ∧ (G.map Prod.fst).Nodup := List.nodup_cons.mp h
    show p :: (onceK G).filter (fun q => !decide (q.1 = p.1)) = p :: G
    rw [onceK_id G h'.2]
    congr 1
    apply List.filter_eq_self.mpr
    intro q hq
    have hne : q.1 ≠ p.1 := fun e => h'.1 (List.mem_map.mpr ⟨q, hq, e⟩)
    simp [hne]

/-- **The graph of the pill's jug is the model's graph, bell by bell.** -/
theorem tjGraph_new (nc : FinMap Bell (VarEntry FinMap)) :
    tjGraph (ncJugN nc) = mapG (TKey.enc : Bell → Noun) (newGraph nc) := by
  have h1 : tjGraph (ncJugN nc) =
      (FinMap.rap (ncJug nc)).map fun e => (TKey.enc e.1, preorder (FinMap.setNoun e.2)) := by
    unfold tjGraph ncJugN
    rw [FinMap.preorder_toNoun, List.map_map]
    rfl
  have h2 : newGraph nc = (FinMap.rap (ncJug nc)).map fun p => (p.1, rapKeys p.2) := by
    unfold newGraph
    rw [newJug_eq]
    apply onceK_id
    rw [List.map_map]
    exact rap_keys_nodupF (ncJug nc)
  rw [h1, h2]
  unfold mapG
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  show (TKey.enc e.1, preorder (FinMap.setNoun e.2)) = (TKey.enc e.1, (rapKeys e.2).map TKey.enc)
  rw [FinMap.preorder_setNounL]
  congr 1
  unfold rapKeys
  rw [List.map_map]
  rfl

/-! ## Push 8 against the model -/

theorem listN_map' (Ls : List (FinMap Bell Unit)) : listN (Ls.map FinMap.setNoun) = listNoun FinMap.setNoun Ls := by
  induction Ls with
  | nil => rfl
  | cons S Ls ih =>
    simp only [List.map_cons, listN, appendN, listNoun] at ih ⊢
    rw [ih]

/-- The list noun of `fin` holds the set nouns of the model's components. -/
theorem tjFin_sets : ∀ (L : List (List Bell)) (Ss : List Noun),
    TjFinIs (listN Ss) (L.map (List.map (TKey.enc : Bell → Noun))) →
      Ss = L.map fun l => FinMap.setNoun (Treap.silt l : FinMap Bell Unit)
  | [], Ss, h => by
    have h' : listN Ss = A 0 := h
    cases Ss with
    | nil => rfl
    | cons S Ss => simp [listN, appendN] at h'
  | l :: L, Ss, h => by
    obtain ⟨S, REST, e, hS, hR⟩ := h
    cases Ss with
    | nil => simp [listN, appendN] at e
    | cons S' Ss' =>
      simp only [listN, appendN, Noun.cell.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [List.map_cons, ← tjFin_sets L Ss' hR]
      congr 1
      refine isSet_ext hS.1 (FinMap.isSet_setNoun _) fun k => ?_
      rw [hS.2, FinMap.has_setNoun]
      constructor
      · intro hk
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
        exact ⟨c, (get_siltB l c).mpr hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact List.mem_map.mpr ⟨c, (get_siltB l c).mp hc, rfl⟩

section Top

variable (root : Ident) (r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN : Noun)
  (gr : Callgraph FinMap × Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)

/-- **Push 8 linked**: `srSccs` returns the noun of the model's `sccs`. -/
theorem sccsLinkAt (nc baked : FinMap Bell (VarEntry FinMap)) (vr : Noun) (sccs : List (FinMap Bell Unit))
    (h : newSccs nc = some sccs) :
    nock (C (nc.toNoun varEntryNoun) (C (baked.toNoun varEntryNoun)
      (srSp root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r codeN vr))) srSccs =
      some (listNoun FinMap.setNoun sccs) := by
  unfold newSccs at h
  cases ht : (Treap.tap nc).isEmpty with
  | true =>
    rw [ht] at h
    have h' : some ([] : List (FinMap Bell Unit)) = some sccs := h
    cases h'
    have hn : ∀ b, FinMap.get nc b = none := by
      intro b
      cases hg : FinMap.get nc b with
      | none => rfl
      | some e =>
        have hm := (Treap.mem_tap nc b e).mpr hg
        rw [List.isEmpty_iff.mp ht] at hm
        cases hm
    exact srSccs_empty root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r nc baked vr hn
  | false =>
    rw [ht] at h
    have h' : (tarjanM (newGraph nc)).map (fun L => L.reverse.map fun S => (Treap.silt S : FinMap Bell Unit)) =
        some sccs := h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨b0, e0, h0⟩ : ∃ b e, FinMap.get nc b = some e := by
      cases hl : Treap.tap nc with
      | nil => rw [hl] at ht; cases ht
      | cons x l => exact ⟨x.1, x.2, (Treap.mem_tap nc x.1 x.2).mp (by rw [hl]; exact List.mem_cons_self)⟩
    have hN : tarjanM (tjGraph (ncJugN nc)) = some (L.map (List.map (TKey.enc : Bell → Noun))) := by
      rw [tjGraph_new, tarjanM_map (fun a b e => TKey.enc_inj a b e), hL]
      rfl
    obtain ⟨Ss, hF, hn⟩ := srSccs_tarjan root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r nc baked vr h0 hN
    have e : (L.map fun l => FinMap.setNoun (Treap.silt l : FinMap Bell Unit)).reverse =
        (L.reverse.map fun S => (Treap.silt S : FinMap Bell Unit)).map FinMap.setNoun := by
      rw [List.map_map, List.map_reverse]
      rfl
    rw [hn, tjFin_sets L Ss hF, e, listN_map']

/-- The model's `sccs` covers `new-code` once. -/
theorem cover_sccs (nc : FinMap Bell (VarEntry FinMap)) (sccs : List (FinMap Bell Unit))
    (h : newSccs nc = some sccs) : CoverSpec nc (sccs.map fun S => (FinMap.rap S).map Prod.fst) := by
  rcases newSccs_ret nc with ⟨hemp, hs⟩ | ⟨L, hspec, hs⟩
  · rw [hs] at h
    cases h
    refine ⟨List.nodup_nil, fun b => ⟨fun hb => ?_, fun ⟨e, he⟩ => ?_⟩⟩
    · have hb' : b ∈ ([] : List Bell) := hb
      cases hb'
    · have hm := (Treap.mem_tap nc b e).mpr he
      rw [List.isEmpty_iff.mp hemp] at hm
      cases hm
  · rw [hs] at h
    cases h
    have hnd : L.flatten.Nodup := by
      rw [List.nodup_iff_count]
      intro u
      rw [hspec.2.1 u]
      split <;> omega
    have hmem : ∀ b, b ∈ L.flatten ↔ ∃ e, Treap.get nc b = some e := by
      intro b
      have hc := hspec.2.1 b
      constructor
      · intro hb
        have hpos := List.count_pos_iff.2 hb
        apply newGraph_vert
        split at hc
        · assumption
        · omega
      · rintro ⟨e, he⟩
        rw [if_pos (newGraph_vert_of he)] at hc
        exact List.count_pos_iff.1 (by omega)
    have hk : ∀ (S : List Bell) (x : Bell),
        x ∈ (FinMap.rap (Treap.silt S : FinMap Bell Unit)).map Prod.fst ↔ x ∈ S :=
      fun S x => mem_rap_silt (M := FinMap) S x
    have e : ((L.reverse.map fun S => (Treap.silt S : FinMap Bell Unit)).map fun S => (FinMap.rap S).map Prod.fst) =
        L.reverse.map fun S => (FinMap.rap (Treap.silt S : FinMap Bell Unit)).map Prod.fst := by
      rw [List.map_map]
      rfl
    rw [e]
    constructor
    · show List.Pairwise (· ≠ ·) _
      rw [List.pairwise_flatten]
      constructor
      · intro l hl
        obtain ⟨S, -, rfl⟩ := List.mem_map.mp hl
        exact rap_keys_nodupF _
      · rw [List.pairwise_map, List.pairwise_reverse]
        refine List.Pairwise.imp ?_ (List.pairwise_flatten.1 hnd).2
        intro S1 S2 hd x hx y hy
        exact (hd y ((hk S1 y).mp hy) x ((hk S2 x).mp hx)).symm
    · intro b
      refine Iff.trans ?_ (hmem b)
      constructor
      · intro hb
        obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hl
        exact List.mem_flatten.mpr ⟨S, List.mem_reverse.mp hS, (hk S b).mp hbl⟩
      · intro hb
        obtain ⟨S, hS, hbS⟩ := List.mem_flatten.mp hb
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨S, List.mem_reverse.mpr hS, rfl⟩, (hk S b).mpr hbS⟩

/-- **`LoopLinkAt` is a theorem** (pushes 8 and 9): from flags `fl` that are total on the old table and none
elsewhere, where the model's `+tarjan` on `new-code` gives `sccs` and its SCC loop over them leaves `fl'`, the pill
writes the code table of `addCode code (newCode code baked)` with the flags `fl'`. -/
theorem loopLinkAt (code baked : FinMap Bell (VarEntry FinMap)) (vr : Noun) (fl fl' : FinMap Bell (Bool × Bool))
    (sccs : List (FinMap Bell Unit))
    (hF0 : ∀ c, FinMap.get code c = none → Treap.get fl c = none)
    (hFt : ∀ c e, FinMap.get code c = some e → ∃ p, Treap.get fl c = some p)
    (hs : newSccs (newCode code baked) = some sccs)
    (hl : sccLoopT (realOf (addCode code (newCode code baked))) fl sccs = some fl') :
    LoopLinkAt root r1 r2 r3 r4 jRest (codeNoun (tabFlags fun c => Treap.get fl c) code) callsN varsN seekN hotN gr r
      (tabFlags fun c => Treap.get fl' c) code (newCode code baked) baked vr := by
  refine ⟨listNoun FinMap.setNoun sccs, sccsLinkAt root r1 r2 r3 r4 jRest _ callsN varsN seekN hotN gr r _ baked vr
    sccs hs, ?_⟩
  have hG := get_sccLoopT (realOf (addCode code (newCode code baked))) sccs fl
  rw [hl] at hG
  exact loopRunAt root r1 r2 r3 r4 jRest _ callsN varsN seekN hotN gr r code baked vr hF0 hFt sccs
    (fun c => Treap.get fl' c) (cover_sccs (newCode code baked) sccs hs) hG.symm

end Top

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.tarjanM_map
#print axioms Formalization.Compiler.AnaR.sccsLinkAt
#print axioms Formalization.Compiler.AnaR.loopLinkAt
