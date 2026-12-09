import lemmas.Ska.CollapseSpec

/-!
# The spec of `+mede` (track M57)

`medeLS` (line 5863 of `desk/lib/nock-compilation.hoon`, `+mede` reading `soft.gen`), stated once, generic in
`Map` and `S`, with no premise and no family: `medeLS_spec`.  `medeL_spec`, the spec of the plain `medeL`
(`CompLazyRun.lean`), is its case at the empty soft map, through the lift `medeLS_lifts`; `mede_spec`, on a sure
need (`CompModel.lean`), is `medeL_spec` at `ofSure`.

* `medeOut o hd r som ned`: the loop of `+mede` (`medeLoopS`) in closed form, from the register `r` on: the ops it
  puts in front, each with its block (`o`, or for `+crash-need` at a soft `o` the head `h` of its soft entry,
  `hd = some h`), the pairs it asks at `o`, the next register.  `medeLoopS_spec`: the loop on the soft state is
  exactly that (`MedeEff`: the ops in front of their blocks, the pairs in front of `req`, every other field but
  `re` kept).
* `MedeWalkS som s s' vs`: the walk of the gate (`+sure-require-look`, then the loop) over the visits of
  `+walk-lazy` (`visits`, `CollapseSpec`), one record `MedeV` per visit: the exact call of `+sure-require-look`
  (registers `[lo, mid)`), the head of the block's soft entry, and the loop's output from `mid` on.
* The facts of the loop's output the consumers read: `medeOut_le`, `medeOut_ops` (each op an `imm` at `o` into a
  register of the need, an `imm` into a fresh one at `o` or the soft head, or the `%cel` of a fresh one at a block
  not soft), `medeOut_ask`, `medeOut_cover` (every register of the
  need gets an `imm` or is asked), `medeOut_none` (at a block that is not soft: no ask, every op at the block).

Moved here unchanged (track M57), so that the spec sits below the plain consumers: `medeLoopS`, `medeLS` (from
`SccLoopSoft2`), `medeOk`, `medeLoopS_lifts`, `medeAt`, `medeLS_lifts` (from `SccLoopSoft2Eq`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The loop of `+mede` (line 5875) with `crashNeedS`. -/
def medeLoopS (o : Nat) : Noun → Need → CMS Map Unit
  | _, Need.none => pure ()
  | som, Need.this r => liftS (addOps o [Pole.imm som r])
  | Noun.atom n, Need.pair p q => crashNeedS o (Sum.inl n) (Need.pair p q)
  | Noun.cell a b, Need.pair p q => do medeLoopS o a p; medeLoopS o b q
  | Noun.atom n, Need.both r h t => crashNeedS o (Sum.inl n) (Need.both r h t)
  | Noun.cell a b, Need.both r h t => do
      liftS (addOps o [Pole.imm (C a b) r])
      medeLoopS o a h
      medeLoopS o b t

/-- **`+mede`** (line 5863) reading `soft.gen`. -/
def medeLS (th : Jmp) (som : Noun) (laz : Lazy S) : CMS Map Nat := do
  let o ← liftS (emit ⟨[], [], Termin.hop th⟩)
  let s ← get
  if s.g.drop then pure o else do
    walkLazyS (fun o sur => do
      let ned ← liftS (sureRequireLook sur)
      medeLoopS o som ned) o laz
    pure o

/-- No atom where the need is a cell: no `+crash-need` in `+mede` (track K's `MedeFits`). -/
def medeOk : Noun → Need → Bool
  | Noun.cell a b, Need.pair p q => medeOk a p && medeOk b q
  | Noun.cell a b, Need.both _ h t => medeOk a h && medeOk b t
  | Noun.atom _, Need.pair _ _ => false
  | Noun.atom _, Need.both _ _ _ => false
  | _, _ => true

/-- **The loop of `+mede` is a lift** at a block not soft, or where the constant fits. -/
theorem medeLoopS_lifts (sm : Map SoftCall) (o : Nat) :
    ∀ (som : Noun) (ned : Need), (HoonMap.get sm o = none ∨ medeOk som ned = true) →
      LiftsAt sm (medeLoopS o som ned) (medeLoop o som ned)
  | _, Need.none, _ => by unfold medeLoopS medeLoop; exact liftsAt_pure _ _
  | som, Need.this r, _ => by unfold medeLoopS medeLoop; exact liftsAt_lift _ _
  | Noun.atom n, Need.pair p q, h => by
    unfold medeLoopS medeLoop
    exact crashNeedS_lifts sm o _ _ (h.resolve_right (by simp [medeOk]))
  | Noun.cell a b, Need.pair p q, h => by
    unfold medeLoopS medeLoop
    have h' : medeOk (Noun.cell a b) (Need.pair p q) = true → medeOk a p = true ∧ medeOk b q = true :=
      fun hm => by simpa [medeOk] using hm
    exact liftsAt_bind (medeLoopS_lifts sm o a p (h.imp id fun hm => (h' hm).1)) fun _ =>
      medeLoopS_lifts sm o b q (h.imp id fun hm => (h' hm).2)
  | Noun.atom n, Need.both r h t, hh => by
    unfold medeLoopS medeLoop
    exact crashNeedS_lifts sm o _ _ (hh.resolve_right (by simp [medeOk]))
  | Noun.cell a b, Need.both r h t, hh => by
    unfold medeLoopS medeLoop
    have h' : medeOk (Noun.cell a b) (Need.both r h t) = true → medeOk a h = true ∧ medeOk b t = true :=
      fun hm => by simpa [medeOk] using hm
    exact liftsAt_bind (liftsAt_lift _ _) fun _ =>
      liftsAt_bind (medeLoopS_lifts sm o a h (hh.imp id fun hm => (h' hm).1)) fun _ =>
        medeLoopS_lifts sm o b t (hh.imp id fun hm => (h' hm).2)

/-- What `+mede` needs at a node: the block is not soft, or every need `sureRequireLook` gives
there fits the constant. -/
def medeAt (sm : Map SoftCall) (som : Noun) (o : Nat) (s : Sure S) : Prop :=
  HoonMap.get sm o = none ∨ ∀ (g : Gen Map) ned g', sureRequireLook s g = some (ned, g') → medeOk som ned = true

/-- **`medeLS` is `medeL` lifted** when every node of the lazy need is `medeAt` (at any root
block: the root is the block `+mede` emits). -/
theorem medeLS_lifts (sm : Map SoftCall) (th : Jmp) (som : Noun) (laz : Lazy S)
    (h : ∀ o, LazyAll (medeAt sm som) o laz) : LiftsAt sm (medeLS th som laz) (medeL th som laz) := by
  unfold medeLS medeL
  refine liftsAt_bind (liftsAt_lift _ _) fun o => liftsAt_get fun g => ?_
  by_cases hd : g.drop = true
  · simp only [hd, if_true]; exact liftsAt_pure _ _
  · simp only [hd, Bool.false_eq_true, if_false]
    refine liftsAt_bind (walkLazyS_lifts sm _ _ (medeAt sm som) ?_ o laz (h o)) (fun _ => liftsAt_pure _ _)
    intro o' s hP
    exact liftsAt_bind_dep (liftsAt_lift _ _) fun g a g' hs =>
      medeLoopS_lifts sm o' som a (hP.imp id fun hm => hm g a g' hs) g'

/-! ## The loop of `+mede` in closed form -/

/-- What `+mede`'s loop does from a register on: the ops it puts in front, each with its block, the later
first; the pairs it asks at its block (`+soft-ask`), the later first; and the next register. -/
structure MedeOut where
  ops : List (Nat × Pole)
  ask : List (Nat × Need)
  re : Nat

/-- `+crash-need` with the atom `n` into the fresh register `r`: at a block that is not soft (`hd = none`)
the `imm`, the `%cel` and the zero fill at `o`; at a soft one the `imm` in front of the head `h` of its
entry, and `[r ned]` asked. -/
def medeCrash (o : Nat) (hd : Option Nat) (n r : Nat) (ned : Need) : MedeOut :=
  match hd with
  | none => ⟨(Pole.imm (A n) r :: Pole.cel r :: (flattenNeed ned).map fun x => Pole.imm (A 0) x).map
      fun p => (o, p), [], r + 1⟩
  | some h => ⟨[(h, Pole.imm (A n) r)], [(r, ned)], r + 1⟩

/-- **`+mede`'s loop in closed form** at block `o` (`hd`: the head of `o`'s soft entry, if `o` is soft),
from the register `r` on. -/
def medeOut (o : Nat) (hd : Option Nat) : Nat → Noun → Need → MedeOut
  | r, _, Need.none => ⟨[], [], r⟩
  | r, som, Need.this x => ⟨[(o, Pole.imm som x)], [], r⟩
  | r, Noun.atom n, Need.pair p q => medeCrash o hd n r (Need.pair p q)
  | r, Noun.cell a b, Need.pair p q =>
    let u := medeOut o hd r a p
    let v := medeOut o hd u.re b q
    ⟨v.ops ++ u.ops, v.ask ++ u.ask, v.re⟩
  | r, Noun.atom n, Need.both x h t => medeCrash o hd n r (Need.both x h t)
  | r, Noun.cell a b, Need.both x h t =>
    let u := medeOut o hd r a h
    let v := medeOut o hd u.re b t
    ⟨v.ops ++ u.ops ++ [(o, Pole.imm (C a b) x)], v.ask ++ u.ask, v.re⟩

/-- The ops of `L` at block `k`, in order. -/
def opsAt (k : Nat) (L : List (Nat × Pole)) : List Pole := L.filterMap fun p => if p.1 = k then some p.2 else none

/-- The pairs of `L` asked at block `k`, in order. -/
def askAt (k : Nat) (L : List (Nat × Nat × Need)) : List (Nat × Need) :=
  L.filterMap fun p => if p.1 = k then some p.2 else none

theorem opsAt_append (k : Nat) (a b : List (Nat × Pole)) : opsAt k (a ++ b) = opsAt k a ++ opsAt k b := by
  simp [opsAt, List.filterMap_append]

theorem askAt_append (k : Nat) (a b : List (Nat × Nat × Need)) : askAt k (a ++ b) = askAt k a ++ askAt k b := by
  simp [askAt, List.filterMap_append]

theorem opsAt_one (k o : Nat) (ops : List Pole) :
    opsAt k (ops.map fun p => (o, p)) = if k = o then ops else [] := by
  by_cases e : k = o
  · subst e; simp [opsAt, List.filterMap_map, Function.comp_def]
  · simp [opsAt, List.filterMap_map, Function.comp_def, Ne.symm e, e]

theorem mem_opsAt {k : Nat} {L : List (Nat × Pole)} {q : Pole} : q ∈ opsAt k L ↔ (k, q) ∈ L := by
  simp only [opsAt, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, h, e⟩
    by_cases hk : a = k
    · subst hk; simp only [if_true, Option.some.injEq] at e; subst e; exact h
    · simp [hk] at e
  · exact fun h => ⟨(k, q), h, by simp⟩

theorem mem_askAt {k : Nat} {L : List (Nat × Nat × Need)} {q : Nat × Need} : q ∈ askAt k L ↔ (k, q) ∈ L := by
  simp only [askAt, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, h, e⟩
    by_cases hk : a = k
    · subst hk; simp only [if_true, Option.some.injEq] at e; subst e; exact h
    · simp [hk] at e
  · exact fun h => ⟨(k, q), h, by simp⟩

/-- The head block of the soft entry at `o`, if `o` is soft. -/
def headOf (sm : Map SoftCall) (o : Nat) : Option Nat := (HoonMap.get sm o).map SoftCall.head

/-- **What a run of `+mede` did** from `s` to `s'`: the ops `ops` in front of their blocks and the pairs `ask`
in front of `req` of their soft entries; `drop`, `bo`, `id`, `tags` and `cond` kept. -/
structure MedeEff (s s' : GenSf Map) (ops : List (Nat × Pole)) (ask : List (Nat × Nat × Need)) : Prop where
  drop : s'.g.drop = s.g.drop
  bo : s'.g.bo = s.g.bo
  id : s'.g.id = s.g.id
  tags : s'.g.tags = s.g.tags
  cond : s'.g.cond = s.g.cond
  blocks : ∀ k, HoonMap.get s'.g.blocks k = (HoonMap.get s.g.blocks k).map (preOps (opsAt k ops))
  soft : ∀ k, HoonMap.get s'.soft k = (HoonMap.get s.soft k).map fun c => { c with req := askAt k ask ++ c.req }

theorem MedeEff.refl (s : GenSf Map) : MedeEff s s [] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => (map_preOps_nil _).symm, fun k => by cases HoonMap.get s.soft k <;> rfl⟩

theorem MedeEff.trans {s1 s2 s3 : GenSf Map} {o1 o2 : List (Nat × Pole)} {a1 a2 : List (Nat × Nat × Need)}
    (a : MedeEff s1 s2 o1 a1) (b : MedeEff s2 s3 o2 a2) : MedeEff s1 s3 (o2 ++ o1) (a2 ++ a1) :=
  ⟨b.drop.trans a.drop, b.bo.trans a.bo, b.id.trans a.id, b.tags.trans a.tags, b.cond.trans a.cond,
    fun k => by
      rw [b.blocks, a.blocks, opsAt_append]
      cases HoonMap.get s1.g.blocks k <;> simp [preOps, List.append_assoc],
    fun k => by
      rw [b.soft, a.soft, askAt_append]
      cases HoonMap.get s1.soft k <;> simp [List.append_assoc]⟩

theorem MedeEff.headOf {s s' : GenSf Map} {ops : List (Nat × Pole)} {ask : List (Nat × Nat × Need)}
    (E : MedeEff s s' ops ask) (o : Nat) : headOf s'.soft o = headOf s.soft o := by
  unfold Comp.headOf; rw [E.soft]; cases HoonMap.get s.soft o <;> rfl

/-- One `+add-ops` on the soft state. -/
theorem medeEff_addOps {o : Nat} {ops : List Pole} {s s' : GenSf Map} {u : Unit} (hd : s.g.drop = false)
    (h : liftS (addOps o ops) s = some (u, s')) :
    s'.g.re = s.g.re ∧ MedeEff s s' (ops.map fun p => (o, p)) [] := by
  obtain ⟨g', h', rfl⟩ := liftS_some h
  obtain ⟨b, hb, rfl⟩ := addOps_spec h' hd
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k => ?_, fun k => by cases HoonMap.get s.soft k <;> rfl⟩
  rw [opsAt_one, HoonMap.get_put]
  by_cases e : k = o
  · subst e; simp [hb, preOps]
  · simp [e, map_preOps_nil]

/-- **`+crash-need` with an immediate atom** on the soft state, in closed form. -/
theorem crashNeedS_spec {o n : Nat} {ned : Need} {s s' : GenSf Map} {u : Unit} (hd : s.g.drop = false)
    (h : crashNeedS o (Sum.inl n) ned s = some (u, s')) :
    let m := medeCrash o (headOf s.soft o) n s.g.re ned
    s'.g.re = m.re ∧ MedeEff s s' m.ops (m.ask.map fun p => (o, p)) := by
  unfold crashNeedS at h
  obtain ⟨r, s1, h1, h⟩ := Raw.stateT_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  simp only [re_apply, Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  have E1 : MedeEff s ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ [] [] :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => (map_preOps_nil _).symm, fun k => by cases HoonMap.get s.soft k <;> rfl⟩
  cases hs : HoonMap.get s.soft o with
  | none =>
    simp only [withSoft, GenSf.isSoft, hs, Option.isSome_none, Bool.false_eq_true, if_false] at h
    obtain ⟨r2, E2⟩ := medeEff_addOps (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩) hd h
    refine ⟨by simp [medeCrash, Comp.headOf, hs, r2], ?_⟩
    simpa [medeCrash, Comp.headOf, hs] using E1.trans E2
  | some c =>
    simp only [withSoft, GenSf.isSoft, hs, Option.isSome_some, if_true] at h
    obtain ⟨hh, s2, h2, h⟩ := Raw.stateT_bind_some h
    simp only [softHead, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨u3, s3, h3, h4⟩ := Raw.stateT_bind_some h
    obtain ⟨r3, E3⟩ := medeEff_addOps (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩) hd h3
    have hd3 : s3.g.drop = false := E3.drop.trans hd
    simp only [softAsk, hd3, Bool.false_eq_true, if_false] at h4
    have hs3 : HoonMap.get s3.soft o = some c := by rw [E3.soft, hs]; rfl
    rw [hs3] at h4
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    have E4 : MedeEff s3 ⟨s3.g, HoonMap.put s3.soft o { c with req := (s.g.re, ned) :: c.req }⟩ []
        [(o, s.g.re, ned)] :=
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => (map_preOps_nil _).symm, fun k => by
        rw [HoonMap.get_put]
        by_cases e : k = o
        · subst e; simp [hs3, askAt]
        · simp only [e, if_false, askAt, List.filterMap_cons, Ne.symm e, List.filterMap_nil, List.nil_append]
          cases HoonMap.get s3.soft k <;> rfl⟩
    refine ⟨by simp [medeCrash, Comp.headOf, hs, r3], ?_⟩
    simpa [medeCrash, Comp.headOf, hs] using (E1.trans E3).trans E4

/-- **The loop of `+mede` in closed form** on the soft state. -/
theorem medeLoopS_spec {o : Nat} : ∀ (som : Noun) (ned : Need) {s s' : GenSf Map} {u : Unit},
    medeLoopS o som ned s = some (u, s') → s.g.drop = false →
    s'.g.re = (medeOut o (headOf s.soft o) s.g.re som ned).re ∧
      MedeEff s s' (medeOut o (headOf s.soft o) s.g.re som ned).ops
        ((medeOut o (headOf s.soft o) s.g.re som ned).ask.map fun p => (o, p))
  | som, Need.none, s, s', u, h, _ => by
    have e : s' = s := by cases som <;> exact (Prod.mk.inj (Option.some.inj h)).2.symm
    subst e; exact ⟨by cases som <;> rfl, by cases som <;> exact MedeEff.refl _⟩
  | som, Need.this r, s, s', u, h, hd => by
    have h' : liftS (addOps o [Pole.imm som r]) s = some (u, s') := by cases som <;> exact h
    obtain ⟨r1, E1⟩ := medeEff_addOps hd h'
    exact ⟨by cases som <;> exact r1, by cases som <;> exact E1⟩
  | Noun.atom n, Need.pair p q, s, s', u, h, hd => crashNeedS_spec hd h
  | Noun.atom n, Need.both r p q, s, s', u, h, hd => crashNeedS_spec hd h
  | Noun.cell a b, Need.pair p q, s, s', u, h, hd => by
    simp only [medeLoopS] at h
    obtain ⟨u1, s1, h1, h2⟩ := Raw.stateT_bind_some h
    obtain ⟨r1, E1⟩ := medeLoopS_spec a p h1 hd
    obtain ⟨r2, E2⟩ := medeLoopS_spec b q h2 (E1.drop.trans hd)
    rw [E1.headOf, r1] at r2 E2
    refine ⟨r2, ?_⟩
    simpa [medeOut] using E1.trans E2
  | Noun.cell a b, Need.both r p q, s, s', u, h, hd => by
    simp only [medeLoopS] at h
    obtain ⟨u0, s0, h0, h⟩ := Raw.stateT_bind_some h
    obtain ⟨u1, s1, h1, h2⟩ := Raw.stateT_bind_some h
    obtain ⟨r0, E0⟩ := medeEff_addOps hd h0
    obtain ⟨r1, E1⟩ := medeLoopS_spec a p h1 (E0.drop.trans hd)
    obtain ⟨r2, E2⟩ := medeLoopS_spec b q h2 (E1.drop.trans (E0.drop.trans hd))
    rw [E0.headOf, r0] at r1 E1
    rw [E1.headOf, E0.headOf, r1] at r2 E2
    refine ⟨r2, ?_⟩
    simpa [medeOut, List.append_assoc] using (E0.trans E1).trans E2

/-! ## What the loop's ops are -/

/-- `mem_flatten` (`CompForkNeed`, above this file). -/
theorem mem_flattenNeed : ∀ (n : Need) (x : Nat), x ∈ flattenNeed n ↔ NMem n x
  | Need.none, x => by simp [flattenNeed, NMem]
  | Need.this r, x => by simp [flattenNeed, NMem]
  | Need.pair p q, x => by simp [flattenNeed, NMem, mem_flattenNeed p x, mem_flattenNeed q x]
  | Need.both r p q, x => by simp [flattenNeed, NMem, mem_flattenNeed p x, mem_flattenNeed q x]

theorem medeCrash_re (o : Nat) (hd : Option Nat) (n r : Nat) (ned : Need) : (medeCrash o hd n r ned).re = r + 1 := by
  cases hd <;> rfl

theorem medeCrash_ops {o : Nat} {hd : Option Nat} {n r : Nat} {ned : Need} :
    ∀ p ∈ (medeCrash o hd n r ned).ops,
      (∃ m y, p.2 = Pole.imm m y ∧ ((p.1 = o ∧ NMem ned y) ∨ ((p.1 = o ∨ hd = some p.1) ∧ r ≤ y ∧ y < r + 1))) ∨
        ∃ y, p.2 = Pole.cel y ∧ p.1 = o ∧ hd = none ∧ r ≤ y ∧ y < r + 1 := by
  intro p hp
  cases hd with
  | none =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨_, r, rfl, Or.inr ⟨Or.inl rfl, Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    · exact Or.inr ⟨r, rfl, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
    · exact Or.inl ⟨_, x, rfl, Or.inl ⟨rfl, (mem_flattenNeed _ _).mp hx⟩⟩
  | some h =>
    simp only [medeCrash, List.mem_singleton] at hp; subst hp
    exact Or.inl ⟨_, r, rfl, Or.inr ⟨Or.inr rfl, Nat.le_refl _, Nat.lt_succ_self _⟩⟩

theorem medeCrash_cover {o : Nat} {hd : Option Nat} {n r : Nat} {ned : Need} {y : Nat} (h : NMem ned y) :
    (∃ m, (o, Pole.imm m y) ∈ (medeCrash o hd n r ned).ops) ∨ ∃ q ∈ (medeCrash o hd n r ned).ask, NMem q.2 y := by
  cases hd with
  | none =>
    refine Or.inl ⟨A 0, List.mem_map.mpr ⟨Pole.imm (A 0) y, ?_, rfl⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, (mem_flattenNeed _ _).mpr h, rfl⟩))
  | some hh => exact Or.inr ⟨(r, ned), List.mem_singleton_self _, h⟩

theorem opsAt_all {k o : Nat} : ∀ {L : List (Nat × Pole)}, (∀ p ∈ L, p.1 = o) →
    opsAt k L = if k = o then L.map Prod.snd else []
  | [], _ => by split <;> rfl
  | (p1, p2) :: L, h => by
    have e : p1 = o := h _ (List.mem_cons_self ..)
    subst e
    have ih := opsAt_all (k := k) (L := L) fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold opsAt at ih ⊢
    rw [List.filterMap_cons, ih]
    by_cases ek : k = p1
    · subst ek; simp
    · simp [Ne.symm ek, ek]

theorem medeOut_le {o : Nat} {hd : Option Nat} : ∀ (r : Nat) (som : Noun) (ned : Need), r ≤ (medeOut o hd r som ned).re
  | r, _, Need.none => by simp [medeOut]
  | r, som, Need.this x => by cases som <;> simp [medeOut]
  | r, Noun.atom n, Need.pair p q => by cases hd <;> simp [medeOut, medeCrash]
  | r, Noun.atom n, Need.both x p q => by cases hd <;> simp [medeOut, medeCrash]
  | r, Noun.cell a b, Need.pair p q => by
    simp only [medeOut]; exact Nat.le_trans (medeOut_le r a p) (medeOut_le _ b q)
  | r, Noun.cell a b, Need.both x p q => by
    simp only [medeOut]; exact Nat.le_trans (medeOut_le r a p) (medeOut_le _ b q)

/-- **Every op of the loop** is an `imm` at the loop's block `o` into a register of the need, an `imm` into a fresh
register at `o` or at the head of `o`'s soft entry, or, at a block that is not soft, the `%cel` at `o` of a fresh
register. -/
theorem medeOut_ops {o : Nat} {hd : Option Nat} : ∀ (r : Nat) (som : Noun) (ned : Need),
    ∀ p ∈ (medeOut o hd r som ned).ops,
      (∃ n y, p.2 = Pole.imm n y ∧ ((p.1 = o ∧ NMem ned y) ∨
        ((p.1 = o ∨ hd = some p.1) ∧ r ≤ y ∧ y < (medeOut o hd r som ned).re))) ∨
        ∃ y, p.2 = Pole.cel y ∧ p.1 = o ∧ hd = none ∧ r ≤ y ∧ y < (medeOut o hd r som ned).re
  | r, _, Need.none => by simp [medeOut]
  | r, som, Need.this x => by
    intro e he
    cases som <;> simp only [medeOut, List.mem_singleton] at he <;> subst he <;>
      exact Or.inl ⟨_, x, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | r, Noun.atom n, Need.pair p q => by
    simp only [medeOut, medeCrash_re]; exact medeCrash_ops
  | r, Noun.atom n, Need.both x p q => by
    simp only [medeOut, medeCrash_re]; exact medeCrash_ops
  | r, Noun.cell a b, Need.pair p q => by
    intro e he
    simp only [medeOut, List.mem_append] at he ⊢
    have l1 := medeOut_le (o := o) (hd := hd) r a p
    have l2 := medeOut_le (o := o) (hd := hd) (medeOut o hd r a p).re b q
    rcases he with he | he
    · exact (medeOut_ops _ b q e he).imp
        (fun ⟨n, y, e1, e2⟩ => ⟨n, y, e1, e2.imp (fun h => ⟨h.1, Or.inr h.2⟩) fun h => ⟨h.1, by omega, h.2.2⟩⟩)
        fun ⟨y, e1, e2, e3, e4, e5⟩ => ⟨y, e1, e2, e3, by omega, e5⟩
    · exact (medeOut_ops r a p e he).imp
        (fun ⟨n, y, e1, e2⟩ => ⟨n, y, e1, e2.imp (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, h.2.1, by omega⟩⟩)
        fun ⟨y, e1, e2, e3, e4, e5⟩ => ⟨y, e1, e2, e3, e4, by omega⟩
  | r, Noun.cell a b, Need.both x p q => by
    intro e he
    simp only [medeOut, List.mem_append, List.mem_singleton] at he ⊢
    have l1 := medeOut_le (o := o) (hd := hd) r a p
    have l2 := medeOut_le (o := o) (hd := hd) (medeOut o hd r a p).re b q
    rcases he with (he | he) | rfl
    · exact (medeOut_ops _ b q e he).imp
        (fun ⟨n, y, e1, e2⟩ => ⟨n, y, e1, e2.imp (fun h => ⟨h.1, Or.inr (Or.inr h.2)⟩) fun h => ⟨h.1, by omega, h.2.2⟩⟩)
        fun ⟨y, e1, e2, e3, e4, e5⟩ => ⟨y, e1, e2, e3, by omega, e5⟩
    · exact (medeOut_ops r a p e he).imp
        (fun ⟨n, y, e1, e2⟩ => ⟨n, y, e1, e2.imp (fun h => ⟨h.1, Or.inr (Or.inl h.2)⟩) fun h => ⟨h.1, h.2.1, by omega⟩⟩)
        fun ⟨y, e1, e2, e3, e4, e5⟩ => ⟨y, e1, e2, e3, e4, by omega⟩
    · exact Or.inl ⟨_, x, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

/-- **Every pair the loop asks** is at a soft block, with a fresh register put by an `imm` at the head of the entry
and a part of the need. -/
theorem medeOut_ask {o : Nat} {hd : Option Nat} : ∀ (r : Nat) (som : Noun) (ned : Need),
    ∀ q ∈ (medeOut o hd r som ned).ask, (∃ h n, hd = some h ∧ (h, Pole.imm (A n) q.1) ∈ (medeOut o hd r som ned).ops) ∧
      r ≤ q.1 ∧ q.1 < (medeOut o hd r som ned).re ∧ ∀ y, NMem q.2 y → NMem ned y
  | r, _, Need.none => by simp [medeOut]
  | r, som, Need.this x => by cases som <;> simp [medeOut]
  | r, Noun.atom n, Need.pair p q => by cases hd <;> simp [medeOut, medeCrash]
  | r, Noun.atom n, Need.both x p q => by cases hd <;> simp [medeOut, medeCrash]
  | r, Noun.cell a b, Need.pair p q => by
    intro e he
    simp only [medeOut, List.mem_append] at he ⊢
    have l1 := medeOut_le (o := o) (hd := hd) r a p
    have l2 := medeOut_le (o := o) (hd := hd) (medeOut o hd r a p).re b q
    rcases he with he | he
    · obtain ⟨⟨h, n, e1, e2⟩, a1, a2, a3⟩ := medeOut_ask _ b q e he
      exact ⟨⟨h, n, e1, Or.inl e2⟩, by omega, a2, fun y hy => Or.inr (a3 y hy)⟩
    · obtain ⟨⟨h, n, e1, e2⟩, a1, a2, a3⟩ := medeOut_ask r a p e he
      exact ⟨⟨h, n, e1, Or.inr e2⟩, a1, by omega, fun y hy => Or.inl (a3 y hy)⟩
  | r, Noun.cell a b, Need.both x p q => by
    intro e he
    simp only [medeOut, List.mem_append] at he ⊢
    have l1 := medeOut_le (o := o) (hd := hd) r a p
    have l2 := medeOut_le (o := o) (hd := hd) (medeOut o hd r a p).re b q
    rcases he with he | he
    · obtain ⟨⟨h, n, e1, e2⟩, a1, a2, a3⟩ := medeOut_ask _ b q e he
      exact ⟨⟨h, n, e1, Or.inl (Or.inl e2)⟩, by omega, a2, fun y hy => Or.inr (Or.inr (a3 y hy))⟩
    · obtain ⟨⟨h, n, e1, e2⟩, a1, a2, a3⟩ := medeOut_ask r a p e he
      exact ⟨⟨h, n, e1, Or.inl (Or.inr e2)⟩, a1, by omega, fun y hy => Or.inr (Or.inl (a3 y hy))⟩

/-- **Every register of the need** gets an `imm` at the loop's block, or is in a pair the loop asks. -/
theorem medeOut_cover {o : Nat} {hd : Option Nat} : ∀ (r : Nat) (som : Noun) (ned : Need) (y : Nat), NMem ned y →
    (∃ n, (o, Pole.imm n y) ∈ (medeOut o hd r som ned).ops) ∨ ∃ q ∈ (medeOut o hd r som ned).ask, NMem q.2 y
  | r, _, Need.none, y, h => h.elim
  | r, som, Need.this x, y, h => by cases som <;> simp_all [medeOut, NMem]
  | r, Noun.atom n, Need.pair p q, y, h => by simp only [medeOut]; exact medeCrash_cover h
  | r, Noun.atom n, Need.both x p q, y, h => by simp only [medeOut]; exact medeCrash_cover h
  | r, Noun.cell a b, Need.pair p q, y, h => by
    simp only [medeOut, List.mem_append]
    rcases h with h | h
    · rcases medeOut_cover r a p y h with ⟨n, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨n, Or.inr e⟩
      · exact Or.inr ⟨q, Or.inr hq, e⟩
    · rcases medeOut_cover _ b q y h with ⟨n, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨n, Or.inl e⟩
      · exact Or.inr ⟨q, Or.inl hq, e⟩
  | r, Noun.cell a b, Need.both x p q, y, h => by
    simp only [medeOut, List.mem_append, List.mem_singleton]
    rcases h with rfl | h | h
    · exact Or.inl ⟨_, Or.inr rfl⟩
    · rcases medeOut_cover r a p y h with ⟨n, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨n, Or.inl (Or.inr e)⟩
      · exact Or.inr ⟨q, Or.inr hq, e⟩
    · rcases medeOut_cover _ b q y h with ⟨n, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨n, Or.inl (Or.inl e)⟩
      · exact Or.inr ⟨q, Or.inl hq, e⟩

/-- **At a block that is not soft** the loop asks nothing and puts every op at its block. -/
theorem medeOut_none {o : Nat} (r : Nat) (som : Noun) (ned : Need) :
    (medeOut o none r som ned).ask = [] ∧ ∀ k, opsAt k (medeOut o none r som ned).ops =
      if k = o then (medeOut o none r som ned).ops.map Prod.snd else [] := by
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_, fun k => opsAt_all fun p hp => ?_⟩
  · obtain ⟨⟨h, n, e, -⟩, -⟩ := medeOut_ask r som ned q hq; cases e
  · rcases medeOut_ops r som ned p hp with ⟨-, -, -, ⟨e, -⟩ | ⟨e | e, -⟩⟩ | ⟨-, -, e, -⟩
    · exact e
    · exact e
    · cases e
    · exact e

/-! ## The walk -/

/-- **One call of `+mede`'s gate**, as a record: the block `o` and the sure need `s` it was called with, the
registers `[lo, mid)` that `+sure-require-look` took and the need `ned` it made, and the head `hd` of `o`'s soft
entry if `o` is soft.  The loop's part is `MedeV.out`. -/
structure MedeV (S : Type) where
  o : Nat
  s : Sure S
  lo : Nat
  mid : Nat
  ned : Need
  hd : Option Nat

/-- What the loop of the call did, in closed form. -/
def MedeV.out (som : Noun) (v : MedeV S) : MedeOut := medeOut v.o v.hd v.mid som v.ned

/-- The ops of the calls, the later calls first. -/
def medeOpsW (som : Noun) : List (MedeV S) → List (Nat × Pole)
  | [] => []
  | v :: vs => medeOpsW som vs ++ (v.out som).ops

/-- The pairs the calls asked, with their blocks, the later calls first. -/
def medeAskW (som : Noun) : List (MedeV S) → List (Nat × Nat × Need)
  | [] => []
  | v :: vs => medeAskW som vs ++ (v.out som).ask.map fun p => (v.o, p)

/-- The registers of the calls follow one another from `a` to `b`. -/
def MChain (som : Noun) : Nat → Nat → List (MedeV S) → Prop
  | a, b, [] => a = b
  | a, b, v :: vs => v.lo = a ∧ MChain som (v.out som).re b vs

theorem medeOpsW_append (som : Noun) : ∀ (a b : List (MedeV S)),
    medeOpsW som (a ++ b) = medeOpsW som b ++ medeOpsW som a
  | [], b => by simp [medeOpsW]
  | v :: a, b => by simp [medeOpsW, medeOpsW_append som a b, List.append_assoc]

theorem medeAskW_append (som : Noun) : ∀ (a b : List (MedeV S)),
    medeAskW som (a ++ b) = medeAskW som b ++ medeAskW som a
  | [], b => by simp [medeAskW]
  | v :: a, b => by simp [medeAskW, medeAskW_append som a b, List.append_assoc]

theorem MChain.append {som : Noun} : ∀ {a b c : Nat} {vs1 vs2 : List (MedeV S)}, MChain som a b vs1 →
    MChain som b c vs2 → MChain som a c (vs1 ++ vs2)
  | _, _, _, [], _, h1, h2 => by cases h1; exact h2
  | _, _, _, _ :: _, _, ⟨e, h1⟩, h2 => ⟨e, MChain.append h1 h2⟩

/-- **The walk of `+mede`'s gate in closed form** from `s` to `s'`, one record per call: the call of
`+sure-require-look` and the head of the block's soft entry at the start, the ops and asks of the loops
(`MedeEff`), the registers chained. -/
structure MedeWalkS (som : Noun) (s s' : GenSf Map) (vs : List (MedeV S)) : Prop where
  eff : MedeEff s s' (medeOpsW som vs) (medeAskW som vs)
  chain : MChain som s.g.re s'.g.re vs
  vis : ∀ v ∈ vs, (∃ G : Gen Map, G.re = v.lo ∧ sureRequireLook v.s G = some (v.ned, { G with re := v.mid })) ∧
    v.hd = headOf s.soft v.o

theorem MedeWalkS.nil (som : Noun) (s : GenSf Map) : MedeWalkS som s s ([] : List (MedeV S)) :=
  ⟨MedeEff.refl s, rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem MedeWalkS.trans {som : Noun} {s1 s2 s3 : GenSf Map} {vs1 vs2 : List (MedeV S)}
    (a : MedeWalkS som s1 s2 vs1) (b : MedeWalkS som s2 s3 vs2) : MedeWalkS som s1 s3 (vs1 ++ vs2) :=
  ⟨by rw [medeOpsW_append, medeAskW_append]; exact a.eff.trans b.eff, a.chain.append b.chain, fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact a.vis v hv
    · exact ⟨(b.vis v hv).1, (b.vis v hv).2.trans (a.eff.headOf v.o)⟩⟩

/-- **One call of `+mede`'s gate**, as a record. -/
theorem medeGateS_rec {som : Noun} {o : Nat} {sur : Sure S} {s s' : GenSf Map}
    (h : (do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned : CMS Map Unit) s = some ((), s'))
    (hd : s.g.drop = false) : ∃ v : MedeV S, v.o = o ∧ v.s = sur ∧ MedeWalkS som s s' [v] := by
  obtain ⟨ned, s1, h1, h2⟩ := Raw.stateT_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  obtain ⟨k, rfl⟩ := (sureRequireLook_spec h1').gen
  obtain ⟨r2, E2⟩ := medeLoopS_spec som ned h2 hd
  refine ⟨⟨o, sur, s.g.re, k, ned, headOf s.soft o⟩, rfl, rfl, ⟨?_, ⟨rfl, r2.symm⟩, fun v hv => ?_⟩⟩
  · have E1 : MedeEff s ⟨{ s.g with re := k }, s.soft⟩ [] [] :=
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => (map_preOps_nil _).symm, fun k => by cases HoonMap.get s.soft k <;> rfl⟩
    simpa [medeOpsW, medeAskW, MedeV.out] using E1.trans E2
  · rw [List.mem_singleton] at hv; subst hv; exact ⟨⟨s.g, rfl, h1'⟩, rfl⟩

mutual
/-- **The walk of `+mede`'s gate** from a state not dropping, as records in the order of `visits`. -/
theorem medeWalkLS {som : Noun} : ∀ (o : Nat) (l : Lazy S) (s s' : GenSf Map),
    walkLazyS (fun o sur => do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned) o l s = some ((), s') →
    s.g.drop = false → ∃ vs : List (MedeV S), vs.map (fun v => (v.o, v.s)) = visits o l ∧ MedeWalkS som s s' vs
  | o, mk sur fk bd, s, s', h, hd => by
    unfold walkLazyS at h
    obtain ⟨u, s1, h1, hr⟩ := Raw.stateT_bind_some h
    obtain ⟨v, rfl, rfl, W1⟩ := medeGateS_rec h1 hd
    by_cases hfb : (fk.isEmpty && bd.isEmpty) = true
    · rw [if_pos hfb] at hr
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact ⟨[v], by simp [visits, visitsF, visitsB], W1⟩
    · rw [if_neg hfb] at hr
      obtain ⟨u2, s2, h2, h3⟩ := Raw.stateT_bind_some hr
      obtain ⟨vs2, e2, W2⟩ := medeWalkFS fk s1 s2 h2 (W1.eff.drop.trans hd)
      obtain ⟨vs3, e3, W3⟩ := medeWalkBS bd s2 s' h3 (W2.eff.drop.trans (W1.eff.drop.trans hd))
      exact ⟨v :: (vs2 ++ vs3), by simp [visits, e2, e3], W1.trans (W2.trans W3)⟩

theorem medeWalkFS {som : Noun} : ∀ (fk : List (ForkE S)) (s s' : GenSf Map),
    walkForksS (fun o sur => do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned) fk s = some ((), s') →
    s.g.drop = false → ∃ vs : List (MedeV S), vs.map (fun v => (v.o, v.s)) = visitsF fk ∧ MedeWalkS som s s' vs
  | [], s, s', h, _ => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], rfl, MedeWalkS.nil som s⟩
  | ((oy, y), (on, n)) :: rest, s, s', h, hd => by
    unfold walkForksS at h
    obtain ⟨u1, s1, h1, h⟩ := Raw.stateT_bind_some h
    obtain ⟨u2, s2, h2, h3⟩ := Raw.stateT_bind_some h
    obtain ⟨vs1, e1, W1⟩ := medeWalkLS oy y s s1 h1 hd
    obtain ⟨vs2, e2, W2⟩ := medeWalkLS on n s1 s2 h2 (W1.eff.drop.trans hd)
    obtain ⟨vs3, e3, W3⟩ := medeWalkFS rest s2 s' h3 (W2.eff.drop.trans (W1.eff.drop.trans hd))
    exact ⟨vs1 ++ vs2 ++ vs3, by simp [visitsF, e1, e2, e3], (W1.trans W2).trans W3⟩

theorem medeWalkBS {som : Noun} : ∀ (bd : List (Nat × Lazy S)) (s s' : GenSf Map),
    walkBondsS (fun o sur => do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned) bd s = some ((), s') →
    s.g.drop = false → ∃ vs : List (MedeV S), vs.map (fun v => (v.o, v.s)) = visitsB bd ∧ MedeWalkS som s s' vs
  | [], s, s', h, _ => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], rfl, MedeWalkS.nil som s⟩
  | (o, l) :: rest, s, s', h, hd => by
    unfold walkBondsS at h
    obtain ⟨u1, s1, h1, h2⟩ := Raw.stateT_bind_some h
    obtain ⟨vs1, e1, W1⟩ := medeWalkLS o l s s1 h1 hd
    obtain ⟨vs2, e2, W2⟩ := medeWalkBS rest s1 s' h2 (W1.eff.drop.trans hd)
    exact ⟨vs1 ++ vs2, by simp [visitsB, e1, e2], W1.trans W2⟩
end

/-! ## `+mede` -/

/-- **The spec of `+mede`** on the soft state: the block `o` hopping to `th` is emitted; unless dropping, the
walk of the gate over the visits of `+walk-lazy` in closed form (`MedeWalkS`). -/
theorem medeLS_spec {th : Jmp} {som : Noun} {laz : Lazy S} {s s' : GenSf Map} {o : Nat}
    (h : medeLS th som laz s = some (o, s')) :
    o = s.g.bo ∧ (s.g.drop = true → s' = ⟨s.g.emitted ⟨[], [], Termin.hop th⟩, s.soft⟩) ∧
      (s.g.drop = false → ∃ vs : List (MedeV S), vs.map (fun v => (v.o, v.s)) = visits o laz ∧
        MedeWalkS som ⟨s.g.emitted ⟨[], [], Termin.hop th⟩, s.soft⟩ s' vs) := by
  unfold medeLS at h
  obtain ⟨o1, s1, h1, h⟩ := Raw.stateT_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  rw [emit_apply] at h1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1')
  obtain ⟨s2, s3, h2, h⟩ := Raw.stateT_bind_some h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
  cases hd : s.g.drop
  · simp only [emitted_drop, hd, Bool.false_eq_true, if_false] at h
    obtain ⟨u, s4, h4, h⟩ := Raw.stateT_bind_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, fun e => absurd e (by simp), fun _ => medeWalkLS _ laz _ _ h4 (by simpa [emitted_drop] using hd)⟩
  · simp only [emitted_drop, hd, if_true] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, fun _ => rfl, fun e => absurd e (by simp)⟩

/-- **The spec of the plain `+mede`** on a lazy need: `medeLS_spec` at the empty soft map, where no block is
soft (`medeLS_lifts`): no call asks, every op is at its call's block. -/
theorem medeL_spec {th : Jmp} {som : Noun} {laz : Lazy S} {g g' : Gen Map} {o : Nat}
    (h : medeL th som laz g = some (o, g')) :
    o = g.bo ∧ (g.drop = true → g' = g.emitted ⟨[], [], Termin.hop th⟩) ∧
      (g.drop = false → ∃ vs : List (MedeV S), vs.map (fun v => (v.o, v.s)) = visits o laz ∧
        (∀ v ∈ vs, v.hd = none) ∧
        MedeWalkS som (⟨g.emitted ⟨[], [], Termin.hop th⟩, HoonMap.empty⟩ : GenSf Map) ⟨g', HoonMap.empty⟩ vs) := by
  have hl := medeLS_lifts (HoonMap.empty : Map SoftCall) th som laz
    (fun o => Compiler.lazyAll_of (fun _ _ => Or.inl (HoonMap.get_empty _)) o laz) g
  rw [h] at hl
  obtain ⟨e, hd1, hd2⟩ := medeLS_spec hl
  refine ⟨e, fun hd => by simpa using congrArg GenSf.g (hd1 hd), fun hd => ?_⟩
  obtain ⟨vs, ev, W⟩ := hd2 hd
  exact ⟨vs, ev, fun v hv => (W.vis v hv).2.trans (by simp [headOf, HoonMap.get_empty]), W⟩

/-- **The spec of `+mede` on a sure need**: `medeL_spec` at `ofSure` (`medeL_toL`): one call, at the block. -/
theorem mede_spec {th : Jmp} {som : Noun} {sur : Sure S} {g g' : Gen Map} {o : Nat}
    (h : mede th som sur g = some (o, g')) :
    o = g.bo ∧ (g.drop = true → g' = g.emitted ⟨[], [], Termin.hop th⟩) ∧
      (g.drop = false → ∃ v : MedeV S, v.o = o ∧ v.s = sur ∧ v.hd = none ∧
        MedeWalkS som (⟨g.emitted ⟨[], [], Termin.hop th⟩, HoonMap.empty⟩ : GenSf Map) ⟨g', HoonMap.empty⟩ [v]) := by
  have e0 : (medeL th som (ofSure sur) : CM Map Nat) = mede th som sur := by simp [medeL, mede, walkLazy_ofSure]
  rw [← e0] at h
  obtain ⟨e, hd1, hd2⟩ := medeL_spec h
  refine ⟨e, hd1, fun hd => ?_⟩
  obtain ⟨vs, ev, hn, W⟩ := hd2 hd
  rw [ofSure, visits_ofSure] at ev
  match vs, ev with
  | [v], ev =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at ev
    exact ⟨v, ev.1, ev.2, hn v (List.mem_singleton_self v), W⟩

/-! ## The plain `+mede` on a sure need, at the register level -/

/-- The ops of the loop at a block that is not soft, in front of it. -/
def medeOps (o r : Nat) (som : Noun) (ned : Need) : List Pole := (medeOut o none r som ned).ops.map Prod.snd

/-- Every op of the plain loop is an `imm` into a register of the need or a fresh one, or the `%cel` of a fresh one. -/
theorem medeOps_ops {o r : Nat} {som : Noun} {ned : Need} :
    ∀ p ∈ medeOps o r som ned, (∃ n y, p = Pole.imm n y ∧ (NMem ned y ∨ (r ≤ y ∧ y < (medeOut o none r som ned).re))) ∨
      ∃ y, p = Pole.cel y ∧ r ≤ y ∧ y < (medeOut o none r som ned).re := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rcases medeOut_ops r som ned q hq with ⟨n, y, e, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨y, e, -, -, h⟩
  · exact Or.inl ⟨n, y, e, Or.inl h⟩
  · exact Or.inl ⟨n, y, e, Or.inr h⟩
  · exact Or.inr ⟨y, e, h⟩

/-- Every register of the need gets an `imm` from the plain loop. -/
theorem medeOps_cover {o r : Nat} {som : Noun} {ned : Need} {y : Nat} (h : NMem ned y) :
    ∃ n, Pole.imm n y ∈ medeOps o r som ned := by
  rcases medeOut_cover (o := o) (hd := none) r som ned y h with ⟨n, e⟩ | ⟨q, hq, -⟩
  · exact ⟨n, List.mem_map.mpr ⟨_, e, rfl⟩⟩
  · rw [(medeOut_none (o := o) r som ned).1] at hq; exact absurd hq List.not_mem_nil

theorem medeOps_pair (o r : Nat) (a b : Noun) (p q : Need) : medeOps o r (Noun.cell a b) (Need.pair p q) =
    medeOps o (medeOut o none r a p).re b q ++ medeOps o r a p := by simp [medeOps, medeOut]

theorem medeOps_both (o r : Nat) (a b : Noun) (x : Nat) (p q : Need) : medeOps o r (Noun.cell a b) (Need.both x p q) =
    medeOps o (medeOut o none r a p).re b q ++ (medeOps o r a p ++ [Pole.imm (C a b) x]) := by
  simp [medeOps, medeOut]

theorem medeOps_crash (o r n : Nat) (ned : Need) : (medeCrash o none n r ned).ops.map Prod.snd =
    Pole.imm (A n) r :: Pole.cel r :: (flattenNeed ned).map fun x => Pole.imm (A 0) x := by
  simp [medeCrash, Function.comp_def]

section
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}

/-- **What the plain loop's ops do**: put the constant in the registers of the need, where the constant has the
need's shape, leaving every other register; crash otherwise. -/
theorem medeOps_sem {o : Nat} : ∀ (r : Nat) (som : Noun) (ned : Need) (regs : Map (Option Noun)), Distinct ned →
    (Fits ned som → ∃ regs', Runs lib O c gul st t (medeOps o r som ned) regs regs' ∧ HoldsN ned regs' som ∧
      ∀ x, ¬ NMem ned x → SkaModel.read x regs' = SkaModel.read x regs) ∧
    (¬ Fits ned som → Crashes lib O c gul st t (medeOps o r som ned) regs)
  | r, som, Need.none, regs, _ => by
    cases som <;> exact ⟨fun _ => ⟨regs, Runs.nil regs, trivial, fun _ _ => rfl⟩, fun hn => absurd trivial hn⟩
  | r, som, Need.this x, regs, _ => by
    have e : medeOps o r som (Need.this x) = [Pole.imm som x] := by cases som <;> rfl
    rw [e]
    exact ⟨fun _ => ⟨_, runs_imm som x regs, read_store_eq x som regs, fun r' hr' =>
      read_store_ne (by simpa [NMem] using hr') _ _⟩, fun hn => absurd trivial hn⟩
  | r, Noun.atom n, Need.pair p q, regs, _ => by
    simp only [medeOps, medeOut, medeOps_crash]
    exact ⟨fun hf => by simp [Fits] at hf, fun _ => crashes_imm_cel _ _ _ regs⟩
  | r, Noun.atom n, Need.both x p q, regs, _ => by
    simp only [medeOps, medeOut, medeOps_crash]
    exact ⟨fun hf => by simp [Fits] at hf, fun _ => crashes_imm_cel _ _ _ regs⟩
  | r, Noun.cell a b, Need.pair p q, regs, hdist => by
    rw [medeOps_pair]
    obtain ⟨dp, dq, dpq⟩ := hdist
    refine ⟨fun hf => ?_, fun hn => ?_⟩
    · obtain ⟨regs2, R2, H2, K2⟩ := (medeOps_sem _ b q regs dq).1 hf.2
      obtain ⟨regs1, R1, H1, K1⟩ := (medeOps_sem r a p regs2 dp).1 hf.1
      exact ⟨regs1, R2.append R1, ⟨H1, HoldsN.agree q (fun x hx => K1 x fun hp => dpq x hp hx) H2⟩,
        fun x hx => (K1 x fun h => hx (Or.inl h)).trans (K2 x fun h => hx (Or.inr h))⟩
    · by_cases hq : Fits q b
      · obtain ⟨regs2, R2, _, _⟩ := (medeOps_sem _ b q regs dq).1 hq
        exact Crashes.append_right R2 ((medeOps_sem r a p regs2 dp).2 fun hp => hn ⟨hp, hq⟩)
      · exact Crashes.append_left ((medeOps_sem _ b q regs dq).2 hq)
  | r, Noun.cell a b, Need.both x p q, regs, hdist => by
    rw [medeOps_both]
    obtain ⟨dp, dq, dpq, rp, rq⟩ := hdist
    refine ⟨fun hf => ?_, fun hn => ?_⟩
    · obtain ⟨regs2, R2, H2, K2⟩ := (medeOps_sem _ b q regs dq).1 hf.2
      obtain ⟨regs1, R1, H1, K1⟩ := (medeOps_sem r a p regs2 dp).1 hf.1
      refine ⟨_, R2.append (R1.append (runs_imm _ x regs1)), ⟨read_store_eq _ _ _, ?_, ?_⟩, ?_⟩
      · exact HoldsN.agree p (fun y hy => read_store_ne (fun e => rp (by rw [← e]; exact hy)) _ _) H1
      · exact HoldsN.agree q (fun y hy => (read_store_ne (fun e => rq (by rw [← e]; exact hy)) _ _).trans
          (K1 y fun hp => dpq y hp hy)) H2
      · intro y hy
        rw [read_store_ne (fun e => hy (Or.inl e))]
        exact (K1 y fun h => hy (Or.inr (Or.inl h))).trans (K2 y fun h => hy (Or.inr (Or.inr h)))
    · by_cases hq : Fits q b
      · obtain ⟨regs2, R2, _, _⟩ := (medeOps_sem _ b q regs dq).1 hq
        exact Crashes.append_right R2
          (Crashes.append_left ((medeOps_sem r a p regs2 dp).2 fun hp => hn ⟨hp, hq⟩))
      · exact Crashes.append_left ((medeOps_sem _ b q regs dq).2 hq)

end

/-- **The plain loop of `+mede`, not dropping, in closed form**: `medeLoopS_spec` at the empty soft map
(`medeLoopS_lifts`). -/
theorem medeLoop_plain {o : Nat} {som : Noun} {ned : Need} {g g' : Gen Map} {u : Unit}
    (h : medeLoop o som ned g = some (u, g')) (hd : g.drop = false) :
    g'.re = (medeOut o none g.re som ned).re ∧ g'.drop = g.drop ∧ g'.bo = g.bo ∧ g'.id = g.id ∧ g'.tags = g.tags ∧
      g'.cond = g.cond ∧ ∀ x, HoonMap.get g'.blocks x =
        (HoonMap.get g.blocks x).map (preOps (if x = o then medeOps o g.re som ned else [])) := by
  have hl := medeLoopS_lifts (HoonMap.empty : Map SoftCall) o som ned (Or.inl (HoonMap.get_empty _)) g
  rw [h] at hl
  obtain ⟨r1, E⟩ := medeLoopS_spec som ned hl hd
  have e0 : headOf (HoonMap.empty : Map SoftCall) o = none := by simp [headOf, HoonMap.get_empty]
  rw [e0] at r1 E
  exact ⟨r1, E.drop, E.bo, E.id, E.tags, E.cond, fun x => by
    rw [E.blocks x, (medeOut_none g.re som ned).2 x]; rfl⟩

/-- **The plain gate of `+mede`** (`+sure-require-look`, then the loop), not dropping, in closed form. -/
theorem medeGate_plain {som : Noun} {o : Nat} {sur : Sure S} {g g' : Gen Map}
    (h : (do let ned ← sureRequireLook sur; medeLoop o som ned : CM Map Unit) g = some ((), g')) (hd : g.drop = false) :
    ∃ k ned, sureRequireLook sur g = some (ned, { g with re := k }) ∧ g'.re = (medeOut o none k som ned).re ∧
      g'.drop = g.drop ∧ g'.bo = g.bo ∧ g'.id = g.id ∧ g'.tags = g.tags ∧ g'.cond = g.cond ∧
      ∀ x, HoonMap.get g'.blocks x = (HoonMap.get g.blocks x).map (preOps (if x = o then medeOps o k som ned else [])) := by
  obtain ⟨ned, g1, h1, h2⟩ := Raw.stateT_bind_some h
  obtain ⟨k, rfl⟩ := (sureRequireLook_spec h1).gen
  obtain ⟨r2, d2, b2, i2, t2, c2, bl2⟩ := medeLoop_plain h2 hd
  exact ⟨k, ned, h1, r2, d2, b2, i2, t2, c2, bl2⟩

/-- **`+mede` on a sure need, not dropping, at the register level** (`mede_spec`): the new block `o = g.bo`
hopping to `th` with the loop's ops in front, every other block as before; the call of `+sure-require-look`
(registers `[g.re, k)`), then the loop's registers `[k, g'.re)`. -/
theorem mede_plain {th : Jmp} {som : Noun} {sur : Sure S} {g g' : Gen Map} {o : Nat}
    (h : mede th som sur g = some (o, g')) (hd : g.drop = false) :
    o = g.bo ∧ ∃ (G : Gen Map) (k : Nat) (ned : Need), G.re = g.re ∧
      sureRequireLook sur G = some (ned, { G with re := k }) ∧ g'.re = (medeOut o none k som ned).re ∧
      g'.drop = g.drop ∧ g'.bo = g.bo + 1 ∧ g'.id = g.id ∧ g'.tags = g.tags ∧ g'.cond = g.cond ∧
      HoonMap.get g'.blocks o = some ⟨[], medeOps o k som ned, Termin.hop th⟩ ∧
      ∀ x, x ≠ o → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  obtain ⟨ho, -, H⟩ := mede_spec h
  obtain ⟨v, rfl, rfl, hv, W⟩ := H hd
  obtain ⟨⟨G, hG, hl⟩, -⟩ := W.vis v (List.mem_singleton_self v)
  obtain ⟨e1, e2⟩ := W.chain
  have hb : ∀ x, HoonMap.get g'.blocks x = (HoonMap.get (g.emitted ⟨[], [], Termin.hop th⟩).blocks x).map
      (preOps (if x = v.o then medeOps v.o v.mid som v.ned else [])) := fun x => by
    rw [W.eff.blocks x]
    simp only [medeOpsW, List.nil_append, MedeV.out, hv, (medeOut_none v.mid som v.ned).2 x, medeOps]
  refine ⟨ho, G, v.mid, v.ned, hG.trans e1, hl, by rw [← e2]; simp [MedeV.out, hv], W.eff.drop, W.eff.bo, W.eff.id,
    W.eff.tags, W.eff.cond, ?_, fun x hx => ?_⟩
  · rw [hb, if_pos rfl, ho]; simp [Gen.emitted, hd, HoonMap.get_put, preOps]
  · rw [hb, if_neg hx]; simp [Gen.emitted, hd, HoonMap.get_put, ← ho, hx, map_preOps_nil]

end Comp
end SkaModel
end Formalization
