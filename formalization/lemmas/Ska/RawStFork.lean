import lemmas.Ska.RawStRun
import lemmas.Ska.CompForkNeed
import lemmas.Ska.CompNestCoerce

/-!
# `RawSt` along `+fork-need`, `+fork-sure` and `+fork` (track O7)

The run invariant `RG` and the frame `Fr` (`RawStRun.lean`, track O6) through the arms of `%6`
that fork a need:
* **`JIn x R bl`**: every jump into `x` meets `R` (the label of the block that holds it, the
  jump); `JIn.fr` (a frame keeps it at an old label outside `T`), `JIn.put`, `JIn.insertHop`.
* **`Isl C bl bo`**: an island: labels below `bo`, closed under jumps (forward) and under
  predecessors (backward).  `Isl.reach`: an island holding `o1` and `o2` and not `a` gives the
  two reach premises of `rg_insertHop` (the one lemma "a closed set not containing `a`", proved
  once and used at every fork entry).  It is kept by frames (`Isl.fr`), by puts off it
  (`Isl.put`, `Isl.insertHop`) and grows by a put into it (`Isl.grow`).
* **`rg_forkNeed`**, **`rg_forkSure`**: `+fork-need` keeps `RG`; the join `barg` (the old `bo`)
  hops to `o`, `o0` and `o1` hop to it with its arity, and only they do (`FJ`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Jumps into a label, kept blocks, islands -/

/-- **Every jump into `x` meets `R`** (`R k j`: the jump `j` of the block at `k`). -/
def JIn (x : Nat) (R : Nat → Jmp → Prop) (bl : Map Blob) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → ∀ j ∈ finJumps b.fin, j.there = x → R k j

theorem JIn.mono {x : Nat} {R R' : Nat → Jmp → Prop} {bl : Map Blob} (h : JIn x R bl) (hR : ∀ k j, R k j → R' k j) :
    JIn x R' bl := fun k b hb j hj e => hR k j (h k b hb j hj e)

/-- A frame keeps `JIn` at an old label outside its `T`. -/
theorem JIn.fr {x : Nat} {R : Nat → Jmp → Prop} {T : Nat → Prop} {g g' : Comp.Gen Map} (h : JIn x R g.blocks)
    (F : Fr T g g') (hx : x < g.bo) (hT : ¬ T x) : JIn x R g'.blocks := fun k b hb j hj e => by
  rcases F.pred k b hb j hj (by rw [e]; exact hx) with t | ⟨b0, hb0, hj0⟩
  · exact absurd (e ▸ t) hT
  · exact h k b0 hb0 j hj0 e

theorem JIn.put {x p : Nat} {R : Nat → Jmp → Prop} {bl : Map Blob} {b : Blob} (h : JIn x R bl)
    (hb : ∀ j ∈ finJumps b.fin, j.there = x → R p j) : JIn x R (HoonMap.put bl p b) := fun k c hc j hj e => by
  rw [HoonMap.get_put] at hc
  split at hc
  · rename_i hk; cases hc; rw [hk]; exact hb j hj e
  · exact h k c hc j hj e

/-- Nothing jumps to a label from `bo` on. -/
theorem jin_fresh {g : Comp.Gen Map} (h : RG g) {x : Nat} (hx : g.bo ≤ x) (R : Nat → Jmp → Prop) : JIn x R g.blocks :=
  fun k b hb j hj e => absurd (h.rk.2.2 k b hb j hj) (by omega)

/-- **The block at `x` keeps its parameters and end; no block stays no block.** -/
def SameAt (x : Nat) (bl bl' : Map Blob) : Prop :=
  (∀ b, HoonMap.get bl x = some b → ∃ b', HoonMap.get bl' x = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin) ∧
  (HoonMap.get bl x = Option.none → HoonMap.get bl' x = Option.none)

theorem SameAt.refl (x : Nat) (bl : Map Blob) : SameAt x bl bl := ⟨fun b h => ⟨b, h, rfl, rfl⟩, id⟩

theorem SameAt.trans {x : Nat} {a b c : Map Blob} (h1 : SameAt x a b) (h2 : SameAt x b c) : SameAt x a c :=
  ⟨fun z hz => by
    obtain ⟨z1, h1', p1, f1⟩ := h1.1 z hz
    obtain ⟨z2, h2', p2, f2⟩ := h2.1 z1 h1'
    exact ⟨z2, h2', p2.trans p1, f2.trans f1⟩, fun h => h2.2 (h1.2 h)⟩

theorem SameAt.of_eq {x : Nat} {bl bl' : Map Blob} (h : HoonMap.get bl' x = HoonMap.get bl x) : SameAt x bl bl' :=
  ⟨fun b hb => ⟨b, by rw [h, hb], rfl, rfl⟩, fun hn => by rw [h, hn]⟩

theorem SameAt.put {x p : Nat} {bl : Map Blob} {b : Blob} (hx : x ≠ p) : SameAt x bl (HoonMap.put bl p b) :=
  SameAt.of_eq (by rw [HoonMap.get_put, if_neg hx])

/-- What `SameAt` keeps: a block with its parameters and end. -/
def EndAt (bl : Map Blob) (x : Nat) (p : List Nat) (f : Termin) : Prop :=
  ∃ b, HoonMap.get bl x = some b ∧ b.par = p ∧ b.fin = f

theorem EndAt.same {bl bl' : Map Blob} {x : Nat} {p : List Nat} {f : Termin} (h : EndAt bl x p f) (s : SameAt x bl bl') :
    EndAt bl' x p f := by
  obtain ⟨b, hb, hp, hf⟩ := h
  obtain ⟨b', hb', p', f'⟩ := s.1 b hb
  exact ⟨b', hb', p'.trans hp, f'.trans hf⟩

/-- **The blocks below `bo` off `A` keep their parameters and ends.** -/
def Keep (A : Nat → Prop) (g g' : Comp.Gen Map) : Prop := ∀ x, x < g.bo → ¬ A x → SameAt x g.blocks g'.blocks

theorem Keep.trans {A : Nat → Prop} {g0 g1 g2 : Comp.Gen Map} (h1 : Keep A g0 g1) (h2 : Keep A g1 g2)
    (hb : g0.bo ≤ g1.bo) : Keep A g0 g2 :=
  fun x hx ha => (h1 x hx ha).trans (h2 x (Nat.lt_of_lt_of_le hx hb) ha)

theorem Keep.mono {A A' : Nat → Prop} {g g' : Comp.Gen Map} (h : Keep A g g') (hA : ∀ x, A x → A' x) : Keep A' g g' :=
  fun x hx ha => h x hx fun a => ha (hA x a)

/-- **An island**: labels below `bo`, closed under jumps and under predecessors. -/
structure Isl (C : Nat → Prop) (bl : Map Blob) (bo : Nat) : Prop where
  lt : ∀ x, C x → x < bo
  fwd : ∀ k b, C k → HoonMap.get bl k = some b → ∀ j ∈ finJumps b.fin, C j.there
  bwd : ∀ x, C x → JIn x (fun k _ => C k) bl

/-- **A set closed under jumps keeps every path that starts in it.** -/
theorem jreach_fwd {bl : Map Blob} {C : Nat → Prop}
    (hf : ∀ k b, C k → HoonMap.get bl k = some b → ∀ j ∈ finJumps b.fin, C j.there) {x y : Nat}
    (h : JReach bl x y) : C x → C y := by
  induction h with
  | refl => exact id
  | step e _ ih =>
    intro hx
    obtain ⟨b, hb, j, hj, rfl⟩ := e
    exact ih (hf _ b hx hb j hj)

/-- **A set closed under predecessors holds every path that ends in it.** -/
theorem jreach_bwd {bl : Map Blob} {C : Nat → Prop} (hb : ∀ x, C x → JIn x (fun k _ => C k) bl) {x y : Nat}
    (h : JReach bl x y) : C y → C x := by
  induction h with
  | refl => exact id
  | step e _ ih =>
    intro hy
    obtain ⟨b, hb', j, hj, e'⟩ := e
    exact hb _ (ih hy) _ b hb' j hj e'

/-- **An island holding `o1` and `o2` and not `a`** gives the two reach premises of
`rg_insertHop`: `o1` does not reach `a`, and `a`'s target does not reach `o2`. -/
theorem Isl.reach {C : Nat → Prop} {bl : Map Blob} {bo : Nat} (I : Isl C bl bo) {a o1 o2 : Nat} (ha : ¬ C a)
    (h1 : C o1) (h2 : C o2) :
    ¬ JReach bl o1 a ∧ ∀ b t, HoonMap.get bl a = some b → b.fin = Termin.hop t → ¬ JReach bl t.there o2 :=
  ⟨fun r => ha (jreach_fwd I.fwd r h1), fun b t hb hf r =>
    ha (I.bwd _ (jreach_bwd I.bwd r h2) a b hb t (by rw [hf]; simp [finJumps]) rfl)⟩

theorem Isl.fr {C : Nat → Prop} {T : Nat → Prop} {g g' : Comp.Gen Map} (I : Isl C g.blocks g.bo) (F : Fr T g g')
    (hs : ∀ x, C x → SameAt x g.blocks g'.blocks) (hT : ∀ x, C x → ¬ T x) : Isl C g'.blocks g'.bo where
  lt x hx := Nat.lt_of_lt_of_le (I.lt x hx) F.bo
  fwd k b hk hb j hj := by
    cases e : HoonMap.get g.blocks k with
    | none => rw [(hs k hk).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b', hb', -, hf⟩ := (hs k hk).1 b0 e
      rw [hb] at hb'; cases hb'
      exact I.fwd k b0 hk e j (hf ▸ hj)
  bwd x hx := (I.bwd x hx).fr F (I.lt x hx) (hT x hx)

theorem Isl.put {C : Nat → Prop} {bl : Map Blob} {bo bo' p : Nat} {b : Blob} (I : Isl C bl bo) (hbo : bo ≤ bo')
    (hp : ¬ C p) (hj : ∀ j ∈ finJumps b.fin, ¬ C j.there) : Isl C (HoonMap.put bl p b) bo' where
  lt x hx := Nat.lt_of_lt_of_le (I.lt x hx) hbo
  fwd k c hk hc j hjm := by
    rw [HoonMap.get_put] at hc
    split at hc
    · rename_i e; exact absurd (e ▸ hk) hp
    · exact I.fwd k c hk hc j hjm
  bwd x hx := (I.bwd x hx).put fun j hjm e => absurd (e ▸ hx) (hj j hjm)

/-- **An island grows by a fresh label whose jumps go into it.** -/
theorem Isl.grow {C : Nat → Prop} {bl : Map Blob} {bo bo' p : Nat} {b : Blob} (I : Isl C bl bo) (hbo : bo ≤ bo')
    (hpl : p < bo') (hpn : JIn p (fun _ _ => False) bl) (hj : ∀ j ∈ finJumps b.fin, C j.there) :
    Isl (fun x => C x ∨ x = p) (HoonMap.put bl p b) bo' where
  lt x hx := hx.elim (fun h => Nat.lt_of_lt_of_le (I.lt x h) hbo) (fun e => e ▸ hpl)
  fwd k c hk hc j hjm := by
    rw [HoonMap.get_put] at hc
    split at hc
    · cases hc; exact Or.inl (hj j hjm)
    · rename_i ne; exact Or.inl (I.fwd k c (hk.resolve_right ne) hc j hjm)
  bwd x hx := fun k c hc j hjm e => by
    rw [HoonMap.get_put] at hc
    split at hc
    · rename_i hk; exact Or.inr hk
    · rcases hx with hx | rfl
      · exact Or.inl (I.bwd x hx k c hc j hjm e)
      · exact (hpn k c hc j hjm e).elim

/-! ## The steps, raw -/

theorem bind_some {α β : Type} {m : CM Map α} {f : α → CM Map β} {g g' : Comp.Gen Map} {y : β}
    (e : (m >>= f) g = some (y, g')) : ∃ a g1, m g = some (a, g1) ∧ f a g1 = some (y, g') := by
  rw [bind_apply] at e
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨a, g1, h1, h2⟩

/-- `+insert-hop`, unfolded. -/
theorem insertHop_eq {g g' : Comp.Gen Map} {a o1 o2 : Nat} {u : Unit} (hd : g.drop = false)
    (e : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) :
    ∃ b t, HoonMap.get g.blocks a = some b ∧ b.fin = Termin.hop t ∧ b.par = [] ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧
      g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
        { b with body := [], fin := Termin.hop ⟨[], o1⟩ } := by
  unfold insertHop at e
  simp only [hd, Bool.false_eq_true, if_false] at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i t hf
    split at e
    · cases e
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨b, t, hb, hf, Decidable.not_not.mp hp, rfl, hd.symm ▸ rfl, rfl⟩
  · cases e

theorem Isl.insertHop {C : Nat → Prop} {g g' : Comp.Gen Map} {a o1 o2 : Nat} {u : Unit} (I : Isl C g.blocks g.bo)
    (hd : g.drop = false) (e : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) (ha : ¬ C a) (h1 : ¬ C o1)
    (h2 : ¬ C o2) : Isl C g'.blocks g'.bo := by
  obtain ⟨b, t, hb, hf, hp, hbo, -, hbl⟩ := insertHop_eq hd e
  rw [hbl, hbo]
  refine (I.put (Nat.le_refl _) h2 fun j hj hc => ha ?_).put (Nat.le_refl _) ha ?_
  · exact I.bwd _ hc a b hb j hj rfl
  · intro j hj
    simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst hj; exact h1

theorem JIn.insertHop {x : Nat} {R : Nat → Jmp → Prop} {g g' : Comp.Gen Map} {a o1 o2 : Nat} {u : Unit}
    (h : JIn x R g.blocks) (hd : g.drop = false) (e : (insertHop a o1 o2 : CM Map Unit) g = some (u, g'))
    (hx : x ≠ o1) (hR : ∀ j, R a j → R o2 j) : JIn x R g'.blocks := by
  obtain ⟨b, t, hb, hf, hp, hbo, -, hbl⟩ := insertHop_eq hd e
  rw [hbl]
  refine (h.put (b := ⟨[], b.body, b.fin⟩) fun j hj ex => hR j (h a b hb j hj ex)).put fun j hj ex => ?_
  simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
  subst hj; exact absurd ex.symm hx

theorem SameAt.insertHop {x : Nat} {g g' : Comp.Gen Map} {a o1 o2 : Nat} {u : Unit} (hd : g.drop = false)
    (e : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) (ha : x ≠ a) (h2 : x ≠ o2) :
    SameAt x g.blocks g'.blocks := by
  obtain ⟨b, t, hb, hf, hp, hbo, -, hbl⟩ := insertHop_eq hd e
  rw [hbl]
  exact (SameAt.put h2).trans (SameAt.put ha)

theorem emir_eq {g g' : Comp.Gen Map} {o : Nat} {b : Blob} {u : Unit} (hd : g.drop = false)
    (e : (emir o b : CM Map Unit) g = some (u, g')) :
    g'.blocks = HoonMap.put g.blocks o b ∧ g'.bo = g.bo ∧ g'.drop = g.drop := by
  simp only [emir, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact ⟨rfl, rfl, hd.symm⟩

/-- `+oo`: `RG` and every frame. -/
theorem rg_oo {T : Nat → Prop} {g g' : Comp.Gen Map} {o : Nat} (h : RG g) (e : (oo : CM Map Nat) g = some (o, g')) :
    RG g' ∧ Fr T g g' ∧ o = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.blocks = g.blocks ∧ g'.drop = g.drop := by
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rg_of_fins h rfl (Nat.le_succ _) (fun k b hb => ⟨b, hb, rfl, rfl⟩),
    fr_of_fins h rfl (Nat.le_succ _) (fun k b hb => ⟨b, hb, rfl⟩) (fun k b hb => ⟨b, hb, rfl, rfl⟩), rfl, rfl, rfl, rfl⟩

/-- A quiet step: `RG`, every frame, every label kept. -/
theorem rg_qm {α : Type} {T : Nat → Prop} {m : CM Map α} (hm : QM m) {g g' : Comp.Gen Map} {x : α} (h : RG g)
    (e : m g = some (x, g')) : RG g' ∧ Fr T g g' ∧ g'.bo = g.bo ∧ ∀ y, SameAt y g.blocks g'.blocks := by
  have q := hm.q g x g' e
  obtain ⟨R, F⟩ := rg_quiet (T := T) h q
  refine ⟨R, F, q.2, fun y => ⟨fun b hb => ?_, fun hn => ?_⟩⟩
  · by_cases hy : y < g.bo
    · exact q.1.keep y b hy hb
    · exact absurd (h.lab y b hb) hy
  · cases e' : HoonMap.get g'.blocks y with
    | none => rfl
    | some b' =>
      rcases q.1.new y b' e' with ⟨b, hb, -⟩ | ⟨l, u, -⟩
      · rw [hn] at hb; cases hb
      · rw [q.2] at u; omega

/-- `+emit`: `RG`, the frame of its jumps, the new block at the old `bo`, the rest kept. -/
theorem rg_emitS {T : Nat → Prop} {g : Comp.Gen Map} {b : Blob} (h : RG g) (hj : ∀ j ∈ finJumps b.fin, JFit g j)
    (hT : ∀ j ∈ finJumps b.fin, T j.there) (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = []) :
    RG (g.emitted b) ∧ Fr T g (g.emitted b) ∧ (g.emitted b).blocks = HoonMap.put g.blocks g.bo b ∧
      (g.emitted b).bo = g.bo + 1 ∧ (g.emitted b).drop = g.drop := by
  obtain ⟨R, F⟩ := rg_emit h hj hT h2
  exact ⟨R, F, by simp [Gen.emitted, h.drop], rfl, rfl⟩

/-! ## `+fork-need` and `+fork-sure` -/

/-- The precondition of `+fork-need` at `o`, `o0`, `o1`: `o0` and `o1` reserved, with no block
and no jump into them, `o` a target for a jump with no argument. -/
structure FPre (o o0 o1 : Nat) (g : Comp.Gen Map) : Prop where
  l0 : 1 ≤ o0
  b0 : o0 < g.bo
  n0 : HoonMap.get g.blocks o0 = Option.none
  i0 : JIn o0 (fun _ _ => False) g.blocks
  l1 : 1 ≤ o1
  b1 : o1 < g.bo
  n1 : HoonMap.get g.blocks o1 = Option.none
  i1 : JIn o1 (fun _ _ => False) g.blocks
  ne : o0 ≠ o1
  jo : JFit g (jmp0 o)
  ne0 : o ≠ o0
  ne1 : o ≠ o1

/-- What `+fork-need` leaves at `o0`, `o1` and the join `barg`: the two hop to `barg`, which hops
to `o`; only `o0` and `o1` jump to `barg`, nothing to `o0`, `o1`, and if nothing jumped to `o`
before, only `barg` does. -/
structure FJ (o o0 o1 barg : Nat) (g g' : Comp.Gen Map) : Prop where
  lo : g.bo ≤ barg
  hi : barg < g'.bo
  b0 : ∃ args, EndAt g'.blocks o0 [] (Termin.hop ⟨args, barg⟩)
  b1 : ∃ args, EndAt g'.blocks o1 [] (Termin.hop ⟨args, barg⟩)
  bj : ∃ p, EndAt g'.blocks barg p (Termin.hop (jmp0 o))
  pj : JIn barg (fun k _ => k = o0 ∨ k = o1) g'.blocks
  p0 : JIn o0 (fun _ _ => False) g'.blocks
  p1 : JIn o1 (fun _ _ => False) g'.blocks
  po : JIn o (fun _ _ => False) g.blocks → JIn o (fun k _ => k = barg) g'.blocks

/-- `FJ` along a step that keeps the three blocks and whose frame keeps the jumps into them. -/
theorem FJ.step {o o0 o1 barg : Nat} {T : Nat → Prop} {g g1 g2 : Comp.Gen Map} (J : FJ o o0 o1 barg g g1)
    (F : Fr T g1 g2) (s0 : SameAt o0 g1.blocks g2.blocks) (s1 : SameAt o1 g1.blocks g2.blocks)
    (sj : SameAt barg g1.blocks g2.blocks) (l0 : o0 < g1.bo) (l1 : o1 < g1.bo) (lo : o < g1.bo)
    (tj : ¬ T barg) (t0 : ¬ T o0) (t1 : ¬ T o1) (to : JIn o (fun _ _ => False) g.blocks → ¬ T o) :
    FJ o o0 o1 barg g g2 where
  lo := J.lo
  hi := Nat.lt_of_lt_of_le J.hi F.bo
  b0 := by obtain ⟨a, h⟩ := J.b0; exact ⟨a, h.same s0⟩
  b1 := by obtain ⟨a, h⟩ := J.b1; exact ⟨a, h.same s1⟩
  bj := by obtain ⟨a, h⟩ := J.bj; exact ⟨a, h.same sj⟩
  pj := J.pj.fr F J.hi tj
  p0 := J.p0.fr F l0 t0
  p1 := J.p1.fr F l1 t1
  po := fun h => (J.po h).fr F lo (to h)

/-- **`+fork-need`** keeps `RG`: the join is the old `bo`, its jumps go to `o`, the new blocks at
`o0` and `o1` pass it as many arguments as it has parameters (`NCopy`). -/
theorem rg_forkNeed {ned : Need} {o o0 o1 : Nat} {g g' : Comp.Gen Map} {p : Need × Need} (h : RG g)
    (P : FPre o o0 o1 g) (e : (forkNeed ned o o0 o1 : CM Map (Need × Need)) g = some (p, g')) :
    RG g' ∧ Fr (fun t => t = o ∨ g.bo ≤ t) g g' ∧ FJ o o0 o1 g.bo g g' ∧ g'.bo = g.bo + 1 ∧
      g'.drop = g.drop ∧ ∀ x, x ≠ o0 → x ≠ o1 → x ≠ g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  have hd := h.drop
  have b1 := h.rk.1
  have ol : o < g.bo := P.jo.2.1
  have pb0 := P.b0
  have pb1 := P.b1
  have pne := P.ne
  unfold forkNeed at e
  obtain ⟨⟨n0, n1⟩, ga, ea, e⟩ := bind_some e
  obtain ⟨⟨k, rfl⟩, c0, c1, -⟩ := forkNeedGo_spec ned g ga n0 n1 ea
  dsimp only at e
  obtain ⟨barg, gb, eb, e⟩ := bind_some e
  obtain ⟨u0, gc, ec, e⟩ := bind_some e
  obtain ⟨u1, gd, ed, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at eb
  obtain ⟨rfl, rfl⟩ := eb
  have Ra : RG { g with re := g.re + k } := rg_of_fins h rfl (Nat.le_refl _) (fun k b hb => ⟨b, hb, rfl, rfl⟩)
  have Fa : Fr (fun t => t = o ∨ g.bo ≤ t) g { g with re := g.re + k } :=
    fr_of_fins h rfl (Nat.le_refl _) (fun k b hb => ⟨b, hb, rfl⟩) (fun k b hb => ⟨b, hb, rfl, rfl⟩)
  have hjB : ∀ j ∈ finJumps (Termin.hop (jmp0 o)), j = jmp0 o := fun j hj => by simpa [finJumps] using hj
  obtain ⟨Rb, Fb, bb, bob, db⟩ := rg_emitS (T := fun t => t = o ∨ g.bo ≤ t) (b := ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩)
    Ra (fun j hj => by rw [hjB j hj]; exact P.jo) (fun j hj => by rw [hjB j hj]; exact Or.inl rfl)
    (fun ht => by simp [Compiler.twoWay] at ht)
  generalize ({ g with re := g.re + k } : Comp.Gen Map).emitted ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ = gb
    at Rb Fb bb bob db ec
  have dgb : gb.drop = false := db.trans hd
  change gb.bo = g.bo + 1 at bob
  change gb.blocks = HoonMap.put g.blocks g.bo _ at bb
  have getb : ∀ x, HoonMap.get gb.blocks x =
      if x = g.bo then some ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ else HoonMap.get g.blocks x := fun x => by
    rw [bb, HoonMap.get_put]
  have hjB' : ∀ (n : Need), ∀ j ∈ finJumps (Termin.hop ⟨(flattenNeed n).map some, g.bo⟩),
      j = ⟨(flattenNeed n).map some, g.bo⟩ := fun n j hj => by simpa [finJumps] using hj
  have jbarg : ∀ (n : Need), NCopy ned n → JFit gb ⟨(flattenNeed n).map some, g.bo⟩ := fun n c =>
    ⟨b1, by rw [bob]; exact Nat.lt_succ_self _, fun b' hb' => by
      change HoonMap.get gb.blocks g.bo = _ at hb'
      rw [getb, if_pos rfl] at hb'; cases hb'
      simp [c.length], fun hn => by
      change HoonMap.get gb.blocks g.bo = _ at hn
      rw [getb, if_pos rfl] at hn; cases hn⟩
  -- emir o0
  have n0b : HoonMap.get gb.blocks o0 = Option.none := by rw [getb, if_neg (by omega)]; exact P.n0
  have i0b : JIn o0 (fun _ _ => False) gb.blocks := by
    rw [bb]; exact P.i0.put fun j hj ex => by rw [hjB j hj] at ex; exact P.ne0 ex
  obtain ⟨Rc, Fc⟩ := rg_emir (T := fun t => t = o ∨ g.bo ≤ t) Rb ec P.l0 (by rw [bob]; omega) n0b
    (fun k c hc j hj ex => i0b k c hc j hj ex) rfl
    (fun j hj => by rw [hjB' n0 j hj]; exact ⟨jbarg n0 c0, by show g.bo ≠ o0; omega, Or.inr (Nat.le_refl _)⟩)
    (fun ht => by simp [Compiler.twoWay] at ht)
  obtain ⟨cb, cbo, cd⟩ := emir_eq dgb ec
  -- emir o1
  have n1c : HoonMap.get gc.blocks o1 = Option.none := by
    rw [cb, HoonMap.get_put, if_neg (Ne.symm P.ne), getb, if_neg (by omega)]; exact P.n1
  have i1c : JIn o1 (fun _ _ => False) gc.blocks := by
    rw [cb, bb]
    exact (P.i1.put fun j hj ex => by rw [hjB j hj] at ex; exact P.ne1 ex).put fun j hj ex => by
      rw [hjB' n0 j hj] at ex; change g.bo = o1 at ex; omega
  obtain ⟨Rd, Fd⟩ := rg_emir (T := fun t => t = o ∨ g.bo ≤ t) Rc ed P.l1 (by rw [cbo, bob]; omega) n1c
    (fun k c hc j hj ex => i1c k c hc j hj ex) rfl
    (fun j hj => by
      rw [hjB' n1 j hj]
      exact ⟨(jbarg n1 c1).fr Fc, by show g.bo ≠ o1; omega, Or.inr (Nat.le_refl _)⟩)
    (fun ht => by simp [Compiler.twoWay] at ht)
  obtain ⟨db', dbo, dd⟩ := emir_eq (cd.trans dgb) ed
  -- the final map
  have getd : ∀ x, HoonMap.get gd.blocks x =
      if x = o1 then some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩
      else if x = o0 then some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩
      else if x = g.bo then some ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ else HoonMap.get g.blocks x :=
    fun x => by rw [db', HoonMap.get_put, cb, HoonMap.get_put, getb]
  have bod : gd.bo = g.bo + 1 := by rw [dbo, cbo, bob]
  refine ⟨Rd, (Fa.trans Fb).trans (Fc.trans Fd), ⟨Nat.le_refl _, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, bod,
    dd.trans (cd.trans db), ?_⟩
  · exact ⟨_, _, by rw [getd, if_neg P.ne, if_pos rfl], rfl, rfl⟩
  · exact ⟨_, _, by rw [getd, if_pos rfl], rfl, rfl⟩
  · exact ⟨_, _, by rw [getd, if_neg (by omega), if_neg (by omega), if_pos rfl], rfl, rfl⟩
  · rw [db', cb, bb]
    refine (((jin_fresh h (Nat.le_refl _) _).put fun j hj ex => ?_).put fun j hj ex => Or.inl rfl).put
      fun j hj ex => Or.inr rfl
    rw [hjB j hj] at ex; change o = g.bo at ex; omega
  · rw [db', cb]
    refine (i0b.put fun j hj ex => ?_).put fun j hj ex => ?_
    · rw [hjB' n0 j hj] at ex; change g.bo = o0 at ex; omega
    · rw [hjB' n1 j hj] at ex; change g.bo = o0 at ex; omega
  · rw [db']
    exact i1c.put fun j hj ex => by rw [hjB' n1 j hj] at ex; change g.bo = o1 at ex; omega
  · intro ho
    rw [db', cb, bb]
    refine (((ho.mono fun _ _ f => f.elim).put fun j hj ex => rfl).put fun j hj ex => ?_).put fun j hj ex => ?_
    · rw [hjB' n0 j hj] at ex; change g.bo = o at ex; omega
    · rw [hjB' n1 j hj] at ex; change g.bo = o at ex; omega
  · intro x h0 h1 hb
    rw [getd, if_neg h1, if_neg h0, if_neg hb]

/-- **`+fork-sure`**: `+fork-need` of the sure need. -/
theorem rg_forkSure {S : Type} [HoonSet S] {sur : Sure S} {o o0 o1 : Nat} {g g' : Comp.Gen Map} {p : Sure S × Sure S}
    (h : RG g) (P : FPre o o0 o1 g) (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) :
    RG g' ∧ Fr (fun t => t = o ∨ g.bo ≤ t) g g' ∧ FJ o o0 o1 g.bo g g' ∧ g'.bo = g.bo + 1 ∧
      g'.drop = g.drop ∧ ∀ x, x ≠ o0 → x ≠ o1 → x ≠ g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  unfold forkSure at e
  obtain ⟨⟨n0, n1⟩, g1, e1, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact rg_forkNeed h P e1

#check @rg_forkNeed
#check @rg_forkSure
#check @Isl.reach

end Raw
end SkaModel
end Formalization
