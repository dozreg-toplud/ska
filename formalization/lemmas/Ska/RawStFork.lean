import lemmas.Ska.RawStRun
import lemmas.Ska.CompForkNeed
import lemmas.Ska.CompNestCoerce
import lemmas.Ska.RawInvSix6Sect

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

/-! ## `+fork`: the loop over forks and bonds -/

/-- A step that keeps every label: `RG` and every frame. -/
theorem fr_of_same {T : Nat → Prop} {g g' : Comp.Gen Map} (h : RG g) (hd : g'.drop = g.drop) (hbo : g.bo ≤ g'.bo)
    (hs : ∀ y, SameAt y g.blocks g'.blocks) : RG g' ∧ Fr T g g' := by
  have hf : ∀ k b', HoonMap.get g'.blocks k = some b' → ∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin :=
    fun k b' hk => by
      cases e : HoonMap.get g.blocks k with
      | none => rw [(hs k).2 e] at hk; cases hk
      | some b =>
        obtain ⟨b'', h'', p, f⟩ := (hs k).1 b e
        rw [hk] at h''; cases h''
        exact ⟨b, rfl, p, f⟩
  exact ⟨rg_of_fins h hd hbo hf, fr_of_fins h hd hbo (fun k b hb => by
    obtain ⟨b', hb', p, -⟩ := (hs k).1 b hb; exact ⟨b', hb', p⟩) hf⟩

theorem JIn.same {x : Nat} {R : Nat → Jmp → Prop} {bl bl' : Map Blob} (h : JIn x R bl) (hs : ∀ y, SameAt y bl bl') :
    JIn x R bl' := fun k b hb j hj e => by
  cases e' : HoonMap.get bl k with
  | none => rw [(hs k).2 e'] at hb; cases hb
  | some b0 =>
    obtain ⟨b1, h1, -, f1⟩ := (hs k).1 b0 e'
    rw [hb] at h1; cases h1
    exact h k b0 e' j (f1 ▸ hj) e

theorem Isl.same {C : Nat → Prop} {bl bl' : Map Blob} {bo bo' : Nat} (I : Isl C bl bo) (hbo : bo ≤ bo')
    (hs : ∀ y, SameAt y bl bl') : Isl C bl' bo' where
  lt x hx := Nat.lt_of_lt_of_le (I.lt x hx) hbo
  fwd k b hk hb j hj := by
    cases e' : HoonMap.get bl k with
    | none => rw [(hs k).2 e'] at hb; cases hb
    | some b0 =>
      obtain ⟨b1, h1, -, f1⟩ := (hs k).1 b0 e'
      rw [hb] at h1; cases h1
      exact I.fwd k b0 hk e' j (f1 ▸ hj)
  bwd x hx := (I.bwd x hx).same hs

/-- **The island of a fork entry before its `%brz`**: `o0`, `o1`, the join and `o` (reserved). -/
theorem Isl.ofFJ {o o0 o1 barg : Nat} {g g' : Comp.Gen Map} (J : FJ o o0 o1 barg g g')
    (hn : HoonMap.get g'.blocks o = Option.none) (hi : JIn o (fun _ _ => False) g.blocks)
    (l0 : o0 < g'.bo) (l1 : o1 < g'.bo) (lo : o < g'.bo) :
    Isl (fun x => x = o0 ∨ x = o1 ∨ x = barg ∨ x = o) g'.blocks g'.bo where
  lt x hx := by rcases hx with rfl | rfl | rfl | rfl <;> first | assumption | exact J.hi
  fwd k b hk hb j hj := by
    rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨a, b', hb', -, hf⟩ := J.b0
      rw [hb] at hb'; cases hb'; rw [hf] at hj
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨a, b', hb', -, hf⟩ := J.b1
      rw [hb] at hb'; cases hb'; rw [hf] at hj
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨a, b', hb', -, hf⟩ := J.bj
      rw [hb] at hb'; cases hb'; rw [hf] at hj
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hn] at hb; cases hb
  bwd x hx := by
    rcases hx with rfl | rfl | rfl | rfl
    · exact J.p0.mono fun _ _ f => f.elim
    · exact J.p1.mono fun _ _ f => f.elim
    · exact J.pj.mono fun k _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)
    · exact (J.po hi).mono fun k _ h => Or.inr (Or.inr (Or.inl h))

variable {S : Type} [HoonSet S]

/-- The labels of a list of entries. -/
abbrev Labs (es : List (Nat × Lazy S)) : List Nat := es.map Prod.fst

/-- **The targets in `g` of the blocks at the labels of `es`** (what `+fork` may re-point to). -/
def TE (g : Comp.Gen Map) (es : List (Nat × Lazy S)) (t : Nat) : Prop := ∃ e ∈ Labs es, JEdge g.blocks t e

theorem TE.jin {g : Comp.Gen Map} {es : List (Nat × Lazy S)} {x : Nat} {R : Nat → Jmp → Prop} (h : TE g es x)
    (hi : JIn x R g.blocks) : ∃ e ∈ Labs es, ∃ j, R e j := by
  obtain ⟨e, he, b, hb, j, hj, ex⟩ := h
  exact ⟨e, he, j, hi e b hb j hj ex⟩

/-- **A frame into the targets of entries, inside a frame from `g`**: the targets that were old
at `g` are old targets of the same entries. -/
theorem Fr.te {es es' : List (Nat × Lazy S)} {g g1 g2 : Comp.Gen Map} {X Z : Nat → Prop}
    (F0 : Fr X g g1) (hX : ∀ t, TE g es t → X t) (hsub : ∀ e, e ∈ Labs es' → e ∈ Labs es)
    (hge : ∀ t, g.bo ≤ t → X t) (F : Fr Z g1 g2) (hZ : ∀ t, Z t → X t ∨ TE g1 es' t) : Fr X g1 g2 :=
  F.mono fun t ht => (hZ t ht).elim id fun ht => by
    by_cases hl : t < g.bo
    · obtain ⟨e, he, b, hb, j, hj, rfl⟩ := ht
      rcases F0.pred e b hb j hj hl with x | ⟨b0, hb0, hj0⟩
      · exact x
      · exact hX _ ⟨e, hsub e he, b0, hb0, j, hj0, rfl⟩
    · exact hge t (Nat.not_lt.mp hl)

theorem labs_entries (s : Sure S) (fk : List (ForkE S)) (bd : List (Nat × Lazy S)) (x : Nat) :
    x ∈ Labs (entries (mk s fk bd)) ↔ x ∈ Labs (bondEntries bd) ∨ x ∈ Labs (forkEntries fk) := by
  simp only [Labs, entries, List.map_append, List.mem_append]

theorem labs_forkCons (oy on : Nat) (y n : Lazy S) (rest : List (ForkE S)) (x : Nat) :
    x ∈ Labs (forkEntries (((oy, y), (on, n)) :: rest)) ↔
      x = oy ∨ x ∈ Labs (entries y) ∨ x = on ∨ x ∈ Labs (entries n) ∨ x ∈ Labs (forkEntries rest) := by
  simp only [Labs, forkEntries, List.map_append, List.map_cons, List.mem_append, List.mem_cons, or_assoc]

theorem labs_bondCons (ob : Nat) (lb : Lazy S) (rest : List (Nat × Lazy S)) (x : Nat) :
    x ∈ Labs (bondEntries ((ob, lb) :: rest)) ↔ x = ob ∨ x ∈ Labs (entries lb) ∨ x ∈ Labs (bondEntries rest) := by
  simp only [Labs, bondEntries, List.map_append, List.map_cons, List.mem_append, List.mem_cons, or_assoc]

/-- The post of `+fork`'s loop on `l` (target `o`, kids `o0`, `o1`) from `g` to `g'`. -/
structure LPost (l : Lazy S) (o o0 o1 : Nat) (g g' : Comp.Gen Map) (p : Lazy S × Lazy S) : Prop where
  rg : RG g'
  fr : Fr (fun t => t = o ∨ TE g (entries l) t) g g'
  fj : ∃ barg, FJ o o0 o1 barg g g'
  keep : Keep (fun x => x = o0 ∨ x = o1 ∨ x ∈ Labs (entries l)) g g'
  ent : ∀ e, e ∈ Labs (entries p.1) ∨ e ∈ Labs (entries p.2) → g.bo ≤ e ∧ e < g'.bo

/-- The post of `+fork`'s loop over a list of forks or bonds (entries `es`, results `es0`, `es1`). -/
structure EPost (es es0 es1 : List (Nat × Lazy S)) (g g' : Comp.Gen Map) : Prop where
  rg : RG g'
  fr : Fr (TE g es) g g'
  keep : Keep (fun x => x ∈ Labs es) g g'
  ent : ∀ e, e ∈ Labs es0 ∨ e ∈ Labs es1 → g.bo ≤ e ∧ e < g'.bo

theorem jfit0 {g : Comp.Gen Map} {x : Nat} (h1 : 1 ≤ x) (hl : x < g.bo)
    (hp : ∀ b, HoonMap.get g.blocks x = some b → b.par = []) : JFit g (jmp0 x) :=
  ⟨h1, hl, fun b hb => by rw [hp b hb]; rfl, fun _ => rfl⟩

theorem jmp_hop {t j : Jmp} (h : j ∈ finJumps (Termin.hop t)) : j = t := by
  simpa [finJumps] using h

theorem jmp_brz {r : Nat} {z o j : Jmp} (h : j ∈ finJumps (Termin.brz r z o)) : j = z ∨ j = o := by
  simpa [finJumps] using h

theorem EndAt.hasPar {bl : Map Blob} {x : Nat} {p : List Nat} {f : Termin} (h : EndAt bl x p f) :
    ∃ b, HoonMap.get bl x = some b ∧ b.par = p := by
  obtain ⟨b, hb, hp, -⟩ := h; exact ⟨b, hb, hp⟩

/-- The jumps into the reserved `o2` of a fork entry come from its join and pass nothing. -/
theorem jin_join {o o0 o1 barg : Nat} {g g' : Comp.Gen Map} (J : FJ o o0 o1 barg g g')
    (hi : JIn o (fun _ _ => False) g.blocks) : JIn o (fun k j => k = barg ∧ j.args = []) g'.blocks := by
  intro k b hb j hj ex
  have hk := J.po hi k b hb j hj ex
  subst hk
  obtain ⟨p, b', hb', -, hf⟩ := J.bj
  rw [hb] at hb'; cases hb'
  rw [hf] at hj
  rw [jmp_hop hj]
  exact ⟨rfl, rfl⟩

section Fork
variable (rc : Nat)

set_option maxRecDepth 4096 in
mutual
/-- **`+fork`'s loop keeps `RG`** (and `FJ` at its kids and join, the blocks off its entries, the
frame of the old targets of its entries; the entries it returns are new labels). -/
theorem rg_forkLoop : ∀ (l : Lazy S) (o o0 o1 : Nat) (g g' : Comp.Gen Map) (p : Lazy S × Lazy S), RG g →
    FPre o o0 o1 g → (∀ e, e ∈ Labs (entries l) → e < g.bo ∧ e ≠ o0 ∧ e ≠ o1) →
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (p, g') → LPost l o o0 o1 g g' p
  | mk sur fk bd, o, o0, o1, g, g', p, h, P, E, e => by
    have hd := h.drop
    have pb0 := P.b0
    have pb1 := P.b1
    have ol : o < g.bo := P.jo.2.1
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, gs, es, e⟩ := bind_some e
    obtain ⟨Rs, Fs, Js, bos, ds, gets⟩ := rg_forkSure h P es
    dsimp only at e
    obtain ⟨⟨f0, f1⟩, g2, e2, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨b0, b1⟩, g3, e3, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have EF : ∀ x, x ∈ Labs (forkEntries fk) → x ∈ Labs (entries (mk sur fk bd)) :=
      fun x hx => (labs_entries sur fk bd x).2 (Or.inr hx)
    have EB : ∀ x, x ∈ Labs (bondEntries bd) → x ∈ Labs (entries (mk sur fk bd)) :=
      fun x hx => (labs_entries sur fk bd x).2 (Or.inl hx)
    have F2P := rg_forkForks fk gs g2 _ Rs (fun x hx => by have := (E x (EF x hx)).1; omega) e2
    have bo2 := F2P.fr.bo
    have F3P := rg_forkBonds bd g2 g3 _ F2P.rg (fun x hx => by have := (E x (EB x hx)).1; omega) e3
    have bo3 := F3P.fr.bo
    have nE : ∀ x, x ∈ Labs (entries (mk sur fk bd)) → ¬ (g.bo ≤ x) := fun x hx => by have := (E x hx).1; omega
    -- the frame
    have Fs' : Fr (fun t => (t = o ∨ TE g (entries (mk sur fk bd)) t) ∨ g.bo ≤ t) g gs :=
      Fs.mono fun t ht => ht.elim (fun h => Or.inl (Or.inl h)) Or.inr
    have F2' := Fr.te Fs' (fun t ht => Or.inl (Or.inr ht)) EF (fun t ht => Or.inr ht) F2P.fr (fun t ht => Or.inr ht)
    have F3' := Fr.te (Fs'.trans F2') (fun t ht => Or.inl (Or.inr ht)) EB (fun t ht => Or.inr ht) F3P.fr
      (fun t ht => Or.inr ht)
    -- `FJ` along the forks and the bonds
    have stepJ : ∀ (es' : List (Nat × Lazy S)) (g1 g2 : Comp.Gen Map),
        (∀ x, x ∈ Labs es' → x ∈ Labs (entries (mk sur fk bd))) → FJ o o0 o1 g.bo g g1 → g.bo < g1.bo →
        Fr (TE g1 es') g1 g2 → Keep (fun x => x ∈ Labs es') g1 g2 → FJ o o0 o1 g.bo g g2 := by
      intro es' g1 g2 hs J hb F K
      refine J.step F (K o0 (by omega) fun hx => (E o0 (hs o0 hx)).2.1 rfl)
        (K o1 (by omega) fun hx => (E o1 (hs o1 hx)).2.2 rfl) (K g.bo hb fun hx => nE _ (hs _ hx) (Nat.le_refl _))
        (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
      · intro ht
        obtain ⟨e, he, j, hj⟩ := ht.jin J.pj
        rcases hj with rfl | rfl
        · exact (E _ (hs _ he)).2.1 rfl
        · exact (E _ (hs _ he)).2.2 rfl
      · intro ht; obtain ⟨e, he, j, f⟩ := ht.jin J.p0; exact f
      · intro ht; obtain ⟨e, he, j, f⟩ := ht.jin J.p1; exact f
      · intro hi ht
        obtain ⟨e, he, j, hj⟩ := ht.jin (J.po hi)
        exact nE e (hs e he) (by omega)
    have J2 := stepJ _ gs g2 EF Js (by omega) F2P.fr F2P.keep
    have J3 := stepJ _ g2 g3 EB J2 (by omega) F3P.fr F3P.keep
    refine ⟨F3P.rg, Fr.cut ((Fs'.trans F2').trans F3'), ⟨g.bo, J3⟩, fun x hx hA => ?_, fun x hx => ?_⟩
    · have h0 : x ≠ o0 := fun e => hA (Or.inl e)
      have h1 : x ≠ o1 := fun e => hA (Or.inr (Or.inl e))
      have hE : x ∉ Labs (entries (mk sur fk bd)) := fun e => hA (Or.inr (Or.inr e))
      exact (SameAt.of_eq (gets x h0 h1 (by omega))).trans
        ((F2P.keep x (by omega) fun h => hE (EF x h)).trans (F3P.keep x (by omega) fun h => hE (EB x h)))
    · dsimp only at hx
      rw [labs_entries, labs_entries] at hx
      rcases hx with (hx | hx) | (hx | hx)
      · have := F3P.ent x (Or.inl hx); omega
      · have := F2P.ent x (Or.inl hx); omega
      · have := F3P.ent x (Or.inr hx); omega
      · have := F2P.ent x (Or.inr hx); omega

/-- **`+fork`'s loop over the forks**: each entry gets a `%brz` on a proxy of `rc` to two kids
joining at a reserved label, and `+insert-hop` moves its end there. -/
theorem rg_forkForks : ∀ (fk : List (ForkE S)) (g g' : Comp.Gen Map) (p : List (ForkE S) × List (ForkE S)), RG g →
    (∀ e, e ∈ Labs (forkEntries fk) → e < g.bo) →
    (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some (p, g') →
    EPost (forkEntries fk) (forkEntries p.1) (forkEntries p.2) g g'
  | [], g, g', p, h, E, e => by
    rw [forkForks] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, Fr.refl _ _, fun x _ _ => SameAt.refl _ _, fun x hx => by simp [forkEntries, Labs] at hx⟩
  | ((oy, y), (on, n)) :: rest, g, g', p, h, E, e => by
    have hd := h.drop
    have hb1 := h.rk.1
    have EL := labs_forkCons oy on y n rest
    have Eoy : oy < g.bo := E oy ((EL oy).2 (Or.inl rfl))
    have Eon : on < g.bo := E on ((EL on).2 (Or.inr (Or.inr (Or.inl rfl))))
    have Ey : ∀ x, x ∈ Labs (entries y) → x < g.bo := fun x hx => E x ((EL x).2 (Or.inr (Or.inl hx)))
    have En : ∀ x, x ∈ Labs (entries n) → x < g.bo := fun x hx =>
      E x ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    have Er : ∀ x, x ∈ Labs (forkEntries rest) → x < g.bo := fun x hx =>
      E x ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
    let TI : Nat → Prop := fun t => TE g (forkEntries (((oy, y), (on, n)) :: rest)) t ∨ g.bo ≤ t
    have hTI : ∀ t, g.bo ≤ t → TI t := fun t ht => Or.inr ht
    rw [forkForks] at e
    -- six `+oo`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨R1, -, rfl, bo1, bl1, d1⟩ := rg_oo (T := TI) h e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨R2, -, rfl, bo2, bl2, d2⟩ := rg_oo (T := TI) R1 e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨R3, -, rfl, bo3, bl3, d3⟩ := rg_oo (T := TI) R2 e3
    obtain ⟨a4, g4, e4, e⟩ := bind_some e
    obtain ⟨R4, -, rfl, bo4, bl4, d4⟩ := rg_oo (T := TI) R3 e4
    obtain ⟨a5, g5, e5, e⟩ := bind_some e
    obtain ⟨R5, -, rfl, bo5, bl5, d5⟩ := rg_oo (T := TI) R4 e5
    obtain ⟨a6, g6, e6, e⟩ := bind_some e
    obtain ⟨R6, -, rfl, bo6, bl6, d6⟩ := rg_oo (T := TI) R5 e6
    -- two `+copy-tag`
    obtain ⟨u7, g7, e7, e⟩ := bind_some e
    obtain ⟨R7, -, bo7, S7⟩ := rg_qm (T := TI) (QM.copyTag' _ _) R6 e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨R8, -, bo8, S8⟩ := rg_qm (T := TI) (QM.copyTag' _ _) R7 e8
    have B6 : g6.blocks = g.blocks := by rw [bl6, bl5, bl4, bl3, bl2, bl1]
    have S08 : ∀ x, SameAt x g.blocks g8.blocks := fun x => by rw [← B6]; exact (S7 x).trans (S8 x)
    have d8 : g8.drop = g.drop := R8.drop.trans hd.symm
    have FA8 : Fr TI g g8 := (fr_of_same h d8 (by omega) S08).2
    have n8 : ∀ x, g.bo ≤ x → HoonMap.get g8.blocks x = Option.none := fun x hx => (S08 x).2 (h.none hx)
    have i8 : ∀ x (R : Nat → Jmp → Prop), g.bo ≤ x → JIn x R g8.blocks := fun x R hx => (jin_fresh h hx R).same S08
    -- the yes kid
    obtain ⟨⟨ly0, ly1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    have PY : FPre g4.bo g.bo g1.bo g8 :=
      ⟨by omega, by omega, n8 _ (by omega), i8 _ _ (by omega), by omega, by omega, n8 _ (by omega), i8 _ _ (by omega),
        by omega, jfit0 (by omega) (by omega) (fun b hb => by rw [n8 _ (by omega)] at hb; cases hb), by omega, by omega⟩
    have LY := rg_forkLoop y g4.bo g.bo g1.bo g8 g9 (ly0, ly1) R8 PY
      (fun x hx => by have := Ey x hx; omega) e9
    obtain ⟨bY, JY⟩ := LY.fj
    have bo9 := LY.fr.bo
    have lY := JY.lo
    have hY := JY.hi
    have FA9 : Fr TI g g9 := FA8.trans (Fr.te FA8 (fun t ht => Or.inl ht) (fun x hx => (EL x).2 (Or.inr (Or.inl hx)))
      hTI LY.fr (fun t ht => ht.elim (fun e => Or.inl (Or.inr (by omega))) Or.inr))
    have notY : ∀ x, g.bo ≤ x → x < g8.bo → x ≠ g.bo → x ≠ g1.bo → SameAt x g8.blocks g9.blocks := fun x h1 h2 h3 h4 =>
      LY.keep x h2 fun hA => hA.elim h3 fun hA => hA.elim h4 fun hA => by have := Ey x hA; omega
    have tY : ∀ x, g.bo ≤ x → x < g8.bo → x ≠ g4.bo → JIn x (fun _ _ => False) g9.blocks := fun x h1 h2 h3 =>
      (i8 x _ h1).fr LY.fr h2 fun ht => ht.elim h3 fun ht => by obtain ⟨e, -, j, f⟩ := ht.jin (i8 x _ h1); exact f
    -- the no kid
    obtain ⟨⟨ln0, ln1⟩, g10, e10, e⟩ := bind_some e
    dsimp only at e
    have n9 : ∀ x, g.bo ≤ x → x < g8.bo → x ≠ g.bo → x ≠ g1.bo → HoonMap.get g9.blocks x = Option.none :=
      fun x h1 h2 h3 h4 => (notY x h1 h2 h3 h4).2 (n8 x h1)
    have PN : FPre g5.bo g2.bo g3.bo g9 :=
      ⟨by omega, by omega, n9 _ (by omega) (by omega) (by omega) (by omega), tY _ (by omega) (by omega) (by omega),
        by omega, by omega, n9 _ (by omega) (by omega) (by omega) (by omega), tY _ (by omega) (by omega) (by omega),
        by omega, (jfit0 (g := g8) (by omega) (by omega) (fun b hb => by rw [n8 _ (by omega)] at hb; cases hb)).fr LY.fr,
        by omega, by omega⟩
    have LN := rg_forkLoop n g5.bo g2.bo g3.bo g9 g10 (ln0, ln1) LY.rg PN
      (fun x hx => by have := En x hx; omega) e10
    obtain ⟨bN, JN⟩ := LN.fj
    have bo10 := LN.fr.bo
    have lN := JN.lo
    have hN := JN.hi
    have FA10 : Fr TI g g10 := FA9.trans (Fr.te FA9 (fun t ht => Or.inl ht)
      (fun x hx => (EL x).2 (Or.inr (Or.inr (Or.inr (Or.inl hx))))) hTI LN.fr
      (fun t ht => ht.elim (fun e => Or.inl (Or.inr (by omega))) Or.inr))
    have notN : ∀ x, g.bo ≤ x → x < g9.bo → x ≠ g2.bo → x ≠ g3.bo → SameAt x g9.blocks g10.blocks :=
      fun x h1 h2 h3 h4 => LN.keep x h2 fun hA => hA.elim h3 fun hA => hA.elim h4 fun hA => by have := En x hA; omega
    -- the two proxies
    obtain ⟨py, g11, e11, e⟩ := bind_some e
    obtain ⟨R11, F11, bo11, S11⟩ := rg_qm (T := TI) (QM.proxy' _ _) LN.rg e11
    obtain ⟨pn, g12, e12, e⟩ := bind_some e
    obtain ⟨R12, F12, bo12, S12⟩ := rg_qm (T := TI) (QM.proxy' _ _) R11 e12
    have S1012 : ∀ x, SameAt x g10.blocks g12.blocks := fun x => (S11 x).trans (S12 x)
    -- the blocks of the kids at `g12`
    have ky0 : ∃ args, EndAt g12.blocks g.bo [] (Termin.hop ⟨args, bY⟩) := by
      obtain ⟨a, ha⟩ := JY.b0; exact ⟨a, (ha.same (notN _ (by omega) (by omega) (by omega) (by omega))).same (S1012 _)⟩
    have ky1 : ∃ args, EndAt g12.blocks g1.bo [] (Termin.hop ⟨args, bY⟩) := by
      obtain ⟨a, ha⟩ := JY.b1; exact ⟨a, (ha.same (notN _ (by omega) (by omega) (by omega) (by omega))).same (S1012 _)⟩
    have kn0 : ∃ args, EndAt g12.blocks g2.bo [] (Termin.hop ⟨args, bN⟩) := by
      obtain ⟨a, ha⟩ := JN.b0; exact ⟨a, ha.same (S1012 _)⟩
    have kn1 : ∃ args, EndAt g12.blocks g3.bo [] (Termin.hop ⟨args, bN⟩) := by
      obtain ⟨a, ha⟩ := JN.b1; exact ⟨a, ha.same (S1012 _)⟩
    have jk : ∀ x, (∃ args p f, EndAt g12.blocks x p f ∧ p = [] ∧ f = Termin.hop ⟨args, x⟩ ∨ False) → True := fun _ _ => trivial
    have jfk : ∀ x a t, EndAt g12.blocks x [] (Termin.hop ⟨a, t⟩) → JFit g12 (jmp0 x) := fun x a t ha => by
      obtain ⟨b, hb, hp, -⟩ := ha; exact jfit_of_get R12 hb (by rw [hp]; rfl)
    -- the two `%brz`
    obtain ⟨oi1y, g13, e13, e⟩ := bind_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e13
    obtain ⟨rfl, hg13⟩ := e13
    obtain ⟨R13, F13, bl13, bo13, d13⟩ := rg_emitS (T := TI) (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩) R12
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · obtain ⟨a, ha⟩ := ky0; exact jfk _ _ _ ha
        · obtain ⟨a, ha⟩ := ky1; exact jfk _ _ _ ha)
      (fun j hj => by rcases jmp_brz hj with rfl | rfl <;> exact hTI _ (by (try simp only [jmp0]); omega))
      (fun _ j hj => by rcases jmp_brz hj with rfl | rfl <;> rfl)
    rw [hg13] at R13 F13 bl13 bo13 d13
    obtain ⟨oi1n, g14, e14, e⟩ := bind_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e14
    obtain ⟨rfl, hg14⟩ := e14
    have S1213 : ∀ x, x ≠ g12.bo → SameAt x g12.blocks g13.blocks := fun x hx => by rw [bl13]; exact SameAt.put hx
    obtain ⟨R14, F14, bl14, bo14, d14⟩ := rg_emitS (T := TI) (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩) R13
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · obtain ⟨a, ha⟩ := kn0; exact (jfk _ _ _ ha).fr F13
        · obtain ⟨a, ha⟩ := kn1; exact (jfk _ _ _ ha).fr F13)
      (fun j hj => by rcases jmp_brz hj with rfl | rfl <;> exact hTI _ (by (try simp only [jmp0]); omega))
      (fun _ j hj => by rcases jmp_brz hj with rfl | rfl <;> rfl)
    rw [hg14] at R14 F14 bl14 bo14 d14
    have S1314 : ∀ x, x ≠ g13.bo → SameAt x g13.blocks g14.blocks := fun x hx => by rw [bl14]; exact SameAt.put hx
    have FA14 : Fr TI g g14 := ((FA10.trans F11).trans F12).trans (F13.trans F14)
    have dd14 : g14.drop = false := R14.drop
    -- the yes island
    have IY9 := Isl.ofFJ JY (n9 _ (by omega) (by omega) (by omega) (by omega)) (i8 _ _ (by omega))
      (by omega) (by omega) (by omega)
    have cY : ∀ x, (x = g.bo ∨ x = g1.bo ∨ x = bY ∨ x = g4.bo) → g.bo ≤ x ∧ x ≠ g2.bo ∧ x ≠ g3.bo ∧ x ≠ g5.bo := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
    have IY10 := IY9.fr LN.fr (fun x hx => notN x (cY x hx).1 (IY9.lt x hx) (cY x hx).2.1 (cY x hx).2.2.1)
      (fun x hx ht => ht.elim (cY x hx).2.2.2 fun ht => by
        obtain ⟨e, he, j, hj⟩ := ht.jin (IY9.bwd x hx)
        have := En e he; have := (cY e hj).1; omega)
    have IY13 := (IY10.same (bo' := g12.bo) (by omega) S1012).grow (bo' := g13.bo) (p := g12.bo)
      (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩)
      (by omega) (by omega) (jin_fresh R12 (Nat.le_refl _) _)
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rw [← bl13] at IY13
    have IY14 := IY13.put (bl := g13.blocks) (bo' := g14.bo) (p := g13.bo)
      (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩) (by omega)
      (fun hx => by have := IY13.lt _ hx; omega)
      (fun j hj hx => by
        rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at hx); rcases hx with (hx | hx | hx | hx) | hx <;> omega))
    rw [← bl14] at IY14
    -- the no island
    have IN10 := Isl.ofFJ JN ((notN _ (by omega) (by omega) (by omega) (by omega)).2
        (n9 _ (by omega) (by omega) (by omega) (by omega))) (tY _ (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
    have IN13 := (IN10.same (bo' := g12.bo) (by omega) S1012).put (bo' := g13.bo) (p := g12.bo)
      (b := ⟨[], [], Termin.brz py (jmp0 g.bo) (jmp0 g1.bo)⟩) (by omega)
      (fun hx => by rcases hx with hx | hx | hx | hx <;> omega)
      (fun j hj hx => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at hx); rcases hx with hx | hx | hx | hx <;> omega))
    rw [← bl13] at IN13
    have IN14 := IN13.grow (bo' := g14.bo) (p := g13.bo) (b := ⟨[], [], Termin.brz pn (jmp0 g2.bo) (jmp0 g3.bo)⟩)
      (by omega) (by omega) (jin_fresh R13 (Nat.le_refl _) _)
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rw [← bl14] at IN14
    -- the jumps into the reserved labels
    have JY14 : JIn g4.bo (fun k j => k = bY ∧ j.args = []) g14.blocks := by
      have J9 := jin_join JY (i8 _ _ (by omega))
      have J10 := J9.fr LN.fr (by omega) fun ht => ht.elim (by omega) fun ht => by
        obtain ⟨e, he, j, hj, -⟩ := ht.jin J9; have := En e he; omega
      have J12 := J10.same S1012
      rw [bl14, bl13]
      exact (J12.put fun j hj ex => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at ex); omega)).put
        fun j hj ex => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at ex); omega)
    have JN14 : JIn g5.bo (fun k j => k = bN ∧ j.args = []) g14.blocks := by
      have J10 := jin_join JN (tY _ (by omega) (by omega) (by omega))
      have J12 := J10.same S1012
      rw [bl14, bl13]
      exact (J12.put fun j hj ex => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at ex); omega)).put
        fun j hj ex => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at ex); omega)
    have nY14 : HoonMap.get g14.blocks g4.bo = Option.none :=
      (S1314 _ (by omega)).2 ((S1213 _ (by omega)).2 ((S1012 _).2
        ((notN _ (by omega) (by omega) (by omega) (by omega)).2 (n9 _ (by omega) (by omega) (by omega) (by omega)))))
    have nN14 : HoonMap.get g14.blocks g5.bo = Option.none :=
      (S1314 _ (by omega)).2 ((S1213 _ (by omega)).2 ((S1012 _).2
        ((notN _ (by omega) (by omega) (by omega) (by omega)).2 (n9 _ (by omega) (by omega) (by omega) (by omega)))))
    -- the old target of an entry is in `TI`
    have tOld : ∀ (gk : Comp.Gen Map) (a : Nat), Fr TI g gk → a ∈ Labs (forkEntries (((oy, y), (on, n)) :: rest)) →
        ∀ b t, HoonMap.get gk.blocks a = some b → b.fin = Termin.hop t → TI t.there := by
      intro gk a F ha b t hb hf
      by_cases hl : t.there < g.bo
      · rcases F.pred a b hb t (by rw [hf]; simp [finJumps]) hl with x | ⟨b0, hb0, hj0⟩
        · exact x
        · exact Or.inl ⟨a, ha, b0, hb0, t, hj0, rfl⟩
      · exact Or.inr (Nat.not_lt.mp hl)
    -- `+insert-hop` at the yes entry
    obtain ⟨u15, g15, e15, e⟩ := bind_some e
    have rY := IY14.reach (a := oy) (o1 := g12.bo) (o2 := g4.bo) (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (Or.inr rfl) (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    obtain ⟨R15, F15⟩ := rg_insertHop (T := TI) R14 e15 (by omega)
      ⟨_, by rw [bl14, HoonMap.get_put, if_neg (by omega), bl13, HoonMap.get_put, if_pos rfl], rfl⟩
      (by omega) (by omega) nY14 (fun k c j hc hj ex => (JY14 k c hc j hj ex).2) rY.1
      (fun b t hb hf => ⟨rY.2 b t hb hf, tOld g14 oy FA14 ((EL oy).2 (Or.inl rfl)) b t hb hf⟩) (hTI _ (by omega))
    have bo15 := F15.bo
    -- `+insert-hop` at the no entry
    obtain ⟨u16, g16, e16, e⟩ := bind_some e
    have IN15 := IN14.insertHop dd14 e15 (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
    have rN := IN15.reach (a := on) (o1 := g13.bo) (o2 := g5.bo) (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (Or.inr rfl) (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    have FA15 : Fr TI g g15 := FA14.trans F15
    obtain ⟨b14, hb14⟩ : ∃ b, HoonMap.get g14.blocks g13.bo = some b ∧ b.par = [] :=
      ⟨_, by rw [bl14, HoonMap.get_put, if_pos rfl], rfl⟩
    obtain ⟨R16, F16⟩ := rg_insertHop (T := TI) R15 e16 (by omega)
      (EndAt.hasPar (EndAt.same ⟨b14, hb14.1, hb14.2, rfl⟩ (SameAt.insertHop dd14 e15 (by omega) (by omega))))
      (by omega) (by omega) ((SameAt.insertHop dd14 e15 (by omega) (by omega)).2 nN14)
      (fun k c j hc hj ex => ((JN14.insertHop dd14 e15 (by omega) fun j h => absurd h.1 (by omega)) k c hc j hj ex).2)
      rN.1 (fun b t hb hf => ⟨rN.2 b t hb hf, tOld g15 on FA15 ((EL on).2 (Or.inr (Or.inr (Or.inl rfl)))) b t hb hf⟩)
      (hTI _ (by omega))
    have bo16 := F16.bo
    have FA16 : Fr TI g g16 := FA15.trans F16
    have dd15 : g15.drop = false := R15.drop
    -- the rest
    obtain ⟨⟨r0, r1⟩, g17, e17, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have ER := rg_forkForks rest g16 g17 (r0, r1) R16 (fun x hx => by have := Er x hx; omega) e17
    have bo17 := ER.fr.bo
    have FA17 : Fr TI g g17 := FA16.trans (Fr.te FA16 (fun t ht => Or.inl ht)
      (fun x hx => (EL x).2 (Or.inr (Or.inr (Or.inr (Or.inr hx))))) hTI ER.fr (fun t ht => Or.inr ht))
    refine ⟨ER.rg, Fr.cut FA17, fun x hx hA => ?_, fun x hx => ?_⟩
    · have nx := fun e => hA ((EL x).2 e)
      have n1 : x ≠ oy := fun e => nx (Or.inl e)
      have n2 : x ≠ on := fun e => nx (Or.inr (Or.inr (Or.inl e)))
      have n3 : x ∉ Labs (entries y) := fun e => nx (Or.inr (Or.inl e))
      have n4 : x ∉ Labs (entries n) := fun e => nx (Or.inr (Or.inr (Or.inr (Or.inl e))))
      have n5 : x ∉ Labs (forkEntries rest) := fun e => nx (Or.inr (Or.inr (Or.inr (Or.inr e))))
      exact (S08 x).trans <| (LY.keep x (by omega) fun hA => by rcases hA with h | h | h <;> first | omega | exact n3 h).trans <|
        (LN.keep x (by omega) fun hA => by rcases hA with h | h | h <;> first | omega | exact n4 h).trans <|
        (S1012 x).trans <| (S1213 x (by omega)).trans <| (S1314 x (by omega)).trans <|
        (SameAt.insertHop dd14 e15 n1 (by omega)).trans <| (SameAt.insertHop dd15 e16 n2 (by omega)).trans <|
        ER.keep x (by omega) n5
    · simp only [labs_forkCons] at hx
      rcases hx with (rfl | hx | rfl | hx | hx) | (rfl | hx | rfl | hx | hx)
      all_goals first
        | omega
        | (have := LY.ent x (Or.inl hx); omega)
        | (have := LY.ent x (Or.inr hx); omega)
        | (have := LN.ent x (Or.inl hx); omega)
        | (have := LN.ent x (Or.inr hx); omega)
        | (have := ER.ent x (Or.inl hx); omega)
        | (have := ER.ent x (Or.inr hx); omega)

/-- **`+fork`'s loop over the bonds**: the same with one kid pair per entry. -/
theorem rg_forkBonds : ∀ (bd : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (p : List (Nat × Lazy S) × List (Nat × Lazy S)),
    RG g → (∀ e, e ∈ Labs (bondEntries bd) → e < g.bo) →
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (p, g') →
    EPost (bondEntries bd) (bondEntries p.1) (bondEntries p.2) g g'
  | [], g, g', p, h, E, e => by
    rw [forkBonds] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, Fr.refl _ _, fun x _ _ => SameAt.refl _ _, fun x hx => by simp [bondEntries, Labs] at hx⟩
  | (ob, lb) :: rest, g, g', p, h, E, e => by
    have hd := h.drop
    have hb1 := h.rk.1
    have EL := labs_bondCons ob lb rest
    have Eob : ob < g.bo := E ob ((EL ob).2 (Or.inl rfl))
    have El : ∀ x, x ∈ Labs (entries lb) → x < g.bo := fun x hx => E x ((EL x).2 (Or.inr (Or.inl hx)))
    have Er : ∀ x, x ∈ Labs (bondEntries rest) → x < g.bo := fun x hx => E x ((EL x).2 (Or.inr (Or.inr hx)))
    let TI : Nat → Prop := fun t => TE g (bondEntries ((ob, lb) :: rest)) t ∨ g.bo ≤ t
    have hTI : ∀ t, g.bo ≤ t → TI t := fun t ht => Or.inr ht
    rw [forkBonds] at e
    -- three `+oo`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨R1, -, rfl, bo1, bl1, d1⟩ := rg_oo (T := TI) h e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨R2, -, rfl, bo2, bl2, d2⟩ := rg_oo (T := TI) R1 e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨R3, -, rfl, bo3, bl3, d3⟩ := rg_oo (T := TI) R2 e3
    -- `+copy-tag`
    obtain ⟨u4, g4, e4, e⟩ := bind_some e
    obtain ⟨R4, -, bo4, S4⟩ := rg_qm (T := TI) (QM.copyTag' _ _) R3 e4
    have B3 : g3.blocks = g.blocks := by rw [bl3, bl2, bl1]
    have S04 : ∀ x, SameAt x g.blocks g4.blocks := fun x => by rw [← B3]; exact S4 x
    have d4 : g4.drop = g.drop := R4.drop.trans hd.symm
    have FA4 : Fr TI g g4 := (fr_of_same h d4 (by omega) S04).2
    have n4 : ∀ x, g.bo ≤ x → HoonMap.get g4.blocks x = Option.none := fun x hx => (S04 x).2 (h.none hx)
    have i4 : ∀ x (R : Nat → Jmp → Prop), g.bo ≤ x → JIn x R g4.blocks := fun x R hx => (jin_fresh h hx R).same S04
    -- the kid
    obtain ⟨⟨l0, l1⟩, g5, e5, e⟩ := bind_some e
    dsimp only at e
    have PB : FPre g2.bo g.bo g1.bo g4 :=
      ⟨by omega, by omega, n4 _ (by omega), i4 _ _ (by omega), by omega, by omega, n4 _ (by omega), i4 _ _ (by omega),
        by omega, jfit0 (by omega) (by omega) (fun b hb => by rw [n4 _ (by omega)] at hb; cases hb), by omega, by omega⟩
    have LB := rg_forkLoop lb g2.bo g.bo g1.bo g4 g5 (l0, l1) R4 PB (fun x hx => by have := El x hx; omega) e5
    obtain ⟨bB, JB⟩ := LB.fj
    have bo5 := LB.fr.bo
    have lB := JB.lo
    have hB := JB.hi
    have FA5 : Fr TI g g5 := FA4.trans (Fr.te FA4 (fun t ht => Or.inl ht) (fun x hx => (EL x).2 (Or.inr (Or.inl hx)))
      hTI LB.fr (fun t ht => ht.elim (fun e => Or.inl (Or.inr (by omega))) Or.inr))
    have notB : ∀ x, g.bo ≤ x → x < g4.bo → x ≠ g.bo → x ≠ g1.bo → SameAt x g4.blocks g5.blocks := fun x h1 h2 h3 h4 =>
      LB.keep x h2 fun hA => hA.elim h3 fun hA => hA.elim h4 fun hA => by have := El x hA; omega
    -- the proxy
    obtain ⟨pb, g6, e6, e⟩ := bind_some e
    obtain ⟨R6, F6, bo6, S6⟩ := rg_qm (T := TI) (QM.proxy' _ _) LB.rg e6
    have kb0 : ∃ args, EndAt g6.blocks g.bo [] (Termin.hop ⟨args, bB⟩) := by
      obtain ⟨a, ha⟩ := JB.b0; exact ⟨a, ha.same (S6 _)⟩
    have kb1 : ∃ args, EndAt g6.blocks g1.bo [] (Termin.hop ⟨args, bB⟩) := by
      obtain ⟨a, ha⟩ := JB.b1; exact ⟨a, ha.same (S6 _)⟩
    have jfk : ∀ x a t, EndAt g6.blocks x [] (Termin.hop ⟨a, t⟩) → JFit g6 (jmp0 x) := fun x a t ha => by
      obtain ⟨b, hb, hp, -⟩ := ha; exact jfit_of_get R6 hb (by rw [hp]; rfl)
    -- the `%brz`
    obtain ⟨oi1, g7, e7, e⟩ := bind_some e
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e7
    obtain ⟨rfl, hg7⟩ := e7
    obtain ⟨R7, F7, bl7, bo7, d7⟩ := rg_emitS (T := TI) (b := ⟨[], [], Termin.brz pb (jmp0 g.bo) (jmp0 g1.bo)⟩) R6
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · obtain ⟨a, ha⟩ := kb0; exact jfk _ _ _ ha
        · obtain ⟨a, ha⟩ := kb1; exact jfk _ _ _ ha)
      (fun j hj => by rcases jmp_brz hj with rfl | rfl <;> exact hTI _ (by (try simp only [jmp0]); omega))
      (fun _ j hj => by rcases jmp_brz hj with rfl | rfl <;> rfl)
    rw [hg7] at R7 F7 bl7 bo7 d7
    have S67 : ∀ x, x ≠ g6.bo → SameAt x g6.blocks g7.blocks := fun x hx => by rw [bl7]; exact SameAt.put hx
    have FA7 : Fr TI g g7 := (FA5.trans F6).trans F7
    have dd7 : g7.drop = false := R7.drop
    -- the island
    have IB5 := Isl.ofFJ JB ((notB _ (by omega) (by omega) (by omega) (by omega)).2 (n4 _ (by omega)))
      (i4 _ _ (by omega)) (by omega) (by omega) (by omega)
    have IB7 := (IB5.same (bo' := g6.bo) (by omega) S6).grow (bo' := g7.bo) (p := g6.bo)
      (b := ⟨[], [], Termin.brz pb (jmp0 g.bo) (jmp0 g1.bo)⟩)
      (by omega) (by omega) (jin_fresh R6 (Nat.le_refl _) _)
      (fun j hj => by
        rcases jmp_brz hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
    rw [← bl7] at IB7
    have JB7 : JIn g2.bo (fun k j => k = bB ∧ j.args = []) g7.blocks := by
      have J6 := (jin_join JB (i4 _ _ (by omega))).same S6
      rw [bl7]
      exact J6.put fun j hj ex => by rcases jmp_brz hj with rfl | rfl <;> ((try simp only [jmp0] at ex); omega)
    have nB7 : HoonMap.get g7.blocks g2.bo = Option.none :=
      (S67 _ (by omega)).2 ((S6 _).2 ((notB _ (by omega) (by omega) (by omega) (by omega)).2 (n4 _ (by omega))))
    -- `+insert-hop` at the entry
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    have rB := IB7.reach (a := ob) (o1 := g6.bo) (o2 := g2.bo) (fun hx => by rcases hx with (hx | hx | hx | hx) | hx <;> omega)
      (Or.inr rfl) (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    have tOld : ∀ b t, HoonMap.get g7.blocks ob = some b → b.fin = Termin.hop t → TI t.there := by
      intro b t hb hf
      by_cases hl : t.there < g.bo
      · rcases FA7.pred ob b hb t (by rw [hf]; simp [finJumps]) hl with x | ⟨b0, hb0, hj0⟩
        · exact x
        · exact Or.inl ⟨ob, (EL ob).2 (Or.inl rfl), b0, hb0, t, hj0, rfl⟩
      · exact Or.inr (Nat.not_lt.mp hl)
    obtain ⟨R8, F8⟩ := rg_insertHop (T := TI) R7 e8 (by omega)
      ⟨_, by rw [bl7, HoonMap.get_put, if_pos rfl], rfl⟩
      (by omega) (by omega) nB7 (fun k c j hc hj ex => (JB7 k c hc j hj ex).2) rB.1
      (fun b t hb hf => ⟨rB.2 b t hb hf, tOld b t hb hf⟩) (hTI _ (by omega))
    have bo8 := F8.bo
    have FA8 : Fr TI g g8 := FA7.trans F8
    -- the rest
    obtain ⟨⟨r0, r1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have ER := rg_forkBonds rest g8 g9 (r0, r1) R8 (fun x hx => by have := Er x hx; omega) e9
    have bo9 := ER.fr.bo
    have FA9 : Fr TI g g9 := FA8.trans (Fr.te FA8 (fun t ht => Or.inl ht)
      (fun x hx => (EL x).2 (Or.inr (Or.inr hx))) hTI ER.fr (fun t ht => Or.inr ht))
    refine ⟨ER.rg, Fr.cut FA9, fun x hx hA => ?_, fun x hx => ?_⟩
    · have nx := fun e => hA ((EL x).2 e)
      have n1 : x ≠ ob := fun e => nx (Or.inl e)
      have n3 : x ∉ Labs (entries lb) := fun e => nx (Or.inr (Or.inl e))
      have n5 : x ∉ Labs (bondEntries rest) := fun e => nx (Or.inr (Or.inr e))
      exact (S04 x).trans <| (LB.keep x (by omega) fun hA => by rcases hA with h | h | h <;> first | omega | exact n3 h).trans <|
        (S6 x).trans <| (S67 x (by omega)).trans <| (SameAt.insertHop dd7 e8 n1 (by omega)).trans <|
        ER.keep x (by omega) n5
    · simp only [labs_bondCons] at hx
      rcases hx with (rfl | hx | hx) | (rfl | hx | hx)
      all_goals first
        | omega
        | (have := LB.ent x (Or.inl hx); omega)
        | (have := LB.ent x (Or.inr hx); omega)
        | (have := ER.ent x (Or.inl hx); omega)
        | (have := ER.ent x (Or.inr hx); omega)
end

end Fork


/-- **`+fork`** keeps `RG`: the two branch goals hop from the new `o0 = bo`, `o1 = bo + 1` (no
parameter), which hop to the join and are the only labels that do; the entries of the branch
needs are new labels; the frame is the goal's target and the old targets of its entries. -/
theorem rg_forkL (nex : NextL S) (rc : Nat) {g g' : Comp.Gen Map} {p : NextL S × NextL S} (h : RG g)
    (hj : JFit g nex.th) (hE : ∀ e, e ∈ Labs (entries nex.laz) → e < g.bo)
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (p, g')) :
    RG g' ∧ Fr (fun t => t = nex.th.there ∨ TE g (entries nex.laz) t) g g' ∧
      p.1.th = jmp0 g.bo ∧ p.2.th = jmp0 (g.bo + 1) ∧ nex.th.args = [] ∧
      (∃ gm : Comp.Gen Map, gm.bo = g.bo + 2 ∧ gm.blocks = g.blocks ∧ ∃ barg, FJ nex.th.there g.bo (g.bo + 1) barg gm g') ∧
      Keep (fun x => x ∈ Labs (entries nex.laz)) g g' ∧
      (∀ x, x ∈ Labs (entries p.1.laz) ∨ x ∈ Labs (entries p.2.laz) → g.bo + 2 ≤ x ∧ x < g'.bo) := by
  have hd := h.drop
  unfold forkL at e
  obtain ⟨a1, g1, e1, e⟩ := bind_some e
  obtain ⟨R1, F1, rfl, bo1, bl1, d1⟩ := rg_oo (T := fun t => t = nex.th.there ∨ TE g (entries nex.laz) t) h e1
  obtain ⟨a2, g2, e2, e⟩ := bind_some e
  obtain ⟨R2, F2, rfl, bo2, bl2, d2⟩ := rg_oo (T := fun t => t = nex.th.there ∨ TE g (entries nex.laz) t) R1 e2
  have B2 : g2.blocks = g.blocks := by rw [bl2, bl1]
  have ha : nex.th.args = [] := Classical.byContradiction fun hn => by
    simp only [ne_eq, hn, not_false_eq_true, if_true] at e; cases e
  simp only [ne_eq, ha, not_true_eq_false, if_false] at e
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hb1 := h.rk.1
  have jl := hj.2.1
  have n2 : ∀ x, g.bo ≤ x → HoonMap.get g2.blocks x = Option.none := fun x hx => by rw [B2]; exact h.none hx
  have i2 : ∀ x (R : Nat → Jmp → Prop), g.bo ≤ x → JIn x R g2.blocks := fun x R hx => by
    rw [B2]; exact jin_fresh h hx R
  have th0 : nex.th = jmp0 nex.th.there := by
    cases h' : nex.th with
    | mk args there => rw [h'] at ha; simp only at ha; subst ha; rfl
  have P : FPre nex.th.there g.bo g1.bo g2 :=
    ⟨by omega, by omega, n2 _ (by omega), i2 _ _ (by omega), by omega, by omega, n2 _ (by omega), i2 _ _ (by omega),
      by omega, by
        have := (hj.fr (F1.trans F2)); rw [th0] at this; exact this, by omega, by omega⟩
  have L := rg_forkLoop rc nex.laz nex.th.there g.bo g1.bo g2 g3 (l0, l1) R2 P
    (fun x hx => by have := hE x hx; omega) e3
  have FA2 : Fr (fun t => (t = nex.th.there ∨ TE g (entries nex.laz) t) ∨ g.bo ≤ t) g g2 :=
    (F1.trans F2).mono fun t ht => Or.inl ht
  have F3 := Fr.te FA2 (fun t ht => Or.inl (Or.inr ht)) (fun x hx => hx) (fun t ht => Or.inr ht)
      L.fr (fun t ht => ht.elim (fun e => Or.inl (Or.inl (Or.inl e))) Or.inr)
  obtain ⟨barg, J⟩ := L.fj
  rw [bo1] at J
  refine ⟨L.rg, Fr.cut (FA2.trans F3), rfl, by rw [bo1], ha, ⟨g2, by omega, B2, barg, J⟩, fun x hx hA => ?_,
    fun x hx => ?_⟩
  · rw [← B2]
    exact L.keep x (by omega) fun h' => by rcases h' with h' | h' | h' <;> first | omega | exact hA h'
  · have := L.ent x hx; omega

#check @rg_forkL


/-! ## `+sect`: the join's new parameters -/

/-- **`+sect`'s threading keeps `RG`** when only the two ends (two labels) jump to the join: the
join gets new parameters and the ends' hops as many new arguments (`k6s_fold`: the three lists
keep one length); no jump target changes, so the rank stays. -/
theorem rg_sectThread {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)} {g g' : Comp.Gen Map} {u : Unit}
    (h : RG g) (hne : o0end ≠ o1end)
    (hJ : ∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      JIn t0.there (fun k _ => k = o0end ∨ k = o1end) g.blocks)
    (e : (sectThread rid o0end o1end cB cW : CM Map Unit) g = some (u, g')) :
    RG g' ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ ∃ tgt b0 t0, HoonMap.get g.blocks o0end = some b0 ∧
      b0.fin = Termin.hop t0 ∧ t0.there = tgt ∧
      (∀ k, k ≠ tgt → k ≠ o0end → k ≠ o1end → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∧
      (∀ k b', HoonMap.get g'.blocks k = some b' → (∃ b, HoonMap.get g.blocks k = some b ∧ b'.fin = b.fin) ∨
        ((k = o0end ∨ k = o1end) ∧ ∀ j ∈ finJumps b'.fin, j.there = tgt)) := by
  have hd := h.drop
  obtain ⟨ρ, hρ⟩ := h.rk.2.1
  unfold sectThread at e
  obtain ⟨b0, hb0, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, hb1, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  rotate_left
  · cases e
  rename_i t0 t1 hf0 hf1
  split at e
  · cases e
  rename_i htt
  have htt' : t0.there = t1.there := Decidable.not_not.mp htt
  obtain ⟨bt, hbt, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨acc1, gf1, hf1', e⟩ := bind_some e
  obtain ⟨acc2, gf2, hf2', e⟩ := bind_some e
  obtain ⟨u4, gh1, hj1, e⟩ := bind_some e
  obtain ⟨u5, gh2, hj2, hj3⟩ := bind_some e
  have m0 : t0 ∈ finJumps b0.fin := by rw [hf0]; simp [finJumps]
  have m1 : t1 ∈ finJumps b1.fin := by rw [hf1]; simp [finJumps]
  have hl0 : t0.args.length = bt.par.length := h.ar o0end b0 t0 bt hb0 (by rw [getJmps_eq]; exact m0) hbt
  have hl1 : t1.args.length = bt.par.length :=
    h.ar o1end b1 t1 bt hb1 (by rw [getJmps_eq]; exact m1) (by rw [← htt']; exact hbt)
  have nt0 : t0.there ≠ o0end := fun e => by have := ((hρ o0end b0 hb0).2 t0 m0).2; rw [e] at this; omega
  have nt1 : t0.there ≠ o1end := fun e => by
    have := ((hρ o1end b1 hb1).2 t1 m1).2; rw [← htt', e] at this; omega
  obtain ⟨f1b, f1o, f1d, L1⟩ := k6s_fold _ _ _ _ _ hf1' ⟨hl0, hl1⟩
  obtain ⟨f2b, f2o, f2d, L2⟩ := k6s_fold _ _ _ _ _ hf2' L1
  obtain ⟨c, c', hc0, hcc, rfl⟩ := k6s_jab hj1
  simp only [Option.some.injEq] at hcc
  subst hcc
  rw [f2b, f1b, hbt] at hc0
  cases hc0
  obtain ⟨d0, d0', hd0, hdd0, rfl⟩ := k6s_jab hj2
  obtain ⟨d1, d1', hd1, hdd1, rfl⟩ := k6s_jab hj3
  obtain ⟨s0, hs0, rfl⟩ := k6s_lensHop hdd0
  obtain ⟨s1, hs1, rfl⟩ := k6s_lensHop hdd1
  simp only [HoonMap.get_put, if_neg (Ne.symm nt0), f2b, f1b, hb0, Option.some.injEq] at hd0
  subst hd0
  simp only [HoonMap.get_put, if_neg (Ne.symm nt1), if_neg (Ne.symm hne), f2b, f1b, hb1, Option.some.injEq] at hd1
  subst hd1
  rw [hf0] at hs0; cases hs0
  rw [hf1] at hs1; cases hs1
  -- the final map
  have gget : ∀ k, HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put gf2.blocks t0.there { bt with par := acc2.2.2.2 })
      o0end { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }) o1end
      { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }) k =
      if k = o1end then some { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }
      else if k = o0end then some { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }
      else if k = t0.there then some { bt with par := acc2.2.2.2 } else HoonMap.get g.blocks k := by
    intro k; simp only [HoonMap.get_put, f2b, f1b]
  -- every block of the end, against the start
  have shape : ∀ k b', HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put gf2.blocks t0.there
      { bt with par := acc2.2.2.2 }) o0end { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }) o1end
      { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }) k = some b' →
      ∃ b, HoonMap.get g.blocks k = some b ∧ (finJumps b'.fin).map (·.there) = (finJumps b.fin).map (·.there) ∧
        (b'.fin = b.fin ∨ ((k = o0end ∨ k = o1end) ∧ ∀ j ∈ finJumps b'.fin, j.there = t0.there)) ∧
        (k ≠ t0.there → b'.par = b.par) := by
    intro k b' hk
    rw [gget] at hk
    split at hk
    · rename_i e1; cases hk; subst e1
      refine ⟨b1, hb1, by rw [hf1]; simp [finJumps], Or.inr ⟨Or.inr rfl, fun j hj => ?_⟩, fun _ => rfl⟩
      rw [jmp_hop hj]; exact htt'.symm
    · split at hk
      · rename_i e1 e2; cases hk; subst e2
        refine ⟨b0, hb0, by rw [hf0]; simp [finJumps], Or.inr ⟨Or.inl rfl, fun j hj => ?_⟩, fun _ => rfl⟩
        rw [jmp_hop hj]
      · split at hk
        · rename_i e1 e2 e3; cases hk; subst e3
          exact ⟨bt, hbt, rfl, Or.inl rfl, fun h => absurd rfl h⟩
        · exact ⟨b', hk, rfl, Or.inl rfl, fun _ => rfl⟩
  have tmap : ∀ {b' b : Blob}, (finJumps b'.fin).map (·.there) = (finJumps b.fin).map (·.there) →
      ∀ j ∈ finJumps b'.fin, ∃ j0 ∈ finJumps b.fin, j0.there = j.there := fun hm j hj => by
    have : j.there ∈ (finJumps _).map (·.there) := List.mem_map_of_mem hj
    rw [hm] at this
    obtain ⟨j0, hj0, e0⟩ := List.mem_map.mp this
    exact ⟨j0, hj0, e0⟩
  refine ⟨⟨by simp only; rw [f2d, f1d]; exact hd, ⟨by simp only; rw [f2o, f1o]; exact h.rk.1, ⟨ρ, fun k b' hk => ?_⟩,
    fun k b' hk j hj => ?_⟩, fun k b' hk => ?_, fun o b j b2 hb hj hb2 => ?_, fun o b j hb ht hj => ?_⟩,
    by simp only; rw [f2o, f1o], by simp only; rw [f2d, f1d],
    t0.there, b0, t0, hb0, hf0, rfl, fun k h1 h2 h3 => by rw [gget, if_neg h3, if_neg h2, if_neg h1],
    fun k b' hk => ?_⟩
  · obtain ⟨b, hb, hm, -, -⟩ := shape k b' hk
    refine ⟨(hρ k b hb).1, fun j hj => ?_⟩
    obtain ⟨j0, hj0, e0⟩ := tmap hm j hj
    rw [← e0]; exact (hρ k b hb).2 j0 hj0
  · obtain ⟨b, hb, hm, -, -⟩ := shape k b' hk
    obtain ⟨j0, hj0, e0⟩ := tmap hm j hj
    simp only; rw [f2o, f1o, ← e0]; exact h.rk.2.2 k b hb j0 hj0
  · obtain ⟨b, hb, -, -, -⟩ := shape k b' hk
    simp only; rw [f2o, f1o]; exact h.lab k b hb
  · rw [getJmps_eq] at hj
    have tp : j.there = t0.there → b2.par = acc2.2.2.2 := fun et => by
      rw [gget, if_neg (by rw [et]; exact nt1), if_neg (by rw [et]; exact nt0), if_pos et] at hb2
      cases hb2; rfl
    obtain ⟨b2o, hb2o, -, -, hp2⟩ := shape _ b2 hb2
    rw [gget] at hb
    by_cases e1 : o = o1end
    · rw [if_pos e1] at hb; cases hb
      rw [jmp_hop hj] at tp ⊢
      rw [tp htt'.symm]; exact L2.2
    by_cases e2 : o = o0end
    · rw [if_neg e1, if_pos e2] at hb; cases hb
      rw [jmp_hop hj] at tp ⊢
      rw [tp rfl]; exact L2.1
    by_cases e3 : o = t0.there
    · rw [if_neg e1, if_neg e2, if_pos e3] at hb; cases hb
      have ne : j.there ≠ t0.there := fun et => by
        have := ((hρ _ bt hbt).2 j hj).2; rw [et] at this; omega
      rw [hp2 ne]
      exact h.ar _ bt j b2o hbt (by rw [getJmps_eq]; exact hj) hb2o
    · rw [if_neg e1, if_neg e2, if_neg e3] at hb
      have ne : j.there ≠ t0.there := fun et => by
        rcases hJ b0 t0 hb0 hf0 o b hb j hj et with h' | h'
        · exact e2 h'
        · exact e1 h'
      rw [hp2 ne]
      exact h.ar o b j b2o hb (by rw [getJmps_eq]; exact hj) hb2o
  · rw [getJmps_eq] at hj
    rw [gget] at hb
    by_cases e1 : o = o1end
    · rw [if_pos e1] at hb; cases hb; simp [Compiler.twoWay] at ht
    by_cases e2 : o = o0end
    · rw [if_neg e1, if_pos e2] at hb; cases hb; simp [Compiler.twoWay] at ht
    by_cases e3 : o = t0.there
    · rw [if_neg e1, if_neg e2, if_pos e3] at hb; cases hb
      exact h.two _ bt j hbt ht (by rw [getJmps_eq]; exact hj)
    · rw [if_neg e1, if_neg e2, if_neg e3] at hb
      exact h.two o b j hb ht (by rw [getJmps_eq]; exact hj)
  · obtain ⟨b, hb, -, hf, -⟩ := shape k b' hk
    exact hf.elim (fun e => Or.inl ⟨b, hb, e⟩) Or.inr

#check @rg_sectThread


/-- **`+sect` keeps `RG`, and a frame from an earlier state `gs`** below whose `bo` it changes no
block: the two halves' blocks at `bo`, `bo + 1` hop to the halves' goals (in `X`), the join and
the two ends are labels from `gs.bo` on, only the ends jump to the join. -/
theorem rg_sect {S : Type} [HoonSet S] {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : Map (Nat × List Nat)} {X : Nat → Prop} {gs g g' : Comp.Gen Map} {x : Lazy S × Nat × Nat}
    (h : RG g) (F : Fr X gs g) (hne : o0end ≠ o1end) (j0 : JFit g nex0.th) (j1 : JFit g nex1.th)
    (x0 : X nex0.th.there) (x1 : X nex1.th.there) (l0 : gs.bo ≤ o0end) (l1 : gs.bo ≤ o1end)
    (he0 : o0end < g.bo) (he1 : o1end < g.bo) (hgs : ∀ k b, HoonMap.get gs.blocks k = some b → k < gs.bo)
    (hJ : ∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      gs.bo ≤ t0.there ∧ t0.there ≠ nex0.th.there ∧ t0.there ≠ nex1.th.there ∧
      JIn t0.there (fun k _ => k = o0end ∨ k = o1end) g.blocks)
    (e : (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) g = some (x, g')) :
    RG g' ∧ Fr X gs g' ∧ g'.bo = g.bo + 2 ∧
      x = (mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [], g.bo, g.bo + 1) ∧
      nex0.th.args = [] ∧ nex1.th.args = [] ∧
      EndAt g'.blocks g.bo [] (Termin.hop nex0.th) ∧ EndAt g'.blocks (g.bo + 1) [] (Termin.hop nex1.th) := by
  have hd := h.drop
  cases rb with
  | nil => simp [sect] at e
  | cons rid rest =>
  simp only [sect] at e
  obtain ⟨o0b, ga, ha, e⟩ := bind_some e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, hga⟩ := ha
  obtain ⟨Ra, Fa, ba, boa, da⟩ := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.hop nex0.th⟩) h
    (fun j hj => by rw [jmp_hop hj]; exact j0) (fun _ _ => trivial) (fun ht => by simp [Compiler.twoWay] at ht)
  rw [hga] at Ra Fa ba boa da
  obtain ⟨o1b, gb, hb, e⟩ := bind_some e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, hgb⟩ := hb
  obtain ⟨Rb, Fb, bb, bob, db⟩ := rg_emitS (T := fun _ => True) (b := ⟨[], [], Termin.hop nex1.th⟩) Ra
    (fun j hj => by rw [jmp_hop hj]; exact j1.fr Fa) (fun _ _ => trivial) (fun ht => by simp [Compiler.twoWay] at ht)
  rw [hgb] at Rb Fb bb bob db
  obtain ⟨u1, gc, hc, e⟩ := bind_some e
  obtain ⟨Rc, -, boc, Sc⟩ := rg_qm (T := fun _ => True) (QM.setTag' _ _) Rb hc
  obtain ⟨u2, gd, hgd, e⟩ := bind_some e
  obtain ⟨Rd, -, bod, Sd⟩ := rg_qm (T := fun _ => True) (QM.setTag' _ _) Rc hgd
  obtain ⟨gq, gq', hq, e⟩ := bind_some e
  rw [get_apply, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  have dd : gd.drop = false := Rd.drop
  simp only [dd, Bool.false_eq_true, ↓reduceIte] at e
  obtain ⟨u3, ge, hthr, e⟩ := bind_some e
  have a0 : nex0.th.args = [] := Classical.byContradiction fun hn => by simp [hn] at e
  have a1 : nex1.th.args = [] := Classical.byContradiction fun hn => by simp [a0, hn] at e
  simp only [a0, a1, ne_eq, not_true_eq_false, ↓reduceIte, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  -- the map before the threading
  have Sbd : ∀ k, SameAt k gb.blocks gd.blocks := fun k => (Sc k).trans (Sd k)
  have hl0 := j0.2.1
  have hl1 := j1.2.1
  have gbget : ∀ k, HoonMap.get gb.blocks k = if k = ga.bo then some ⟨[], [], Termin.hop nex1.th⟩
      else if k = g.bo then some ⟨[], [], Termin.hop nex0.th⟩ else HoonMap.get g.blocks k := fun k => by
    rw [bb, HoonMap.get_put, ba, HoonMap.get_put]
  have bod' : gd.bo = g.bo + 2 := by rw [bod, boc, bob, boa]
  have Sgb : ∀ k, k ≠ g.bo → k ≠ g.bo + 1 → SameAt k g.blocks gb.blocks := fun k h1 h2 =>
    SameAt.of_eq (by rw [gbget, if_neg (by rw [boa]; exact h2), if_neg h1])
  have Sgd : ∀ k, k ≠ g.bo → k ≠ g.bo + 1 → SameAt k g.blocks gd.blocks := fun k h1 h2 => (Sgb k h1 h2).trans (Sbd k)
  have back : ∀ k b, k ≠ g.bo → k ≠ g.bo + 1 → HoonMap.get gd.blocks k = some b →
      ∃ b0, HoonMap.get g.blocks k = some b0 ∧ b.par = b0.par ∧ b.fin = b0.fin := fun k b h1 h2 hb => by
    cases e0 : HoonMap.get g.blocks k with
    | none => rw [(Sgd k h1 h2).2 e0] at hb; cases hb
    | some b0 =>
      obtain ⟨b', hb', p, f⟩ := (Sgd k h1 h2).1 b0 e0
      rw [hb] at hb'; cases hb'
      exact ⟨b0, rfl, p, f⟩
  have E0 : EndAt gd.blocks g.bo [] (Termin.hop nex0.th) :=
    EndAt.same ⟨_, by rw [gbget, if_neg (by rw [boa]; omega), if_pos rfl], rfl, rfl⟩ (Sbd _)
  have E1 : EndAt gd.blocks (g.bo + 1) [] (Termin.hop nex1.th) :=
    EndAt.same ⟨_, by rw [gbget, if_pos (by rw [boa])], rfl, rfl⟩ (Sbd _)
  -- the threading
  have hJd : ∀ b0 t0, HoonMap.get gd.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      JIn t0.there (fun k _ => k = o0end ∨ k = o1end) gd.blocks := by
    intro b0 t0 hb0 hf0
    obtain ⟨c0, hc0, -, fc⟩ := back o0end b0 (by omega) (by omega) hb0
    obtain ⟨-, n0, n1, J⟩ := hJ c0 t0 hc0 (fc ▸ hf0)
    refine JIn.same (bl := HoonMap.put (HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop nex0.th⟩) ga.bo
      ⟨[], [], Termin.hop nex1.th⟩) ?_ (fun k => by rw [← ba, ← bb]; exact Sbd k)
    exact (J.put fun j hj ex => absurd (by rw [jmp_hop hj] at ex; exact ex.symm) n0).put
      fun j hj ex => absurd (by rw [jmp_hop hj] at ex; exact ex.symm) n1
  obtain ⟨Re, boe, de, tgt, b0, t0, hb0, hf0, htg, eqe, jme⟩ := rg_sectThread Rd hne hJd hthr
  obtain ⟨c0, hc0, -, fc⟩ := back o0end b0 (by omega) (by omega) hb0
  obtain ⟨tl, -, -, -⟩ := hJ c0 t0 hc0 (fc ▸ hf0)
  have tlt : t0.there < g.bo := h.rk.2.2 o0end c0 hc0 t0 (by rw [← fc, hf0]; simp [finJumps])
  have eqo : ∀ k, (k = g.bo ∨ k = g.bo + 1) → HoonMap.get ge.blocks k = HoonMap.get gd.blocks k := fun k hk =>
    eqe k (by omega) (by omega) (by omega)
  have fbo := F.bo
  refine ⟨Re, ⟨by omega, by rw [de, dd, ← F.drop, hd], ?_, ?_, ?_⟩,
    by rw [boe, bod'], by rw [boa], a0, a1, by
      obtain ⟨b, hb, p, f⟩ := E0; exact ⟨b, by rw [eqo _ (Or.inl rfl)]; exact hb, p, f⟩, by
      obtain ⟨b, hb, p, f⟩ := E1; exact ⟨b, by rw [eqo _ (Or.inr rfl)]; exact hb, p, f⟩⟩
  · intro k b hb
    have kl := hgs k b hb
    obtain ⟨b1, hb1, p1⟩ := F.par k b hb
    obtain ⟨b2, hb2, p2, -⟩ := (Sgd k (by omega) (by omega)).1 b1 hb1
    exact ⟨b2, by rw [eqe k (by omega) (by omega) (by omega)]; exact hb2, p2.trans p1⟩
  · intro k b' h0 h1 hk
    rw [eqe k (by omega) (by omega) (by omega)] at h1
    obtain ⟨c, hc, pc, -⟩ := back k b' (by omega) (by omega) h1
    rw [pc]; exact F.put k c h0 hc hk
  · intro k b' hb' j hj hl
    rcases jme k b' hb' with ⟨b, hb, fe⟩ | ⟨-, hall⟩
    · by_cases k0 : k = g.bo
      · subst k0
        obtain ⟨c, hc, -, fc'⟩ := E0
        rw [hc] at hb; cases hb
        rw [fe, fc'] at hj; rw [jmp_hop hj]; exact Or.inl x0
      by_cases k1 : k = g.bo + 1
      · subst k1
        obtain ⟨c, hc, -, fc'⟩ := E1
        rw [hc] at hb; cases hb
        rw [fe, fc'] at hj; rw [jmp_hop hj]; exact Or.inl x1
      obtain ⟨c, hc, -, fc'⟩ := back k b k0 k1 hb
      rw [fe, fc'] at hj
      exact F.pred k c hc j hj hl
    · have := hall j hj; omega

#check @rg_sect

#check @rg_forkNeed
#check @rg_forkSure
#check @Isl.reach
#check @rg_forkLoop
#check @rg_forkForks
#check @rg_forkBonds

end Raw
end SkaModel
end Formalization
