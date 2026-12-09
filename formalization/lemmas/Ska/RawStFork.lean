import lemmas.Ska.RawStRun
import lemmas.Ska.ForkSpec
import lemmas.Ska.CompForkNeed
import lemmas.Ska.CompNestCoerce
import lemmas.Ska.RawInvSix6Sect

/-!
# `RawSt` along `+fork-need`, `+fork-sure` and `+fork` (track O7)

The run invariant `RG` and the frame `Fr` (`RawStRun.lean`, track O6) through the arms of `%6`
that fork a need:
* **`JIn x R bl`**: every jump into `x` meets `R` (the label of the block that holds it, the
  jump); `JIn.fr` (a frame keeps it at an old label outside `T`), `JIn.put`.
* **`rg_forkL`** (track M37): `+fork` keeps `RG`, from the exact spec of its loop
  (`forkLoop_specX`, `Ska/ForkSpec.lean`) and the spec's rank (`RkR`, `RkH`), not by a walk.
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

/-- What `SameAt` keeps: a block with its parameters and end. -/
def EndAt (bl : Map Blob) (x : Nat) (p : List Nat) (f : Termin) : Prop :=
  ∃ b, HoonMap.get bl x = some b ∧ b.par = p ∧ b.fin = f

theorem EndAt.same {bl bl' : Map Blob} {x : Nat} {p : List Nat} {f : Termin} (h : EndAt bl x p f) (s : SameAt x bl bl') :
    EndAt bl' x p f := by
  obtain ⟨b, hb, hp, hf⟩ := h
  obtain ⟨b', hb', p', f'⟩ := s.1 b hb
  exact ⟨b', hb', p'.trans hp, f'.trans hf⟩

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
  exact ⟨R, F, q.2, quiet_sameAt h q⟩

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

theorem JIn.same {x : Nat} {R : Nat → Jmp → Prop} {bl bl' : Map Blob} (h : JIn x R bl) (hs : ∀ y, SameAt y bl bl') :
    JIn x R bl' := fun k b hb j hj e => by
  cases e' : HoonMap.get bl k with
  | none => rw [(hs k).2 e'] at hb; cases hb
  | some b0 =>
    obtain ⟨b1, h1, -, f1⟩ := (hs k).1 b0 e'
    rw [hb] at h1; cases h1
    exact h k b0 e' j (f1 ▸ hj) e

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
at `g` are old targets of the same entries (an entry of `es'` is one of `es` or had no block at `g`). -/
theorem Fr.te {es es' : List (Nat × Lazy S)} {g g1 g2 : Comp.Gen Map} {X Z : Nat → Prop}
    (F0 : Fr X g g1) (hX : ∀ t, TE g es t → X t)
    (hsub : ∀ e, e ∈ Labs es' → e ∈ Labs es ∨ HoonMap.get g.blocks e = Option.none)
    (hge : ∀ t, g.bo ≤ t → X t) (F : Fr Z g1 g2) (hZ : ∀ t, Z t → X t ∨ TE g1 es' t) : Fr X g1 g2 :=
  F.mono fun t ht => (hZ t ht).elim id fun ht => by
    by_cases hl : t < g.bo
    · obtain ⟨e, he, b, hb, j, hj, rfl⟩ := ht
      rcases F0.pred e b hb j hj hl with x | ⟨b0, hb0, hj0⟩
      · exact x
      · rcases hsub e he with he' | hn
        · exact hX _ ⟨e, he', b0, hb0, j, hj0, rfl⟩
        · rw [hn] at hb0; cases hb0
    · exact hge t (Nat.not_lt.mp hl)

theorem labs_entries (s : Sure S) (fk : List (ForkE S)) (bd : List (Nat × Lazy S)) (x : Nat) :
    x ∈ Labs (entries (mk s fk bd)) ↔ x ∈ Labs (bondEntries bd) ∨ x ∈ Labs (forkEntries fk) := by
  simp only [Labs, entries, List.map_append, List.mem_append]

theorem labs_forkCons (oy on : Nat) (y n : Lazy S) (rest : List (ForkE S)) (x : Nat) :
    x ∈ Labs (forkEntries (((oy, y), (on, n)) :: rest)) ↔
      x = oy ∨ x ∈ Labs (entries y) ∨ x = on ∨ x ∈ Labs (entries n) ∨ x ∈ Labs (forkEntries rest) := by
  simp only [Labs, forkEntries, List.map_append, List.map_cons, List.mem_append, List.mem_cons, or_assoc]



theorem jmp_hop {t j : Jmp} (h : j ∈ finJumps (Termin.hop t)) : j = t := by
  simpa [finJumps] using h

/-- `M a + x < M b + y` lexicographically, for `x < M`. -/
theorem lex_lt {M a b x y : Nat} (h : a < b ∧ x < M ∨ a = b ∧ x < y) : M * a + x < M * b + y := by
  rcases h with ⟨h, hx⟩ | ⟨rfl, h⟩
  · have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
  · omega

/-- **`+fork`** keeps `RG` (track M37: from the exact spec of its loop, `forkLoop_specX`, with its rank): the two
branch goals hop from the new `o0 = bo`, `o1 = bo + 1` (no parameter), which hop to the join and are the only labels
that do; the entries of the branch needs are new labels; the frame is the goal's target and the old targets of its
entries. The rank: an old label's `M ρ0 + M - 1` (`ρ0` the rank of `g`), the root's join and kids just above the
target's, a label from `bo + 3` on its owner's `M ρ0` plus the spec's rank. -/
theorem rg_forkL (nex : NextL S) (rc : Nat) {g g' : Comp.Gen Map} {p : NextL S × NextL S} (h : RG g)
    (hj : JFit g nex.th) (hE : ∀ e, e ∈ Labs (entries nex.laz) → e < g.bo)
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (p, g')) :
    RG g' ∧ Fr (fun t => t = nex.th.there ∨ TE g (entries nex.laz) t) g g' ∧
      p.1.th = jmp0 g.bo ∧ p.2.th = jmp0 (g.bo + 1) ∧ nex.th.args = [] ∧
      (∃ gm : Comp.Gen Map, gm.bo = g.bo + 2 ∧ gm.blocks = g.blocks ∧ ∃ barg, FJ nex.th.there g.bo (g.bo + 1) barg gm g') ∧
      Keep (fun x => x ∈ Labs (entries nex.laz)) g g' ∧
      (∀ x, x ∈ Labs (entries p.1.laz) ∨ x ∈ Labs (entries p.2.laz) → g.bo + 2 ≤ x ∧ x < g'.bo) := by
  have hd := h.drop
  have htl : nex.th.there < g.bo := hj.2.1
  obtain ⟨hb1, ⟨ρ0, hρ0⟩, hjb⟩ := h.rk
  unfold forkL at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, ⟨-, bo1, -, d1⟩, S1⟩ := FkSp.oo_eq e1
  obtain ⟨o1, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, ⟨-, bo2, -, d2⟩, S2⟩ := FkSp.oo_eq e2
  have ha : nex.th.args = [] := Classical.byContradiction fun hn => by
    simp only [ne_eq, hn, not_false_eq_true, if_true] at e; cases e
  simp only [ne_eq, ha, not_true_eq_false, if_false] at e
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [bo1] at e3
  -- the exact spec of the loop, against `g2` with the `bo` of `g`, from `F = g.bo + 3` on (as `fs_forkL`)
  have B2 : g2.blocks = g.blocks := by rw [S2.bl, S1.bl]
  have n2 : ∀ u, g.bo ≤ u → HoonMap.get g2.blocks u = none := fun u hu => by rw [B2]; exact h.none hu
  obtain ⟨g0, q0, S0, s0⟩ : ∃ g0 : Comp.Gen Map, g0.bo = g.bo ∧ Comp.Same g0 g2 ∧ g0.re = g2.re :=
    ⟨{ g2 with bo := g.bo }, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨ρ1, h1a, h1b⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = u) ∧ ∀ u, g.bo ≤ u → ρ1 u = nex.th.there :=
    ⟨fun u => if u < g.bo then u else nex.th.there, fun u hu => if_pos hu, fun u hu => if_neg (by omega)⟩
  have X0 := FkX.init rc (fun a => a ∈ Labs (entries nex.laz)) nex.th.there (g0 := g0)
    (fun u b e => by rw [q0]; exact h.lab u b (by rw [← B2, S0.bl]; exact e)) fun u hu => h1a u (by omega)
  have X2 := (X0.same (g' := g2) (ρ' := ρ1) S0 (by omega) (by omega) fun _ _ => rfl).1
  obtain ⟨⟨⟨-, b3, -, d3⟩, ⟨cp0, cp1⟩, -, Lb3, -⟩, St⟩ := forkLoop_specX rc (fun a => a ∈ Labs (entries nex.laz))
    nex.th.there g0 nex.laz nex.th.there g.bo (g.bo + 1) g2 g3 l0 l1 e3
  obtain ⟨ρ, X, Y, -, ⟨-, Q⟩, N⟩ := St (by rw [d2, d1, hd]) ρ1 (g.bo + 3) g2.blocks X2 (FkY.init X2.lab (by omega))
    (fun e he => ⟨List.mem_map.2 ⟨e, he, rfl⟩, by have := hE _ (List.mem_map.2 ⟨e, he, rfl⟩); omega⟩)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (n2 _ (Nat.le_refl _)) (n2 _ (by omega))
    (by rw [h1b _ (Nat.le_refl _), h1a _ htl]) (by rw [h1b _ (by omega), h1a _ htl]) (Or.inr (by omega)) (by omega)
  obtain ⟨ψ, -, -, H, P⟩ := Q (fun _ => 0) fun a c v _ hc hf hv =>
    absurd (hjb a c (by rw [← B2]; exact hc) (jmp0 v) (by rw [hf]; simp [finJumps])) (by show ¬ v < g.bo; omega)
  -- an old label's block: its block in `g`, or re-pointed by an empty hop; the targets' parameters are kept
  have OP : ∀ t c, t < g.bo → HoonMap.get g3.blocks t = some c → ∃ c0, HoonMap.get g.blocks t = some c0 ∧
      c.par = c0.par := fun t c ht hc => by
    rcases Y.old t (by omega) with e' | ⟨b0, jt, v, e0, -, e2, -⟩
    · rw [e', B2] at hc; exact ⟨c, hc, rfl⟩
    · rw [e2] at hc; cases hc; rw [B2] at e0; exact ⟨b0, e0, rfl⟩
  have AO : ∀ k0 b0 j c, HoonMap.get g.blocks k0 = some b0 → j ∈ finJumps b0.fin →
      HoonMap.get g3.blocks j.there = some c → j.args.length = c.par.length := fun k0 b0 j c h0 hj hc => by
    obtain ⟨c0, e0, p0⟩ := OP _ c (hjb k0 b0 h0 j hj) hc
    rw [p0]; exact h.ar k0 b0 j c0 h0 (by rw [getJmps_eq]; exact hj) e0
  -- the rank: the key `K` (`ρ0` of the owner) and the place `T` in it
  obtain ⟨K, ka, kb, kc⟩ : ∃ K : Nat → Nat, (∀ u, u < g.bo → K u = ρ0 u) ∧
      (∀ u, g.bo ≤ u → u < g.bo + 3 → K u = ρ0 nex.th.there + 1) ∧ ∀ u, g.bo + 3 ≤ u → K u = ρ0 (ρ u) :=
    ⟨fun u => if u < g.bo then ρ0 u else if u < g.bo + 3 then ρ0 nex.th.there + 1 else ρ0 (ρ u),
      fun u hu => if_pos hu, fun u h1 h2 => (if_neg (by omega)).trans (if_pos h2),
      fun u hu => (if_neg (by omega)).trans (if_neg (by omega))⟩
  obtain ⟨T, ta, tb, tc, td⟩ : ∃ T : Nat → Nat, (∀ u, u < g.bo → T u = 4 * g3.bo + 1) ∧ T (g.bo + 2) = 0 ∧
      (∀ u, g.bo ≤ u → u < g.bo + 2 → T u = 1) ∧ ∀ u, g.bo + 3 ≤ u → T u = ψ u :=
    ⟨fun u => if u < g.bo then 4 * g3.bo + 1 else if u = g.bo + 2 then 0 else if u < g.bo + 2 then 1 else ψ u,
      fun u hu => if_pos hu, (if_neg (by omega)).trans (if_pos rfl),
      fun u h1 h2 => (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos h2)),
      fun u hu => (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))⟩
  -- every jump at the end, by the kind of its block
  have JF : ∀ k b, HoonMap.get g3.blocks k = some b → ∀ j ∈ finJumps b.fin,
      1 ≤ j.there ∧ j.there < g3.bo ∧
      (K j.there < K k ∧ T j.there < 4 * g3.bo + 2 ∨ K j.there = K k ∧ T j.there < T k) ∧
      (∀ c, HoonMap.get g3.blocks j.there = some c → j.args.length = c.par.length) ∧
      (j.there < g.bo → (j.there = nex.th.there ∨ TE g (entries nex.laz) j.there) ∨
        ∃ b0, HoonMap.get g.blocks k = some b0 ∧ j ∈ finJumps b0.fin) ∧
      (g.bo ≤ j.there → j.there < g.bo + 3 → j.there = g.bo + 2 ∧ (k = g.bo ∨ k = g.bo + 1)) ∧
      (JIn nex.th.there (fun _ _ => False) g.blocks → j.there = nex.th.there → k = g.bo + 2) := by
    intro k b hb j hj
    have hk3 := X.lab k b hb
    by_cases k0 : k < g.bo
    · rcases Y.old k (by omega) with e' | ⟨b0, jt, v, e0, -, e2, e3, e4, e5⟩
      · rw [e', B2] at hb
        have t := hjb k b hb j hj
        obtain ⟨r1, r2⟩ := hρ0 k b hb
        obtain ⟨r3, r4⟩ := r2 j hj
        exact ⟨r3, by omega, Or.inl ⟨by rw [ka _ t, ka _ k0]; exact r4, by rw [ta _ t]; omega⟩,
          fun c hc => AO k b j c hb hj hc, fun _ => Or.inr ⟨b, hb, hj⟩, fun h1 => absurd h1 (by omega),
          fun hI ht => absurd (hI k b hb j hj ht) id⟩
      · rw [e2] at hb; cases hb
        simp only [finJumps, List.mem_singleton] at hj; subst hj
        rw [B2] at e0
        obtain ⟨s1, c', s2, s3⟩ := H k _ v (by omega) e2 rfl e3
        exact ⟨by show 1 ≤ v; omega, e4, Or.inr ⟨by show K v = K k; rw [kc _ e3, ka _ k0, e5], by
          show T v < T k; rw [td _ e3, ta _ k0]; omega⟩, fun c (hc : HoonMap.get g3.blocks v = some c) => by rw [s2] at hc; cases hc; simp [jmp0, s3],
          fun h1 => absurd h1 (by show ¬ v < g.bo; omega), fun _ h2 => absurd h2 (by show ¬ v < g.bo + 3; omega),
          fun _ h1 => absurd h1 (by show v ≠ nex.th.there; omega)⟩
    by_cases k3 : k < g.bo + 3
    · have : k = g.bo ∨ k = g.bo + 1 ∨ k = g.bo + 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [N.kid0] at hb; cases hb
        simp only [finJumps, List.mem_singleton] at hj; subst hj
        exact ⟨by show 1 ≤ g2.bo; omega, by show g2.bo < g3.bo; omega,
          Or.inr ⟨by show K g2.bo = K g.bo; rw [kb g2.bo (by omega) (by omega), kb g.bo (by omega) (by omega)], by
            show T g2.bo < T g.bo; rw [show g2.bo = g.bo + 2 by omega, tb, tc _ (Nat.le_refl _) (by omega)]; omega⟩,
          fun c hc => by
            rw [N.join] at hc; cases hc; simp only [List.length_map]; exact (LCopy.ned cp0).length,
          fun h1 => absurd h1 (by show ¬ g2.bo < g.bo; omega), fun _ _ => ⟨by show g2.bo = g.bo + 2; omega, Or.inl rfl⟩,
          fun _ h1 => absurd h1 (by show g2.bo ≠ nex.th.there; omega)⟩
      · rw [N.kid1] at hb; cases hb
        simp only [finJumps, List.mem_singleton] at hj; subst hj
        exact ⟨by show 1 ≤ g2.bo; omega, by show g2.bo < g3.bo; omega,
          Or.inr ⟨by
            show K g2.bo = K (g.bo + 1); rw [kb g2.bo (by omega) (by omega), kb (g.bo + 1) (by omega) (by omega)], by
            show T g2.bo < T (g.bo + 1); rw [show g2.bo = g.bo + 2 by omega, tb, tc _ (by omega) (by omega)]; omega⟩,
          fun c hc => by
            rw [N.join] at hc; cases hc; simp only [List.length_map]; exact (LCopy.ned cp1).length,
          fun h1 => absurd h1 (by show ¬ g2.bo < g.bo; omega), fun _ _ => ⟨by show g2.bo = g.bo + 2; omega, Or.inr rfl⟩,
          fun _ h1 => absurd h1 (by show g2.bo ≠ nex.th.there; omega)⟩
      · rw [show g.bo + 2 = g2.bo by omega, N.join] at hb; cases hb
        simp only [finJumps, List.mem_singleton] at hj; subst hj
        exact ⟨hj.1, by show nex.th.there < g3.bo; omega,
          Or.inl ⟨by show K nex.th.there < K (g.bo + 2); rw [ka _ htl, kb (g.bo + 2) (by omega) (by omega)]; omega,
            by show T nex.th.there < _; rw [ta _ htl]; omega⟩,
          fun c hc => by
            obtain ⟨c0, e0, p0⟩ := OP _ c htl hc
            have := hj.2.2.1 c0 e0
            rw [ha] at this; rw [p0]; exact this,
          fun _ => Or.inl (Or.inl rfl), fun h1 => absurd h1 (by show ¬ g.bo ≤ nex.th.there; omega),
          fun _ _ => by omega⟩
    · obtain ⟨b', hb', R⟩ := P k (by omega) hk3
      rw [hb] at hb'; cases hb'
      have ow := Y.own k (by omega) hk3
      have oE := Y.ownE k (by omega) hk3
      rcases (Y.new k b (by omega) hb).jumps hj with ⟨f1, f2, f3⟩ | ⟨c, hc, hcf⟩
      · rcases R j hj with ⟨-, r1, c, r2, r3⟩ | ⟨c, hc, hcf⟩
        · exact ⟨by omega, f2, Or.inr ⟨by rw [kc _ f1, kc _ (by omega), f3], by
            rw [td _ f1, td _ (by omega)]; exact r1⟩, fun c' hc' => by rw [r2] at hc'; cases hc'; exact r3,
            fun h1 => absurd h1 (by omega), fun _ h2 => absurd h2 (by omega), fun _ h1 => absurd h1 (by omega)⟩
        · rw [B2] at hc
          exact absurd (hjb _ c hc j (by rw [hcf]; simp [finJumps])) (by omega)
      · rw [B2] at hc
        have hjf : j ∈ finJumps c.fin := by rw [hcf]; simp [finJumps]
        have t := hjb _ c hc j hjf
        obtain ⟨-, r2⟩ := hρ0 _ c hc
        obtain ⟨r3, r4⟩ := r2 j hjf
        exact ⟨r3, by omega, Or.inl ⟨by rw [ka _ t, kc _ (by omega)]; exact r4, by rw [ta _ t]; omega⟩,
          fun c' hc' => AO _ c j c' hc hjf hc', fun _ => Or.inl (Or.inr ⟨ρ k, oE, c, hc, j, hjf, rfl⟩),
          fun h1 => absurd h1 (by omega), fun hI ht => absurd (hI _ c hc j hjf ht) id⟩
  -- the frame, the join, the kept blocks
  have FR : Fr (fun t => t = nex.th.there ∨ TE g (entries nex.laz) t) g g3 := by
    refine ⟨by omega, by rw [d3, d2, d1], fun k b hb => ?_, fun k b' h0 h3 hk => ?_,
      fun k b' hb' j hj hl => (JF k b' hb' j hj).2.2.2.2.1 hl⟩
    · rcases Y.old k (by have := h.lab k b hb; omega) with e' | ⟨b0, jt, v, e0, -, e2, -⟩
      · exact ⟨b, by rw [e', B2]; exact hb, rfl⟩
      · rw [B2, hb] at e0; cases e0; exact ⟨_, e2, rfl⟩
    · rcases Y.old k (by omega) with e' | ⟨b0, jt, v, e0, -, e2, -⟩
      · rw [e', B2, h0] at h3; cases h3
      · rw [B2, h0] at e0; cases e0
  have K1 : ∀ k b, HoonMap.get g3.blocks k = some b → 1 ≤ k := fun k b hb => by
    by_cases k0 : k < g.bo
    · obtain ⟨c0, e0, -⟩ := OP k b k0 hb; exact (hρ0 k c0 e0).1
    · omega
  have TW : Compiler.TwoNA g3.blocks := fun o b j hb ht hj => by
    rw [getJmps_eq] at hj
    by_cases k0 : o < g.bo
    · rcases Y.old o (by omega) with e' | ⟨b0, jt, v, -, -, e2, -⟩
      · rw [e', B2] at hb; exact h.two o b j hb ht (by rw [getJmps_eq]; exact hj)
      · rw [e2] at hb; cases hb; simp [Compiler.twoWay] at ht
    by_cases k3 : o < g.bo + 3
    · have : o = g.bo ∨ o = g.bo + 1 ∨ o = g2.bo := by omega
      rcases this with rfl | rfl | rfl
      · rw [N.kid0] at hb; cases hb; simp [Compiler.twoWay] at ht
      · rw [N.kid1] at hb; cases hb; simp [Compiler.twoWay] at ht
      · rw [N.join] at hb; cases hb; simp [Compiler.twoWay] at ht
    · rcases Y.new o b (by omega) hb with ⟨_, _, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ |
        ⟨_, rfl, -⟩ | ⟨c, _, rfl, -, h2⟩
      · simp [Compiler.twoWay] at ht
      · simp [Compiler.twoWay] at ht
      · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> rfl
      · simp [Compiler.twoWay] at ht
      · simp [h2, Compiler.twoWay] at ht
  refine ⟨⟨by rw [d3, d2, d1, hd], ⟨by omega, ⟨fun u => (4 * g3.bo + 2) * K u + T u, fun k b hb => ⟨K1 k b hb,
    fun j hj => ⟨(JF k b hb j hj).1, lex_lt (JF k b hb j hj).2.2.1⟩⟩⟩, fun k b hb j hj => (JF k b hb j hj).2.1⟩,
    X.lab, fun o b j b2 hb hj hb2 => (JF o b hb j (by rw [← getJmps_eq]; exact hj)).2.2.2.1 b2 hb2, TW⟩,
    FR, rfl, by rw [bo1], ha, ⟨g2, by omega, B2, g2.bo, ⟨Nat.le_refl _, by omega, ⟨_, _, N.kid0, rfl, rfl⟩,
      ⟨_, _, N.kid1, rfl, rfl⟩, ⟨_, _, N.join, rfl, rfl⟩,
      fun k b hb j hj ht => ((JF k b hb j hj).2.2.2.2.2.1 (by omega) (by omega)).2,
      fun k b hb j hj ht => by have := ((JF k b hb j hj).2.2.2.2.2.1 (by omega) (by omega)).1; omega,
      fun k b hb j hj ht => by have := ((JF k b hb j hj).2.2.2.2.2.1 (by omega) (by omega)).1; omega,
      fun hI k b hb j hj ht => by
        have := (JF k b hb j hj).2.2.2.2.2.2 (by rw [← B2]; exact hI) ht; show k = g2.bo; omega⟩⟩,
    fun x hx hA => ?_, fun x hx => ?_⟩
  · rcases X.old x (by omega) with e' | ⟨hE', -⟩
    · exact SameAt.of_eq (by rw [e', ← S0.bl, B2])
    · exact absurd hE' hA
  · have L : x ∈ Compiler.llabs l0 ++ Compiler.llabs l1 := by
      rcases hx with hx | hx
      · exact List.mem_append_left _ ((llabs_perm l0).mem_iff.mpr hx)
      · exact List.mem_append_right _ ((llabs_perm l1).mem_iff.mpr hx)
    have := Lb3.2 x L; omega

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
block (the last clause): the two halves' blocks at `bo`, `bo + 1` hop to the halves' goals (in `X`), the join and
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
      EndAt g'.blocks g.bo [] (Termin.hop nex0.th) ∧ EndAt g'.blocks (g.bo + 1) [] (Termin.hop nex1.th) ∧
      (∀ y, y < gs.bo → SameAt y g.blocks g'.blocks) ∧
      ∀ y, y < g.bo → y ≠ o0end → y ≠ o1end →
        (∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 → y ≠ t0.there) →
        SameAt y g.blocks g'.blocks := by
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
      obtain ⟨b, hb, p, f⟩ := E1; exact ⟨b, by rw [eqo _ (Or.inr rfl)]; exact hb, p, f⟩,
    fun y hy => (Sgd y (by omega) (by omega)).trans (SameAt.of_eq (eqe y (by omega) (by omega) (by omega))),
    fun y hy y0 y1 yt => (Sgd y (by omega) (by omega)).trans
      (SameAt.of_eq (eqe y (by rw [← htg]; exact yt c0 t0 hc0 (fc ▸ hf0)) y0 y1))⟩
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

end Raw
end SkaModel
end Formalization
