import lemmas.RunS.RunLook

/-! # Totality of `+run`, the frame and the base arms (track TOT, 2026-12-17)

The laws of track RN1 are conditional: "if the model returns `some`, then ...".  This file starts the other half,
that the model returns.  A model is a function into `Option`, where `none` stands for a crash of the Hoon (a failed
`?>` or `?<`, `!!`, `got` on a missing key), so "returns" is "the result is `some`".

* `Ret m s Q`: the step `m` returns from the state `s` with a result and a state that meet `Q`.  `Ret.bind` chains
  two steps, `Ret.mono` weakens the postcondition, `Ret.of_law` joins a totality fact with a conditional law.
* `Keeps g g'`: what every arm of `+run` does to the state as far as later crash sites can see it.  The flag
  `drop` is the same, a block that is there stays there, a tag that is there stays there.  It is a preorder.
  `RetK m g` is `Ret` with `Keeps g` as the postcondition.
* `Blk g o`: `+add-ops` at `o` returns (the state drops code, or `o` is a block).  `Tag g o`: `+proxy` in the lazy
  block `o` returns (the state drops code, or `o` has a tag).  Both are kept by `Keeps`.
* The base arms return: `re`, `emit`, `addOps`, `proxy`, `crashNeed`, `medeLoop` (under `Blk`), `lookPath` (always:
  the loop of `+sure-require-look` descends on the axis, and a `%lax` need on the way becomes a `%this`),
  `sureRequireLook` (when no looked-at axis is 0: the Hoon asserts `?<` at line 7378), `medeGate`, `walkLazy`,
  `medeL`.

The clause "no looked-at axis is 0" (`Look0`) is not in the invariants of RN1.  It was executed on the goal of
every sub-run of the sets `ss`, `cx`, `cy`, `ox` (harness `HT1`, 2026-12-17): 73,909 goals with a need at mono `|`
and 73,909 at mono `&`, none with a look at axis 0.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The frame -/

/-- The step `m` returns from the state `s`, with a result and a state that meet `Q`. -/
def Ret {σ α : Type} (m : StateT σ Option α) (s : σ) (Q : α → σ → Prop) : Prop :=
  ∃ a s', m s = some (a, s') ∧ Q a s'

theorem Ret.pure {σ α : Type} {a : α} {s : σ} {Q : α → σ → Prop} (h : Q a s) :
    Ret (Pure.pure a : StateT σ Option α) s Q := ⟨a, s, rfl, h⟩

theorem Ret.bind {σ α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} {s : σ}
    {P : α → σ → Prop} {Q : β → σ → Prop} (hm : Ret m s P) (hf : ∀ a s', P a s' → Ret (f a) s' Q) :
    Ret (m >>= f) s Q := by
  obtain ⟨a, s', e, hp⟩ := hm
  obtain ⟨b, s'', e', hq⟩ := hf a s' hp
  refine ⟨b, s'', ?_, hq⟩
  show (m s >>= fun p => f p.1 p.2) = some (b, s'')
  rw [e]; exact e'

theorem Ret.mono {σ α : Type} {m : StateT σ Option α} {s : σ} {P Q : α → σ → Prop} (hm : Ret m s P)
    (h : ∀ a s', P a s' → Q a s') : Ret m s Q := by
  obtain ⟨a, s', e, hp⟩ := hm
  exact ⟨a, s', e, h a s' hp⟩

/-- A step that returns, with a conditional law of it: the law's conclusion is a postcondition. -/
theorem Ret.of_law {σ α : Type} {m : StateT σ Option α} {s : σ} {P Q : α → σ → Prop} (hm : Ret m s P)
    (law : ∀ a s', m s = some (a, s') → Q a s') : Ret m s (fun a s' => P a s' ∧ Q a s') := by
  obtain ⟨a, s', e, hp⟩ := hm
  exact ⟨a, s', e, hp, law a s' e⟩

theorem Ret.some {σ α : Type} {m : StateT σ Option α} {s : σ} {Q : α → σ → Prop} (hm : Ret m s Q) :
    ∃ r, m s = some r := by
  obtain ⟨a, s', e, _⟩ := hm
  exact ⟨(a, s'), e⟩

/-- A step of `CM` as a step of `CMS` returns where it returns. -/
theorem Ret.liftS {α : Type} {m : CM TM α} {s : GenSf TM} {Q : α → Gen TM → Prop} (hm : Ret m s.g Q) :
    Ret (liftS m) s (fun a s' => Q a s'.g ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp) := by
  obtain ⟨a, g', e, hq⟩ := hm
  exact ⟨a, ⟨g', s.soft, s.sofp⟩, by simp [Comp.liftS, e], hq, rfl, rfl⟩

/-! ## What the arms keep -/

/-- What an arm of `+run` does to the state, as far as a later crash site can see: the flag `drop` is the same, a
block stays a block, a tag stays a tag. -/
structure Keeps (g g' : Gen TM) : Prop where
  drop : g'.drop = g.drop
  blk : ∀ o, (HoonMap.get g.blocks o).isSome = true → (HoonMap.get g'.blocks o).isSome = true
  tag : ∀ o, (HoonMap.get g.tags o).isSome = true → (HoonMap.get g'.tags o).isSome = true
  bo : g.bo ≤ g'.bo
  /-- A block that hops keeps hopping, and to the same block unless it has a tag (`+insert-hop` of `+meet-lax`
  is at a lazy block, which has one).  Run six: a block WITH a tag that has no parameter keeps having none
  (`+sect` gives parameters to the join block of a fork, which has no tag; row `totEntHop`, run T21). -/
  hop : ∀ o b t, o < g.bo → HoonMap.get g.blocks o = some b → b.fin = Termin.hop t →
    ∃ b' t', HoonMap.get g'.blocks o = some b' ∧ b'.fin = Termin.hop t' ∧
      (t'.there = t.there ∨ (HoonMap.get g'.tags o).isSome = true) ∧
      ((HoonMap.get g.tags o).isSome = true → b.par = [] → b'.par = [])
  /-- A tag is put only at a label made by the step. -/
  untag : ∀ o, (o < g.bo ∨ g'.bo ≤ o) → HoonMap.get g.tags o = none → HoonMap.get g'.tags o = none

/-- The blocks and the tags are the same. -/
theorem Keeps.same {g g' : Gen TM} (hd : g'.drop = g.drop) (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags)
    (hbo : g.bo ≤ g'.bo) : Keeps g g' :=
  ⟨hd, fun _ h => by rw [hb]; exact h, fun _ h => by rw [ht]; exact h, hbo,
    fun o b t _ h hf => ⟨b, t, by rw [hb]; exact h, hf, Or.inl rfl, fun _ hp => hp⟩, fun _ _ h => by rw [ht]; exact h⟩

theorem Keeps.refl (g : Gen TM) : Keeps g g := Keeps.same rfl rfl rfl (Nat.le_refl _)

theorem Keeps.trans {g g' g'' : Gen TM} (h : Keeps g g') (h' : Keeps g' g'') : Keeps g g'' :=
  ⟨h'.drop.trans h.drop, fun o hb => h'.blk o (h.blk o hb), fun o ht => h'.tag o (h.tag o ht),
    Nat.le_trans h.bo h'.bo,
    fun o b t ho hb hf => by
      obtain ⟨b1, t1, hb1, hf1, h1, p1⟩ := h.hop o b t ho hb hf
      obtain ⟨b2, t2, hb2, hf2, h2, p2⟩ := h'.hop o b1 t1 (Nat.lt_of_lt_of_le ho h.bo) hb1 hf1
      refine ⟨b2, t2, hb2, hf2, ?_, fun htg hp => p2 (h.tag o htg) (p1 htg hp)⟩
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact Or.inl (h2.trans h1)
        · exact Or.inr h2
      · exact Or.inr (h'.tag o h1),
    fun o ho hn => h'.untag o (ho.elim (fun l => Or.inl (Nat.lt_of_lt_of_le l h.bo)) Or.inr)
      (h.untag o (ho.elim Or.inl (fun l => Or.inr (Nat.le_trans h'.bo l))) hn)⟩

/-- `+add-ops` at `o` returns: the state drops code, or `o` is a block. -/
def Blk (g : Gen TM) (o : Nat) : Prop := g.drop = true ∨ (HoonMap.get g.blocks o).isSome = true

/-- `+proxy` in the lazy block `o` returns: the state drops code, or `o` has a tag. -/
def Tag (g : Gen TM) (o : Nat) : Prop := g.drop = true ∨ (HoonMap.get g.tags o).isSome = true

theorem Blk.keep {g g' : Gen TM} {o : Nat} (h : Blk g o) (k : Keeps g g') : Blk g' o :=
  h.elim (fun hd => Or.inl (k.drop.trans hd)) (fun hb => Or.inr (k.blk o hb))

theorem Tag.keep {g g' : Gen TM} {o : Nat} (h : Tag g o) (k : Keeps g g') : Tag g' o :=
  h.elim (fun hd => Or.inl (k.drop.trans hd)) (fun hb => Or.inr (k.tag o hb))

/-- `+insert-hop` at `o` returns (Hoon: `+meet-lax` at a lazy block): the state drops code, or `o` is a block
with no parameter that ends in a hop.  Run six; row `totEntHop` (run T21). -/
def HopB (g : Gen TM) (o : Nat) : Prop :=
  g.drop = true ∨ ∃ b j, HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ b.fin = Termin.hop j

theorem HopB.blk {g : Gen TM} {o : Nat} (h : HopB g o) : Blk g o :=
  h.elim Or.inl fun ⟨b, _, hb, _, _⟩ => Or.inr (by rw [hb]; rfl)

/-- A lazy block (it has a tag) below `bo-gen` stays a block with no parameter that hops. -/
theorem HopB.keep {g g' : Gen TM} {o : Nat} (h : HopB g o) (ht : Tag g o) (ho : o < g.bo) (k : Keeps g g') :
    HopB g' o := by
  rcases h with hd | ⟨b, j, hb, hp, hf⟩
  · exact Or.inl (k.drop.trans hd)
  · rcases ht with hd | ht
    · exact Or.inl (k.drop.trans hd)
    · obtain ⟨b', t', hb', hf', -, hp'⟩ := k.hop o b j ho hb hf
      exact Or.inr ⟨b', t', hb', hp' ht hp, hf'⟩

/-- What `+meet` asks of the block of an entry that is no soft label (run six): a tag (`+proxy`, `+copy-tag`),
no parameter and a hop (`+insert-hop`), and a label below `bo-gen` (so that the frame keeps the three). -/
def PlainOK (g : Gen TM) (o : Nat) : Prop := Tag g o ∧ HopB g o ∧ o < g.bo

theorem PlainOK.keep {g g' : Gen TM} {o : Nat} (h : PlainOK g o) (k : Keeps g g') : PlainOK g' o :=
  ⟨h.1.keep k, h.2.1.keep h.1 h.2.2 k, Nat.lt_of_lt_of_le h.2.2 k.bo⟩

/-- A block made by `+emit` with no parameter and a hop, with its tag. -/
theorem PlainOK.mk {g : Gen TM} {o : Nat} {b : Blob} {j : Jmp} (ht : Tag g o)
    (hb : g.drop = true ∨ HoonMap.get g.blocks o = some b) (hp : b.par = []) (hf : b.fin = Termin.hop j)
    (ho : o < g.bo) : PlainOK g o :=
  ⟨ht, hb.imp id fun h => ⟨b, j, h, hp, hf⟩, ho⟩

/-- **A lazy block is made**: `+emit` of a block with no parameter that hops, then `+set-tag` at its label. -/
theorem plainOK_lazy {g g1 g2 : Gen TM} {b : Blob} {j : Jmp} {o : Nat} {region : List Nat}
    (e1 : emit b g = some (o, g1)) (e2 : setTag o region g1 = some ((), g2)) (hp : b.par = [])
    (hf : b.fin = Termin.hop j) : PlainOK g2 g.bo := by
  have e1' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g1) := e1
  have e2' : some ((), if g1.drop = true then g1 else { g1 with tags := HoonMap.put g1.tags o region }) =
      some ((), g2) := e2
  cases e1'
  cases e2'
  by_cases hd : g.drop = true
  · simp only [hd, if_true]
    exact ⟨Or.inl rfl, Or.inl rfl, Nat.lt_succ_self _⟩
  · simp only [hd]
    refine ⟨Or.inr ?_, Or.inr ⟨b, j, ?_, hp, hf⟩, Nat.lt_succ_self _⟩
    · show (HoonMap.get (HoonMap.put g.tags g.bo region) g.bo).isSome = true
      rw [HoonMap.get_put, if_pos rfl]; rfl
    · show HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo = some b
      rw [HoonMap.get_put, if_pos rfl]

/-- **Two lazy blocks are made**: `+emit` twice, then `+set-tag` at each label (`+sect`, and the case `%6` toward
a goal with no need). -/
theorem plainOK_lazy2 {g g1 g2 g3 g4 : Gen TM} {b0 b1 : Blob} {j0 j1 : Jmp} {o0 o1 : Nat} {r0 r1 : List Nat}
    (e1 : emit b0 g = some (o0, g1)) (e2 : emit b1 g1 = some (o1, g2)) (e3 : setTag o0 r0 g2 = some ((), g3))
    (e4 : setTag o1 r1 g3 = some ((), g4)) (hp0 : b0.par = []) (hf0 : b0.fin = Termin.hop j0)
    (hp1 : b1.par = []) (hf1 : b1.fin = Termin.hop j1) : PlainOK g4 g.bo ∧ PlainOK g4 (g.bo + 1) := by
  have e1' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b0 })) = some (o0, g1) := e1
  cases e1'
  have e2' : some (g.bo + 1, (if g.drop = true then
        ({ (if g.drop = true then { g with bo := g.bo + 1 }
          else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b0 }) with bo := g.bo + 1 + 1 } : Gen TM)
      else { (if g.drop = true then { g with bo := g.bo + 1 }
          else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b0 }) with
        bo := g.bo + 1 + 1, blocks := HoonMap.put (if g.drop = true then { g with bo := g.bo + 1 }
          else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b0 } : Gen TM).blocks (g.bo + 1) b1 })) =
      some (o1, g2) := by
    rw [← e2]
    by_cases hd : g.drop = true <;> simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure]
  cases e2'
  by_cases hd : g.drop = true
  · simp only [hd, if_true] at e3
    have e3' : some ((), ({ g with bo := g.bo + 1 + 1 } : Gen TM)) = some ((), g3) := by
      rw [← e3]; simp [setTag, hd]
    cases e3'
    have e4' : some ((), ({ g with bo := g.bo + 1 + 1 } : Gen TM)) = some ((), g4) := by
      rw [← e4]; simp [setTag, hd]
    cases e4'
    exact ⟨⟨Or.inl hd, Or.inl hd, by show g.bo < g.bo + 1 + 1; omega⟩,
      ⟨Or.inl hd, Or.inl hd, by show g.bo + 1 < g.bo + 1 + 1; omega⟩⟩
  · simp only [hd, if_false] at e3
    have hd' : g.drop = false := by simpa using hd
    have e3' : some ((), ({ g with
        bo := g.bo + 1 + 1,
        blocks := HoonMap.put (HoonMap.put g.blocks g.bo b0) (g.bo + 1) b1,
        tags := HoonMap.put g.tags g.bo r0 } : Gen TM)) = some ((), g3) := by
      rw [← e3]; simp [setTag, hd']
    cases e3'
    have e4' : some ((), ({ g with
        bo := g.bo + 1 + 1,
        blocks := HoonMap.put (HoonMap.put g.blocks g.bo b0) (g.bo + 1) b1,
        tags := HoonMap.put (HoonMap.put g.tags g.bo r0) (g.bo + 1) r1 } : Gen TM)) = some ((), g4) := by
      rw [← e4]; simp [setTag, hd']
    cases e4'
    refine ⟨⟨Or.inr ?_, Or.inr ⟨b0, j0, ?_, hp0, hf0⟩, by show g.bo < g.bo + 1 + 1; omega⟩,
      ⟨Or.inr ?_, Or.inr ⟨b1, j1, ?_, hp1, hf1⟩, by show g.bo + 1 < g.bo + 1 + 1; omega⟩⟩
    · show (HoonMap.get (HoonMap.put (HoonMap.put g.tags g.bo r0) (g.bo + 1) r1) g.bo).isSome = true
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]; rfl
    · show HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo b0) (g.bo + 1) b1) g.bo = some b0
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
    · show (HoonMap.get (HoonMap.put (HoonMap.put g.tags g.bo r0) (g.bo + 1) r1) (g.bo + 1)).isSome = true
      rw [HoonMap.get_put, if_pos rfl]; rfl
    · show HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo b0) (g.bo + 1) b1) (g.bo + 1) = some b1
      rw [HoonMap.get_put, if_pos rfl]

/-- The step returns and keeps the state in the sense of `Keeps`. -/
def RetK {α : Type} (m : CM TM α) (g : Gen TM) : Prop := Ret m g (fun _ g' => Keeps g g')

theorem RetK.pure {α : Type} (a : α) (g : Gen TM) : RetK (Pure.pure a : CM TM α) g := Ret.pure (Keeps.refl g)

/-- Two steps that return and keep: the second from every state that the first can leave. -/
theorem RetK.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} {g : Gen TM} (hm : RetK m g)
    (hf : ∀ a g', Keeps g g' → RetK (f a) g') : RetK (m >>= f) g :=
  Ret.bind hm fun a g' k => (hf a g' k).mono fun _ _ k' => k.trans k'

/-! ## The base arms -/

/-- `+re` returns. -/
theorem re_ret (g : Gen TM) : RetK (re : CM TM Nat) g := ⟨g.re, _, rfl, Keeps.same rfl rfl rfl (Nat.le_refl _)⟩

/-- `+emit` returns, the label is `bo-gen`, and it is a block afterwards. -/
theorem emit_ret (b : Blob) (g : Gen TM) :
    Ret (emit b : CM TM Nat) g (fun o g' => Keeps g g' ∧ o = g.bo ∧ Blk g' o) := by
  by_cases hd : g.drop = true
  · exact ⟨g.bo, { g with bo := g.bo + 1 },
      by simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure],
      Keeps.same rfl rfl rfl (Nat.le_succ _), rfl, Or.inl hd⟩
  · refine ⟨g.bo, { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b },
      by simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure],
      ⟨rfl, fun o h => ?_, fun _ h => h, Nat.le_succ _, fun o b' t ho hb hf => ⟨b', t, ?_, hf, Or.inl rfl, fun _ hp => hp⟩,
        fun _ _ h => h⟩, rfl, Or.inr ?_⟩
    · show (HoonMap.get (HoonMap.put g.blocks g.bo b) o).isSome = true
      rw [HoonMap.get_put]; split
      · rfl
      · exact h
    · show HoonMap.get (HoonMap.put g.blocks g.bo b) o = some b'
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt ho)]; exact hb
    · show (HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo).isSome = true
      rw [HoonMap.get_put, if_pos rfl]; rfl

/-- `+add-ops` returns at a block. -/
theorem addOps_ret {g : Gen TM} {o : Nat} (h : Blk g o) (ops : List Pole) : RetK (addOps o ops : CM TM Unit) g := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [addOps, hd], Keeps.refl g⟩
  · have hb := h.resolve_left hd
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨(), { g with blocks := HoonMap.put g.blocks o { b with body := ops ++ b.body } },
      by simp [addOps, hd, eb], rfl, fun o' h' => ?_, fun _ h' => h', Nat.le_refl _,
      fun o' b' t _ hb' hf => ?_, fun _ _ h' => h'⟩
    · show (HoonMap.get (HoonMap.put g.blocks o _) o').isSome = true
      rw [HoonMap.get_put]; split
      · rfl
      · exact h'
    · show ∃ b'' t', HoonMap.get (HoonMap.put g.blocks o { b with body := ops ++ b.body }) o' = some b'' ∧
        b''.fin = Termin.hop t' ∧ (t'.there = t.there ∨ (HoonMap.get g.tags o').isSome = true) ∧
        ((HoonMap.get g.tags o').isSome = true → b'.par = [] → b''.par = [])
      rw [HoonMap.get_put]
      by_cases e : o' = o
      · rw [if_pos e]
        rw [e, eb] at hb'
        cases hb'
        exact ⟨_, t, rfl, hf, Or.inl rfl, fun _ hp => hp⟩
      · rw [if_neg e]; exact ⟨b', t, hb', hf, Or.inl rfl, fun _ hp => hp⟩

/-- `+proxy` returns in a lazy block with a tag. -/
theorem proxy_ret {g : Gen TM} {o : Nat} (h : Tag g o) (r : Nat) : RetK (proxy r o : CM TM Nat) g := by
  by_cases hd : g.drop = true
  · exact ⟨g.re, { g with re := g.re + 1 }, by simp [proxy, hd], Keeps.same rfl rfl rfl (Nat.le_refl _)⟩
  · have ht := h.resolve_left hd
    obtain ⟨t, et⟩ := Option.isSome_iff_exists.mp ht
    have hd' : g.drop = false := by simpa using hd
    exact ⟨g.re, { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, t) },
      by simp [proxy, hd', et], Keeps.same rfl rfl rfl (Nat.le_refl _)⟩

/-- `+crash-need` returns at a block. -/
theorem crashNeed_ret {g : Gen TM} {o : Nat} (h : Blk g o) (atom : Sum Nat Nat) (ned : Need) :
    RetK (crashNeed o atom ned : CM TM Unit) g := by
  cases atom with
  | inr p => exact addOps_ret h _
  | inl n => exact RetK.bind (re_ret g) fun r g' k => addOps_ret (h.keep k) _

/-- The loop of `+mede` returns at a block: every case puts ops into the block `o` or descends. -/
theorem medeLoop_ret {o : Nat} : ∀ (ned : Need) (som : Noun) (g : Gen TM), Blk g o →
    RetK (medeLoop o som ned : CM TM Unit) g := by
  intro ned
  induction ned with
  | none => intro som g _; cases som <;> exact RetK.pure () g
  | this r => intro som g h; cases som <;> exact addOps_ret h _
  | lax gg r hh t _ _ => intro som g h; cases som <;> exact addOps_ret h _
  | pair p q ihp ihq =>
    intro som g h
    cases som with
    | atom n => exact crashNeed_ret h _ _
    | cell a b => exact RetK.bind (ihp a g h) fun _ g' k => ihq b g' (h.keep k)
  | both r hh t ihh iht =>
    intro som g h
    cases som with
    | atom n => exact crashNeed_ret h _ _
    | cell a b =>
      exact RetK.bind (addOps_ret h _) fun _ g' k =>
        RetK.bind (ihh a g' (h.keep k)) fun _ g'' k' => iht b g'' ((h.keep k).keep k')

/-- The loop of `+sure-require-look` returns on every axis and every need: it has no crash site, the axis falls
at each step, and a `%lax` need on the way is replaced by a `%this` need once. -/
theorem lookPath_ret : ∀ (axe : Nat) (ned : Need) (lop : List Pole) (g : Gen TM),
    RetK (lookPath ned axe lop : CM TM (Need × List Pole)) g := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    have nolax : ∀ (ned : Need), ned.isLax = false → ∀ (lop : List Pole) (g : Gen TM), ¬ axe ≤ 1 →
        RetK (lookPath ned axe lop : CM TM (Need × List Pole)) g := by
      intro ned hn lop g h1
      rw [lookPath_step ned hn axe h1 lop]
      have hm : mas axe < axe := mas_lt axe (by omega)
      split
      · exact RetK.bind (ih (mas axe) hm _ lop g) fun x g' _ => RetK.pure _ g'
      · exact RetK.bind (ih (mas axe) hm _ lop g) fun x g' _ => RetK.pure _ g'
    intro ned lop g
    by_cases h1 : axe ≤ 1
    · rw [lookPath.eq_def]; simp only [h1, dite_true]
      cases ned with
      | none => exact RetK.bind (re_ret g) fun r g' _ => RetK.pure _ g'
      | this r => exact RetK.pure _ g
      | pair p q => exact RetK.pure _ g
      | both r h t => exact RetK.pure _ g
      | lax gg r h t => exact RetK.pure _ g
    · cases ned with
      | lax gg r h t =>
        rw [lookPath.eq_def]; simp only [h1, dite_false]
        exact RetK.bind (re_ret g) fun w g' _ => nolax (Need.this w) rfl _ g' h1
      | none => exact nolax _ rfl lop g h1
      | this r => exact nolax _ rfl lop g h1
      | pair p q => exact nolax _ rfl lop g h1
      | both r h t => exact nolax _ rfl lop g h1

/-- (LOOK0) for one sure need: no looked-at axis is 0. -/
def Look0 (sur : Sure LS) : Prop := 0 ∉ HoonSet.toList sur.lok

theorem lookFold_ret : ∀ (l : List Nat) (n : Need × List Pole) (g : Gen TM), 0 ∉ l →
    RetK (lookFold l n) g := by
  intro l
  induction l with
  | nil => intro n g _; exact RetK.pure n g
  | cons a l ih =>
    intro n g h0
    have ha : a ≠ 0 := fun e => h0 (by rw [e]; exact List.mem_cons_self)
    have hl : 0 ∉ l := fun e => h0 (List.mem_cons_of_mem _ e)
    refine RetK.bind (m := RunSpec.lookStep n a) ?_ fun n1 g' _ => ih n1 g' hl
    unfold RunSpec.lookStep
    split
    · exact RetK.pure n g
    all_goals first
      | exact lookPath_ret a n.1 n.2 g
      | exact absurd ‹a = 0› ha
      | (rw [if_neg ha]; exact lookPath_ret a n.1 n.2 g)

/-- `+sure-require-look` returns when no looked-at axis is 0 (the `?<` of Hoon line 7378 is its only crash
site). -/
theorem sureRequireLook_ret {sur : Sure LS} (h : Look0 sur) (g : Gen TM) :
    RetK (sureRequireLook sur : CM TM (Need × List Pole)) g := by
  rw [sureRequireLook_eq]; exact lookFold_ret _ _ g h

/-- The gate of `+mede` returns at a block. -/
theorem medeGate_ret {sur : Sure LS} (h0 : Look0 sur) {g : Gen TM} {o : Nat} (h : Blk g o) (som : Noun) :
    RetK (medeGate som o sur : CM TM Unit) g :=
  RetK.bind (sureRequireLook_ret h0 g) fun nl _ k =>
    RetK.bind (addOps_ret (h.keep k) nl.2) fun _ g'' k' => medeLoop_ret nl.1 som g'' ((h.keep k).keep k')

/-- The walk over the entries returns when the gate returns at each entry, from every later state. -/
theorem walkEnts_ret {f : Nat → Sure LS → CM TM Unit} : ∀ (ents : List (LazyEnt LS)) (g : Gen TM),
    (∀ e ∈ ents, ∀ g', Keeps g g' → RetK (f e.o e.sure) g') → RetK (walkEnts f ents) g := by
  intro ents
  induction ents with
  | nil => intro g _; exact RetK.pure () g
  | cons e rest ih =>
    intro g h
    exact RetK.bind (h e List.mem_cons_self g (Keeps.refl g)) fun _ g' k =>
      ih g' fun e' he' g'' k' => h e' (List.mem_cons_of_mem _ he') g'' (k.trans k')

/-- `+walk-lazy` returns when the gate returns at the block `o` and at each entry. -/
theorem walkLazy_ret {f : Nat → Sure LS → CM TM Unit} {o : Nat} {laz : Lazy LS} {g : Gen TM}
    (hs : RetK (f o laz.sure) g) (he : ∀ e ∈ laz.ents, ∀ g', Keeps g g' → RetK (f e.o e.sure) g') :
    RetK (walkLazy f o laz) g :=
  RetK.bind hs fun _ g' k => walkEnts_ret laz.ents g' fun e hm g'' k' => he e hm g'' (k.trans k')

/-- (LOOK0) for a lazy need: no looked-at axis is 0, in the sure part and in every entry. -/
def Look0L (laz : Lazy LS) : Prop := Look0 laz.sure ∧ ∀ e ∈ laz.ents, Look0 e.sure

/-- **`+mede` returns**, where no entry of the need is at a soft label: under (LOOK0), with every entry at a
block.  The label handed back is `bo-gen`. -/
theorem medeL_ret {laz : Lazy LS} (h0 : Look0L laz) {g : Gen TM} (hb : ∀ e ∈ laz.ents, Blk g e.o) (th : Jmp)
    (som : Noun) : Ret (medeL th som laz : CM TM Nat) g (fun o g' => Keeps g g' ∧ o = g.bo) := by
  unfold medeL
  refine Ret.bind (emit_ret _ g) fun o g1 ⟨k1, eo, hbo⟩ => ?_
  refine Ret.bind (P := fun gg g' => gg = g1 ∧ g' = g1) ⟨g1, g1, rfl, rfl, rfl⟩ fun gg g2 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  split
  · exact Ret.pure ⟨k1, eo⟩
  · have hw : RetK (walkLazy (medeGate som) o laz) _ :=
      walkLazy_ret (medeGate_ret h0.1 hbo som) fun e he g' k =>
        medeGate_ret (h0.2 e he) (((hb e he).keep k1).keep k) som
    exact Ret.bind hw fun _ g3 k3 => Ret.pure ⟨k1.trans k3, eo⟩

end Formalization.SkaModel.Total
