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
  is at a lazy block, which has one). -/
  hop : ∀ o b t, o < g.bo → HoonMap.get g.blocks o = some b → b.fin = Termin.hop t →
    ∃ b' t', HoonMap.get g'.blocks o = some b' ∧ b'.fin = Termin.hop t' ∧
      (t'.there = t.there ∨ (HoonMap.get g'.tags o).isSome = true)
  /-- A tag is put only at a label made by the step. -/
  untag : ∀ o, (o < g.bo ∨ g'.bo ≤ o) → HoonMap.get g.tags o = none → HoonMap.get g'.tags o = none

/-- The blocks and the tags are the same. -/
theorem Keeps.same {g g' : Gen TM} (hd : g'.drop = g.drop) (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags)
    (hbo : g.bo ≤ g'.bo) : Keeps g g' :=
  ⟨hd, fun _ h => by rw [hb]; exact h, fun _ h => by rw [ht]; exact h, hbo,
    fun o b t _ h hf => ⟨b, t, by rw [hb]; exact h, hf, Or.inl rfl⟩, fun _ _ h => by rw [ht]; exact h⟩

theorem Keeps.refl (g : Gen TM) : Keeps g g := Keeps.same rfl rfl rfl (Nat.le_refl _)

theorem Keeps.trans {g g' g'' : Gen TM} (h : Keeps g g') (h' : Keeps g' g'') : Keeps g g'' :=
  ⟨h'.drop.trans h.drop, fun o hb => h'.blk o (h.blk o hb), fun o ht => h'.tag o (h.tag o ht),
    Nat.le_trans h.bo h'.bo,
    fun o b t ho hb hf => by
      obtain ⟨b1, t1, hb1, hf1, h1⟩ := h.hop o b t ho hb hf
      obtain ⟨b2, t2, hb2, hf2, h2⟩ := h'.hop o b1 t1 (Nat.lt_of_lt_of_le ho h.bo) hb1 hf1
      refine ⟨b2, t2, hb2, hf2, ?_⟩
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
      ⟨rfl, fun o h => ?_, fun _ h => h, Nat.le_succ _, fun o b' t ho hb hf => ⟨b', t, ?_, hf, Or.inl rfl⟩,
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
        b''.fin = Termin.hop t' ∧ (t'.there = t.there ∨ (HoonMap.get g.tags o').isSome = true)
      rw [HoonMap.get_put]
      by_cases e : o' = o
      · rw [if_pos e]
        rw [e, eb] at hb'
        cases hb'
        exact ⟨_, t, rfl, hf, Or.inl rfl⟩
      · rw [if_neg e]; exact ⟨b', t, hb', hf, Or.inl rfl⟩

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
