import lemmas.Ska.RunAsserts
import lemmas.Ska.CompWholeKern
import lemmas.Ska.CompNestCoerce
import lemmas.Ska.StraightTotal

/-!
# The walks of `+run` return: `+kerf`, `+mede`, `+collapse-lazy-atom` (track T, README Gaps 34)

Step 3 of `MonoRunTotal` for the arms that walk a lazy need with `+walk-lazy`, and the first half
of step 5 (`+kerf`).  Each returns from a state in `%run` mode under conditions on the NEED and on
the BLOCKS of its labels, stated here once for every `S` and `Map`:

* `Ret m g Q`: `m` returns from `g`, with a result and a state that meet `Q` (totality, pointwise
  in the state).  `Ret.bind`, `Ret.pure`, `Ret.spec` (a totality with a partial-correctness
  lemma of the library gives the strong postcondition).
* `Up g g'`: the mode stays, the counters grow, a block that is there stays, a tag that is there
  stays; a new tag is at a new label or at one with no block (`tnew`), a tagged block with no
  parameter that ends in a `%hop` stays so (`hop`), an untagged block keeps where it hops
  (`same`).  `Below g`: every block and tag is below the label counter (`Up.below`).  `Up.step`,
  `Up.body`, `Up.of_eq`: the three kinds of step.  `OnlyRe g g'`: only `re` grew.
* Since T4, `Up` also keeps the block graph: `gr : BG g → BG g'`.  `BG g`: the label counter is at
  least `1`, every block is at a made label, has no `%lti`, jumps to made labels, and a jump with
  arguments meets a block with parameters (`BlkG`).  `BG.step` is its one step lemma; `+emit`
  takes `BlkN` of the new block.  `Bod g g'`: parameters and ends kept, ops in front (what `+kern`
  does).
* Since T5, `Up g g'` is `UpP P g g'` at `P := GX` (`Up g g' P` for another `P`), and has three more
  fields: `gx : BG g → P g → P g'`, `nh` (a block that does not end in a `%hop` stays so) and `byp`
  (a passed block that was there keeps its target or hops to a block that does not end in a
  `%hop`: `+insert-hop`).  **`GX g`**, the complete graph, is what `+to-straight` asks beyond `BG`:
  `Full g` (every made label has a block) and `ChainsEnd g.blocks` (`Acc` of `Byp`).  Every step
  keeps it but `+oo`, so `+fork` runs on `Up g g' NoG` between `+oo` and the fill (`Up.weak`,
  `Up.cond`).  `Rch` (reached through passed blocks), `NoIn` (no passed block hops to a label),
  **`ends_put`** (one block written: the chains end when the new block's target does not reach
  its label), `rch_noin`, `rch_nothop`, `ends_sub`, `noin_put`, `gx_sub`, **`gx_emit`**,
  **`rch_frame`** (a re-pointed old block reaches no label made since that has no block).
* `lookPath_some` (no condition), `sureRequireLook_some` (no look at axis `0`).
* `kernLoop_ret`: `+kern-need` returns when the source register is not in the need and both are
  below the counter (its asserts `?< =(r d)`).
* `addOps_ret` (the block is there), `proxy_ret` (the tag is there: `~(got by tags)`).
* **`walkLazy_ret`**: the walk returns, keeping an invariant of the state, when its gate does at
  every node (`Nodes`: the block and sure need at the top, and of every entry).
* **`kerf_ret`**, `kern_ret`: `+kerf` returns when no sure need of the lazy need looks at axis
  `0`, every register of it is below the counter, and every entry's label has a block and a tag.
* **`medeL_ret`**: `+mede` returns when no sure need looks at axis `0` and every entry's label
  has a block.
* **`collapse_ret`**: `+collapse-lazy-atom` returns when the jump passes no argument, no sure need
  looks at axis `0`, the jump's block is there, and every entry's label has a block and a tag.

What they leave of `MonoRunTotal` is in README Gaps 34.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Returning -/

/-- **`m` returns from `g`**, with a result and a state that meet `Q` (track W10: over any state
`σ`; `CM Map` is the instance `σ := Gen Map`, `CMS Map` the instance `σ := GenSf Map`). -/
def Ret {σ α : Type} (m : StateT σ Option α) (g : σ) (Q : α → σ → Prop) : Prop :=
  ∃ x g', m g = some (x, g') ∧ Q x g'

namespace Ret
variable {σ : Type}

theorem pure {α : Type} {a : α} {g : σ} {Q : α → σ → Prop} (h : Q a g) :
    Ret (Pure.pure a : StateT σ Option α) g Q := ⟨a, g, rfl, h⟩

theorem bind {α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} {g : σ} {Q : α → σ → Prop}
    {R : β → σ → Prop} (hm : Ret m g Q) (hf : ∀ x g', Q x g' → Ret (f x) g' R) : Ret (m >>= f) g R := by
  obtain ⟨x, g1, e1, q⟩ := hm
  obtain ⟨y, g2, e2, r⟩ := hf x g1 q
  exact ⟨y, g2, by show (m g).bind (fun p => f p.1 p.2) = _; rw [e1]; exact e2, r⟩

theorem mono {α : Type} {m : StateT σ Option α} {g : σ} {Q R : α → σ → Prop} (h : Ret m g Q)
    (hqr : ∀ x g', Q x g' → R x g') : Ret m g R := by
  obtain ⟨x, g1, e1, q⟩ := h
  exact ⟨x, g1, e1, hqr x g1 q⟩

/-- A totality and a fact of every result give both. -/
theorem spec {α : Type} {m : StateT σ Option α} {g : σ} {Q P : α → σ → Prop} (h : Ret m g Q)
    (hp : ∀ x g', m g = some (x, g') → P x g') : Ret m g fun x g' => Q x g' ∧ P x g' := by
  obtain ⟨x, g1, e1, q⟩ := h
  exact ⟨x, g1, e1, q, hp x g1 e1⟩

theorem of_some {α : Type} {m : StateT σ Option α} {g g' : σ} {x : α} {Q : α → σ → Prop}
    (e : m g = some (x, g')) (h : Q x g') : Ret m g Q := ⟨x, g', e, h⟩

/-- The fact of a totality at the one answer. -/
theorem «at» {α : Type} {m : StateT σ Option α} {g g' : σ} {x : α} {Q : α → σ → Prop} (h : Ret m g Q)
    (e : m g = some (x, g')) : Q x g' := by
  obtain ⟨y, g1, e1, q⟩ := h
  rw [e] at e1
  cases e1
  exact q

end Ret

/-- Block `o` is there. -/
def HasB (g : Gen Map) (o : Nat) : Prop := (HoonMap.get g.blocks o).isSome = true

/-- Block `o` has a tag. -/
def HasT (g : Gen Map) (o : Nat) : Prop := (HoonMap.get g.tags o).isSome = true

/-- **Some block below the label counter leads to `x`** (track W27: a jump or a `%bom` of its end).
Every step keeps it (`UpP.into`): a block below the counter stays, and a block written keeps the
targets of its end or they are led to by another block (`+insert-hop` moves the end to `o2`). -/
def Into (g : Gen Map) (x : Nat) : Prop :=
  ∃ k b, k < g.bo ∧ HoonMap.get g.blocks k = some b ∧ ∃ j ∈ finTs b.fin, j.there = x

/-- **No block of `g` leads to `x`** (no jump, no `%bom` block; track W15; track W27b moved it before `OkUp`). -/
def NoInto (g : Gen Map) (x : Nat) : Prop :=
  ∀ k b, HoonMap.get g.blocks k = some b → ∀ j ∈ finTs b.fin, j.there ≠ x

/-- **`z` is reached from `x` through blocks made since `L`** (track W28c): a path of jumps whose
every block passed is at a label from `L` on and below the label counter.  At `L = 0` it is the
reach of the blocks below the counter (C4's `hl` is its instance, `RSince.rfrom`). -/
inductive RSince (g : Gen Map) (L : Nat) : Nat → Nat → Prop
  | refl (x : Nat) : RSince g L x x
  | step {x z : Nat} {b : Blob} {j : Jmp} : L ≤ x → x < g.bo → HoonMap.get g.blocks x = some b →
      j ∈ finJumps b.fin → RSince g L j.there z → RSince g L x z

theorem RSince.trans {g : Gen Map} {L x y z : Nat} (h : RSince g L x y) (h' : RSince g L y z) : RSince g L x z := by
  induction h with
  | refl => exact h'
  | step hL hx hb hj _ ih => exact RSince.step hL hx hb hj (ih h')

/-- A smaller bound has more paths. -/
theorem RSince.mono {g : Gen Map} {L L' x z : Nat} (hL : L' ≤ L) (h : RSince g L x z) : RSince g L' x z := by
  induction h with
  | refl => exact RSince.refl _
  | step hl hx hb hj _ ih => exact RSince.step (Nat.le_trans hL hl) hx hb hj ih

/-- One hop. -/
theorem RSince.hop {g : Gen Map} {L x z : Nat} {b : Blob} {j : Jmp} (hL : L ≤ x) (hx : x < g.bo)
    (hb : HoonMap.get g.blocks x = some b) (hf : b.fin = Termin.hop j) (h : RSince g L j.there z) : RSince g L x z :=
  RSince.step hL hx hb (by rw [hf]; simp [finJumps]) h

/-- **Paths kept by an edge map**: when every jump of a block passed from `L` on is reached in `g'` from
`L'` on, so is every path. -/
theorem RSince.lift {g g' : Gen Map} {L L' : Nat}
    (h : ∀ x b, L ≤ x → x < g.bo → HoonMap.get g.blocks x = some b → ∀ j ∈ finJumps b.fin, RSince g' L' x j.there)
    {x z : Nat} (hp : RSince g L x z) : RSince g' L' x z := by
  induction hp with
  | refl => exact RSince.refl _
  | step hL hx hb hj _ ih => exact (h _ _ hL hx hb _ hj).trans ih

/-- **Old reach is kept** (track W28c; `UpP.reach`, `FrOff.reach`): every path through blocks made
since any `L` stays one. -/
def ReachK (g g' : Gen Map) : Prop := ∀ L x z, RSince g L x z → RSince g' L x z

theorem ReachK.refl (g : Gen Map) : ReachK g g := fun _ _ _ h => h

theorem ReachK.trans {a b c : Gen Map} (h1 : ReachK a b) (h2 : ReachK b c) : ReachK a c :=
  fun L x z h => h2 L x z (h1 L x z h)

/-- **A step that keeps the targets of every block below the old counter** keeps reach. -/
theorem ReachK.of_tgt {g g' : Gen Map} (hbo : g.bo ≤ g'.bo)
    (h : ∀ x b, x < g.bo → HoonMap.get g.blocks x = some b →
      ∃ b', HoonMap.get g'.blocks x = some b' ∧ ∀ j ∈ finJumps b.fin, ∃ j' ∈ finJumps b'.fin, j'.there = j.there) :
    ReachK g g' := fun L _ _ hp => RSince.lift (fun x b hL hx hb j hj => by
  obtain ⟨b', e', hj'⟩ := h x b hx hb
  obtain ⟨j', m', t'⟩ := hj' j hj
  exact t' ▸ RSince.step hL (Nat.lt_of_lt_of_le hx hbo) e' m' (RSince.refl _)) hp

/-- A step that keeps the end of every block below the old counter keeps reach. -/
theorem ReachK.of_fin {g g' : Gen Map} (hbo : g.bo ≤ g'.bo)
    (h : ∀ x b, x < g.bo → HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧ b'.fin = b.fin) :
    ReachK g g' :=
  ReachK.of_tgt hbo fun x b hx hb => by
    obtain ⟨b', e', f'⟩ := h x b hx hb
    exact ⟨b', e', fun j hj => ⟨j, by rw [f']; exact hj, rfl⟩⟩

/-- A step that keeps every block below the old counter keeps reach. -/
theorem ReachK.of_below {g g' : Gen Map} (hbo : g.bo ≤ g'.bo)
    (h : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) : ReachK g g' :=
  ReachK.of_fin hbo fun x b hx hb => ⟨b, by rw [h x hx]; exact hb, rfl⟩

/-- **The region of `x` from `L` has no hole** (track W28e): every label from `L` on that `x` reaches
through blocks made since `L` is made and has a block. -/
def HF (g : Gen Map) (L x : Nat) : Prop := ∀ y, RSince g L x y → L ≤ y → y < g.bo ∧ HasB g y

/-- **Hole-free reach does not grow** (track W28e; `UpP.old`, `FrOff.old`): from an old label whose
region from `L` has no hole, the region stays hole-free and reaches no old label it did not.  Every
step but those of a `+fork` entry has it (`+insert-hop` re-points an old block); the whole `+fork`
has it (`sr_forkL`). -/
def OldF (g g' : Gen Map) : Prop :=
  ∀ L x, x < g.bo → HF g L x → HF g' L x ∧ ∀ z, z < g.bo → RSince g' L x z → RSince g L x z

theorem OldF.refl (g : Gen Map) : OldF g g := fun _ _ _ h => ⟨h, fun _ _ p => p⟩

theorem OldF.trans {a b c : Gen Map} (h1 : OldF a b) (h2 : OldF b c) (hbo : a.bo ≤ b.bo) : OldF a c :=
  fun L x hx hf => by
    obtain ⟨f1, r1⟩ := h1 L x hx hf
    obtain ⟨f2, r2⟩ := h2 L x (Nat.lt_of_lt_of_le hx hbo) f1
    exact ⟨f2, fun z hz p => r1 z hz (r2 z (Nat.lt_of_lt_of_le hz hbo) p)⟩

/-- **A step whose old blocks jump only where they did** (a write at a hole, ops in front, a jump's
arguments) keeps hole-free reach: every path of a hole-free region is one of the old state. -/
theorem RSince.back {g g' : Gen Map}
    (h : ∀ x b, x < g.bo → HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧
      ∀ j' ∈ finJumps b'.fin, ∃ j ∈ finJumps b.fin, j.there = j'.there) {L x z : Nat} (hf : HF g L x)
    (p : RSince g' L x z) : RSince g L x z := by
  have key : ∀ y z, RSince g' L y z → RSince g L x y → RSince g L x z := by
    intro y z p
    induction p with
    | refl => exact id
    | step hL hy hb' hj _ ih =>
      intro hxy
      obtain ⟨ly, hyb⟩ := hf _ hxy hL
      obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp hyb
      obtain ⟨b1, e1, hs⟩ := h _ b ly eb
      rw [hb'] at e1
      cases e1
      obtain ⟨j0, hj0, e0⟩ := hs _ hj
      exact ih (hxy.trans (RSince.step hL ly eb hj0 (by rw [e0]; exact RSince.refl _)))
  exact key x z p (RSince.refl x)

theorem OldF.of_tgt {g g' : Gen Map} (hbo : g.bo ≤ g'.bo)
    (h : ∀ x b, x < g.bo → HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧
      ∀ j' ∈ finJumps b'.fin, ∃ j ∈ finJumps b.fin, j.there = j'.there) : OldF g g' := by
  intro L x hx hf
  refine ⟨fun y p hL => ?_, fun z _ p => RSince.back h hf p⟩
  obtain ⟨h1, h2⟩ := hf y (RSince.back h hf p) hL
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨b', e', -⟩ := h y b h1 eb
  exact ⟨Nat.lt_of_lt_of_le h1 hbo, by unfold HasB; rw [e']; rfl⟩

/-- A step that keeps the end of every block below the old counter keeps hole-free reach. -/
theorem OldF.of_fin {g g' : Gen Map} (hbo : g.bo ≤ g'.bo)
    (h : ∀ x b, x < g.bo → HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧ b'.fin = b.fin) :
    OldF g g' :=
  OldF.of_tgt hbo fun x b hx hb => by
    obtain ⟨b', e', f'⟩ := h x b hx hb
    exact ⟨b', e', fun j hj => ⟨j, by rw [← f']; exact hj, rfl⟩⟩

/-- A step that keeps every block below the old counter keeps hole-free reach. -/
theorem OldF.of_below {g g' : Gen Map} (hbo : g.bo ≤ g'.bo)
    (h : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) : OldF g g' :=
  OldF.of_fin hbo fun x b hx hb => ⟨b, by rw [h x hx]; exact hb, rfl⟩

/-- **A hole-free region is the same after a step that keeps every old block** (track W28f; all ends,
not only the old ones, as `OldF` has): `+emit`, `+set-tag`. -/
theorem RSince.back_below {g g' : Gen Map} (h : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x)
    {L x z : Nat} (hf : HF g L x) (p : RSince g' L x z) : RSince g L x z :=
  RSince.back (fun x b hx hb => ⟨b, by rw [h x hx]; exact hb, fun j hj => ⟨j, hj, rfl⟩⟩) hf p

/-- A path from below the bound stays where it is. -/
theorem RSince.stay {g : Gen Map} {L x z : Nat} (hx : x < L) (p : RSince g L x z) : z = x := by
  cases p with
  | refl => rfl
  | step hL => omega

/-- A path from a block that hops to `t`: it stays, or goes on from `t`. -/
theorem RSince.hop_inv {g : Gen Map} {L x z : Nat} {b : Blob} {t : Jmp} (hb : HoonMap.get g.blocks x = some b)
    (hf : b.fin = Termin.hop t) (p : RSince g L x z) : z = x ∨ RSince g L t.there z := by
  cases p with
  | refl => exact Or.inl rfl
  | step _ _ e hj p' =>
    rw [hb] at e; cases e
    rw [hf] at hj; simp only [finJumps, List.mem_singleton] at hj; subst hj
    exact Or.inr p'

/-- **The body frame of a step off a set `E` of labels** (track W26, W21 route (a); moved here from `RunTotalBody.lean` by track W27b): the label
counter grows, and an untagged block below the old label counter, off `E`, stays untagged and keeps
its body.  `FrOff` (the frame of `OkUp`) gives the rest of the block (parameters, end). -/
structure FrB (E : Nat → Prop) (g g' : Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  frm : ∀ x b, ¬ E x → x < g.bo → ¬ HasT g x → HoonMap.get g.blocks x = some b →
    ¬ HasT g' x ∧ ∃ b', HoonMap.get g'.blocks x = some b' ∧ b'.body = b.body

section Frame
variable {E E' : Nat → Prop} {g g1 g' : Gen Map}

theorem FrB.refl (E : Nat → Prop) (g : Gen Map) : FrB E g g :=
  ⟨Nat.le_refl _, fun _ b _ _ ht e => ⟨ht, b, e, rfl⟩⟩

/-- A frame off a set is a frame off any larger set. -/
theorem FrB.mono (h : FrB E g g') (hE : ∀ x, E x → E' x) : FrB E' g g' :=
  ⟨h.bo, fun x b hx => h.frm x b fun h' => hx (hE x h')⟩

/-- **Two steps**: the second off labels of the first's set or made by the first. -/
theorem FrB.trans (h1 : FrB E g g1) (h2 : FrB E' g1 g') (hE : ∀ x, E' x → x < g.bo → E x) : FrB E g g' :=
  ⟨Nat.le_trans h1.bo h2.bo, fun x b hx hlt ht e => by
    obtain ⟨ht1, b1, e1, bb1⟩ := h1.frm x b hx hlt ht e
    obtain ⟨ht2, b2, e2, bb2⟩ := h2.frm x b1 (fun h => hx (hE x h hlt)) (Nat.lt_of_lt_of_le hlt h1.bo) ht1 e1
    exact ⟨ht2, b2, e2, bb2.trans bb1⟩⟩

/-- **A label tagged before the step leaves the set**: the frame reads untagged blocks only. -/
theorem FrB.tagged (h : FrB (fun x => E x ∨ HasT g x) g g') : FrB E g g' :=
  ⟨h.bo, fun x b hx hlt ht e => h.frm x b (fun h' => h'.elim hx ht) hlt ht e⟩

/-- **A label not made before the step leaves the set**: the frame reads old blocks only. -/
theorem FrB.fresh (h : FrB (fun x => E x ∨ g.bo ≤ x) g g') : FrB E g g' :=
  ⟨h.bo, fun x b hx hlt ht e => h.frm x b (fun h' => h'.elim hx fun h'' => absurd hlt (Nat.not_lt.mpr h'')) hlt ht e⟩

/-- **A step that keeps the blocks and the tags below the old counter** has the frame off any set. -/
theorem FrB.of_get (hbo : g.bo ≤ g'.bo) (hb : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x)
    (ht : ∀ x, x < g.bo → HasT g' x → HasT g x) : FrB E g g' :=
  ⟨hbo, fun x b _ hlt hnt e => ⟨fun h => hnt (ht x hlt h), b, by rw [hb x hlt]; exact e, rfl⟩⟩

/-- A step that keeps the blocks, the tags and the label counter. -/
theorem FrB.of_eq (hbo : g'.bo = g.bo) (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags) : FrB E g g' :=
  FrB.of_get (Nat.le_of_eq hbo.symm) (fun x _ => by rw [hb]) (fun x _ h => by unfold HasT at h ⊢; rw [← ht]; exact h)

/-- **An empty body is kept along the frame**, at an untagged old label off its set. -/
theorem body_up (h : FrB E g g') {x : Nat} (hx : ¬ E x) (hlt : x < g.bo) (ht : ¬ HasT g x) (hb : HasB g x)
    {L : List Pole} (h0 : ∀ b, HoonMap.get g.blocks x = some b → b.body = L) :
    ∀ b', HoonMap.get g'.blocks x = some b' → b'.body = L := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨-, b1, e1, bb⟩ := h.frm x b hx hlt ht e
  intro b' e'
  rw [e1] at e'; cases e'
  rw [bb]; exact h0 b e

end Frame

/-! ## The primitives (partial correctness) -/

section Prim
variable {E : Nat → Prop} {g g' : Gen Map}

theorem frB_re {r : Nat} (h : (re : CM Map Nat) g = some (r, g')) : FrB E g g' := by
  simp only [re, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact FrB.of_eq rfl rfl rfl

theorem frB_oo {o : Nat} (h : (oo : CM Map Nat) g = some (o, g')) : FrB E g g' := by
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact FrB.of_get (Nat.le_succ _) (fun _ _ => rfl) fun _ _ h => h

/-- `+emit` writes at the label it makes. -/
theorem frB_emit {b : Blob} {o : Nat} (h : (emit b : CM Map Nat) g = some (o, g')) : FrB E g g' := by
  rw [emit_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine FrB.of_get (Nat.le_succ _) (fun x hx => ?_) fun _ _ h => h
  show HoonMap.get (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b) x = _
  split
  · rfl
  · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hx)]

/-- `+emir` at a label of the set, or at one with no block. -/
theorem frB_emir {o : Nat} {b : Blob} {u : Unit} (h : (emir o b : CM Map Unit) g = some (u, g'))
    (hE : E o ∨ ¬ HasB g o) : FrB E g g' := by
  simp only [emir, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  split
  · exact FrB.refl E g
  · refine ⟨Nat.le_refl _, fun x b0 hx hlt ht e => ⟨ht, ?_⟩⟩
    by_cases hxo : x = o
    · subst hxo
      rcases hE with hE | hE
      · exact absurd hE hx
      · exact absurd (by unfold HasB; rw [e]; rfl) hE
    · exact ⟨b0, by show HoonMap.get (HoonMap.put g.blocks o b) x = _; rw [HoonMap.get_put, if_neg hxo]; exact e, rfl⟩

/-- `+set-tag` at a label of the set, or at one with no block, or one not made yet. -/
theorem frB_setTag {o : Nat} {region : List Nat} {u : Unit} (h : (setTag o region : CM Map Unit) g = some (u, g'))
    (hE : E o ∨ ¬ HasB g o ∨ g.bo ≤ o) : FrB E g g' := by
  simp only [setTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  split
  · exact FrB.refl E g
  · refine ⟨Nat.le_refl _, fun x b0 hx hlt ht e => ⟨fun h' => ?_, b0, e, rfl⟩⟩
    unfold HasT at h' ht
    simp only [HoonMap.get_put] at h'
    split at h'
    · rename_i hxo
      subst hxo
      rcases hE with hE | hE | hE
      · exact hx hE
      · exact hE (by unfold HasB; rw [e]; rfl)
      · exact absurd hlt (Nat.not_lt.mpr hE)
    · exact ht h'

/-- `+proxy` writes no block and no tag. -/
theorem frB_proxy {r o p : Nat} (h : (proxy r o : CM Map Nat) g = some (p, g')) : FrB E g g' := by
  by_cases hd : g.drop = true
  · simp only [proxy, hd, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact FrB.of_eq rfl rfl rfl
  · simp only [proxy, hd, Bool.false_eq_true, if_false] at h
    obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact FrB.of_eq rfl rfl rfl

/-- `+add-ops` at a label of the set, or at a tagged one, or at one not made yet. -/
theorem frB_addOps {o : Nat} {ops : List Pole} {u : Unit} (h : addOps o ops g = some (u, g'))
    (hE : E o ∨ HasT g o ∨ g.bo ≤ o) : FrB E g g' := by
  unfold addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h; cases h; exact FrB.refl E g
  · rw [if_neg hd] at h
    obtain ⟨b, eb, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨Nat.le_refl _, fun x b0 hx hlt ht e0 => ⟨ht, ?_⟩⟩
    by_cases hxo : x = o
    · subst hxo
      rcases hE with hE | hE | hE
      · exact absurd hE hx
      · exact absurd hE ht
      · exact absurd hlt (Nat.not_lt.mpr hE)
    · exact ⟨b0, by show HoonMap.get (HoonMap.put g.blocks o _) x = _; rw [HoonMap.get_put, if_neg hxo]; exact e0, rfl⟩

end Prim

/-! ## Steps with the body frame (track W27b) -/

/-- **Every run of `m` has the body frame off `E`** (track W27b): partial correctness, with no
precondition; `E` holds the labels where `m` may write an untagged old body. -/
def FB {α : Type} (E : Nat → Prop) (m : CM Map α) : Prop := ∀ g x g', m g = some (x, g') → FrB E g g'

namespace FB
variable {E E' : Nat → Prop}

theorem mono {α : Type} {m : CM Map α} (h : FB E m) (hE : ∀ x, E x → E' x) : FB E' m :=
  fun g x g' e => (h g x g' e).mono hE

theorem pure' {α : Type} (a : α) : FB E (pure a : CM Map α) := fun g x g' e => by
  cases e; exact FrB.refl E g

theorem fail {α : Type} : FB E (fun _ => Option.none : CM Map α) := fun _ _ _ e => by cases e

/-- **A step, then a step off labels of `E` or made by the first.** -/
theorem bindF {α β : Type} {m : CM Map α} {f : α → CM Map β} {E' : α → Nat → Prop} (hm : FB E m)
    (hf : ∀ a, FB (E' a) (f a)) (hE : ∀ g a g1, m g = some (a, g1) → ∀ y, E' a y → y < g.bo → E y) :
    FB E (m >>= f) := fun g x g' e => by
  obtain ⟨a, g1, h1, h2⟩ := bind_some e
  exact (hm g a g1 h1).trans (hf a g1 x g' h2) (hE g a g1 h1)

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : FB E m) (hf : ∀ a, FB E (f a)) :
    FB E (m >>= f) := bindF (E' := fun _ => E) hm hf fun _ _ _ _ _ h _ => h

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : FB E a) (hb : FB E b) :
    FB E (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem re' : FB E (re : CM Map Nat) := fun _ _ _ e => frB_re e
theorem oo' : FB E (oo : CM Map Nat) := fun _ _ _ e => frB_oo e
theorem emit' (b : Blob) : FB E (emit b : CM Map Nat) := fun _ _ _ e => frB_emit e
theorem proxy' (r o : Nat) : FB E (proxy r o : CM Map Nat) := fun _ _ _ e => frB_proxy e

theorem addOps' {o : Nat} (ops : List Pole) (ho : E o) : FB E (addOps o ops : CM Map Unit) :=
  fun _ _ _ e => frB_addOps e (Or.inl ho)

theorem emir' {o : Nat} (b : Blob) (ho : E o) : FB E (emir o b : CM Map Unit) :=
  fun _ _ _ e => frB_emir e (Or.inl ho)

theorem setTag' {o : Nat} (region : List Nat) (ho : E o) : FB E (setTag o region : CM Map Unit) :=
  fun _ _ _ e => frB_setTag e (Or.inl ho)

theorem get' : FB E (get : CM Map (Gen Map)) := fun g x g' e => by
  have e' : some (g, g) = some (x, g') := e
  cases e'; exact FrB.refl E g

theorem liftO' {α : Type} (x : Option α) : FB E (liftO x : CM Map α) := fun g a g' e => by
  obtain ⟨b, -, e'⟩ := Option.map_eq_some_iff.mp e
  cases e'; exact FrB.refl E g

theorem idM' : FB E (idM : CM Map Nat) := fun g x g' e => by
  cases e; exact FrB.of_eq rfl rfl rfl

theorem freshId' : FB E (freshId : CM Map Nat) := fun g x g' e => by
  cases e; exact FrB.of_eq rfl rfl rfl

theorem crash {α : Type} : FB E (crashM : CM Map α) := fun _ _ _ e => by simp [crashM] at e

/-- A step that keeps the blocks, the tags and the label counter. -/
theorem of_eq {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags) : FB E m :=
  fun g x g' e => by obtain ⟨a, b, c⟩ := h g x g' e; exact FrB.of_eq a b c

end FB

/-- One step of the tactic `fbb`. -/
macro "fbb_step" : tactic => `(tactic| first
  | exact FB.pure' _ | exact FB.re' | exact FB.oo' | exact FB.emit' _ | exact FB.proxy' _ _ | exact FB.get'
  | exact FB.liftO' _ | exact FB.idM' | exact FB.freshId' | exact FB.fail | exact FB.crash
  | exact FB.addOps' _ rfl | exact FB.addOps' _ (Or.inl rfl) | exact FB.setTag' _ rfl
  | apply FB.bind' | apply FB.ite' | split | intro _)

/-- Prove `FB` of a computation built from the primitives (`+add-ops` at the label of the set). -/
macro "fbb" : tactic => `(tactic| repeat fbb_step)

namespace FB
variable {E : Nat → Prop}

/-- **`+oo`, then a step off its label** (a label made by the step). -/
theorem ooF {β : Type} {f : Nat → CM Map β} (hf : ∀ o, FB (fun y => E y ∨ y = o) (f o)) : FB E (oo >>= f) :=
  bindF oo' hf fun g a g1 e y hy hlt => by
    simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hy.resolve_right (Nat.ne_of_lt hlt)

/-- **`+emit`, then a step off its label.** -/
theorem emitF {β : Type} {b : Blob} {f : Nat → CM Map β} (hf : ∀ o, FB (fun y => E y ∨ y = o) (f o)) :
    FB E (emit b >>= f) :=
  bindF (emit' b) hf fun g a g1 e y hy hlt => by
    rw [emit_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hy.resolve_right (Nat.ne_of_lt hlt)

/-- `+copy-tag` at labels of the set. -/
theorem copyTag' {frm : Nat} {tos : List Nat} (h : ∀ t ∈ tos, E t) : FB E (copyTag frm tos : CM Map Unit) :=
  fun g x g' e => by
    unfold copyTag at e
    split at e
    · cases e; exact FrB.refl E g
    · obtain ⟨rg, -, e'⟩ := Option.map_eq_some_iff.mp e
      cases e'
      refine ⟨Nat.le_refl _, fun y b hy _ ht eb => ⟨fun h' => ht ?_, b, eb, rfl⟩⟩
      unfold HasT at h' ⊢
      have key : ∀ (l : List Nat) (m : Map (List Nat)), (∀ t ∈ l, t ≠ y) →
          HoonMap.get (l.foldl (fun m o => HoonMap.put m o rg) m) y = HoonMap.get m y := by
        intro l
        induction l with
        | nil => intro m _; rfl
        | cons t l ih =>
          intro m hl
          simp only [List.foldl_cons]
          rw [ih _ fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'), HoonMap.get_put,
            if_neg (Ne.symm (hl t List.mem_cons_self))]
      rw [key tos g.tags fun t ht e => hy (by rw [← e]; exact h t ht)] at h'
      exact h'

/-- `+insert-hop` at labels of the set. -/
theorem insertHop' {a o1 o2 : Nat} (ha : E a) (h2 : E o2) : FB E (insertHop a o1 o2 : CM Map Unit) :=
  fun g x g' e => by
    unfold insertHop at e
    split at e
    · cases e; exact FrB.refl E g
    · obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.mp e
      split at e
      · split at e
        · cases e
        · cases e
          refine ⟨Nat.le_refl _, fun y b0 hy _ ht e0 => ⟨ht, b0, ?_, rfl⟩⟩
          show HoonMap.get (HoonMap.put (HoonMap.put g.blocks o2 _) a _) y = _
          rw [HoonMap.get_put, if_neg (fun h => hy (by rw [h]; exact ha)), HoonMap.get_put,
            if_neg (fun h => hy (by rw [h]; exact h2))]
          exact e0
      · cases e

/-- `~(jab by blocks)` with a gate that keeps the body. -/
theorem jabBlock' {o : Nat} {f : Blob → Option Blob} (hf : ∀ b b', f b = some b' → b'.body = b.body) :
    FB E (jabBlock o f : CM Map Unit) := fun g x g' e => by
  unfold jabBlock at e
  obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', fb, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  refine ⟨Nat.le_refl _, fun y b0 hy _ ht e0 => ⟨ht, ?_⟩⟩
  show ∃ b1, HoonMap.get (HoonMap.put g.blocks o b') y = some b1 ∧ _
  rw [HoonMap.get_put]
  split
  · rename_i h; subst h; rw [eb] at e0; cases e0; exact ⟨b', rfl, hf _ _ fb⟩
  · exact ⟨b0, e0, rfl⟩

theorem foldlM' {α β : Type} {f : α → β → CM Map α} (hf : ∀ a b, FB E (f a b)) :
    ∀ (l : List β) (a : α), FB E (l.foldlM f a : CM Map α)
  | [], a => pure' a
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact bind' (hf a b) fun a' => foldlM' hf l a'

end FB

/-! ## The block graph (what `+to-straight` asks of the blocks, `StraightTotal.lean`) -/

/-- Whether a terminator is `%lti` (no block of `+comp` is one: `+chase-fin` crashes on it). -/
def isLti : Termin → Bool
  | Termin.lti _ _ _ _ => true
  | _ => false

/-- **A block the final pass can take, at a state**: its end is no `%lti`, and each label the end
leads to is made (at least `1`, below the label counter) and, if the jump has arguments, has a block
with parameters. -/
def BlkG (g : Gen Map) (b : Blob) : Prop :=
  isLti b.fin = false ∧ ∀ j ∈ finTs b.fin, 1 ≤ j.there ∧ j.there < g.bo ∧
    (j.args ≠ [] → ∃ b', HoonMap.get g.blocks j.there = some b' ∧ b'.par ≠ [])

/-- **The block graph of a state, the part that every step of the run keeps by itself** (also in
the middle of `+fork`): the label counter is at least `1`, and every block is at a made label and is
`BlkG`.  What `+to-straight` asks beyond it (every made label has a block, the chains of passed
blocks end) is NOT here: it fails in the middle of `+fork` (README Gaps 34). -/
structure BG (g : Gen Map) : Prop where
  bo : 1 ≤ g.bo
  blk : ∀ o b, HoonMap.get g.blocks o = some b → 1 ≤ o ∧ o < g.bo ∧ BlkG g b

/-- **The frame of a step off a set `E` of labels** (track W20): the label counter and the blocks
grow, and an untagged block below the old label counter, off `E`, stays untagged, keeps its
parameters and its end, and its body only gains ops in front.  Every `Up` step has it off the empty
set (`UpP.frOff`); the thread of `+sect` has it off its three labels (`sect_ret`). -/
structure FrOff (E : Nat → Prop) (g g' : Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  blocks : ∀ o, HasB g o → HasB g' o
  frm : ∀ x b, ¬ E x → x < g.bo → ¬ HasT g x → HoonMap.get g.blocks x = some b → ¬ HasT g' x ∧
    ∃ b' ops, HoonMap.get g'.blocks x = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin ∧ b'.body = ops ++ b.body
  /-- (track W21) the register counter grows: the soft run's sources of `req` stay below it. -/
  re : g.re ≤ g'.re
  /-- (track W27) a label some block leads to stays one (`UpP.into`). -/
  into : ∀ x, Into g x → Into g' x
  /-- (track W28c) old reach is kept (`UpP.reach`). -/
  reach : ReachK g g'
  /-- (track W28e) hole-free reach does not grow (`UpP.old`), under the block graph. -/
  old : BG g → OldF g g'
  /-- (track W28f) the block graph is kept (`UpP.gr`): the soft run's invariant carries it, for `old`. -/
  gr : BG g → BG g'

/-- (track W27c) A frame off a set is one off a bigger set. -/
theorem FrOff.mono {E E' : Nat → Prop} {g g' : Gen Map} (h : FrOff E g g') (hE : ∀ x, E x → E' x) : FrOff E' g g' :=
  ⟨h.bo, h.blocks, fun x b hx => h.frm x b fun h' => hx (hE x h'), h.re, h.into, h.reach, h.old, h.gr⟩

/-- **A state with a `Gen` part** (track W10): what `Post` / `RunT` read of the state of a run.
`Gen Map` is its own (`Comp.Gen`), `GenSf Map` (the soft run's) has `.g`.  `ok A` (track L1) is
what the state must meet beside its `Gen` part for the run to return: nothing at `Gen` (`True`),
at `GenSf` the facts of every soft entry (`SoftHeads`, `RunTotalSoft.lean`).  Track W20: `ok` is
taken off a set `A` of labels below the label counter that no label the invariant reads is (at
`GenSf`, the soft labels of the entries): `A` shrinks with `ok_mono`, and grows by the labels a
lifted step makes (`OkUp`).  A run from a state with `ok A` ends with `ok A`: the labels it adds are
new.  The `%6` runs its branches off the labels it made before them, so the thread of `+sect`,
which writes three of them, keeps `ok`. -/
class HasGen (σ : Type) (Map : outParam (Type → Type)) where
  gen : σ → Gen Map
  ok : (Nat → Prop) → σ → Prop
  ok_mono : ∀ {A B : Nat → Prop} {s : σ}, ok A s → (∀ x, B x → A x) → ok B s

instance instHasGenGen : HasGen (Gen Map) Map :=
  ⟨fun g => g, fun _ _ => True, fun _ _ => trivial⟩

/-- The `Gen` part of a `Gen` is itself (for `omega` at the instance `σ := Gen Map`). -/
@[simp] theorem hasGen_gen (g : Gen Map) : HasGen.gen g = g := rfl

/-- A `Gen` is `ok`. -/
theorem hasGen_ok (Δ : Nat → Prop) (g : Gen Map) : HasGen.ok Δ g := trivial

/-- The set `A` and the labels from `lo` below `hi`. -/
def AddL (A : Nat → Prop) (lo hi : Nat) (x : Nat) : Prop := A x ∨ (lo ≤ x ∧ x < hi)

/-- **`ok` passes from `s` to `s'` along the step `m`** off any set `A` along a frame off a part `E`
of `A` (track L1; track W20: the frame, off `E`, in place of the blocks), and off the labels the step
made too (a lift makes no label the invariant reads).  Track W27b / W27c: and along the BODY frame
`FrB` of the run of `m` from `s` to `s'`, off `E` and the labels tagged at `s` (from the step's `FB`,
partial correctness, at `OkUp.up` / `OkUp.grow`; or from the run itself, `frB_copyAll`): a soft
`last` is untagged and off `A`, so the soft run keeps its empty body. -/
def OkUp {σ : Type} [HasGen σ Map] {α : Type} (m : CM Map α) (s s' : σ) : Prop :=
  ∀ {A E : Nat → Prop}, HasGen.ok A s → (∀ x, E x → A x) → FrOff E (HasGen.gen s) (HasGen.gen s') →
    (∀ x, m (HasGen.gen s) = some (x, HasGen.gen s') →
      FrB (fun x => E x ∨ HasT (HasGen.gen s) x) (HasGen.gen s) (HasGen.gen s')) →
    HasGen.ok (AddL A (HasGen.gen s).bo (HasGen.gen s').bo) s'

/-- `OkUp` along a frame off nothing, off the labels the step made (track W27c: the step writes
bodies only at labels of `A` or tagged at `s`). -/
theorem OkUp.grow {σ : Type} [HasGen σ Map] {α : Type} {m : CM Map α} {s s' : σ} (t : OkUp m s s') {A : Nat → Prop}
    (k : HasGen.ok A s) (f : FrOff (fun _ => False) (HasGen.gen s) (HasGen.gen s'))
    (fb : FB (fun x => A x ∨ HasT (HasGen.gen s) x) m) :
    HasGen.ok (AddL A (HasGen.gen s).bo (HasGen.gen s').bo) s' :=
  t k (fun _ h => h) (f.mono fun _ h => h.elim) fun x e => fb _ x _ e

/-- Two growths of the set by labels made one after the other. -/
theorem ok_addL_trans {σ : Type} [HasGen σ Map] {s : σ} {A : Nat → Prop} {a b c : Nat} (hab : a ≤ b)
    (k : HasGen.ok (AddL (AddL A a b) b c) s) : HasGen.ok (AddL A a c) s :=
  HasGen.ok_mono k fun x h => h.elim (fun h => Or.inl (Or.inl h)) fun h =>
    if hb : x < b then Or.inl (Or.inr ⟨h.1, hb⟩) else Or.inr ⟨by omega, h.2⟩

/-- `OkUp` along a frame off nothing (track W27c: the step writes bodies only at labels of `A` or
tagged at `s`). -/
theorem OkUp.up {σ : Type} [HasGen σ Map] {α : Type} {m : CM Map α} {s s' : σ} (t : OkUp m s s') {A : Nat → Prop}
    (k : HasGen.ok A s) (f : FrOff (fun _ => False) (HasGen.gen s) (HasGen.gen s'))
    (fb : FB (fun x => A x ∨ HasT (HasGen.gen s) x) m) : HasGen.ok A s' :=
  HasGen.ok_mono (t.grow k f fb) fun _ => Or.inl

/-- **A lift of `CM` that returns where its step returns** (track W10): a `CM` step that returns
from the `Gen` part returns lifted, with the same facts of the new `Gen` part, and `ok` passes
along the frame (`OkUp`, track L1: the lift keeps what is not the `Gen` part; track W27b: and along
the step's body frame).  `liftRet_id` (`CM` itself); `liftRet_liftS` (`liftS` into `CMS`,
`RunTotalSoft.lean`). -/
def LiftRet {σ : Type} [HasGen σ Map] (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) : Prop :=
  ∀ {α : Type} {m : CM Map α} {s : σ} {Q : α → Gen Map → Prop}, Ret m (HasGen.gen s) Q →
    Ret (lf m) s fun x s' => Q x (HasGen.gen s') ∧ OkUp m s s'

theorem liftRet_id : LiftRet (Map := Map) (σ := Gen Map) (fun m => m) :=
  fun h => h.mono fun _ _ q => ⟨q, fun _ _ _ _ => trivial⟩

/-- A lifted step's own facts, without `ok`. -/
theorem LiftRet.q {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl : LiftRet lf)
    {α : Type} {m : CM Map α} {s : σ} {Q : α → Gen Map → Prop} (h : Ret m (HasGen.gen s) Q) :
    Ret (lf m) s fun x s' => Q x (HasGen.gen s') := (hl h).mono fun _ _ q => q.1

/-- A lifted step's facts, with `ok` where the state was `ok` and the step has the frame (track
W27b: and the body frame off the labels of `A` and those tagged at `s`). -/
theorem LiftRet.ok {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl : LiftRet lf)
    {α : Type} {m : CM Map α} {s : σ} {Q : α → Gen Map → Prop} (h : Ret m (HasGen.gen s) Q) {A : Nat → Prop}
    (hok : HasGen.ok A s) (hb : ∀ x g', Q x g' → FrOff (fun _ => False) (HasGen.gen s) g')
    (fb : FB (fun x => A x ∨ HasT (HasGen.gen s) x) m) :
    Ret (lf m) s fun x s' => Q x (HasGen.gen s') ∧ HasGen.ok A s' :=
  (hl h).mono fun x _ q => ⟨q.1, OkUp.up q.2 hok (hb x _ q.1) fb⟩

theorem ret_re (g : Gen Map) : Ret (re : CM Map Nat) g fun r g' => r = g.re ∧ g' = { g with re := g.re + 1 } :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- A fresh register keeps the blocks. -/
theorem re_blocks {g g' : Gen Map} {r : Nat} (e : (re : CM Map Nat) g = some (r, g')) : g'.blocks = g.blocks := by
  cases e; rfl

theorem ret_get (g : Gen Map) : Ret (get : CM Map (Gen Map)) g fun x g' => x = g ∧ g' = g := ⟨_, _, rfl, rfl, rfl⟩

/-! ## The state grows (`HasB`, block `o` is there, is above `HasGen`) -/

/-- Block `o` has no parameter and ends in a `%hop` (what `+insert-hop` asks of a lazy block). -/
def HopB (g : Gen Map) (o : Nat) : Prop :=
  ∃ b, HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ ∃ t, b.fin = Termin.hop t

/-- Block `o` ends in a `%hop` to block `t` (what `+sect`'s thread asks of the two ends of the
branches). -/
def HopTo (g : Gen Map) (o t : Nat) : Prop :=
  ∃ b, HoonMap.get g.blocks o = some b ∧ ∃ j, b.fin = Termin.hop j ∧ j.there = t

/-- Where block `o` of `g` hops, block `o` of `g'` hops. -/
def SameB (g g' : Gen Map) (o : Nat) : Prop := ∀ t, HopTo g o t → HopTo g' o t

/-- **Every block and every tag is at a label that is made** (below the label counter). -/
def Below (g : Gen Map) : Prop := ∀ o, HasB g o ∨ HasT g o → o < g.bo


/-- **What `+emit` asks of a new block** for `BG`: no `%lti`, and each jump leads to a block that
is there, or at least to a made label, and has no argument unless that block has parameters. -/
def BlkN (g : Gen Map) (b : Blob) : Prop :=
  isLti b.fin = false ∧ ∀ j ∈ finTs b.fin, (HasB g j.there ∨ (1 ≤ j.there ∧ j.there < g.bo)) ∧
    (j.args ≠ [] → ∃ b', HoonMap.get g.blocks j.there = some b' ∧ b'.par ≠ []) ∧
    ∀ r, some r ∈ j.args → r < g.re

theorem blkN_nil {g : Gen Map} {b : Blob} (hl : isLti b.fin = false) (h : finTs b.fin = []) : BlkN g b :=
  ⟨hl, fun j hj => by rw [h] at hj; cases hj⟩

/-- A hop with no argument to a block that is there or to a made label. -/
theorem blkN_hopR {g : Gen Map} {par : List Nat} {body : List Pole} {th : Jmp} (ha : th.args = [])
    (hb : HasB g th.there ∨ (1 ≤ th.there ∧ th.there < g.bo)) : BlkN g ⟨par, body, Termin.hop th⟩ :=
  ⟨rfl, fun j hj => by
    have : j = th := by simpa [finTs, finJumps] using hj
    subst this; exact ⟨hb, fun hne => absurd ha hne, fun r hr => by rw [ha] at hr; cases hr⟩⟩

theorem blkN_hop {g : Gen Map} {par : List Nat} {body : List Pole} {th : Jmp} (ha : th.args = [])
    (hb : HasB g th.there) : BlkN g ⟨par, body, Termin.hop th⟩ := blkN_hopR ha (Or.inl hb)

/-- A hop with arguments to a block with parameters (track W28: the arguments below `re`). -/
theorem blkN_hopP {g : Gen Map} {par : List Nat} {body : List Pole} {th : Jmp} {b' : Blob}
    (e : HoonMap.get g.blocks th.there = some b') (hp : b'.par ≠ []) (hr : ∀ r, some r ∈ th.args → r < g.re) :
    BlkN g ⟨par, body, Termin.hop th⟩ :=
  ⟨rfl, fun j hj => by
    have : j = th := by simpa [finTs, finJumps] using hj
    subst this; exact ⟨Or.inl (by unfold HasB; rw [e]; rfl), fun _ => ⟨b', e, hp⟩, hr⟩⟩

/-- `%bom` with a block that is there, or none. -/
theorem blkN_bom {g : Gen Map} {par : List Nat} {body : List Pole} {miss : Option Nat}
    (hm : ∀ x, miss = some x → HasB g x) : BlkN g ⟨par, body, Termin.bom miss⟩ := by
  cases miss with
  | none => exact blkN_nil rfl rfl
  | some x =>
    refine ⟨rfl, fun j hj => ?_⟩
    have : j = ⟨[], x⟩ := by simpa [finTs] using hj
    subst this
    exact ⟨Or.inl (hm x rfl), fun hne => absurd rfl hne, fun r hr => by cases hr⟩

/-- An end with two jumps with no argument, each to a block that is there or to a made label. -/
theorem blkN_twoR {g : Gen Map} {par : List Nat} {body : List Pole} {fin : Termin} {z o : Jmp}
    (hl : isLti fin = false) (hf : finTs fin = [z, o]) (za : z.args = [])
    (zb : HasB g z.there ∨ (1 ≤ z.there ∧ z.there < g.bo)) (oa : o.args = [])
    (ob : HasB g o.there ∨ (1 ≤ o.there ∧ o.there < g.bo)) : BlkN g ⟨par, body, fin⟩ :=
  ⟨hl, fun j hj => by
    rw [show (⟨par, body, fin⟩ : Blob).fin = fin from rfl, hf] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨zb, fun hne => absurd za hne, fun r hr => by rw [za] at hr; cases hr⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨ob, fun hne => absurd oa hne, fun r hr => by rw [oa] at hr; cases hr⟩
      · cases hj⟩

theorem blkN_two {g : Gen Map} {par : List Nat} {body : List Pole} {fin : Termin} {z o : Jmp}
    (hl : isLti fin = false) (hf : finTs fin = [z, o]) (za : z.args = []) (zb : HasB g z.there)
    (oa : o.args = []) (ob : HasB g o.there) : BlkN g ⟨par, body, fin⟩ :=
  blkN_twoR hl hf za (Or.inl zb) oa (Or.inl ob)

/-- `BlkG` at a later state: the label counter did not fall and a block with parameters kept some. -/
theorem BlkG.mono {g g' : Gen Map} {b : Blob} (h : BlkG g b) (hbo : g.bo ≤ g'.bo)
    (hpar : ∀ t b0, HoonMap.get g.blocks t = some b0 → b0.par ≠ [] →
      ∃ b1, HoonMap.get g'.blocks t = some b1 ∧ b1.par ≠ []) : BlkG g' b :=
  ⟨h.1, fun j hj => by
    obtain ⟨j1, j2, ja⟩ := h.2 j hj
    exact ⟨j1, Nat.lt_of_lt_of_le j2 hbo, fun hne => by
      obtain ⟨b0, e0, p0⟩ := ja hne
      exact hpar _ b0 e0 p0⟩⟩

/-- `BlkN` of a block whose end has no jump. -/
macro "blk" : tactic => `(tactic| first | exact blkN_nil rfl rfl | skip)

/-- `BG` reads only the label counter and the blocks (track W28f). -/
theorem BG.congr {g g' : Gen Map} (hb : g'.blocks = g.blocks) (ho : g'.bo = g.bo) (h : BG g) : BG g' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [ho]; exact h1, fun o b e => ?_⟩
  rw [hb] at e
  obtain ⟨a1, a2, a3, a4⟩ := h2 o b e
  refine ⟨a1, by rw [ho]; exact a2, a3, fun j hj => ?_⟩
  obtain ⟨c1, c2, c3⟩ := a4 j hj
  exact ⟨c1, by rw [ho]; exact c2, fun ha => by rw [hb]; exact c3 ha⟩

/-- **The one step lemma of `BG`**: the label counter does not fall, a block with parameters keeps
some, and each block of the new state has the end of the old block at its label or is `BlkG` at a
made label. -/
theorem BG.step {g g' : Gen Map} (h : BG g) (hbo : g.bo ≤ g'.bo)
    (hpar : ∀ t b0, HoonMap.get g.blocks t = some b0 → b0.par ≠ [] →
      ∃ b1, HoonMap.get g'.blocks t = some b1 ∧ b1.par ≠ [])
    (hblk : ∀ o b', HoonMap.get g'.blocks o = some b' →
      (∃ b, HoonMap.get g.blocks o = some b ∧ b'.fin = b.fin) ∨ (1 ≤ o ∧ o < g'.bo ∧ BlkG g' b')) : BG g' := by
  refine ⟨Nat.le_trans h.bo hbo, fun o b' hb' => ?_⟩
  rcases hblk o b' hb' with ⟨b, hb, hf⟩ | h'
  · obtain ⟨l1, l2, hg⟩ := h.blk o b hb
    have hg' := hg.mono hbo hpar
    exact ⟨l1, Nat.lt_of_lt_of_le l2 hbo, by unfold BlkG at hg' ⊢; rw [hf]; exact hg'⟩
  · exact h'

/-- A step that keeps, of every block, the parameters and the end, and makes no block. -/
theorem BG.body {g g' : Gen Map} (h : BG g) (hbo : g.bo ≤ g'.bo)
    (hs : ∀ o b, HoonMap.get g.blocks o = some b → ∃ b', HoonMap.get g'.blocks o = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin)
    (hn : ∀ o, HasB g' o → HasB g o) : BG g' :=
  h.step hbo (fun t b0 e0 p0 => by
      obtain ⟨b1, e1, p1, -⟩ := hs t b0 e0
      exact ⟨b1, e1, by rw [p1]; exact p0⟩)
    (fun o b' hb' => by
      obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp (hn o (by unfold HasB; rw [hb']; rfl))
      obtain ⟨b1, e1, -, f1⟩ := hs o b eb
      rw [hb'] at e1
      cases e1
      exact Or.inl ⟨b, eb, f1⟩)

/-- A block put at a made label that had none. -/
theorem BG.put_hole {g : Gen Map} (h : BG g) {o : Nat} {b : Blob} (hn : ¬ HasB g o) (lo : o < g.bo) (h1 : 1 ≤ o)
    (hb : BlkG g b) : BG { g with blocks := HoonMap.put g.blocks o b } := by
  have hpar : ∀ t b0, HoonMap.get g.blocks t = some b0 → b0.par ≠ [] →
      ∃ b1, HoonMap.get (HoonMap.put g.blocks o b) t = some b1 ∧ b1.par ≠ [] := fun t b0 e0 p0 =>
    ⟨b0, by
      rw [HoonMap.get_put, if_neg (fun e => hn (by unfold HasB; rw [← e, e0]; rfl))]; exact e0, p0⟩
  refine h.step (Nat.le_refl _) hpar (fun o' b' hb' => ?_)
  simp only [HoonMap.get_put] at hb'
  split at hb'
  · rename_i e
    cases hb'
    exact Or.inr ⟨by rw [e]; exact h1, by rw [e]; exact lo, hb.mono (Nat.le_refl _) hpar⟩
  · exact Or.inl ⟨b', hb', rfl⟩

/-- A block replaced by one that is `BlkG` and has parameters if the old one had. -/
theorem BG.put_blk {g : Gen Map} (h : BG g) {o : Nat} {b b' : Blob} (e : HoonMap.get g.blocks o = some b)
    (hp : b.par ≠ [] → b'.par ≠ []) (hb : BlkG g b') : BG { g with blocks := HoonMap.put g.blocks o b' } := by
  have hpar : ∀ t b0, HoonMap.get g.blocks t = some b0 → b0.par ≠ [] →
      ∃ b1, HoonMap.get (HoonMap.put g.blocks o b') t = some b1 ∧ b1.par ≠ [] := fun t b0 e0 p0 => by
    rw [HoonMap.get_put]
    split
    · rename_i et
      rw [et, e] at e0
      cases e0
      exact ⟨b', rfl, hp p0⟩
    · exact ⟨b0, e0, p0⟩
  refine h.step (Nat.le_refl _) hpar (fun o' b'' hb' => ?_)
  simp only [HoonMap.get_put] at hb'
  split at hb'
  · rename_i e'
    cases hb'
    exact Or.inr ⟨by rw [e']; exact (h.blk o b e).1, by rw [e']; exact (h.blk o b e).2.1, hb.mono (Nat.le_refl _) hpar⟩
  · exact Or.inl ⟨b'', hb', rfl⟩

/-- `+emit` of a block with `BlkN`. -/
theorem BG.emit {g : Gen Map} (h : BG g) {b : Blob} (hb : BlkN g b) (hd : g.drop = false) : BG (g.emitted b) := by
  have eg : ∀ o, HoonMap.get (g.emitted b).blocks o = if o = g.bo then some b else HoonMap.get g.blocks o :=
    fun o => by simp only [Gen.emitted, hd, Bool.false_eq_true, if_false, HoonMap.get_put]
  have old : ∀ t b0, HoonMap.get g.blocks t = some b0 → HoonMap.get (g.emitted b).blocks t = some b0 :=
    fun t b0 e0 => by rw [eg, if_neg (Nat.ne_of_lt (h.blk t b0 e0).2.1)]; exact e0
  refine h.step (Nat.le_succ _) (fun t b0 e0 p0 => ⟨b0, old t b0 e0, p0⟩) (fun o b' hb' => ?_)
  rw [eg] at hb'
  by_cases e : o = g.bo
  · rw [if_pos e] at hb'
    cases hb'
    refine Or.inr ⟨by rw [e]; exact h.bo, by rw [e]; exact Nat.lt_succ_self _, hb.1, fun j hj => ?_⟩
    obtain ⟨jb, ja, -⟩ := hb.2 j hj
    have rng : 1 ≤ j.there ∧ j.there < g.bo := by
      rcases jb with jb | jb
      · obtain ⟨b0, e0⟩ := Option.isSome_iff_exists.mp jb
        exact ⟨(h.blk _ b0 e0).1, (h.blk _ b0 e0).2.1⟩
      · exact jb
    exact ⟨rng.1, Nat.lt_succ_of_lt rng.2, fun hne => by
      obtain ⟨b0, e0, p0⟩ := ja hne
      exact ⟨b0, old _ b0 e0, p0⟩⟩
  · rw [if_neg e] at hb'
    exact Or.inl ⟨b', hb', rfl⟩

/-! ## The complete graph (what `+to-straight` asks beyond `BG`) -/

/-- **Every made label has a block.**  With `BG` (every jump to a made label) it gives that every
jump's block is there.  `+oo` breaks it until the label is filled (`+fork`). -/
def Full (g : Gen Map) : Prop := ∀ o, 1 ≤ o → o < g.bo → HasB g o

/-- **The chains of passed blocks end.** -/
def ChainsEnd (bl : Map Blob) : Prop := ∀ x, Acc (fun t o => Byp bl o t) x

/-- **The complete graph**: every made label has a block and the chains of passed blocks end.  The
field `gx` of `Up` at its default parameter keeps it; the steps of `+fork` between `+oo` and the
fill of the label do not, and run on `Up g g' NoG`. -/
def GX (g : Gen Map) : Prop := Full g ∧ ChainsEnd g.blocks

/-- Some state has the complete graph (track W28e: the auto-parameter of `UpP.frOff` at `GX`). -/
theorem gx_ex : ∃ g : Gen Map, GX g :=
  ⟨⟨0, 1, 0, false, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩, fun o o1 lo => by simp at lo; omega,
    fun x => Acc.intro x fun y hy => by
      obtain ⟨j, ej, -⟩ := hy
      simp [HoonMap.get_empty] at ej⟩

/-- No condition (the parameter of `Up` inside `+fork`). -/
def NoG : Gen Map → Prop := fun _ => True

/-- Some state has no condition (the auto-parameter of `UpP.frOff` at `NoG`). -/
theorem noG_ex : ∃ g : Gen Map, NoG g := (gx_ex (Map := Map)).elim fun g _ => ⟨g, trivial⟩

/-- `y` is reached from `x` through passed blocks. -/
inductive Rch (bl : Map Blob) : Nat → Nat → Prop
  | refl (x : Nat) : Rch bl x x
  | step {x y z : Nat} : Byp bl x y → Rch bl y z → Rch bl x z

/-- No passed block hops to `h`. -/
def NoIn (bl : Map Blob) (h : Nat) : Prop := ∀ x, ¬ Byp bl x h

theorem rch_noin {bl : Map Blob} {t h : Nat} (hn : NoIn bl h) (ne : t ≠ h) : ¬ Rch bl t h := fun r => by
  have H : ∀ a b, Rch bl a b → b = h → a ≠ h → False := by
    intro a b r
    induction r with
    | refl x => exact fun e n => n e
    | @step x y z hb _ ih =>
      intro e _
      by_cases yh : y = h
      · exact hn x (yh ▸ hb)
      · exact ih e yh
  exact H t h r rfl ne

theorem rch_nothop {bl : Map Blob} {t h : Nat} (hn : NotHop bl t) (ne : t ≠ h) : ¬ Rch bl t h := fun r => by
  cases r with
  | refl => exact ne rfl
  | step hb _ => exact hn.not_byp hb

/-- A graph with fewer passed hops ends. -/
theorem ends_sub {bl bl' : Map Blob} (h : ∀ x y, Byp bl' x y → Byp bl x y) (he : ChainsEnd bl) : ChainsEnd bl' := fun x => by
  have hx := he x
  induction hx with
  | intro x _ ih => exact Acc.intro x fun y hy => ih y (h x y hy)

theorem byp_congr {bl bl' : Map Blob} {x y : Nat} (e : HoonMap.get bl' x = HoonMap.get bl x) (h : Byp bl' x y) : Byp bl x y := by
  obtain ⟨j, ej, hj⟩ := h
  exact ⟨j, by rw [← e]; exact ej, hj⟩

/-- **One block written, the chains still end**: where the new block is a passed one, its target
does not reach the label in the old graph. -/
theorem ends_put {bl bl' : Map Blob} {a : Nat} (he : ChainsEnd bl)
    (hne : ∀ o, o ≠ a → HoonMap.get bl' o = HoonMap.get bl o) (hn : ∀ t, Byp bl' a t → ¬ Rch bl t a) :
    ChainsEnd bl' := by
  have old : ∀ x y, x ≠ a → Byp bl' x y → Byp bl x y := fun x y ne h => byp_congr (hne x ne) h
  have c1 : ∀ x, Acc (fun t o => Byp bl o t) x → ¬ Rch bl x a → Acc (fun t o => Byp bl' o t) x := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro nr
      have xa : x ≠ a := fun e => nr (e ▸ Rch.refl x)
      exact Acc.intro x fun y hy => ih y (old x y xa hy) fun r => nr (Rch.step (old x y xa hy) r)
  have c2 : Acc (fun t o => Byp bl' o t) a :=
    Acc.intro a fun t ht => c1 t (he t) (hn t ht)
  intro x
  have hx := he x
  induction hx with
  | intro x _ ih =>
    by_cases xa : x = a
    · rw [xa]; exact c2
    · exact Acc.intro x fun y hy => ih y (old x y xa hy)

/-- One block written: a label that no passed block hopped to has none, unless the new block does. -/
theorem noin_put {bl bl' : Map Blob} {a h : Nat} (hne : ∀ o, o ≠ a → HoonMap.get bl' o = HoonMap.get bl o)
    (hn : NoIn bl h) (ha : ¬ Byp bl' a h) : NoIn bl' h := fun x hx => by
  by_cases e : x = a
  · exact ha (e ▸ hx)
  · exact hn x (byp_congr (hne x e) hx)

/-- Where a passed block hops, from its block. -/
theorem byp_tgt {bl : Map Blob} {o t : Nat} {par : List Nat} {body : List Pole} {j : Jmp} (h : Byp bl o t)
    (e : HoonMap.get bl o = some ⟨par, body, Termin.hop j⟩) : j.there = t := by
  obtain ⟨j', ej, hj⟩ := h
  rw [e] at ej
  cases ej
  exact hj

/-- What a passed block is. -/
theorem byp_get {bl : Map Blob} {o t : Nat} {b : Blob} (h : Byp bl o t) (e : HoonMap.get bl o = some b) :
    b.par = [] ∧ b.body = [] ∧ ∃ j, b.fin = Termin.hop j ∧ j.there = t := by
  obtain ⟨j, ej, hj⟩ := h
  rw [e] at ej
  cases ej
  exact ⟨rfl, rfl, j, rfl, hj⟩

theorem byp_of {bl : Map Blob} {o : Nat} {b : Blob} {j : Jmp} (e : HoonMap.get bl o = some b) (hp : b.par = [])
    (hb : b.body = []) (hf : b.fin = Termin.hop j) : Byp bl o j.there := by
  rcases b with ⟨par, body, fin⟩
  simp only at hp hb hf
  subst hp hb hf
  exact ⟨j, e, rfl⟩

theorem notHop_congr {bl bl' : Map Blob} {x : Nat} (e : HoonMap.get bl' x = HoonMap.get bl x) (h : NotHop bl x) : NotHop bl' x := by
  obtain ⟨b, eb, hb⟩ := h
  exact ⟨b, by rw [e]; exact eb, hb⟩

theorem NotHop.hasB {g : Gen Map} {o : Nat} (h : NotHop g.blocks o) : HasB g o := by
  obtain ⟨b, e, -⟩ := h
  unfold HasB; rw [e]; rfl

theorem Byp.hasB {g : Gen Map} {o t : Nat} (h : Byp g.blocks o t) : HasB g o := by
  obtain ⟨j, e, -⟩ := h
  unfold HasB; rw [e]; rfl

/-- Under `BG` no passed block hops to a label that is not made. -/
theorem BG.noin {g : Gen Map} (h : BG g) {k : Nat} (hk : g.bo ≤ k) : NoIn g.blocks k := fun x hx => by
  obtain ⟨j, ej, hj⟩ := hx
  have := ((h.blk x _ ej).2.2.2 j (by simp [finTs, finJumps])).2.1
  omega

/-- `GX` after a step that keeps the label counter, adds no passed hop and keeps every block. -/
theorem gx_sub {g g' : Gen Map} (hbo : g'.bo = g.bo) (hs : ∀ x y, Byp g'.blocks x y → Byp g.blocks x y)
    (hb : ∀ o, HasB g o → HasB g' o) (h : GX g) : GX g' :=
  ⟨fun o o1 lo => hb o (h.1 o o1 (by omega)), ends_sub hs h.2⟩

/-- `GX` after `+emit` of a block with `BlkN`: the new label has no passed block hopping to it. -/
theorem gx_emit {g : Gen Map} {b : Blob} (hb : BlkN g b) (hd : g.drop = false) (h : BG g) (hx : GX g) :
    GX (g.emitted b) := by
  have eb : (g.emitted b).blocks = HoonMap.put g.blocks g.bo b := by
    simp only [Gen.emitted, hd, Bool.false_eq_true, if_false]
  have ebo : (g.emitted b).bo = g.bo + 1 := by simp only [Gen.emitted]
  refine ⟨fun o o1 lo => ?_, ?_⟩
  · unfold HasB
    rw [eb, HoonMap.get_put]
    split
    · rfl
    · rename_i ne
      exact hx.1 o o1 (by rw [ebo] at lo; omega)
  · rw [eb]
    refine ends_put (a := g.bo) hx.2 (fun o ne => by rw [HoonMap.get_put, if_neg ne]) fun t ht =>
      rch_noin (h.noin (Nat.le_refl _)) ?_
    · obtain ⟨j, ej, hj⟩ := ht
      rw [HoonMap.get_put, if_pos rfl] at ej
      cases ej
      obtain ⟨jb, -⟩ := hb.2 j (by simp [finTs, finJumps])
      rcases jb with jb | jb
      · obtain ⟨b0, e0⟩ := Option.isSome_iff_exists.mp jb
        have := (h.blk _ b0 e0).2.1
        omega
      · omega

/-- **Every jump argument and every source of `cond` is below the register counter** (track W28):
C6's `ArgLt` (`Ska/DownParVSect.lean`) with the sources of the proxies, which the thread of `+sect`
passes as arguments.  Every step keeps it (`UpP.arg`). -/
def ArgC (g : Gen Map) : Prop :=
  (∀ y b j r, HoonMap.get g.blocks y = some b → j ∈ finJumps b.fin → some r ∈ j.args → r < g.re) ∧
  ∀ k v, HoonMap.get g.cond k = some v → v.1 < g.re

/-- (track W28) Every `cond` entry of `g'` is one of `g` or has its source below `re`. -/
def CondUp (g g' : Gen Map) : Prop :=
  ∀ k v, HoonMap.get g'.cond k = some v → HoonMap.get g.cond k = some v ∨ v.1 < g'.re

theorem CondUp.of_eq {g g' : Gen Map} (h : g'.cond = g.cond) : CondUp g g' := fun _ _ e => Or.inl (h ▸ e)

theorem finJumps_finTs {f : Termin} {j : Jmp} (h : j ∈ finJumps f) : j ∈ finTs f := by
  cases f <;> simp_all [finTs, finJumps]

/-- Under `BG`, a path from a made label ends at a made label. -/
theorem RSince.lt_bo {g : Gen Map} (hb : BG g) {L x z : Nat} (hx : x < g.bo) (p : RSince g L x z) : z < g.bo := by
  induction p with
  | refl => exact hx
  | step _ _ e hj _ ih => exact ih ((hb.blk _ _ e).2.2.2 _ (finJumps_finTs hj)).2.1

/-- A path ends where it starts at a label no block leads to. -/
theorem RSince.of_noInto {g : Gen Map} {L x z : Nat} (hn : NoInto g z) (p : RSince g L x z) : x = z := by
  induction p with
  | refl => rfl
  | step _ _ e hj _ ih => exact absurd (ih hn) (hn _ _ e _ (finJumps_finTs hj))

/-- **`ArgC` across a step** whose blocks keep their ends or have arguments below the new `re`. -/
theorem ArgC.step {g g' : Gen Map} (h : ArgC g) (hre : g.re ≤ g'.re)
    (hb : ∀ y b', HoonMap.get g'.blocks y = some b' → (∃ b, HoonMap.get g.blocks y = some b ∧ b'.fin = b.fin) ∨
      ∀ j ∈ finJumps b'.fin, ∀ r, some r ∈ j.args → r < g'.re)
    (hc : CondUp g g') : ArgC g' :=
  ⟨fun y b' j r e hj hr => by
    rcases hb y b' e with ⟨b, eb, f⟩ | hn
    · rw [f] at hj; exact Nat.lt_of_lt_of_le (h.1 y b j r eb hj hr) hre
    · exact hn j hj r hr,
  fun k v e => (hc k v e).elim (fun e0 => Nat.lt_of_lt_of_le (h.2 k v e0) hre) id⟩

/-- **The state grows**: the mode stays, the counters do not fall, a block that is there stays,
a tag that is there stays, a new tag or block is at a made label, and a new tag at a new label or
at one that had no block (`tnew`); below the old label counter, a tagged block with no parameter
that ends in a `%hop` stays so (`hop`: `+insert-hop` re-points it), and an untagged block that
hops keeps hopping to the same block (`same`).  A block that does not end in a `%hop` stays so
(`nh`), and a passed block that was there keeps its target or hops to a block that does not end
in a `%hop` (`byp`).  The block graph `BG` is kept (`gr`), and under it the condition `P` (`gx`).
Track W19: an untagged block below the old label counter keeps its parameters and its end, and its
body only gains ops in front (`frm`: the frame of old blocks; `+add-ops` puts ops in front, and the
only other writes are at tagged blocks, at labels with no block, and the thread of `+sect`, which
writes blocks its own `%6` made and is composed from the `%6`'s start). -/
structure UpP (P : Gen Map → Prop) (g g' : Gen Map) : Prop where
  drop : g'.drop = g.drop
  re : g.re ≤ g'.re
  bo : g.bo ≤ g'.bo
  blocks : ∀ o, HasB g o → HasB g' o
  tags : ∀ o, HasT g o → HasT g' o
  bnew : ∀ o, HasB g' o → HasB g o ∨ o < g'.bo
  tnew : ∀ o, HasT g' o → HasT g o ∨ (o < g'.bo ∧ (g.bo ≤ o ∨ ¬ HasB g o))
  hop : ∀ o, o < g.bo → HasT g o → HopB g o → HopB g' o
  same : ∀ o, o < g.bo → ¬ HasT g o → SameB g g' o
  nh : ∀ o, o < g.bo → NotHop g.blocks o → NotHop g'.blocks o
  byp : ∀ x y, x < g.bo → HasB g x → Byp g'.blocks x y → Byp g.blocks x y ∨ (y < g'.bo ∧ NotHop g'.blocks y)
  gr : BG g → BG g'
  gx : BG g → P g → P g'
  frm : ∀ x b, x < g.bo → ¬ HasT g x → HoonMap.get g.blocks x = some b →
    ∃ b' ops, HoonMap.get g'.blocks x = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin ∧ b'.body = ops ++ b.body
  /-- (track W27) a label some block leads to stays one (`Into`). -/
  into : ∀ x, Into g x → Into g' x
  /-- (track W28) every jump argument and every source of `cond` stays below `re` (`ArgC`). -/
  arg : ArgC g → ArgC g'
  /-- (track W28c) old reach is kept (`ReachK`): a block below the old counter keeps the targets of
  its end, or (`+insert-hop`) reaches them through blocks made since it. -/
  reach : ReachK g g'
  /-- (track W28e) hole-free reach does not grow (`OldF`), when the index holds somewhere: the steps of
  a `+fork` entry, which re-point an old block (`+insert-hop`), run at the index `fun _ => False`; the
  whole `+fork` has it (`sr_forkL`). -/
  old : (∃ g0, P g0) → BG g → OldF g g'

/-- **The state grows and keeps the complete graph** (`P` is `GX`); with `NoG`, the steps inside
`+fork`, where a made label has no block yet. -/
abbrev Up (g g' : Gen Map) (P : Gen Map → Prop := GX) : Prop := UpP P g g'

section UpGen
variable {P : Gen Map → Prop}

theorem Up.refl (g : Gen Map) : Up g g P :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h,
    fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => Or.inl h, fun h => h, fun _ h => h,
    fun _ b _ _ e => ⟨b, [], e, rfl, rfl, rfl⟩, fun _ h => h, fun h => h, ReachK.refl g, fun _ _ => OldF.refl g⟩

/-- A step with another condition, kept under `BG` (track W28e: and hole-free reach, `ho`, when the new
condition holds somewhere). -/
theorem Up.cond {Q : Gen Map → Prop} {g g' : Gen Map} (u : Up g g' P) (h : BG g → Q g → Q g')
    (ho : (∃ g0, Q g0) → BG g → OldF g g') : Up g g' Q :=
  ⟨u.drop, u.re, u.bo, u.blocks, u.tags, u.bnew, u.tnew, u.hop, u.same, u.nh, u.byp, u.gr, h, u.frm, u.into, u.arg,
    u.reach, ho⟩

/-- A step with no condition (track W28e: from one whose condition holds somewhere). -/
theorem Up.weak {g g' : Gen Map} (u : Up g g' P) (hP : ∃ g0, P g0 := by first | exact noG_ex | exact gx_ex) :
    Up g g' NoG :=
  u.cond (fun _ _ => trivial) fun _ hb => u.old hP hb

/-- **The index no state has** (track W28e): the steps of a `+fork` entry run at it (`+insert-hop`
re-points an old block, so `old` is vacuous there). -/
def NoF : Gen Map → Prop := fun _ => False

/-- Any step at `NoF`. -/
theorem Up.toF {g g' : Gen Map} (u : Up g g' P) : Up g g' NoF :=
  u.cond (fun _ h => h) fun ⟨_, h⟩ => h.elim

theorem HopTo.hasB {g : Gen Map} {o t : Nat} (h : HopTo g o t) : HasB g o := by
  obtain ⟨b, e, -⟩ := h
  unfold HasB; rw [e]; rfl

theorem HopB.hasB {g : Gen Map} {o : Nat} (h : HopB g o) : HasB g o := by
  obtain ⟨b, e, -⟩ := h
  unfold HasB; rw [e]; rfl

/-- An untagged block below the old label counter is untagged still. -/
theorem Up.untag {g g' : Gen Map} (u : Up g g' P) {o : Nat} (ho : o < g.bo) (hb : HasB g o) (h : ¬ HasT g o) :
    ¬ HasT g' o := fun h' => by
  rcases u.tnew o h' with h1 | ⟨-, h1 | h1⟩
  · exact h h1
  · omega
  · exact h1 hb

/-- **Every growth has the frame off any set** (track W20; track W28e: when its condition holds
somewhere, for `old`). -/
theorem UpP.frOff {g g' : Gen Map} (u : UpP P g g') {E : Nat → Prop}
    (hP : ∃ g0, P g0 := by first | exact noG_ex | exact gx_ex) : FrOff E g g' :=
  ⟨u.bo, u.blocks, fun x b _ hx ht e => ⟨Up.untag u hx (by unfold HasB; rw [e]; rfl) ht, u.frm x b hx ht e⟩, u.re,
    u.into, u.reach, u.old hP, u.gr⟩

/-- A step that changes nothing has the frame. -/
theorem FrOff.of_eq {g g' : Gen Map} (h : g' = g) {E : Nat → Prop} : FrOff E g g' := by
  subst h; exact (Up.refl (P := GX) g').frOff

/-- The frame off nothing of a growth. -/
theorem UpP.fr {g g' : Gen Map} (u : UpP P g g')
    (hP : ∃ g0, P g0 := by first | exact noG_ex | exact gx_ex) : FrOff (fun _ => False) g g' := u.frOff hP

/-- **A set of labels below the label counter** (track W20: the set a run keeps `ok` off). -/
def ALt (A : Nat → Prop) (g : Gen Map) : Prop := ∀ x, A x → x < g.bo

theorem ALt.up {A : Nat → Prop} {g g' : Gen Map} (h : ALt A g) (u : UpP P g g') : ALt A g' :=
  fun x hx => Nat.lt_of_lt_of_le (h x hx) u.bo

theorem Up.trans {a b c : Gen Map} (h1 : Up a b P) (h2 : Up b c P) : Up a c P :=
  ⟨h2.drop.trans h1.drop, Nat.le_trans h1.re h2.re, Nat.le_trans h1.bo h2.bo, fun o h => h2.blocks o (h1.blocks o h),
    fun o h => h2.tags o (h1.tags o h),
    fun o h => by
      rcases h2.bnew o h with h' | h'
      · rcases h1.bnew o h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Nat.lt_of_lt_of_le h'' h2.bo)
      · exact Or.inr h',
    fun o h => by
      rcases h2.tnew o h with h' | ⟨l', h'⟩
      · rcases h1.tnew o h' with h'' | ⟨l'', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨Nat.lt_of_lt_of_le l'' h2.bo, h''⟩
      · refine Or.inr ⟨l', ?_⟩
        rcases h' with h' | h'
        · exact Or.inl (Nat.le_trans h1.bo h')
        · exact Or.inr fun hb => h' (h1.blocks o hb),
    fun o ho ht hh => h2.hop o (Nat.lt_of_lt_of_le ho h1.bo) (h1.tags o ht) (h1.hop o ho ht hh),
    fun o ho ht t hb =>
      h2.same o (Nat.lt_of_lt_of_le ho h1.bo) (h1.untag ho hb.hasB ht) t (h1.same o ho ht t hb),
    fun o ho h => h2.nh o (Nat.lt_of_lt_of_le ho h1.bo) (h1.nh o ho h),
    fun x y hx hb hy => by
      rcases h2.byp x y (Nat.lt_of_lt_of_le hx h1.bo) (h1.blocks x hb) hy with h | h
      · rcases h1.byp x y hx hb h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨Nat.lt_of_lt_of_le h'.1 h2.bo, h2.nh y h'.1 h'.2⟩
      · exact Or.inr h,
    fun h => h2.gr (h1.gr h), fun h p => h2.gx (h1.gr h) (h1.gx h p),
    fun x b hx ht e => by
      obtain ⟨b1, ops1, e1, p1, f1, n1⟩ := h1.frm x b hx ht e
      obtain ⟨b2, ops2, e2, p2, f2, n2⟩ :=
        h2.frm x b1 (Nat.lt_of_lt_of_le hx h1.bo) (h1.untag hx (by unfold HasB; rw [e]; rfl) ht) e1
      exact ⟨b2, ops2 ++ ops1, e2, p2.trans p1, f2.trans f1, by rw [n2, n1, List.append_assoc]⟩,
    fun x h => h2.into x (h1.into x h), fun h => h2.arg (h1.arg h), h1.reach.trans h2.reach,
    fun hP hb => (h1.old hP hb).trans (h2.old hP (h1.gr hb)) h1.bo⟩

theorem Up.below {g g' : Gen Map} (u : Up g g' P) (h : Below g) : Below g' := fun o ho => by
  rcases ho with ho | ho
  · rcases u.bnew o ho with h1 | h1
    · exact Nat.lt_of_lt_of_le (h o (Or.inl h1)) u.bo
    · exact h1
  · rcases u.tnew o ho with h1 | h1
    · exact Nat.lt_of_lt_of_le (h o (Or.inr h1)) u.bo
    · exact h1.1

/-- **The complete block graph** (track W28g): `BG` and `GX`, where every run starts (a premise of
`RunT` and `SixT`): a made label then has a block, so every region from a made label is hole-free
(`HF`), which the `%mean` epilogue's apartness reads at the hint's sub-run. -/
def BGX (g : Gen Map) : Prop := BG g ∧ GX g

/-- A growth at `GX` keeps the complete block graph. -/
theorem Up.bgx {g g' : Gen Map} (u : Up g g') (h : BGX g) : BGX g' := ⟨u.gr h.1, u.gx h.1 h.2⟩

/-- **At the complete block graph every region from a made label is hole-free** (track W28g): a path
ends at a made label (`BG`), and a made label has a block (`Full`). -/
theorem HF.of_bgx {g : Gen Map} (h : BGX g) {L x : Nat} (h1 : 1 ≤ x) (hx : x < g.bo) : HF g L x := by
  have key : ∀ y, RSince g L x y → 1 ≤ y ∧ y < g.bo := fun y p => by
    induction p with
    | refl => exact ⟨h1, hx⟩
    | step _ _ e hj _ ih =>
      have := (h.1.blk _ _ e).2.2.2 _ (finJumps_finTs hj)
      exact ih this.1 this.2.1
  intro y p _
  obtain ⟨k1, k2⟩ := key y p
  exact ⟨k2, h.2.1 y k1 k2⟩

#check @HF.of_bgx

/-- **A step that changes blocks and tags only at labels from `k` on** extends any growth from a
state whose label counter is at most `k` (a new block, a tag on a new block). -/
theorem Up.step {g0 g g' : Gen Map} (u : Up g0 g P) {k : Nat} (hk : g0.bo ≤ k) (hd : g'.drop = g.drop)
    (hre : g.re ≤ g'.re) (hbo : g.bo ≤ g'.bo) (hb : ∀ o, HasB g o → HasB g' o)
    (hbk : ∀ o, o < k → HoonMap.get g'.blocks o = HoonMap.get g.blocks o) (hbn : ∀ o, HasB g' o → HasB g o ∨ o < g'.bo)
    (ht : ∀ o, HasT g o → HasT g' o) (htk : ∀ o, HasT g' o → HasT g o ∨ (k ≤ o ∧ o < g'.bo))
    (hnh : ∀ o, o < g.bo → NotHop g.blocks o → NotHop g'.blocks o) (hg : BG g → BG g') (hx : BG g → P g → P g')
    (hin : ∀ x, Into g x → Into g' x) (harg : ArgC g0 → ArgC g') (hrk : ReachK g g')
    (hof : (∃ g1, P g1) → BG g → OldF g g') :
    Up g0 g' P :=
  ⟨hd.trans u.drop, Nat.le_trans u.re hre, Nat.le_trans u.bo hbo, fun o h => hb o (u.blocks o h),
    fun o h => ht o (u.tags o h),
    fun o h => by
      rcases hbn o h with h' | h'
      · rcases u.bnew o h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Nat.lt_of_lt_of_le h'' hbo)
      · exact Or.inr h',
    fun o h => by
      rcases htk o h with h' | h'
      · rcases u.tnew o h' with h'' | ⟨l'', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨Nat.lt_of_lt_of_le l'' hbo, h''⟩
      · exact Or.inr ⟨h'.2, Or.inl (Nat.le_trans hk h'.1)⟩,
    fun o ho ht' hh => by
      obtain ⟨b, e, p⟩ := u.hop o ho ht' hh
      exact ⟨b, by rw [hbk o (Nat.lt_of_lt_of_le ho hk)]; exact e, p⟩,
    fun o ho ht' t hb' => by
      obtain ⟨b1, e1, p1⟩ := u.same o ho ht' t hb'
      exact ⟨b1, by rw [hbk o (Nat.lt_of_lt_of_le ho hk)]; exact e1, p1⟩,
    fun o ho h => hnh o (Nat.lt_of_lt_of_le ho u.bo) (u.nh o ho h),
    fun x y hx' hb' hy => by
      rcases u.byp x y hx' hb' (byp_congr (hbk x (Nat.lt_of_lt_of_le hx' hk)) hy) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Nat.lt_of_lt_of_le h.1 hbo, hnh y h.1 h.2⟩,
    fun h => hg (u.gr h), fun h p => hx (u.gr h) (u.gx h p),
    fun x b hx ht e => by
      obtain ⟨b1, ops, e1, rest⟩ := u.frm x b hx ht e
      exact ⟨b1, ops, by rw [hbk x (Nat.lt_of_lt_of_le hx hk)]; exact e1, rest⟩,
    fun x h => hin x (u.into x h), harg, u.reach.trans hrk,
    fun hP hb => (u.old hP hb).trans (hof hP (u.gr hb)) u.bo⟩

/-- **A step that keeps the tags and, of every block that is there, the parameters and the end**
(ops put in front of a body), and makes no block.  The condition is kept when it is kept by a step
that adds no passed hop and keeps every block. -/
theorem Up.body {g g' : Gen Map} (hd : g'.drop = g.drop) (hre : g.re ≤ g'.re) (hbo : g.bo ≤ g'.bo)
    (ht : g'.tags = g.tags)
    (hs : ∀ o b, HoonMap.get g.blocks o = some b →
      ∃ b', HoonMap.get g'.blocks o = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin ∧ ∃ ops, b'.body = ops ++ b.body)
    (hn : ∀ o, HasB g' o → HasB g o)
    (hx : (∀ x y, Byp g'.blocks x y → Byp g.blocks x y) → (∀ o, HasB g o → HasB g' o) → P g → P g')
    (hcd : CondUp g g') : Up g g' P := by
  have hbl : ∀ o, HasB g o → HasB g' o := fun o h => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨b', e', -⟩ := hs o b e
    unfold HasB; rw [e']; rfl
  have hby : ∀ x y, Byp g'.blocks x y → Byp g.blocks x y := fun x y hy => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp (hn x hy.hasB)
    obtain ⟨b', e', p', f', ops, n'⟩ := hs x b e
    obtain ⟨j, ej, hj⟩ := hy
    rw [ej] at e'
    cases e'
    rcases b with ⟨par, body, fin⟩
    exact ⟨j, by rw [e, show par = [] from p'.symm, show fin = Termin.hop j from f'.symm,
      show body = [] from (List.append_eq_nil_iff.mp n'.symm).2], hj⟩
  exact ⟨hd, hre, hbo, hbl,
    fun o h => by unfold HasT at h ⊢; rw [ht]; exact h,
    fun o h => Or.inl (hn o h),
    fun o h => Or.inl (by unfold HasT at h ⊢; rw [ht] at h; exact h),
    fun o _ _ hh => by
      obtain ⟨b, e, p, t, f⟩ := hh
      obtain ⟨b', e', p', f', -⟩ := hs o b e
      exact ⟨b', e', p'.trans p, t, f'.trans f⟩,
    fun o _ _ t hh => by
      obtain ⟨b, e, j, f, hj⟩ := hh
      obtain ⟨b', e', p', f', -⟩ := hs o b e
      exact ⟨b', e', j, f'.trans f, hj⟩,
    fun o _ h => by
      obtain ⟨b, e, nf⟩ := h
      obtain ⟨b', e', -, f', -⟩ := hs o b e
      exact ⟨b', e', fun t => by rw [f']; exact nf t⟩,
    fun x y _ _ hy => Or.inl (hby x y hy),
    fun h => h.body hbo (fun o b e => by
      obtain ⟨b', e', p', f', -⟩ := hs o b e
      exact ⟨b', e', p', f'⟩) hn, fun _ p => hx hby hbl p,
    fun x b _ _ e => by
      obtain ⟨b', e', p', f', ops, n'⟩ := hs x b e
      exact ⟨b', ops, e', p', f', n'⟩,
    fun x ⟨k, b, hk, e, j, hj, hx⟩ => by
      obtain ⟨b', e', -, f', -⟩ := hs k b e
      exact ⟨k, b', Nat.lt_of_lt_of_le hk hbo, e', j, by rw [f']; exact hj, hx⟩,
    fun h => h.step hre (fun y b' e' => Or.inl (by
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp (hn y (by unfold HasB; rw [e']; rfl))
      obtain ⟨b'', e'', -, f, -⟩ := hs y b e
      rw [e'] at e''; cases e''
      exact ⟨b, e, f⟩)) hcd,
    ReachK.of_fin hbo fun x b _ e => by
      obtain ⟨b', e', -, f', -⟩ := hs x b e
      exact ⟨b', e', f'⟩,
    fun _ _ => OldF.of_fin hbo fun x b _ e => by
      obtain ⟨b', e', -, f', -⟩ := hs x b e
      exact ⟨b', e', f'⟩⟩

/-- **What a re-pointed old block reaches**: in a later state, a passed block that was there hops
to a label that reaches no label made since that has no block (the chain stays among the old labels
or stops at a block that does not end in a `%hop`), when no old label got a block. -/
theorem rch_frame {g g' : Gen Map} (u : Up g g' P) (hbg : BG g) (holes : ∀ x, x < g.bo → ¬ HasB g x → ¬ HasB g' x)
    {a t h : Nat} (la : a < g.bo) (ha : HasB g a) (hat : Byp g'.blocks a t) (hh : g.bo ≤ h) (nh : ¬ HasB g' h) :
    ¬ Rch g'.blocks t h := fun r => by
  have old : ∀ x y, x < g.bo → HasB g x → Byp g'.blocks x y → y < g.bo ∨ NotHop g'.blocks y := fun x y lx hx hy => by
    rcases u.byp x y lx hx hy with h' | h'
    · obtain ⟨j, ej, hj⟩ := h'
      have := ((hbg.blk x _ ej).2.2.2 j (by simp [finTs, finJumps])).2.1
      exact Or.inl (by omega)
    · exact Or.inr h'.2
  have key : ∀ b z, Rch g'.blocks b z → (b < g.bo ∨ NotHop g'.blocks b) → (z < g.bo ∨ NotHop g'.blocks z) := by
    intro b z r
    induction r with
    | refl x => exact fun h => h
    | @step x y z hb _ ih =>
      intro hx
      rcases hx with hx | hx
      · exact ih (old x y hx (Classical.byContradiction fun hn => holes x hx hn hb.hasB) hb)
      · exact absurd hb hx.not_byp
  rcases key t h r (old a t la ha hat) with h' | h'
  · omega
  · exact nh h'.hasB

end UpGen

/-- A step that keeps the blocks, the tags and the label counter. -/
theorem Up.of_eq {g g' : Gen Map} (hd : g'.drop = g.drop) (hre : g.re ≤ g'.re) (hbo : g'.bo = g.bo)
    (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags) (hcd : CondUp g g') : Up g g' :=
  Up.body hd hre (Nat.le_of_eq hbo.symm) ht (fun o b h => ⟨b, by rw [hb]; exact h, rfl, rfl, [], rfl⟩)
    (fun o h => by unfold HasB at h ⊢; rw [hb] at h; exact h) (gx_sub hbo) hcd

/-- **Only `re` grew.** -/
def OnlyRe (g g' : Gen Map) : Prop := ∃ k, g' = { g with re := k } ∧ g.re ≤ k

theorem OnlyRe.refl (g : Gen Map) : OnlyRe g g := ⟨g.re, rfl, Nat.le_refl _⟩

theorem OnlyRe.trans {a b c : Gen Map} (h1 : OnlyRe a b) (h2 : OnlyRe b c) : OnlyRe a c := by
  obtain ⟨k1, rfl, l1⟩ := h1
  obtain ⟨k2, rfl, l2⟩ := h2
  exact ⟨k2, rfl, Nat.le_trans l1 l2⟩

theorem OnlyRe.succ (g : Gen Map) : OnlyRe g { g with re := g.re + 1 } := ⟨_, rfl, Nat.le_succ _⟩

theorem OnlyRe.le {g g' : Gen Map} (h : OnlyRe g g') : g.re ≤ g'.re := by
  obtain ⟨k, rfl, l⟩ := h; exact l

theorem OnlyRe.up {g g' : Gen Map} (h : OnlyRe g g') : Up g g' := by
  obtain ⟨k, rfl, l⟩ := h
  exact Up.of_eq rfl l rfl rfl rfl (CondUp.of_eq rfl)

/-- Only `re` grew: the body frame off any set (track W26). -/
theorem frB_onlyRe {E : Nat → Prop} {g g' : Gen Map} (h : OnlyRe g g') : FrB E g g' := by
  obtain ⟨k, rfl, -⟩ := h
  exact FrB.of_eq rfl rfl rfl

theorem FB.onlyRe {E : Nat → Prop} {α : Type} {m : CM Map α} (h : ∀ g x g', m g = some (x, g') → OnlyRe g g') : FB E m :=
  fun g x g' e => frB_onlyRe (h g x g' e)

/-! ## `+sure-require-look` -/

/-- The loop of `+sure-require-look` for one axis returns from every state. -/
theorem lookPath_some : ∀ (axe : Nat) (ned : Need) (g : Gen Map), ∃ p, lookPath ned axe g = some p := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned g
    rw [lookPath.eq_def]
    by_cases ha : axe ≤ 1
    · simp only [ha, dite_true]
      cases ned <;> simp [re, bind, StateT.bind, Pure.pure, StateT.pure]
    · have hm := mas_lt axe (by omega)
      simp only [ha, dite_false]
      split
      · obtain ⟨p, hp⟩ := ih (mas axe) hm (split3 ned).2.1 g
        simp [bind, StateT.bind, hp, Pure.pure, StateT.pure]
      · obtain ⟨p, hp⟩ := ih (mas axe) hm (split3 ned).2.2 g
        simp [bind, StateT.bind, hp, Pure.pure, StateT.pure]

/-- No look at axis `0` (the Hoon's `?<  =(0 axe)` in `+sure-require-look`, `+split-sure`,
`+into-sure`). -/
def LokOK (s : Sure S) : Prop := ∀ y ∈ HoonSet.toList s.lok, y ≠ 0

theorem foldLook_some : ∀ (l : List Nat) (acc : CM Map Need), (∀ y ∈ l, y ≠ 0) → (∀ g, ∃ p, acc g = some p) →
    ∀ g, ∃ p, (l.foldl (fun (acc : CM Map Need) axe => do
      let ned ← acc
      if axe = 1 then Pure.pure ned else
      if axe = 0 then fun _ => Option.none else
      lookPath ned axe) acc) g = some p
  | [], acc, _, ha => ha
  | a :: l, acc, hl, ha => foldLook_some l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun g => by
      obtain ⟨⟨ned, g1⟩, e⟩ := ha g
      show ∃ p, (acc >>= _) g = some p
      rw [bind_apply, e]
      show ∃ p, (if a = 1 then (Pure.pure ned : CM Map Need) else
        if a = 0 then fun _ => Option.none else lookPath ned a) g1 = some p
      by_cases h1 : a = 1
      · rw [if_pos h1]; exact ⟨_, rfl⟩
      · rw [if_neg h1, if_neg (hl a List.mem_cons_self)]; exact lookPath_some a ned g1)

/-- **`+sure-require-look` returns** where the sure need looks at no axis `0`; only `re` grows,
and the registers of its need are the sure need's or new ones. -/
theorem sureRequireLook_ret {sur : Sure S} (hl : LokOK sur) (g : Gen Map) :
    Ret (sureRequireLook sur : CM Map Need) g fun ned g' =>
      OnlyRe g g' ∧ ∀ r, NMem ned r → NMem sur.ned r ∨ (g.re ≤ r ∧ r < g'.re) := by
  obtain ⟨⟨ned, g'⟩, e⟩ : ∃ p, (sureRequireLook sur : CM Map Need) g = some p := by
    unfold sureRequireLook
    exact foldLook_some _ _ hl (fun g => ⟨_, rfl⟩) g
  have L := sureRequireLook_spec e
  obtain ⟨k, hk⟩ := L.gen
  exact ⟨ned, g', e, ⟨k, hk, by have := L.le; rw [hk] at this; exact this⟩, L.mem⟩

/-- A need that is a `%pair` or a `%both` (what a look at an axis above `1` makes, track W24). -/
def PairB : Need → Prop
  | Need.pair _ _ => True
  | Need.both _ _ _ => True
  | _ => False

/-- A step keeps "every answer is `PairB`", and makes it at an axis other than `1`. -/
theorem lookStep_pairB {acc : CM Map Need} {axe : Nat} (h : axe ≠ 1 ∨ ∀ g n g', acc g = some (n, g') → PairB n)
    {g : Gen Map} {n : Need} {g' : Gen Map} (e : (acc >>= lookStep axe) g = some (n, g')) : PairB n := by
  rw [bind_apply] at e
  cases e0 : acc g with
  | none => rw [e0] at e; cases e
  | some p =>
    obtain ⟨n0, g0⟩ := p
    rw [e0] at e
    change (if axe = 1 then (pure n0 : CM Map Need) else
      if axe = 0 then fun _ => Option.none else lookPath n0 axe) g0 = some (n, g') at e
    by_cases h1 : axe = 1
    · rw [if_pos h1] at e
      rcases h with h | h
      · exact absurd h1 h
      · exact (Prod.mk.inj (Option.some.inj e)).1 ▸ h g n0 g0 e0
    · rw [if_neg h1] at e
      by_cases h0 : axe = 0
      · rw [if_pos h0] at e; cases e
      · rw [if_neg h0] at e
        rcases (lookPath_spec axe (by omega) n0 n g0 g' e).shape (by omega) with ⟨p, q, rfl⟩ | ⟨r, p, q, rfl⟩
        · trivial
        · trivial

/-- The fold keeps "every answer is `PairB`". -/
theorem foldLook_pairB : ∀ (l : List Nat) (acc : CM Map Need), (∀ g n g', acc g = some (n, g') → PairB n) →
    ∀ g n g', (l.foldl (fun acc axe => acc >>= lookStep axe) acc) g = some (n, g') → PairB n
  | [], _, h => h
  | a :: l, acc, h => foldLook_pairB l (acc >>= lookStep a) fun _ _ _ e => lookStep_pairB (Or.inr h) e

/-- **Where the fold answers no `PairB`, every axis it looked at is `1`.** -/
theorem foldLook_ones : ∀ (l : List Nat) (acc : CM Map Need) (g : Gen Map) (n : Need) (g' : Gen Map),
    (l.foldl (fun acc axe => acc >>= lookStep axe) acc) g = some (n, g') → ¬ PairB n → ∀ a ∈ l, a = 1
  | [], _, _, _, _, _, _ => fun _ h => by cases h
  | a :: l, acc, g, n, g', e, hn => by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · by_cases h1 : b = 1
      · exact h1
      · exact absurd (foldLook_pairB l _ (fun _ _ _ e' => lookStep_pairB (Or.inl h1) e') g n g' e) hn
    · exact foldLook_ones l _ g n g' e hn b hb

/-- The fold over axes that are all `1` answers its start. -/
theorem foldLook_one_eq : ∀ (l : List Nat), (∀ a ∈ l, a = 1) → ∀ (ned : Need),
    l.foldl (fun acc axe => acc >>= lookStep axe) (pure ned : CM Map Need) = pure ned
  | [], _, _ => rfl
  | a :: l, h, ned => by
    have ha : a = 1 := h a List.mem_cons_self
    subst ha
    have e : ((pure ned : CM Map Need) >>= lookStep 1) = pure ned := by
      rw [pure_bind]; simp [lookStep]
    rw [List.foldl_cons, e]
    exact foldLook_one_eq l (fun b hb => h b (List.mem_cons_of_mem _ hb)) ned

/-- **The root of `+collapse-lazy-atom` looks at nothing** (track W24, W23's notes 7.2): where the
first `+sure-require-look` of a sure need answers a need that is no `%pair` and no `%both` (the
branches `%this` and `%none`), every look of the sure need is axis `1`, so `+sure-require-look`
of any need with the same looks answers that need and leaves the state. -/
theorem sureRequireLook_root {ned0 : Need} {lok : S} {g g' : Gen Map} {ned : Need}
    (e : (sureRequireLook (⟨ned0, lok⟩ : Sure S) : CM Map Need) g = some (ned, g')) (hn : ¬ PairB ned)
    (n : Need) : (sureRequireLook (⟨n, lok⟩ : Sure S) : CM Map Need) = pure n := by
  rw [sureRequireLook_eq] at e ⊢
  exact foldLook_one_eq _ (foldLook_ones _ _ g ned g' e hn) n

#check @lookStep_pairB
#check @foldLook_pairB
#check @foldLook_ones
#check @foldLook_one_eq
#check @sureRequireLook_root

/-- `+sure-require-look` grows `re` only. -/
theorem frB_sureRequireLook {E : Nat → Prop} {g g' : Gen Map} {sur : Sure S} {ned : Need} (h : sureRequireLook sur g = some (ned, g')) : FrB E g g' := by
  obtain ⟨k, e⟩ := (sureRequireLook_spec h).gen
  rw [e]; exact FrB.of_eq rfl rfl rfl

theorem FB.sureRequireLook' {E : Nat → Prop} (sur : Sure S) : FB E (sureRequireLook sur : CM Map Need) :=
  fun _ _ _ e => frB_sureRequireLook e

/-! ## `+kern-need` -/

/-- The case `%both` of `+kern-need` returns, from the totality of its two halves. -/
theorem kernBoth_ret {h t : Need} {r d : Nat} (hrd : r ≠ d)
    (ihh : ∀ (r : Nat) (ops : List Pole) (g : Gen Map), ¬ NMem h r → (∀ x, NMem h x → x < g.re) → r < g.re →
      Ret (kernLoop r h ops) g fun _ g' => OnlyRe g g')
    (iht : ∀ (r : Nat) (ops : List Pole) (g : Gen Map), ¬ NMem t r → (∀ x, NMem t x → x < g.re) → r < g.re →
      Ret (kernLoop r t ops) g fun _ g' => OnlyRe g g')
    (ops : List Pole) (g : Gen Map) (hh : ∀ x, NMem h x → x < g.re) (ht : ∀ x, NMem t x → x < g.re) :
    Ret (kernBoth r d (fun x a => kernLoop x h a) (fun x a => kernLoop x t a) ops) g fun _ g' => OnlyRe g g' := by
  unfold kernBoth
  refine Ret.bind (ret_re g) fun rt g1 e => ?_
  obtain ⟨rfl, rfl⟩ := e
  refine Ret.bind (iht g.re ops _ (fun hm => Nat.lt_irrefl _ (ht _ hm))
    (fun x hx => Nat.lt_succ_of_lt (ht x hx)) (Nat.lt_succ_self _)) fun ops1 g2 h2 => ?_
  have l2 : g.re + 1 ≤ g2.re := h2.le
  refine Ret.bind (ret_re g2) fun rh g3 e => ?_
  obtain ⟨rfl, rfl⟩ := e
  refine Ret.bind (ihh g2.re _ _ (fun hm => by have := hh _ hm; omega)
    (fun x hx => by have := hh x hx; show x < g2.re + 1; omega) (Nat.lt_succ_self _)) fun ops2 g4 h4 => ?_
  simp only [if_neg hrd]
  exact Ret.pure (((OnlyRe.succ g).trans h2).trans ((OnlyRe.succ g2).trans h4))

/-- **`+kern-need` returns** when the source register is not in the need and both are below the
counter; only `re` grows. -/
theorem kernLoop_ret : ∀ (ned : Need) (r : Nat) (ops : List Pole) (g : Gen Map), ¬ NMem ned r →
    (∀ x, NMem ned x → x < g.re) → r < g.re → Ret (kernLoop r ned ops) g fun _ g' => OnlyRe g g' := by
  intro ned
  induction ned with
  | none => intro r ops g _ _ _; unfold kernLoop; exact Ret.pure (OnlyRe.refl g)
  | this d =>
    intro r ops g hn _ _
    unfold kernLoop
    rw [if_neg (fun e => hn (by simp [NMem, e]))]
    exact Ret.pure (OnlyRe.refl g)
  | pair p q ihp ihq =>
    intro r ops g hn hb hr
    unfold kernLoop
    refine Ret.bind (ret_re g) fun rn g1 e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine (kernBoth_ret (by omega) ihp ihq ops _ (fun x hx => Nat.lt_succ_of_lt (hb x (by simp [NMem, hx])))
      (fun x hx => Nat.lt_succ_of_lt (hb x (by simp [NMem, hx])))).mono fun _ g' h => (OnlyRe.succ g).trans h
  | both d h t ihh iht =>
    intro r ops g hn hb hr
    unfold kernLoop
    exact kernBoth_ret (fun e => hn (by simp [NMem, e])) ihh iht ops g (fun x hx => hb x (by simp [NMem, hx]))
      (fun x hx => hb x (by simp [NMem, hx]))

theorem fb_kernBoth {E : Nat → Prop} (r d : Nat) {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x a, FB E (kh x a)) (ht : ∀ x a, FB E (kt x a)) (ops : List Pole) : FB E (kernBoth r d kh kt ops) := by
  unfold kernBoth
  exact FB.bind' FB.re' fun _ => FB.bind' (ht _ _) fun _ => FB.bind' FB.re' fun _ =>
    FB.bind' (hh _ _) fun _ => by fbb

/-- `+kern-need` writes no block (track W27b). -/
theorem fb_kernLoop {E : Nat → Prop} : ∀ (r : Nat) (ned : Need) (ops : List Pole), FB E (kernLoop r ned ops : CM Map (List Pole))
  | _, Need.none, _ => by unfold kernLoop; fbb
  | _, Need.this _, _ => by unfold kernLoop; fbb
  | _, Need.pair p q, _ => by
    unfold kernLoop
    exact FB.bind' FB.re' fun _ => fb_kernBoth _ _ (fun x a => fb_kernLoop x p a) (fun x a => fb_kernLoop x q a) _
  | _, Need.both _ h t, _ => by
    unfold kernLoop
    exact fb_kernBoth _ _ (fun x a => fb_kernLoop x h a) (fun x a => fb_kernLoop x t a) _

/-! ## `+add-ops`, `+proxy`, `+emit` -/

/-- **`+add-ops` returns** where the block is there. -/
theorem addOps_ret {g : Gen Map} {o : Nat} (hb : HasB g o) (ops : List Pole) :
    Ret (addOps o ops : CM Map Unit) g fun _ g' => Up g g' ∧ g'.re = g.re := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [addOps, hd], Up.refl g, rfl⟩
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨(), { g with blocks := HoonMap.put g.blocks o { b with body := ops ++ b.body } }, by simp [addOps, hd, e],
      Up.body rfl (Nat.le_refl _) (Nat.le_refl _) rfl (fun o' b' h => ?_) (fun o' h => ?_) (gx_sub rfl)
        (CondUp.of_eq rfl), rfl⟩
    · simp only [HoonMap.get_put]
      split
      · rename_i ho
        subst ho
        rw [e] at h
        cases h
        exact ⟨_, rfl, rfl, rfl, ops, rfl⟩
      · exact ⟨b', h, rfl, rfl, [], rfl⟩
    · unfold HasB at h ⊢
      simp only [HoonMap.get_put] at h
      split at h
      · rename_i ho; rw [ho, e]; rfl
      · exact h

/-- **`+proxy` returns** where the lazy block has a tag (`~(got by tags)`); its register is the
counter. -/
theorem proxy_ret {g : Gen Map} {o : Nat} (ht : HasT g o) {r : Nat} (hr : r < g.re) :
    Ret (proxy r o : CM Map Nat) g fun p g' => p = g.re ∧ Up g g' ∧ g'.re = g.re + 1 := by
  by_cases hd : g.drop = true
  · exact ⟨g.re, { g with re := g.re + 1 }, by simp [proxy, hd], rfl,
      Up.of_eq rfl (Nat.le_succ _) rfl rfl rfl (CondUp.of_eq rfl), rfl⟩
  · obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp ht
    refine ⟨g.re, { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, t) }, by simp [proxy, hd, e], rfl,
      Up.of_eq rfl (Nat.le_succ _) rfl rfl rfl fun k v ek => ?_, rfl⟩
    simp only [HoonMap.get_put] at ek
    split at ek
    · cases ek; exact Or.inr (by simp only; omega)
    · exact Or.inl ek


/-- (track W27) A label some block leads to is not one no block leads to. -/
theorem Into.ne {g : Gen Map} {x y : Nat} (h : Into g x) (hn : NoInto g y) : x ≠ y := fun e => by
  obtain ⟨k, b, -, eb, j, hj, hx⟩ := h
  exact hn k b eb j hj (hx.trans e)

/-- **An emitted block is led to by no block** (`BG`: the old blocks jump below the counter, the
new one by `BlkN`). -/
theorem noInto_emitted {g g' : Gen Map} {b : Blob} (hbg : BG g) (hb : BlkN g b)
    (e1 : HoonMap.get g'.blocks g.bo = some b) (e2 : ∀ o', o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o') :
    NoInto g' g.bo := fun k b' hk j hj => by
  by_cases hkb : k = g.bo
  · subst hkb
    rw [e1] at hk
    cases hk
    rcases (hb.2 j hj).1 with h | h
    · obtain ⟨b0, e0⟩ := Option.isSome_iff_exists.mp h
      exact Nat.ne_of_lt (hbg.blk _ b0 e0).2.1
    · exact Nat.ne_of_lt h.2
  · rw [e2 k hkb] at hk
    exact Nat.ne_of_lt ((hbg.blk k b' hk).2.2.2 j hj).2.1

/-- **`+emit` returns** the label counter, in `%run` mode with its block there: the block itself,
every other block as it was. -/
theorem emit_ret (b : Blob) {g : Gen Map} (hd : g.drop = false) (hb : BlkN g b) :
    Ret (emit b : CM Map Nat) g fun o g' =>
      o = g.bo ∧ Up g g' ∧ HasB g' o ∧ g'.re = g.re ∧ g'.bo = g.bo + 1 ∧ g'.tags = g.tags ∧
        HoonMap.get g'.blocks g.bo = some b ∧ ∀ o', o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  refine ⟨g.bo, _, emit_apply b g, rfl, ?_⟩
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  simp only at hd
  subst hd
  have hne : ∀ o', o' ≠ bo → HoonMap.get (HoonMap.put blocks bo b) o' = HoonMap.get blocks o' := fun o' h => by
    simp only [HoonMap.get_put, if_neg h]
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · refine Up.step (Up.refl _) (k := bo) (Nat.le_refl _) rfl (Nat.le_refl _) (Nat.le_succ _) (fun o' h => ?_)
      (fun o' h => ?_) (fun o' h => ?_) (fun _ h => h) (fun _ h => Or.inl h) (fun o' h' h => ?_) (fun h => h.emit hb rfl)
      (fun h x => gx_emit hb rfl h x)
      (fun x ⟨k, b0, hk, e, j, hj, hx⟩ => by
        simp only at hk
        exact ⟨k, b0, by simp only [Gen.emitted]; omega,
          by simp only [Gen.emitted, Bool.false_eq_true, if_false]; rw [hne k (Nat.ne_of_lt hk)]; exact e, j, hj, hx⟩)
      (fun h => h.step (Nat.le_refl _) (fun y b' e' => by
        simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put] at e'
        split at e'
        · cases e'; exact Or.inr fun j hj r hr => (hb.2 j (finJumps_finTs hj)).2.2 r hr
        · exact Or.inl ⟨b', e', rfl⟩) (CondUp.of_eq rfl))
      (ReachK.of_below (by simp only [Gen.emitted]; omega) fun x hx => by
        simp only [Gen.emitted, Bool.false_eq_true, if_false]; exact hne x (Nat.ne_of_lt hx))
      (fun _ _ => OldF.of_below (by simp only [Gen.emitted]; omega) fun x hx => by
        simp only [Gen.emitted, Bool.false_eq_true, if_false]; exact hne x (Nat.ne_of_lt hx))
    · unfold HasB at h ⊢
      simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put]
      split
      · rfl
      · exact h
    · simp only [Gen.emitted, Bool.false_eq_true, if_false]
      exact hne o' (Nat.ne_of_lt h)
    · unfold HasB at h ⊢
      simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put] at h
      split at h
      · rename_i e; exact Or.inr (by simp only [Gen.emitted]; omega)
      · exact Or.inl h
    · exact notHop_congr (by simp only [Gen.emitted, Bool.false_eq_true, if_false]; exact hne o' (Nat.ne_of_lt h')) h
  · unfold HasB
    simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put, if_true, Option.isSome_some]
  · simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put, if_true]
  · simp only [Gen.emitted, Bool.false_eq_true, if_false]
    exact hne

/-! ## Ops in front of bodies only -/

/-- **Every block of `g'` is a block of `g` with the same parameters and end, and a body that is
empty only if it was** (ops put in front; no new block): what `+kern` does to the blocks. -/
def Bod (g g' : Gen Map) : Prop :=
  ∀ o b', HoonMap.get g'.blocks o = some b' →
    ∃ b, HoonMap.get g.blocks o = some b ∧ b'.par = b.par ∧ b'.fin = b.fin ∧ (b'.body = [] → b.body = [])

theorem Bod.of_eq {g g' : Gen Map} (h : g'.blocks = g.blocks) : Bod g g' :=
  fun o b' e => ⟨b', by rw [← h]; exact e, rfl, rfl, fun x => x⟩

theorem Bod.trans {a b c : Gen Map} (h1 : Bod a b) (h2 : Bod b c) : Bod a c := fun o b' e => by
  obtain ⟨b1, e1, p1, f1, n1⟩ := h2 o b' e
  obtain ⟨b0, e0, p0, f0, n0⟩ := h1 o b1 e1
  exact ⟨b0, e0, p1.trans p0, f1.trans f0, fun x => n0 (n1 x)⟩

theorem OnlyRe.bod {g g' : Gen Map} (h : OnlyRe g g') : Bod g g' := by
  obtain ⟨k, rfl, -⟩ := h
  exact Bod.of_eq rfl

/-- `+add-ops` puts ops in front of one body. -/
theorem addOps_bod {g g' : Gen Map} {o : Nat} {ops : List Pole} {u : Unit} (e : (addOps o ops : CM Map Unit) g = some (u, g')) :
    Bod g g' := by
  unfold addOps at e
  split at e
  · cases e; exact Bod.of_eq rfl
  · obtain ⟨b, eb, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    intro o' b' e'
    simp only [HoonMap.get_put] at e'
    split at e'
    · rename_i ho
      cases e'
      exact ⟨b, by rw [ho]; exact eb, rfl, rfl, fun x => (List.append_eq_nil_iff.mp x).2⟩
    · exact ⟨b', e', rfl, rfl, fun x => x⟩

/-- `+proxy` keeps the blocks, the tags and the label counter. -/
theorem proxy_same {g g' : Gen Map} {r o p : Nat} (e : (proxy r o : CM Map Nat) g = some (p, g')) :
    g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ g'.bo = g.bo := by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl⟩
  · cases ht : HoonMap.get g.tags o with
    | none => rw [ht] at e; cases e
    | some t => rw [ht] at e; cases e; exact ⟨rfl, rfl, rfl⟩

/-! ## `+walk-lazy` -/

/-- **`P` at every node a walk visits**: the block and sure need at the top, and of every entry
(fork or bond, to any depth). -/
def Nodes (P : Nat → Sure S → Prop) (o : Nat) (l : Lazy S) : Prop := P o l.sure ∧ ∀ e ∈ entries l, P e.1 e.2.sure

theorem nodes_mono {P Q : Nat → Sure S → Prop} (h : ∀ o s, P o s → Q o s) {o : Nat} {l : Lazy S}
    (hn : Nodes P o l) : Nodes Q o l := ⟨h _ _ hn.1, fun e he => h _ _ (hn.2 e he)⟩

section Walk
variable {f : Nat → Sure S → CM Map Unit} {I : Gen Map → Prop} {P : Nat → Sure S → Prop}
  (hf : ∀ o s g, P o s → I g → Ret (f o s) g fun _ g' => I g')
include hf

mutual
/-- **`+walk-lazy` returns**, keeping an invariant `I` of the state, when its gate does at every
node with `P`. -/
theorem walkLazy_ret : ∀ (o : Nat) (l : Lazy S) (g : Gen Map), Nodes P o l → I g →
    Ret (walkLazy f o l) g fun _ g' => I g'
  | o, mk s fk bd, g, hn, hi => by
    unfold walkLazy
    refine Ret.bind (hf o s g hn.1 hi) fun _ g1 h1 => ?_
    split
    · exact Ret.pure h1
    · refine Ret.bind (walkForks_ret fk g1 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inr he)) h1) fun _ g2 h2 => ?_
      exact walkBonds_ret bd g2 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inl he)) h2

theorem walkForks_ret : ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))) (g : Gen Map),
    (∀ e ∈ forkEntries fk, P e.1 e.2.sure) → I g → Ret (walkForks f fk) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkForks; exact Ret.pure hi
  | ((oy, y), (on, n)) :: rest, g, hn, hi => by
    unfold walkForks
    have hy : Nodes P oy y := ⟨hn (oy, y) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    have hnn : Nodes P on n := ⟨hn (on, n) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    refine Ret.bind (walkLazy_ret oy y g hy hi) fun _ g1 h1 => ?_
    refine Ret.bind (walkLazy_ret on n g1 hnn h1) fun _ g2 h2 => ?_
    exact walkForks_ret rest g2 (fun e he => hn e (by simp [forkEntries, he])) h2

theorem walkBonds_ret : ∀ (bd : List (Nat × Lazy S)) (g : Gen Map),
    (∀ e ∈ bondEntries bd, P e.1 e.2.sure) → I g → Ret (walkBonds f bd) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkBonds; exact Ret.pure hi
  | (o, l) :: rest, g, hn, hi => by
    unfold walkBonds
    have hl : Nodes P o l := ⟨hn (o, l) (by simp [bondEntries]), fun e he => hn e (by simp [bondEntries, he])⟩
    refine Ret.bind (walkLazy_ret o l g hl hi) fun _ g1 h1 => ?_
    exact walkBonds_ret rest g1 (fun e he => hn e (by simp [bondEntries, he])) h1
end

end Walk

/-! ## One text of `+mede` and `+collapse-lazy-atom` for both monads (track W11)

`+mede` and `+collapse-lazy-atom` read `soft.gen` only through `+crash-need` and the walk of their
monad.  `medeLoopT`, `medeLT`, `collapseGateT`, `collapseLT` are their texts over a lift `lf` of
`CM`, a walk `walk` and the crash step `cr`; the lemmas below are proved once over them, from
`LiftRet lf`, `WalkRet walk`, `CrashRet cr`.  `CM` is the instance (`fun m => m`, `walkLazy`,
`crashNeed`: `medeL_eqT`, `collapseLazyAtomL_eqT`), `CMS` the other (`liftS`, `walkLazyS`,
`crashNeedS`, `Ska/RunTotalSoft.lean`). -/

section Texts
variable {σ : Type}

/-- **A walk that returns**, keeping an invariant of the state, when its gate does at every node
(`walkLazy_ret`: `walkRet_lazy`; `walkLazyS_ret`). -/
def WalkRet (walk : (Nat → Sure S → StateT σ Option Unit) → Nat → Lazy S → StateT σ Option Unit) : Prop :=
  ∀ {f : Nat → Sure S → StateT σ Option Unit} {I : σ → Prop} {P : Nat → Sure S → Prop},
    (∀ o s g, P o s → I g → Ret (f o s) g fun _ g' => I g') →
    ∀ o l g, Nodes P o l → I g → Ret (walk f o l) g fun _ g' => I g'

theorem walkRet_lazy : WalkRet (S := S) (walkLazy (Map := Map)) := fun hf => walkLazy_ret hf

/-- **A `+crash-need` that returns** where the block is there, from an `ok` state, keeping `ok`
(track L1: the soft branch adds to the entry's `head`; track W21: a register it reads is below the
counter, the source the soft branch asks for).  Track W25: the register is no register of the need
unless the block is in `Δ` (the fresh `%bom` of `+collapse-lazy-atom`), and at an atom the need's
registers are below the counter: the soft branch asks from a source off the need (`ReqTop`).
Track W27c: the block is in `Δ` or tagged (its body grows: a soft `last` is neither). -/
def CrashRet [HasGen σ Map] (cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit) : Prop :=
  ∀ {Δ : Nat → Prop} (o : Nat) (atom : Sum Nat Nat) (ned : Need) (g : σ), HasB (HasGen.gen g) o →
    (Δ o ∨ HasT (HasGen.gen g) o) →
    (∀ p, atom = Sum.inr p → p < (HasGen.gen g).re ∧ (¬ NMem ned p ∨ Δ o)) →
    (∀ n, atom = Sum.inl n → ∀ x, NMem ned x → x < (HasGen.gen g).re) → HasGen.ok Δ g →
    Ret (cr o atom ned) g fun _ g' => Up (HasGen.gen g) (HasGen.gen g') ∧ HasGen.ok Δ g'

/-- The loop of `+mede` (`medeLoop`, `medeLoopS`) over a lift and a crash step. -/
def medeLoopT (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit)
    (o : Nat) : Noun → Need → StateT σ Option Unit
  | _, Need.none => pure ()
  | som, Need.this r => lf (addOps o [Pole.imm som r])
  | Noun.atom n, Need.pair p q => cr o (Sum.inl n) (Need.pair p q)
  | Noun.cell a b, Need.pair p q => do medeLoopT lf cr o a p; medeLoopT lf cr o b q
  | Noun.atom n, Need.both r h t => cr o (Sum.inl n) (Need.both r h t)
  | Noun.cell a b, Need.both r h t => do
      lf (addOps o [Pole.imm (C a b) r])
      medeLoopT lf cr o a h
      medeLoopT lf cr o b t

/-- `+mede` (`medeL`, `medeLS`) over a lift, a walk and a crash step. -/
def medeLT [HasGen σ Map] (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (walk : (Nat → Sure S → StateT σ Option Unit) → Nat → Lazy S → StateT σ Option Unit)
    (cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit) (th : Jmp) (som : Noun) (laz : Lazy S) :
    StateT σ Option Nat := do
  let o ← lf (emit ⟨[], [], Termin.hop th⟩)
  let s ← get
  if (HasGen.gen s).drop then pure o else do
    walk (fun o sur => do
      let ned ← lf (sureRequireLook sur)
      medeLoopT lf cr o som ned) o laz
    pure o

/-- The gate of `+collapse-lazy-atom` (`collapseGate`, `collapseGateS`) over a lift and a crash
step. -/
def collapseGateT (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit) (r o oLaz : Nat) (sur : Sure S) :
    StateT σ Option Unit := do
  let ned ← lf (sureRequireLook sur)
  match ned with
  | Need.none => pure ()
  | Need.this r' =>
    if r = r' then pure () else lf (do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      addOps oLaz [Pole.mov src r'])
  | _ => do
    let src ← lf (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
    cr oLaz (Sum.inr src) ned

/-- `+collapse-lazy-atom` (`collapseLazyAtomL`, `collapseLazyAtomLS`) over a lift, a walk and a
crash step. -/
def collapseLT [HasGen σ Map] (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (walk : (Nat → Sure S → StateT σ Option Unit) → Nat → Lazy S → StateT σ Option Unit)
    (cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit) (nex : NextL S) :
    StateT σ Option (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalentL nex.laz then pure Option.none else do
  let nedSure ← lf (sureRequireLook nex.laz.sure)
  let (r, there) ← lf (match nedSure with
    | Need.this r => pure (r, nex.th.there)
    | Need.none => do let r ← re; pure (r, nex.th.there)
    | Need.pair _ _ => do
        let r ← re
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o)
    | Need.both r _ _ => do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o) : CM Map (Nat × Nat))
  let s ← get
  if (HasGen.gen s).drop then pure (some (r, there)) else do
    walk (collapseGateT lf cr r there) there (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)
    pure (some (r, there))

end Texts

/-- `medeLoop` is the text at `CM`. -/
theorem medeLoop_eqT (o : Nat) : ∀ (ned : Need) (som : Noun),
    (medeLoop o som ned : CM Map Unit) = medeLoopT (fun m => m) crashNeed o som ned := by
  intro ned
  induction ned with
  | none => intro som; simp only [medeLoop, medeLoopT]
  | this r => intro som; simp only [medeLoop, medeLoopT]
  | pair p q ihp ihq => intro som; cases som <;> simp only [medeLoop, medeLoopT, ihp, ihq]
  | both r h t ihh iht => intro som; cases som <;> simp only [medeLoop, medeLoopT, ihh, iht]

theorem medeL_eqT (th : Jmp) (som : Noun) (laz : Lazy S) :
    (medeL th som laz : CM Map Nat) = medeLT (fun m => m) walkLazy crashNeed th som laz := by
  unfold medeL medeLT
  simp only [medeLoop_eqT]
  rfl

theorem collapseLazyAtomL_eqT :
    (collapseLazyAtomL : NextL S → CM Map (Option (Nat × Nat))) = collapseLT (fun m => m) walkLazy crashNeed := rfl

/-! ## `+kern`, `+kerf` -/

/-- **The tail of the gate of `+kern`** (`+kern-need`, then its ops into the block), over a lift
that returns (track W10: the gate of `+kern` and of the soft `kernS` share it).  Track W27b: the
block is in `Δ` or tagged (its body grows). -/
theorem kernTail_ret {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl' : LiftRet lf)
    {g0 : Gen Map} {r oLaz s : Nat} {ned : Need} (hb : HasB g0 oLaz) {g2 : σ} (hs : ¬ NMem ned s)
    (s2 : s < (HasGen.gen g2).re) (b2 : ∀ x, NMem ned x → x < (HasGen.gen g2).re)
    (d2 : (HasGen.gen g2).drop = false) (r2 : r < (HasGen.gen g2).re) (u2 : Up g0 (HasGen.gen g2))
    (bd2 : Bod g0 (HasGen.gen g2)) (k2 : HasGen.ok Δ g2) (hT : Δ oLaz ∨ HasT g0 oLaz) :
    Ret (lf (kernNeed s ned) >>= fun ops => lf (addOps oLaz ops)) g2 fun _ g' =>
      (HasGen.gen g').drop = false ∧ r < (HasGen.gen g').re ∧ Up g0 (HasGen.gen g') ∧ Bod g0 (HasGen.gen g') ∧
        HasGen.ok Δ g' := by
  refine Ret.bind (hl' (kernLoop_ret ned s [] (HasGen.gen g2) hs b2 s2)) fun ops g3 h3 => ?_
  obtain ⟨h3, t3⟩ := h3
  have k3 := OkUp.up t3 k2 h3.up.frOff (fb_kernLoop _ _ _)
  have u3 : Up g0 (HasGen.gen g3) := u2.trans h3.up
  refine (hl' ((addOps_ret (u3.blocks _ hb) ops).spec fun _ _ e => addOps_bod e)).mono fun _ g4 h4 => ?_
  obtain ⟨h4, t4⟩ := h4
  -- (track W27b) the ops go into a block of `Δ` or a tagged one
  have k4 : HasGen.ok Δ g4 := OkUp.up t4 k3 h4.1.1.frOff (FB.addOps' _ (hT.imp id (u3.tags _)))
  exact ⟨h4.1.1.drop.trans (h3.up.drop.trans d2), by have := h3.le; have := h4.1.2; omega, u3.trans h4.1.1,
    (bd2.trans h3.bod).trans h4.2, k4⟩

/-- **The gate of `+kern` returns** at a node whose sure need looks at no axis `0` and has its
registers below `r`, where the block is there and (unless it is the walk's own block) has a tag:
the state stays in `%run` mode above `g0`, `r` below the counter.  Over a lift that returns, with
the gate's last step `K` (track W10: `+kern-need` and the ops in `CM`, `kernTail_ret`; at a soft
block `+soft-ask` in `CMS`). -/
theorem kernGate_ret {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl' : LiftRet lf)
    {K : Need → Nat → StateT σ Option Unit} {g0 : Gen Map} {r o oLaz : Nat} {sur : Sure S} (hl : LokOK sur)
    (hr : ∀ x, NMem sur.ned x → x < r) (hb : HasB g0 oLaz) (ht : oLaz ≠ o → HasT g0 oLaz)
    (hK : ∀ (ned : Need) (s : Nat) (g2 : σ), ¬ NMem ned s → s < (HasGen.gen g2).re →
      (∀ x, NMem ned x → x < (HasGen.gen g2).re) → (HasGen.gen g2).drop = false → r < (HasGen.gen g2).re →
      Up g0 (HasGen.gen g2) → Bod g0 (HasGen.gen g2) → HasGen.ok Δ g2 →
      Ret (K ned s) g2 fun _ g' => (HasGen.gen g').drop = false ∧ r < (HasGen.gen g').re ∧ Up g0 (HasGen.gen g') ∧
        Bod g0 (HasGen.gen g') ∧ HasGen.ok Δ g')
    {g : σ} (hi : (HasGen.gen g).drop = false ∧ r < (HasGen.gen g).re ∧ Up g0 (HasGen.gen g) ∧ Bod g0 (HasGen.gen g) ∧
      HasGen.ok Δ g) :
    Ret (lf (sureRequireLook sur) >>= fun ned => if ned = Need.none then pure () else
      (if oLaz = o then pure r else lf (proxy r oLaz)) >>= fun src => K ned src) g fun _ g' =>
      (HasGen.gen g').drop = false ∧ r < (HasGen.gen g').re ∧ Up g0 (HasGen.gen g') ∧ Bod g0 (HasGen.gen g') ∧
        HasGen.ok Δ g' := by
  obtain ⟨hd, hrg, hu, hbd, hok⟩ := hi
  refine Ret.bind (hl' (sureRequireLook_ret hl (HasGen.gen g))) fun ned g1 h1 => ?_
  obtain ⟨⟨o1, hm⟩, t1⟩ := h1
  have k1 := OkUp.up t1 hok o1.up.frOff (FB.sureRequireLook' _)
  have u1 : Up g0 (HasGen.gen g1) := hu.trans o1.up
  have d1 : (HasGen.gen g1).drop = false := o1.up.drop.trans hd
  have r1 : r < (HasGen.gen g1).re := Nat.lt_of_lt_of_le hrg o1.le
  have hb1 : ∀ x, NMem ned x → x < (HasGen.gen g1).re := fun x hx => by
    rcases hm x hx with h | h
    · exact Nat.lt_trans (hr x h) r1
    · exact h.2
  have bd1 : Bod g0 (HasGen.gen g1) := hbd.trans o1.bod
  split
  · exact Ret.pure ⟨d1, r1, u1, bd1, k1⟩
  · have src : Ret (if oLaz = o then Pure.pure r else lf (proxy r oLaz) : StateT σ Option Nat) g1 fun s g2 =>
        ¬ NMem ned s ∧ s < (HasGen.gen g2).re ∧ (∀ x, NMem ned x → x < (HasGen.gen g2).re) ∧
          (HasGen.gen g2).drop = false ∧ r < (HasGen.gen g2).re ∧ Up g0 (HasGen.gen g2) ∧ Bod g0 (HasGen.gen g2) ∧
          HasGen.ok Δ g2 := by
      by_cases ho : oLaz = o
      · rw [if_pos ho]
        refine Ret.pure ⟨fun hx => ?_, r1, hb1, d1, r1, u1, bd1, k1⟩
        rcases hm r hx with h | h
        · exact Nat.lt_irrefl _ (hr r h)
        · omega
      · rw [if_neg ho]
        refine (hl' ((proxy_ret (u1.tags _ (ht ho)) (Nat.lt_of_lt_of_le hrg o1.le)).spec fun _ _ e =>
          proxy_same e)).mono fun p g2 h => ?_
        obtain ⟨⟨⟨rfl, u2, e2⟩, bl2, -⟩, t2⟩ := h
        exact ⟨fun hx => Nat.lt_irrefl _ (hb1 _ hx), by omega, fun x hx => by have := hb1 x hx; omega,
          u2.drop.trans d1, by omega, u1.trans u2, bd1.trans (Bod.of_eq bl2), OkUp.up t2 k1 u2.frOff (FB.proxy' _ _)⟩
    refine Ret.bind src fun s g2 h2 => ?_
    obtain ⟨hs, s2, b2, d2, r2, u2, bd2, k2⟩ := h2
    exact hK ned s g2 hs s2 b2 d2 r2 u2 bd2 k2

/-- **`+kern` returns** at block `o` when no sure need of the lazy need looks at axis `0`, every
register of it is below the counter, block `o` and every entry's block are there, and every
entry's block has a tag.  Its register is the counter. -/
theorem kern_ret {o : Nat} {laz : Lazy S} {g : Gen Map} (hd : g.drop = false)
    (hn : Nodes (fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.re) ∧ HasB g oL ∧ (oL ≠ o → HasT g oL)) o laz) :
    Ret (kern o laz : CM Map Nat) g fun r g' => r = g.re ∧ g'.drop = false ∧ g.re < g'.re ∧ Up g g' ∧ Bod g g' := by
  rw [kern_eq]
  refine Ret.bind (ret_re g) fun r g1 e => ?_
  obtain ⟨rfl, hg1⟩ := e
  have u0 : Up g g1 := by rw [hg1]; exact (OnlyRe.succ g).up
  have d1 : g1.drop = false := u0.drop.trans hd
  have r1 : g1.re = g.re + 1 := by rw [hg1]
  have bd0 : Bod g g1 := by rw [hg1]; exact Bod.of_eq rfl
  clear hg1
  refine Ret.bind (ret_get g1) fun x g1' e => ?_
  rw [e.1, e.2]
  simp only [d1, Bool.false_eq_true, if_false]
  refine Ret.bind (walkLazy_ret (I := fun g' => g'.drop = false ∧ g.re < g'.re ∧ Up g1 g' ∧ Bod g1 g')
    (P := fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.re) ∧ HasB g1 oL ∧ (oL ≠ o → HasT g1 oL))
    (fun oL s g' hp hi => (kernGate_ret (Δ := (· = o)) liftRet_id
      (K := fun ned src => (if noSoft oL then fun _ => Option.none else kernNeed src ned >>= fun ops => addOps oL ops))
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 (fun ned src g2 hs s2 b2 d2 r2 u2 bd2 k2 => by
        simp only [noSoft, Bool.false_eq_true, if_false]
        exact kernTail_ret liftRet_id hp.2.2.1 hs s2 b2 d2 r2 u2 bd2 k2
          (if h : oL = o then Or.inl h else Or.inr (hp.2.2.2 h)))
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hasGen_ok (· = o) _⟩).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) o laz g1
    (nodes_mono (fun oL s h => ⟨h.1, h.2.1, u0.blocks _ h.2.2.1, fun ho => u0.tags _ (h.2.2.2 ho)⟩) hn)
    ⟨d1, by omega, Up.refl _, Bod.of_eq rfl⟩) fun _ g2 h2 => ?_
  exact Ret.pure ⟨rfl, h2.1, h2.2.1, u0.trans h2.2.2.1, bd0.trans h2.2.2.2⟩

/-- **`+kerf` returns** from a state in `%run` mode when no sure need of the lazy need looks at
axis `0`, every register of it is below the counter, and every entry's block is there and has a
tag.  Its block is the label counter and its register the register counter. -/
theorem kerf_ret {nex : NextL S} {g : Gen Map} (hd : g.drop = false)
    (hn : Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < g.re) 0 nex.laz)
    (hb : ∀ e ∈ entries nex.laz, HasB g e.1 ∧ HasT g e.1) (ha : nex.th.args = []) (hth : HasB g nex.th.there) :
    Ret (kerf nex : CM Map (Nat × Nat)) g fun p g' =>
      p = (g.bo, g.re) ∧ g'.drop = false ∧ Up g g' ∧ HasB g' g.bo ∧ g.re < g'.re ∧
        ∀ o b', HoonMap.get g'.blocks o = some b' →
          (o = g.bo ∧ b'.par = [] ∧ b'.fin = Termin.hop nex.th) ∨
          (o ≠ g.bo ∧ ∃ b, HoonMap.get g.blocks o = some b ∧ b'.par = b.par ∧ b'.fin = b.fin ∧
            (b'.body = [] → b.body = [])) := by
  unfold kerf
  refine Ret.bind (emit_ret _ hd (blkN_hop ha hth)) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, -, -, e1, ne1⟩ := h1
  have d1 : g1.drop = false := u1.drop.trans hd
  refine Ret.bind (kern_ret (o := g.bo) (laz := nex.laz) d1 ⟨⟨hn.1.1, by rw [r1]; exact hn.1.2, b1,
      fun h => absurd rfl h⟩, fun e he => ⟨(hn.2 e he).1, by rw [r1]; exact (hn.2 e he).2,
      u1.blocks _ (hb e he).1, fun _ => u1.tags _ (hb e he).2⟩⟩) fun r g2 h2 => ?_
  obtain ⟨rfl, d2, lt2, u2, bd2⟩ := h2
  refine Ret.pure ⟨by rw [r1], d2, u1.trans u2, u2.blocks _ b1, by omega, fun o b' e' => ?_⟩
  obtain ⟨b, eb, hp, hf, hn'⟩ := bd2 o b' e'
  by_cases ho : o = g.bo
  · rw [ho, e1] at eb
    cases eb
    exact Or.inl ⟨ho, hp, hf⟩
  · rw [ne1 o ho] at eb
    exact Or.inr ⟨ho, b, eb, hp, hf, hn'⟩

/-! ## `+mede` -/

/-- `+crash-need` returns where the block is there. -/
theorem crashNeed_ret : CrashRet (σ := Gen Map) (crashNeed (Map := Map)) := by
  intro Δ o atom ned g hb _ _ _ _
  simp only [hasGen_gen] at hb ⊢
  unfold crashNeed
  cases atom with
  | inr p => exact (addOps_ret hb _).mono fun _ _ h => ⟨h.1, trivial⟩
  | inl n =>
    refine Ret.bind (ret_re g) fun r g1 e => ?_
    obtain ⟨rfl, rfl⟩ := e
    exact (addOps_ret (g := { g with re := g.re + 1 }) hb _).mono fun _ _ h => ⟨(OnlyRe.succ g).up.trans h.1, trivial⟩

section TextsRet
variable {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
  {walk : (Nat → Sure S → StateT σ Option Unit) → Nat → Lazy S → StateT σ Option Unit}
  {cr : Nat → Sum Nat Nat → Need → StateT σ Option Unit}

/-- The loop of `+mede` returns where the block is there, from an `ok` state (over a lift and a
crash step).  Track W27c: the block is in `Δ` or tagged (the ops go into it). -/
theorem medeLoop_ret (hl : LiftRet lf) (hc : CrashRet cr) (o : Nat) :
    ∀ (ned : Need) (som : Noun) (g : σ), HasB (HasGen.gen g) o → (Δ o ∨ HasT (HasGen.gen g) o) →
    (∀ x, NMem ned x → x < (HasGen.gen g).re) → HasGen.ok Δ g →
    Ret (medeLoopT lf cr o som ned) g fun _ g' => Up (HasGen.gen g) (HasGen.gen g') ∧ HasGen.ok Δ g' := by
  intro ned
  induction ned with
  | none => intro som g _ _ _ hk; unfold medeLoopT; exact Ret.pure ⟨Up.refl _, hk⟩
  | this r =>
    intro som g hb ho _ hk; unfold medeLoopT
    exact (hl.ok (addOps_ret hb _) hk (fun _ _ h => h.1.frOff) (FB.addOps' _ ho)).mono fun _ _ h => ⟨h.1.1, h.2⟩
  | pair p q ihp ihq =>
    intro som g hb ho hr hk
    cases som with
    | atom n => unfold medeLoopT; exact hc _ _ _ g hb ho (fun _ h => by cases h) (fun _ _ => hr) hk
    | cell a b =>
      unfold medeLoopT
      refine Ret.bind (ihp a g hb ho (fun x hx => hr x (Or.inl hx)) hk) fun _ g1 u1 => ?_
      exact (ihq b g1 (u1.1.blocks _ hb) (ho.imp id (u1.1.tags _))
        (fun x hx => Nat.lt_of_lt_of_le (hr x (Or.inr hx)) u1.1.re) u1.2).mono
        fun _ _ u2 => ⟨u1.1.trans u2.1, u2.2⟩
  | both r h t ihh iht =>
    intro som g hb ho hr hk
    cases som with
    | atom n => unfold medeLoopT; exact hc _ _ _ g hb ho (fun _ h => by cases h) (fun _ _ => hr) hk
    | cell a b =>
      unfold medeLoopT
      refine Ret.bind (hl.ok (addOps_ret hb _) hk (fun _ _ h => h.1.frOff) (FB.addOps' _ ho)) fun _ g1 u1 => ?_
      refine Ret.bind (ihh a g1 (u1.1.1.blocks _ hb) (ho.imp id (u1.1.1.tags _))
        (fun x hx => Nat.lt_of_lt_of_le (hr x (Or.inr (Or.inl hx))) u1.1.1.re) u1.2) fun _ g2 u2 => ?_
      exact (iht b g2 (u2.1.blocks _ (u1.1.1.blocks _ hb)) (ho.imp id ((u1.1.1.trans u2.1).tags _))
        (fun x hx => Nat.lt_of_lt_of_le (hr x (Or.inr (Or.inr hx))) (Nat.le_trans u1.1.1.re u2.1.re)) u2.2).mono fun _ _ u3 =>
        ⟨(u1.1.1.trans u2.1).trans u3.1, u3.2⟩

/-- **`+mede` returns** from a state in `%run` mode when no sure need of the lazy need looks at
axis `0` and every entry's block is there (track W27c: and has a tag).  Its block is the label
counter.  Over a lift, a walk and a crash step (track W11: `CM` and `CMS`).  Track W27c: the walk
runs off the block it emits, into which the loop writes. -/
theorem medeL_ret (hl : LiftRet lf) (hw : WalkRet walk) (hc : CrashRet cr) (th : Jmp) (som : Noun) {laz : Lazy S}
    {g : σ} (hd : (HasGen.gen g).drop = false)
    (hn : Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < (HasGen.gen g).re) 0 laz)
    (hb : ∀ e ∈ entries laz, HasB (HasGen.gen g) e.1 ∧ HasT (HasGen.gen g) e.1)
    (ha : th.args = []) (hth : HasB (HasGen.gen g) th.there) (hok : HasGen.ok Δ g) :
    Ret (medeLT lf walk cr th som laz) g fun o g' => o = (HasGen.gen g).bo ∧ (HasGen.gen g').drop = false ∧
      Up (HasGen.gen g) (HasGen.gen g') ∧ HasB (HasGen.gen g') (HasGen.gen g).bo ∧ HasGen.ok Δ g' := by
  unfold medeLT
  -- (track W27c) the walk runs off the emitted block too: the loop's ops go into it
  refine Ret.bind ((hl (emit_ret _ hd (blkN_hop ha hth))).mono (R := fun o g1 =>
    (o = (HasGen.gen g).bo ∧ Up (HasGen.gen g) (HasGen.gen g1) ∧ HasB (HasGen.gen g1) o ∧
      (HasGen.gen g1).bo = (HasGen.gen g).bo + 1) ∧ HasGen.ok (AddL Δ (HasGen.gen g).bo (HasGen.gen g1).bo) g1)
    fun _ _ h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2.1⟩, OkUp.grow h.2 hok h.1.2.1.frOff (FB.emit' _)⟩) fun o g1 h1 => ?_
  obtain ⟨⟨rfl, u1, b1, bo1⟩, k1⟩ := h1
  have d1 : (HasGen.gen g1).drop = false := u1.drop.trans hd
  have hΔ : AddL Δ (HasGen.gen g).bo (HasGen.gen g1).bo (HasGen.gen g).bo := Or.inr ⟨Nat.le_refl _, by omega⟩
  refine Ret.bind (m := (get : StateT σ Option σ)) (Q := fun x g1' => x = g1 ∧ g1' = g1) ⟨g1, g1, rfl, rfl, rfl⟩
    fun x g1' e => ?_
  rw [e.1, e.2]
  simp only [d1, Bool.false_eq_true, if_false]
  refine Ret.bind (hw (I := fun g' => (HasGen.gen g').drop = false ∧ Up (HasGen.gen g1) (HasGen.gen g') ∧
      HasGen.ok (AddL Δ (HasGen.gen g).bo (HasGen.gen g1).bo) g')
    (P := fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < (HasGen.gen g1).re) ∧ HasB (HasGen.gen g1) oL ∧
      (AddL Δ (HasGen.gen g).bo (HasGen.gen g1).bo oL ∨ HasT (HasGen.gen g1) oL))
    (fun oL s g' hp hi => ?_) (HasGen.gen g).bo laz g1
    ⟨⟨hn.1.1, fun x hx => Nat.lt_of_lt_of_le (hn.1.2 x hx) u1.re, b1, Or.inl hΔ⟩,
      fun e he => ⟨(hn.2 e he).1, fun x hx => Nat.lt_of_lt_of_le ((hn.2 e he).2 x hx) u1.re, u1.blocks _ (hb e he).1,
        Or.inr (u1.tags _ (hb e he).2)⟩⟩
    ⟨d1, Up.refl _, k1⟩) fun _ g2 h2 => ?_
  · refine Ret.bind (hl.ok (sureRequireLook_ret hp.1 (HasGen.gen g')) hi.2.2 (fun _ _ h => h.1.up.frOff)
      (FB.sureRequireLook' _)) fun ned g3 h3 => ?_
    have u3 : Up (HasGen.gen g1) (HasGen.gen g3) := hi.2.1.trans h3.1.1.up
    have nb3 : ∀ x, NMem ned x → x < (HasGen.gen g3).re := fun x hx => (h3.1.2 x hx).elim
      (fun h => Nat.lt_of_lt_of_le (hp.2.1 x h) (Nat.le_trans hi.2.1.re h3.1.1.le)) fun h => h.2
    refine (medeLoop_ret hl hc oL ned som g3 (u3.blocks _ hp.2.2.1) (hp.2.2.2.imp id (u3.tags _)) nb3 h3.2).mono
      fun _ g4 u4 => ?_
    exact ⟨u4.1.drop.trans (h3.1.1.up.drop.trans hi.1), u3.trans u4.1, u4.2⟩
  · exact Ret.pure ⟨rfl, h2.1, u1.trans h2.2.1, h2.2.1.blocks _ b1, HasGen.ok_mono h2.2.2 fun _ => Or.inl⟩

/-! ## `+collapse-lazy-atom` -/

/-- **The gate of `+collapse-lazy-atom` returns** at a node whose sure need looks at no axis
`0`, where the block is there and (unless it is the walk's own block) has a tag.  Over a lift
and a crash step (track W11).  Track W27c: at the walk's own block it writes only where that block
is in `Δ` or tagged (`hw`; the collapse root at the goal's target asks nothing). -/
theorem collapseGate_ret (hl : LiftRet lf) (hc : CrashRet cr) {g0 : Gen Map} {r o oLaz : Nat} {sur : Sure S}
    (hlo : LokOK sur) (hb : HasB g0 oLaz) (ht : oLaz ≠ o → HasT g0 oLaz) (hr : r < g0.re) (hsr : ∀ x, NMem sur.ned x → x < g0.re)
    (hq : oLaz = o → ¬ NMem sur.ned r ∨ Δ o ∨ (sureRequireLook sur : CM Map Need) = pure (Need.this r))
    (hw : oLaz = o → Δ o ∨ HasT g0 oLaz ∨ (sureRequireLook sur : CM Map Need) = pure (Need.this r)) {g : σ}
    (hi : (HasGen.gen g).drop = false ∧ Up g0 (HasGen.gen g) ∧ HasGen.ok Δ g) :
    Ret (collapseGateT lf cr r o oLaz sur) g fun _ g' =>
      (HasGen.gen g').drop = false ∧ Up g0 (HasGen.gen g') ∧ HasGen.ok Δ g' := by
  obtain ⟨hd, hu, hk⟩ := hi
  unfold collapseGateT
  refine Ret.bind (hl.ok ((sureRequireLook_ret hlo (HasGen.gen g)).spec fun _ _ e => e) hk
    (fun _ _ h => h.1.1.up.frOff) (FB.sureRequireLook' _)) fun ned g1 h1 => ?_
  obtain ⟨⟨⟨o1, hm⟩, e1⟩, k1⟩ := h1
  have u1 : Up g0 (HasGen.gen g1) := hu.trans o1.up
  have d1 : (HasGen.gen g1).drop = false := o1.up.drop.trans hd
  -- (track W25) the source is off the need: a proxy is fresh, `r` is old and off the sure need
  have nb1 : ∀ x, NMem ned x → x < (HasGen.gen g1).re := fun x hx => (hm x hx).elim
    (fun h => Nat.lt_of_lt_of_le (hsr x h) (Nat.le_trans hu.re o1.le)) fun h => h.2
  have src : Ret (if oLaz = o then Pure.pure r else proxy r oLaz : CM Map Nat) (HasGen.gen g1) fun s g2 =>
      g2.drop = false ∧ Up g0 g2 ∧ Up (HasGen.gen g1) g2 ∧ s < g2.re ∧
        ((oLaz = o ∧ s = r) ∨ ¬ NMem ned s) := by
    by_cases ho : oLaz = o
    · rw [if_pos ho]; exact Ret.pure ⟨d1, u1, Up.refl _, Nat.lt_of_lt_of_le hr u1.re, Or.inl ⟨ho, rfl⟩⟩
    · rw [if_neg ho]
      exact (proxy_ret (u1.tags _ (ht ho)) (Nat.lt_of_lt_of_le hr u1.re)).mono fun p g2 h => ⟨h.2.1.drop.trans d1, u1.trans h.2.1, h.2.1,
        by rw [h.1, h.2.2]; exact Nat.lt_succ_self _, Or.inr fun hx => by have := nb1 p hx; omega⟩
  -- the root of `+collapse-lazy-atom` in its branches `%this` / `%none` asks nothing
  by_cases h3 : oLaz = o ∧ (sureRequireLook sur : CM Map Need) = pure (Need.this r)
  · have : ned = Need.this r := by rw [h3.2] at e1; exact (congrArg Prod.fst (Option.some.inj e1)).symm
    subst this
    show Ret (if r = r then _ else _) g1 _
    rw [if_pos rfl]
    exact Ret.pure ⟨d1, u1, k1⟩
  -- (track W27c) elsewhere the block it writes is in `Δ` or tagged
  have wr : Δ oLaz ∨ HasT (HasGen.gen g1) oLaz := by
    by_cases ho : oLaz = o
    · rcases hw ho with h | h | h
      · exact Or.inl (by rw [ho]; exact h)
      · exact Or.inr (u1.tags _ h)
      · exact absurd ⟨ho, h⟩ h3
    · exact Or.inr (u1.tags _ (ht ho))
  split
  · exact Ret.pure ⟨d1, u1, k1⟩
  · split
    · exact Ret.pure ⟨d1, u1, k1⟩
    · refine (hl.ok (Q := fun _ g3 => g3.drop = false ∧ Up g0 g3 ∧ Up (HasGen.gen g1) g3)
        (Ret.bind src fun s g2 h2 => ?_) k1 (fun _ _ h => h.2.2.frOff)
        (FB.bind' (FB.ite' _ (FB.pure' _) (FB.proxy' _ _)) fun _ => FB.addOps' _ wr)).mono
        fun _ _ h => ⟨h.1.1, h.1.2.1, h.2⟩
      exact (addOps_ret (h2.2.1.blocks _ hb) _).mono fun _ g3 h3 =>
        ⟨h3.1.drop.trans h2.1, h2.2.1.trans h3.1, h2.2.2.1.trans h3.1⟩
  · refine Ret.bind (hl.ok src k1 (fun _ _ h => h.2.2.1.frOff) (FB.ite' _ (FB.pure' _) (FB.proxy' _ _)))
      fun s g2 h2 => ?_
    have off : ¬ NMem ned s ∨ Δ oLaz := by
      rcases h2.1.2.2.2.2 with ⟨ho, rfl⟩ | hs
      · rcases hq ho with h | h | h
        · exact Or.inl fun hx => (hm s hx).elim h fun h' => by have := hu.re; omega
        · exact Or.inr (ho ▸ h)
        · exact absurd ⟨ho, h⟩ h3
      · exact Or.inl hs
    exact (hc _ _ _ g2 (h2.1.2.1.blocks _ hb) (wr.imp id (h2.1.2.2.1.tags _))
      (fun p e => by cases e; exact ⟨h2.1.2.2.2.1, off⟩)
      (fun _ e => by cases e) h2.2).mono fun _ g3 h3 =>
      ⟨h3.1.drop.trans h2.1.1, h2.1.2.1.trans h3.1, h3.2⟩

/-- **`+collapse-lazy-atom` returns** from a state in `%run` mode when the jump passes no
argument, no sure need of the lazy need looks at axis `0`, the jump's block is there, and every
entry's block is there and has a tag; it answers where the need is not none-equivalent.  Over a
lift, a walk and a crash step (track W11). -/
theorem collapse_ret (hl : LiftRet lf) (hw : WalkRet walk) (hc : CrashRet cr) {nex : NextL S} {g : σ}
    (hd : (HasGen.gen g).drop = false) (ha : nex.th.args = [])
    (hn : Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < (HasGen.gen g).re) 0 nex.laz)
    (hth : HasB (HasGen.gen g) nex.th.there)
    (hb : ∀ e ∈ entries nex.laz, HasB (HasGen.gen g) e.1 ∧ HasT (HasGen.gen g) e.1)
    (nt : (∃ e ∈ entries nex.laz, e.1 = nex.th.there) → nex.laz.sure.ned = Need.none) (hok : HasGen.ok Δ g) :
    Ret (collapseLT lf walk cr nex) g fun a g' =>
      (HasGen.gen g').drop = false ∧ Up (HasGen.gen g) (HasGen.gen g') ∧
        (∀ r o, a = some (r, o) → HasB (HasGen.gen g') o) ∧ (noneEquivalentL nex.laz = false → a ≠ Option.none) ∧
        HasGen.ok Δ g' := by
  unfold collapseLT
  rw [if_neg (by simp [ha])]
  split
  · rename_i hne
    exact Ret.pure ⟨hd, Up.refl _, fun _ _ e => (by cases e), (fun h => by rw [h] at hne; cases hne), hok⟩
  · refine Ret.bind (hl.ok ((sureRequireLook_ret hn.1.1 (HasGen.gen g)).spec fun _ _ e => e) hok
      (fun _ _ h => h.1.1.up.frOff) (FB.sureRequireLook' _)) fun ned g1 h1 => ?_
    obtain ⟨⟨⟨o1, hm1⟩, e1⟩, k1⟩ := h1
    have u1 : Up (HasGen.gen g) (HasGen.gen g1) := o1.up
    have d1 : (HasGen.gen g1).drop = false := u1.drop.trans hd
    -- (track W25) where the walk asks at `there` with `r`: the root asks nothing (`%this`, `%none`:
    -- `sureRequireLook_root`), `r` is fresh or the root's need is not `[%none ~]` (then no entry is
    -- at `there`, `NOK.nt`), or `there` is the fresh `%bom` (`^`, `%both`)
    let PK : Nat × Nat → Gen Map → Prop := fun p g2 =>
      (p.2 = nex.th.there ∧ (sureRequireLook (⟨Need.this p.1, nex.laz.sure.lok⟩ : Sure S) : CM Map Need) =
          pure (Need.this p.1) ∧ ((HasGen.gen g).re ≤ p.1 ∨ nex.laz.sure.ned ≠ Need.none)) ∨
        ((HasGen.gen g1).bo ≤ p.2 ∧ p.2 < g2.bo)
    have root : ¬ PairB ned → ∀ n, (sureRequireLook (⟨n, nex.laz.sure.lok⟩ : Sure S) : CM Map Need) = pure n :=
      fun hp n => sureRequireLook_root e1 hp n
    refine Ret.bind (Q := fun (p : Nat × Nat) g2 => (HasGen.gen g2).drop = false ∧ Up (HasGen.gen g) (HasGen.gen g2) ∧
      HasB (HasGen.gen g2) p.2 ∧ p.1 < (HasGen.gen g2).re ∧ PK p (HasGen.gen g2) ∧
      HasGen.ok (AddL Δ (HasGen.gen g1).bo (HasGen.gen g2).bo) g2)
      ((hl (Q := fun (p : Nat × Nat) g2 => g2.drop = false ∧ Up (HasGen.gen g) g2 ∧ HasB g2 p.2 ∧
        Up (HasGen.gen g1) g2 ∧ p.1 < g2.re ∧ PK p g2) ?pick).mono
        fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2, OkUp.grow h.2 k1 h.1.2.2.2.1.frOff (by fbb)⟩)
      fun p g2 h2 => ?rest
    case pick =>
      split
      · rename_i _ r'
        have lr : r' < (HasGen.gen g1).re ∧ ((HasGen.gen g).re ≤ r' ∨ nex.laz.sure.ned ≠ Need.none) := by
          rcases hm1 r' rfl with h | h
          · exact ⟨Nat.lt_of_lt_of_le (hn.1.2 r' h) u1.re, Or.inr fun e => by rw [e] at h; exact h⟩
          · exact ⟨h.2, Or.inl h.1⟩
        exact Ret.pure ⟨d1, u1, u1.blocks _ hth, Up.refl _, lr.1, Or.inl ⟨rfl, root (fun h => h) _, lr.2⟩⟩
      · refine Ret.bind (ret_re (HasGen.gen g1)) fun r g2 e => ?_
        rw [e.1, e.2]
        exact Ret.pure ⟨d1, u1.trans (OnlyRe.succ _).up, u1.blocks _ hth, (OnlyRe.succ _).up,
          Nat.lt_succ_self _, Or.inl ⟨rfl, root (fun h => h) _, Or.inl (u1.re)⟩⟩
      · refine Ret.bind (ret_re (HasGen.gen g1)) fun r g2 e => ?_
        rw [e.1, e.2]
        refine Ret.bind (emit_ret _ (g := { (HasGen.gen g1) with re := (HasGen.gen g1).re + 1 }) d1 (blkN_nil rfl rfl))
          fun o g3 h3 => ?_
        obtain ⟨rfl, u3, b3, -, bo3, -⟩ := h3
        exact Ret.pure ⟨u3.drop.trans d1, (u1.trans (OnlyRe.succ _).up).trans u3, b3,
          (OnlyRe.succ _).up.trans u3, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) u3.re,
          Or.inr ⟨Nat.le_refl _, by rw [bo3]; exact Nat.lt_succ_self _⟩⟩
      · rename_i _ r' _ _
        have lr : r' < (HasGen.gen g1).re := by
          rcases hm1 r' (Or.inl rfl) with h | h
          · exact Nat.lt_of_lt_of_le (hn.1.2 r' h) u1.re
          · exact h.2
        refine Ret.bind (emit_ret _ d1 (blkN_nil rfl rfl)) fun o g3 h3 => ?_
        obtain ⟨rfl, u3, b3, -, bo3, -⟩ := h3
        exact Ret.pure ⟨u3.drop.trans d1, u1.trans u3, b3, u3, Nat.lt_of_lt_of_le lr u3.re,
          Or.inr ⟨Nat.le_refl _, by rw [bo3]; exact Nat.lt_succ_self _⟩⟩
    obtain ⟨r, there⟩ := p
    obtain ⟨d2, u2, b2, r2, pk, k2⟩ := h2
    refine Ret.bind (m := (get : StateT σ Option σ)) (Q := fun x g2' => x = g2 ∧ g2' = g2) ⟨g2, g2, rfl, rfl, rfl⟩
      fun x g2' e => ?_
    rw [e.1, e.2]
    simp only [d2, Bool.false_eq_true, if_false]
    have he : entries (mk (⟨Need.this r, nex.laz.sure.lok⟩ : Sure S) nex.laz.fork nex.laz.bond) = entries nex.laz := by
      cases nex.laz; rfl
    let Δ' := AddL Δ (HasGen.gen g1).bo (HasGen.gen g2).bo
    have hbom : (HasGen.gen g1).bo ≤ there ∧ there < (HasGen.gen g2).bo → Δ' there := Or.inr
    refine Ret.bind (hw (I := fun g' => (HasGen.gen g').drop = false ∧ Up (HasGen.gen g2) (HasGen.gen g') ∧
      HasGen.ok Δ' g')
      (P := fun oL s => (LokOK s ∧ ∀ x, NMem s.ned x → x < (HasGen.gen g2).re) ∧ HasB (HasGen.gen g2) oL ∧
        (oL ≠ there → HasT (HasGen.gen g2) oL) ∧
        (oL = there → ¬ NMem s.ned r ∨ Δ' there ∨ (sureRequireLook s : CM Map Need) = pure (Need.this r)) ∧
        (oL = there → Δ' there ∨ HasT (HasGen.gen g2) oL ∨ (sureRequireLook s : CM Map Need) = pure (Need.this r)))
      (fun oL s g' hp hi => collapseGate_ret hl hc hp.1.1 hp.2.1 hp.2.2.1 r2 hp.1.2 hp.2.2.2.1 hp.2.2.2.2 hi) there _ g2
      ⟨⟨⟨hn.1.1, fun x hx => by rw [show x = r from hx]; exact r2⟩, b2, fun h => absurd rfl h, fun _ => pk.elim (fun h => Or.inr (Or.inr h.2.1))
        fun h => Or.inr (Or.inl (hbom h)), fun _ => pk.elim (fun h => Or.inr (Or.inr h.2.1)) fun h => Or.inl (hbom h)⟩,
        fun e hm => by
        rw [he] at hm
        refine ⟨⟨(hn.2 e hm).1, fun x hx => Nat.lt_of_lt_of_le ((hn.2 e hm).2 x hx) u2.re⟩, u2.blocks _ (hb e hm).1, fun _ => u2.tags _ (hb e hm).2,
          fun heq => ?_, fun _ => Or.inr (Or.inl (u2.tags _ (hb e hm).2))⟩
        rcases pk with ⟨ht, -, hr | hr⟩ | h
        · exact Or.inl fun hx => by have := (hn.2 e hm).2 r hx; omega
        · exact absurd (nt ⟨e, hm, heq.trans ht⟩) hr
        · exact Or.inr (Or.inl (hbom h))⟩
      ⟨d2, Up.refl _, k2⟩) fun _ g3 h3 => ?_
    exact Ret.pure ⟨h3.1, u2.trans h3.2.1, fun _ _ e => by cases e; exact h3.2.1.blocks _ b2, (fun _ h => by cases h),
      HasGen.ok_mono h3.2.2 fun _ h => Or.inl h⟩

end TextsRet

/-! ## `+compile-unary` after the run -/

/-- **What a run's result has to meet for `+kerf` at the top** (the first half of step 5): the
state is in `%run` mode, no sure need of the result looks at axis `0`, its registers are below
the counter, and the block of every entry is there and has a tag. -/
structure KerfPre (g : Gen Map) (nex : NextL S) : Prop where
  drop : g.drop = false
  nodes : Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < g.re) 0 nex.laz
  labs : ∀ e ∈ entries nex.laz, HasB g e.1 ∧ HasT g e.1
  args : nex.th.args = []
  th : HasB g nex.th.there

/-- **`+compile-unary` on a run `R` answers** when the run on `%done` returns a result with
`KerfPre`, and `+to-straight` returns on what `+kerf` leaves: `+kerf` itself returns
(`kerf_ret`). -/
theorem finishLUR_isSome [HoonMapKeys Map] {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {nm : Nomm}
    {nex : NextL S} {g1 : Gen Map} (hr : R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1))
    (hk : KerfPre g1 nex)
    (hs : ∀ (o sub : Nat) (g2 : Gen Map), kerf nex g1 = some ((o, sub), g2) →
      (toStraightF g2.cond g2.blocks (Need.this sub) o).isSome = true) :
    (finishLUR R nm).isSome = true := by
  obtain ⟨p, g2, e2, -⟩ := kerf_ret hk.drop hk.nodes hk.labs hk.args hk.th
  obtain ⟨o, sub⟩ := p
  unfold finishLUR
  rw [hr, Option.bind_some]
  show ((kerf nex g1).bind _).isSome = true
  rw [e2, Option.bind_some]
  exact hs o sub g2 e2

end Comp
end SkaModel
end Formalization
