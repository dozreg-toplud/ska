import lemmas.Ska.StInvStraight
import lemmas.Ska.RawInvCQ
import lemmas.Ska.RawInvCAT
import lemmas.Ska.RawInvSix6

/-!
# `RawSt` along the generator: the state invariant, the frame, the triple (track O6)

`Raw.finishLFCS2_stInv` / `finishLUCH_stInv` (`StInvStraight.lean`, track O5) take `RawSt` of the
blocks the run hands to `+to-straight` (`RunLFSt`, `RunLUSt`).  Here is the invariant of the
generator that gives it, executed at every sub-run of `runLCS2` on the registered corpus
(`checks/Ska/RawStRunCheck.lean`, nothing fails):

* **`RG g`**: no `drop`, `Ranked g` (`1 ≤ bo`, a rank falling along jumps, every jump below
  `bo`), every label below `bo`, `ArityOK`, `TwoNA`.  `RG.rawSt`: it gives `RawSt`.
* **`JFit g j`**: a jump a new block may hold: at least `1`, below `bo`, with the arity of the
  block at its target, and no argument when the target has no block yet (a label `+oo` reserved).
* **`Fr T g g'`**: the frame of a step: `bo` up, `drop` kept, every old block keeps its
  parameters, a block put at a reserved label has none, and every jump of `g'` into an old label
  is a jump the same block had in `g`, or goes to a label of `T` (the goal's targets and the old
  targets of the goal's lazy entries, which `+fork` re-points).  `JFit` is kept by every frame.
* **`GTrip π T A P m Q`**: the triple over any `StateT σ Option` whose state projects to a `Gen` by
  `π` (`CM`: `id`, `CMS`: `(·.g)`): from `RG` and `P`, a run of `m` keeps `RG`, has the frame
  `Fr T`, and meets `Q`.  `GTrip.bind'`, `pure'`, `fail`, `ite'`, `conseq`, `lift` (`liftS`), `quiet` (every
  `QM` step of `RawInvCQ.lean`), `emit'`.

The emitters made of `+emit` at a fresh label and quiet steps: `hr_splitL`, `hr_intoL`,
`hr_copyL`, `hr_pastL`, `hr_pastIfL`, `hr_lazyBound`, `hr_bombL`, `hr_simpleNextL`, `hr_kerf`,
`hr_lazyShut`, `hr_doneBlocks`, `hr_forl`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] {A : Nat → Prop}

/-! ## The state invariant, the jumps, the frame -/

/-- **The state invariant of the generator for `RawSt`**: no `drop`, `Ranked` (a rank falling
along jumps, every jump below `bo`), every label below `bo`, `ArityOK`, `TwoNA`. -/
structure RG (g : Comp.Gen Map) : Prop where
  drop : g.drop = false
  rk : Ranked g
  lab : ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo
  ar : Compiler.ArityOK g.blocks
  two : Compiler.TwoNA g.blocks

theorem RG.rawSt {g : Comp.Gen Map} (h : RG g) : RawSt g.blocks := ⟨h.rk.2.1, h.ar, h.two⟩

theorem RG.none {g : Comp.Gen Map} (h : RG g) {k : Nat} (hk : g.bo ≤ k) : HoonMap.get g.blocks k = Option.none := by
  cases e : HoonMap.get g.blocks k with
  | none => rfl
  | some b => exact absurd (h.lab k b e) (Nat.not_lt.mpr hk)

theorem rg_gen0 : RG (gen0 : Comp.Gen Map) where
  drop := rfl
  rk := ranked_gen0
  lab := fun k b hk => by simp [gen0, HoonMap.get_empty] at hk
  ar := fun o b j b2 hk => by simp [gen0, HoonMap.get_empty] at hk
  two := fun o b j hk => by simp [gen0, HoonMap.get_empty] at hk

/-- **A jump a new block may hold** at `g`: at least `1`, below `bo`, the arity of the block at
its target, and no argument to a reserved label. -/
def JFit (g : Comp.Gen Map) (j : Jmp) : Prop :=
  1 ≤ j.there ∧ j.there < g.bo ∧
    (∀ b, HoonMap.get g.blocks j.there = some b → j.args.length = b.par.length) ∧
    (HoonMap.get g.blocks j.there = Option.none → j.args = [])

/-- **The frame of a step**, with `T` the old labels it may jump into anew. -/
structure Fr (T : Nat → Prop) (g g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  drop : g'.drop = g.drop
  par : ∀ k b, HoonMap.get g.blocks k = some b → ∃ b', HoonMap.get g'.blocks k = some b' ∧ b'.par = b.par
  put : ∀ k b', HoonMap.get g.blocks k = Option.none → HoonMap.get g'.blocks k = some b' → k < g.bo → b'.par = []
  pred : ∀ k b', HoonMap.get g'.blocks k = some b' → ∀ j ∈ finJumps b'.fin, j.there < g.bo →
    T j.there ∨ ∃ b, HoonMap.get g.blocks k = some b ∧ j ∈ finJumps b.fin

theorem Fr.refl (T : Nat → Prop) (g : Comp.Gen Map) : Fr T g g :=
  ⟨Nat.le_refl _, rfl, fun _ b h => ⟨b, h, rfl⟩, fun _ _ h h' _ => (by rw [h] at h'; cases h'),
    fun k b' h j hj _ => Or.inr ⟨b', h, hj⟩⟩

theorem Fr.trans {T : Nat → Prop} {g0 g1 g2 : Comp.Gen Map} (a : Fr T g0 g1) (b : Fr T g1 g2) : Fr T g0 g2 where
  bo := Nat.le_trans a.bo b.bo
  drop := b.drop.trans a.drop
  par := fun k x hx => by
    obtain ⟨x1, h1, p1⟩ := a.par k x hx
    obtain ⟨x2, h2, p2⟩ := b.par k x1 h1
    exact ⟨x2, h2, p2.trans p1⟩
  put := fun k x h0 h2 hk => by
    cases h1 : HoonMap.get g1.blocks k with
    | none => exact b.put k x h1 h2 (Nat.lt_of_lt_of_le hk a.bo)
    | some x1 =>
      obtain ⟨x2, h2', p2⟩ := b.par k x1 h1
      rw [h2] at h2'; cases h2'
      rw [p2]; exact a.put k x1 h0 h1 hk
  pred := fun k x hx j hj hl => by
    rcases b.pred k x hx j hj (Nat.lt_of_lt_of_le hl a.bo) with t | ⟨x1, h1, j1⟩
    · exact Or.inl t
    · exact a.pred k x1 h1 j j1 hl

theorem Fr.mono {T T' : Nat → Prop} {g g' : Comp.Gen Map} (h : Fr T g g') (hT : ∀ t, T t → T' t) : Fr T' g g' :=
  ⟨h.bo, h.drop, h.par, h.put, fun k b hb j hj hl => (h.pred k b hb j hj hl).imp_left (hT _)⟩

/-- **Every frame keeps `JFit`.** -/
theorem JFit.fr {T : Nat → Prop} {g g' : Comp.Gen Map} {j : Jmp} (h : JFit g j) (F : Fr T g g') : JFit g' j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, Nat.lt_of_lt_of_le h2 F.bo, fun b' hb' => ?_, fun hn => ?_⟩
  · cases e : HoonMap.get g.blocks j.there with
    | some b =>
      obtain ⟨b'', hb'', p⟩ := F.par _ b e
      rw [hb'] at hb''; cases hb''
      rw [p]; exact h3 b e
    | none => rw [F.put _ b' e hb' h2, h4 e]; rfl
  · cases e : HoonMap.get g.blocks j.there with
    | some b =>
      obtain ⟨b'', hb'', _⟩ := F.par _ b e
      rw [hn] at hb''; cases hb''
    | none => exact h4 e

/-! ## Kept blocks -/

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

/-- **The blocks below `bo` off `A` keep their parameters and ends.** -/
def Keep (A : Nat → Prop) (g g' : Comp.Gen Map) : Prop := ∀ x, x < g.bo → ¬ A x → SameAt x g.blocks g'.blocks

theorem Keep.trans {A : Nat → Prop} {g0 g1 g2 : Comp.Gen Map} (h1 : Keep A g0 g1) (h2 : Keep A g1 g2)
    (hb : g0.bo ≤ g1.bo) : Keep A g0 g2 :=
  fun x hx ha => (h1 x hx ha).trans (h2 x (Nat.lt_of_lt_of_le hx hb) ha)

theorem Keep.mono {A A' : Nat → Prop} {g g' : Comp.Gen Map} (h : Keep A g g') (hA : ∀ x, A x → A' x) : Keep A' g g' :=
  fun x hx ha => h x hx fun a => ha (hA x a)

theorem Keep.refl (A : Nat → Prop) (g : Comp.Gen Map) : Keep A g g := fun x _ _ => SameAt.refl x _

/-- Blocks unchanged everywhere: every `Keep`. -/
theorem Keep.ofSame {A : Nat → Prop} {g g' : Comp.Gen Map} (h : ∀ y, y < g.bo → SameAt y g.blocks g'.blocks) :
    Keep A g g' := fun x hx _ => h x hx

/-! ## Quiet steps and `+emit` -/

/-- A quiet step keeps every label. -/
theorem quiet_sameAt {g g' : Comp.Gen Map} (h : RG g) (q : Quiet g g') : ∀ y, SameAt y g.blocks g'.blocks := fun y =>
  ⟨fun b hb => by
    by_cases hy : y < g.bo
    · exact q.1.keep y b hy hb
    · exact absurd (h.lab y b hb) hy,
   fun hn => by
    cases e' : HoonMap.get g'.blocks y with
    | none => rfl
    | some b' =>
      rcases q.1.new y b' e' with ⟨b, hb, -⟩ | ⟨l, u, -⟩
      · rw [hn] at hb; cases hb
      · rw [q.2] at u; omega⟩

/-- A step whose blocks are old blocks with their parameters and ends, `bo` up, keeps `RG`. -/
theorem rg_of_fins {g g' : Comp.Gen Map} (h : RG g) (hd : g'.drop = g.drop) (hbo : g.bo ≤ g'.bo)
    (hf : ∀ k b', HoonMap.get g'.blocks k = some b' → ∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin) :
    RG g' := by
  obtain ⟨⟨ρ, hρ⟩, har, htw⟩ := rawSt_of_fins h.rawSt hf
  refine ⟨hd.trans h.drop, ⟨Nat.le_trans h.rk.1 hbo, ⟨ρ, hρ⟩, fun k b' hk j hj => ?_⟩, fun k b' hk => ?_, har, htw⟩
  · obtain ⟨b, hb, -, e⟩ := hf k b' hk
    rw [e] at hj
    exact Nat.lt_of_lt_of_le (h.rk.2.2 k b hb j hj) hbo
  · obtain ⟨b, hb, -⟩ := hf k b' hk
    exact Nat.lt_of_lt_of_le (h.lab k b hb) hbo

theorem fr_of_fins {T : Nat → Prop} {g g' : Comp.Gen Map} (h : RG g) (hd : g'.drop = g.drop) (hbo : g.bo ≤ g'.bo)
    (hk : ∀ k b, HoonMap.get g.blocks k = some b → ∃ b', HoonMap.get g'.blocks k = some b' ∧ b'.par = b.par)
    (hf : ∀ k b', HoonMap.get g'.blocks k = some b' → ∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin) :
    Fr T g g' :=
  ⟨hbo, hd, hk, fun k b' h0 h1 _ => (by obtain ⟨b, hb, _⟩ := hf k b' h1; rw [h0] at hb; cases hb),
    fun k b' hb' j hj _ => by
      obtain ⟨b, hb, -, e⟩ := hf k b' hb'
      exact Or.inr ⟨b, hb, e ▸ hj⟩⟩

/-- **A quiet step** (`Quiet`: no label made) keeps `RG` and has every frame. -/
theorem rg_quiet {T : Nat → Prop} {g g' : Comp.Gen Map} (h : RG g) (q : Quiet g g') : RG g' ∧ Fr T g g' := by
  have hf : ∀ k b', HoonMap.get g'.blocks k = some b' → ∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin :=
    fun k b' hk => by
      rcases q.1.new k b' hk with e | ⟨l, u, -⟩
      · exact e
      · rw [q.2] at u; omega
  refine ⟨rg_of_fins h q.1.drop q.1.bo hf, fr_of_fins h q.1.drop q.1.bo (fun k b hb => ?_) hf⟩
  obtain ⟨b', hb', p, -⟩ := q.1.keep k b (h.lab k b hb) hb
  exact ⟨b', hb', p⟩

/-- **`+emit` of a block whose jumps are `JFit`** (a two-way end passing nothing) keeps `RG`; the
frame admits its jumps into old labels. -/
theorem rg_emit {T : Nat → Prop} {g : Comp.Gen Map} {b : Blob} (h : RG g) (hj : ∀ j ∈ finJumps b.fin, JFit g j)
    (hT : ∀ j ∈ finJumps b.fin, T j.there) (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = []) :
    RG (g.emitted b) ∧ Fr T g (g.emitted b) := by
  have hd := h.drop
  have em : ∀ k, HoonMap.get (g.emitted b).blocks k = if k = g.bo then some b else HoonMap.get g.blocks k := by
    intro k; simp only [Gen.emitted, hd, Bool.false_eq_true, if_false, HoonMap.get_put]
  have hput : (g.emitted b).blocks = HoonMap.put g.blocks g.bo b := by simp [Gen.emitted, hd]
  have R := rawSt_put h.rawSt (o := g.bo) (b := b) h.rk.1 (h.none (Nat.le_refl _))
    (fun k c hk j hjm => Nat.ne_of_lt (h.rk.2.2 k c hk j (by rw [← getJmps_eq]; exact hjm)))
    (fun j hjm => by
      rw [getJmps_eq] at hjm
      obtain ⟨j1, jl, ja, -⟩ := hj j hjm
      exact ⟨j1, Nat.ne_of_lt jl, ja⟩)
    (fun ht j hjm => h2 ht j (by rw [← getJmps_eq]; exact hjm))
  rw [← hput] at R
  obtain ⟨⟨ρ, hρ⟩, har, htw⟩ := R
  have b1 := h.rk.1
  refine ⟨⟨hd, ⟨Nat.le_trans b1 (Nat.le_succ _), ⟨ρ, hρ⟩, fun k c hk j hjm => ?_⟩, fun k c hk => ?_, har, htw⟩, ?_⟩
  · rw [em] at hk
    simp only [emitted_bo]
    split at hk
    · cases hk; exact Nat.lt_succ_of_lt (hj j hjm).2.1
    · exact Nat.lt_succ_of_lt (h.rk.2.2 k c hk j hjm)
  · rw [em] at hk
    simp only [emitted_bo]
    split at hk
    · rename_i e; rw [e]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.lab k c hk)
  · refine ⟨Nat.le_succ _, rfl, fun k c hc => ⟨c, ?_, rfl⟩, fun k c h0 h1 hk => ?_,
      fun k c hc j hjm hl => ?_⟩
    · rw [em, if_neg (Nat.ne_of_lt (h.lab k c hc))]; exact hc
    · rw [em, if_neg (Nat.ne_of_lt hk), h0] at h1; cases h1
    · rw [em] at hc
      split at hc
      · cases hc; exact Or.inl (hT j hjm)
      · exact Or.inr ⟨c, hc, hjm⟩

/-- `rg_emit` of a `%hop` (track M38: the state-level law for the steps of a spec). -/
theorem rg_hop {T : Nat → Prop} {g : Comp.Gen Map} {par : List Nat} {body : List Pole} {th : Jmp} (h : RG g)
    (hj : JFit g th) (hT : T th.there) :
    RG (g.emitted ⟨par, body, Termin.hop th⟩) ∧ Fr T g (g.emitted ⟨par, body, Termin.hop th⟩) := by
  have e : ∀ j ∈ finJumps (Termin.hop th), j = th := fun j hj => by simpa [finJumps] using hj
  exact rg_emit h (fun j h' => e j h' ▸ hj) (fun j h' => e j h' ▸ hT) (fun h2 => by cases h2)

/-- `+emit` makes a label whose `jmp0` is `JFit` when the block has no parameter. -/
theorem jfit_emitted {g : Comp.Gen Map} {b : Blob} (h : RG g) (hp : b.par = []) : JFit (g.emitted b) (jmp0 g.bo) := by
  refine ⟨h.rk.1, Nat.lt_succ_self _, fun b' hb' => ?_, fun hn => rfl⟩
  change HoonMap.get _ g.bo = _ at hb'
  rw [emitted_get g b h.drop] at hb'
  cases hb'; rw [hp]; rfl

/-! ## The triple -/

/-- **The triple**: from `RG` and `P`, a run of `m` keeps `RG`, has the frame `Fr T` and meets
`Q`; over any state `σ` that projects to a `Gen` by `π`: `Trip` (`RawInvCAT.lean`) at `RG` and
`Fr T`. -/
abbrev GTrip {σ α : Type} (π : σ → Comp.Gen Map) (T A : Nat → Prop) (P : σ → Prop) (m : StateT σ Option α)
    (Q : α → σ → Prop) : Prop :=
  Trip π RG (fun g g' => Fr T g g' ∧ Keep A g g') P m Q

namespace GTrip

variable {σ : Type} {π : σ → Comp.Gen Map} {T : Nat → Prop}

theorem pure' {α : Type} {P : σ → Prop} {Q : α → σ → Prop} {a : α} (h : ∀ s, P s → Q a s) :
    GTrip π T A P (pure a : StateT σ Option α) Q := Trip.pure' (fun g => ⟨Fr.refl T g, Keep.refl A g⟩) h

theorem bind' {α β : Type} {P : σ → Prop} {R : α → σ → Prop} {Q : β → σ → Prop}
    {m : StateT σ Option α} {f : α → StateT σ Option β} (hm : GTrip π T A P m R) (hf : ∀ a, GTrip π T A (R a) (f a) Q) :
    GTrip π T A P (m >>= f) Q :=
  Trip.bind' (fun _ _ _ a b => ⟨a.1.trans b.1, a.2.trans b.2 a.1.bo⟩) hm hf

theorem fail {α : Type} {P : σ → Prop} {Q : α → σ → Prop} : GTrip π T A P (fun _ => Option.none : StateT σ Option α) Q :=
  Trip.fail

theorem ite' {α : Type} {P : σ → Prop} {Q : α → σ → Prop} (c : Prop) [Decidable c] {a b : StateT σ Option α}
    (ha : GTrip π T A P a Q) (hb : GTrip π T A P b Q) : GTrip π T A P (if c then a else b) Q := Trip.ite' c ha hb

theorem conseq {α : Type} {P P' : σ → Prop} {Q Q' : α → σ → Prop} {m : StateT σ Option α}
    (h : GTrip π T A P m Q) (hp : ∀ s, P' s → P s) (hq : ∀ x s, Q x s → Q' x s) : GTrip π T A P' m Q' :=
  Trip.conseq h hp hq

theorem monoT {α : Type} {T' : Nat → Prop} {P : σ → Prop} {Q : α → σ → Prop} {m : StateT σ Option α}
    (h : GTrip π T A P m Q) (hT : ∀ t, T t → T' t) : GTrip π T' A P m Q := Trip.monoK h fun _ _ F => ⟨F.1.mono hT, F.2⟩

theorem monoA {α : Type} {A' : Nat → Prop} {P : σ → Prop} {Q : α → σ → Prop} {m : StateT σ Option α}
    (h : GTrip π T A P m Q) (hA : ∀ x, A x → A' x) : GTrip π T A' P m Q := Trip.monoK h fun _ _ F => ⟨F.1, F.2.mono hA⟩

/-- A `P` that every frame keeps rides along. -/
theorem frame {α : Type} {P F : σ → Prop} {Q : α → σ → Prop} {m : StateT σ Option α}
    (h : GTrip π T A P m Q) (hF : ∀ s s', Fr T (π s) (π s') → F s → F s') :
    GTrip π T A (fun s => P s ∧ F s) m (fun x s => Q x s ∧ F s) := Trip.frame h fun s s' K => hF s s' K.1

/-- **The start state rides along**: `Q` may name it. -/
theorem atStart {α : Type} {P : σ → Prop} {Q : σ → α → σ → Prop} {m : StateT σ Option α}
    (h : ∀ s0, GTrip π T A (fun s => P s ∧ s = s0) m (Q s0)) : GTrip π T A P m (fun x s' => ∃ s0, Q s0 x s') :=
  Trip.atStart h

end GTrip

/-- `JFit` of a jump rides along any triple. -/
theorem jfit_stab {σ : Type} {π : σ → Comp.Gen Map} {T : Nat → Prop} (j : Jmp) :
    ∀ s s' : σ, Fr T (π s) (π s') → JFit (π s) j → JFit (π s') j := fun _ _ F h => h.fr F

variable {S : Type} [HoonSet S] [HoonMapKeys Map]

/-- **A step of `CM` lifted to `CMS`** keeps its triple. -/
theorem GTrip.lift {α : Type} {T : Nat → Prop} {P : Comp.Gen Map → Prop} {Q : α → Comp.Gen Map → Prop} {m : CM Map α}
    (h : GTrip id T A P m Q) : GTrip (fun s : GenSf Map => s.g) T A (fun s => P s.g) (Comp.liftS m) (fun x s => Q x s.g) :=
  ⟨fun s x s' R p e => by
    unfold Comp.liftS at e
    obtain ⟨⟨a, g'⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact h.run s.g a g' R p e1⟩

/-- **Every run of `m` is quiet on the projection `π`** (makes no label: `Quiet`).  `QM`
(`RawInvCQ.lean`) is the case `π = id` over `CM` (`QuietOn.ofQM`); over `CMS` (`π = (·.g)`) the
soft steps (`RawStSoft.lean`). -/
structure QuietOn {σ α : Type} (π : σ → Comp.Gen Map) (m : StateT σ Option α) : Prop where
  q : ∀ s x s', m s = some (x, s') → Quiet (π s) (π s')

theorem QuietOn.ofQM {α : Type} {m : CM Map α} (hm : QM m) : QuietOn id m := ⟨hm.q⟩

/-- **A quiet step** has every triple whose `P` every frame keeps. -/
theorem GTrip.quiet {σ α : Type} {π : σ → Comp.Gen Map} {T : Nat → Prop} {P : σ → Prop} {m : StateT σ Option α}
    (hm : QuietOn π m) (hP : ∀ s s', Fr T (π s) (π s') → P s → P s') : GTrip π T A P m (fun _ => P) :=
  ⟨fun s x s' R p e => by
    obtain ⟨A1, F1⟩ := rg_quiet (T := T) R (hm.q s x s' e)
    exact ⟨A1, ⟨F1, Keep.ofSame fun y _ => quiet_sameAt R (hm.q s x s' e) y⟩, hP s s' F1 p⟩⟩

/-- **`+emit`**: the label is the old `bo` (above every `B` that `P` puts below `bo`), and its
`jmp0` is `JFit` for a block with no parameter. -/
theorem GTrip.emit' {T : Nat → Prop} {P : Comp.Gen Map → Prop} {b : Blob}
    (hb : ∀ g, RG g → P g → ∀ j ∈ finJumps b.fin, JFit g j ∧ T j.there)
    (h2 : ∀ g, RG g → P g → Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = [])
    (hP : ∀ g g', Fr T g g' → P g → P g') :
    GTrip id T A P (emit b : CM Map Nat) (fun o g => P g ∧ HoonMap.get g.blocks o = some b ∧
      (b.par = [] → JFit g (jmp0 o)) ∧ ∀ B, (∀ g, P g → B ≤ g.bo) → B ≤ o) :=
  ⟨fun g x g' R p e => by
    rw [emit_apply] at e
    cases e
    obtain ⟨A1, F1⟩ := rg_emit (T := T) R (fun j hj => (hb g R p j hj).1) (fun j hj => (hb g R p j hj).2) (h2 g R p)
    exact ⟨A1, ⟨F1, Keep.ofSame fun y hy => SameAt.of_eq (by
        show HoonMap.get (g.emitted b).blocks y = HoonMap.get g.blocks y
        have hd : g.drop = false := R.drop
        have hy' : y < g.bo := hy
        simp [Gen.emitted, hd, HoonMap.get_put, Nat.ne_of_lt hy'])⟩,
      hP g _ F1 p, emitted_get g b R.drop, fun hp => jfit_emitted R hp, fun B hB => hB g p⟩⟩

/-- The frame of a step that only adds jumps into labels from its own start on is the frame
without them. -/
theorem Fr.cut {T : Nat → Prop} {g g' : Comp.Gen Map} (h : Fr (fun t => T t ∨ g.bo ≤ t) g g') : Fr T g g' :=
  ⟨h.bo, h.drop, h.par, h.put, fun k b hb j hj hl =>
    (h.pred k b hb j hj hl).imp_left fun e => e.resolve_right (Nat.not_le.mpr hl)⟩

/-- **A composite step may jump into the labels it makes**: prove it with `T` widened by the
labels from a bound `B` at most the start's `bo`. -/
theorem GTrip.local {σ α : Type} {π : σ → Comp.Gen Map} {T : Nat → Prop} {P : σ → Prop} {Q : α → σ → Prop}
    {m : StateT σ Option α} (h : ∀ B : Nat, GTrip π (fun t => T t ∨ B ≤ t) A (fun s => P s ∧ B ≤ (π s).bo) m Q) :
    GTrip π T A P m Q :=
  ⟨fun s x s' R p e => by
    obtain ⟨A1, F1, q1⟩ := (h (π s).bo).run s x s' R ⟨p, Nat.le_refl _⟩ e
    exact ⟨A1, ⟨F1.1.cut, F1.2⟩, q1⟩⟩

/-- A jump to an existing block with its arity is `JFit`. -/
theorem jfit_of_get {g : Comp.Gen Map} (h : RG g) {k : Nat} {b : Blob} {args : List (Option Nat)}
    (hk : HoonMap.get g.blocks k = some b) (ha : args.length = b.par.length) : JFit g ⟨args, k⟩ := by
  obtain ⟨ρ, hρ⟩ := h.rk.2.1
  exact ⟨(hρ k b hk).1, h.lab k b hk, fun b' hb' => by rw [hk] at hb'; cases hb'; exact ha,
    fun hn => by rw [hk] at hn; cases hn⟩

theorem jfit_hasPar {g : Comp.Gen Map} (h : RG g) {k : Nat} {p : List Nat} {args : List (Option Nat)}
    (hk : HasPar k p g) (ha : args.length = p.length) : JFit g ⟨args, k⟩ := by
  obtain ⟨b, hb, e⟩ := hk
  exact jfit_of_get h hb (by rw [e]; exact ha)

theorem hasPar_stab {T : Nat → Prop} (k : Nat) (p : List Nat) :
    ∀ g g' : Comp.Gen Map, Fr T g g' → HasPar k p g → HasPar k p g' := fun _ _ F ⟨b, hb, e⟩ => by
  obtain ⟨b', hb', e'⟩ := F.par _ b hb
  exact ⟨b', hb', e'.trans e⟩

/-! ## The emitters made of a fresh block and quiet steps -/

/-- The precondition of a hop to `th`: `th` is `JFit` and in `T`. -/
def PreJ (T : Nat → Prop) (th : Jmp) (g : Comp.Gen Map) : Prop := JFit g th ∧ T th.there

theorem preJ_stab {T : Nat → Prop} (th : Jmp) : ∀ g g' : Comp.Gen Map, Fr T g g' → PreJ T th g → PreJ T th g' :=
  fun _ _ F h => ⟨h.1.fr F, h.2⟩

theorem jfit_stab' {T : Nat → Prop} (j : Jmp) : ∀ g g' : Comp.Gen Map, Fr T g g' → JFit g j → JFit g' j :=
  fun _ _ F h => h.fr F

/-- **`+oo`**: a reserved label (no block, below the new `bo`). -/
theorem hr_oo {T : Nat → Prop} {P : Comp.Gen Map → Prop} (hP : ∀ g g', Fr T g g' → P g → P g') :
    GTrip id T A P (oo : CM Map Nat) (fun o g => P g ∧ 1 ≤ o ∧ o < g.bo ∧ HoonMap.get g.blocks o = Option.none) :=
  ⟨fun g x g' R p e => by
    simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have F : Fr T g { g with bo := g.bo + 1 } :=
      fr_of_fins R rfl (Nat.le_succ _) (fun k b hb => ⟨b, hb, rfl⟩) (fun k b hb => ⟨b, hb, rfl, rfl⟩)
    exact ⟨rg_of_fins R rfl (Nat.le_succ _) (fun k b hb => ⟨b, hb, rfl, rfl⟩), ⟨F, Keep.ofSame fun y _ => SameAt.refl _ _⟩,
      hP g _ F p, R.rk.1, Nat.lt_succ_self _, R.none (Nat.le_refl _)⟩⟩

/-- **`+emit` of a hop** with no parameter: the new label's `jmp0` is `JFit`. -/
theorem hr_emitHop {T : Nat → Prop} {P : Comp.Gen Map → Prop} (B : List Pole) (th : Jmp)
    (hj : ∀ g, RG g → P g → JFit g th ∧ T th.there) (hP : ∀ g g', Fr T g g' → P g → P g') :
    GTrip id T A P (emit ⟨[], B, Termin.hop th⟩ : CM Map Nat) (fun o g => P g ∧ JFit g (jmp0 o) ∧
      ∀ B', (∀ g, P g → B' ≤ g.bo) → B' ≤ o) :=
  GTrip.conseq (GTrip.emit' (fun g A h j hm => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; exact hj g A h)
    (fun _ _ _ h => by simp [Compiler.twoWay] at h) hP) (fun _ h => h) (fun o g h => ⟨h.1, h.2.2.1 rfl, h.2.2.2⟩)

/-- `hr_emitHop` at the precondition `PreJ`. -/
theorem hr_hop {T : Nat → Prop} (B : List Pole) (th : Jmp) :
    GTrip id T A (PreJ T th) (emit ⟨[], B, Termin.hop th⟩ : CM Map Nat) (fun o g => JFit g (jmp0 o)) :=
  GTrip.conseq (hr_emitHop B th (fun g _ h => h) (preJ_stab th)) (fun _ h => h) (fun o g h => h.2.1)

/-- **`+emit` of a block with no jump** and no parameter. -/
theorem hr_emitEnd {T : Nat → Prop} {P : Comp.Gen Map → Prop} {b : Blob} (hp : b.par = []) (hf : finJumps b.fin = [])
    (hP : ∀ g g', Fr T g g' → P g → P g') :
    GTrip id T A P (emit b : CM Map Nat) (fun o g => P g ∧ JFit g (jmp0 o)) :=
  GTrip.conseq (GTrip.emit' (fun g _ h j hj => by rw [hf] at hj; cases hj) (fun _ _ _ _ j hj => by rw [hf] at hj; cases hj) hP)
    (fun _ h => h) (fun o g h => ⟨h.1, h.2.2.1 hp⟩)

variable {S : Type} [HoonSet S]

theorem hr_splitL {T : Nat → Prop} (nex : NextL S) :
    GTrip id T A (PreJ T nex.th) (splitL nex : CM Map (Lazy S × Lazy S × Nat)) (fun x g => JFit g (jmp0 x.2.2)) := by
  unfold splitL
  refine GTrip.bind' (hr_hop _ _) fun o => GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_splitLoop _ _)) (jfit_stab' _)) fun a => ?_
  rcases a with ⟨h, t⟩
  exact GTrip.pure' fun g h => h

theorem hr_intoL {T : Nat → Prop} (nex : NextL S) (axe : Nat) :
    GTrip id T A (PreJ T nex.th) (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) (fun x g => JFit g (jmp0 x.2.2)) := by
  unfold intoL
  refine GTrip.bind' (hr_hop _ _) fun o => GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_intoLoopL _ _ _)) (jfit_stab' _)) fun a => ?_
  rcases a with ⟨d, r⟩
  exact GTrip.pure' fun g h => h

theorem hr_copyL {T : Nat → Prop} (first : NextL S) (second : Lazy S) :
    GTrip id T A (PreJ T first.th) (copyL first second : CM Map (NextL S)) (fun x g => JFit g x.th) := by
  unfold copyL
  exact GTrip.bind' (hr_hop _ _) fun o =>
    GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_copyLazyL _ _ _)) (jfit_stab' _)) fun _ => GTrip.pure' fun g h => h

/-- `+past`: the jump out is the goal's or a fresh hop to it. -/
theorem hr_pastL {T : Nat → Prop} (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    GTrip id T A (PreJ T nex.th) (pastL cod nex nom region : CM Map (NextL S)) (fun x g => JFit g x.th) := by
  unfold pastL
  refine GTrip.ite' _ (GTrip.pure' fun g h => h.1) ?_
  split
  · exact GTrip.fail
  · exact GTrip.pure' fun g h => h.1
  · exact GTrip.bind' (hr_hop _ _) fun o =>
      GTrip.bind' (GTrip.quiet (QuietOn.ofQM (QM.setTag' _ _)) (jfit_stab' _)) fun _ => GTrip.pure' fun g h => h

theorem hr_pastIfL {T : Nat → Prop} (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    GTrip id T A (PreJ T nex.th) (pastIfL snd nex nom region : CM Map (NextL S)) (fun x g => JFit g x.th) := by
  unfold pastIfL
  refine GTrip.ite' _ (GTrip.pure' fun g h => h.1) ?_
  exact GTrip.bind' (hr_hop _ _) fun o =>
    GTrip.bind' (GTrip.quiet (QuietOn.ofQM (QM.setTag' _ _)) (jfit_stab' _)) fun _ => GTrip.pure' fun g h => h

theorem hr_lazyBound {T : Nat → Prop} (nex : NextL S) (region : List Nat) :
    GTrip id T A (PreJ T nex.th) (lazyBound nex region : CM Map (NextL S)) (fun x g => JFit g x.th) := by
  unfold lazyBound
  exact GTrip.bind' (hr_hop _ _) fun o =>
    GTrip.bind' (GTrip.quiet (QuietOn.ofQM (QM.setTag' _ _)) (jfit_stab' _)) fun _ =>
      GTrip.ite' _ (GTrip.pure' fun g h => h) GTrip.fail

theorem hr_bombL {T : Nat → Prop} {P : Comp.Gen Map → Prop} (miss : Option Nat) :
    GTrip id T A P (bombL miss : CM Map (NextL S)) (fun x g => JFit g x.th) := by
  unfold bombL
  exact GTrip.conseq (GTrip.bind' (hr_emitEnd (P := fun _ => True) rfl rfl (fun _ _ _ _ => trivial)) fun o =>
    GTrip.pure' fun g h => h.2) (fun _ _ => trivial) (fun _ _ h => h)

/-- The goal's jumps are `JFit`, in `T`, and a `%pick` goal's pass nothing. -/
def GoalFit (T : Nat → Prop) (goal : CGoalL S) (g : Comp.Gen Map) : Prop :=
  match goal with
  | CGoalL.next _ th => PreJ T th g
  | CGoalL.pick z o => PreJ T z g ∧ PreJ T o g ∧ z.args = [] ∧ o.args = []
  | CGoalL.done => True

theorem goalFit_stab {T : Nat → Prop} (goal : CGoalL S) : ∀ g g' : Comp.Gen Map, Fr T g g' → GoalFit T goal g → GoalFit T goal g' := by
  intro g g' F h
  cases goal with
  | next _ th => exact preJ_stab th g g' F h
  | pick z o => exact ⟨preJ_stab z g g' F h.1, preJ_stab o g g' F h.2.1, h.2.2⟩
  | done => trivial

theorem hr_simpleNextL {T : Nat → Prop} (goal : CGoalL S) :
    GTrip id T A (GoalFit T goal) (simpleNextL goal : CM Map (NextL S)) (fun x g => JFit g x.th) := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact GTrip.pure' fun g h => h.1
  | done =>
    exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (goalFit_stab CGoalL.done)) fun r =>
      GTrip.bind' (hr_emitEnd rfl rfl (goalFit_stab CGoalL.done)) fun o => GTrip.pure' fun g h => h.2
  | pick z o =>
    refine GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (goalFit_stab (CGoalL.pick z o))) fun r =>
      GTrip.bind' (GTrip.conseq (GTrip.emit' (P := GoalFit T (CGoalL.pick z o)) (fun g _ h j hj => ?_) (fun g _ h _ j hj => ?_)
        (goalFit_stab (CGoalL.pick z o))) (fun _ h => h) (fun o' g h => h.2.2.1 rfl)) fun o' => GTrip.pure' fun g h => h
    · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact h.1
      · exact h.2.1
    · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact h.2.2.1
      · exact h.2.2.2

theorem hr_doneBlocks {T : Nat → Prop} {P : Comp.Gen Map → Prop} (hP : ∀ g g', Fr T g g' → P g → P g') :
    GTrip id T A P (doneBlocks : CM Map (Nat × Nat)) (fun x g => P g ∧ JFit g (jmp0 x.1) ∧ JFit g (jmp0 x.2)) := by
  unfold doneBlocks
  exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') hP) fun r0 => GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') hP) fun r1 =>
    GTrip.bind' (hr_emitEnd rfl rfl hP) fun o0 =>
      GTrip.bind' (hr_emitEnd rfl rfl (fun g g' F h => ⟨hP g g' F h.1, h.2.fr F⟩)) fun o1 =>
        GTrip.pure' fun g h => ⟨h.1.1, h.1.2, h.2⟩

theorem hr_kerf {T : Nat → Prop} (nex : NextL S) :
    GTrip id T A (PreJ T nex.th) (kerf nex : CM Map (Nat × Nat)) (fun x g => JFit g (jmp0 x.1)) := by
  unfold kerf
  exact GTrip.bind' (hr_hop _ _) fun o => GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_kern _ _)) (jfit_stab' _)) fun _ => GTrip.pure' fun g h => h

theorem hr_lazyShut {T : Nat → Prop} {P : Comp.Gen Map → Prop} (hP : ∀ g g', Fr T g g' → P g → P g') (o : Nat) (laz : Lazy S) :
    GTrip id T A P (lazyShut o laz : CM Map (Lazy S)) (fun _ => P) := GTrip.quiet (QuietOn.ofQM (qm_lazyShut _ _)) hP

theorem hr_medeL {T : Nat → Prop} (th : Jmp) (som : Noun) (laz : Lazy S) :
    GTrip id T A (PreJ T th) (medeL th som laz : CM Map Nat) (fun o g => JFit g (jmp0 o)) := by
  unfold medeL
  refine GTrip.bind' (hr_hop _ _) fun o => GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.get') (jfit_stab' _)) fun g => ?_
  refine GTrip.ite' _ (GTrip.pure' fun g h => h) ?_
  exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM (qm_walkLazy (fun o s => QM.bind' (qm_sureRequireLook _) fun _ => qm_medeLoop _ _ _) _ _))
    (jfit_stab' _)) fun _ => GTrip.pure' fun g h => h

/-- **`+forl`**: the join with one parameter, the two branches passing it one argument. -/
theorem hr_forl {T : Nat → Prop} (r o : Nat) :
    GTrip id T A (PreJ T (jmp0 o)) (forl r o : CM Map (Nat × Nat)) (fun x g => JFit g (jmp0 x.1) ∧ JFit g (jmp0 x.2)) := by
  refine Trip.of_end (fun g x g' e => forl_eq e) fun g R h => ?_
  have e0 := forlEnd_blocks (r := r) (o := o) (g := g) R.drop
  suffices R3 : RG (forlEnd r o g) ∧ Fr (fun t => T t ∨ g.bo ≤ t) g (forlEnd r o g) from
    ⟨R3.1, ⟨R3.2.cut, Keep.ofSame fun y hy => SameAt.of_eq (forlEnd_lt hy)⟩,
      jfit_of_get R3.1 (by rw [e0]; exact forlBlocks_side0 r o g) rfl, jfit_of_get R3.1 (by rw [e0]; exact forlBlocks_side1 r o g) rfl⟩
  have F0 := Fr.refl (fun t => T t ∨ g.bo ≤ t) g
  rw [forlEnd_emitted]
  obtain ⟨R1, F1⟩ := rg_hop (T := fun t => T t ∨ g.bo ≤ t) (g := { g with re := g.re + 2 }) (par := [r]) (body := [])
    ⟨R.drop, R.rk, R.lab, R.ar, R.two⟩ h.1 (Or.inl h.2)
  have P1 : HasPar g.bo [r] _ := ⟨_, emitted_get { g with re := g.re + 2 } (forlJoin r o) R.drop, rfl⟩
  obtain ⟨R2, F2⟩ := rg_hop (T := fun t => T t ∨ g.bo ≤ t) (par := []) (body := [Pole.imm (Nock.A 0) g.re])
    (th := ⟨[some g.re], g.bo⟩) R1 (jfit_hasPar R1 P1 rfl) (Or.inr (Nat.le_refl g.bo))
  obtain ⟨R3, F3⟩ := rg_hop (T := fun t => T t ∨ g.bo ≤ t) (par := []) (body := [Pole.imm (Nock.A 1) (g.re + 1)])
    (th := ⟨[some (g.re + 1)], g.bo⟩) R2 (jfit_hasPar R2 (hasPar_stab _ _ _ _ F2 P1) rfl) (Or.inr (Nat.le_refl g.bo))
  exact ⟨R3, (show Fr _ g { g with re := g.re + 2 } from ⟨F0.bo, F0.drop, F0.par, F0.put, F0.pred⟩).trans
    (F1.trans (F2.trans F3))⟩

/-! ## `+insert-hop`: an old block re-pointed, the rank raised above the new blocks -/

/-- `y` is reached from `x` along the jumps of `bl`. -/
inductive JReach (bl : Map Blob) : Nat → Nat → Prop
  | refl (x : Nat) : JReach bl x x
  | step {x y z : Nat} : JEdge bl y x → JReach bl y z → JReach bl x z

/-- The rank does not rise along a path. -/
theorem JReach.rank {ρ : Nat → Nat} {bl : Map Blob} (hd : DownRk ρ bl) {x y : Nat} (h : JReach bl x y) :
    ρ y ≤ ρ x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step e _ ih =>
    obtain ⟨b, hb, j, hj, rfl⟩ := e
    exact Nat.le_trans ih (Nat.le_of_lt ((hd _ b hb).2 j hj).2)

theorem ind_lt {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D] {p q M N : Nat}
    (h : p < q) (hA : A → C) (hB : B → D) :
    p + (if A then M else 0) + (if B then N else 0) < q + (if C then M else 0) + (if D then N else 0) := by
  by_cases a : A
  · rw [if_pos a, if_pos (hA a)]
    by_cases b : B
    · rw [if_pos b, if_pos (hB b)]; omega
    · rw [if_neg b]; split <;> omega
  · rw [if_neg a]
    by_cases b : B
    · rw [if_pos b, if_pos (hB b)]; split <;> omega
    · rw [if_neg b]; split <;> split <;> omega

/-- **An old hop block `a` re-pointed to `o1`, its old end moved to the reserved `o2`** keeps
`RG`, when `o1` (a block with no parameter) does not reach `a`, the old target does not reach
`o2`, and every jump to `o2` passes nothing.  The rank: the old one, raised by `M` at every label
that reaches `o2` and by `N` at every label that reaches `a` (`M` above the old target, `N` above
`o1`). -/
theorem rg_repoint {T : Nat → Prop} {g g' : Comp.Gen Map} {a o1 o2 : Nat} {b : Blob} {t : Jmp} (h : RG g)
    (hbo : g'.bo = g.bo) (hdr : g'.drop = g.drop)
    (hb : HoonMap.get g.blocks a = some b) (hf : b.fin = Termin.hop t) (hp : b.par = [])
    (hget : ∀ k, HoonMap.get g'.blocks k = if k = a then some { b with body := [], fin := Termin.hop ⟨[], o1⟩ }
      else if k = o2 then some ⟨[], b.body, b.fin⟩ else HoonMap.get g.blocks k)
    (h1 : 1 ≤ o1) (h1b : HasPar o1 [] g)
    (h2 : 1 ≤ o2) (h2l : o2 < g.bo) (h2n : HoonMap.get g.blocks o2 = Option.none)
    (h2a : ∀ k c j, HoonMap.get g.blocks k = some c → j ∈ finJumps c.fin → j.there = o2 → j.args = [])
    (r1 : ¬ JReach g.blocks o1 a) (r2 : ¬ JReach g.blocks t.there o2) (hT1 : T o1) (hT2 : T t.there) :
    RG g' ∧ Fr T g g' := by
  classical
  obtain ⟨ρ, hρ⟩ := h.rk.2.1
  have ht : t ∈ finJumps b.fin := by rw [hf]; simp [finJumps]
  obtain ⟨a1, ha⟩ := hρ a b hb
  have hta := (ha t ht).2
  have t1 := (ha t ht).1
  have tl : t.there < g.bo := h.rk.2.2 a b hb t ht
  have al : a < g.bo := h.lab a b hb
  have ao2 : a ≠ o2 := fun e => by rw [e, h2n] at hb; cases hb
  have o1a : o1 ≠ a := fun e => r1 (by rw [e]; exact JReach.refl a)
  obtain ⟨c1, hc1, pc1⟩ := h1b
  have o1o2 : o1 ≠ o2 := fun e => by rw [e, h2n] at hc1; cases hc1
  have o1l : o1 < g.bo := h.lab o1 c1 hc1
  have tao : t.there ≠ a := fun e => by rw [e] at hta; exact Nat.lt_irrefl _ hta
  have to2 : t.there ≠ o2 := fun e => r2 (e ▸ JReach.refl _)
  have r3 : ¬ JReach g.blocks t.there a := fun r => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (JReach.rank hρ r) hta)
  obtain ⟨M, hM⟩ : ∃ M, M = ρ t.there + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ρ o1 + M + 1 := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : Nat → Nat, ∀ k, ρ' k = ρ k + (if JReach g.blocks k o2 then M else 0) +
      (if JReach g.blocks k a then N else 0) := ⟨_, fun _ => rfl⟩
  have old : ∀ k, k ≠ a → k ≠ o2 → HoonMap.get g'.blocks k = HoonMap.get g.blocks k := fun k e1 e2 => by
    rw [hget, if_neg e1, if_neg e2]
  have ga : HoonMap.get g'.blocks a = some { b with body := [], fin := Termin.hop ⟨[], o1⟩ } := by
    rw [hget, if_pos rfl]
  have go2 : HoonMap.get g'.blocks o2 = some ⟨[], b.body, b.fin⟩ := by rw [hget, if_neg ao2.symm, if_pos rfl]
  have go1 : HoonMap.get g'.blocks o1 = some c1 := by rw [old o1 o1a o1o2]; exact hc1
  have gt : HoonMap.get g'.blocks t.there = HoonMap.get g.blocks t.there := old _ tao to2
  -- every block of `g'`, by cases
  have cases' : ∀ k c, HoonMap.get g'.blocks k = some c →
      (k = a ∧ c = { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) ∨ (k = o2 ∧ c = ⟨[], b.body, b.fin⟩) ∨
      (k ≠ a ∧ k ≠ o2 ∧ HoonMap.get g.blocks k = some c) := fun k c hk => by
    rw [hget] at hk
    by_cases e1 : k = a
    · rw [if_pos e1] at hk; cases hk; exact Or.inl ⟨e1, rfl⟩
    · rw [if_neg e1] at hk
      by_cases e2 : k = o2
      · rw [if_pos e2] at hk; cases hk; exact Or.inr (Or.inl ⟨e2, rfl⟩)
      · rw [if_neg e2] at hk; exact Or.inr (Or.inr ⟨e1, e2, hk⟩)
  have DR : DownRk ρ' g'.blocks := by
    intro k c hk
    rcases cases' k c hk with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e1, e2, hk'⟩
    · rw [e]
      refine ⟨a1, fun j hj => ?_⟩
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
      refine ⟨h1, ?_⟩
      show ρ' o1 < ρ' a
      rw [hρ', hρ', if_neg r1, if_pos (JReach.refl _)]
      split <;> split <;> omega
    · rw [e]
      refine ⟨h2, fun j hj => ?_⟩
      simp only [hf, finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
      refine ⟨t1, ?_⟩
      rw [hρ', hρ', if_neg r2, if_neg r3, if_pos (JReach.refl _)]
      split <;> omega
    · obtain ⟨k1, D⟩ := hρ k c hk'
      refine ⟨k1, fun j hj => ⟨(D j hj).1, ?_⟩⟩
      rw [hρ', hρ']
      exact ind_lt (D j hj).2 (fun r => JReach.step ⟨c, hk', j, hj, rfl⟩ r) (fun r => JReach.step ⟨c, hk', j, hj, rfl⟩ r)
  have AR : Compiler.ArityOK g'.blocks := by
    intro k c j c2 hk hj ht2
    rw [getJmps_eq] at hj
    rcases cases' k c hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e1, e2, hk'⟩
    · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
      rw [go1] at ht2; cases ht2; rw [pc1]; rfl
    · simp only [hf, finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj
      rw [gt] at ht2
      exact h.ar a b j c2 hb (by rw [getJmps_eq]; exact ht) ht2
    · by_cases ea : j.there = a
      · rw [ea, ga] at ht2; cases ht2
        exact h.ar k c j b hk' (by rw [getJmps_eq]; exact hj) (by rw [ea]; exact hb)
      · by_cases eo : j.there = o2
        · rw [eo, go2] at ht2; cases ht2
          rw [h2a k c j hk' hj eo]; rfl
        · rw [old _ ea eo] at ht2
          exact h.ar k c j c2 hk' (by rw [getJmps_eq]; exact hj) ht2
  have TW : Compiler.TwoNA g'.blocks := by
    intro k c j hk h2w hj
    rcases cases' k c hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e1, e2, hk'⟩
    · simp [Compiler.twoWay] at h2w
    · simp [hf, Compiler.twoWay] at h2w
    · exact h.two k c j hk' h2w hj
  refine ⟨⟨hdr.trans h.drop, ⟨by rw [hbo]; exact h.rk.1, ⟨ρ', DR⟩, fun k c hk j hj => ?_⟩, fun k c hk => ?_, AR, TW⟩,
    ⟨Nat.le_of_eq hbo.symm, hdr, fun k c hc => ?_, fun k c h0 hc hk => ?_, fun k c hc j hj hl => ?_⟩⟩
  · rw [hbo]
    rcases cases' k c hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e1, e2, hk'⟩
    · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact o1l
    · simp only [hf, finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact tl
    · exact h.rk.2.2 k c hk' j hj
  · rw [hbo]
    rcases cases' k c hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e1, e2, hk'⟩
    · exact al
    · exact h2l
    · exact h.lab k c hk'
  · by_cases e1 : k = a
    · subst e1; rw [hb] at hc; cases hc; exact ⟨_, ga, rfl⟩
    · have e2 : k ≠ o2 := fun e => by rw [e, h2n] at hc; cases hc
      exact ⟨c, by rw [old k e1 e2]; exact hc, rfl⟩
  · rcases cases' k c hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e1, e2, hk'⟩
    · rw [hb] at h0; cases h0
    · rfl
    · rw [hk'] at h0; cases h0
  · rcases cases' k c hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e1, e2, hk'⟩
    · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact Or.inl hT1
    · simp only [hf, finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact Or.inl hT2
    · exact Or.inr ⟨c, hk', hj⟩

/-- **`+insert-hop`** (`insertHop`, `CompLazyRun.lean`) keeps `RG` under the premises of
`rg_repoint`, read off the state: `a`'s block a hop with no parameter (else the step crashes). -/
theorem rg_insertHop {T : Nat → Prop} {g g' : Comp.Gen Map} {a o1 o2 : Nat} {u : Unit} (h : RG g)
    (e : (insertHop a o1 o2 : CM Map Unit) g = some (u, g'))
    (h1 : 1 ≤ o1) (h1b : HasPar o1 [] g)
    (h2 : 1 ≤ o2) (h2l : o2 < g.bo) (h2n : HoonMap.get g.blocks o2 = Option.none)
    (h2a : ∀ k c j, HoonMap.get g.blocks k = some c → j ∈ finJumps c.fin → j.there = o2 → j.args = [])
    (r1 : ¬ JReach g.blocks o1 a)
    (r2 : ∀ b t, HoonMap.get g.blocks a = some b → b.fin = Termin.hop t → ¬ JReach g.blocks t.there o2 ∧ T t.there)
    (hT1 : T o1) : RG g' ∧ Fr T g g' := by
  have hd := h.drop
  unfold insertHop at e
  simp only [hd, Bool.false_eq_true, if_false] at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i t hf
    split at e
    · cases e
    · rename_i hp
      have hp' : b.par = [] := Decidable.not_not.mp hp
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      obtain ⟨r2', hT2⟩ := r2 b t hb hf
      refine rg_repoint h rfl hd.symm hb hf hp' (fun k => ?_) h1 h1b h2 h2l h2n h2a r1 r2' hT1 hT2
      simp [HoonMap.get_put]
  · cases e

/-- **`+emir` at a reserved label that nothing jumps to** keeps `RG` (`+fork-need`'s `o0`, `o1`
before the branch runs). -/
theorem rg_emir {T : Nat → Prop} {g g' : Comp.Gen Map} {o : Nat} {b : Blob} {u : Unit} (h : RG g)
    (e : (emir o b : CM Map Unit) g = some (u, g'))
    (ho : 1 ≤ o) (hl : o < g.bo) (hn : HoonMap.get g.blocks o = Option.none)
    (hin : ∀ k c, HoonMap.get g.blocks k = some c → ∀ j ∈ finJumps c.fin, j.there ≠ o)
    (hp : b.par = []) (hj : ∀ j ∈ finJumps b.fin, JFit g j ∧ j.there ≠ o ∧ T j.there)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = []) : RG g' ∧ Fr T g g' := by
  have hd := h.drop
  simp only [emir, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have R := rawSt_put h.rawSt (o := o) (b := b) ho hn (fun k c hk j hjm => hin k c hk j (by rw [← getJmps_eq]; exact hjm))
    (fun j hjm => by
      rw [getJmps_eq] at hjm
      obtain ⟨⟨j1, -, ja, -⟩, jo, -⟩ := hj j hjm
      exact ⟨j1, jo, ja⟩)
    (fun ht j hjm => h2 ht j (by rw [← getJmps_eq]; exact hjm))
  obtain ⟨⟨ρ, hρ⟩, har, htw⟩ := R
  have gp : ∀ k, HoonMap.get (HoonMap.put g.blocks o b) k = if k = o then some b else HoonMap.get g.blocks k :=
    fun k => HoonMap.get_put _ _ _ _
  refine ⟨⟨rfl, ⟨h.rk.1, ⟨ρ, hρ⟩, fun k c hk j hjm => ?_⟩, fun k c hk => ?_, har, htw⟩,
    ⟨Nat.le_refl _, hd.symm, fun k c hc => ⟨c, ?_, rfl⟩, fun k c h0 hc _ => ?_, fun k c hc j hjm _ => ?_⟩⟩
  · dsimp only at hk; rw [gp] at hk
    split at hk
    · cases hk; exact (hj j hjm).1.2.1
    · exact h.rk.2.2 k c hk j hjm
  · dsimp only at hk; rw [gp] at hk
    split at hk
    · rename_i e; rw [e]; exact hl
    · exact h.lab k c hk
  · have : k ≠ o := fun e => by rw [e, hn] at hc; cases hc
    dsimp only; rw [gp, if_neg this]; exact hc
  · dsimp only at hc; rw [gp] at hc
    split at hc
    · cases hc; exact hp
    · rw [h0] at hc; cases hc
  · dsimp only at hc; rw [gp] at hc
    split at hc
    · cases hc; exact Or.inl (hj j hjm).2.2
    · exact Or.inr ⟨c, hc, hjm⟩

end Raw
end SkaModel
end Formalization
