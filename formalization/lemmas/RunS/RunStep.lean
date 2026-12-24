import lemmas.RunS.RunFlow
import lemmas.RunS.RunCopyNeed
import lemmas.RunS.RunEpiPath
import lemmas.RunS.RunBlkShape

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Steps of the state at one lazy block, and what they mean (track RN1, 2026-12-15)

`+meet` works at one lazy block `o`: it makes registers and proxies, puts ops in front of `o`, and for a `%lax`
need puts blocks in front of it (`+meet-lax`).  This file has the two notions that its law is built of, and how
they compose.

* `Step g g' T Tg`: from the state `g` to `g'` only the blocks of `T` changed among the old ones, every old block
  kept its parameters, the proxies and tags of `g` stay, a new proxy has a tag of `Tg`, and a well formed state
  stays well formed.  `Step.refl`, `Step.trans`, `Step.frameU` (the open code of an old block that is not in `T`
  stays), `step_re`, `step_proxy`, `step_addOps`.
* `Sem g g' o Pin fit Res`: in every code that holds the blocks made by the step, the new content of the block
  `o` leads to its old content (`Path`), on a store that meets `Pin`: to a store with `Res`, when `fit` holds, and
  to a crash with the trace, when it does not.  `Sem.trans` (two steps at one block: the later one runs first),
  `Sem.mono`, `Sem.skip`, `Sem.ops` (`+add-ops`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Steps of the state -/

/-- The `Gen` part of a well formed state. -/
def GOK (g : Gen TM) : Prop := ∃ s : GenSf TM, s.g = g ∧ StOK s

theorem StOK.gok {s : GenSf TM} (h : StOK s) : GOK s.g := ⟨s, rfl, h⟩

/-- No terminator of a block names `t` (the clause `blk` of `NoJmp`, over the blocks alone). -/
def NoJB (bl : TM Blob) (t : Nat) : Prop := ∀ o b, HoonMap.get bl o = some b → t ∉ finTargets b.fin

/-- **A step of the state.**  Among the old blocks only those of `T` changed, and each kept its parameters.  The
proxies and the tags of the old state stay.  A new proxy is a new register, reads a register of the state, and
has a tag of `Tg`.  A well formed state stays well formed, with its soft calls and soft labels, when none of the
changed blocks is the block of a bond. -/
structure Step (g g' : Gen TM) (T : Nat → Prop) (Tg : List Nat → Prop) : Prop where
  drop : g'.drop = false
  re_le : g.re ≤ g'.re
  bo_le : g.bo ≤ g'.bo
  tags : ∀ x, x < g.bo → HoonMap.get g'.tags x = HoonMap.get g.tags x
  cond_old : ∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k
  cond_new : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
    (g.re ≤ k ∧ k < g'.re ∧ e.1 < g'.re ∧ Tg e.2)
  frame : ∀ x, x < g.bo → ¬ T x → HoonMap.get g'.blocks x = HoonMap.get g.blocks x
  keep : ∀ x b, HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧ b'.par = b.par
  okS : ∀ s : GenSf TM, s.g = g → StOK s → (∀ x, x < g.bo → T x → Bare s x) →
    StOK ⟨g', s.soft, s.sofp⟩
  /-- (JUMPS), since 2026-12-17: a step makes no jump to an old block that no block jumped to -/
  jmp : ∀ t, t < g.bo → NoJB g.blocks t → NoJB g'.blocks t
  /-- (EPI-DOM), since 2026-12-21: the edges of a step.  Every new block has its home in an old block (`EJ` with
  no target: a step makes no block of a spine).  It asks of the soft calls only that they are at labels. -/
  edg : ∀ s : GenSf TM, s.g = g → GOK g → SoftLt s → EJ g.bo s ⟨g', s.soft, s.sofp⟩ (fun _ => False)
  /-- (BLK-SHAPE), since 2026-12-23 (run 43): a step keeps the shape of the blocks (`BlkShape`,
  `RunBlkShape.lean`) -/
  shp : GOK g → ∀ s s' : GenSf TM, s.g = g → s'.g = g' →
    ((∀ t, HoonMap.get s'.soft t = none) → ∀ t, HoonMap.get s.soft t = none) →
    ((∀ t, HoonMap.get s.soft t = none) → ∀ x, x < g.bo → T x → CelLab s x) → BlkShape s → BlkShape s'
  /-- (CEL-KEEP), since 2026-12-23 (run 46; the text (K) of the mono `&` `cel`): an old block that is guarded in
  its own body stays so (the ops of a step are guarded among themselves; the cut of `+meet-lax` leaves the block
  no op).  Since the same day `shp` asks, for the field `monoC` of `BlkShape`, that no soft call was open before
  if none is behind, and that with no soft call open the blocks that the step changes are guarded. -/
  celK : GOK g → ∀ s s' : GenSf TM, s.g = g → s'.g = g' → CelKeep s s'
  parK : GOK g → ∀ s s' : GenSf TM, s.g = g → s'.g = g' → ParKeep s s'
  /-- the new blocks are guarded when the blocks that the step changes are (the halves of a cut block) -/
  celN : GOK g → ∀ s s' : GenSf TM, s.g = g → s'.g = g' → (∀ x, x < g.bo → T x → CelLab s x) →
    ∀ x, g.bo ≤ x → CelLab s' x

/-- A step that changes no block has no new block. -/
theorem celN_same {g g' : Gen TM} (hok : GOK g) (hb : g'.blocks = g.blocks) (s s' : GenSf TM)
    (e' : s'.g = g') (x : Nat) (hx : g.bo ≤ x) : CelLab s' x := by
  intro b hg
  obtain ⟨s0, e0, h0⟩ := hok
  have := (h0.lab x b (by rw [e0, ← hb, ← e']; exact hg)).1
  rw [e0] at this
  exact absurd this (Nat.not_lt.2 hx)

/-- (JUMPS) of a step, with the soft calls kept. -/
theorem Step.noJmp {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step g g' T Tg)
    {so : TM SoftCall} {sp sp' : TM SoftPart} {t : Nat} (ht : t < g.bo) (hj : NoJmp ⟨g, so, sp⟩ t) :
    NoJmp ⟨g', so, sp'⟩ t := ⟨h.jmp t ht hj.blk, hj.out⟩

/-- (JUMPS) of a step between two states with the same soft calls. -/
theorem Step.jmps {s s' : GenSf TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step s.g s'.g T Tg)
    (hso : s'.soft = s.soft) (U : Nat → Prop) : Jmps s s' U :=
  fun t ht _ hj => ⟨h.jmp t ht hj.blk, fun o e he => hj.out o e (by rw [← hso]; exact he)⟩

/-- The edges of a state on a well formed `Gen` whose soft calls are at labels are between labels. -/
theorem GOK.elt {s : GenSf TM} (hg : GOK s.g) (hs : SoftLt s) : ELt s := by
  intro u t he
  rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
  · obtain ⟨s0, e0, h0⟩ := hg
    have := h0.lab u b0 (by rw [e0]; exact hb0)
    rw [e0] at this
    exact ⟨this.1, this.2 t ht⟩
  · have := hs u c hc hk
    rw [e] at this
    exact this

/-- (EPI-DOM) of a step between two states with the same soft calls (the twin of `Step.jmps`). -/
theorem Step.ej {s s' : GenSf TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step s.g s'.g T Tg) (hok : StOK s)
    (hso : s'.soft = s.soft) (U : Nat → Prop) : EJ s.g.bo s s' U :=
  ((h.edg s rfl hok.gok hok.softLt).tail (sb' := s') rfl hso).wide (fun _ _ hf => hf.elim)

/-- The `Gen` part of a well formed state is well formed with no soft call. -/
theorem GOK.bare {g : Gen TM} (h : GOK g) : StOK (⟨g, HoonMap.empty, HoonMap.empty⟩ : GenSf TM) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨rank, hr, _⟩ := hs.acyc
  have e1 : ∀ o, HoonMap.get (HoonMap.empty : TM SoftCall) o = none := fun o => HoonMap.get_empty o
  have e2 : ∀ o, HoonMap.get (HoonMap.empty : TM SoftPart) o = none := fun o => HoonMap.get_empty o
  have n1 : ∀ {o : Nat} {e : SoftCall} {P : Prop}, HoonMap.get (HoonMap.empty : TM SoftCall) o = some e → P :=
    fun he => by rw [e1] at he; cases he
  have n2 : ∀ {o : Nat} {e : SoftPart} {P : Prop}, HoonMap.get (HoonMap.empty : TM SoftPart) o = some e → P :=
    fun he => by rw [e2] at he; cases he
  exact ⟨hs.nodrop, hs.lab, ⟨rank, hr, fun o e he => n1 he⟩, hs.defs, hs.cond, hs.uses, fun l p hp => n2 hp,
    hs.tagl, SoftDom.ofNone e1 e2, ⟨fun o e he => n1 he, fun o e he => n1 he, fun o e he => n1 he, fun o e he => n1 he, fun l p hp => n2 hp,
      fun o e he => n1 he⟩, hs.zero⟩

/-! ### (DEFS) of the raw blocks, since 2026-12-17 -/

/-- No raw block defines a register that stands for `x`. -/
def NoDB (g : Gen TM) (x : Nat) : Prop :=
  ∀ o b, HoonMap.get g.blocks o = some b → ∀ d ∈ b.par ++ Opt.blockDefs b, unproxy g.cond d ≠ x

/-- A new block that defines no register standing for `x`. -/
theorem NoDB.emitS {s : GenSf TM} {x : Nat} (h : NoDB s.g x) (b : Blob)
    (hb : ∀ d ∈ b.par ++ Opt.blockDefs b, unproxy s.g.cond d ≠ x) : NoDB (emitS s b).g x := by
  intro o b' hg d hd
  have hg' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) o = some b' := hg
  rw [HoonMap.get_put] at hg'
  split at hg'
  · cases hg'; exact hb d hd
  · exact h o b' hg' d hd

/-- A register that no raw block defines and that is no proxy is a destination or a parameter of no block (run
47, for the field `once` of `BlkShape`). -/
theorem NoDB.fresh {g : Gen TM} {x : Nat} (h : NoDB g x) (hx : HoonMap.get g.cond x = none) :
    ∀ o b, HoonMap.get g.blocks o = some b → x ∉ Opt.blockDefs b := fun o b hb hm =>
  h o b hb x (List.mem_append_right _ hm) (by unfold unproxy; rw [hx])

/-- A new register is a destination of no block. -/
theorem GOK.fresh_ge {g : Gen TM} (hok : GOK g) {d : Nat} (hd : g.re ≤ d) :
    ∀ o b, HoonMap.get g.blocks o = some b → d ∉ Opt.blockDefs b := fun o b hb hm => by
  have h1 : d < g.re := hok.bare.defs o b hb d (List.mem_append_right _ hm)
  omega

/-- No raw block defines a register that stands for a new register. -/
theorem GOK.noDB_ge {g : Gen TM} (hok : GOK g) {x : Nat} (hx : g.re ≤ x) : NoDB g x := fun o b hb d hd e => by
  have h1 : d < g.re := hok.bare.defs o b hb d hd
  have h2 : unproxy g.cond d < g.re := unproxy_lt' hok.bare h1
  omega

/-- (DEFS) of the raw blocks: a register of the state outside `R` that no block defined is defined by no
block. -/
def DefsG (g g' : Gen TM) (R : Nat → Prop) : Prop := ∀ x, x < g.re → ¬ R x → NoDB g x → NoDB g' x

theorem DefsG.refl (g : Gen TM) (R : Nat → Prop) : DefsG g g R := fun _ _ _ h => h

theorem DefsG.trans {g g1 g2 : Gen TM} {R R' : Nat → Prop} (h1 : DefsG g g1 R) (h2 : DefsG g1 g2 R')
    (hre : g.re ≤ g1.re) (hR : ∀ x, x < g.re → R' x → R x) : DefsG g g2 R :=
  fun x hx hn h => h2 x (Nat.lt_of_lt_of_le hx hre) (fun h' => hn (hR x hx h')) (h1 x hx hn h)

theorem DefsG.wide {g g' : Gen TM} {R R' : Nat → Prop} (h : DefsG g g' R) (hR : ∀ x, x < g.re → R x → R' x) :
    DefsG g g' R' := fun x hx hn => h x hx (fun h' => hn (hR x hx h'))

/-- (DEFS) of the states, the soft calls kept. -/
theorem DefsG.defs {s s' : GenSf TM} {R : Nat → Prop} (h : DefsG s.g s'.g R) (hso : s'.soft = s.soft) :
    Defs s s' R :=
  fun x hx hn hd => NoDef.of_raw (h x hx hn (fun _ _ hb => hd.blk_raw hb))
    (fun o c hc => hd.pro o c (by rw [← hso]; exact hc)) (fun o c hc => hd.req o c (by rw [← hso]; exact hc))

/-- New proxies and a greater counter of registers: no block changes, and no proxy of a register that a block
defines. -/
theorem defsG_cond {g g2 : Gen TM} (hok : GOK g) (hrest : g2 = { g with re := g2.re, cond := g2.cond })
    (hco : ∀ k, k < g.re → HoonMap.get g2.cond k = HoonMap.get g.cond k) (R : Nat → Prop) : DefsG g g2 R := by
  intro x _ _ h o b hb d hd
  obtain ⟨s, rfl, hs⟩ := hok
  have hb' : HoonMap.get s.g.blocks o = some b := by rw [hrest] at hb; exact hb
  rw [unproxy_congr (hco d (hs.defs o b hb' d hd))]
  exact h o b hb' d hd

theorem Step.ok {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step g g' T Tg) (hok : GOK g) :
    GOK g' :=
  ⟨_, rfl, h.okS _ rfl hok.bare (fun x _ _ => ⟨HoonMap.get_empty x, fun o c hc => by
    have hc' : HoonMap.get (HoonMap.empty : TM SoftCall) o = some c := hc
    rw [HoonMap.get_empty] at hc'; cases hc'⟩)⟩

theorem Step.refl (g : Gen TM) (hd : g.drop = false) (T : Nat → Prop) (Tg : List Nat → Prop) : Step g g T Tg :=
  ⟨hd, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ _ _ => rfl,
    fun _ b h => ⟨b, h, rfl⟩, fun s e hs _ => by subst e; exact hs, fun _ _ h => h,
    fun s e hg hs => by subst e; exact EJ.refl (hg.elt hs) _,
    fun _ s s' e e' es _ h => h.same (by rw [e', e]) (es := es),
    fun _ s s' e e' => CelKeep.same (by rw [e', e]),
    fun _ s s' e e' => ParKeep.same (by rw [e', e]),
    fun hg s s' _ e' _ => celN_same hg rfl s s' e'⟩

/-- Two steps one after the other: the second changes, among the blocks of the first state, only blocks of `T`. -/
theorem Step.trans {g g1 g2 : Gen TM} {T T' : Nat → Prop} {Tg : List Nat → Prop} (h1 : Step g g1 T Tg)
    (h2 : Step g1 g2 T' Tg) (hT : ∀ x, x < g.bo → T' x → T x) : Step g g2 T Tg := by
  refine ⟨h2.drop, Nat.le_trans h1.re_le h2.re_le, Nat.le_trans h1.bo_le h2.bo_le, ?_, ?_, ?_, ?_, ?_,
    fun s e hs hn => h2.okS ⟨g1, s.soft, s.sofp⟩ rfl (h1.okS s e hs hn) (fun x _ hx' => by
      by_cases hx : x < g.bo
      · exact hn x hx (hT x hx hx')
      · exact ⟨hs.soft_none (by rw [e]; omega), fun o c hc => by
          have h3 := hs.plain_lt (o := o) (c := c) hc
          have h4 := hs.last_lt (o := o) (c := c) hc
          rw [e] at h3 h4; omega⟩),
    fun t ht h => h2.jmp t (Nat.lt_of_lt_of_le ht h1.bo_le) (h1.jmp t ht h),
    fun s e hg hs => (h1.edg s e hg hs).trans (h2.edg ⟨g1, s.soft, s.sofp⟩ rfl (h1.ok hg) (fun u c hc hk => by
      have := hs u c hc hk
      rw [e] at this
      exact ⟨Nat.lt_of_lt_of_le this.1 h1.bo_le, Nat.lt_of_lt_of_le this.2 h1.bo_le⟩)) h1.bo_le
      (fun _ hf => hf.elim),
    fun hg s s' e e' es hc h => h2.shp (h1.ok hg) ⟨g1, s.soft, s.sofp⟩ s' rfl e' es
      (fun hs x _ hx' => by
        by_cases hlt : x < g.bo
        · exact h1.celK hg s ⟨g1, s.soft, s.sofp⟩ e rfl x (by rw [e]; exact hlt) (hc hs x hlt (hT x hlt hx'))
        · exact h1.celN hg s ⟨g1, s.soft, s.sofp⟩ e rfl (hc hs) x (Nat.le_of_not_lt hlt))
      (h1.shp hg s _ e rfl (fun hs => hs) hc h),
    fun hg s s' e e' => (h1.celK hg s ⟨g1, s.soft, s.sofp⟩ e rfl).trans
      (h2.celK (h1.ok hg) ⟨g1, s.soft, s.sofp⟩ s' rfl e') (by rw [e]; exact h1.bo_le),
    fun hg s s' e e' => (h1.parK hg s ⟨g1, s.soft, s.sofp⟩ e rfl).trans
      (h2.parK (h1.ok hg) ⟨g1, s.soft, s.sofp⟩ s' rfl e') (by rw [e]; exact h1.bo_le),
    fun hg s s' e e' hc x hx => by
      have hN1 := h1.celN hg s ⟨g1, s.soft, s.sofp⟩ e rfl hc
      by_cases hlt : x < g1.bo
      · exact h2.celK (h1.ok hg) ⟨g1, s.soft, s.sofp⟩ s' rfl e' x hlt (hN1 x hx)
      · exact h2.celN (h1.ok hg) ⟨g1, s.soft, s.sofp⟩ s' rfl e' (fun y _ hy' => by
          by_cases hy : y < g.bo
          · exact h1.celK hg s ⟨g1, s.soft, s.sofp⟩ e rfl y (by rw [e]; exact hy) (hc y hy (hT y hy hy'))
          · exact hN1 y (Nat.le_of_not_lt hy)) x (Nat.le_of_not_lt hlt)⟩
  · intro x hx
    rw [h2.tags x (Nat.lt_of_lt_of_le hx h1.bo_le), h1.tags x hx]
  · intro k hk
    rw [h2.cond_old k (Nat.lt_of_lt_of_le hk h1.re_le), h1.cond_old k hk]
  · intro k e hk
    rcases h2.cond_new k e hk with h | ⟨a, b, c, d⟩
    · rcases h1.cond_new k e h with h' | ⟨a, b, c, d⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, Nat.lt_of_lt_of_le b h2.re_le, Nat.lt_of_lt_of_le c h2.re_le, d⟩
    · exact Or.inr ⟨Nat.le_trans h1.re_le a, b, c, d⟩
  · intro x hx hn
    rw [h2.frame x (Nat.lt_of_lt_of_le hx h1.bo_le) (fun h => hn (hT x hx h)), h1.frame x hx hn]
  · intro x b hb
    obtain ⟨b1, hb1, e1⟩ := h1.keep x b hb
    obtain ⟨b2, hb2, e2⟩ := h2.keep x b1 hb1
    exact ⟨b2, hb2, e2.trans e1⟩

/-- A step with more blocks that may have changed and more tags. -/
theorem Step.mono {g g' : Gen TM} {T T' : Nat → Prop} {Tg Tg' : List Nat → Prop} (h : Step g g' T Tg)
    (hT : ∀ x, x < g.bo → T x → T' x) (hTg : ∀ t, Tg t → Tg' t) : Step g g' T' Tg' :=
  ⟨h.drop, h.re_le, h.bo_le, h.tags, h.cond_old,
    fun k e hk => (h.cond_new k e hk).elim Or.inl (fun ⟨a, b, c, d⟩ => Or.inr ⟨a, b, c, hTg _ d⟩),
    fun x hx hn => h.frame x hx (fun ht => hn (hT x hx ht)), h.keep,
    fun s e hs hn => h.okS s e hs (fun x hx ht => hn x hx (hT x hx ht)), h.jmp,
    h.edg, fun hg s s' e e' es hc => h.shp hg s s' e e' es (fun hs x hx ht => hc hs x hx (hT x hx ht)),
    h.celK, h.parK, fun hg s s' e e' hc => h.celN hg s s' e e' (fun x hx ht => hc x hx (hT x hx ht))⟩

/-- A block whose registers are below `N`, read through two proxy maps that are the same below `N`. -/
theorem renBlob_cond {c c' : TM (Nat × List Nat)} {N : Nat} (hc : ∀ k, k < N → HoonMap.get c' k = HoonMap.get c k)
    (b : Blob) (hd : ∀ x ∈ b.par, x < N) (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < N) :
    renBlob (unproxy c') b = renBlob (unproxy c) b :=
  renBlob_congr _ _ b (fun x hx => unproxy_congr (hc x (hd x hx)))
    (fun p hp x hx => unproxy_congr (hc x (hu x (by
      simp only [List.mem_append, List.mem_flatMap]; exact Or.inl ⟨p, hp, hx⟩))))
    (fun x hx => unproxy_congr (hc x (hu x (by simp [hx]))))

/-- **The open code of an old block that the step did not change stays.** -/
theorem Step.frameU {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step g g' T Tg) (hok : GOK g)
    (x : Nat) (hx : x < g.bo) (hn : ¬ T x) : HoonMap.get (unpM g') x = HoonMap.get (unpM g) x := by
  obtain ⟨s, rfl, hs⟩ := hok
  rw [get_unpM, get_unpM, h.frame x hx hn]
  cases hg : HoonMap.get s.g.blocks x with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    rw [renBlob_cond h.cond_old b (fun y hy => hs.defs x b hg y (by simp [hy])) (hs.uses x b hg)]

/-- **The frame of the bonds across a step** whose changed old blocks are `Bare` (what `Step.okS` asks). -/
theorem Step.bfr {s s' : GenSf TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step s.g s'.g T Tg) (hok : StOK s)
    (hT : ∀ x, x < s.g.bo → T x → Bare s x) : BFr s s' := fun o c hc => by
  have hlt := hok.key_lt hc
  refine h.frameU hok.gok o hlt (fun ht => ?_)
  have := (hT o hlt ht).1
  rw [hc] at this; cases this

/-- The open code of a block of the old state: it stays a block, with its parameters. -/
theorem Step.keepU {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step g g' T Tg) (hok : GOK g)
    (x : Nat) (b : Blob) (hb : HoonMap.get (unpM g) x = some b) :
    ∃ b', HoonMap.get (unpM g') x = some b' ∧ b'.par = b.par := by
  obtain ⟨s, rfl, hs⟩ := hok
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks x with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    obtain ⟨b1, hb1, e1⟩ := h.keep x b0 hg
    refine ⟨renBlob (unproxy g'.cond) b1, by rw [get_unpM, hb1]; rfl, ?_⟩
    rw [← hb]
    simp only [renBlob]
    rw [e1]
    exact List.map_congr_left fun y hy => unproxy_congr (h.cond_old y (hs.defs x b0 hg y (by simp [hy])))

/-- A register at or above `re-gen` is no proxy. -/
theorem GOK.cond_none {g : Gen TM} (h : GOK g) {x : Nat} (hx : g.re ≤ x) : HoonMap.get g.cond x = none := by
  obtain ⟨s, rfl, hs⟩ := h
  exact cond_none_of_ge hs hx

theorem GOK.nodrop {g : Gen TM} (h : GOK g) : g.drop = false := by
  obtain ⟨s, rfl, hs⟩ := h
  exact hs.nodrop

/-- A well formed state with a greater counter of registers. -/
theorem GOK.re {g : Gen TM} (h : GOK g) (n : Nat) (hn : g.re ≤ n) : GOK { g with re := n } := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨_, rfl, StOK_prep hs (Prep.re s.g n hn) (fun _ p hp => by cases hp) (NoPl.nil _)⟩

/-- `+re`. -/
theorem step_re (g : Gen TM) (hd : g.drop = false) (T : Nat → Prop) (Tg : List Nat → Prop) :
    Step g { g with re := g.re + 1 } T Tg :=
  ⟨hd, Nat.le_succ _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ _ _ => rfl,
    fun _ b h => ⟨b, h, rfl⟩, fun s e hs _ => by
      subst e; exact StOK_prep hs (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _), fun _ _ h => h,
    fun s e hg hs => by subst e; exact EJ.same (hg.elt hs) _ rfl rfl,
    fun _ s s' e e' es _ h => h.same (by rw [e', e]) (es := es),
    fun _ s s' e e' => CelKeep.same (by rw [e', e]),
    fun _ s s' e e' => ParKeep.same (by rw [e', e]),
    fun hg s s' _ e' _ => celN_same (g' := { g with re := g.re + 1 }) hg rfl s s' e'⟩

/-- `+proxy` that returns: the block has a tag, the proxy is the next register, and it is recorded. -/
theorem proxy_inv {r o p : Nat} {g g' : Gen TM} (h : proxy r o g = some (p, g')) (hd : g.drop = false) :
    ∃ tag, HoonMap.get g.tags o = some tag ∧ p = g.re ∧
      g' = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } := by
  have h' : (if g.drop = true then some (g.re, ({ g with re := g.re + 1 } : Gen TM)) else
      (HoonMap.get g.tags o).map fun tag =>
        (g.re, ({ g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } : Gen TM))) = some (p, g') := h
  rw [if_neg (by rw [hd]; simp)] at h'
  cases ht : HoonMap.get g.tags o with
  | none => rw [ht] at h'; cases h'
  | some tag =>
    rw [ht] at h'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
    exact ⟨tag, rfl, h'.1.symm, h'.2.symm⟩

/-- The state after `+proxy`. -/
theorem step_proxy (g : Gen TM) (hok : GOK g) (r : Nat) (hr : r < g.re) (tag : List Nat) (T : Nat → Prop)
    (Tg : List Nat → Prop) (hTg : Tg tag) (hrn : HoonMap.get g.cond r = none) :
    Step g { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } T Tg := by
  refine ⟨hok.nodrop, Nat.le_succ _, Nat.le_refl _, fun _ _ => rfl, ?_, ?_, fun _ _ _ => rfl,
    fun _ b h => ⟨b, h, rfl⟩, ?_, fun _ _ h => h, fun s e hg hs => by subst e; exact EJ.same (hg.elt hs) _ rfl rfl, fun _ s s' e e' es _ h => by
      subst e
      exact h.sameB (by rw [e']) (h.cel.proxy (by rw [e']) (by rw [e']) hok.bare.defs hok.bare.cond hr hrn)
        (fun hs => (h.monoC (es hs)).proxy (by rw [e']) (by rw [e']) hok.bare.uses),
    fun _ s s' e e' => CelKeep.same (by rw [e', e]),
    fun _ s s' e e' => ParKeep.same (by rw [e', e]),
    fun hg s s' _ e' _ => celN_same (g' := { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) })
      hg rfl s s' e'⟩
  · intro k hk
    show HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = _
    rw [HoonMap.get_put, if_neg (by omega)]
  · intro k e hk
    have hk' : HoonMap.get (HoonMap.put g.cond g.re (r, tag)) k = some e := hk
    rw [HoonMap.get_put] at hk'
    by_cases hkk : k = g.re
    · rw [if_pos hkk] at hk'
      cases hk'
      exact Or.inr ⟨by omega, by show k < g.re + 1; omega, by show r < g.re + 1; omega, hTg⟩
    · rw [if_neg hkk] at hk'
      exact Or.inl hk'
  · intro s e hs _
    subst e
    refine ⟨hs.nodrop, hs.lab, hs.acyc, fun o b hb x hx => Nat.lt_succ_of_lt (hs.defs o b hb x hx), ?_,
      fun o b hb x hx => Nat.lt_succ_of_lt (hs.uses o b hb x hx), hs.sofp, hs.tagl,
      hs.dom.same (Nat.le_refl _) rfl rfl rfl rfl hs.soft.regs (fun x hx hn => by
        show HoonMap.get (HoonMap.put s.g.cond s.g.re (r, tag)) x = none
        rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hx)]; exact hn), hs.soft.mono rfl rfl (Nat.le_refl _) (Nat.le_succ _) (fun _ h => h) (fun _ _ h => h),
      hs.zero⟩
    intro k e hk
    have hk' : HoonMap.get (HoonMap.put s.g.cond s.g.re (r, tag)) k = some e := hk
    rw [HoonMap.get_put] at hk'
    show k < s.g.re + 1 ∧ e.1 < s.g.re + 1
    by_cases hkk : k = s.g.re
    · rw [if_pos hkk] at hk'
      cases hk'
      exact ⟨by omega, by show r < s.g.re + 1; omega⟩
    · rw [if_neg hkk] at hk'
      have := hs.cond k e hk'
      omega

/-- The proxy that `+proxy` made reads its register, and the registers below it read as before. -/
theorem unproxy_put_self (c : TM (Nat × List Nat)) (k r : Nat) (tag : List Nat) :
    unproxy (HoonMap.put c k (r, tag)) k = r := by
  simp [unproxy, HoonMap.get_put]

theorem unproxy_put_ne (c : TM (Nat × List Nat)) (k r x : Nat) (tag : List Nat) (h : x ≠ k) :
    unproxy (HoonMap.put c k (r, tag)) x = unproxy c x := by
  simp [unproxy, HoonMap.get_put, h]

/-- `+add-ops` that returns in a state that emits code: the block is there. -/
theorem addOps_inv {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g'))
    (hd : g.drop = false) :
    ∃ b, HoonMap.get g.blocks o = some b ∧
      g' = { g with blocks := HoonMap.put g.blocks o { b with body := K ++ b.body } } := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.blocks o).map fun b =>
        ((), ({ g with blocks := HoonMap.put g.blocks o { b with body := K ++ b.body } } : Gen TM))) =
      some ((), g') := h
  rw [if_neg (by rw [hd]; simp)] at h'
  cases hb : HoonMap.get g.blocks o with
  | none => rw [hb] at h'; cases h'
  | some b =>
    rw [hb] at h'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h'
    exact ⟨b, rfl, h'.symm⟩

/-- **`+add-ops`** with ops whose registers are in the state: a step that changes the block `o` only.  Since
2026-12-23 (run 47, the field `once` of `BlkShape`): the destinations of the ops are distinct (`hKn`) and defined
by no block of the state (`hKf`). -/
theorem step_addOps {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g')) (hok : GOK g)
    (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g.re) (Tg : List Nat → Prop)
    (hKc : OpsCel K) (hKp : NoPx g.cond (opDsts K))
    (hKn : (opDsts K).Nodup) (hKf : ∀ r ∈ opDsts K, ∀ x b, HoonMap.get g.blocks x = some b → r ∉ Opt.blockDefs b) :
    Step g g' (· = o) Tg ∧ g'.cond = g.cond ∧ g'.re = g.re ∧ g'.bo = g.bo ∧
    ∀ b, HoonMap.get (unpM g) o = some b →
      HoonMap.get (unpM g') o = some ⟨b.par, K.map (renPole (unproxy g.cond)) ++ b.body, b.fin⟩ := by
  have hd := hok.nodrop
  obtain ⟨b0, hb0, rfl⟩ := addOps_inv h hd
  have hP := prep_addOps g _ o K hd h
  refine ⟨⟨hd, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => Or.inl h, ?_, ?_, ?_,
    fun t _ hj x b hb => by
      have hb' : HoonMap.get (HoonMap.put g.blocks o { b0 with body := K ++ b0.body }) x = some b := hb
      rw [HoonMap.get_put] at hb'
      split at hb'
      · cases hb'; exact hj o b0 hb0
      · exact hj x b hb',
    fun s e hg hs => by
      subst e
      refine EJ.sameFin (hg.elt hs) _ rfl (fun x => ?_)
      show (HoonMap.get (HoonMap.put s.g.blocks o { b0 with body := K ++ b0.body }) x).map (·.fin) = _
      rw [HoonMap.get_put]
      split
      · next hx => subst hx; rw [hb0]; rfl
      · rfl, fun _ s s' e e' es hc hS => by
        subst e
        exact hS.prepB hP (by rw [e']) (hS.cel.prep (by rw [e']) (fun x => by rw [e']; exact hP.blocks x)
          (fun x _ => by
            by_cases hx : x = o
            · rw [if_pos hx]; exact ⟨hKc, hKp⟩
            · rw [if_neg hx]; exact ⟨opsCel_nil, noPx_nil _⟩))
          (fun hs => (hS.monoC (es hs)).prep (K := fun x => if x = o then K else [])
            (fun _ _ _ _ _ hn => by rw [e']; exact hn) (fun x => by rw [e']; exact hP.blocks x)
            (fun x b hb => by
              by_cases hx : x = o
              · rw [if_pos hx]; subst hx
                exact Or.inr ⟨hKc, hc (es hs) x (hok.bare.lab x b0 hb0).1 rfl b hb⟩
              · rw [if_neg hx]; exact Or.inl rfl))
          (hS.once.ofPrep1 hP (by rw [e']) o (fun x hx => if_neg hx)
            (by show (opDsts (if o = o then K else [])).Nodup; rw [if_pos rfl]; exact hKn)
            (by show DefFresh s (opDsts (if o = o then K else [])); rw [if_pos rfl]; exact hKf)),
      fun _ s s' e e' x _ hcx => by
        subst e
        intro b' hg'
        rw [e'] at hg'
        have hg2 : HoonMap.get (HoonMap.put s.g.blocks o { b0 with body := K ++ b0.body }) x = some b' := hg'
        rw [HoonMap.get_put] at hg2
        split at hg2
        · next hxo =>
          cases hg2
          subst hxo
          exact hKc.append (hcx b0 hb0)
        · exact hcx b' hg2,
      fun _ s s' e e' => by
        subst e
        exact ParKeep.prep (K := fun x => if x = o then K else []) (fun x => by rw [e']; exact hP.blocks x),
      fun _ s s' e e' _ x hx => by
        subst e
        intro b' hg'
        rw [e'] at hg'
        have hg2 : HoonMap.get (HoonMap.put s.g.blocks o { b0 with body := K ++ b0.body }) x = some b' := hg'
        rw [HoonMap.get_put] at hg2
        split at hg2
        · next hxo =>
          subst hxo
          exact absurd (hok.bare.lab x b0 hb0).1 (Nat.not_lt.2 hx)
        · exact absurd (hok.bare.lab x b' hg2).1 (Nat.not_lt.2 hx)⟩,
    rfl, rfl, rfl, ?_⟩
  · intro x _ hn
    show HoonMap.get (HoonMap.put g.blocks o _) x = _
    rw [HoonMap.get_put, if_neg hn]
  · intro x b hb
    by_cases hx : x = o
    · subst hx
      rw [hb0] at hb
      cases hb
      exact ⟨{ b0 with body := K ++ b0.body },
        by show HoonMap.get (HoonMap.put g.blocks x _) x = _; rw [HoonMap.get_put, if_pos rfl], rfl⟩
    · exact ⟨b, by show HoonMap.get (HoonMap.put g.blocks o _) x = _; rw [HoonMap.get_put, if_neg hx]; exact hb, rfl⟩
  · intro s e hs hn
    subst e
    exact StOK_prep hs hP (fun x p hp y hy => by
      by_cases hx : x = o
      · rw [if_pos hx] at hp; exact hK p hp y hy
      · rw [if_neg hx] at hp; cases hp) (NoPl.at1 (hn o (hs.lab o b0 hb0).1 rfl).1 (hn o (hs.lab o b0 hb0).1 rfl).2)
  · intro b hb
    rw [get_unpM] at hb ⊢
    rw [hb0] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    show (HoonMap.get (HoonMap.put g.blocks o _) o).map _ = _
    rw [HoonMap.get_put, if_pos rfl, ← hb]
    simp only [Option.map_some, renBlob, List.map_append]

/-! ### A step without the clause (BLK-SHAPE) (run 47)

The pass of the families ((FAM-HOME), (QUIET), `Unused`) reads of a step its frame and its proxies only.  Since the
field `once` of `BlkShape`, `step_addOps` asks that the destinations of the ops are distinct and defined by no
block of the state; the lemmas of that pass about a gate at a block (`kernGate_use`, `gate_use_core`) do not know
it, so they give a `StepU`: the first nine clauses of `Step`. -/

structure StepU (g g' : Gen TM) (T : Nat → Prop) (Tg : List Nat → Prop) : Prop where
  drop : g'.drop = false
  re_le : g.re ≤ g'.re
  bo_le : g.bo ≤ g'.bo
  tags : ∀ x, x < g.bo → HoonMap.get g'.tags x = HoonMap.get g.tags x
  cond_old : ∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k
  cond_new : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
    (g.re ≤ k ∧ k < g'.re ∧ e.1 < g'.re ∧ Tg e.2)
  frame : ∀ x, x < g.bo → ¬ T x → HoonMap.get g'.blocks x = HoonMap.get g.blocks x
  keep : ∀ x b, HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧ b'.par = b.par
  okS : ∀ s : GenSf TM, s.g = g → StOK s → (∀ x, x < g.bo → T x → Bare s x) →
    StOK ⟨g', s.soft, s.sofp⟩

theorem Step.toU {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : Step g g' T Tg) : StepU g g' T Tg :=
  ⟨h.drop, h.re_le, h.bo_le, h.tags, h.cond_old, h.cond_new, h.frame, h.keep, h.okS⟩

theorem StepU.ok {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : StepU g g' T Tg) (hok : GOK g) :
    GOK g' :=
  ⟨_, rfl, h.okS _ rfl hok.bare (fun x _ _ => ⟨HoonMap.get_empty x, fun o c hc => by
    have hc' : HoonMap.get (HoonMap.empty : TM SoftCall) o = some c := hc
    rw [HoonMap.get_empty] at hc'; cases hc'⟩)⟩

theorem StepU.trans {g g1 g2 : Gen TM} {T T' : Nat → Prop} {Tg : List Nat → Prop} (h1 : StepU g g1 T Tg)
    (h2 : StepU g1 g2 T' Tg) (hT : ∀ x, x < g.bo → T' x → T x) : StepU g g2 T Tg := by
  refine ⟨h2.drop, Nat.le_trans h1.re_le h2.re_le, Nat.le_trans h1.bo_le h2.bo_le, ?_, ?_, ?_, ?_, ?_,
    fun s e hs hn => h2.okS ⟨g1, s.soft, s.sofp⟩ rfl (h1.okS s e hs hn) (fun x _ hx' => by
      by_cases hx : x < g.bo
      · exact hn x hx (hT x hx hx')
      · exact ⟨hs.soft_none (by rw [e]; omega), fun o c hc => by
          have h3 := hs.plain_lt (o := o) (c := c) hc
          have h4 := hs.last_lt (o := o) (c := c) hc
          rw [e] at h3 h4; omega⟩)⟩
  · intro x hx
    rw [h2.tags x (Nat.lt_of_lt_of_le hx h1.bo_le), h1.tags x hx]
  · intro k hk
    rw [h2.cond_old k (Nat.lt_of_lt_of_le hk h1.re_le), h1.cond_old k hk]
  · intro k e hk
    rcases h2.cond_new k e hk with h | ⟨a, b, c, d⟩
    · rcases h1.cond_new k e h with h' | ⟨a, b, c, d⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, Nat.lt_of_lt_of_le b h2.re_le, Nat.lt_of_lt_of_le c h2.re_le, d⟩
    · exact Or.inr ⟨Nat.le_trans h1.re_le a, b, c, d⟩
  · intro x hx hn
    rw [h2.frame x (Nat.lt_of_lt_of_le hx h1.bo_le) (fun h => hn (hT x hx h)), h1.frame x hx hn]
  · intro x b hb
    obtain ⟨b1, hb1, e1⟩ := h1.keep x b hb
    obtain ⟨b2, hb2, e2⟩ := h2.keep x b1 hb1
    exact ⟨b2, hb2, e2.trans e1⟩

/-- **The open code of an old block that the step did not change stays.** -/
theorem StepU.frameU {g g' : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (h : StepU g g' T Tg) (hok : GOK g)
    (x : Nat) (hx : x < g.bo) (hn : ¬ T x) : HoonMap.get (unpM g') x = HoonMap.get (unpM g) x := by
  obtain ⟨s, rfl, hs⟩ := hok
  rw [get_unpM, get_unpM, h.frame x hx hn]
  cases hg : HoonMap.get s.g.blocks x with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    rw [renBlob_cond h.cond_old b (fun y hy => hs.defs x b hg y (by simp [hy])) (hs.uses x b hg)]

/-- **`+add-ops`** with ops whose registers are in the state, without the clause (BLK-SHAPE). -/
theorem stepU_addOps {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g')) (hok : GOK g)
    (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g.re) (Tg : List Nat → Prop) :
    StepU g g' (· = o) Tg ∧ g'.cond = g.cond ∧ g'.re = g.re ∧ g'.bo = g.bo ∧
    ∀ b, HoonMap.get (unpM g) o = some b →
      HoonMap.get (unpM g') o = some ⟨b.par, K.map (renPole (unproxy g.cond)) ++ b.body, b.fin⟩ := by
  have hd := hok.nodrop
  obtain ⟨b0, hb0, rfl⟩ := addOps_inv h hd
  have hP := prep_addOps g _ o K hd h
  refine ⟨⟨hd, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => Or.inl h, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, ?_⟩
  · intro x _ hn
    show HoonMap.get (HoonMap.put g.blocks o _) x = _
    rw [HoonMap.get_put, if_neg hn]
  · intro x b hb
    by_cases hx : x = o
    · subst hx
      rw [hb0] at hb
      cases hb
      exact ⟨{ b0 with body := K ++ b0.body },
        by show HoonMap.get (HoonMap.put g.blocks x _) x = _; rw [HoonMap.get_put, if_pos rfl], rfl⟩
    · exact ⟨b, by show HoonMap.get (HoonMap.put g.blocks o _) x = _; rw [HoonMap.get_put, if_neg hx]; exact hb, rfl⟩
  · intro s e hs hn
    subst e
    exact StOK_prep hs hP (fun x p hp y hy => by
      by_cases hx : x = o
      · rw [if_pos hx] at hp; exact hK p hp y hy
      · rw [if_neg hx] at hp; cases hp) (NoPl.at1 (hn o (hs.lab o b0 hb0).1 rfl).1 (hn o (hs.lab o b0 hb0).1 rfl).2)
  · intro b hb
    rw [get_unpM] at hb ⊢
    rw [hb0] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    show (HoonMap.get (HoonMap.put g.blocks o _) o).map _ = _
    rw [HoonMap.get_put, if_pos rfl, ← hb]
    simp only [Option.map_some, renBlob, List.map_append]

/-! ## 2. What a step means at its block -/

/-- `+add-ops`: the ops define registers that stand for new registers or registers of `R`. -/
theorem defsG_addOps {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g'))
    (hd : g.drop = false) (N : Nat) (R : Nat → Prop)
    (hK : ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → N ≤ unproxy g.cond d ∨ R (unproxy g.cond d)) :
    ∀ x, x < N → ¬ R x → NoDB g x → NoDB g' x := by
  obtain ⟨b0, hb0, rfl⟩ := addOps_inv h hd
  intro x hx hn hN o' b hb d hdm
  have hb' : HoonMap.get (HoonMap.put g.blocks o { b0 with body := K ++ b0.body }) o' = some b := hb
  show unproxy g.cond d ≠ x
  rw [HoonMap.get_put] at hb'
  split at hb'
  · cases hb'
    rcases mem_defs_prep (b := b0) (K := K) hdm with h1 | ⟨p, hp, hpd⟩
    · exact hN o b0 hb0 d h1
    · rcases hK p hp d hpd with h2 | h2
      · omega
      · exact fun e => hn (e ▸ h2)
  · exact hN o' b hb' d hdm

/-- `+add-ops` with ops that define no register which stands for `x`. -/
theorem noDB_addOps {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g'))
    (hd : g.drop = false) {x : Nat} (hx : NoDB g x)
    (hK : ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → unproxy g.cond d ≠ x) : NoDB g' x :=
  defsG_addOps h hd (x + 1) (· ≠ x) (fun p hp d hd' => Or.inr (hK p hp d hd')) x (Nat.lt_succ_self _)
    (fun h' => h' rfl) hx

/-- A code holds the blocks that the step made, no request is at one of them, and the hook does nothing at
one of them (none is the block of a bond). -/
def Ext (g g' : Gen TM) (bl : TM Blob) (Xh : Hook σ) (rq : List Req) : Prop :=
  ∀ x, g.bo ≤ x → x < g'.bo → HoonMap.get bl x = HoonMap.get (unpM g') x ∧ rq.filter (·.o == x) = [] ∧ Xh.Inert x

/-- **What a step means at the block `o`.**  In every code that holds the blocks made by the step, under requests
none of which is at one of them, on a store that meets `Pin`: when `fit` holds, the new content of `o` leads to
its old content on a store with `Res`; when it does not, the new content crashes with the trace. -/
def Sem (g g' : Gen TM) (o : Nat) (Pin : Regs → Prop) (fit : Prop) (Res : Regs → Regs → Prop) : Prop :=
  ∀ b, HoonMap.get (unpM g) o = some b → ∃ b', HoonMap.get (unpM g') o = some b' ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (Xh : Hook σ) (rq : List Req), Ext g g' bl Xh rq →
      ∀ (st : σ) (tr : Trace) (m : Regs), Pin m →
        (fit → ∃ m3, Path O scry bl Xh rq st tr b' m b m3 ∧ Res m m3) ∧ (¬ fit → Crash O scry bl Xh rq b' st tr m)

/-- **Two steps at one block**: the content that the later step made runs first. -/
theorem Sem.trans {g g1 g2 : Gen TM} {o : Nat} {Pin1 Pin2 : Regs → Prop} {fit1 fit2 : Prop}
    {Res1 Res2 : Regs → Regs → Prop} (h1 : Sem g g1 o Pin1 fit1 Res1) (h2 : Sem g1 g2 o Pin2 fit2 Res2)
    (hbo1 : g.bo ≤ g1.bo) (hbo2 : g1.bo ≤ g2.bo)
    (hfr : ∀ x, g.bo ≤ x → x < g1.bo → HoonMap.get (unpM g2) x = HoonMap.get (unpM g1) x)
    (hpin : ∀ m m1, Pin2 m → Res2 m m1 → Pin1 m1) :
    Sem g g2 o Pin2 (fit1 ∧ fit2) (fun m m3 => ∃ m1, Res2 m m1 ∧ Res1 m1 m3) := by
  intro b hb
  obtain ⟨b1, hb1, S1⟩ := h1 b hb
  obtain ⟨b2, hb2, S2⟩ := h2 b1 hb1
  refine ⟨b2, hb2, ?_⟩
  intro σ O scry bl Xh rq hE st tr m hp
  have hE1 : Ext g g1 bl Xh rq := fun x a c =>
    ⟨(hE x a (Nat.lt_of_lt_of_le c hbo2)).1.trans (hfr x a c), (hE x a (Nat.lt_of_lt_of_le c hbo2)).2⟩
  have hE2 : Ext g1 g2 bl Xh rq := fun x a c => hE x (Nat.le_trans hbo1 a) c
  constructor
  · rintro ⟨f1, f2⟩
    obtain ⟨m1, p2, r2⟩ := (S2 O scry bl Xh rq hE2 st tr m hp).1 f2
    obtain ⟨m3, p1, r1⟩ := (S1 O scry bl Xh rq hE1 st tr m1 (hpin m m1 hp r2)).1 f1
    exact ⟨m3, p2.trans p1, m1, r2, r1⟩
  · intro hn
    by_cases f2 : fit2
    · obtain ⟨m1, p2, r2⟩ := (S2 O scry bl Xh rq hE2 st tr m hp).1 f2
      exact p2.crash ((S1 O scry bl Xh rq hE1 st tr m1 (hpin m m1 hp r2)).2 (fun f1 => hn ⟨f1, f2⟩))
    · exact (S2 O scry bl Xh rq hE2 st tr m hp).2 f2

/-- A stronger premise, an equivalent `fit`, a weaker result. -/
theorem Sem.mono {g g' : Gen TM} {o : Nat} {Pin Pin' : Regs → Prop} {fit fit' : Prop}
    {Res Res' : Regs → Regs → Prop} (h : Sem g g' o Pin fit Res) (hp : ∀ m, Pin' m → Pin m) (hf : fit' ↔ fit)
    (hr : ∀ m m3, Pin' m → Res m m3 → Res' m m3) : Sem g g' o Pin' fit' Res' := by
  intro b hb
  obtain ⟨b', hb', S⟩ := h b hb
  refine ⟨b', hb', ?_⟩
  intro σ O scry bl Xh rq hE st tr m hpm
  have := S O scry bl Xh rq hE st tr m (hp m hpm)
  exact ⟨fun f => by
      obtain ⟨m3, p, r⟩ := this.1 (hf.1 f)
      exact ⟨m3, p, hr m m3 hpm r⟩,
    fun f => this.2 (fun f' => f (hf.2 f'))⟩

/-- A step that leaves the open code of the block as it is. -/
theorem Sem.skip {g g' : Gen TM} {o : Nat} (Pin : Regs → Prop)
    (h : HoonMap.get (unpM g') o = HoonMap.get (unpM g) o) : Sem g g' o Pin True (fun m m3 => m3 = m) := by
  intro b hb
  refine ⟨b, by rw [h, hb], ?_⟩
  intro σ O scry bl Xh rq _ st tr m _
  exact ⟨fun _ => ⟨m, Path.refl O scry bl Xh rq st tr b m, rfl⟩, fun f => (f trivial).elim⟩

/-- **`+add-ops`**: ops in front of the block that return on a store that meets `Pin` when `fit` holds, with
`Res`, and crash with the trace when it does not. -/
theorem Sem.ops {g g' : Gen TM} {o : Nat} {Pin : Regs → Prop} {fit : Prop} {Res : Regs → Regs → Prop}
    {K : List Pole}
    (hu : ∀ b, HoonMap.get (unpM g) o = some b → HoonMap.get (unpM g') o = some ⟨b.par, K ++ b.body, b.fin⟩)
    (hK : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs), Pin m →
      (fit → ∃ m3 u, runOps O scry st m tr K = some (Tone.zero u, m3, tr, st) ∧ Res m m3) ∧
      (¬ fit → ∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st))) :
    Sem g g' o Pin fit Res := by
  intro b hb
  refine ⟨_, hu b hb, ?_⟩
  obtain ⟨par, body, fin⟩ := b
  intro σ O scry bl Xh rq _ st tr m hp
  have := hK O scry st tr m hp
  exact ⟨fun f => by
      obtain ⟨m3, u, hr, res⟩ := this.1 f
      exact ⟨m3, Path.ops bl Xh rq par body fin hr, res⟩,
    fun f => by
      obtain ⟨m3, hr⟩ := this.2 f
      exact Crash.ops bl Xh rq par body fin hr⟩

end Formalization.SkaModel.RunSpec
