import lemmas.Ska.CompRingContract
import Lean

/-!
# The arms of `+comp` do not read the ops of the blocks: a simulation over a relation of blocks (tracks K11, R)

`RingEraseU env nm` (`CompRingContract.lean`, the leaf `RingLeaves.eraseU`) asks that the mono
compile through rings and the one at `env.noRing` agree up to the erasure of the ring ops.  The
two compiles differ only in the call ops of `callOpR` / `jumpOpR`; every other arm reads of a
block only its parameters and whether it ends in a `%hop`, puts plain ops in front of its body,
and replaces its parameters or its end by a plain one.  So the proof is ONE simulation, over any
relation of blocks that such steps keep, and the rings are an instance.

* `plainP`, `plainT`, `PlainOps`: ops and ends that are no call.
* `BlobRel B` (class): what the arms need of a relation of blocks.  `GenRel B g g'`: two states
  with `B`-related blocks, every other field equal.  `CMSim B m m0`: two steps that, from related
  states, both crash or return the same value at related states.  `CMPost P m`: a fact of the
  value a step returns (`copyNeed_post`, `kernLoop_post`: the op lists are plain).
* The primitives that touch the state (`re_sim` .. `sectStep_sim`, `emir_rel`, `emit_rel`,
  `addOps_sim`, `insertHop_sim`, `jabBlock_sim`, `lensHop_rel`, `sectThread_sim`).
* `StRes R`, `StSim R`, `StPost`: the same for any state monad over `Option` and relation `R` of
  states (`CMSim B` is `StSim (GenRel B)`; the soft model's `SSim`, `CompRingSoft.lean`, is the
  other instance); `PlainFn` (a function whose op lists are plain, for `plain_side`).
* The tactic `cmsim`: one step by the head of the goal's first step (`pure`, a crash, `bind`,
  `get` followed by the test of `drop`, `if` / `match`, a constant `c` by its theorem `c_sim`, a
  hypothesis).  The command `cm_sim c by tac` states `c_sim : CMSim B (c ..) (c ..)` from the
  type of `c` (a list of ops among the arguments is assumed plain) and proves it by `tac`.
* Every arm the run reaches, by `cmsim` (68 constants; the mutual walks by structural recursion).
* `CallRel B b rin`: `B` relates the call blocks of a callee with the ring `rin` and with none.
  **`runLCMR_sim`**: under it `runLCMR env` simulates `runLCMR env.noRing`, by one induction over
  the nomm.
* `BRing rg rg'`: equal erasures, the rings of `rg` in the first block (`BlobOk`, with `OpRing` /
  `FinRing` of `CompRingSem.lean`), of `rg'` in the second; a `BlobRel`.  `callRel_rings`,
  **`runLCMR_rings`**: the run through rings against `runLCM env.noRing`, over `BRing env.rings
  none`.  **`preStraightU`**, **`preStraightF`**: the states `+to-straight` reads in the two
  compiles are related by it (so the ring compile's blocks have the rings `env.rings`, the other's
  none, before `+to-straight`).
* `StraightErase Map`: `+to-straight` commutes with the erasure (proved in
  `CompRingStraight.lean` where the order of `keys` depends only on the set of the keys).
* **`finishLUR_sim`**, **`finishF_sim`** (`preF_sim`, `finishF_pre`): `+compile-unary` and the
  n-ary final pass on two runs that simulate over `B` give what `+to-straight` gives on block
  maps related by `B`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Plain ops, the relation of blocks, of states, of steps -/

/-- An op that is no call. -/
def plainP : Pole → Bool
  | Pole.cal _ _ _ | Pole.caf _ _ _ _ | Pole.cam _ _ _ _ | Pole.csl _ _ _ | Pole.csf _ _ _ _ | Pole.csm _ _ _ _ => false
  | _ => true

/-- An end that is no tail call. -/
def plainT : Termin → Bool
  | Termin.jmp _ _ | Termin.jmf _ _ _ | Termin.jsp _ _ | Termin.jsf _ _ _ => false
  | _ => true

/-- Ops with no call among them. -/
def PlainOps (ops : List Pole) : Prop := ∀ p ∈ ops, plainP p = true

theorem PlainOps.nil : PlainOps [] := fun _ h => by cases h

theorem PlainOps.cons {p : Pole} {l : List Pole} (hp : plainP p = true) (hl : PlainOps l) : PlainOps (p :: l) :=
  fun q hq => by
    rcases List.mem_cons.mp hq with rfl | h
    · exact hp
    · exact hl q h

theorem PlainOps.map {α : Type} (f : α → Pole) (hf : ∀ a, plainP (f a) = true) (l : List α) : PlainOps (l.map f) :=
  fun q hq => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    exact hf a

/-- **A relation of blocks that the arms of `+comp` keep**: they read a block's parameters and
whether it ends in a `%hop` (and where to), put plain ops in front of its body, and replace its
parameters or its end by a plain one; a new block of plain ops is related to itself. -/
class BlobRel (B : Blob → Blob → Prop) : Prop where
  par : ∀ {b b' : Blob}, B b b' → b.par = b'.par
  hop : ∀ {b b' : Blob}, B b b' → ∀ t, b.fin = Termin.hop t ↔ b'.fin = Termin.hop t
  plain : ∀ (par : List Nat) (body : List Pole) (fin : Termin), PlainOps body → plainT fin = true →
    B ⟨par, body, fin⟩ ⟨par, body, fin⟩
  body : ∀ {b b' : Blob} (ops ops' : List Pole), B b b' → PlainOps ops → PlainOps ops' →
    B ⟨b.par, ops ++ b.body ++ ops', b.fin⟩ ⟨b'.par, ops ++ b'.body ++ ops', b'.fin⟩
  setPar : ∀ {b b' : Blob} (p : List Nat), B b b' → B ⟨p, b.body, b.fin⟩ ⟨p, b'.body, b'.fin⟩
  setFin : ∀ {b b' : Blob} (t : Termin), B b b' → plainT t = true → B ⟨b.par, b.body, t⟩ ⟨b'.par, b'.body, t⟩

/-- Two options related: both `none`, or values related. -/
def OptRel {α : Type} (B : α → α → Prop) : Option α → Option α → Prop
  | Option.none, Option.none => True
  | some a, some b => B a b
  | _, _ => False

variable {B : Blob → Blob → Prop} [BlobRel B]

/-- Two blocks related both end in the same `%hop`, or neither ends in a `%hop`. -/
theorem BlobRel.hopCases {b b' : Blob} (h : B b b') :
    (∃ t, b.fin = Termin.hop t ∧ b'.fin = Termin.hop t) ∨ ((∀ t, b.fin ≠ Termin.hop t) ∧ ∀ t, b'.fin ≠ Termin.hop t) := by
  by_cases hh : ∃ t, b.fin = Termin.hop t
  · obtain ⟨t, ht⟩ := hh
    exact Or.inl ⟨t, ht, (BlobRel.hop h t).1 ht⟩
  · exact Or.inr ⟨fun t ht => hh ⟨t, ht⟩, fun t ht => hh ⟨t, (BlobRel.hop h t).2 ht⟩⟩

/-- **Two states of `+comp` with related blocks**, every other field equal. -/
structure GenRel (B : Blob → Blob → Prop) (g g' : Gen Map) : Prop where
  re : g.re = g'.re
  bo : g.bo = g'.bo
  id : g.id = g'.id
  drop : g.drop = g'.drop
  tags : g.tags = g'.tags
  cond : g.cond = g'.cond
  blocks : ∀ k, OptRel B (HoonMap.get g.blocks k) (HoonMap.get g'.blocks k)

/-- The second state is the first with other blocks. -/
theorem GenRel.elim {g g' : Gen Map} (h : GenRel B g g') :
    ∃ bl' : Map Blob, g' = { g with blocks := bl' } ∧ ∀ k, OptRel B (HoonMap.get g.blocks k) (HoonMap.get bl' k) := by
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  rcases g' with ⟨re', bo', id', drop', blocks', tags', cond'⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6
  exact ⟨blocks', rfl, h7⟩

/-- A related block put at the same label. -/
theorem OptRel.put {bl bl' : Map Blob} (h : ∀ k, OptRel B (HoonMap.get bl k) (HoonMap.get bl' k)) (o : Nat)
    {b b' : Blob} (hb : B b b') (k : Nat) :
    OptRel B (HoonMap.get (HoonMap.put bl o b) k) (HoonMap.get (HoonMap.put bl' o b') k) := by
  simp only [HoonMap.get_put]
  split
  · exact hb
  · exact h k

/-- Two results of a step of a state monad over `Option`, related by a relation `R` of states:
both fail, or the same value at related states. -/
def StRes {σ α : Type} (R : σ → σ → Prop) : Option (α × σ) → Option (α × σ) → Prop
  | Option.none, Option.none => True
  | some (a, s1), some (a0, s1') => a = a0 ∧ R s1 s1'
  | _, _ => False

/-- **Two steps of a state monad over `Option` simulate each other over `R`**: from related
states both fail, or both return the same value at related states.  (`CMSim B` is it at `GenRel
B`; the soft model's `SSim`, `CompRingSoft.lean`, at the states with `soft.gen`.) -/
def StSim {σ α : Type} (R : σ → σ → Prop) (m m0 : StateT σ Option α) : Prop :=
  ∀ s s', R s s' → StRes R (m s) (m0 s')

/-- A fact of the value a step returns. -/
structure StPost {σ α : Type} (P : α → Prop) (m : StateT σ Option α) : Prop where
  post : ∀ s a s1, m s = some (a, s1) → P a

namespace StSim

variable {σ : Type} {R : σ → σ → Prop}

theorem pure' {α : Type} (a : α) : StSim R (pure a) (pure a) := fun _ _ h => ⟨rfl, h⟩

/-- `bind`, with a fact `P` of the value the first step returns. -/
theorem bindPost {α β : Type} {P : α → Prop} {m m0 : StateT σ Option α} {f f0 : α → StateT σ Option β}
    (hm : StSim R m m0) (hp : StPost P m) (hf : ∀ a, P a → StSim R (f a) (f0 a)) :
    StSim R (m >>= f) (m0 >>= f0) := by
  intro g g' hg
  have h := hm g g' hg
  have hp' := hp.post g
  show StRes R ((m g).bind fun p => f p.1 p.2) ((m0 g').bind fun p => f0 p.1 p.2)
  generalize m g = r at h hp' ⊢
  generalize m0 g' = r0 at h ⊢
  rcases r with _ | ⟨a, g1⟩ <;> rcases r0 with _ | ⟨a0, g1'⟩
  · trivial
  · exact h.elim
  · exact h.elim
  obtain ⟨rfl, h1⟩ := h
  exact hf a (hp' a g1 rfl) g1 g1' h1

theorem bind' {α β : Type} {m m0 : StateT σ Option α} {f f0 : α → StateT σ Option β} (hm : StSim R m m0)
    (hf : ∀ a, StSim R (f a) (f0 a)) : StSim R (m >>= f) (m0 >>= f0) :=
  bindPost (P := fun _ => True) hm ⟨fun _ _ _ _ => trivial⟩ fun a _ => hf a

/-- `get` and a step that may read the state: the states read are related. -/
theorem bindGet {β : Type} {f f0 : σ → StateT σ Option β} (hf : ∀ s s', R s s' → StSim R (f s) (f0 s')) :
    StSim R (get >>= f) (get >>= f0) := fun s s' hs => hf s s' hs s s' hs

theorem crash {α : Type} : StSim R (fun _ => Option.none : StateT σ Option α) (fun _ => Option.none) :=
  fun _ _ _ => trivial

end StSim

/-- Two results of steps of `+comp` related: both crash, or the same value at related states. -/
def ResRel {α : Type} (B : Blob → Blob → Prop) : Option (α × Gen Map) → Option (α × Gen Map) → Prop :=
  StRes (GenRel B)

/-- **Two steps of `+comp` simulate each other over `B`**: from related states both crash, or
both return the same value at related states. -/
def CMSim {α : Type} (B : Blob → Blob → Prop) (m m0 : CM Map α) : Prop := StSim (GenRel B) m m0

/-- A fact of the value a step of `+comp` returns. -/
abbrev CMPost {α : Type} (P : α → Prop) (m : CM Map α) : Prop := StPost P m

namespace CMSim

theorem pure' {α : Type} (a : α) : CMSim (Map := Map) B (pure a) (pure a) := StSim.pure' a

theorem bindPost {α β : Type} {P : α → Prop} {m m0 : CM Map α} {f f0 : α → CM Map β} (hm : CMSim B m m0)
    (hp : CMPost P m) (hf : ∀ a, P a → CMSim B (f a) (f0 a)) :
    CMSim B (m >>= f) (m0 >>= f0) := StSim.bindPost hm hp hf

theorem bind' {α β : Type} {m m0 : CM Map α} {f f0 : α → CM Map β} (hm : CMSim B m m0)
    (hf : ∀ a, CMSim B (f a) (f0 a)) : CMSim B (m >>= f) (m0 >>= f0) := StSim.bind' hm hf

theorem bindGet {β : Type} {f f0 : Gen Map → CM Map β} (hf : ∀ g g', GenRel B g g' → CMSim B (f g) (f0 g')) :
    CMSim B (get >>= f) (get >>= f0) := StSim.bindGet hf

theorem crash {α : Type} : CMSim (Map := Map) B (fun _ => Option.none : CM Map α) (fun _ => Option.none) :=
  StSim.crash

theorem crashM' {α : Type} : CMSim (Map := Map) B (crashM : CM Map α) crashM := fun _ _ _ => trivial

end CMSim

/-! ## The primitives -/

/-- Close a goal about a primitive that does not touch the blocks, after `GenRel.elim`. -/
macro "raw_sim " hb:ident : tactic => `(tactic| (
  try dsimp only
  repeat (first
    | exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, $hb⟩⟩
    | exact True.intro
    | split)))

theorem re_sim : CMSim (Map := Map) B re re := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold re; raw_sim hb

theorem oo_sim : CMSim (Map := Map) B oo oo := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold oo; raw_sim hb

theorem freshId_sim : CMSim (Map := Map) B freshId freshId := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold freshId; raw_sim hb

theorem idM_sim : CMSim (Map := Map) B idM idM := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold idM; raw_sim hb

theorem getCond_sim : CMSim (Map := Map) B getCond getCond := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold getCond; raw_sim hb

theorem setTag_sim (o : Nat) (region : List Nat) : CMSim (Map := Map) B (setTag o region) (setTag o region) :=
  fun g g' h => by
    obtain ⟨bl', rfl, hb⟩ := h.elim
    unfold setTag; raw_sim hb

theorem liftO_sim {α : Type} (x : Option α) : CMSim (Map := Map) B (liftO x) (liftO x) := fun g g' h => by
  unfold liftO
  cases x
  · exact True.intro
  · exact ⟨rfl, h⟩

theorem copyTag_sim (frm : Nat) (tos : List Nat) : CMSim (Map := Map) B (copyTag frm tos) (copyTag frm tos) :=
  fun g g' h => by
    obtain ⟨bl', rfl, hb⟩ := h.elim
    unfold copyTag
    cases HoonMap.get g.tags frm <;> raw_sim hb

theorem proxy_sim (r o : Nat) : CMSim (Map := Map) B (proxy r o) (proxy r o) := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold proxy
  dsimp only
  generalize HoonMap.get g.tags o = x
  cases x <;> raw_sim hb

theorem sectStep_sim (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    CMSim (Map := Map) B (sectStep rid yes made acc k) (sectStep rid yes made acc k) := fun g g' h => by
  obtain ⟨bl', rfl, hb⟩ := h.elim
  unfold sectStep; raw_sim hb

/-- `+emir` of related blocks. -/
theorem emir_rel (o : Nat) {b b' : Blob} (hb : B b b') : CMSim (Map := Map) B (emir o b) (emir o b') := fun g g' h => by
  show ResRel B (some ((), if g.drop then g else _)) (some ((), if g'.drop then g' else _))
  rw [h.drop]
  split
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, ⟨h.re, h.bo, h.id, rfl, h.tags, h.cond, OptRel.put h.blocks o hb⟩⟩

/-- `+emir` of a block of plain ops. -/
theorem emir_sim (o : Nat) (par : List Nat) (body : List Pole) (fin : Termin) (hb : PlainOps body) (hf : plainT fin = true) :
    CMSim (Map := Map) B (emir o ⟨par, body, fin⟩) (emir o ⟨par, body, fin⟩) :=
  emir_rel o (BlobRel.plain par body fin hb hf)

/-- `+emit` of related blocks. -/
theorem emit_rel {b b' : Blob} (hb : B b b') : CMSim (Map := Map) B (emit b) (emit b') :=
  CMSim.bind' oo_sim fun o => CMSim.bind' (emir_rel o hb) fun _ => CMSim.pure' _

/-- `+emit` of a block of plain ops. -/
theorem emit_sim (par : List Nat) (body : List Pole) (fin : Termin) (hb : PlainOps body) (hf : plainT fin = true) :
    CMSim (Map := Map) B (emit ⟨par, body, fin⟩) (emit ⟨par, body, fin⟩) :=
  emit_rel (BlobRel.plain par body fin hb hf)

/-- `+add-ops` of plain ops. -/
theorem addOps_sim (o : Nat) (ops : List Pole) (ho : PlainOps ops) : CMSim (Map := Map) B (addOps o ops) (addOps o ops) := by
  intro g g' h
  show ResRel B (if g.drop then _ else _) (if g'.drop then _ else _)
  rw [h.drop]
  split
  · exact ⟨rfl, h⟩
  · have hk := h.blocks o
    generalize HoonMap.get g.blocks o = b1 at hk ⊢
    generalize HoonMap.get g'.blocks o = b0 at hk ⊢
    rcases b1 with _ | b1 <;> rcases b0 with _ | b0
    · trivial
    · exact hk.elim
    · exact hk.elim
    have hb := BlobRel.body (B := B) ops [] hk ho PlainOps.nil
    simp only [List.append_nil] at hb
    exact ⟨rfl, ⟨h.re, h.bo, h.id, rfl, h.tags, h.cond, OptRel.put h.blocks o hb⟩⟩

/-- `+insert-hop`. -/
theorem insertHop_sim (a o1 o2 : Nat) : CMSim (Map := Map) B (insertHop a o1 o2) (insertHop a o1 o2) := by
  intro g g' h
  show ResRel B (if g.drop then _ else _) (if g'.drop then _ else _)
  rw [h.drop]
  split
  · exact ⟨rfl, h⟩
  · have hk := h.blocks a
    generalize HoonMap.get g.blocks a = b1 at hk ⊢
    generalize HoonMap.get g'.blocks a = b0 at hk ⊢
    rcases b1 with _ | b1 <;> rcases b0 with _ | b0
    · trivial
    · exact hk.elim
    · exact hk.elim
    have hp := BlobRel.par hk
    simp only [Option.bind_some]
    rcases BlobRel.hopCases hk with ⟨t, ht, ht'⟩ | ⟨hn, hn'⟩
    · simp only [ht, ht', ← hp]
      split
      · trivial
      · refine ⟨rfl, ⟨h.re, h.bo, h.id, rfl, h.tags, h.cond, ?_⟩⟩
        refine OptRel.put (OptRel.put h.blocks o2 ?_) a (BlobRel.plain _ _ _ PlainOps.nil rfl)
        have := BlobRel.setPar [] hk
        rw [ht, ht'] at this
        exact this
    · repeat (first | exact True.intro | exact absurd ‹_› (hn _) | exact absurd ‹_› (hn' _) | split)

/-- `~(jab by blocks)` with gates that keep the relation. -/
theorem jabBlock_sim (o : Nat) {f f0 : Blob → Option Blob} (hf : ∀ b b', B b b' → OptRel B (f b) (f0 b')) :
    CMSim (Map := Map) B (jabBlock o f) (jabBlock o f0) := by
  intro g g' h
  unfold jabBlock
  have hk := h.blocks o
  generalize HoonMap.get g.blocks o = b1 at hk ⊢
  generalize HoonMap.get g'.blocks o = b0 at hk ⊢
  rcases b1 with _ | b1 <;> rcases b0 with _ | b0
  · trivial
  · exact hk.elim
  · exact hk.elim
  have h2 := hf b1 b0 hk
  simp only [Option.bind_some]
  generalize f b1 = c1 at h2 ⊢
  generalize f0 b0 = c0 at h2 ⊢
  rcases c1 with _ | c1 <;> rcases c0 with _ | c0
  · trivial
  · exact h2.elim
  · exact h2.elim
  exact ⟨rfl, ⟨h.re, h.bo, h.id, h.drop, h.tags, h.cond, OptRel.put h.blocks o h2⟩⟩

/-- The `lens-hop` of `+sect` keeps the relation. -/
theorem lensHop_rel (args : List (Option Nat)) {b b' : Blob} (h : B b b') : OptRel B (lensHop args b) (lensHop args b') := by
  unfold lensHop
  rcases BlobRel.hopCases h with ⟨t, ht, ht'⟩ | ⟨hn, hn'⟩
  · simp only [ht, ht']
    exact BlobRel.setFin _ h rfl
  · repeat (first | exact True.intro | exact absurd ‹_› (hn _) | exact absurd ‹_› (hn' _) | split)

/-- A left fold of steps (`foldlM`). -/
theorem _root_.List.foldlM_sim {α β : Type} {f f0 : α → β → CM Map α} (hf : ∀ a b, CMSim B (f a b) (f0 a b)) :
    ∀ (l : List β) (a : α), CMSim B (l.foldlM f a) (l.foldlM f0 a)
  | [], a => by simp only [List.foldlM_nil]; exact CMSim.pure' _
  | b :: l, a => by
    simp only [List.foldlM_cons]
    exact CMSim.bind' (hf a b) fun a' => List.foldlM_sim hf l a'

/-- A left fold over steps. -/
theorem _root_.List.foldl_sim {α β : Type} {f f0 : CM Map α → β → CM Map α}
    (hf : ∀ acc acc0 b, CMSim B acc acc0 → CMSim B (f acc b) (f0 acc0 b)) :
    ∀ (l : List β) (a a0 : CM Map α), CMSim B a a0 → CMSim B (l.foldl f a) (l.foldl f0 a0)
  | [], _, _, h => h
  | b :: l, a, a0, h => List.foldl_sim hf l (f a b) (f0 a0 b) (hf a a0 b h)

/-! ## The tactic -/

theorem PlainOps.ite {c : Prop} [Decidable c] {a b : List Pole} (ha : PlainOps a) (hb : PlainOps b) :
    PlainOps (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem PlainOps.append {a b : List Pole} (ha : PlainOps a) (hb : PlainOps b) : PlainOps (a ++ b) := fun p hp => by
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

/-- A function whose op lists are plain (an instance lets `plain_side` use it). -/
class PlainFn {α : Type} (f : α → List Pole) : Prop where
  plain : ∀ a, PlainOps (f a)

/-- Close a goal `PlainOps ops` or `plainT fin = true`. -/
macro "plain_side" : tactic => `(tactic| first
  | (show plainT _ = true; rfl)
  | focus (show PlainOps _
           repeat (first
             | exact PlainOps.nil
             | assumption
             | refine PlainOps.cons rfl ?_
             | refine PlainOps.map _ (fun _ => rfl) _
             | refine PlainOps.append ?_ ?_
             | refine PlainOps.ite ?_ ?_
             | exact PlainFn.plain _)
           done))

open Lean Elab Meta Tactic in
/-- One step of `cmsim`, by the head of the first step of the goal `CMSim B m m0` (or any
relation that unfolds to `StSim R m m0`): `pure`, a
crash, a `bind` (after `get`: `CMSim.bindGet`, and the test of `drop` rewritten), an `if` or a
`match` (split), a constant `c` with a theorem `c_sim` (applied), anything else by a hypothesis.
A `∀` is introduced; a side goal goes to `plain_side`. -/
elab "cmsim_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if t.isForall then
    let (_, g) ← g.intro1
    replaceMainGoal [g]
    return
  -- a goal `X .. m m0` whose `X` unfolds to `StSim R` (`CMSim B`, `SSim B rg`) is a simulation
  let t ← (do
    if t.isAppOf ``StSim then return t
    match ← unfoldDefinition? t with
    | some t' => return t'.headBeta
    | Option.none => return t : MetaM Expr)
  unless t.isAppOf ``StSim do
    evalTactic (← `(tactic| first
      | plain_side
      | exact lensHop_rel _ (by assumption)
      | exact BlobRel.setPar _ (by assumption)
      | apply_assumption))
    return
  let args := t.getAppArgs
  -- the theorem of an arm `c` is `c_sim` over the states of `+comp` (`GenRel`), `c_ssim` over others
  let suf : String := if args[args.size - 3]!.isAppOf ``GenRel then "_sim" else "_ssim"
  let m := args[args.size - 2]!.headBeta.consumeMData
  if m.isLet then
    evalTactic (← `(tactic| dsimp only))
  else if m.isLambda then
    evalTactic (← `(tactic| first | exact StSim.crash | exact liftO_sim _))
  else if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| exact StSim.pure' _))
  else if m.isAppOf ``crashM then
    evalTactic (← `(tactic| exact CMSim.crashM'))
  else if m.isAppOf ``Bind.bind then
    let m1 := m.getAppArgs[4]!.consumeMData
    if m1.isAppOf ``MonadState.get || m1.isAppOf ``getThe then
      evalTactic (← `(tactic| (apply StSim.bindGet; intro _ _ hgd; simp only [hgd.drop]; clear hgd)))
    else
      let post := (m1.getAppFn.constName?.getD `none).appendAfter "_post"
      if (← getEnv).contains post then
        evalTactic (← `(tactic| refine StSim.bindPost ?_ (by apply $(mkIdent post) <;> plain_side) ?_))
      else
        evalTactic (← `(tactic| apply StSim.bind'))
  else if m.isAppOf ``ite || m.isAppOf ``dite then
    evalTactic (← `(tactic| split))
  else match m.getAppFn.constName? with
    | some c =>
      if (← isMatcher c) then
        -- a discriminant that is itself a `match` is rewritten on the other side by the equation
        evalTactic (← `(tactic| split <;> try (rename_i heq; simp only [heq])))
      else
        let thm := c.appendAfter suf
        let hc := mkIdent `hc
        if (← getEnv).contains thm then
          evalTactic (← `(tactic| first
            | apply $(mkIdent thm)
            | exact emit_rel (($hc _).1 _ _)
            | exact emit_rel (($hc _).2 _ _ _ _ _)
            | exact emir_rel _ (($hc _).2 _ _ _ _ _)))
        else
          evalTactic (← `(tactic| apply_assumption))
    | none => evalTactic (← `(tactic| apply_assumption))

/-- Prove `CMSim` of a step built from the arms. -/
macro "cmsim" : tactic => `(tactic| repeat cmsim_step)

open Lean Elab Meta Command in
/-- `cm_sim c by tac`: the theorem `c_sim : ∀ args {B} [BlobRel B], CMSim B (c args) (c args)`. -/
elab "cm_sim " id:ident " by " tac:tacticSeq : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let thmName := n.appendAfter "_sim"
  let (type, value) ← liftTermElabM do
    let lvls := ci.levelParams.map mkLevelParam
    forallTelescope ci.type fun xs _ => do
      let e := mkAppN (mkConst n lvls) xs
      -- a constant that does not use the map laws has no `[HoonMap Map]`: add one
      let mut hasInst := false
      let mut hasSet := false
      let mut mapV : Option Expr := none
      let mut setV : Option Expr := none
      for x in xs do
        let tx ← inferType x
        if tx.isAppOf ``HoonMap then hasInst := true
        if tx.isAppOf ``HoonSet then hasSet := true
        if tx.isArrow && mapV.isNone then mapV := some x
        if tx.isSort && setV.isNone then setV := some x
      let k (xs : Array Expr) : TermElabM (Expr × Expr) := do
        let blob := mkConst ``Blob
        withLocalDecl `B BinderInfo.implicit (← mkArrow blob (← mkArrow blob (mkSort Level.zero))) fun B => do
        withLocalDecl `hB BinderInfo.instImplicit (← mkAppM ``BlobRel #[B]) fun hB => do
          -- an argument that is a list of ops is assumed plain
          let mut hyps : Array (Name × (Array Expr → TermElabM Expr)) := #[]
          for x in xs do
            if (← inferType x) == mkApp (mkConst ``List [Level.zero]) (mkConst ``Pole) then
              hyps := hyps.push (`hops, fun _ => mkAppM ``PlainOps #[x])
          withLocalDeclsD hyps fun hs => do
            let t ← instantiateMVars (← mkAppM ``CMSim #[B, e, e])
            let mvar ← mkFreshExprSyntheticOpaqueMVar t
            let goals ← Tactic.run mvar.mvarId! (Tactic.evalTactic tac)
            unless goals.isEmpty do throwError "cm_sim {n}: unsolved goals\n{goalsToMessageData goals}"
            let value ← instantiateMVars mvar
            let fvars := xs ++ #[B, hB] ++ hs
            return (← mkForallFVars fvars t, ← mkLambdaFVars fvars value)
      let k1 (xs : Array Expr) : TermElabM (Expr × Expr) :=
        match hasSet, setV with
        | false, some sv => do
          withLocalDecl `instSet BinderInfo.instImplicit (← mkAppM ``HoonSet #[sv]) fun i => k (xs.push i)
        | _, _ => k xs
      match hasInst, mapV with
      | false, some mv => withLocalDecl `instMap BinderInfo.instImplicit (← mkAppM ``HoonMap #[mv]) fun i => k1 (xs.push i)
      | _, _ => k1 xs
  liftCoreM <| addDecl (Declaration.thmDecl { name := thmName, levelParams := ci.levelParams, type, value })

/-! ## The arms of the needs -/

cm_sim must by unfold must; cmsim

cm_sim splitNeed by unfold splitNeed; cmsim

theorem splitSure_sim (sur : Sure S) (o : Nat) : CMSim (Map := Map) B (splitSure sur o) (splitSure sur o) := fun g g' h => by
  unfold splitSure
  cases splitLok sur.lok with
  | none => exact True.intro
  | some p =>
    rcases p with ⟨lh, lt⟩
    have h2 := splitNeed_sim (B := B) sur.ned o g g' h
    simp only [Option.bind_some]
    generalize splitNeed sur.ned o g = r at h2 ⊢
    generalize splitNeed sur.ned o g' = r0 at h2 ⊢
    rcases r with _ | ⟨⟨a, b⟩, g1⟩ <;> rcases r0 with _ | ⟨⟨a0, b0⟩, g1'⟩
    · exact True.intro
    · exact h2.elim
    · exact h2.elim
    obtain ⟨e, hg⟩ := h2
    cases e
    exact ⟨rfl, hg⟩

cm_sim intoLoop by
  fun_induction intoLoop (Map := Map) o axe ned tack ops <;> cmsim

cm_sim intoNeed by unfold intoNeed; cmsim

theorem intoSure_sim (axe : Nat) (sur : Sure S) (o : Nat) : CMSim (Map := Map) B (intoSure axe sur o) (intoSure axe sur o) :=
  fun g g' h => by
    unfold intoSure
    cases intoLok axe sur.lok with
    | none => exact True.intro
    | some p =>
      rcases p with ⟨ld, lr⟩
      have h2 := intoNeed_sim (B := B) axe sur.ned o g g' h
      simp only [Option.bind_some]
      generalize intoNeed axe sur.ned o g = r at h2 ⊢
      generalize intoNeed axe sur.ned o g' = r0 at h2 ⊢
      rcases r with _ | ⟨⟨a, b⟩, g1⟩ <;> rcases r0 with _ | ⟨⟨a0, b0⟩, g1'⟩
      · exact True.intro
      · exact h2.elim
      · exact h2.elim
      obtain ⟨e, hg⟩ := h2
      cases e
      exact ⟨rfl, hg⟩

theorem post_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : CMPost (Map := Map) P (pure a) := by
  constructor
  intro g x g1 e
  cases e
  exact h

theorem post_bind {α β : Type} {P : β → Prop} (Q : α → Prop) {m : CM Map α} {f : α → CM Map β}
    (hm : CMPost Q m) (hf : ∀ a, Q a → CMPost P (f a)) : CMPost P (m >>= f) := by
  constructor
  intro g x g2 e
  rw [bind_apply] at e
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  exact (hf a (hm.post g a g1 h1)).post g1 x g2 h2

theorem post_triv {α : Type} (m : CM Map α) : CMPost (fun _ => True) m := ⟨fun _ _ _ _ => trivial⟩

/-- The two recursive calls of `+copy-need-make-ops`, for `copyNeed_post`. -/
macro "post_rec" : tactic => `(tactic| (
  refine post_bind (fun y => PlainOps y.2) (by apply_assumption; plain_side) fun y hy => ?_
  rcases y with ⟨a, ops1⟩
  refine post_bind (fun y => PlainOps y.2) (by apply_assumption; exact hy) fun z hz => ?_
  rcases z with ⟨b, ops2⟩
  exact post_pure hz))

/-- **The ops of `+copy-need-make-ops` are plain** (moves in front of the ops given). -/
theorem copyNeed_post (l r : Need) (ops : List Pole) (ho : PlainOps ops) :
    CMPost (Map := Map) (fun x => PlainOps x.2) (copyNeed l r ops) := by
  fun_induction copyNeed (Map := Map) l r ops
  all_goals first
    | exact post_pure (by plain_side)
    | exact post_bind (fun _ => True) (post_triv _) fun _ _ => post_pure (by plain_side)
    | post_rec
    | (refine post_bind (fun _ => True) (post_triv _) fun x _ => ?_; post_rec)

cm_sim copyNeed by
  rename_i l r ops
  fun_induction copyNeed (Map := Map) l r ops <;> cmsim

cm_sim lookPath by
  fun_induction lookPath (Map := Map) ned axe <;> cmsim
cm_sim sureRequireLook by unfold sureRequireLook; cmsim
cm_sim crashNeed by unfold crashNeed; cmsim
cm_sim medeLoop by
  rename_i som ned
  fun_induction medeLoop (Map := Map) o som ned <;> cmsim
cm_sim forl by unfold forl; cmsim
cm_sim doneBlocks by unfold doneBlocks; cmsim
cm_sim pastL by unfold pastL; cmsim
cm_sim bombL by unfold bombL; cmsim
cm_sim simpleNextL by unfold simpleNextL; cmsim

/-! ## `+kern-need` -/

theorem kernBoth_post (r d : Nat) {kh kt : Nat → List Pole → CM Map (List Pole)}
    (ph : ∀ x ops, PlainOps ops → CMPost PlainOps (kh x ops)) (pt : ∀ x ops, PlainOps ops → CMPost PlainOps (kt x ops))
    (ops : List Pole) (ho : PlainOps ops) : CMPost PlainOps (kernBoth r d kh kt ops) := by
  unfold kernBoth
  refine post_bind (fun _ => True) (post_triv _) fun rt _ => post_bind PlainOps (pt rt ops ho) fun ops1 h1 => ?_
  refine post_bind (fun _ => True) (post_triv _) fun rh _ => post_bind PlainOps (ph rh _ (by plain_side)) fun ops2 h2 => ?_
  dsimp only
  split
  · exact ⟨fun g a g1 e => by cases e⟩
  · exact post_pure (by plain_side)

theorem kernBoth_sim (r d : Nat) {kh kt kh0 kt0 : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x ops, PlainOps ops → CMSim B (kh x ops) (kh0 x ops)) (ht : ∀ x ops, PlainOps ops → CMSim B (kt x ops) (kt0 x ops))
    (ph : ∀ x ops, PlainOps ops → CMPost PlainOps (kh x ops)) (pt : ∀ x ops, PlainOps ops → CMPost PlainOps (kt x ops))
    (ops : List Pole) (ho : PlainOps ops) : CMSim B (kernBoth r d kh kt ops) (kernBoth r d kh0 kt0 ops) := by
  unfold kernBoth
  refine CMSim.bind' re_sim fun rt => CMSim.bindPost (ht rt ops ho) (pt rt ops ho) fun ops1 h1 => ?_
  refine CMSim.bind' re_sim fun rh => CMSim.bindPost (hh rh _ (by plain_side)) (ph rh _ (by plain_side)) fun ops2 h2 => ?_
  dsimp only
  split
  · exact CMSim.crashM'
  · exact CMSim.pure' _

theorem kernLoop_post : ∀ (r : Nat) (ned : Need) (ops : List Pole), PlainOps ops →
    CMPost (Map := Map) PlainOps (kernLoop r ned ops)
  | _, Need.none, ops, ho => by rw [kernLoop]; exact post_pure ho
  | r, Need.this d, ops, ho => by
    rw [kernLoop]
    split
    · exact ⟨fun g a g1 e => by cases e⟩
    · exact post_pure (by plain_side)
  | r, Need.pair p q, ops, ho => by
    rw [kernLoop]
    exact post_bind (fun _ => True) (post_triv _) fun rn _ =>
      kernBoth_post r rn (fun x a ha => kernLoop_post x p a ha) (fun x a ha => kernLoop_post x q a ha) ops ho
  | r, Need.both d h t, ops, ho => by
    rw [kernLoop]
    exact kernBoth_post r d (fun x a ha => kernLoop_post x h a ha) (fun x a ha => kernLoop_post x t a ha) ops ho

theorem kernLoop_sim : ∀ (r : Nat) (ned : Need) (ops : List Pole), PlainOps ops →
    CMSim (Map := Map) B (kernLoop r ned ops) (kernLoop r ned ops)
  | _, Need.none, ops, ho => by rw [kernLoop]; exact CMSim.pure' _
  | r, Need.this d, ops, ho => by
    rw [kernLoop]
    split
    · exact CMSim.crashM'
    · exact CMSim.pure' _
  | r, Need.pair p q, ops, ho => by
    rw [kernLoop]
    exact CMSim.bind' re_sim fun rn =>
      kernBoth_sim r rn (fun x a ha => kernLoop_sim x p a ha) (fun x a ha => kernLoop_sim x q a ha)
        (fun x a ha => kernLoop_post x p a ha) (fun x a ha => kernLoop_post x q a ha) ops ho
  | r, Need.both d h t, ops, ho => by
    rw [kernLoop]
    exact kernBoth_sim r d (fun x a ha => kernLoop_sim x h a ha) (fun x a ha => kernLoop_sim x t a ha)
      (fun x a ha => kernLoop_post x h a ha) (fun x a ha => kernLoop_post x t a ha) ops ho

theorem kernNeed_post (r : Nat) (ned : Need) : CMPost (Map := Map) PlainOps (kernNeed r ned) :=
  kernLoop_post r ned [] PlainOps.nil

cm_sim kernNeed by unfold kernNeed; cmsim

/-! ## The walks over a lazy need -/

mutual
theorem Lazy.walkLazy_sim {f f0 : Nat → Sure S → CM Map Unit} (hf : ∀ o s, CMSim B (f o s) (f0 o s)) :
    ∀ (o : Nat) (l : Lazy S), CMSim B (walkLazy f o l) (walkLazy f0 o l)
  | o, mk s fk bd => by
    have h1 := Lazy.walkForks_sim hf fk
    have h2 := Lazy.walkBonds_sim hf bd
    simp only [walkLazy]; cmsim
theorem Lazy.walkForks_sim {f f0 : Nat → Sure S → CM Map Unit} (hf : ∀ o s, CMSim B (f o s) (f0 o s)) :
    ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), CMSim B (walkForks f l) (walkForks f0 l)
  | [] => by simp only [walkForks]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := Lazy.walkLazy_sim hf oy y
    have h2 := Lazy.walkLazy_sim hf on n
    have h3 := Lazy.walkForks_sim hf rest
    simp only [walkForks]; cmsim
theorem Lazy.walkBonds_sim {f f0 : Nat → Sure S → CM Map Unit} (hf : ∀ o s, CMSim B (f o s) (f0 o s)) :
    ∀ (l : List (Nat × Lazy S)), CMSim B (walkBonds f l) (walkBonds f0 l)
  | [] => by simp only [walkBonds]; cmsim
  | (o, l) :: rest => by
    have h1 := Lazy.walkLazy_sim hf o l
    have h2 := Lazy.walkBonds_sim hf rest
    simp only [walkBonds]; cmsim
end

mutual
theorem Lazy.splitLoop_sim : ∀ (l : Lazy S) (o : Nat), CMSim (Map := Map) B (splitLoop l o) (splitLoop l o)
  | mk s f b, o => by
    have h1 := Lazy.splitForks_sim f
    have h2 := Lazy.splitBonds_sim b
    simp only [splitLoop]; cmsim
theorem Lazy.splitForks_sim : ∀ (l : List (ForkE S)), CMSim (Map := Map) B (splitForks l) (splitForks l)
  | [] => by simp only [splitForks]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := Lazy.splitLoop_sim y oy
    have h2 := Lazy.splitLoop_sim n on
    have h3 := Lazy.splitForks_sim rest
    simp only [splitForks]; cmsim
theorem Lazy.splitBonds_sim : ∀ (l : List (Nat × Lazy S)), CMSim (Map := Map) B (splitBonds l) (splitBonds l)
  | [] => by simp only [splitBonds]; cmsim
  | (o, l) :: rest => by
    have h1 := Lazy.splitLoop_sim l o
    have h2 := Lazy.splitBonds_sim rest
    simp only [splitBonds]; cmsim
end

mutual
theorem Lazy.intoLoopL_sim (axe : Nat) : ∀ (l : Lazy S) (o : Nat), CMSim (Map := Map) B (intoLoopL axe l o) (intoLoopL axe l o)
  | mk s f b, o => by
    have h1 := Lazy.intoForks_sim axe f
    have h2 := Lazy.intoBonds_sim axe b
    simp only [intoLoopL]; cmsim
theorem Lazy.intoForks_sim (axe : Nat) : ∀ (l : List (ForkE S)), CMSim (Map := Map) B (intoForks axe l) (intoForks axe l)
  | [] => by simp only [intoForks]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := Lazy.intoLoopL_sim axe y oy
    have h2 := Lazy.intoLoopL_sim axe n on
    have h3 := Lazy.intoForks_sim axe rest
    simp only [intoForks]; cmsim
theorem Lazy.intoBonds_sim (axe : Nat) : ∀ (l : List (Nat × Lazy S)), CMSim (Map := Map) B (intoBonds axe l) (intoBonds axe l)
  | [] => by simp only [intoBonds]; cmsim
  | (o, l) :: rest => by
    have h1 := Lazy.intoLoopL_sim axe l o
    have h2 := Lazy.intoBonds_sim axe rest
    simp only [intoBonds]; cmsim
end

mutual
theorem Lazy.copyLazyL_sim (o : Nat) : ∀ (a b : Lazy S), CMSim (Map := Map) B (copyLazyL o a b) (copyLazyL o a b)
  | mk s1 f1 b1, second => by
    have h1 := fun idx => Lazy.mergeForks_sim idx f1
    have h2 := fun idx => Lazy.mergeBonds_sim idx b1
    simp only [copyLazyL]; cmsim
theorem Lazy.mergeForks_sim (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)), CMSim (Map := Map) B (mergeForks idx l) (mergeForks idx l)
  | [] => by simp only [mergeForks]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := fun m => Lazy.copyLazyL_sim oy y m
    have h2 := fun m => Lazy.copyLazyL_sim on n m
    have h3 := Lazy.mergeForks_sim idx rest
    simp only [mergeForks]; cmsim
theorem Lazy.mergeBonds_sim (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)), CMSim (Map := Map) B (mergeBonds idx l) (mergeBonds idx l)
  | [] => by simp only [mergeBonds]; cmsim
  | (ob, l) :: rest => by
    have h1 := fun m => Lazy.copyLazyL_sim ob l m
    have h2 := Lazy.mergeBonds_sim idx rest
    simp only [mergeBonds]; cmsim
end

/-! ## The arms of the lazy run -/

cm_sim splitL by unfold splitL; cmsim
cm_sim intoL by unfold intoL; cmsim
cm_sim copyL by unfold copyL; cmsim
cm_sim copyAll by
  rename_i l
  induction l generalizing nex with
  | nil => simp only [copyAll]; cmsim
  | cons b rest ih => simp only [copyAll]; cmsim
cm_sim medeL by unfold medeL; cmsim
cm_sim collapseGate by unfold collapseGate; cmsim
cm_sim collapseLazyAtomL by unfold collapseLazyAtomL; cmsim
cm_sim kern by unfold kern; cmsim
cm_sim kerf by unfold kerf; cmsim
cm_sim lazyShut by unfold lazyShut; cmsim

/-! ## The arms of `%6` under `%next` -/

cm_sim forkNeedGo by
  rename_i ned
  fun_induction forkNeedGo (Map := Map) ned <;> cmsim
cm_sim forkNeed by unfold forkNeed; cmsim
cm_sim forkSure by unfold forkSure; cmsim

mutual
theorem forkLoop_sim (rc : Nat) : ∀ (l : Lazy S) (o o0 o1 : Nat), CMSim (Map := Map) B (forkLoop rc l o o0 o1) (forkLoop rc l o o0 o1)
  | mk sur fk bd, o, o0, o1 => by
    have h1 := forkForks_sim rc fk
    have h2 := forkBonds_sim rc bd
    simp only [forkLoop]; cmsim
theorem forkForks_sim (rc : Nat) : ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), CMSim (Map := Map) B (forkForks rc l) (forkForks rc l)
  | [] => by simp only [forkForks]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := fun a b c => forkLoop_sim rc y a b c
    have h2 := fun a b c => forkLoop_sim rc n a b c
    have h3 := forkForks_sim rc rest
    simp only [forkForks]; cmsim
theorem forkBonds_sim (rc : Nat) : ∀ (l : List (Nat × Lazy S)), CMSim (Map := Map) B (forkBonds rc l) (forkBonds rc l)
  | [] => by simp only [forkBonds]; cmsim
  | (ob, lb) :: rest => by
    have h1 := fun a b c => forkLoop_sim rc lb a b c
    have h2 := forkBonds_sim rc rest
    simp only [forkBonds]; cmsim
end

cm_sim forkL by unfold forkL; cmsim

section Keys
variable [HoonMapKeys Map]

/-- The threading of `+sect`: it reads the two ends' `%hop`s and the join's parameters. -/
theorem sectThread_sim (rid o0end o1end : Nat) (condBefore condBetween : Map (Nat × List Nat)) :
    CMSim (Map := Map) B (sectThread rid o0end o1end condBefore condBetween)
      (sectThread rid o0end o1end condBefore condBetween) := by
  intro g g' h
  unfold sectThread
  dsimp only
  rw [← h.cond]
  generalize difM g.cond condBetween = made0
  generalize difM condBetween condBefore = made1
  have hk0 := h.blocks o0end
  generalize HoonMap.get g.blocks o0end = x0 at hk0 ⊢
  generalize HoonMap.get g'.blocks o0end = y0 at hk0 ⊢
  rcases x0 with _ | b0 <;> rcases y0 with _ | b0'
  · exact True.intro
  · exact hk0.elim
  · exact hk0.elim
  simp only [Option.bind_some]
  have hk1 := h.blocks o1end
  generalize HoonMap.get g.blocks o1end = x1 at hk1 ⊢
  generalize HoonMap.get g'.blocks o1end = y1 at hk1 ⊢
  rcases x1 with _ | b1 <;> rcases y1 with _ | b1'
  · exact True.intro
  · exact hk1.elim
  · exact hk1.elim
  simp only [Option.bind_some]
  rcases BlobRel.hopCases hk0 with ⟨t0, e0, e0'⟩ | ⟨n0, n0'⟩
  · rcases BlobRel.hopCases hk1 with ⟨t1, e1, e1'⟩ | ⟨n1, n1'⟩
    · simp only [e0, e0', e1, e1']
      split
      · exact True.intro
      · have hkt := h.blocks t0.there
        generalize HoonMap.get g.blocks t0.there = xt at hkt ⊢
        generalize HoonMap.get g'.blocks t0.there = yt at hkt ⊢
        rcases xt with _ | bt <;> rcases yt with _ | bt'
        · exact True.intro
        · exact hkt.elim
        · exact hkt.elim
        simp only [Option.bind_some, ← BlobRel.par hkt]
        refine (?_ : CMSim B _ _) g g' h
        cmsim
    · repeat (first | exact True.intro | exact absurd ‹_› (n1 _) | exact absurd ‹_› (n1' _) | split)
  · repeat (first | exact True.intro | exact absurd ‹_› (n0 _) | exact absurd ‹_› (n0' _) | split)

cm_sim sect by unfold sect; cmsim

theorem sixNextForkC_sim (cod : Bell → Option Bool) {rp rq rr rp0 rq0 rr0 : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ g r, CMSim B (rp g r) (rp0 g r)) (hq : ∀ g r, CMSim B (rq g r) (rq0 g r))
    (hr : ∀ g r, CMSim B (rr g r) (rr0 g r)) (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    CMSim B (sixNextForkC cod rp rq rr p laz th region) (sixNextForkC cod rp0 rq0 rr0 p laz th region) := by
  unfold sixNextForkC; cmsim

theorem sixNextSimpleC_sim (cod : Bell → Option Bool) {rp rq rr rp0 rq0 rr0 : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ g r, CMSim B (rp g r) (rp0 g r)) (hq : ∀ g r, CMSim B (rq g r) (rq0 g r))
    (hr : ∀ g r, CMSim B (rr g r) (rr0 g r)) (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    CMSim B (sixNextSimpleC cod rp rq rr p laz th region) (sixNextSimpleC cod rp0 rq0 rr0 p laz th region) := by
  unfold sixNextSimpleC; cmsim

theorem sixNextLC_sim (cod : Bell → Option Bool) {rp rq rr rp0 rq0 rr0 : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ g r, CMSim B (rp g r) (rp0 g r)) (hq : ∀ g r, CMSim B (rq g r) (rq0 g r))
    (hr : ∀ g r, CMSim B (rr g r) (rr0 g r)) (p q r : Nomm) (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    CMSim B (sixNextLC cod rp rq rr p q r fuel laz th region) (sixNextLC cod rp0 rq0 rr0 p q r fuel laz th region) := by
  induction fuel generalizing laz th region with
  | zero => simp only [sixNextLC]; cmsim
  | succ fuel ih => simp only [sixNextLC]; cmsim

end Keys

/-! ## The call -/

cm_sim needOrdAllocRegs by
  rename_i nb
  fun_induction needOrdAllocRegs (Map := Map) nb <;> cmsim
cm_sim monoTryLoop by
  rename_i ned a b
  fun_induction monoTryLoop (Map := Map) fail ned a b <;> cmsim
cm_sim monoTryCall by unfold monoTryCall; cmsim

/-- **The call blocks of a callee with the ring `rin` and with none are related**: the tail call
ends and the blocks of one call op. -/
def CallRel (B : Blob → Blob → Prop) (b : Bell) (rin : Option Noun) : Prop :=
  (∀ (pes : Option Nat) (subV : List Nat),
    B ⟨[], [], jumpOpR b rin pes subV⟩ ⟨[], [], jumpOpR b Option.none pes subV⟩) ∧
  ∀ (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) (j : Jmp),
    B ⟨[], [callOpR b rin key pes subV pro], Termin.hop j⟩ ⟨[], [callOpR b Option.none key pes subV pro], Termin.hop j⟩

theorem monoBlocksR_sim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) (b : Bell) (key : Option Noun) (subNed : Need)
    (goal : CGoalL S) :
    CMSim (Map := Map) B (monoBlocksR b (env.ring b) key subNed goal) (monoBlocksR b Option.none key subNed goal) := by
  unfold monoBlocksR; cmsim

theorem callDMR_sim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) {rp rq rp0 rq0 : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ g r, CMSim B (rp g r) (rp0 g r)) (hq : ∀ g r, CMSim B (rq g r) (rq0 g r)) (p q : Nomm) (b : Bell)
    (key : Option Noun) (goal : CGoalL S) (region : List Nat) :
    CMSim B (callDMR env rp rq p q b key goal region) (callDMR env.noRing rp0 rq0 p q b key goal region) := by
  unfold callDMR CallEnv.noRing
  dsimp only
  cmsim

theorem callLR_sim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) {rp rq rp0 rq0 : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ g r, CMSim B (rp g r) (rp0 g r)) (hq : ∀ g r, CMSim B (rq g r) (rq0 g r)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CMSim B (callLR env rp rq p q info sup goal region) (callLR env.noRing rp0 rq0 p q info sup goal region) := by
  unfold callLR CallEnv.noRing
  dsimp only
  cmsim

theorem callLMR_sim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) (mono : Bool)
    {rp rq rp0 rq0 : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ g r, CMSim B (rp g r) (rp0 g r)) (hq : ∀ g r, CMSim B (rq g r) (rq0 g r)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CMSim B (callLMR env mono rp rq p q info sup goal region) (callLMR env.noRing mono rp0 rq0 p q info sup goal region) := by
  unfold callLMR; cmsim

/-- **The run through rings simulates the run with no ring over `B`**, when `B` relates the
call blocks of every callee (`CallRel`): one induction over the nomm, every case by `cmsim`. -/
theorem runLCMR_sim [HoonMapKeys Map] (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) (mono : Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat),
      CMSim (Map := Map) B (runLCMR env mono sup nm goal region) (runLCMR env.noRing mono sup nm goal region) := by
  intro nm
  induction nm <;> intro sup goal region <;> simp only [runLCMR, runLCG, runLCX, noRing_cod] <;> cmsim

/-! ## `+coerce-lazy` -/

cm_sim sureNone by unfold sureNone; cmsim
cm_sim sureLoop by
  rename_i up ned tgt
  fun_induction sureLoop (Map := Map) o up ned tgt <;> cmsim
cm_sim coerceLazy by unfold coerceLazy; cmsim

mutual
theorem coerceLazyL_sim (ned : Need) (less : Cape) : ∀ (o : Nat) (l : Lazy S),
    CMSim (Map := Map) B (coerceLazyL ned less o l) (coerceLazyL ned less o l)
  | o, mk s f b => by
    have h1 := coerceBonds_sim ned less b
    have h2 := coerceForks_sim ned less f
    simp only [coerceLazyL]; cmsim
theorem coerceBonds_sim (ned : Need) (less : Cape) : ∀ (l : List (Nat × Lazy S)),
    CMSim (Map := Map) B (coerceBonds ned less l) (coerceBonds ned less l)
  | [] => by simp only [coerceBonds]; cmsim
  | (o, l) :: rest => by
    have h1 := coerceLazyL_sim ned less o l
    have h2 := coerceBonds_sim ned less rest
    simp only [coerceBonds]; cmsim
theorem coerceForks_sim (ned : Need) (less : Cape) : ∀ (l : List (ForkE S)),
    CMSim (Map := Map) B (coerceForks ned less l) (coerceForks ned less l)
  | [] => by simp only [coerceForks]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := coerceLazyL_sim ned less oy y
    have h2 := coerceLazyL_sim ned less on n
    have h3 := coerceForks_sim ned less rest
    simp only [coerceForks]; cmsim
end

/-! ## The relation of the rings -/

/-- A block whose rings are those of `rg` (a plain call: none). -/
def BlobOk (rg : Bell → Option Ring) (b : Blob) : Prop := (∀ p ∈ b.body, OpRing rg p) ∧ FinRing rg b.fin

/-- **Two blocks equal up to rings, the first with the rings of `rg`, the second of `rg'`.** -/
def BRing (rg rg' : Bell → Option Ring) (b b' : Blob) : Prop := eraseB b = eraseB b' ∧ BlobOk rg b ∧ BlobOk rg' b'

theorem eraseT_hop {x : Termin} {t : Jmp} : eraseT x = Termin.hop t ↔ x = Termin.hop t := by
  cases x <;> simp [eraseT]

theorem opRing_of_plain (rg : Bell → Option Ring) {p : Pole} (h : plainP p = true) : OpRing rg p := by
  cases p <;> first | trivial | cases h

theorem finRing_of_plain (rg : Bell → Option Ring) {t : Termin} (h : plainT t = true) : FinRing rg t := by
  cases t <;> first | trivial | cases h

theorem eraseP_of_plain {p : Pole} (h : plainP p = true) : eraseP p = p := by
  cases p <;> first | rfl | cases h

instance (rg rg' : Bell → Option Ring) : BlobRel (BRing rg rg') where
  par {b b'} h := by
    have e : (eraseB b).par = (eraseB b').par := congrArg Blob.par h.1
    exact e
  hop {b b'} h t := by
    have e : eraseT b.fin = eraseT b'.fin := congrArg Blob.fin h.1
    rw [← eraseT_hop, e, eraseT_hop]
  plain par body fin hb hf :=
    ⟨rfl, ⟨fun p hp => opRing_of_plain rg (hb p hp), finRing_of_plain rg hf⟩,
      ⟨fun p hp => opRing_of_plain rg' (hb p hp), finRing_of_plain rg' hf⟩⟩
  body ops ops' h ho ho' := by
    obtain ⟨e, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
    simp only [eraseB, Blob.mk.injEq] at e
    refine ⟨by simp only [eraseB, List.map_append, e.1, e.2.1, e.2.2], ⟨fun p hp => ?_, h2⟩, ⟨fun p hp => ?_, h4⟩⟩
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact opRing_of_plain rg (ho p hp)
        · exact h1 p hp
      · exact opRing_of_plain rg (ho' p hp)
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact opRing_of_plain rg' (ho p hp)
        · exact h3 p hp
      · exact opRing_of_plain rg' (ho' p hp)
  setPar p h := by
    obtain ⟨e, h1, h2⟩ := h
    simp only [eraseB, Blob.mk.injEq] at e
    exact ⟨by simp only [eraseB, e.2.1, e.2.2], h1, h2⟩
  setFin t h ht := by
    obtain ⟨e, h1, h2⟩ := h
    simp only [eraseB, Blob.mk.injEq] at e
    exact ⟨by simp only [eraseB, e.1, e.2.1], ⟨h1.1, finRing_of_plain rg ht⟩, ⟨h2.1, finRing_of_plain rg' ht⟩⟩

/-- The rings an environment gives the callees. -/
def CallEnv.rings (env : CallEnv) : Bell → Option Ring := fun b => (env.ring b).map ringOfNoun

theorem opRing_callOpR {rg : Bell → Option Ring} {b : Bell} {rin : Option Noun} (h : rg b = rin.map ringOfNoun)
    (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) : OpRing rg (callOpR b rin key pes subV pro) := by
  rcases key with _ | (a | ⟨x, y⟩) <;> rcases rin with _ | u <;> rcases pes with _ | s <;>
    first | trivial | exact h

theorem finRing_jumpOpR {rg : Bell → Option Ring} {b : Bell} {rin : Option Noun} (h : rg b = rin.map ringOfNoun)
    (pes : Option Nat) (subV : List Nat) : FinRing rg (jumpOpR b rin pes subV) := by
  rcases rin with _ | u <;> rcases pes with _ | s <;> exact h

/-- **The call blocks of an environment and of the one with no ring are related by the rings.** -/
theorem callRel_rings (env : CallEnv) (b : Bell) : CallRel (BRing env.rings fun _ => Option.none) b (env.ring b) := by
  have hr : env.rings b = (env.ring b).map ringOfNoun := rfl
  have h0 : (fun _ : Bell => (Option.none : Option Ring)) b = (Option.none : Option Noun).map ringOfNoun := rfl
  constructor
  · intro pes subV
    refine ⟨?_, ⟨(fun p hp => nomatch hp), finRing_jumpOpR (rg := env.rings) hr pes subV⟩,
      ⟨(fun p hp => nomatch hp), finRing_jumpOpR (rg := fun _ => Option.none) (b := b) h0 pes subV⟩⟩
    simp only [eraseB, eraseT_jumpOpR, List.map_nil]
  · intro key pes subV pro j
    refine ⟨?_, ⟨fun p hp => ?_, trivial⟩, ⟨fun p hp => ?_, trivial⟩⟩
    · simp only [eraseB, eraseP_callOpR, List.map_cons, List.map_nil, eraseT]
    · rw [List.mem_singleton.mp hp]
      exact opRing_callOpR (rg := env.rings) hr key pes subV pro
    · rw [List.mem_singleton.mp hp]
      exact opRing_callOpR (rg := fun _ => Option.none) (b := b) h0 key pes subV pro

section Keys
variable [HoonMapKeys Map]

/-- **The run through rings and the run with no ring**: from states related by the rings they
both crash, or return the same value at states whose blocks are equal up to rings, the first
with the rings of `env`, the second with none. -/
theorem runLCMR_rings (env : CallEnv) (mono : Bool) (nm : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    CMSim (Map := Map) (BRing env.rings fun _ => Option.none) (runLCMR env mono sup nm goal region)
      (runLCM env.noRing mono sup nm goal region) := by
  rw [← runLCMR_eq env.noRing mono nm (ringFreeN_of_none (fun _ => rfl) nm)]
  exact runLCMR_sim env (callRel_rings env) mono nm sup goal region

/-- The start state is related to itself. -/
theorem genRel_gen0 : GenRel (Map := Map) B gen0 gen0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k => by
    show OptRel B (HoonMap.get (HoonMap.empty : Map Blob) k) (HoonMap.get (HoonMap.empty : Map Blob) k)
    rw [HoonMap.get_empty]; exact True.intro⟩

/-- Blocks related by the rings have the same erasures. -/
theorem OptRel.erase {rg rg' : Bell → Option Ring} {x y : Option Blob} (h : OptRel (BRing rg rg') x y) :
    x.map eraseB = y.map eraseB := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · exact h.elim
  · exact h.elim
  · exact congrArg some h.1

/-- **`+to-straight` commutes with the erasure of the rings** (on block maps with the same
erasures at every label it gives straights related by `RingRel`).  Its folds visit the labels in
the order of `HoonMapKeys.keys`, which the class does not tie to the set of the labels: proved
where it does (`straightErase_of_keys`, `CompRingStraight.lean`; the treap:
`Compiler.treapMap_keys_congr`). -/
def StraightErase (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop :=
  ∀ (cond : Map (Nat × List Nat)) (bl bl' : Map Blob) (ned : Need) (o : Nat),
    (∀ k, (HoonMap.get bl k).map eraseB = (HoonMap.get bl' k).map eraseB) →
    RingRel (toStraightF cond bl ned o) (toStraightF cond bl' ned o)

/-- **The states `+to-straight` reads in the two mono compiles are related by the rings**: both
compiles crash, or return the same label and register at states whose blocks are equal up to
rings, those of the ring compile with the rings of `env`, those of the other with none. -/
theorem preStraightU (env : CallEnv) (nm : Nomm) :
    ResRel (Map := Map) (BRing env.rings fun _ => Option.none)
      ((runLCMR env true Option.none nm (CGoalL.done : CGoalL S) [] >>= kerf) gen0)
      ((runLCM env.noRing true Option.none nm (CGoalL.done : CGoalL S) [] >>= kerf) gen0) :=
  CMSim.bind' (runLCMR_rings env true nm Option.none CGoalL.done []) (fun nex => kerf_sim nex) gen0 gen0 genRel_gen0

/-- **`+compile-unary` on two runs that simulate over `B`** (`finishLUR`): what `+to-straight`
gives on block maps related by `B` (`Q`), the two compiles give. -/
theorem finishLUR_sim {Q : Option (Straight Map) → Option (Straight Map) → Prop} (hQ : Q Option.none Option.none)
    (hT : ∀ (cond : Map (Nat × List Nat)) (bl bl' : Map Blob) (ned : Need) (o : Nat),
      (∀ k, OptRel B (HoonMap.get bl k) (HoonMap.get bl' k)) → Q (toStraightF cond bl ned o) (toStraightF cond bl' ned o))
    {R R0 : Nomm → CGoalL S → List Nat → CM Map (NextL S)} (nm : Nomm)
    (hR : CMSim B (R nm CGoalL.done []) (R0 nm CGoalL.done [])) : Q (finishLUR R nm) (finishLUR R0 nm) := by
  have h : ResRel B ((R nm CGoalL.done [] >>= kerf) gen0) ((R0 nm CGoalL.done [] >>= kerf) gen0) :=
    CMSim.bind' hR (fun nex => kerf_sim nex) gen0 gen0 genRel_gen0
  unfold finishLUR
  rw [bind_apply, bind_apply] at h
  generalize R nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = r1 at h ⊢
  generalize R0 nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = r0 at h ⊢
  rcases r1 with _ | ⟨nex, g1⟩ <;> rcases r0 with _ | ⟨nex0, g0⟩ <;> simp only [Option.bind_some, Option.bind_none] at h ⊢
  · exact hQ
  · generalize kerf nex0 g0 = k0 at h ⊢
    rcases k0 with _ | ⟨⟨o0, sub0⟩, g2'⟩
    · exact hQ
    · exact h.elim
  · generalize kerf nex g1 = k1 at h ⊢
    rcases k1 with _ | ⟨⟨o, sub⟩, g2⟩
    · exact hQ
    · exact h.elim
  generalize kerf nex g1 = k1 at h ⊢
  generalize kerf nex0 g0 = k0 at h ⊢
  rcases k1 with _ | ⟨⟨o, sub⟩, g2⟩ <;> rcases k0 with _ | ⟨⟨o0, sub0⟩, g2'⟩
  · exact hQ
  · exact h.elim
  · exact h.elim
  obtain ⟨he, hg2⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  simp only [Option.bind_some]
  rw [hg2.cond]
  exact hT _ _ _ _ _ hg2.blocks

/-- The steps of the n-ary final pass before `+to-straight`. -/
def preF (R : CM Map (NextL S)) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun)) :
    CM Map (NextL S × Need) := do
  let nex ← R
  if nex.th.args ≠ [] then fun _ => Option.none else do
  let nf ← needOrdAllocRegs ord
  coerceLazyL nf less nex.th.there nex.laz
  addOps nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r)
  pure (nex, nf)

/-- The steps before `+to-straight` of two runs that simulate, simulate. -/
theorem preF_sim {R R0 : CM Map (NextL S)} (hR : CMSim B R R0) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : CMSim B (preF R ord less bake) (preF R0 ord less bake) := by
  unfold preF
  refine CMSim.bind' hR fun nex => ?_
  split
  · exact CMSim.crash
  · refine CMSim.bind' (needOrdAllocRegs_sim ord) fun nf => CMSim.bind' (coerceLazyL_sim nf less _ _) fun _ =>
      CMSim.bind' (addOps_sim _ _ (PlainOps.map _ (fun _ => rfl) _)) fun _ => CMSim.pure' _

/-- The run of the n-ary final pass through rings and the one with no ring. -/
theorem runLCR_rings (env : CallEnv) (nm : Nomm) :
    CMSim (Map := Map) (BRing env.rings fun _ => Option.none) (runLCR env Option.none nm (CGoalL.done : CGoalL S) [])
      (runLC env.noRing Option.none nm (CGoalL.done : CGoalL S) []) := by
  have h := runLCMR_rings (S := S) (Map := Map) env false nm Option.none CGoalL.done []
  rw [runLCM_false] at h
  exact h

/-- **The same for the n-ary final pass.** -/
theorem preStraightF (env : CallEnv) (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun)) :
    ResRel (Map := Map) (BRing env.rings fun _ => Option.none)
      (preF (runLCR env Option.none nm (CGoalL.done : CGoalL S) []) ord less bake gen0)
      (preF (runLC env.noRing Option.none nm (CGoalL.done : CGoalL S) []) ord less bake gen0) :=
  preF_sim (runLCR_rings env nm) ord less bake gen0 gen0 genRel_gen0

/-- The n-ary final pass is `preF`, then `+to-straight`. -/
theorem finishF_pre (R : CM Map (NextL S)) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun)) :
    ((R gen0).bind fun (nex, g1) =>
      if nex.th.args ≠ [] then Option.none else
      (needOrdAllocRegs ord g1).bind fun (nedFinal, g2) =>
        let bak := bake nedFinal
        (coerceLazyL nedFinal less nex.th.there nex.laz g2).bind fun (_, g3) =>
          (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3).bind fun (_, g4) =>
            toStraightF g4.cond g4.blocks bak.1 nex.th.there) =
      (preF R ord less bake gen0).bind fun (x, g4) => toStraightF g4.cond g4.blocks (bake x.2).1 x.1.th.there := by
  unfold preF
  rw [bind_apply]
  cases R gen0 with
  | none => rfl
  | some p =>
    rcases p with ⟨nex, g1⟩
    simp only [Option.bind_some]
    by_cases ha : nex.th.args ≠ []
    · simp only [if_pos ha]; rfl
    · simp only [if_neg ha, bind_apply]
      cases needOrdAllocRegs ord g1 with
      | none => rfl
      | some q =>
        rcases q with ⟨nf, g2⟩
        simp only [Option.bind_some]
        cases coerceLazyL nf less nex.th.there nex.laz g2 with
        | none => rfl
        | some u =>
          rcases u with ⟨_, g3⟩
          simp only [Option.bind_some]
          cases addOps nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r) g3 with
          | none => rfl
          | some w => rfl

/-- **The n-ary final pass on two runs that simulate over `B`** (in the form of `finishF_pre`):
what `+to-straight` gives on block maps related by `B` (`Q`), the two passes give. -/
theorem finishF_sim {Q : Option (Straight Map) → Option (Straight Map) → Prop} (hQ : Q Option.none Option.none)
    (hT : ∀ (cond : Map (Nat × List Nat)) (bl bl' : Map Blob) (ned : Need) (o : Nat),
      (∀ k, OptRel B (HoonMap.get bl k) (HoonMap.get bl' k)) → Q (toStraightF cond bl ned o) (toStraightF cond bl' ned o))
    {R R0 : CM Map (NextL S)} (hR : CMSim B R R0) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun)) :
    Q ((preF R ord less bake gen0).bind fun (x, g4) => toStraightF g4.cond g4.blocks (bake x.2).1 x.1.th.there)
      ((preF R0 ord less bake gen0).bind fun (x, g4) => toStraightF g4.cond g4.blocks (bake x.2).1 x.1.th.there) := by
  have h := preF_sim hR ord less bake gen0 gen0 genRel_gen0
  generalize preF R ord less bake (gen0 : Gen Map) = r1 at h ⊢
  generalize preF R0 ord less bake (gen0 : Gen Map) = r0 at h ⊢
  rcases r1 with _ | ⟨x, g1⟩ <;> rcases r0 with _ | ⟨x0, g0⟩
  · exact hQ
  · exact h.elim
  · exact h.elim
  obtain ⟨rfl, hg⟩ := h
  simp only [Option.bind_some]
  rw [hg.cond]
  exact hT _ _ _ _ _ hg.blocks

end Keys

end Comp
end SkaModel
end Formalization
