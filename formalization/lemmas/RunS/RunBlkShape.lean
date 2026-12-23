import lemmas.RunS.RunHop
import lemmas.RunS.RunBlkCel
import lemmas.RunS.RunMonoC
import lemmas.RunS.RunOnceB

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The shape of the blocks that the walk writes: `BlkShape` (track RN1, runs 41 and 43, 2026-12-23)

PART A of the pass `par` / `two` / `arity` / `nopoi` / `dangl`: the definitions and the steps by shape, over the
imports of `RunLaw.lean` only, so that `Post` can carry the field `shape : BlkShape sa → BlkShape sb`.  The site
lemmas are in the files of their sites; `blkShape_preOptN` (track TOT's four texts) is in `RunPreOptRead2.lean`.

It is NOT a field of `StOK`: `StOK` is also the invariant of the states of `+soft-emit`, which does pass `~` (the
join of a deferred `%mean`).  The clauses are of the walk only. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(POIS-W)**: no jump of a block of the state passes `~` (track TOT's `PreOptN.some`, word for word). -/
def ArgsSome (s : GenSf TM) : Prop :=
  ∀ o b j, HoonMap.get s.g.blocks o = some b → j ∈ Opt.getJmps b.fin → Option.none ∉ j.args

/-- A terminator whose jumps pass no `~`. -/
def FinSome (f : Termin) : Prop := ∀ j ∈ Opt.getJmps f, Option.none ∉ j.args

theorem none_mem_renJmp (u : Nat → Nat) (j : Jmp) : Option.none ∈ (renJmp u j).args ↔ Option.none ∈ j.args := by
  unfold renJmp
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, e⟩
    cases a with
    | none => exact ha
    | some x => cases e
  · intro h
    exact ⟨Option.none, h, rfl⟩

theorem getJmps_renFin (u : Nat → Nat) (f : Termin) : Opt.getJmps (renFin u f) = (Opt.getJmps f).map (renJmp u) := by
  cases f <;> rfl

/-- Renaming the registers of a terminator changes nothing of it. -/
theorem finSome_ren (u : Nat → Nat) (f : Termin) : FinSome (renFin u f) ↔ FinSome f := by
  unfold FinSome
  rw [getJmps_renFin]
  constructor
  · intro h j hj hn
    exact h (renJmp u j) (List.mem_map_of_mem hj) ((none_mem_renJmp u j).2 hn)
  · intro h j hj hn
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
    exact h j0 hj0 ((none_mem_renJmp u j0).1 hn)

/-- The clause over the code read through the proxies. -/
theorem argsSome_unp (s : GenSf TM) :
    ArgsSome s ↔ ∀ o b, HoonMap.get (unpM s.g) o = some b → FinSome b.fin := by
  constructor
  · intro h o b hb
    rw [get_unpM] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact (finSome_ren _ b0.fin).2 (fun j hj => h o b0 j hb0 hj)
  · intro h o b j hb hj
    exact (finSome_ren (unproxy s.g.cond) b.fin).1 (h o (renBlob (unproxy s.g.cond) b) (by rw [get_unpM, hb]; rfl)) j hj

/-- **A site of the pass is about its new blocks**: the frame of the open code below the old `bo-gen`
(`Post.frame`) keeps the clause of the old blocks. -/
theorem ArgsSome.ofFrame {sa sb : GenSf TM} (h : ArgsSome sa)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hnew : ∀ o b, sa.g.bo ≤ o → HoonMap.get (unpM sb.g) o = some b → FinSome b.fin) : ArgsSome sb := by
  refine (argsSome_unp sb).2 fun o b hb => ?_
  by_cases ho : o < sa.g.bo
  · rw [hfr o ho] at hb
    exact (argsSome_unp sa).1 h o b hb
  · exact hnew o b (Nat.le_of_not_lt ho) hb

/-- The step of `+emit`. -/
theorem ArgsSome.emitS {s : GenSf TM} (h : ArgsSome s) {b : Blob} (hb : FinSome b.fin) : ArgsSome (emitS s b) := by
  intro o b' j hg hj
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · cases hg
    exact hb j hj
  · exact h o b' j hg hj

/-- **The one step lemma of the pass**: every block of the new state ends as a block of the old state ends (a
block kept, ops put in front of it by `Prep`, the half of a block that `+meet-lax` cuts that keeps the old
terminator), or in a terminator that passes no `~`.  The shapes of `StOK_grow`, `StOK_prep`, `StOK_cut`,
`StOK_bornS` all give this. -/
theorem ArgsSome.grow {s s' : GenSf TM} (h : ArgsSome s)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b →
      (∃ o0 b0, HoonMap.get s.g.blocks o0 = some b0 ∧ b.fin = b0.fin) ∨ FinSome b.fin) : ArgsSome s' := by
  intro o b j hg hj
  rcases hb o b hg with ⟨o0, b0, h0, e⟩ | hf
  · rw [e] at hj
    exact h o0 b0 j h0 hj
  · exact hf j hj

/-- A step that changes no block (`rew`, `reS`, a soft label named, a tag set, the records changed). -/
theorem ArgsSome.same {s s' : GenSf TM} (h : ArgsSome s) (e : s'.g.blocks = s.g.blocks) : ArgsSome s' :=
  fun o b j hg hj => h o b j (by rw [← e]; exact hg) hj

/-- The terminators of the walk. -/
theorem finSome_hop0 (o : Nat) : FinSome (Termin.hop (jmp0 o)) := by
  intro j hj
  simp only [Opt.getJmps, List.mem_singleton] at hj
  subst hj
  simp [jmp0]

theorem finSome_hop {t : Jmp} (h : t.args = []) : FinSome (Termin.hop t) := by
  intro j hj
  simp only [Opt.getJmps, List.mem_singleton] at hj
  subst hj
  simp [h]

theorem finSome_hopSome (rs : List Nat) (o : Nat) : FinSome (Termin.hop ⟨rs.map some, o⟩) := by
  intro j hj
  simp only [Opt.getJmps, List.mem_singleton] at hj
  subst hj
  simp

theorem finSome_don (r : Nat) : FinSome (Termin.don r) := fun j hj => by simp [Opt.getJmps] at hj

theorem finSome_bom (x : Option Nat) : FinSome (Termin.bom x) := fun j hj => by simp [Opt.getJmps] at hj

theorem finSome_brn (r : Nat) {z o : Jmp} (hz : z.args = []) (ho : o.args = []) : FinSome (Termin.brn r z o) := by
  intro j hj
  simp only [Opt.getJmps, List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl
  · simp [hz]
  · simp [ho]


/-- (DANGL) a jump to a label that is no block passes no argument. -/
def Dangl (s : GenSf TM) : Prop :=
  ∀ o b j, HoonMap.get s.g.blocks o = some b → j ∈ Opt.getJmps b.fin →
    HoonMap.get s.g.blocks j.there = none → j.args = []

/-- **The shape of the blocks that the walk writes**: the four clauses of track TOT's `PreOptN` that speak of
the parameters of a block and of the arguments of its jumps, and (DANGL), without which `arity` is not kept by a
step (`+emir` at a label that `+oo` gave earlier may be the target of a block already written). -/
structure BlkShape (s : GenSf TM) : Prop where
  /-- (`par`) the parameters of a block are distinct -/
  par : ∀ o b, HoonMap.get s.g.blocks o = some b → b.par.Nodup
  /-- (`two`) only a hop passes arguments -/
  two : ∀ o b j, HoonMap.get s.g.blocks o = some b → (∀ t, b.fin ≠ Termin.hop t) → j ∈ Opt.getJmps b.fin → j.args = []
  /-- (`arity`) a jump passes as many arguments as its target has parameters -/
  arity : ∀ o b j b2, HoonMap.get s.g.blocks o = some b → j ∈ Opt.getJmps b.fin →
    HoonMap.get s.g.blocks j.there = some b2 → j.args.length = b2.par.length
  /-- (`some`, POIS-W) no jump passes `~`.  NOT named `some`: the name would shadow `Option.some` behind it -/
  nopoi : ArgsSome s
  /-- (DANGL) a jump to a label that is no block passes no argument -/
  dangl : Dangl s
  /-- (BLK-CEL), since 2026-12-23 (track W, run one; `BlkCel`, `RunBlkCel.lean`): no register that a block defines
  is a proxy, the base of a proxy is no proxy, and the `%hed` / `%tal` of a body are guarded (or the body is one
  of `+mono-try-call`) -/
  cel : BlkCel s
  /-- (MONO-C), since 2026-12-23 (track RN1, run forty-six; `MonoC`, `RunMonoC.lean`): in a state with no soft
  call open (the states of the walk at `mono` `&`: `SoftNone`, written out because `RunLaw.lean` is above this
  file) every block is guarded or is a block of `+mono-try-call` that only its own `%clq` reaches.  Under the
  guard because the soft sites put ops in front of blocks of which (G) says nothing; no step of the walk empties
  `soft.gen` (its writers are `put`s), so a step gives the guard of the state before from that of the state
  behind. -/
  monoC : (∀ t, HoonMap.get s.soft t = none) → MonoC s
  /-- (RAW-ONCE), since 2026-12-23 (track RN1, run forty-seven, for track V; `RawOnceB`, `RunOnceB.lean`, track
  V's `RawOnce` of `RunViewOf.lean` 965 in its own text because that file is above the laws; `rawOnceB_iff`,
  `RunOnceBEq.lean`): a register has one defining place (a parameter of a block or an op of a block) among all
  the blocks of the state.  Executed: harness V3 to V6, row `OnceAll` (wide, 0 false of 281,113 states per
  mode). -/
  once : RawOnceB s


/-- A jump is right in a state: as many arguments as its target has parameters, none if the target is no block. -/
def JmpOK (s : GenSf TM) (j : Jmp) : Prop :=
  (∀ b2, HoonMap.get s.g.blocks j.there = some b2 → j.args.length = b2.par.length) ∧
  (HoonMap.get s.g.blocks j.there = none → j.args = [])

/-- What a site of the pass owes for a block it writes with a new terminator. -/
def NewOK (s : GenSf TM) (b : Blob) : Prop :=
  b.par.Nodup ∧ ((∀ t, b.fin ≠ Termin.hop t) → ∀ j ∈ Opt.getJmps b.fin, j.args = []) ∧ FinSome b.fin ∧
    ∀ j ∈ Opt.getJmps b.fin, JmpOK s j

theorem getJmps_tgt {f : Termin} {j : Jmp} (hj : j ∈ Opt.getJmps f) : j.there ∈ finTargets f := by
  cases f <;> simp only [Opt.getJmps, finTargets, List.mem_cons, List.mem_nil_iff, or_false, List.mem_singleton] at hj ⊢
  all_goals first
    | (rcases hj with rfl | rfl <;> simp)
    | (subst hj; rfl)
    | exact hj.elim

/-- **The one step lemma of the pass, for the four clauses with (DANGL)**: the labels of the old blocks stay
blocks with as many parameters; a label that becomes a block is fresh or its block has no parameter; every block
of the new state has distinct parameters and ends as an old block ends, or is right by itself (`NewOK`). -/
theorem BlkShape.grow {s s' : GenSf TM} (h : BlkShape s)
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (hkeep : ∀ o b0, HoonMap.get s.g.blocks o = some b0 →
      ∃ b, HoonMap.get s'.g.blocks o = some b ∧ b.par.length = b0.par.length)
    (hfresh : ∀ o b, HoonMap.get s'.g.blocks o = some b → HoonMap.get s.g.blocks o = none →
      b.par = [] ∨ s.g.bo ≤ o)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b →
      (b.par.Nodup ∧ ∃ o0 b0, HoonMap.get s.g.blocks o0 = some b0 ∧ b.fin = b0.fin) ∨ NewOK s' b)
    (hC : BlkCel s') (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') (hO : RawOnceB s') :
    BlkShape s' := by
  have old : ∀ o0 b0 j, HoonMap.get s.g.blocks o0 = some b0 → j ∈ Opt.getJmps b0.fin → JmpOK s' j := by
    intro o0 b0 j h0 hj
    refine ⟨fun b2 h2 => ?_, fun h2 => ?_⟩
    · cases hs : HoonMap.get s.g.blocks j.there with
      | some b2o =>
        obtain ⟨b, hb', hlen⟩ := hkeep _ _ hs
        rw [h2] at hb'
        cases hb'
        rw [hlen]
        exact h.arity o0 b0 j b2o h0 hj hs
      | none =>
        have ha := h.dangl o0 b0 j h0 hj hs
        rcases hfresh _ _ h2 hs with hp | hge
        · rw [ha, hp]; rfl
        · exact absurd (hl o0 b0 h0 _ (getJmps_tgt hj)) (Nat.not_lt.2 hge)
    · cases hs : HoonMap.get s.g.blocks j.there with
      | some b2o =>
        obtain ⟨b, hb', _⟩ := hkeep _ _ hs
        rw [h2] at hb'
        cases hb'
      | none => exact h.dangl o0 b0 j h0 hj hs
  refine ⟨?_, ?_, ?_, ?_, ?_, hC, hM, hO⟩
  · intro o b hg
    rcases hb o b hg with ⟨hp, _⟩ | hn
    · exact hp
    · exact hn.1
  · intro o b j hg hnh hj
    rcases hb o b hg with ⟨_, o0, b0, h0, e⟩ | hn
    · rw [e] at hj hnh
      exact h.two o0 b0 j h0 hnh hj
    · exact hn.2.1 hnh j hj
  · intro o b j b2 hg hj h2
    rcases hb o b hg with ⟨_, o0, b0, h0, e⟩ | hn
    · rw [e] at hj
      exact (old o0 b0 j h0 hj).1 b2 h2
    · exact (hn.2.2.2 j hj).1 b2 h2
  · intro o b j hg hj
    rcases hb o b hg with ⟨_, o0, b0, h0, e⟩ | hn
    · rw [e] at hj
      exact h.nopoi o0 b0 j h0 hj
    · exact hn.2.2.1 j hj
  · intro o b j hg hj h2
    rcases hb o b hg with ⟨_, o0, b0, h0, e⟩ | hn
    · rw [e] at hj
      exact (old o0 b0 j h0 hj).2 h2
    · exact (hn.2.2.2 j hj).2 h2

/-- (LAB) = the field `lab` of `StOK`: the labels and the jump targets of the blocks are below `bo-gen`.  The steps
between the blocks of one site are read with this alone (the states in between need not be `StOK`). -/
def Lab (s : GenSf TM) : Prop :=
  ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo

theorem StOK.toLab {s : GenSf TM} (h : StOK s) : Lab s := h.lab

theorem Lab.emitS {s : GenSf TM} (h : Lab s) {b : Blob} (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo) :
    Lab (emitS s b) := by
  intro o b' hg
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · rename_i e
    cases hg
    exact ⟨by simp only [RunSpec.emitS]; omega, fun t ht => by have := hb t ht; simp only [RunSpec.emitS]; omega⟩
  · have := h o b' hg
    exact ⟨by simp only [RunSpec.emitS]; omega, fun t ht => by have := this.2 t ht; simp only [RunSpec.emitS]; omega⟩

/-- The step of `+emit`: a block under the fresh label, with any parameters; (MONO-C) of the new state is given
(`hM`: the blocks of `+mono-try-call`, whose bodies are not guarded). -/
theorem BlkShape.emitSM {s : GenSf TM} (h : BlkShape s) (hok : Lab s) {b : Blob}
    (hb : NewOK (emitS s b) b) (hM : (∀ t, HoonMap.get s.soft t = none) → MonoC (emitS s b))
    (hc : BodyCel s b.body := by ops_cel)
    (hp : NoPx s.g.cond (Opt.blockDefs b) := by no_px)
    (hon : BlkOnceB b := by once_blk) (hfr : DefFresh s (Opt.blockDefs b) := by def_fresh) :
    BlkShape (emitS s b) := by
  refine h.grow (fun o b0 h0 => (hok o b0 h0).2) ?_ ?_ ?_ (h.cel.emitS (fun o b0 h0 => (hok o b0 h0).1) hp hc) hM
    (h.once.emitS hon hfr)
  · intro o b0 h0
    refine ⟨b0, ?_, rfl⟩
    simp only [RunSpec.emitS, HoonMap.get_put]
    split
    · rename_i e
      have := (hok o b0 h0).1
      omega
    · exact h0
  · intro o b' hg hs
    simp only [RunSpec.emitS, HoonMap.get_put] at hg
    split at hg
    · rename_i e
      exact Or.inr (by omega)
    · rw [hs] at hg
      cases hg
  · intro o b' hg
    simp only [RunSpec.emitS, HoonMap.get_put] at hg
    split at hg
    · cases hg
      exact Or.inr hb
    · exact Or.inl ⟨h.par o b' hg, o, b', hg, rfl⟩

/-- The step of `+emit` of a block whose body is guarded (`ho`; by default: no op, or no `%hed` / `%tal`) and
whose targets are labels of guarded blocks (`hcl`: (G) of the goal, a block just written). -/
theorem BlkShape.emitS {s : GenSf TM} (h : BlkShape s) (hok : Lab s) {b : Blob}
    (hb : NewOK (emitS s b) b) (hcl : ∀ t ∈ finTargets b.fin, CelLab s t)
    (hc : BodyCel s b.body := by ops_cel)
    (hp : NoPx s.g.cond (Opt.blockDefs b) := by no_px) (ho : OpsCel b.body := by ops_celO)
    (hon : BlkOnceB b := by once_blk) (hfr : DefFresh s (Opt.blockDefs b) := by def_fresh) :
    BlkShape (emitS s b) :=
  h.emitSM hok hb (fun hs => (h.monoC hs).emitS ho hcl) hc hp hon hfr

/-- A jump to a block with as many parameters. -/
theorem jmpOK_blk {s : GenSf TM} {j : Jmp} {b2 : Blob} (h : HoonMap.get s.g.blocks j.there = some b2)
    (hl : j.args.length = b2.par.length) : JmpOK s j :=
  ⟨fun b2' h2 => (by rw [h] at h2; cases h2; exact hl), fun h2 => (by rw [h] at h2; cases h2)⟩

/-- A jump without arguments, to a label that is no block or to a block without parameters (`Post.th_blk`). -/
theorem jmpOK_nil {s : GenSf TM} {j : Jmp} (ha : j.args = [])
    (h : ∀ b2, HoonMap.get s.g.blocks j.there = some b2 → b2.par = []) : JmpOK s j :=
  ⟨fun b2 h2 => (by rw [ha, h b2 h2]; rfl), fun _ => ha⟩

/-- A block that ends in a hop. -/
theorem newOK_hop {s : GenSf TM} {b : Blob} {t : Jmp} (hp : b.par.Nodup) (e : b.fin = Termin.hop t)
    (hn : Option.none ∉ t.args) (ht : JmpOK s t) : NewOK s b := by
  refine ⟨hp, fun hnh => absurd e (hnh t), ?_, ?_⟩
  · intro j hj
    rw [e] at hj
    simp only [Opt.getJmps, List.mem_singleton] at hj
    subst hj
    exact hn
  · intro j hj
    rw [e] at hj
    simp only [Opt.getJmps, List.mem_singleton] at hj
    subst hj
    exact ht

/-- A block whose terminator has no jump (`%don`, `%bom`, a tail call). -/
theorem newOK_nojmp {s : GenSf TM} {b : Blob} (hp : b.par.Nodup) (e : Opt.getJmps b.fin = []) : NewOK s b :=
  ⟨hp, fun _ j hj => (by rw [e] at hj; cases hj), fun j hj => (by rw [e] at hj; cases hj),
    fun j hj => (by rw [e] at hj; cases hj)⟩

/-- A block that ends in a two-way terminator whose two jumps pass nothing. -/
theorem newOK_two {s : GenSf TM} {b : Blob} {z o : Jmp} (hp : b.par.Nodup) (e : Opt.getJmps b.fin = [z, o])
    (hz : z.args = []) (ho : o.args = []) (hzb : ∀ b2, HoonMap.get s.g.blocks z.there = some b2 → b2.par = [])
    (hob : ∀ b2, HoonMap.get s.g.blocks o.there = some b2 → b2.par = []) : NewOK s b := by
  have hj : ∀ j ∈ Opt.getJmps b.fin, j = z ∨ j = o := by
    intro j hj
    rw [e] at hj
    simpa using hj
  refine ⟨hp, fun _ j h => ?_, fun j h => ?_, fun j h => ?_⟩
  · rcases hj j h with rfl | rfl
    · exact hz
    · exact ho
  · rcases hj j h with rfl | rfl
    · simp [hz]
    · simp [ho]
  · rcases hj j h with rfl | rfl
    · exact jmpOK_nil hz hzb
    · exact jmpOK_nil ho hob

/-- A step that changes no block and no proxy.  Since 2026-12-23 (track W) the second equation, of `cond.gen`
(the clauses of `BlkCel` read it); `rfl` by default. -/
theorem BlkShape.same {s s' : GenSf TM} (h : BlkShape s) (e : s'.g.blocks = s.g.blocks)
    (ec : s'.g.cond = s.g.cond := by first | rfl | simp_all)
    (es : (∀ t, HoonMap.get s'.soft t = none) → (∀ t, HoonMap.get s.soft t = none) := by exact fun h => h) : BlkShape s' :=
  ⟨fun o b hg => h.par o b (by rw [← e]; exact hg),
    fun o b j hg => h.two o b j (by rw [← e]; exact hg),
    fun o b j b2 hg hj h2 => h.arity o b j b2 (by rw [← e]; exact hg) hj (by rw [← e]; exact h2),
    h.nopoi.same e,
   fun o b j hg hj h2 => h.dangl o b j (by rw [← e]; exact hg) hj (by rw [← e]; exact h2),
   h.cel.same e ec, fun hs => (h.monoC (es hs)).same e ec, h.once.same e⟩

/-- A step that changes no block and may write a proxy (`+proxy`: `BlkCel.proxy`). -/
theorem BlkShape.sameB {s s' : GenSf TM} (h : BlkShape s) (e : s'.g.blocks = s.g.blocks) (hC : BlkCel s')
    (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') : BlkShape s' :=
  ⟨fun o b hg => h.par o b (by rw [← e]; exact hg),
    fun o b j hg => h.two o b j (by rw [← e]; exact hg),
    fun o b j b2 hg hj h2 => h.arity o b j b2 (by rw [← e]; exact hg) hj (by rw [← e]; exact h2),
    h.nopoi.same e,
   fun o b j hg hj h2 => h.dangl o b j (by rw [← e]; exact hg) hj (by rw [← e]; exact h2),
   hC, hM, h.once.same e⟩

/-- The bridge from the clauses of the walk, which speak of the unproxied code (`Post.th_blk`, `GoalOK`): a block
without parameters in the unproxied code has none as written. -/
theorem par_nil_of_unp {s : GenSf TM} {o : Nat}
    (h : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) :
    ∀ b2, HoonMap.get s.g.blocks o = some b2 → b2.par = [] := by
  intro b2 h2
  obtain ⟨b, hb, hp⟩ := h
  rw [get_unpM, h2] at hb
  cases hb
  simpa [renBlob] using hp

/-- **A step that keeps the parameters and the terminator of every block** (ops put in front of blocks: `Prep`,
`+add-ops`; a body rewritten): the five clauses read only `par` and `fin`. -/
theorem BlkShape.keep {s s' : GenSf TM} (h : BlkShape s)
    (hm : ∀ o, (HoonMap.get s'.g.blocks o).map (fun b => (b.par, b.fin)) =
      (HoonMap.get s.g.blocks o).map (fun b => (b.par, b.fin)))
    (hC : BlkCel s') (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') (hO : RawOnceB s') :
    BlkShape s' := by
  have fw : ∀ o b, HoonMap.get s'.g.blocks o = some b →
      ∃ b0, HoonMap.get s.g.blocks o = some b0 ∧ b0.par = b.par ∧ b0.fin = b.fin := by
    intro o b hg
    have := hm o
    rw [hg] at this
    cases h0 : HoonMap.get s.g.blocks o with
    | none => rw [h0] at this; cases this
    | some b0 =>
      rw [h0] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact ⟨b0, rfl, this.1.symm, this.2.symm⟩
  have nn : ∀ o, HoonMap.get s'.g.blocks o = none → HoonMap.get s.g.blocks o = none := by
    intro o hg
    have := hm o
    rw [hg] at this
    cases h0 : HoonMap.get s.g.blocks o with
    | none => rfl
    | some b0 => rw [h0] at this; cases this
  refine ⟨?_, ?_, ?_, ?_, ?_, hC, hM, hO⟩
  · intro o b hg
    obtain ⟨b0, h0, ep, _⟩ := fw o b hg
    rw [← ep]; exact h.par o b0 h0
  · intro o b j hg hnh hj
    obtain ⟨b0, h0, _, ef⟩ := fw o b hg
    rw [← ef] at hnh hj
    exact h.two o b0 j h0 hnh hj
  · intro o b j b2 hg hj h2
    obtain ⟨b0, h0, _, ef⟩ := fw o b hg
    obtain ⟨b20, h20, ep2, _⟩ := fw _ b2 h2
    rw [← ef] at hj
    rw [← ep2]
    exact h.arity o b0 j b20 h0 hj h20
  · intro o b j hg hj
    obtain ⟨b0, h0, _, ef⟩ := fw o b hg
    rw [← ef] at hj
    exact h.nopoi o b0 j h0 hj
  · intro o b j hg hj h2
    obtain ⟨b0, h0, _, ef⟩ := fw o b hg
    rw [← ef] at hj
    exact h.dangl o b0 j h0 hj (nn _ h2)

/-- **A step in the shape of `StOK_grow`** (`RunSixNext.lean` 480): the old blocks stay as they are, the new
ones are under fresh labels and right by themselves. -/
theorem BlkShape.fresh {s s' : GenSf TM} (h : BlkShape s) (hok : Lab s)
    (hkeep : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → (HoonMap.get s'.g.blocks o).isSome = true)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b →
      HoonMap.get s.g.blocks o = some b ∨ (s.g.bo ≤ o ∧ NewOK s' b))
    (hC : BlkCel s') (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') (hO : RawOnceB s') :
    BlkShape s' := by
  refine h.grow (fun o b0 h0 => (hok o b0 h0).2) ?_ ?_ ?_ hC hM hO
  · intro o b0 h0
    have hs := hkeep o (by rw [h0]; rfl)
    cases h' : HoonMap.get s'.g.blocks o with
    | none => rw [h'] at hs; cases hs
    | some b =>
      rcases hb o b h' with hold | ⟨hge, _⟩
      · rw [h0] at hold
        cases hold
        exact ⟨b0, rfl, rfl⟩
      · have := (hok o b0 h0).1
        omega
  · intro o b hg hs
    rcases hb o b hg with hold | ⟨hge, _⟩
    · rw [hs] at hold; cases hold
    · exact Or.inr hge
  · intro o b hg
    rcases hb o b hg with hold | ⟨_, hn⟩
    · exact Or.inl ⟨h.par o b hold, o, b, hold, rfl⟩
    · exact Or.inr hn

theorem get_emitS_lt (s : GenSf TM) (b : Blob) {k : Nat} (hk : k < s.g.bo) :
    HoonMap.get (emitS s b).g.blocks k = HoonMap.get s.g.blocks k := by
  simp only [RunSpec.emitS, HoonMap.get_put]
  rw [if_neg (by omega)]

/-- `NewOK` of a block that jumps below `bo-gen` goes over `+emit`. -/
theorem NewOK.emitS {s : GenSf TM} {b : Blob} (hb : NewOK s b) (hbt : ∀ t ∈ finTargets b.fin, t < s.g.bo)
    (b' : Blob) : NewOK (emitS s b') b := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => ?_⟩
  have hjt := hbt _ (getJmps_tgt hj)
  have := hb.2.2.2 j hj
  exact ⟨fun b2 h2 => this.1 b2 (by rw [← get_emitS_lt s b' hjt]; exact h2),
    fun h2 => this.2 (by rw [← get_emitS_lt s b' hjt]; exact h2)⟩

/-- **`+emit` of a block that hops without arguments** to a label below `bo-gen` that is no block or a block
without parameters (`nex.th` by `Post.th_args` / `Post.th_blk` through `par_nil_of_unp`): any body, no
parameter. -/
theorem BlkShape.emitHopM {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (ops : List Pole)
    {th : Jmp} (ha : th.args = []) (ht : th.there < s.g.bo)
    (hb : ∀ b2, HoonMap.get s.g.blocks th.there = some b2 → b2.par = [])
    (hM : (∀ t, HoonMap.get s.soft t = none) → MonoC (RunSpec.emitS s ⟨[], ops, Termin.hop th⟩))
    (hc : BodyCel s ops := by ops_cel) (hp : NoPx s.g.cond (opDsts ops) := by no_px)
    (hon : (opDsts ops).Nodup := by once_nd) (hfr : DefFresh s (opDsts ops) := by def_fresh) :
    BlkShape (RunSpec.emitS s ⟨[], ops, Termin.hop th⟩) :=
  h.emitSM hok (NewOK.emitS (b := ⟨[], ops, Termin.hop th⟩)
    (newOK_hop (t := th) List.nodup_nil rfl (by simp [ha]) (jmpOK_nil ha hb))
    (fun t htt => by simp only [finTargets, List.mem_singleton] at htt; subst htt; exact ht) _) hM hc
    (fun d hd => hp d (by simpa [Opt.blockDefs] using hd)) (blkOnceB_ops _ hon)
    (fun d hd => hfr d (by simpa [Opt.blockDefs] using hd))

/-- The same with a guarded body (`ho`) toward the label of a guarded block (`hcl`: (G) of the goal, a block just
written). -/
theorem BlkShape.emitHop {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (ops : List Pole)
    {th : Jmp} (ha : th.args = []) (ht : th.there < s.g.bo)
    (hb : ∀ b2, HoonMap.get s.g.blocks th.there = some b2 → b2.par = []) (hcl : CelLab s th.there)
    (hc : BodyCel s ops := by ops_cel) (hp : NoPx s.g.cond (opDsts ops) := by no_px)
    (ho : OpsCel ops := by ops_celO)
    (hon : (opDsts ops).Nodup := by once_nd) (hfr : DefFresh s (opDsts ops) := by def_fresh) :
    BlkShape (RunSpec.emitS s ⟨[], ops, Termin.hop th⟩) :=
  h.emitHopM hok ops ha ht hb (fun hs => (h.monoC hs).emitS ho
    (fun t htt => by simp only [finTargets, List.mem_singleton] at htt; subst htt; exact hcl)) hc hp hon hfr

/-- **`+emit` of a block whose terminator has no jump** (`%don`, `%bom`, a tail call). -/
theorem BlkShape.emitEnd {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (ops : List Pole)
    (f : Termin) (hf : Opt.getJmps f = [])
    (hc : BodyCel s ops := by ops_cel) (hp : NoPx s.g.cond (opDsts ops) := by no_px)
    (ho : OpsCel ops := by ops_celO)
    (hon : (opDsts ops).Nodup := by once_nd) (hfr : DefFresh s (opDsts ops) := by def_fresh) :
    BlkShape (RunSpec.emitS s ⟨[], ops, f⟩) :=
  h.emitS hok (newOK_nojmp (b := ⟨[], ops, f⟩) List.nodup_nil hf)
    (fun t htt => by
      have e : finTargets f = [] := by cases f <;> simp_all [finTargets, Opt.getJmps]
      rw [e] at htt; cases htt) hc
    (fun d hd => hp d (by simpa [Opt.blockDefs] using hd)) ho (blkOnceB_ops _ hon)
    (fun d hd => hfr d (by simpa [Opt.blockDefs] using hd))

/-- **`+emit` of a block that ends in a two-way terminator** whose two jumps pass nothing and go below `bo-gen`,
to no block or to a block without parameters (the targets of a goal `%pick` by `GoalOK`, two blocks just
written). -/
theorem BlkShape.emitTwoM {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (ops : List Pole)
    (f : Termin) {z o : Jmp} (hf : Opt.getJmps f = [z, o]) (hz : z.args = []) (ho : o.args = [])
    (lz : z.there < s.g.bo) (lo : o.there < s.g.bo)
    (hzb : ∀ b2, HoonMap.get s.g.blocks z.there = some b2 → b2.par = [])
    (hob : ∀ b2, HoonMap.get s.g.blocks o.there = some b2 → b2.par = [])
    (hM : (∀ t, HoonMap.get s.soft t = none) → MonoC (RunSpec.emitS s ⟨[], ops, f⟩))
    (hc : BodyCel s ops := by ops_cel) (hp : NoPx s.g.cond (opDsts ops) := by no_px)
    (hon : (opDsts ops).Nodup := by once_nd) (hfr : DefFresh s (opDsts ops) := by def_fresh) :
    BlkShape (RunSpec.emitS s ⟨[], ops, f⟩) :=
  h.emitSM hok (NewOK.emitS (b := ⟨[], ops, f⟩) (newOK_two List.nodup_nil hf hz ho hzb hob)
    (fun t htt => by
      have e : finTargets f = [z.there, o.there] := by
        have := congrArg (List.map (·.there)) hf
        cases f <;> simp_all [finTargets, Opt.getJmps]
      rw [e] at htt
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at htt
      rcases htt with rfl | rfl
      · exact lz
      · exact lo) _) hM hc (fun d hd => hp d (by simpa [Opt.blockDefs] using hd)) (blkOnceB_ops _ hon)
    (fun d hd => hfr d (by simpa [Opt.blockDefs] using hd))

/-- The same with a guarded body toward the labels of two guarded blocks (`hzc`, `hoc`: (G) of a goal `%pick`,
two blocks just written). -/
theorem BlkShape.emitTwo {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (ops : List Pole)
    (f : Termin) {z o : Jmp} (hf : Opt.getJmps f = [z, o]) (hz : z.args = []) (ho : o.args = [])
    (lz : z.there < s.g.bo) (lo : o.there < s.g.bo)
    (hzb : ∀ b2, HoonMap.get s.g.blocks z.there = some b2 → b2.par = [])
    (hob : ∀ b2, HoonMap.get s.g.blocks o.there = some b2 → b2.par = [])
    (hzc : CelLab s z.there) (hoc : CelLab s o.there)
    (hc : BodyCel s ops := by ops_cel) (hp : NoPx s.g.cond (opDsts ops) := by no_px)
    (hoc' : OpsCel ops := by ops_celO)
    (hon : (opDsts ops).Nodup := by once_nd) (hfr : DefFresh s (opDsts ops) := by def_fresh) :
    BlkShape (RunSpec.emitS s ⟨[], ops, f⟩) :=
  h.emitTwoM hok ops f hf hz ho lz lo hzb hob (fun hs => (h.monoC hs).emitS hoc'
    (fun t htt => by
      have e : finTargets f = [z.there, o.there] := by
        have := congrArg (List.map (·.there)) hf
        cases f <;> simp_all [finTargets, Opt.getJmps]
      rw [e] at htt
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at htt
      rcases htt with rfl | rfl
      · exact hzc
      · exact hoc)) hc hp hon hfr

/-- **A step in the shape of `StOK_cut`** (`RunMeetLax.lean` 292; `+meet-lax` cuts the block `o`): the blocks
but `o` stay as they are; `o` keeps the number of its parameters; `o` and the blocks under fresh labels have
distinct parameters and end as `o` ended, or are right by themselves. -/
theorem BlkShape.cut {s s' : GenSf TM} (h : BlkShape s) (hok : Lab s) (o : Nat) (bo : Blob)
    (hbo : HoonMap.get s.g.blocks o = some bo)
    (hkeep : ∀ x, (HoonMap.get s.g.blocks x).isSome = true → (HoonMap.get s'.g.blocks x).isSome = true)
    (hb : ∀ x b, HoonMap.get s'.g.blocks x = some b →
      (x ≠ o ∧ HoonMap.get s.g.blocks x = some b) ∨
      (((x = o ∧ b.par.length = bo.par.length) ∨ s.g.bo ≤ x) ∧
        ((b.par.Nodup ∧ b.fin = bo.fin) ∨ NewOK s' b)))
    (hC : BlkCel s') (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') (hO : RawOnceB s') :
    BlkShape s' := by
  refine h.grow (fun x b0 h0 => (hok x b0 h0).2) ?_ ?_ ?_ hC hM hO
  · intro x b0 h0
    have hs := hkeep x (by rw [h0]; rfl)
    cases h' : HoonMap.get s'.g.blocks x with
    | none => rw [h'] at hs; cases hs
    | some b =>
      rcases hb x b h' with ⟨_, hold⟩ | ⟨⟨rfl, hl⟩ | hge, _⟩
      · rw [h0] at hold
        cases hold
        exact ⟨b0, rfl, rfl⟩
      · rw [hbo] at h0
        cases h0
        exact ⟨b, rfl, hl⟩
      · have := (hok x b0 h0).1
        omega
  · intro x b hg hs
    rcases hb x b hg with ⟨_, hold⟩ | ⟨⟨rfl, _⟩ | hge, _⟩
    · rw [hs] at hold; cases hold
    · rw [hbo] at hs; cases hs
    · exact Or.inr hge
  · intro x b hg
    rcases hb x b hg with ⟨_, hold⟩ | ⟨_, ⟨hn, e⟩ | hn⟩
    · exact Or.inl ⟨h.par x b hold, x, b, hold, rfl⟩
    · exact Or.inl ⟨hn, o, bo, hbo, e⟩
    · exact Or.inr hn

/-- **`+emit` of a join block**: distinct parameters, any body, a hop without arguments to a label below `bo-gen`
that is no block or a block without parameters. -/
theorem BlkShape.emitJoin {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (par : List Nat)
    (hp : par.Nodup) (ops : List Pole) {th : Jmp} (ha : th.args = []) (ht : th.there < s.g.bo)
    (hb : ∀ b2, HoonMap.get s.g.blocks th.there = some b2 → b2.par = []) (hcl : CelLab s th.there)
    (hpx : NoPx s.g.cond (par ++ opDsts ops))
    (hon : BlkOnceB ⟨par, ops, Termin.hop th⟩) (hfr : DefFresh s (par ++ opDsts ops))
    (hc : BodyCel s ops := by ops_cel)
    (ho : OpsCel ops := by ops_celO) :
    BlkShape (RunSpec.emitS s ⟨par, ops, Termin.hop th⟩) :=
  h.emitS hok (NewOK.emitS (b := ⟨par, ops, Termin.hop th⟩)
    (newOK_hop (t := th) hp rfl (by simp [ha]) (jmpOK_nil ha hb))
    (fun t htt => by simp only [finTargets, List.mem_singleton] at htt; subst htt; exact ht) _)
    (fun t htt => by simp only [finTargets, List.mem_singleton] at htt; subst htt; exact hcl) hc hpx ho hon hfr

/-- **`+emit` of a block that hops with registers** to a block with as many parameters. -/
theorem BlkShape.emitArg {s : GenSf TM} (h : BlkShape s) (hok : Lab s) (ops : List Pole)
    (rs : List Nat) {t : Nat} {bt : Blob} (hbt : HoonMap.get s.g.blocks t = some bt)
    (hl : rs.length = bt.par.length) (hbc : OpsCel bt.body)
    (hc : BodyCel s ops := by ops_cel) (hp : NoPx s.g.cond (opDsts ops) := by no_px)
    (ho : OpsCel ops := by ops_celO)
    (hon : (opDsts ops).Nodup := by once_nd) (hfr : DefFresh s (opDsts ops) := by def_fresh) :
    BlkShape (RunSpec.emitS s ⟨[], ops, Termin.hop ⟨rs.map some, t⟩⟩) := by
  have ht : t < s.g.bo := (hok t bt hbt).1
  refine h.emitS hok (newOK_hop (t := ⟨rs.map some, t⟩) List.nodup_nil rfl ?_
    (jmpOK_blk (b2 := bt) (by show HoonMap.get (RunSpec.emitS s _).g.blocks t = _; rw [get_emitS_lt _ _ ht]; exact hbt)
      (by simp [hl])))
    (fun t' htt => by
      simp only [finTargets, List.mem_singleton] at htt; subst htt; exact CelLab.of_get hbt hbc)
    hc (fun d hd => hp d (by simpa [Opt.blockDefs] using hd)) ho (blkOnceB_ops _ hon)
    (fun d hd => hfr d (by simpa [Opt.blockDefs] using hd))
  intro hm
  obtain ⟨x, _, hx⟩ := List.mem_map.1 hm
  cases hx


/-- `NoPar` goes over a frame of the blocks behind the proxies. -/
theorem NoPar.ofFrame {s s' : GenSf TM} {o : Nat} (h : NoPar s o)
    (e : HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o) : NoPar s' o := by
  intro b2 h2
  rw [get_unpM, get_unpM, h2] at e
  cases h1 : HoonMap.get s.g.blocks o with
  | none => rw [h1] at e; cases e
  | some b1 =>
    rw [h1] at e
    have hp := h b1 h1
    have e' := congrArg Blob.par (Option.some.inj e)
    simp only [renBlob, hp, List.map_nil] at e'
    exact List.map_eq_nil_iff.1 e'

theorem NoPar.emitS {s : GenSf TM} {o : Nat} (h : NoPar s o) (ho : o < s.g.bo) (b : Blob) :
    NoPar (RunSpec.emitS s b) o :=
  fun b2 h2 => h b2 (by rw [← get_emitS_lt s b ho]; exact h2)

/-- The block just emitted, when it has no parameters. -/
theorem NoPar.self (s : GenSf TM) (b : Blob) (hp : b.par = []) : NoPar (RunSpec.emitS s b) s.g.bo := by
  intro b2 h2
  simp [RunSpec.emitS, HoonMap.get_put] at h2
  rw [← h2]
  exact hp

/-- The tactic of the auto-param `hNew` of `CallExt.emit` (`RunPairB.lean`): a block without parameters whose
terminator has no jump.  A site whose block jumps passes `(hNew := ..)`. -/
macro "blk_new" : tactic => `(tactic| first
  | exact newOK_nojmp List.nodup_nil rfl
  | exact newOK_nojmp (by simp) rfl)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.BlkShape.grow
#print axioms Formalization.SkaModel.RunSpec.BlkShape.fresh
#print axioms Formalization.SkaModel.RunSpec.BlkShape.cut
#print axioms Formalization.SkaModel.RunSpec.BlkShape.keep
#print axioms Formalization.SkaModel.RunSpec.BlkShape.emitHop
#print axioms Formalization.SkaModel.RunSpec.BlkShape.emitTwo
#print axioms Formalization.SkaModel.RunSpec.BlkShape.emitJoin
#print axioms Formalization.SkaModel.RunSpec.BlkShape.emitArg
#print axioms Formalization.SkaModel.RunSpec.ArgsSome.ofFrame
