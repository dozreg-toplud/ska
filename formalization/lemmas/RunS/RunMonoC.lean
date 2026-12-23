import lemmas.RunS.RunBlkCel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell guard at mono `&`: the three texts and their kit (track RN1, runs 45 and 46, 2026-12-23)

The texts (accepted by the coordinator, 12-23 14:50; run 45 proved that they are enough,
`monoC_celText` of `lemmas/RunS/RunMonoCel.lean`):

* **(G)** `CelG s laz th`: the block of a goal's target and of every entry of its need is `OpsCel` (`CelLab`);
* **(K)** `CelKeep sa sb`: an old block that is `OpsCel` stays so;
* **(M)** `MonoC s`: every block is `OpsCel`, or it is a block of `+mono-try-call` (`MonoAt`: no parameter, a mono
  body of a register `r` that no op of it writes, `r` no proxy, and every jump of the state to it is the yes jump
  of a `%clq` on `r` whose no jump goes elsewhere).

THE KIT (run 46): how each of the three goes over a step of the walk.  The steps are stated by shape, over the
raw blocks, so that the site lemmas of `BlkShape` (`RunBlkShape.lean`) can take them:

* `MonoC.step`: THE ONE STEP LEMMA of (M).  Every block of the new state is a block of the old state as it was,
  or its body is `OpsCel` and it ends as an old block ends or jumps only to labels that are `CelLab`.  A block of
  `+mono-try-call` is never rewritten and gets no new edge: a jump to it from a block that is `CelLab`-targeted
  would make it `OpsCel`, which a mono body is not (`MonoBodyAt.not_opsCel`).
* `MonoC.same`, `.emitS`, `.prep`, `.proxy`: the instances for a step that writes no block, `+emit`, ops put in
  front (`Prep`), `+proxy`.
* `MonoC.emitMono`, `.emitClq`, `.emitTry`: THE WRITER, the two blocks of a step of `monoTryLoop`
  (`lemmas/Run/Model/Ska/CompDirectM.lean` 64 to 73).
* `CelLab.*`: the label facts that the side conditions of (M) and the fields of (G) are made of.
* `CelKeep.refl`, `.trans`, `.same`, `.emitS`, `.step`, `.prep`: (K).
* `CelG.keep`: (G) of a goal in a later state, by (K).

Where the kit asks `CelLab` of a block, a site has it from (G) of its goal (the target, the entries), from (G) of
what a sub-run hands back, from the literal body of a block it has just written, or from (K) across a sub-run.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false

/-! ## 1. The texts -/

/-- The body of the block at `o`, if there is one, has every split guarded in itself. -/
def CelLab (s : GenSf TM) (o : Nat) : Prop := ∀ b, HoonMap.get s.g.blocks o = some b → OpsCel b.body

/-- The label `o` is no block with parameters: what a site owes for the target of a jump without arguments, and
the text of (ENT-PAR) and (PAR-KEEP) at one label. -/
abbrev NoPar (s : GenSf TM) (o : Nat) : Prop := ∀ b2, HoonMap.get s.g.blocks o = some b2 → b2.par = []

/-- **(G)**: no goal names a block with an unguarded split. -/
structure CelG (s : GenSf TM) (laz : Lazy LS) (th : Jmp) : Prop where
  thC : CelLab s th.there
  entC : ∀ q ∈ entries (A 0) laz whole, CelLab s q.o
  /-- (ENT-PAR), since 2026-12-23 (track RN1, run forty-seven, for track V): the block of an entry has no
  parameter.  Unfolded (`NoPar` is an abbreviation): `∀ q ∈ entries (A 0) laz whole, ∀ b,
  HoonMap.get s.g.blocks q.o = some b → b.par = []`.  Executed: harness of track V, rows `EntPar`, `EntParG`
  (0 false). -/
  entP : ∀ q ∈ entries (A 0) laz whole, NoPar s q.o

/-- **(PAR-KEEP)**, the text of the frame clause `parKeep` of `Post` / `PostN1` (since 2026-12-23, track RN1, run
forty-seven; ruled by the coordinator): an old label that is no block with parameters stays so.  A block that
exists keeps its parameters (`keep`); a block that appears at an old label (`+emir` at a soft label) has none.
Unfolded: `∀ o, o < sa.g.bo → (∀ b, HoonMap.get sa.g.blocks o = some b → b.par = []) →
∀ b, HoonMap.get sb.g.blocks o = some b → b.par = []`. -/
def ParKeep (sa sb : GenSf TM) : Prop := ∀ o, o < sa.g.bo → NoPar sa o → NoPar sb o

/-- **(K)**: an old block whose splits are guarded stays so. -/
def CelKeep (sa sb : GenSf TM) : Prop := ∀ o, o < sa.g.bo → CelLab sa o → CelLab sb o

/-- The block `b` at `o` is a block of `+mono-try-call` that nothing was put in front of. -/
def MonoAt (s : GenSf TM) (o : Nat) (b : Blob) : Prop :=
  b.par = [] ∧ ∃ r, MonoBodyAt r b.body ∧ (∀ q ∈ b.body, Opt.aliasDst q ≠ some r) ∧
    HoonMap.get s.g.cond r = none ∧
    ∀ o' b' j, HoonMap.get s.g.blocks o' = some b' → j ∈ Opt.getJmps b'.fin → j.there = o →
      ∃ z w, b'.fin = Termin.clq r z w ∧ w.there ≠ o

/-- **(M)**: every block has its splits guarded in its own body, or is a block of `+mono-try-call`. -/
def MonoC (s : GenSf TM) : Prop := ∀ o b, HoonMap.get s.g.blocks o = some b → OpsCel b.body ∨ MonoAt s o b

/-! ## 2. Mono bodies -/

/-- A mono body is not guarded in itself: its first op is a split. -/
theorem MonoBodyAt.not_opsCel {r : Nat} {M : List Pole} (h : MonoBodyAt r M) : ¬ OpsCel M := by
  intro hc
  obtain ⟨rh, rt, -, -, -, h | ⟨rn, -, h⟩⟩ := h <;> subst h
  · obtain ⟨j, hj, -⟩ := hc 0 (Pole.hed r rh) r rfl rfl
    omega
  · obtain ⟨j, hj, -⟩ := hc 0 (Pole.hed r rh) r rfl rfl
    omega

/-- The register that an op of a mono body of `r` takes apart is `r`. -/
theorem MonoBodyAt.split {r : Nat} {M : List Pole} (h : MonoBodyAt r M) {i : Nat} {p : Pole} {d : Nat}
    (hp : M[i]? = some p) (hd : splitOf p = some d) : d = r := by
  obtain ⟨rh, rt, -, -, -, h | ⟨rn, -, h⟩⟩ := h <;> subst h
  · rcases i with _ | _ | i
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp
  · rcases i with _ | _ | _ | i
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp; subst hp; simp [splitOf] at hd
    · simp at hp

/-- A mono body of `r` reads `r`. -/
theorem MonoBodyAt.reads {r : Nat} {M : List Pole} (h : MonoBodyAt r M) : r ∈ M.flatMap Opt.poleRegs := by
  obtain ⟨rh, rt, -, -, -, h | ⟨rn, -, h⟩⟩ := h <;> subst h <;> simp [Opt.poleRegs]

/-- The first op of a mono body of `r` takes `r` apart. -/
theorem MonoBodyAt.head {r : Nat} {M : List Pole} (h : MonoBodyAt r M) :
    ∃ p, M[0]? = some p ∧ splitOf p = some r := by
  obtain ⟨rh, rt, -, -, -, h | ⟨rn, -, h⟩⟩ := h <;> subst h <;> exact ⟨Pole.hed r rh, rfl, rfl⟩

/-- A mono body is the mono body of one register. -/
theorem MonoBodyAt.inj {r r' : Nat} {M : List Pole} (h : MonoBodyAt r M) (h' : MonoBodyAt r' M) : r' = r := by
  obtain ⟨p, hp, hs⟩ := h'.head
  exact h.split hp hs

theorem monoBodyAt_two (r rh rt : Nat) (h1 : rh ≠ r) (h2 : rt ≠ r) (h3 : rh ≠ rt) :
    MonoBodyAt r [Pole.hed r rh, Pole.tal r rt] := ⟨rh, rt, h1, h2, h3, Or.inl rfl⟩

theorem monoBodyAt_three (r rh rt rn : Nat) (h1 : rh ≠ r) (h2 : rt ≠ r) (h3 : rh ≠ rt) (h4 : rn ≠ r) :
    MonoBodyAt r [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn] := ⟨rh, rt, h1, h2, h3, Or.inr ⟨rn, h4, rfl⟩⟩

/-- A jump of a terminator goes to one of its targets (`getJmps_tgt` of `RunBlkShape.lean`, which is above this
file). -/
private theorem getJmps_there {f : Termin} {j : Jmp} (hj : j ∈ Opt.getJmps f) : j.there ∈ finTargets f := by
  cases f <;> simp only [Opt.getJmps, finTargets, List.mem_cons, List.mem_nil_iff, or_false, List.mem_singleton] at hj ⊢
  all_goals first
    | (rcases hj with rfl | rfl <;> simp)
    | (subst hj; rfl)
    | exact hj.elim

/-! ## 3. `CelLab` -/

/-- A label that is no block. -/
theorem CelLab.none {s : GenSf TM} {o : Nat} (h : HoonMap.get s.g.blocks o = none) : CelLab s o :=
  fun b hb => by rw [h] at hb; cases hb

/-- A block whose body is guarded. -/
theorem CelLab.of_get {s : GenSf TM} {o : Nat} {b : Blob} (h : HoonMap.get s.g.blocks o = some b)
    (hc : OpsCel b.body) : CelLab s o :=
  fun b' hb => by rw [h] at hb; cases hb; exact hc

/-- A label at or above `bo-gen` of a state whose blocks are below it (`StOK.lab`, `Lab`). -/
theorem CelLab.of_ge {s : GenSf TM}
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo)
    {o : Nat} (ho : s.g.bo ≤ o) : CelLab s o :=
  fun b hb => absurd (hl o b hb).1 (Nat.not_lt.2 ho)

/-- A soft label is no block (`SoftInv.lab`). -/
theorem CelLab.of_sofp {s : GenSf TM} (hok : StOK s) {l : Nat} (h : (HoonMap.get s.sofp l).isSome = true) :
    CelLab s l := by
  cases hp : HoonMap.get s.sofp l with
  | none => rw [hp] at h; cases h
  | some p => exact CelLab.none (hok.soft.lab l p hp).2

theorem CelLab.same {s s' : GenSf TM} {o : Nat} (h : CelLab s o) (e : s'.g.blocks = s.g.blocks) : CelLab s' o :=
  fun b hb => h b (by rw [← e]; exact hb)

/-- Over `+emit`: the label of the new block when its body is guarded, any other label as it was. -/
theorem CelLab.emitS {s : GenSf TM} {o : Nat} (h : CelLab s o) {b : Blob} (hb : o = s.g.bo → OpsCel b.body) :
    CelLab (RunSpec.emitS s b) o := by
  intro b' hg
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · rename_i e
    cases hg
    exact hb e
  · exact h b' hg

/-- Over `+emit`, an old label. -/
theorem CelLab.emitS_old {s : GenSf TM} {o : Nat} (h : CelLab s o) (ho : o < s.g.bo) (b : Blob) :
    CelLab (RunSpec.emitS s b) o :=
  h.emitS (fun e => absurd e (Nat.ne_of_lt ho))

/-- The block that `+emit` has just written, when its body is guarded. -/
theorem CelLab.emitS_new (s : GenSf TM) {b : Blob} (hb : OpsCel b.body) : CelLab (RunSpec.emitS s b) s.g.bo := by
  intro b' hg
  simp only [RunSpec.emitS, HoonMap.get_put, if_true] at hg
  cases hg
  exact hb

/-- The block that `+emit` has just written, when its ops hold no `%hed` / `%tal`. -/
theorem CelLab.emitS_noSplit (s : GenSf TM) {b : Blob} (hb : ∀ p ∈ b.body, splitOf p = Option.none) :
    CelLab (RunSpec.emitS s b) s.g.bo :=
  CelLab.emitS_new s (OpsCel.of_noSplit hb)

/-- Ops that are guarded among themselves put in front of the blocks (`Prep.blocks`). -/
theorem CelLab.prep {s s' : GenSf TM} {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    {o : Nat} (h : CelLab s o) (hK : (HoonMap.get s.g.blocks o).isSome = true → OpsCel (K o)) : CelLab s' o := by
  intro b' hg
  rw [hbl] at hg
  cases h0 : HoonMap.get s.g.blocks o with
  | none => rw [h0] at hg; cases hg
  | some b0 =>
    rw [h0] at hg
    cases hg
    exact (hK (by rw [h0]; rfl)).append (h b0 h0)

/-! ## 4. (K) -/

theorem CelKeep.refl (s : GenSf TM) : CelKeep s s := fun _ _ h => h

theorem CelKeep.trans {sa sm sb : GenSf TM} (h1 : CelKeep sa sm) (h2 : CelKeep sm sb) (hbo : sa.g.bo ≤ sm.g.bo) :
    CelKeep sa sb :=
  fun o ho h => h2 o (Nat.lt_of_lt_of_le ho hbo) (h1 o ho h)

/-- A step that changes no block. -/
theorem CelKeep.same {s s' : GenSf TM} (e : s'.g.blocks = s.g.blocks) : CelKeep s s' :=
  fun _ _ h => h.same e

theorem CelKeep.emitS (s : GenSf TM) (b : Blob) : CelKeep s (RunSpec.emitS s b) :=
  fun _ ho h => h.emitS_old ho b

/-- **The one step lemma of (K)**: an old label that is a block behind the step holds a body that is guarded, or
ops that are guarded among themselves in front of the body it held (a block kept, ops put in front, the half of a
block that `+meet-lax` cuts that keeps no op). -/
theorem CelKeep.step {s s' : GenSf TM}
    (hb : ∀ o b', o < s.g.bo → HoonMap.get s'.g.blocks o = some b' →
      OpsCel b'.body ∨ ∃ K b0, HoonMap.get s.g.blocks o = some b0 ∧ b'.body = K ++ b0.body ∧ OpsCel K) :
    CelKeep s s' := by
  intro o ho h b' hg
  rcases hb o b' ho hg with hc | ⟨K, b0, h0, e, hK⟩
  · exact hc
  · rw [e]
    exact hK.append (h b0 h0)

/-- A step in the shape of `StOK_grow`: the old labels hold what they held. -/
theorem CelKeep.fresh {s s' : GenSf TM}
    (hb : ∀ o b', o < s.g.bo → HoonMap.get s'.g.blocks o = some b' → HoonMap.get s.g.blocks o = some b') :
    CelKeep s s' :=
  CelKeep.step fun o b' ho hg => Or.inr ⟨[], b', hb o b' ho hg, rfl, opsCel_nil⟩

/-- Ops that are guarded among themselves put in front of the blocks (`Prep.blocks`, with the clause (CEL) of
`Wk` / `WkS`). -/
theorem CelKeep.prep {s s' : GenSf TM} {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → OpsCel (K o)) : CelKeep s s' :=
  fun o _ h => h.prep hbl (hK o)

/-- (K) reads one label. -/
theorem CelKeep.lab {sa sb : GenSf TM} (h : CelKeep sa sb) {o : Nat} (ho : o < sa.g.bo) (hc : CelLab sa o) :
    CelLab sb o := h o ho hc

/-! ## 4b. (PAR-KEEP) -/

theorem NoPar.none {s : GenSf TM} {o : Nat} (h : HoonMap.get s.g.blocks o = none) : NoPar s o :=
  fun b hb => by rw [h] at hb; cases hb

theorem NoPar.of_get {s : GenSf TM} {o : Nat} {b : Blob} (h : HoonMap.get s.g.blocks o = some b)
    (hc : b.par = []) : NoPar s o :=
  fun b' hb => by rw [h] at hb; cases hb; exact hc

theorem NoPar.of_ge {s : GenSf TM}
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo)
    {o : Nat} (ho : s.g.bo ≤ o) : NoPar s o :=
  fun b hb => absurd (hl o b hb).1 (Nat.not_lt.2 ho)

theorem NoPar.of_sofp {s : GenSf TM} (hok : StOK s) {l : Nat} (h : (HoonMap.get s.sofp l).isSome = true) :
    NoPar s l := by
  cases hp : HoonMap.get s.sofp l with
  | none => rw [hp] at h; cases h
  | some p => exact NoPar.none (hok.soft.lab l p hp).2

theorem NoPar.same {s s' : GenSf TM} {o : Nat} (h : NoPar s o) (e : s'.g.blocks = s.g.blocks) : NoPar s' o :=
  fun b hb => h b (by rw [← e]; exact hb)

/-- Over `+emit`, an old label. -/
theorem NoPar.emitS_old {s : GenSf TM} {o : Nat} (h : NoPar s o) (ho : o < s.g.bo) (b : Blob) :
    NoPar (RunSpec.emitS s b) o := by
  intro b' hg
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  rw [if_neg (Nat.ne_of_lt ho)] at hg
  exact h b' hg

/-- The block that `+emit` has just written, when it has no parameter. -/
theorem NoPar.emitS_new (s : GenSf TM) {b : Blob} (hb : b.par = []) : NoPar (RunSpec.emitS s b) s.g.bo := by
  intro b' hg
  simp only [RunSpec.emitS, HoonMap.get_put, if_true] at hg
  cases hg
  exact hb

/-- Ops put in front of the blocks (`Prep.blocks`). -/
theorem NoPar.prep {s s' : GenSf TM} {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    {o : Nat} (h : NoPar s o) : NoPar s' o := by
  intro b' hg
  rw [hbl] at hg
  cases h0 : HoonMap.get s.g.blocks o with
  | none => rw [h0] at hg; cases hg
  | some b0 =>
    rw [h0] at hg
    cases hg
    exact h b0 h0

theorem ParKeep.refl (s : GenSf TM) : ParKeep s s := fun _ _ h => h

theorem ParKeep.trans {sa sm sb : GenSf TM} (h1 : ParKeep sa sm) (h2 : ParKeep sm sb) (hbo : sa.g.bo ≤ sm.g.bo) :
    ParKeep sa sb :=
  fun o ho h => h2 o (Nat.lt_of_lt_of_le ho hbo) (h1 o ho h)

/-- A step that changes no block. -/
theorem ParKeep.same {s s' : GenSf TM} (e : s'.g.blocks = s.g.blocks) : ParKeep s s' :=
  fun _ _ h => h.same e

theorem ParKeep.emitS (s : GenSf TM) (b : Blob) : ParKeep s (RunSpec.emitS s b) :=
  fun _ ho h => h.emitS_old ho b

/-- **The one step lemma of (PAR-KEEP)**: an old label that is a block behind the step holds a block without
parameters, or a block with the parameters of the block it held. -/
theorem ParKeep.step {s s' : GenSf TM}
    (hb : ∀ o b', o < s.g.bo → HoonMap.get s'.g.blocks o = some b' →
      b'.par = [] ∨ ∃ b0, HoonMap.get s.g.blocks o = some b0 ∧ b'.par = b0.par) :
    ParKeep s s' := by
  intro o ho h b' hg
  rcases hb o b' ho hg with hc | ⟨b0, h0, e⟩
  · exact hc
  · rw [e]
    exact h b0 h0

/-- The old labels hold what they held. -/
theorem ParKeep.fresh {s s' : GenSf TM}
    (hb : ∀ o b', o < s.g.bo → HoonMap.get s'.g.blocks o = some b' → HoonMap.get s.g.blocks o = some b') :
    ParKeep s s' :=
  ParKeep.step fun o b' ho hg => Or.inr ⟨b', hb o b' ho hg, rfl⟩

/-- Ops put in front of the blocks (`Prep.blocks`). -/
theorem ParKeep.prep {s s' : GenSf TM} {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩) : ParKeep s s' :=
  fun _ _ h => h.prep hbl

theorem ParKeep.lab {sa sb : GenSf TM} (h : ParKeep sa sb) {o : Nat} (ho : o < sa.g.bo) (hc : NoPar sa o) :
    NoPar sb o := h o ho hc

/-- A step that leaves every old label as it was (blocks under fresh labels only). -/
theorem ParKeep.ofOld {s s' : GenSf TM}
    (hb : ∀ o, o < s.g.bo → HoonMap.get s'.g.blocks o = HoonMap.get s.g.blocks o) : ParKeep s s' :=
  ParKeep.fresh fun o b' ho hg => by rw [← hb o ho]; exact hg

/-- (PAR-KEEP) of a site that only emits blocks (and takes registers): the old labels are as they were. -/
macro "par_keep" : tactic => `(tactic| first
  | exact ParKeep.refl _
  | exact ParKeep.same rfl
  | exact ParKeep.emitS _ _
  | exact ParKeep.ofOld (fun o ho => by
      simp only [RunSpec.emitS, HoonMap.get_put]
      repeat (rw [if_neg (by omega)])))

/-! ## 5. (G) -/

/-- **(G) of a goal in a later state**, by (K): the target and the entries are old labels. -/
theorem CelG.keep {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} (G : CelG sa laz th) (hK : CelKeep sa sb)
    (hP : ParKeep sa sb)
    (hth : th.there < sa.g.bo) (hent : ∀ q ∈ entries (A 0) laz whole, q.o < sa.g.bo) : CelG sb laz th :=
  ⟨hK _ hth G.thC, fun q hq => hK _ (hent q hq) (G.entC q hq), fun q hq => hP _ (hent q hq) (G.entP q hq)⟩

theorem CelG.same {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (G : CelG s laz th)
    (e : s'.g.blocks = s.g.blocks) : CelG s' laz th :=
  ⟨G.thC.same e, fun q hq => (G.entC q hq).same e, fun q hq => (G.entP q hq).same e⟩

/-- (G) of a need without entries. -/
theorem CelG.ofSure {s : GenSf TM} (sur : Sure LS) {th : Jmp} (h : CelLab s th.there) :
    CelG s (Lazy.ofSure sur) th :=
  ⟨h, fun q hq => (by cases hq), fun q hq => (by cases hq)⟩

/-! ## 6. (M) -/

/-- A state all of whose blocks are guarded. -/
theorem MonoC.ofCel {s : GenSf TM} (h : ∀ o, CelLab s o) : MonoC s := fun o b hb => Or.inl (h o b hb)

/-- A state with no block. -/
theorem MonoC.empty {s : GenSf TM} (h : ∀ o, HoonMap.get s.g.blocks o = none) : MonoC s :=
  MonoC.ofCel fun o => CelLab.none (h o)

/-- A block that is no block of `+mono-try-call` is guarded. -/
theorem MonoC.celLab {s : GenSf TM} (h : MonoC s) {o : Nat}
    (hn : ∀ b, HoonMap.get s.g.blocks o = some b → ¬ MonoAt s o b) : CelLab s o :=
  fun b hb => (h o b hb).resolve_right (hn b hb)

/-- **THE ONE STEP LEMMA OF (M).**  Every block of the new state is a block of the old state as it was, or its
body is guarded and it ends as an old block ends (ops put in front; the half of a cut block that keeps the old
terminator) or jumps only to labels whose blocks are guarded.  The register of an old block of `+mono-try-call`
stays no proxy (`hc`: `+proxy` names the fresh register, `StOK.uses`). -/
theorem MonoC.step {s s' : GenSf TM} (h : MonoC s)
    (hc : ∀ o b r, HoonMap.get s.g.blocks o = some b → r ∈ b.body.flatMap Opt.poleRegs →
      HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b →
      HoonMap.get s.g.blocks o = some b ∨
      (OpsCel b.body ∧ ((∃ o0 b0, HoonMap.get s.g.blocks o0 = some b0 ∧ b.fin = b0.fin) ∨
        ∀ t ∈ finTargets b.fin, CelLab s' t))) : MonoC s' := by
  intro o b hg
  rcases hb o b hg with hold | ⟨hcel, -⟩
  · rcases h o b hold with hcel | ⟨hpar, r, hm, hw, hrn, hedge⟩
    · exact Or.inl hcel
    · refine Or.inr ⟨hpar, r, hm, hw, hc o b r hold hm.reads hrn, fun o' b' j hb' hj hjo => ?_⟩
      rcases hb o' b' hb' with hold' | ⟨-, ⟨o0, b0, h0, ef⟩ | ht⟩
      · exact hedge o' b' j hold' hj hjo
      · rw [ef] at hj ⊢
        exact hedge o0 b0 j h0 hj hjo
      · exact absurd (ht j.there (getJmps_there hj) b (by rw [hjo]; exact hg)) hm.not_opsCel
  · exact Or.inl hcel

/-- The same for a step that writes no proxy. -/
theorem MonoC.stepE {s s' : GenSf TM} (h : MonoC s) (ec : s'.g.cond = s.g.cond)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b →
      HoonMap.get s.g.blocks o = some b ∨
      (OpsCel b.body ∧ ((∃ o0 b0, HoonMap.get s.g.blocks o0 = some b0 ∧ b.fin = b0.fin) ∨
        ∀ t ∈ finTargets b.fin, CelLab s' t))) : MonoC s' :=
  h.step (fun _ _ _ _ _ hr => by rw [ec]; exact hr) hb

/-- A step that changes no block and no proxy. -/
theorem MonoC.same {s s' : GenSf TM} (h : MonoC s) (eb : s'.g.blocks = s.g.blocks) (ec : s'.g.cond = s.g.cond) :
    MonoC s' :=
  h.stepE ec fun o b hg => Or.inl (by rw [← eb]; exact hg)

/-- **The step of `+emit`**: a block whose body is guarded and whose targets are labels of guarded blocks. -/
theorem MonoC.emitS {s : GenSf TM} (h : MonoC s) {b : Blob} (hc : OpsCel b.body)
    (ht : ∀ t ∈ finTargets b.fin, CelLab s t) : MonoC (RunSpec.emitS s b) := by
  refine h.stepE rfl fun o b' hg => ?_
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · cases hg
    exact Or.inr ⟨hc, Or.inr fun t htt => (ht t htt).emitS (fun _ => hc)⟩
  · exact Or.inl hg

/-- `+emit` of a block whose ops hold no `%hed` / `%tal`. -/
theorem MonoC.emitS_noSplit {s : GenSf TM} (h : MonoC s) {b : Blob} (hc : ∀ p ∈ b.body, splitOf p = none)
    (ht : ∀ t ∈ finTargets b.fin, CelLab s t) : MonoC (RunSpec.emitS s b) :=
  h.emitS (OpsCel.of_noSplit hc) ht

/-- **Ops put in front of blocks** (`Prep.blocks`): where ops are put, they are guarded among themselves and the
block is guarded. -/
theorem MonoC.prep {s s' : GenSf TM} (h : MonoC s)
    (hc : ∀ o b r, HoonMap.get s.g.blocks o = some b → r ∈ b.body.flatMap Opt.poleRegs →
      HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none)
    {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o b, HoonMap.get s.g.blocks o = some b → K o = [] ∨ (OpsCel (K o) ∧ OpsCel b.body)) : MonoC s' := by
  refine h.step hc fun o b' hg => ?_
  rw [hbl] at hg
  cases h0 : HoonMap.get s.g.blocks o with
  | none => rw [h0] at hg; cases hg
  | some b0 =>
    rw [h0] at hg
    cases hg
    rcases hK o b0 h0 with e | ⟨hk, hb0⟩
    · rw [e]
      exact Or.inl rfl
    · exact Or.inr ⟨hk.append hb0, Or.inl ⟨o, b0, h0, rfl⟩⟩

/-- **The step of `+proxy`**: the next register becomes a proxy; the register of a block of `+mono-try-call` is
below `re-gen` (`StOK.uses`). -/
theorem MonoC.proxy {s s' : GenSf TM} (h : MonoC s) (eb : s'.g.blocks = s.g.blocks) {r : Nat} {tag : List Nat}
    (ec : s'.g.cond = HoonMap.put s.g.cond s.g.re (r, tag))
    (hu : ∀ o b, HoonMap.get s.g.blocks o = some b →
      ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s.g.re) : MonoC s' := by
  refine h.step (fun o b x hb hx hn => ?_) fun o b hg => Or.inl (by rw [← eb]; exact hg)
  rw [ec, HoonMap.get_put, if_neg (by have := hu o b hb x (List.mem_append_left _ hx); omega)]
  exact hn

/-- **The body block of a step of `+mono-try-call`**: `[~ M %hop oh]` with `M` a mono body of `r`, under the
fresh label; `oh` is an old label whose block is guarded.  Nothing jumps to the new block yet. -/
theorem MonoC.emitMono {s : GenSf TM} (h : MonoC s)
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo)
    {r oh : Nat} {M : List Pole} (hM : MonoBodyAt r M) (hw : ∀ q ∈ M, Opt.aliasDst q ≠ some r)
    (hr : HoonMap.get s.g.cond r = none) (hoh : CelLab s oh) (hlt : oh < s.g.bo) :
    MonoC (RunSpec.emitS s ⟨[], M, Termin.hop (jmp0 oh)⟩) := by
  have new : ∀ o' b' j, HoonMap.get (RunSpec.emitS s ⟨[], M, Termin.hop (jmp0 oh)⟩).g.blocks o' = some b' →
      j ∈ Opt.getJmps b'.fin → j.there < s.g.bo ∧
        (HoonMap.get s.g.blocks o' = some b' ∨ j.there = oh) := by
    intro o' b' j hb' hj
    simp only [RunSpec.emitS, HoonMap.get_put] at hb'
    split at hb'
    · cases hb'
      simp only [Opt.getJmps, List.mem_singleton] at hj
      subst hj
      exact ⟨hlt, Or.inr rfl⟩
    · exact ⟨(hl o' b' hb').2 _ (getJmps_there hj), Or.inl hb'⟩
  intro o b hg
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · rename_i e
    cases hg
    refine Or.inr ⟨rfl, r, hM, hw, hr, fun o' b' j hb' hj hjo => ?_⟩
    have := (new o' b' j hb' hj).1
    omega
  · rcases h o b hg with hcel | ⟨hpar, r0, hm, hw0, hrn, hedge⟩
    · exact Or.inl hcel
    · refine Or.inr ⟨hpar, r0, hm, hw0, hrn, fun o' b' j hb' hj hjo => ?_⟩
      rcases (new o' b' j hb' hj).2 with hold | e
      · exact hedge o' b' j hold hj hjo
      · exact absurd (hoh b (by rw [← e, hjo]; exact hg)) hm.not_opsCel

/-- **The test block of a step of `+mono-try-call`**: `[~ ~ %clq r os fail]` under the fresh label, where the
block at `os` is guarded or has a mono body of `r`, and `fail` is another label, whose block is guarded. -/
theorem MonoC.emitClq {s : GenSf TM} (h : MonoC s)
    {r os fail : Nat} (hos : ∀ b, HoonMap.get s.g.blocks os = some b → OpsCel b.body ∨ MonoBodyAt r b.body)
    (hne : fail ≠ os) (hf : CelLab s fail) :
    MonoC (RunSpec.emitS s ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩) := by
  intro o b hg
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · cases hg
    exact Or.inl opsCel_nil
  · rcases h o b hg with hcel | ⟨hpar, r0, hm, hw0, hrn, hedge⟩
    · exact Or.inl hcel
    · refine Or.inr ⟨hpar, r0, hm, hw0, hrn, fun o' b' j hb' hj hjo => ?_⟩
      simp only [RunSpec.emitS, HoonMap.get_put] at hb'
      split at hb'
      · cases hb'
        simp only [Opt.getJmps, List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl
        · have e : os = o := hjo
          subst e
          have er : r0 = r := ((hos b hg).resolve_left hm.not_opsCel).inj hm
          subst er
          exact ⟨jmp0 os, jmp0 fail, rfl, hne⟩
        · have e : fail = o := hjo
          subst e
          exact absurd (hf b hg) hm.not_opsCel
      · exact hedge o' b' j hb' hj hjo

/-- **THE WRITER: the two blocks of a step of `+mono-try-call`** (`monoTryLoop`, `CompDirectM.lean` 64 to 73):
the body block `[~ M %hop oh]` and the test `[~ ~ %clq r os fail]` over it.  `oh` and `fail` are old labels whose
blocks are guarded, `r` is no proxy and no op of `M` writes it. -/
theorem MonoC.emitTry {s : GenSf TM} (h : MonoC s)
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo)
    {r oh fail : Nat} {M : List Pole} (hM : MonoBodyAt r M) (hw : ∀ q ∈ M, Opt.aliasDst q ≠ some r)
    (hr : HoonMap.get s.g.cond r = none) (hoh : CelLab s oh) (hlt : oh < s.g.bo)
    (hf : CelLab s fail) (hfl : fail < s.g.bo) :
    MonoC (RunSpec.emitS (RunSpec.emitS s ⟨[], M, Termin.hop (jmp0 oh)⟩) ⟨[], [], Termin.clq r (jmp0 s.g.bo) (jmp0 fail)⟩) := by
  refine (h.emitMono hl hM hw hr hoh hlt).emitClq (fun b hb => ?_) (Nat.ne_of_lt hfl) (hf.emitS_old hfl _)
  simp only [RunSpec.emitS, HoonMap.get_put, if_true] at hb
  cases hb
  exact Or.inr hM

/-- The default evidence of an emit lemma of `BlkShape` (`RunBlkShape.lean`) that the body of the new block is
guarded: no op, or no `%hed` / `%tal` among the ops. -/
macro "ops_celO" : tactic => `(tactic| first
  | exact opsCel_nil
  | exact OpsCel.of_noSplit (by simp [splitOf]))

/-- A step that leaves every old label as it was (blocks under fresh labels only). -/
theorem CelKeep.ofOld {s s' : GenSf TM}
    (hb : ∀ o, o < s.g.bo → HoonMap.get s'.g.blocks o = HoonMap.get s.g.blocks o) : CelKeep s s' :=
  CelKeep.fresh fun o b' ho hg => by rw [← hb o ho]; exact hg

/-- (K) of a site that only emits blocks (and takes registers): the old labels are as they were. -/
macro "cel_keep" : tactic => `(tactic| first
  | exact CelKeep.refl _
  | exact CelKeep.same rfl
  | exact CelKeep.emitS _ _
  | exact CelKeep.ofOld (fun o ho => by
      simp only [RunSpec.emitS, HoonMap.get_put]
      repeat (rw [if_neg (by omega)])))

/-- (G) of what a site hands back when it is a block just emitted with a sure need: the body of the block is
guarded (no op, or no `%hed` / `%tal`). -/
macro "cel_new" : tactic => `(tactic| exact CelG.ofSure _ (CelLab.emitS_new _ (by ops_celO)))

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.MonoC.step
#print axioms Formalization.SkaModel.RunSpec.MonoC.emitS
#print axioms Formalization.SkaModel.RunSpec.MonoC.prep
#print axioms Formalization.SkaModel.RunSpec.MonoC.proxy
#print axioms Formalization.SkaModel.RunSpec.MonoC.emitTry
#print axioms Formalization.SkaModel.RunSpec.CelKeep.step
#print axioms Formalization.SkaModel.RunSpec.CelKeep.prep
#print axioms Formalization.SkaModel.RunSpec.CelG.keep
#print axioms Formalization.SkaModel.RunSpec.ParKeep.step
#print axioms Formalization.SkaModel.RunSpec.ParKeep.prep
