import lemmas.RunS.RunVwComb

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view clauses of a half: the rider form (track V, run four, 2026-12-23)

The walk's law keeps, at every pair site, the step that makes a block reading two needs as a law toward ONE of
them (a "half": `+split` with one of its halves, the call block of `%2` with the need of the formula alone), and
the other need rides.  The clause (LIVE-REL) says "what is live at the block handed back is in the need handed
back", so it is false of a half (the instance: `+split-need` at `%this`, Hoon 6572 to 6576, the block
`[~ [%con h t r]~ %hop th]` kept toward `this h` alone: `t` is live at it).  Ruled 2026-12-23 20:08: a half has
its own type `PostNH` without the field, and the view clauses of a half are stated in THE RIDER FORM, here.

* **`VwG sa sb Ea ta ga Eb tb gb`**: the three clauses between two SIDES.  A side is a list of entries, a target
  and a list of sure registers.  `VwN sa sb laz th nex` is `VwG` between the side of `laz` at `th` and the side
  of `nex` (`VwN.toG`, `VwG.toN`).  The rider form of a half that hands back `nq` with the rider `(R, Xr)` is
  `VwG sa sb laz.ents th.there (sure laz) (nq.laz.ents ++ R) nq.th.there (sure nq ++ Xr)`; the form of `+copy`
  has the two needs on the side before.
* **`VwG.then`**: two steps in a row.
* **`VwG.frame`**: a step with a rider beside it (the instance `F := R ++ F`, `X := Xr ++ X` of its own text).
* `VwG.congrB`: the side behind up to the order of its entries and of its sure registers (`Sim`, `viewE_sim`:
  two views of the same state whose entry lists have the same members have the same jumps and definitions).
* **`VwG.rideThen`**: a half, then a whole call toward the half's need (`PostNH.then`): the rider form of the
  composition.
* **`VwN.pairTail`**: the rider form of what came before, the second sub-call toward the rider with the first
  need riding, and `+copy`: the clauses of the whole pair.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. Two graphs with the same jumps -/

/-- Every block of `G'` stands at the label of a block of `G` with the same end, and defines nothing that the
block of `G` does not define. -/
def Sim (G G' : BG) : Prop :=
  ∀ k b', G' k = some b' → ∃ b, G k = some b ∧ b.fin = b'.fin ∧ ∀ r ∈ blockDefs b', r ∈ blockDefs b

theorem Sim.gFrom {G G' : BG} (h : Sim G G') {x z : Nat} (hg : GFrom G' x z) : GFrom G x z :=
  gFrom_congr (fun k b' hb' => by
    obtain ⟨b, hb, hf, _⟩ := h k b' hb'
    exact ⟨b, hb, fun j hj => ⟨j, by rw [hf]; exact hj, rfl⟩⟩) hg

theorem Sim.defB {G G' : BG} (h : Sim G G') {x r : Nat} (hd : DefB G' x r) : DefB G x r := by
  obtain ⟨z, bz, hg, hz, hr⟩ := hd
  obtain ⟨b, hb, _, hdd⟩ := h z bz hz
  exact ⟨z, b, h.gFrom hg, hb, hdd r hr⟩

theorem Sim.argND {G G' : BG} (h : Sim G G') (h0 : ArgND G) : ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨b, hb, hf, _⟩ := h y b' hb'
  exact h0 y b j hb (by rw [hf]; exact hj) r hr (h.defB hd)

theorem Sim.argNS {G G' : BG} (h : Sim G G') {t : Nat} {s : List Nat} (h0 : ArgNS G t s) : ArgNS G' t s := by
  intro y b' j hb' hj r hr hg
  obtain ⟨b, hb, hf, _⟩ := h y b' hb'
  exact h0 y b j hb (by rw [hf]; exact hj) r hr (h.gFrom hg)

theorem Sim.srcND {G G' : BG} (h : Sim G G') {s : GenSf TM} (h0 : SrcNDv G s) : SrcNDv G' s :=
  fun o c hc q hq hd => h0 o c hc q hq (h.defB hd)

theorem Sim.srcNS {G G' : BG} (h : Sim G G') {s : GenSf TM} {t : Nat} {g : List Nat} (h0 : SrcNS G s t g) :
    SrcNS G' s t g := fun o c hc q hq hf => h0 o c hc q hq (h.gFrom hf)

theorem Sim.entFar {G G' : BG} (h : Sim G G') {s : GenSf TM} {E : List (LazyEnt LS)} {t : Nat}
    (h0 : EntFar G s E t) : EntFar G' s E t := fun e he p hp hf => h0 e he p hp (h.gFrom hf)

theorem ArgNS.mono {G : BG} {t : Nat} {s s' : List Nat} (h0 : ArgNS G t s) (hs : ∀ r ∈ s', r ∈ s) :
    ArgNS G t s' :=
  fun y b j hb hj r hr hg hm => h0 y b j hb hj r hr hg (hs r hm)

/-- The view of a state for a list of entries, against the view of the same state for a list that has them all:
the same jumps, no more definitions. -/
theorem viewE_sim {ents ents' : List (LazyEnt LS)} {s : GenSf TM} (hE : ∀ e ∈ ents', e ∈ ents) :
    Sim (viewE ents s) (viewE ents' s) := by
  intro k b' hb'
  by_cases hk : k = 0
  · rw [hk, viewE_zero] at hb'; cases hb'
  · rw [viewE_ne ents' s hk] at hb'
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hb'; cases hb'
    | some b =>
      rw [hraw] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb'
      subst hb'
      have ho : ∀ x, x ∈ entOwnL ents' s k → x ∈ entOwnL ents s k := fun x hx => by
        obtain ⟨e, he, a⟩ := mem_entOwnL.1 hx
        exact mem_entOwnL.2 ⟨e, hE e he, a⟩
      have hs : ∀ x, x ∈ entSoftL ents' s k → x ∈ entSoftL ents s k := fun x hx => by
        obtain ⟨e, he, a⟩ := mem_entSoftL.1 hx
        exact mem_entSoftL.2 ⟨e, hE e he, a⟩
      refine ⟨⟨b.par.map (unproxy s.g.cond),
        fillOps (entOwnL ents s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL ents s k), renFin (unproxy s.g.cond) b.fin⟩,
        by rw [viewE_ne ents s hk, hraw]; rfl, rfl, fun r hr => ?_⟩
      simp only [blockDefs, List.mem_append, List.filterMap_append, fillOps_dst] at hr ⊢
      rcases hr with h | (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl (ho r h)))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (hs r h))

/-- What is live in the view for a list of entries is live in the view for a list with fewer entries. -/
theorem Live.viewE_sub {ents ents' : List (LazyEnt LS)} {s : GenSf TM} (hE : ∀ e ∈ ents, e ∈ ents')
    {k r : Nat} (h : Live (viewE ents' s) k r) : Live (viewE ents s) k r :=
  Live.viewE_ents rfl rfl rfl
    (fun k x hx => by
      obtain ⟨e, he, a⟩ := mem_entOwnL.1 hx
      exact mem_entOwnL.2 ⟨e, hE e he, a⟩)
    (fun k x hx => by
      obtain ⟨e, he, a⟩ := mem_entSoftL.1 hx
      exact Or.inr (mem_entSoftL.2 ⟨e, hE e he, a⟩)) h

/-- (LIVE-REL) with more sure registers on both sides. -/
theorem LiveRel.wide {Ga Gb : BG} {H gs H' s' : List Nat} (h : LiveRel Ga Gb H gs H' s') (X : List Nat) :
    LiveRel Ga Gb H (gs ++ X) H' (s' ++ X) := by
  intro h' hh' r hr
  rcases h h' hh' r hr with a | ⟨hn, a⟩
  · exact Or.inl (List.mem_append_left _ a)
  · by_cases hx : r ∈ X
    · exact Or.inl (List.mem_append_right _ hx)
    · exact Or.inr ⟨fun hm => (List.mem_append.1 hm).elim hn hx, a⟩

/-! ## 2. The form between two sides -/

theorem mem_sideRegs {E : List (LazyEnt LS)} {g : List Nat} {r : Nat} :
    r ∈ sideRegs E g ↔ r ∈ g ∨ ∃ e ∈ E, r ∈ flattenNeed e.sure.ned := by
  simp [sideRegs, List.mem_flatMap]

theorem mem_sideRegs_nil {g : List Nat} {r : Nat} : r ∈ sideRegs ([] : List (LazyEnt LS)) g ↔ r ∈ g := by
  simp [sideRegs]

theorem mem_sideRegs_lazy {laz : Lazy LS} {r : Nat} :
    r ∈ sideRegs laz.ents (flattenNeed laz.sure.ned) ↔ r ∈ lazyRegs laz := by
  rw [mem_sideRegs, mem_lazyRegs]
  constructor
  · rintro (h | ⟨e, he, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hr⟩
  · rintro (h | ⟨q, hq, hr⟩)
    · exact Or.inl h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact Or.inr ⟨e, he, hr⟩

theorem mem_sideRegs_app {E1 E2 : List (LazyEnt LS)} {g1 g2 : List Nat} {r : Nat} :
    r ∈ sideRegs (E1 ++ E2) (g1 ++ g2) ↔ r ∈ sideRegs E1 g1 ∨ r ∈ sideRegs E2 g2 := by
  simp only [mem_sideRegs, List.mem_append]
  constructor
  · rintro ((h | h) | ⟨e, he | he, hr⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨e, he, hr⟩)
    · exact Or.inr (Or.inr ⟨e, he, hr⟩)
  · rintro ((h | ⟨e, he, hr⟩) | (h | ⟨e, he, hr⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨e, Or.inl he, hr⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨e, Or.inr he, hr⟩

/-- The clauses of a whole call are the form between the side of the goal's need and the side of the need
handed back. -/
theorem VwN.toG {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS} (h : VwN sa sb laz th nex) :
    VwG sa sb laz.ents th.there (flattenNeed laz.sure.ned) nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned) :=
  ⟨fun F hF hA => h.live F hF hA,
    fun F X hF hA hFr hX hND hNS => h.arg F X hF hA hFr
      (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (mem_sideRegs_lazy.2 hm)⟩) hND hNS,
    fun F X hF hA hFr hX h0 => h.src F X hF hA
      (fun e he r hr => ⟨(hFr e he r hr).1, fun hm => (hFr e he r hr).2 (mem_sideRegs_lazy.2 hm)⟩)
      (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (mem_sideRegs_lazy.2 hm)⟩) h0⟩

theorem VwG.toN {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS}
    (h : VwG sa sb laz.ents th.there (flattenNeed laz.sure.ned) nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned)) : VwN sa sb laz th nex :=
  ⟨fun F hF hA => h.live F hF hA,
    fun F X hF hA hFr hX hND hNS => h.arg F X hF hA hFr
      (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (mem_sideRegs_lazy.1 hm)⟩) hND hNS,
    fun F X hF hA hFr hX h0 => h.src F X hF hA
      (fun e he r hr => ⟨(hFr e he r hr).1, fun hm => (hFr e he r hr).2 (mem_sideRegs_lazy.1 hm)⟩)
      (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (mem_sideRegs_lazy.1 hm)⟩) h0⟩

/-- **`+emit` of one block whose jumps pass no argument, between two sides with the same entries** (the form of
the blocks of a `CallExt` that a pair tail takes from its caller; `E = []` there): from the state `s1`, whose
view is the view of `s0` (`s0` is `s1`, or `s1` with `re-gen` grown), to `emitS s0 b`.  The side before is the
target `t` of the block with the registers `gs`; the side behind is the new label with the registers `sr`: every
register that the block reads before it defines it is of `sr`, and so is a register of `gs` that the block does
not define.  (`sr` holds the need handed back AND the need that rides.)  The entries `E` ride: they are at old
labels.  (`VwG.emitHop` of `RunVwCopy.lean` is the instance of the block `[~ ~ %hop th]`.) -/
theorem VwG.emit {s1 s0 : GenSf TM} {b : Blob} {E : List (LazyEnt LS)} {t : Nat} {gs sr : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hself : ∀ x ∈ finTargets b.fin, x < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ sr)
    (htgt : ∀ x ∈ finTargets b.fin, x = t)
    (hdef : ∀ r ∈ gs, r ∉ blockDefs (renBlob (unproxy s0.g.cond) b) → r ∈ sr)
    (hE : ∀ e ∈ E, e.o < s1.g.bo := by intro e he; cases he) :
    VwG s1 (emitS s0 b) E t gs E s0.g.bo sr := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := [t]) (gs := gs) (sr := sr) (F := E ++ F) hbl hc hso hsp
      hbo hok0 h0 (fun e he => (List.mem_append.1 he).elim (hE e) (hF e)) hself hargs hread
      (fun x hx => List.mem_singleton.2 (htgt x hx)) hdef
  exact ⟨fun F hF _ => (K F hF).1, fun F X hF _ _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ _ hS => ⟨(K F hF).2.2.2.1 hS.1, (K F hF).2.2.2.2 _ _⟩⟩

/-- **`+emit` of one block that jumps nowhere** (`%bom`, `%don`: `finTargets b.fin = []`), from ANY side before
(the target `t` and the registers `gs` are not read: nothing of the side before is live behind the block): the
side behind is the new label with the registers `sr` that the block reads before it defines them.  The binders
of `VwG.emit` without `hself`, `htgt`, `hdef` (track V, run six, 2026-12-24; asked by W for the `%bom` block of
collapse at a cell / `%both` head). -/
theorem VwG.emitFin {s1 s0 : GenSf TM} {b : Blob} {E : List (LazyEnt LS)} {t : Nat} {gs sr : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ sr)
    (hfin : finTargets b.fin = [])
    (hE : ∀ e ∈ E, e.o < s1.g.bo := by intro e he; cases he) :
    VwG s1 (emitS s0 b) E t gs E s0.g.bo sr := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := []) (gs := []) (sr := sr) (F := E ++ F) hbl hc hso hsp
      hbo hok0 h0 (fun e he => (List.mem_append.1 he).elim (hE e) (hF e))
      (fun x hx => by rw [hfin] at hx; cases hx) hargs hread
      (fun x hx => by rw [hfin] at hx; cases hx) (fun r hr => by cases hr)
  refine ⟨fun F hF _ => ?_, fun F X hF _ _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ _ hS => ⟨(K F hF).2.2.2.1 hS.1, (K F hF).2.2.2.2 _ _⟩⟩
  intro h' hh' r hr
  rcases (K F hF).1 h' hh' r hr with a | ⟨_, h, hh, _⟩
  · exact Or.inl a
  · cases hh

/-- **`+emit` of the block `[~ [op]~ %hop out]` of one op that defines `pro`** (the block of `[%2 p q]`, of
`[%12 p q]`: the form of `X` at `two_core`, `twelve_core`), toward a goal with the one register `pro` at the
block `out`: the op names no proxy (`hid`), defines `pro`, and what it reads is of `sr`, the need handed back
and the need that rides. -/
theorem VwG.emitDef {s1 s0 : GenSf TM} {op : Pole} {out pro : Nat} {sr : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (hout : out < s0.g.bo)
    (hid : renPole (unproxy s0.g.cond) op = op) (hdst : aliasDst op = some pro)
    (hrd : ∀ x ∈ aliasReads op, x ∈ sr) :
    VwG s1 (emitS s0 ⟨[], [op], Termin.hop (jmp0 out)⟩) [] out [pro] [] s0.g.bo sr := by
  have hbl' : renBlob (unproxy s0.g.cond) ⟨[], [op], Termin.hop (jmp0 out)⟩ =
      ⟨[], [op], Termin.hop (jmp0 out)⟩ := by
    show (⟨[], [renPole (unproxy s0.g.cond) op], Termin.hop (renJmp (unproxy s0.g.cond) (jmp0 out))⟩ : Blob) = _
    rw [hid]
    rfl
  refine VwG.emit hbl hc hso hsp hbo hok0 (by omega) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp [finTargets, jmp0] at hx
    rw [hx]; exact hout
  · intro j hj
    simp [getJmps, jmp0] at hj
    rw [hj]
  · rw [hbl']
    intro i r hr _ _
    rcases readAt_iff.1 hr with ⟨op', hop, h⟩ | ⟨-, h⟩
    · rcases i with _ | i
      · simp at hop
        subst hop
        exact hrd r h
      · simp at hop
    · simp [finRegs, Opt.jmpRegs, jmp0] at h
  · intro x hx
    simp [finTargets, jmp0] at hx
    exact hx
  · rw [hbl']
    intro r hr hnd
    have e : r = pro := by simpa using hr
    exact absurd (by rw [e]; simp [blockDefs, hdst]) hnd

/-- **Two steps in a row.** -/
theorem VwG.then {sa s1 sb : GenSf TM} {Ea Em Eb : List (LazyEnt LS)} {ta tm tb : Nat} {ga gm gb : List Nat}
    (h1 : VwG sa s1 Ea ta ga Em tm gm) (h2 : VwG s1 sb Em tm gm Eb tb gb)
    (hbo : sa.g.bo ≤ s1.g.bo) (hre : sa.g.re ≤ s1.g.re)
    (hent : ∀ q ∈ Em, sa.g.bo ≤ q.o ∨ ∃ e ∈ Ea, e.o = q.o)
    (hwas : ∀ l, l < sa.g.bo → (HoonMap.get s1.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true)
    (hregs : ∀ r ∈ sideRegs Em gm, sa.g.re ≤ r ∨ r ∈ sideRegs Ea ga) : VwG sa sb Ea ta ga Eb tb gb := by
  have hF1 : ∀ F, FlightOK sa F → FlightOK s1 F := fun F hF => hF.le hbo
  have hA1 : ∀ F, FlightOK sa F → FlightApart sa ⟨Sure.bunt, Ea⟩ F → FlightApart s1 ⟨Sure.bunt, Em⟩ F :=
    fun F hF hA => FlightApart.keep (sb := s1) (nex := ⟨⟨Sure.bunt, Em⟩, jmp0 0⟩) hA hF hent hwas
  refine ⟨fun F hF hA => (h1.live F hF hA).then (h2.live F (hF1 F hF) (hA1 F hF hA)),
    fun F X hF hA hFr hX hND hNS => ?_, fun F X hF hA hFr hX h0 => ?_⟩
  · obtain ⟨a1, a2⟩ := h1.arg F X hF hA hFr hX hND hNS
    refine h2.arg F X (hF1 F hF) (hA1 F hF hA) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, fun hm => ?_⟩) a1 a2
    rcases hregs r hm with h | h
    · have := (hX r hr).1
      omega
    · exact (hX r hr).2 h
  · refine h2.src F X (hF1 F hF) (hA1 F hF hA) (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr).1 hre,
      fun hm => ?_⟩) (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, fun hm => ?_⟩)
      (h1.src F X hF hA hFr hX h0)
    · rcases hregs r hm with h | h
      · have := (hFr e he r hr).1
        omega
      · exact (hFr e he r hr).2 h
    · rcases hregs r hm with h | h
      · have := (hX r hr).1
        omega
      · exact (hX r hr).2 h

/-- **A step with a rider beside it**: the entries `R` and the sure registers `Xr` ride on both sides (the
instance `F := R ++ F`, `X := Xr ++ X` of the step's own clauses).  The rider is old, apart from the registers
of the side before, and none of its entries is at a soft label of an entry of the side before. -/
theorem VwG.frame {sa sb : GenSf TM} {Ea Eb : List (LazyEnt LS)} {ta tb : Nat} {ga gb : List Nat}
    (h : VwG sa sb Ea ta ga Eb tb gb) (R : List (LazyEnt LS)) (Xr : List Nat) (hRo : FlightOK sa R)
    (hRa : FlightApart sa ⟨Sure.bunt, Ea⟩ R)
    (hRr : ∀ e ∈ R, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re ∧ r ∉ sideRegs Ea ga)
    (hXr : ∀ r ∈ Xr, r < sa.g.re ∧ r ∉ sideRegs Ea ga)
    (hRf : ∀ F, EntFar (viewE (Ea ++ (R ++ F)) sa) sa R ta → EntFar (viewE (Eb ++ (R ++ F)) sb) sb R tb) :
    VwG sa sb (Ea ++ R) ta (ga ++ Xr) (Eb ++ R) tb (gb ++ Xr) := by
  have hO : ∀ F, FlightOK sa F → FlightOK sa (R ++ F) := fun F hF e he =>
    (List.mem_append.1 he).elim (hRo e) (hF e)
  have hA : ∀ F, FlightApart sa ⟨Sure.bunt, Ea ++ R⟩ F → FlightApart sa ⟨Sure.bunt, Ea⟩ (R ++ F) :=
    fun F hAF q hq hs e he =>
      (List.mem_append.1 he).elim (hRa q hq hs e) (hAF q (List.mem_append_left _ hq) hs e)
  have hsub : ∀ r, r ∈ sideRegs Ea ga → r ∈ sideRegs (Ea ++ R) (ga ++ Xr) := fun r hr => by
    rcases mem_sideRegs.1 hr with h | ⟨e, he, h⟩
    · exact mem_sideRegs.2 (Or.inl (List.mem_append_left _ h))
    · exact mem_sideRegs.2 (Or.inr ⟨e, List.mem_append_left _ he, h⟩)
  refine ⟨fun F hF hAF => ?_, fun F X hF hAF hFr hX hND hNS => ?_, fun F X hF hAF hFr hX h0 => ?_⟩
  · have a := (h.live (R ++ F) (hO F hF) (hA F hAF)).wide Xr
    simpa only [List.append_assoc] using a
  · have a := h.arg (R ++ F) (Xr ++ X) (hO F hF) (hA F hAF)
      (fun e he r hr => (List.mem_append.1 he).elim (fun h' => (hRr e h' r hr).1) (fun h' => hFr e h' r hr))
      (fun r hr => (List.mem_append.1 hr).elim (hXr r)
        (fun h' => ⟨(hX r h').1, fun hm => (hX r h').2 (hsub r hm)⟩))
      (by simpa only [List.append_assoc] using hND) (by simpa only [List.append_assoc] using hNS)
    simpa only [List.append_assoc] using a
  · have e1 : viewE (Ea ++ R ++ F) sa = viewE (Ea ++ (R ++ F)) sa := by rw [List.append_assoc]
    have e2 : viewE (Eb ++ R ++ F) sb = viewE (Eb ++ (R ++ F)) sb := by rw [List.append_assoc]
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h0
    rw [e1] at p1 p3 p4
    rw [List.append_assoc] at p2 p3
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h.src (R ++ F) (Xr ++ X) (hO F hF) (hA F hAF)
      (fun e he r hr => (List.mem_append.1 he).elim (fun h' => hRr e h' r hr)
        (fun h' => ⟨(hFr e h' r hr).1, fun hm => (hFr e h' r hr).2 (hsub r hm)⟩))
      (fun r hr => (List.mem_append.1 hr).elim (hXr r)
        (fun h' => ⟨(hX r h').1, fun hm => (hX r h').2 (hsub r hm)⟩))
      ⟨⟨p1, p2⟩, p3, p4.sub (fun e he => List.mem_append_left _ he)⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e2]; exact q1
    · rw [List.append_assoc]; exact q2
    · rw [e2, List.append_assoc]; exact q3
    · rw [e2]
      intro e he
      rcases List.mem_append.1 he with h' | h'
      · exact q4 e h'
      · exact hRf F (p4.sub (fun e he => List.mem_append_right _ he)) e h'

/-- **The side behind up to the order** of its entries and of its sure registers. -/
theorem VwG.congrB {sa sb : GenSf TM} {Ea Eb Eb' : List (LazyEnt LS)} {ta tb : Nat} {ga gb gb' : List Nat}
    (h : VwG sa sb Ea ta ga Eb tb gb) (hE : ∀ e, e ∈ Eb' ↔ e ∈ Eb) (hg : ∀ r, r ∈ gb' ↔ r ∈ gb) :
    VwG sa sb Ea ta ga Eb' tb gb' := by
  have h1 : ∀ F : List (LazyEnt LS), ∀ e ∈ Eb ++ F, e ∈ Eb' ++ F := fun F e he =>
    (List.mem_append.1 he).elim (fun a => List.mem_append_left _ ((hE e).2 a)) (List.mem_append_right _)
  have h2 : ∀ F : List (LazyEnt LS), ∀ e ∈ Eb' ++ F, e ∈ Eb ++ F := fun F e he =>
    (List.mem_append.1 he).elim (fun a => List.mem_append_left _ ((hE e).1 a)) (List.mem_append_right _)
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F X hF hA hFr hX h0 => ?_⟩
  · intro h' hh' r hr
    rcases h.live F hF hA h' hh' r (Live.viewE_sub (h1 F) hr) with a | a
    · exact Or.inl ((hg r).2 a)
    · exact Or.inr a
  · obtain ⟨a1, a2⟩ := h.arg F X hF hA hFr hX hND hNS
    exact ⟨(viewE_sim (h2 F)).argND a1, ((viewE_sim (h2 F)).argNS a2).mono (fun r hr =>
      (List.mem_append.1 hr).elim (fun a => List.mem_append_left _ ((hg r).1 a)) (List.mem_append_right _))⟩
  · have a := h.src F X hF hA hFr hX h0
    exact ⟨⟨(viewE_sim (h2 F)).srcND a.1.1, a.1.2.mono (h2 F)⟩,
      ((viewE_sim (h2 F)).srcNS a.2.1).mono (fun r hr =>
        (List.mem_append.1 hr).elim (fun a => List.mem_append_left _ ((hg r).1 a)) (List.mem_append_right _)),
      fun e he => (viewE_sim (h2 F)).entFar a.2.2 e ((hE e).1 he)⟩

/-! ## 3. The two compositions of a pair site -/

/-- **A half, then a whole call toward the half's need** (`PostNH.then`): the half goes from `sa` to `s1`
toward `[laz th]` and hands back `nq` with the rider `(R, Xr)`; the call goes from `s1` toward `nq` and hands
back `nex`.  The composition hands back `nex` with the same rider. -/
theorem VwG.rideThen {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nq nex : NextL LS}
    {R : List (LazyEnt LS)} {Xr : List Nat}
    (h1 : VwG sa s1 laz.ents th.there (flattenNeed laz.sure.ned) (nq.laz.ents ++ R) nq.th.there
      (flattenNeed nq.laz.sure.ned ++ Xr))
    (h2 : VwN s1 sb nq.laz nq.th nex)
    (hbo : sa.g.bo ≤ s1.g.bo) (hre : sa.g.re ≤ s1.g.re)
    (hent : ∀ q ∈ nq.laz.ents, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o)
    (hentR : ∀ q ∈ R, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o)
    (hwas : ∀ l, l < sa.g.bo → (HoonMap.get s1.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true)
    (hregs : ∀ r ∈ lazyRegs nq.laz, sa.g.re ≤ r ∨ r ∈ lazyRegs laz)
    (hregR : ∀ r ∈ sideRegs R Xr, sa.g.re ≤ r ∨ r ∈ lazyRegs laz)
    (hRo : FlightOK s1 R) (hRa : FlightApart s1 nq.laz R)
    (hRr : ∀ r ∈ sideRegs R Xr, r < s1.g.re ∧ r ∉ lazyRegs nq.laz)
    (hRf : ∀ F, EntFar (viewE (nq.laz.ents ++ (R ++ F)) s1) s1 R nq.th.there →
      EntFar (viewE (nex.laz.ents ++ (R ++ F)) sb) sb R nex.th.there) :
    VwG sa sb laz.ents th.there (flattenNeed laz.sure.ned) (nex.laz.ents ++ R) nex.th.there
      (flattenNeed nex.laz.sure.ned ++ Xr) := by
  have B := h2.toG.frame R Xr hRo hRa
    (fun e he r hr => ⟨(hRr r (mem_sideRegs.2 (Or.inr ⟨e, he, hr⟩))).1, fun hm =>
      (hRr r (mem_sideRegs.2 (Or.inr ⟨e, he, hr⟩))).2 (mem_sideRegs_lazy.1 hm)⟩)
    (fun r hr => ⟨(hRr r (mem_sideRegs.2 (Or.inl hr))).1, fun hm =>
      (hRr r (mem_sideRegs.2 (Or.inl hr))).2 (mem_sideRegs_lazy.1 hm)⟩) hRf
  refine h1.then B hbo hre (fun q hq => (List.mem_append.1 hq).elim (hent q) (hentR q)) hwas (fun r hr => ?_)
  rcases mem_sideRegs_app.1 hr with h | h
  · exact (hregs r (mem_sideRegs_lazy.1 h)).imp id mem_sideRegs_lazy.2
  · exact (hregR r h).imp id mem_sideRegs_lazy.2

/-- **The tail of a pair**: what came before went from `s1` to `s5` toward `[lazG thG]` and handed back
`nexFol` with the need `lazP` riding (`hQ`, the rider form); the second sub-call goes from `s5` toward
`[lazP then.nexFol]` with the need of `nexFol` riding and hands back `nexSub`; `+copy` joins `nexSub` and the
need of `nexFol` into `nex` (`hJ`, the form with two needs on the side before).  Together: the clauses of a
whole call toward `[lazG thG]` that hands back `nex`. -/
theorem VwN.pairTail {s1 s5 s6 s7 : GenSf TM} {lazG lazP : Lazy LS} {thG : Jmp} {nexFol nexSub nex : NextL LS}
    (hQ : VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned) (nexFol.laz.ents ++ lazP.ents)
      nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned))
    (hP : VwN s5 s6 lazP nexFol.th nexSub)
    (hJ : VwG s6 s7 (nexSub.laz.ents ++ nexFol.laz.ents) nexSub.th.there
      (flattenNeed nexSub.laz.sure.ned ++ flattenNeed nexFol.laz.sure.ned) nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned))
    (hbo15 : s1.g.bo ≤ s5.g.bo) (hre15 : s1.g.re ≤ s5.g.re)
    (hentF : ∀ q ∈ nexFol.laz.ents, s1.g.bo ≤ q.o ∨ ∃ e ∈ lazG.ents, e.o = q.o)
    (hentP : ∀ q ∈ lazP.ents, s1.g.bo ≤ q.o ∨ ∃ e ∈ lazG.ents, e.o = q.o)
    (hwas15 : ∀ l, l < s1.g.bo → (HoonMap.get s5.sofp l).isSome = true → (HoonMap.get s1.sofp l).isSome = true)
    (hregF : ∀ r ∈ lazyRegs nexFol.laz, s1.g.re ≤ r ∨ r ∈ lazyRegs lazG)
    (hregP : ∀ r ∈ lazyRegs lazP, s1.g.re ≤ r ∨ r ∈ lazyRegs lazG)
    (hFo : FlightOK s5 nexFol.laz.ents) (hFa : FlightApart s5 lazP nexFol.laz.ents)
    (hFr : ∀ r ∈ lazyRegs nexFol.laz, r < s5.g.re ∧ r ∉ lazyRegs lazP)
    (hbo56 : s5.g.bo ≤ s6.g.bo) (hre56 : s5.g.re ≤ s6.g.re)
    (hentS : ∀ q ∈ nexSub.laz.ents, s5.g.bo ≤ q.o ∨ ∃ e ∈ lazP.ents, e.o = q.o)
    (hwas56 : ∀ l, l < s5.g.bo → (HoonMap.get s6.sofp l).isSome = true → (HoonMap.get s5.sofp l).isSome = true)
    (hregS : ∀ r ∈ lazyRegs nexSub.laz, s5.g.re ≤ r ∨ r ∈ lazyRegs lazP)
    (hfar : ∀ F, EntFar (viewE (lazP.ents ++ (nexFol.laz.ents ++ F)) s5) s5 nexFol.laz.ents nexFol.th.there →
      EntFar (viewE (nexSub.laz.ents ++ (nexFol.laz.ents ++ F)) s6) s6 nexFol.laz.ents nexSub.th.there) :
    VwN s1 s7 lazG thG nex := by
  have A : VwG s1 s5 lazG.ents thG.there (flattenNeed lazG.sure.ned) (lazP.ents ++ nexFol.laz.ents)
      nexFol.th.there (flattenNeed lazP.sure.ned ++ flattenNeed nexFol.laz.sure.ned) :=
    hQ.congrB (fun e => by simp only [List.mem_append]; exact or_comm)
      (fun r => by simp only [List.mem_append]; exact or_comm)
  have hFreg : ∀ r, r ∈ sideRegs nexFol.laz.ents (flattenNeed nexFol.laz.sure.ned) →
      r < s5.g.re ∧ r ∉ sideRegs lazP.ents (flattenNeed lazP.sure.ned) := fun r hr =>
    ⟨(hFr r (mem_sideRegs_lazy.1 hr)).1, fun hm => (hFr r (mem_sideRegs_lazy.1 hr)).2 (mem_sideRegs_lazy.1 hm)⟩
  have B := hP.toG.frame nexFol.laz.ents (flattenNeed nexFol.laz.sure.ned) hFo hFa
    (fun e he r hr => hFreg r (mem_sideRegs.2 (Or.inr ⟨e, he, hr⟩)))
    (fun r hr => hFreg r (mem_sideRegs.2 (Or.inl hr))) hfar
  have AB := A.then B hbo15 hre15 (fun q hq => (List.mem_append.1 hq).elim (hentP q) (hentF q)) hwas15
    (fun r hr => by
      rcases mem_sideRegs_app.1 hr with h | h
      · exact (hregP r (mem_sideRegs_lazy.1 h)).imp id mem_sideRegs_lazy.2
      · exact (hregF r (mem_sideRegs_lazy.1 h)).imp id mem_sideRegs_lazy.2)
  refine (AB.then hJ (Nat.le_trans hbo15 hbo56) (Nat.le_trans hre15 hre56) (fun q hq => ?_)
    (fun l hl h => hwas15 l hl (hwas56 l (Nat.lt_of_lt_of_le hl hbo15) h)) (fun r hr => ?_)).toN
  · rcases List.mem_append.1 hq with h | h
    · rcases hentS q h with h' | ⟨e, he, heo⟩
      · exact Or.inl (Nat.le_trans hbo15 h')
      · rcases hentP e he with h' | ⟨e', he', heo'⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨e', he', heo'.trans heo⟩
    · exact hentF q h
  · rcases mem_sideRegs_app.1 hr with h | h
    · rcases hregS r (mem_sideRegs_lazy.1 h) with h' | h'
      · exact Or.inl (Nat.le_trans hre15 h')
      · exact (hregP r h').imp id mem_sideRegs_lazy.2
    · exact (hregF r (mem_sideRegs_lazy.1 h)).imp id mem_sideRegs_lazy.2

/-- **A register that nothing passes joins the side**: a step that keeps the view (`re-gen` set forward: the
step that makes the token of a dynamic hint), handing back the same side with the registers `Y` added, which no
jump of the view passes.  The form of the brackets of a hint carries such registers on BOTH sides
(`VwG s0 sb E t (g ++ Y) E' t' (g' ++ Y)`); this step puts them there. -/
theorem VwG.fresh {s s' : GenSf TM} {E : List (LazyEnt LS)} {t : Nat} {g Y : List Nat}
    (hbl : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    (hY : ∀ ents y b j, viewE ents s y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args → r ∉ Y)
    (hYs : ∀ F, SrcNS (viewE (E ++ F) s) s t Y) :
    VwG s s' E t g E t (g ++ Y) := by
  have hV : ∀ ents, viewE ents s' = viewE ents s := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F _ _ => LiveRel.sameView (hV _) (fun _ h => h) (fun r h => List.mem_append_left _ h),
    fun F X _ _ _ _ hND hNS => ?_, fun F X _ _ _ _ h0 => ?_⟩
  · rw [hV]
    refine ⟨hND, fun y b j hb hj r hr hg hm => ?_⟩
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · exact hNS y b j hb hj r hr hg (List.mem_append_left _ h)
      · exact hY _ y b j hb hj r hr h
    · exact hNS y b j hb hj r hr hg (List.mem_append_right _ h)
  · have a := SrcSide.eq hbl hc hso hsp h0
    refine ⟨a.1, fun o c hc' q hq hf hm => ?_, a.2.2⟩
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · exact a.2.1 o c hc' q hq hf (List.mem_append_left _ h)
      · have hf' : GFrom (viewE (E ++ F) s) o t := by rw [← hV]; exact hf
        exact SrcNS.eq hc hso (hYs F) o c hc' q hq hf' h
    · exact a.2.1 o c hc' q hq hf (List.mem_append_right _ h)

/-! ## 4. The tail of a pair from any side; a flat side in front -/

/-- **The tail of a pair, from any side before** (`VwN.pairTail` with the side of the goal's need replaced by a
side `Ea`, `ta`, `ga`).  With the state behind the blocks of the call as `s1` this is the view of a pair tail
with no goal in it (`pair_tail_vw` of `RunPair.lean`): a caller composes it with its own form of the blocks. -/
theorem VwG.pairTail {s1 s5 s6 s7 : GenSf TM} {Ea : List (LazyEnt LS)} {ta : Nat} {ga : List Nat}
    {lazP : Lazy LS} {nexFol nexSub nex : NextL LS}
    (hQ : VwG s1 s5 Ea ta ga (nexFol.laz.ents ++ lazP.ents)
      nexFol.th.there (flattenNeed nexFol.laz.sure.ned ++ flattenNeed lazP.sure.ned))
    (hP : VwN s5 s6 lazP nexFol.th nexSub)
    (hJ : VwG s6 s7 (nexSub.laz.ents ++ nexFol.laz.ents) nexSub.th.there
      (flattenNeed nexSub.laz.sure.ned ++ flattenNeed nexFol.laz.sure.ned) nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned))
    (hbo15 : s1.g.bo ≤ s5.g.bo) (hre15 : s1.g.re ≤ s5.g.re)
    (hentF : ∀ q ∈ nexFol.laz.ents, s1.g.bo ≤ q.o ∨ ∃ e ∈ Ea, e.o = q.o)
    (hentP : ∀ q ∈ lazP.ents, s1.g.bo ≤ q.o ∨ ∃ e ∈ Ea, e.o = q.o)
    (hwas15 : ∀ l, l < s1.g.bo → (HoonMap.get s5.sofp l).isSome = true → (HoonMap.get s1.sofp l).isSome = true)
    (hregF : ∀ r ∈ lazyRegs nexFol.laz, s1.g.re ≤ r ∨ r ∈ sideRegs Ea ga)
    (hregP : ∀ r ∈ lazyRegs lazP, s1.g.re ≤ r ∨ r ∈ sideRegs Ea ga)
    (hFo : FlightOK s5 nexFol.laz.ents) (hFa : FlightApart s5 lazP nexFol.laz.ents)
    (hFr : ∀ r ∈ lazyRegs nexFol.laz, r < s5.g.re ∧ r ∉ lazyRegs lazP)
    (hbo56 : s5.g.bo ≤ s6.g.bo) (hre56 : s5.g.re ≤ s6.g.re)
    (hentS : ∀ q ∈ nexSub.laz.ents, s5.g.bo ≤ q.o ∨ ∃ e ∈ lazP.ents, e.o = q.o)
    (hwas56 : ∀ l, l < s5.g.bo → (HoonMap.get s6.sofp l).isSome = true → (HoonMap.get s5.sofp l).isSome = true)
    (hregS : ∀ r ∈ lazyRegs nexSub.laz, s5.g.re ≤ r ∨ r ∈ lazyRegs lazP)
    (hfar : ∀ F, EntFar (viewE (lazP.ents ++ (nexFol.laz.ents ++ F)) s5) s5 nexFol.laz.ents nexFol.th.there →
      EntFar (viewE (nexSub.laz.ents ++ (nexFol.laz.ents ++ F)) s6) s6 nexFol.laz.ents nexSub.th.there) :
    VwG s1 s7 Ea ta ga nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) := by
  have A : VwG s1 s5 Ea ta ga (lazP.ents ++ nexFol.laz.ents)
      nexFol.th.there (flattenNeed lazP.sure.ned ++ flattenNeed nexFol.laz.sure.ned) :=
    hQ.congrB (fun e => by simp only [List.mem_append]; exact or_comm)
      (fun r => by simp only [List.mem_append]; exact or_comm)
  have hFreg : ∀ r, r ∈ sideRegs nexFol.laz.ents (flattenNeed nexFol.laz.sure.ned) →
      r < s5.g.re ∧ r ∉ sideRegs lazP.ents (flattenNeed lazP.sure.ned) := fun r hr =>
    ⟨(hFr r (mem_sideRegs_lazy.1 hr)).1, fun hm => (hFr r (mem_sideRegs_lazy.1 hr)).2 (mem_sideRegs_lazy.1 hm)⟩
  have B := hP.toG.frame nexFol.laz.ents (flattenNeed nexFol.laz.sure.ned) hFo hFa
    (fun e he r hr => hFreg r (mem_sideRegs.2 (Or.inr ⟨e, he, hr⟩)))
    (fun r hr => hFreg r (mem_sideRegs.2 (Or.inl hr))) hfar
  have AB := A.then B hbo15 hre15 (fun q hq => (List.mem_append.1 hq).elim (hentP q) (hentF q)) hwas15
    (fun r hr => by
      rcases mem_sideRegs_app.1 hr with h | h
      · exact hregP r (mem_sideRegs_lazy.1 h)
      · exact hregF r (mem_sideRegs_lazy.1 h))
  refine AB.then hJ (Nat.le_trans hbo15 hbo56) (Nat.le_trans hre15 hre56) (fun q hq => ?_)
    (fun l hl h => hwas15 l hl (hwas56 l (Nat.lt_of_lt_of_le hl hbo15) h)) (fun r hr => ?_)
  · rcases List.mem_append.1 hq with h | h
    · rcases hentS q h with h' | ⟨e, he, heo⟩
      · exact Or.inl (Nat.le_trans hbo15 h')
      · rcases hentP e he with h' | ⟨e', he', heo'⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨e', he', heo'.trans heo⟩
    · exact hentF q h
  · rcases mem_sideRegs_app.1 hr with h | h
    · rcases hregS r (mem_sideRegs_lazy.1 h) with h' | h'
      · exact Or.inl (Nat.le_trans hre15 h')
      · exact hregP r h'
    · exact hregF r (mem_sideRegs_lazy.1 h)

/-- **The three view clauses from a flat side to a side.**  The side before is a goal without a need: the heads
`H` (`flatHeads`), no entry, no sure register; the side behind: the entries `Eb`, the target `tb`, the sure
registers `gb`.  The texts are those of `LiveFieldFlat`, `ArgFieldFlat`, `SrcFieldFlat`.  (The form of the
blocks of a call toward `%pick` or `%done`: the form `VwG` from the label `bo-gen` is FALSE there, since a
register live at a head of the pick is live at the new block and the view before has no block at `bo-gen`.) -/
structure VwHG (sa sb : GenSf TM) (H : List Nat) (Eb : List (LazyEnt LS)) (tb : Nat) (gb : List Nat) : Prop where
  live : ∀ F : List (LazyEnt LS), FlightOK sa F → LiveRel (viewE F sa) (viewE (Eb ++ F) sb) H [] [tb] gb
  arg : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) → (∀ r ∈ X, r < sa.g.re) →
    ArgND (viewE F sa) → (∀ h ∈ H, ArgNS (viewE F sa) h X) →
    ArgND (viewE (Eb ++ F) sb) ∧ ArgNS (viewE (Eb ++ F) sb) tb (gb ++ X)
  src : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) → (∀ r ∈ X, r < sa.g.re) →
    SrcNDv (viewE F sa) sa ∧ SrcAp F sa → (∀ h ∈ H, SrcNS (viewE F sa) sa h X) → SrcSide sb Eb F tb (gb ++ X)

/-- The flat clauses of a call are the form from the heads to the side of the need handed back. -/
theorem VwHG.toF {sa sb : GenSf TM} {H : List Nat} {nex : NextL LS}
    (h : VwHG sa sb H nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned)) : VwF sa sb H nex :=
  ⟨fun F hF => h.live F hF, fun F X hF hFr hX hND hNS => h.arg F X hF hFr hX hND hNS,
    fun F X hF hFr hX h0 hS => h.src F X hF hFr hX h0 hS⟩

/-- The other way. -/
theorem VwF.toHG {sa sb : GenSf TM} {H : List Nat} {nex : NextL LS} (h : VwF sa sb H nex) :
    VwHG sa sb H nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) :=
  ⟨fun F hF => h.live F hF, fun F X hF hFr hX hND hNS => h.arg F X hF hFr hX hND hNS,
    fun F X hF hFr hX h0 hS => h.src F X hF hFr hX h0 hS⟩

/-- **A step from an empty side at a label that is no block, that nothing jumps to and that is no block of a
bond, read from the flat side with no head** (the born block of a tail call toward `%done`: `VwG.born` with
`out := bo-gen`): nothing is live at such a label, and (ARG-NS), (SRC-NS) toward it hold of any registers. -/
theorem VwG.toHG {sa sb : GenSf TM} {t : Nat} {Eb : List (LazyEnt LS)} {tb : Nat} {gb : List Nat}
    (h : VwG sa sb [] t [] Eb tb gb) (hnb : HoonMap.get sa.g.blocks t = none)
    (hnj : ∀ y b0, HoonMap.get sa.g.blocks y = some b0 → t ∉ finTargets b0.fin)
    (hso : HoonMap.get sa.soft t = none) : VwHG sa sb [] Eb tb gb := by
  have hA : ∀ F : List (LazyEnt LS), FlightApart sa ⟨Sure.bunt, []⟩ F := fun F q hq => by cases hq
  refine ⟨fun F hF h' hh' r hr => ?_, fun F X hF hFr hX hND _ => ?_, fun F X hF hFr hX h0 _ => ?_⟩
  · rcases h.live F hF (hA F) h' hh' r hr with a | ⟨_, x, hx, hl⟩
    · exact Or.inl a
    · exfalso
      rw [List.mem_singleton.1 hx] at hl
      have hno : ∀ b, viewE ([] ++ F) sa t = some b → False := fun b hb => by
        obtain ⟨b0, hb0, _⟩ := viewE_viewOf _ _ hb
        rw [hnb] at hb0
        cases hb0
      cases hl with
      | read hb _ _ _ => exact hno _ hb
      | edge hb _ _ _ => exact hno _ hb
  · exact h.arg F X hF (hA F) hFr
      (fun r hr => ⟨hX r hr, fun hm => by cases mem_sideRegs_nil.1 hm⟩) hND
      (ArgNS.of_noJmp hnj _)
  · exact h.src F X hF (hA F)
      (fun e he r hr => ⟨hFr e he r hr, fun hm => by cases mem_sideRegs_nil.1 hm⟩)
      (fun r hr => ⟨hX r hr, fun hm => by cases mem_sideRegs_nil.1 hm⟩)
      ⟨h0, SrcNS.of_noJmp hnj hso _, EntFar.nil _ _ _⟩

/-! ## (ENT-FAR) of riders across a step that keeps the terminators of the old blocks (2026-12-24)

The view reads the terminator of a block off the open code (`preViewN`: `renFin (unproxy cond) fin`, the text of
`unpM`), whatever the entries in flight are.  So a way along jumps behind a step, from a block below the old
`bo-gen`, is a way before it when every old block of the open code behind is an old block before with the same
terminator (`GFrom.back`); and the bond of the call of a rider, an old block, reaches behind only what it
reached before (`EntFar.back`): the target before, or no new block at all. -/

/-- A block of the view is a block of the open code with the same terminator, and is not block 0. -/
theorem viewE_unpM {ents : List (LazyEnt LS)} {s : GenSf TM} {k : Nat} {b : Blob}
    (hb : viewE ents s k = some b) : k ≠ 0 ∧ ∃ bu, HoonMap.get (unpM s.g) k = some bu ∧ bu.fin = b.fin := by
  unfold viewE noZero at hb
  by_cases hk : k = 0
  · rw [if_pos hk] at hb; cases hb
  · rw [if_neg hk] at hb
    unfold preViewN at hb
    rw [if_neg hk] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨hk, renBlob (unproxy s.g.cond) b0, by rw [get_unpM, hb0]; rfl, rfl⟩

/-- A block of the open code other than block 0 is a block of the view with the same terminator. -/
theorem viewE_of_unpM {ents : List (LazyEnt LS)} {s : GenSf TM} {k : Nat} {bu : Blob} (hk : k ≠ 0)
    (hb : HoonMap.get (unpM s.g) k = some bu) : ∃ b, viewE ents s k = some b ∧ b.fin = bu.fin := by
  rw [get_unpM] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
  cases hv : viewE ents s k with
  | none =>
    exfalso
    unfold viewE noZero at hv
    rw [if_neg hk] at hv
    unfold preViewN at hv
    rw [if_neg hk, hb0] at hv
    cases hv
  | some b =>
    obtain ⟨_, bu', h1, h2⟩ := viewE_unpM hv
    rw [get_unpM, hb0] at h1
    have h1' : renBlob (unproxy s.g.cond) b0 = bu' := Option.some.inj h1
    exact ⟨b, rfl, by rw [← h2, ← h1']⟩

/-- **A way along jumps behind a step is a way before it**, from a block below the old `bo-gen`, when every old
block of the open code behind is a block before with the same terminator. -/
theorem GFrom.back {ents ents' : List (LazyEnt LS)} {s s' : GenSf TM} (hok : StOK s)
    (hfin : ∀ x b', x < s.g.bo → HoonMap.get (unpM s'.g) x = some b' →
      ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b.fin = b'.fin)
    {c t : Nat} (h : GFrom (viewE ents' s') c t) (hc : c < s.g.bo) : GFrom (viewE ents s) c t := by
  induction h with
  | refl x => exact GFrom.refl x
  | step hb hj _ ih =>
    obtain ⟨hx0, bu', hbu', hf'⟩ := viewE_unpM hb
    obtain ⟨bu, hbu, hf⟩ := hfin _ bu' hc hbu'
    obtain ⟨b2, hb2, hf2⟩ := viewE_of_unpM (ents := ents) hx0 hbu
    have hj2 := hj
    rw [← hf', ← hf, ← hf2] at hj2
    obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf ents s hb2
    exact GFrom.step hb2 hj2 (ih ((hok.lab _ b0 hb0).2 _ (hjj _ hj2)))

/-- **(ENT-FAR) of riders behind a step that keeps the terminators of the old blocks**: the soft labels of the
riders name the calls that they named; the target behind is the target before, or a new block. -/
theorem EntFar.back {ents ents' : List (LazyEnt LS)} {s s' : GenSf TM} {R : List (LazyEnt LS)} {t t' : Nat}
    (hok : StOK s)
    (hfin : ∀ x b', x < s.g.bo → HoonMap.get (unpM s'.g) x = some b' →
      ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b.fin = b'.fin)
    (hsp : ∀ e ∈ R, ∀ p, HoonMap.get s'.sofp e.o = some p → HoonMap.get s.sofp e.o = some p)
    (ht : t' = t ∨ s.g.bo ≤ t') (h : EntFar (viewE ents s) s R t) : EntFar (viewE ents' s') s' R t' := by
  intro e he p hp hg
  have hp5 := hsp e he p hp
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp _ p hp5)
  have hlt : p.o < s.g.bo := hok.key_lt hc
  have g5 : GFrom (viewE ents s) p.o t' := GFrom.back hok hfin hg hlt
  rcases ht with rfl | hge
  · exact h e he p hp5 g5
  · have := viewE_from_lt hok.lab g5 hlt
    omega

/-- **`+emit` of one block whose jumps pass no argument, from a flat side**: the targets of the block are heads
of the side before; every register that the block reads before it defines it is of `sr`. -/
theorem VwHG.emit {s1 s0 : GenSf TM} {b : Blob} {H sr : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hself : ∀ x ∈ finTargets b.fin, x < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ sr)
    (htgt : ∀ x ∈ finTargets b.fin, x ∈ H) :
    VwHG s1 (emitS s0 b) H [] s0.g.bo sr := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := H) (gs := []) (sr := sr) (F := F) hbl hc hso hsp hbo hok0 h0 hF hself hargs hread
      htgt (fun r hr => by cases hr)
  exact ⟨fun F hF => (K F hF).1, fun F X hF _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ hS _ => ⟨(K F hF).2.2.2.1 hS, (K F hF).2.2.2.2 _ _⟩⟩

/-- **A step from a flat side, then a step between two sides.**  The entries and the registers of the side
between are new for the state before. -/
theorem VwHG.then {sa s1 sb : GenSf TM} {H : List Nat} {Em Eb : List (LazyEnt LS)} {tm tb : Nat}
    {gm gb : List Nat} (h1 : VwHG sa s1 H Em tm gm) (h2 : VwG s1 sb Em tm gm Eb tb gb)
    (hbo : sa.g.bo ≤ s1.g.bo) (hre : sa.g.re ≤ s1.g.re) (hent : ∀ q ∈ Em, sa.g.bo ≤ q.o)
    (hregs : ∀ r ∈ sideRegs Em gm, sa.g.re ≤ r) : VwHG sa sb H Eb tb gb := by
  have hF1 : ∀ F, FlightOK sa F → FlightOK s1 F := fun F hF => hF.le hbo
  have hA1 : ∀ F, FlightOK sa F → FlightApart s1 ⟨Sure.bunt, Em⟩ F := fun F hF q hq _ e he heq => by
    have a1 : e.o < sa.g.bo := hF e he
    have a2 : sa.g.bo ≤ q.o := hent q hq
    omega
  refine ⟨fun F hF => (h1.live F hF).then (h2.live F (hF1 F hF) (hA1 F hF)),
    fun F X hF hFr hX hND hNS => ?_, fun F X hF hFr hX h0 hS => ?_⟩
  · obtain ⟨a1, a2⟩ := h1.arg F X hF hFr hX hND hNS
    exact h2.arg F X (hF1 F hF) (hA1 F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr) hre, fun hm => by
        have b1 := hregs r hm
        have b2 := hX r hr
        omega⟩) a1 a2
  · exact h2.src F X (hF1 F hF) (hA1 F hF) (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr) hre,
      fun hm => by
        have b1 := hregs r hm
        have b2 := hFr e he r hr
        omega⟩) (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr) hre, fun hm => by
        have b1 := hregs r hm
        have b2 := hX r hr
        omega⟩) (h1.src F X hF hFr hX h0 hS)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.viewE_sim
#print axioms Formalization.SkaModel.Total.VwN.toG
#print axioms Formalization.SkaModel.Total.VwG.toN
#print axioms Formalization.SkaModel.Total.VwG.then
#print axioms Formalization.SkaModel.Total.VwG.frame
#print axioms Formalization.SkaModel.Total.VwG.congrB
#print axioms Formalization.SkaModel.Total.VwG.rideThen
#print axioms Formalization.SkaModel.Total.VwN.pairTail
#print axioms Formalization.SkaModel.Total.VwG.fresh
#print axioms Formalization.SkaModel.Total.VwG.emit
#print axioms Formalization.SkaModel.Total.VwG.emitFin
#print axioms Formalization.SkaModel.Total.VwG.emitDef
#print axioms Formalization.SkaModel.Total.VwG.pairTail
#print axioms Formalization.SkaModel.Total.VwHG.toF
#print axioms Formalization.SkaModel.Total.VwG.toHG
#print axioms Formalization.SkaModel.Total.GFrom.back
#print axioms Formalization.SkaModel.Total.EntFar.back
#print axioms Formalization.SkaModel.Total.VwHG.emit
#print axioms Formalization.SkaModel.Total.VwHG.then
