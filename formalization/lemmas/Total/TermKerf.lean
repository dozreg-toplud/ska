import lemmas.Total.RetMono
import lemmas.Total.FinStraight

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # From (TERM) to `StraightPre` behind `+kerf` (track TOT, run twelve, 2026-12-21)

`+to-straight` of the block `o` asks `StraightPre g o` of the block graph (`FinStraight.lean`).  All of its clauses
but one are (TERM) of the state (`straightPre_of_term`): `tgt`, `bom`, `acyc`, `nolti` and `zero` are clauses of
`TermOK`, and `arity` follows from its sharp form (a jump with an argument goes to a block with a parameter, and
a block that `+bypassable` takes has none).

The one clause that is not a clause of the state is `entry`: no jump and no `%bom` label goes to `o`.  Behind
`+kerf` it holds because `o` is the label that `+kerf` took from `bo-gen` for its own block: every target of an
older block is an older block ((TERM) before `+kerf`), the block of `+kerf` hops to the block of the goal, an
older block too, and `+kern` writes no terminator and makes no block (`FinSame`: `+re`, `+add-ops`, `+proxy`,
`+sure-require-look`, `+kern-need`).  `kerf_retF` is `kerf_ret` of `RetKern.lean` with that law.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The jumps that `+chase` follows -/

/-- A jump that `+chase` follows is a jump of the terminator, or the label of its `%bom` with no argument. -/
theorem chase_jmp {f : Termin} {bj : Bool × Jmp} (h : bj ∈ chaseJmps f) :
    bj.2 ∈ jmpsOf f ∨ (bj.2.args = [] ∧ bomLabel f = some bj.2.there) := by
  have two : ∀ z o : Jmp, bj ∈ [(true, z), (true, o)] → bj.2 ∈ [z, o] := fun z o h => by
    rcases List.mem_cons.1 h with e | h'
    · rw [e]; exact List.mem_cons_self
    · rw [List.mem_singleton.1 h']; exact List.mem_cons_of_mem _ List.mem_cons_self
  cases f with
  | lti n r z o => exact Or.inl (two z o h)
  | clq r z o => exact Or.inl (two z o h)
  | eqq l r z o => exact Or.inl (two z o h)
  | brn r z o => exact Or.inl (two z o h)
  | brz r z o => exact Or.inl (two z o h)
  | hop t => exact Or.inl (by rw [List.mem_singleton.1 h]; exact List.mem_singleton.2 rfl)
  | bom m =>
    cases m with
    | none => exact absurd h List.not_mem_nil
    | some x => rw [List.mem_singleton.1 h]; exact Or.inr ⟨rfl, rfl⟩
  | _ => exact absurd h List.not_mem_nil

/-- A block that `+bypassable` takes has no parameter. -/
theorem bypass_par {br : Bool} {b : Blob} (h : bypassable br b = true) : b.par = [] := by
  unfold bypassable at h
  split at h
  · assumption
  · cases h

/-- **`StraightPre` from (TERM)**, where the entry is a block that no jump and no `%bom` label goes to. -/
theorem straightPre_of_term {g : Gen TM} {o : Nat} (h : TermOK g)
    (hb : (HoonMap.get g.blocks o).isSome = true)
    (hent : ∀ k b, HoonMap.get g.blocks k = some b →
      (∀ t ∈ finTargets b.fin, t ≠ o) ∧ bomLabel b.fin ≠ some o) : StraightPre g o := by
  refine ⟨⟨fun k b hk => (h.loc.fin k b hk).tgt, fun k b x hk hx => (h.loc.fin k b hk).bom x hx, h.acyc⟩,
    fun k b hk bj hbj b' hb' hby => ?_, fun k b hk => (h.loc.fin k b hk).nolti,
    fun k b hk bj hbj e => ?_, ?_, hb⟩
  · rcases chase_jmp hbj with hj | ⟨ha, -⟩
    · by_cases ha : bj.2.args = []
      · exact ha
      · obtain ⟨b'', hb'', hp⟩ := (h.loc.fin k b hk).arity bj.2 hj ha
        rw [hb'] at hb''; cases hb''
        exact absurd (bypass_par hby) hp
    · exact ha
  · rcases chase_jmp hbj with hj | ⟨-, hbm⟩
    · exact (hent k b hk).1 bj.2.there (by rw [finTargets_jmps]; exact List.mem_map_of_mem hj) e
    · exact (hent k b hk).2 (by rw [hbm, e])
  · cases h0 : HoonMap.get g.blocks 0 with
    | none => rfl
    | some b => exact absurd (h.loc.lab 0 b h0).1 (Nat.lt_irrefl 0)

/-! ## `+kern` writes no terminator -/

/-- The step keeps `bo-gen` and the terminator of every block, and makes no block. -/
structure FinSame (g g' : Gen TM) : Prop where
  bo : g'.bo = g.bo
  fin : ∀ k b', HoonMap.get g'.blocks k = some b' → ∃ b, HoonMap.get g.blocks k = some b ∧ b.fin = b'.fin

theorem FinSame.refl (g : Gen TM) : FinSame g g := ⟨rfl, fun _ b' h => ⟨b', h, rfl⟩⟩

theorem FinSame.trans {g g' g'' : Gen TM} (h : FinSame g g') (h' : FinSame g' g'') : FinSame g g'' :=
  ⟨h'.bo.trans h.bo, fun k b'' hb => by
    obtain ⟨b', hb', e'⟩ := h'.fin k b'' hb
    obtain ⟨b, hb0, e⟩ := h.fin k b' hb'
    exact ⟨b, hb0, e.trans e'⟩⟩

theorem OnlyRe.finSame {g g' : Gen TM} (h : OnlyRe g g') : FinSame g g' := by
  obtain ⟨n, -, rfl⟩ := h
  exact ⟨rfl, fun _ b' h => ⟨b', h, rfl⟩⟩

theorem addOps_fin {o : Nat} {ops : List Pole} {g g' : Gen TM} {a : Unit}
    (e : addOps o ops g = some (a, g')) : FinSame g g' := by
  unfold addOps at e
  by_cases hd : g.drop = true
  · rw [if_pos hd] at e
    cases e; exact FinSame.refl g
  · rw [if_neg hd] at e
    obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp e
    cases eb
    refine ⟨rfl, fun k b' h => ?_⟩
    have h' : HoonMap.get (HoonMap.put g.blocks o { b with body := ops ++ b.body }) k = some b' := h
    rw [HoonMap.get_put] at h'
    by_cases ek : k = o
    · rw [if_pos ek] at h'; cases h'
      exact ⟨b, by rw [ek]; exact hb, rfl⟩
    · rw [if_neg ek] at h'; exact ⟨b', h', rfl⟩

theorem proxy_fin {r o p : Nat} {g g' : Gen TM} (e : proxy r o g = some (p, g')) : FinSame g g' := by
  obtain ⟨hb, -, hbo, -⟩ := proxy_frame e
  exact ⟨hbo, fun k b' h => ⟨b', by rw [← hb]; exact h, rfl⟩⟩

/-- The frame of `+kern`: `KeepsR` and `FinSame`. -/
def KF (g g' : Gen TM) : Prop := KeepsR g g' ∧ FinSame g g'

theorem KF.refl (g : Gen TM) : KF g g := ⟨KeepsR.refl g, FinSame.refl g⟩

theorem KF.trans {g g' g'' : Gen TM} (h : KF g g') (h' : KF g' g'') : KF g g'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- `kernGate_ret` of `RetKern.lean`, with `FinSame`. -/
theorem kernGate_retF {sur : Sure LS} (h0 : Look0 sur) {g : Gen TM} {r o oLaz : Nat} (hok : NeedOK g.re sur.ned)
    (hr : r < g.re) (hrn : r ∉ flattenNeed sur.ned) (hb : Blk g oLaz) (ht : oLaz ≠ o → Tag g oLaz) :
    Ret (kernGate r o oLaz sur : CM TM Unit) g (fun _ g' => KF g g') := by
  unfold kernGate
  refine Ret.bind (sureRequireLook_retR h0 hok) fun nl g1 h => ?_
  obtain ⟨ned, lop⟩ := nl
  obtain ⟨h1, _, hreg⟩ := h
  have hreg : ∀ x ∈ flattenNeed ned, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) := hreg
  have k1 := h1.keepsR
  have f1 := h1.finSame
  show Ret (if ned = Need.none then (Pure.pure () : CM TM Unit) else _) g1 _
  by_cases hn : ned = Need.none
  · rw [if_pos hn]; exact Ret.pure ⟨k1, f1⟩
  · rw [if_neg hn]
    refine Ret.bind ((addOps_retR (hb.keep k1.keep) lop).of_law (Q := fun _ g' => FinSame g1 g')
      fun _ _ e => addOps_fin e) fun _ g2 h2 => ?_
    obtain ⟨⟨k2, e2⟩, f2⟩ := h2
    have hb2 : Blk g2 oLaz := (hb.keep k1.keep).keep k2.keep
    have hlt2 : ∀ x ∈ flattenNeed ned, x < g2.re := fun x hx => by
      rcases hreg x hx with h | h
      · have := hok.2 x h; have := k1.re; omega
      · omega
    have hr2 : r < g2.re := by have := k1.re; omega
    have hrn2 : r ∉ flattenNeed ned := fun hx => by
      rcases hreg r hx with h | h
      · exact hrn h
      · omega
    by_cases ho : oLaz = o
    · rw [if_pos ho]
      refine Ret.bind (P := fun src g' => src = r ∧ g' = g2) ⟨r, g2, rfl, rfl, rfl⟩ fun src g3 h => ?_
      obtain ⟨rfl, rfl⟩ := h
      refine Ret.bind (kernNeed_ret hr2 hrn2 hlt2) fun ops g4 h4 => ?_
      have k4 := h4.keepsR
      exact ((addOps_retR (hb2.keep k4.keep) ops).of_law (Q := fun _ g' => FinSame g4 g')
        fun _ _ e => addOps_fin e).mono fun _ g5 h5 =>
          ⟨((k1.trans k2).trans k4).trans h5.1.1, ((f1.trans f2).trans h4.finSame).trans h5.2⟩
    · rw [if_neg ho]
      have ht2 : Tag g2 oLaz := ((ht ho).keep k1.keep).keep k2.keep
      refine Ret.bind ((proxy_retR ht2 r).of_law (Q := fun _ g' => FinSame g2 g')
        fun _ _ e => proxy_fin e) fun src g3 h3 => ?_
      obtain ⟨⟨k3, es, e3⟩, f3⟩ := h3
      subst es
      refine Ret.bind (kernNeed_ret (r := g2.re) (by omega)
        (fun hx => by have := hlt2 _ hx; omega) (fun x hx => by have := hlt2 x hx; omega)) fun ops g4 h4 => ?_
      have k4 := h4.keepsR
      exact ((addOps_retR ((hb2.keep k3.keep).keep k4.keep) ops).of_law (Q := fun _ g' => FinSame g4 g')
        fun _ _ e => addOps_fin e).mono fun _ g5 h5 =>
          ⟨(((k1.trans k2).trans k3).trans k4).trans h5.1.1,
            (((f1.trans f2).trans f3).trans h4.finSame).trans h5.2⟩

theorem walkEnts_retF {f : Nat → Sure LS → CM TM Unit} : ∀ (ents : List (LazyEnt LS)) (g : Gen TM),
    (∀ e ∈ ents, ∀ g', KeepsR g g' → Ret (f e.o e.sure) g' (fun _ g'' => KF g' g'')) →
    Ret (walkEnts f ents) g (fun _ g' => KF g g') := by
  intro ents
  induction ents with
  | nil => intro g _; exact Ret.pure (KF.refl g)
  | cons e rest ih =>
    intro g h
    exact Ret.bind (h e List.mem_cons_self g (KeepsR.refl g)) fun _ g' k =>
      (ih g' fun e' he' g'' k' => h e' (List.mem_cons_of_mem _ he') g'' (k.1.trans k')).mono
        fun _ _ k2 => k.trans k2

theorem walkLazy_retF {f : Nat → Sure LS → CM TM Unit} {o : Nat} {laz : Lazy LS} {g : Gen TM}
    (hs : Ret (f o laz.sure) g (fun _ g' => KF g g'))
    (he : ∀ e ∈ laz.ents, ∀ g', KeepsR g g' → Ret (f e.o e.sure) g' (fun _ g'' => KF g' g'')) :
    Ret (walkLazy f o laz) g (fun _ g' => KF g g') :=
  Ret.bind hs fun _ g' k =>
    (walkEnts_retF laz.ents g' fun e hm g'' k' => he e hm g'' (k.1.trans k')).mono fun _ _ k2 => k.trans k2

/-- `kern_ret` of `RetKern.lean`, with `FinSame`. -/
theorem kern_retF {laz : Lazy LS} (h0 : Look0L laz) {g : Gen TM} {o : Nat} (hreg : RegsL g.re laz) (hbo : Blk g o)
    (hb : ∀ e ∈ laz.ents, Blk g e.o) (ht : ∀ e ∈ laz.ents, e.o ≠ o → Tag g e.o) :
    Ret (kern o laz : CM TM Nat) g (fun r g' => KF g g' ∧ r = g.re) := by
  unfold kern
  refine Ret.bind (re_retR g) fun r g1 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  have k1 : KF g { g with re := g.re + 1 } := ⟨(OnlyRe.step g).keepsR, (OnlyRe.step g).finSame⟩
  refine Ret.bind (P := fun gg g' => gg = { g with re := g.re + 1 } ∧ g' = { g with re := g.re + 1 })
    ⟨_, _, rfl, rfl, rfl⟩ fun gg g2 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  split
  · exact Ret.pure ⟨k1, rfl⟩
  · have hw : Ret (walkLazy (kernGate g.re o) o laz) { g with re := g.re + 1 }
        (fun _ g' => KF { g with re := g.re + 1 } g') := by
      refine walkLazy_retF ?_ fun e he g' k => ?_
      · exact kernGate_retF h0.1 (hreg.1.le (Nat.le_succ _)) (Nat.lt_succ_self _)
          (fun hx => by have := hreg.1.2 _ hx; omega) (hbo.keep k1.1.keep) (fun hne => absurd rfl hne)
      · have hle : g.re + 1 ≤ g'.re := k.re
        exact kernGate_retF (h0.2 e he) ((hreg.2 e he).le (by omega)) (by omega)
          (fun hx => by have := (hreg.2 e he).2 _ hx; omega) (((hb e he).keep k1.1.keep).keep k.keep)
          (fun hne => ((ht e he hne).keep k1.1.keep).keep k.keep)
    exact Ret.bind hw fun _ g3 k3 => Ret.pure ⟨k1.trans k3, rfl⟩

/-- **`+kerf` returns, and what it leaves of the terminators**: every block but its own keeps its terminator,
its own block (at the old `bo-gen`) hops to the block of the goal, and no other block is made. -/
theorem kerf_retF {nex : NextL LS} (h0 : Look0L nex.laz) {g : Gen TM} (hreg : RegsL g.re nex.laz)
    (hb : ∀ e ∈ nex.laz.ents, Blk g e.o) (ht : ∀ e ∈ nex.laz.ents, Tag g e.o)
    (hth : FinB g ⟨[], [], Termin.hop nex.th⟩) :
    Ret (kerf nex : CM TM (Nat × Nat)) g (fun p g' => KeepsR g g' ∧ p = (g.bo, g.re) ∧ Blk g' p.1 ∧
      (∀ k b', HoonMap.get g'.blocks k = some b' → k ≠ g.bo →
        ∃ b, HoonMap.get g.blocks k = some b ∧ b.fin = b'.fin) ∧
      (g'.drop = true ∨ ∀ b', HoonMap.get g'.blocks g.bo = some b' → b'.fin = Termin.hop nex.th)) := by
  unfold kerf
  refine Ret.bind (emit_retC _ g hth) fun o g1 h1 => ?_
  obtain ⟨k1, eo, hbo, e1, hbo1, hblk1, hsame1⟩ := h1
  subst eo
  refine Ret.bind (kern_retF h0 (by rw [e1]; exact hreg) hbo (fun e he => (hb e he).keep k1.keep)
    (fun e he _ => (ht e he).keep k1.keep)) fun r g2 h2 => ?_
  obtain ⟨⟨k2, f2⟩, er⟩ := h2
  refine Ret.pure ⟨k1.trans k2, by rw [er, e1], hbo.keep k2.keep, fun k b' hk hne => ?_, ?_⟩
  · obtain ⟨b, hb1, e⟩ := f2.fin k b' hk
    exact ⟨b, by rw [← hsame1 k hne]; exact hb1, e⟩
  · rcases hblk1 with hd | hb1
    · exact Or.inl (k2.keep.drop.trans hd)
    · refine Or.inr fun b' hk => ?_
      obtain ⟨b, hb2, e⟩ := f2.fin _ b' hk
      rw [hb1] at hb2; cases hb2
      exact e.symm

end Formalization.SkaModel.Total
