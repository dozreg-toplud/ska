import lemmas.Ska.DFEndBond

/-! # `DFG` through `tail` (track O51u)

`tail` (`KUBinI.tail`, the fields `tailK`, `brn` at the default) emits a block `b` with no parameter and puts the
goal `%next (ofSure (sur o)) (jmp0 o)` with the riders `rs o ++ R` on top in place of `(G, R)`: `dfG_emitBlk` at
`E := (G, R)`, `E' := (%next (sur o) o, rs ++ R)`, `re' := re` (`+emit` keeps `re`).  The new top's trees away from
`o` are `R`'s entries (`tailV1`); the old top's trees stay, sit at a target of `G`, or are the goal's entries that
`tail` drops (`tailV3`).  What the step reads of the run is ONE premise, the record `TailRun` (KIND: run fact;
EXECUTED at every `tail` / `tailK` / `brn` / tailBond block of the registered compiles and the 396 witnesses,
scratch `track-o51/u/u1.lean`..`u4.lean`, see its doc).  `dfGS_tailBond`: `tailBondS` at `Nw = true` is `tail`, then
`dfGS_newBond` at an entry (its `FreshT` proved here) or nothing. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`tail`'s run facts** (track O51u, O51t's record (a)-(f) as `dfG_emitBlk` asks them; KIND: run fact),
at the old top `E`, the new top `E'` at `bo`, the rest `Gs`, the state `s` before the block `b` is emitted:
* `hdl` (a): no register live at an entry of `Gs` has a definition of `b` as its original (`NoLiveGs`);
* `hdf`: `b`'s definitions are below `re` and no key;
* `hrd` (b): every register `b` reads first is below `re` and its original is a register of `E'`'s tree at `bo`;
* `regs` (b): every register of `E'`'s tree at `bo` is an old tree register, or below `re`, no key and
  `NoLiveGs` (`+re`'s registers; `%11`'s token, `%mean`'s sub-need, read by the epilogue, are not `Untouched`);
* `jmp` (c): every jump goes to a target of `E` or to a label below `bo` outside every soft region (`OutL`), and
  what is live there with the new kills, not killed at `bo` and not defined by `b`, is live at a target of `E`
  it reaches with the old kills (`LiveOut`);
* `hjt` (d): every target of `Gs` that a target of `E` reaches is no entry after the step (`NotEntry`: a jump of `b`
  or another target of `Gs` reaches it; track O51v: the bomb block of `%0 0` drops a `+fork` kid's target, which
  hops to the join);
* `drop` (e): the goal's entries off its targets are in `E'`'s trees or reached only from `NotEntry` targets of `Gs`, or
  orphans after the step (`OrphA`; track O51v: at 2 of the 180 `%0 0` bombs a node of the dropped lazy is reached
  from an entry of `Gs`, its register live there after the step);
* `hent`: every target of `E` is an entry of `E :: Gs`;
* `soft0`: a stack with no target has no soft entry.
EXECUTED (scratch `track-o51/u/u4.lean`, log `u4.log`; runner = O51n's `m5.lean` with `tailCk` at the 20 block
sites of `runS` / `callS`): at all 2682 blocks of the registered compiles (1926) and the 396 witnesses (756),
every field holds (run equality: 0 bad).  `u1.log`: `LiveOut` without the block's definitions excluded fails at
667 blocks (`pro`); `u2.log`, `u3.log`: `NoLiveGs` without `PendK` fails at 47 (a key of the new register live
at an outer `+fork`'s kid target). -/
structure TailRun {Γ : Type} (E E' : GEl S Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (b : Blob) : Prop where
  hdl : ∀ d ∈ blockDefs b, NoLiveGs E Gs s d
  hdf : ∀ d ∈ blockDefs b, d < s.g.re ∧ HoonMap.get s.g.cond d = Option.none
  hrd : ∀ z, BlockRF b z → z < s.g.re ∧ TW (elEs E') s.g.bo (unproxy s.g.cond z)
  regs : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨
    (q < s.g.re ∧ HoonMap.get s.g.cond q = Option.none ∧ NoLiveGs E Gs s q)
  jmp : ∀ j ∈ getJmps b.fin, (j.there ∈ gTgts E.1 ∨ (j.there < s.g.bo ∧ OutL s j.there)) ∧
    LiveOut E E' Gs s b j.there
  hjt : ∀ t ∈ gTgts E.1, ∀ e ∈ Gs, ∀ t' ∈ gTgts e.1, RFrom s.g.blocks t t' → NotEntry Gs s b t'
  drop : ∀ x q, TW (gTree E.1) x q → x ∉ gTgts E.1 → TW (elEs E') x q ∨
    (∀ e ∈ Gs, ∀ t ∈ gTgts e.1, RFrom s.g.blocks t x → NotEntry Gs s b t) ∨
    OrphA (E' :: Gs) { s.g with re := s.g.re, bo := s.g.bo + 1, blocks := HoonMap.put s.g.blocks s.g.bo b } s.soft q
  hent : ∀ t ∈ gTgts E.1, GEntry s.g.blocks (E :: Gs) t
  soft0 : (∀ e ∈ E :: Gs, gTgts e.1 = []) → ∀ p c, HoonMap.get s.soft p = some c → False

/-- **`tail`'s new top away from its target**: only the riders' entries, the old riders'. -/
theorem tailV1 {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {sur : Sure S} {rs : List (Sure S)} {o : Nat}
    (x q : Nat) (hx : x ≠ o)
    (h : TW (elEs ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ) : GEl S Γ)) x q) :
    TW (elEs ((G, R, γ) : GEl S Γ)) x q := by
  rw [elEs_nextF] at h
  obtain ⟨l, hl, hw⟩ := tw_fEs.mp h
  rcases tw_treeEs.mp hw with ⟨h1, -⟩ | hw
  · exact absurd h1 hx
  · rcases List.mem_cons.mp hl with rfl | hl
    · rw [entries_ofSure] at hw; obtain ⟨_, h, _⟩ := hw; cases h
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
        rw [entries_ofSure] at hw; obtain ⟨_, h, _⟩ := hw; cases h
      · obtain ⟨e, he, h1, h2⟩ := hw
        exact ⟨e, List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_append_right _ he⟩), h1, h2⟩

/-- **`tail`'s old top**: a register of its trees stays (the riders' entries), sits at a target of the goal
(the goal's tree, the riders' roots), or is one of the goal's entries, which `hdrop` places. -/
theorem tailV3 {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {sur : Sure S} {rs : List (Sure S)} {o : Nat}
    {P : Nat → Nat → Prop}
    (hdrop : ∀ x q, TW (gTree G) x q → x ∉ gTgts G →
      TW (elEs ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ) : GEl S Γ)) x q ∨ P x q)
    (x q : Nat) (h : TW (elEs ((G, R, γ) : GEl S Γ)) x q) :
    TW (elEs ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ) : GEl S Γ)) x q ∨ x ∈ gTgts G ∨ P x q := by
  obtain ⟨e, he, h1, h2⟩ := h
  rcases List.mem_append.mp he with he | he
  · by_cases hx : x ∈ gTgts G
    · exact Or.inr (Or.inl hx)
    · exact (hdrop x q ⟨e, he, h1, h2⟩ hx).imp_right Or.inr
  · obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      subst h1; exact Or.inr (Or.inl ht)
    · exact Or.inl ⟨e, List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_append_right _ hl,
        List.mem_append_right _ he⟩), h1, h2⟩

/-- **`htail` of `kuStepsGS_of` at `DFG`, with `DFSide` kept and the new target an entry** (track O51u):
`dfG_emitBlk` / `dfSide_emitBlk` at `E := (G, R)`, `E' := (%next (sur o) o, rs o ++ R)`, `re' := re`, `U` the new
top's registers at `bo` that no old tree has (`TailRun.regs`), under the run facts `TailRun`; `hss` from
`DFSt.sese` at a target of the stack, or `soft0`; the new target `o` is an entry (every jump targets a label
below it, `gEntry_of_jmpBelow`). -/
theorem dfGS_tail [MapKeys Map] {Γ : Type} (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S))
    (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hp : b.par = [])
    (hj : ∀ j ∈ getJmps b.fin, NoA j) (s : GenSf Map) (o : Nat) (s' : GenSf Map)
    (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (D : DFG ((G, R, γ) :: Gs) s) (St : DFSide ((G, R, γ) :: Gs) s)
    (T : TailRun ((G, R, γ) : GEl S Γ)
      (CGoalL.next (ofSure (sur s.g.bo)) (jmp0 s.g.bo), (rs s.g.bo).map ofSure ++ R, γ) Gs s b) :
    DFG ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' ∧
      GEntry s'.g.blocks ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) o := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨rfl, rfl⟩ := emit_eq e' St.drop
  have hss : ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c := fun p c hc => by
    by_cases hne : ∃ e ∈ ((G, R, γ) :: Gs : List (GEl S Γ)), ∃ t, t ∈ gTgts e.1
    · obtain ⟨e, he, t, ht⟩ := hne
      exact ⟨t, D.sese e he t ht p c hc⟩
    · exact (T.soft0 (fun e he => List.eq_nil_iff_forall_not_mem.mpr fun t ht => hne ⟨e, he, t, ht⟩) p c hc).elim
  have hjb : ∀ j ∈ getJmps b.fin, j.there < s.g.bo := fun j hj' =>
    (T.jmp j hj').1.elim (fun h => St.tgt _ (List.mem_cons_self ..) _ h) And.left
  refine ⟨dfG_emitBlk (re' := s.g.re) (U := fun q => TW (elEs ((CGoalL.next (ofSure (sur s.g.bo)) (jmp0 s.g.bo),
      (rs s.g.bo).map ofSure ++ R, γ) : GEl S Γ)) s.g.bo q ∧ q < s.g.re ∧ HoonMap.get s.g.cond q = Option.none ∧
      NoLiveGs ((G, R, γ) : GEl S Γ) Gs s q) hp T.hdf T.hdl (fun z hz => Or.inl (T.hrd z hz).2)
    (fun j hj' => ⟨hj j hj', (T.jmp j hj').1, (T.jmp j hj').2⟩) T.hjt rfl (Nat.le_refl _) D St T.hent hss
    (fun _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (fun x q hx h => tailV1 x q hx h)
    (fun q hq => (T.regs q hq).imp_right fun h => ⟨Or.inr ⟨hq, h⟩, h.1⟩)
    (fun x q h => tailV3 T.drop x q h),
    dfSide_emitBlk hp (fun d hd => (T.hdf d hd).1) (fun z hz => (T.hrd z hz).1) hjb rfl (Nat.le_refl _) St hss
      (fun x q hx h => tailV1 x q hx h) (fun q hq => (T.regs q hq).imp_right And.left),
    gEntry_of_jmpBelow fun k b' j hb' hj' => ?_⟩
  rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
  · exact hjb j hj'
  · exact St.jmp k b' j hb0 hj'

/-- **`htailBond` of `kuStepsGS_of` at `DFG` (`Nw = true`), with `DFSide` kept** (track O51u): `tailBondS` is
`tail` (`dfGS_tail` at `sur`, no new rider), then at an entry `c` `+soft-new` and `+soft-bond` at the fresh
label (`dfGS_newBond`; its premise `FreshT` holds: every jump targets a label below the fresh one, and so does
every target of the stack, `DFSide`), and with no entry nothing (the fresh label is the new top's target, so no
soft key, `DFSt.ent`).  Same ONE premise `TailRun` as `dfGS_tail`. -/
theorem dfGS_tailBond [MapKeys Map] {Γ : Type} (b : Blob) (c : Option SoftCall) (sur : Sure S) (region : List Nat)
    (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hp : b.par = [])
    (hj : ∀ j ∈ getJmps b.fin, NoA j) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : tailBondS (Map := Map) b c sur region s = some (x, s'))
    (D : DFG ((G, R, γ) :: Gs) s) (St : DFSide ((G, R, γ) :: Gs) s)
    (T : TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure sur) (jmp0 s.g.bo), R, γ) Gs s b) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  unfold tailBondS at e
  obtain ⟨o, s1, e1, e⟩ := cms_bind_some e
  obtain ⟨D1, St1, -⟩ := dfGS_tail b (fun _ => sur) (fun _ => []) G R γ Gs hp hj s o s1 e1 D St T
  have ho : o = s.g.bo ∧ s1.g.bo = s.g.bo + 1 := by
    obtain ⟨g', e', rfl⟩ := liftS_some e1
    obtain ⟨rfl, rfl⟩ := emit_eq e' St.drop
    exact ⟨rfl, rfl⟩
  have hF : FreshT Gs s1.g.blocks o := by
    refine ⟨fun k b' j hb' hj' => Nat.ne_of_lt ?_, fun e' he' ht => ?_⟩
    · obtain ⟨g', e', rfl⟩ := liftS_some e1
      obtain ⟨rfl, rfl⟩ := emit_eq e' St.drop
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb0⟩
      · exact (T.jmp j hj').1.elim (fun h => St.tgt _ (List.mem_cons_self ..) _ h) And.left
      · exact St.jmp k b' j hb0 hj'
    · have := St.tgt e' (List.mem_cons_of_mem _ he') o ht
      rw [ho.1] at this; exact Nat.lt_irrefl _ this
  cases c with
  | none =>
    obtain ⟨u, s2, e2, e⟩ := cms_bind_some e
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    have hn : HoonMap.get s1.soft o = Option.none := D1.ent _ (List.mem_cons_self ..) o (List.mem_singleton_self _)
    have hs : s1.isSoft o = false := by simp [GenSf.isSoft, hn]
    simp only [withSoft, hs, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨D1, St1⟩
  | some en =>
    obtain ⟨u, s2, e2, e⟩ := cms_bind_some e
    simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    simp only [withSoft, GenSf.isSoft, HoonMap.get_put, ↓reduceIte, Option.isSome_some] at e
    exact dfGS_newBond o en.kin en.b en.rin en.ned en.sur en.pro en.out en.aux sur region R γ Gs s1 x s' e D1 St1 hF

#check @TailRun
#check @tailV1
#check @tailV3
#check @dfGS_tail
#print axioms dfGS_tail
#check @dfGS_tailBond
#print axioms dfGS_tailBond

/-! ## The fields `htail` and `htailBond` of `kuStepsGS_of` at `DFG ∧ DFSide` (track O51v)

`kuStepsGS_of` lives in `Ska/RawInvCLKUStack.lean` (C13's); these are the lemmas its fields take at the family
`DI := fun Gs s => DFG Gs s ∧ DFSide Gs s`, each under its run record asked at every step of the field (the record
at the pre-state, after the field's own premises). -/

/-- **`htail` of `kuStepsGS_of` at `DFG ∧ DFSide`** (track O51v): `dfGS_tail` at every `tail` step; ONE premise
`hT`: `TailRun` at the pre-state with the new top at `bo` (KIND: run fact, EXECUTED, see `TailRun`). -/
theorem dfGS_htail [MapKeys Map] {Γ : Type}
    (hT : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (s : GenSf Map), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → TailJ G b s.g →
      (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) → DFG ((G, R, γ) :: Gs) s → DFSide ((G, R, γ) :: Gs) s →
      TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure (sur s.g.bo)) (jmp0 s.g.bo), (rs s.g.bo).map ofSure ++ R, γ)
        Gs s b) :
    ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) →
      ∀ (s : GenSf Map) o s', TailJ G b s.g → (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) →
      liftS (emit b : CM Map Nat) s = some (o, s') → DFG ((G, R, γ) :: Gs) s ∧ DFSide ((G, R, γ) :: Gs) s →
      DFG ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' ∧
        DFSide ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' :=
  fun b sur rs G R γ Gs hp hj s o s' htj hre e i =>
    (dfGS_tail b sur rs G R γ Gs hp hj s o s' e i.1 i.2 (hT b sur rs G R γ Gs s hp hj htj hre i.1 i.2)).imp_right
      And.left

/-- **`htailBond` of `kuStepsGS_of` at `DFG ∧ DFSide`, `Nw = true`** (track O51v): `dfGS_tailBond` at every
`tailBond` step; ONE premise `hT`: `TailRun` at the pre-state with the new top at `bo` (KIND: run fact, EXECUTED,
see `TailRun`).  At `Nw = false` the field is `trivial`. -/
theorem dfGS_htailBond [MapKeys Map] {Γ : Type} {Rq : Map SoftCall → List Nat} {Rk : SixRunK S Map}
    (hT : ∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (s : GenSf Map), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → NewFit b c →
      TailJ G b s.g → NewLab c s.g → DFG ((G, R, γ) :: Gs) s → DFSide ((G, R, γ) :: Gs) s →
      TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure sur) (jmp0 s.g.bo), R, γ) Gs s b) :
    NewOn true (∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (region ri : List Nat) (G : CGoalL S)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → NewFit b c →
      ∀ (s : GenSf Map) x s', TailJ G b s.g → NewLab c s.g →
      EpilHist (fun (Gs : List (GEl S Γ)) (s : GenSf Map) => DFG Gs s ∧ DFSide Gs s) Rk c s →
      tailBondS (Map := Map) b c sur region s = some (x, s') →
      DFG ((G, R, γ) :: Gs) s ∧ DFSide ((G, R, γ) :: Gs) s → GXl s.g.re (Rq s.soft ++ (ri ++ sarR (ofSure sur))) →
      DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s') :=
  fun b c sur region _ G R γ Gs hp hj hc s x s' htj hl _ e i _ =>
    dfGS_tailBond b c sur region G R γ Gs hp hj s x s' e i.1 i.2 (hT b c sur G R γ Gs s hp hj hc htj hl i.1 i.2)

#check @dfGS_htail
#print axioms dfGS_htail
#check @dfGS_htailBond
#print axioms dfGS_htailBond

end Raw
end SkaModel
end Formalization
