import lemmas.Ska.DFEndBond

/-! # `DFG` through `tail` (track O51u)

`tail` (`KUBinI.tail`, the fields `tailK`, `brn` at the default) emits a block `b` with no parameter and puts the
goal `%next (ofSure (sur o)) (jmp0 o)` with the riders `rs o ++ R` on top in place of `(G, R)`: `dfG_emitBlk` at
`E := (G, R)`, `E' := (%next (sur o) o, rs ++ R)`, `re' := re` (`+emit` keeps `re`).  The new top's trees away from
`o` are `R`'s entries (`tailV1`); the old top's trees stay, sit at a target of `G`, or are the goal's entries that
`tail` drops (`tailV3`).  What the step reads of the run is ONE premise, the record `TailRun` (KIND: run fact;
EXECUTED at every `tail` / `tailK` / `brn` / tailBond block of the registered compiles and the 396 witnesses,
scratch `track-o51/u/u1.lean`..`u3.lean`, see its doc). -/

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
* `hjt` (d): every target of `E` is reached from a jump target of `b`, or reaches no target of `Gs`;
* `drop` (e): the goal's entries off its targets are in `E'`'s trees or reached from no target of `Gs`;
* `hent`: every target of `E` is an entry of `E :: Gs`;
* `soft0`: a stack with no target has no soft entry.
EXECUTED (scratch `track-o51/u/u2.lean`, log `u2.log`; runner = O51n's `m5.lean` with `tailCk` at the 19 block
sites of `runS` / `callS`): 2682 blocks; every field holds at 2635; see the report of track O51u for the 47
others (`brn`'s test register and the call block's product). -/
structure TailRun {Γ : Type} (E E' : GEl S Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (b : Blob) : Prop where
  hdl : ∀ d ∈ blockDefs b, NoLiveGs E Gs s d
  hdf : ∀ d ∈ blockDefs b, d < s.g.re ∧ HoonMap.get s.g.cond d = Option.none
  hrd : ∀ z, BlockRF b z → z < s.g.re ∧ TW (elEs E') s.g.bo (unproxy s.g.cond z)
  regs : ∀ q, TW (elEs E') s.g.bo q → (∃ x, TW (elEs E) x q) ∨
    (q < s.g.re ∧ HoonMap.get s.g.cond q = Option.none ∧ NoLiveGs E Gs s q)
  jmp : ∀ j ∈ getJmps b.fin, (j.there ∈ gTgts E.1 ∨ (j.there < s.g.bo ∧ OutL s j.there)) ∧
    LiveOut E E' Gs s b j.there
  hjt : ∀ t ∈ gTgts E.1, (∃ j ∈ getJmps b.fin, RFrom s.g.blocks j.there t) ∨
    ∀ e ∈ Gs, ∀ t' ∈ gTgts e.1, ¬ RFrom s.g.blocks t t'
  drop : ∀ x q, TW (gTree E.1) x q → x ∉ gTgts E.1 → TW (elEs E') x q ∨
    ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ¬ RFrom s.g.blocks t x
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
    {P : Nat → Prop}
    (hdrop : ∀ x q, TW (gTree G) x q → x ∉ gTgts G →
      TW (elEs ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ) : GEl S Γ)) x q ∨ P x)
    (x q : Nat) (h : TW (elEs ((G, R, γ) : GEl S Γ)) x q) :
    TW (elEs ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ) : GEl S Γ)) x q ∨ x ∈ gTgts G ∨ P x := by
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

#check @TailRun
#check @tailV1
#check @tailV3
#check @dfGS_tail
#print axioms dfGS_tail

end Raw
end SkaModel
end Formalization
