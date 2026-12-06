import lemmas.Ska.SccLoopSoft2Shape
import lemmas.Ska.SccLoopTotal
import lemmas.Ska.ShapeDone

/-! # The real configuration is `Ranked` (track W1, 2026-12-06)

`Ranked` (`Ska/SccLoopTotal.lean`) asks an invariant of the entries that every `need-new` of a
`%must` compile has and the join keeps, a potential the join lowers at a change, and a size
`+meet-sure` lowers at a change.  On a configuration whose join is `+msg-need-ord-kept` under a
cape per member and whose meet is `+meet-sure` (every real configuration: `cfgReal`, `cfgRealS`,
`cfgRealS2` and their `lazeReal` instances), they are:
* the invariant `Canon` (no `[[%none ~] [%none ~]]` inside): `kept_canon` keeps it, and every
  `need-new` is `+bake-need-ord` of something, which is canonical (`canon_bakeNeedOrd`: it builds
  its cells with `+cons-need`); executed on the 2,487 sweep compiles of the registered sets before it
  was proved (report W1, aim 0);
* the potential `pot` of the member's cape: `kept_pot`;
* the size `sureSz` (`none` 0, `this` 1, a split `2 +`, the noun and its parts `3 +`):
  `meetSure_sz`.  A `%both` must weigh more than a split of the same halves: `+meet-sure` of a
  split with a `%both` is a split.
`ranked_real`: the configuration `cfgRealSS2` is `Ranked`, at every `RealCfg`, laze, `+sound` test,
order and kids; it replaces the field `ranked` that `LoopLeft` and `LoopOwn` had until track W1. -/

namespace Formalization.SkaModel.SccLoop

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-- **A size of shapes that `+meet-sure` lowers**: `none` 0, `this` 1, a split `2 +`, the noun and
its parts `3 +`. -/
def sureSz : NeedOrd → Nat
  | NeedOrd.none => 0
  | NeedOrd.this => 1
  | NeedOrd.pair p q => 2 + sureSz p + sureSz q
  | NeedOrd.both h t => 3 + sureSz h + sureSz t

/-- The end of `+meet-sure` on halves that each stayed or shrank: the cell of the old halves
(`%both` when `bo`), or smaller. -/
theorem meetEnd_sz (bo : Bool) {h t h' t' : NeedOrd} (hh : h = h' ∨ sureSz h < sureSz h')
    (ht : t = t' ∨ sureSz t < sureSz t') :
    meetEnd bo h t = (if bo then NeedOrd.both h' t' else NeedOrd.pair h' t') ∨
      sureSz (meetEnd bo h t) < sureSz (if bo then NeedOrd.both h' t' else NeedOrd.pair h' t') := by
  unfold meetEnd
  rcases consOrd_cases h t with ⟨e, _, _⟩ | e <;> rw [e]
  · right; cases bo <;> simp [sureSz] <;> omega
  · cases bo <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      rcases hh with rfl | hh <;> rcases ht with rfl | ht <;>
      first | (left; rfl) | (right; simp only [sureSz]; omega)

/-- `+meet-sure` of a split with a `%both`: a split, or `this`, so smaller than the `%both`. -/
theorem meetEnd_sz_both {h t h' t' : NeedOrd} (hh : h = h' ∨ sureSz h < sureSz h')
    (ht : t = t' ∨ sureSz t < sureSz t') :
    sureSz (meetEnd false h t) < sureSz (NeedOrd.both h' t') := by
  have := meetEnd_sz false hh ht
  simp only [Bool.false_eq_true, if_false] at this
  rcases this with e | e
  · rw [e]; simp only [sureSz]; omega
  · simp only [sureSz] at e ⊢; omega

/-- **`+meet-sure` with the entry `w` gives `w` or a smaller shape.** -/
theorem meetSure_sz : ∀ s w : NeedOrd, meetSure s w = w ∨ sureSz (meetSure s w) < sureSz w := by
  intro s
  induction s with
  | none => intro w; cases w <;> simp [meetSure, sureSz] <;> omega
  | this => intro w; cases w <;> simp [meetSure, sureSz] <;> omega
  | pair p q ihp ihq =>
    intro w
    by_cases e : NeedOrd.pair p q = w
    · left; simp only [meetSure, if_pos e]
    cases w with
    | none => simp [meetSure]
    | this => simp [meetSure]
    | pair p' q' =>
      simp only [meetSure, if_neg e]
      simpa using meetEnd_sz false (ihp p') (ihq q')
    | both h' t' =>
      simp only [meetSure, if_neg e]
      exact Or.inr (meetEnd_sz_both (ihp h') (ihq t'))
  | both h t ihh iht =>
    intro w
    by_cases e : NeedOrd.both h t = w
    · left; simp only [meetSure, if_pos e]
    cases w with
    | none => simp [meetSure]
    | this => simp [meetSure]
    | pair p' q' =>
      simp only [meetSure, if_neg e]
      simpa using meetEnd_sz false (ihh p') (iht q')
    | both h' t' =>
      simp only [meetSure, if_neg e]
      simpa using meetEnd_sz true (ihh h') (iht t')

/-- The author's normal form (`OrdAlloc`, the two `?<` of `+need-ord-alloc-regs`) is canonical. -/
theorem canon_of_ordAlloc : ∀ {n : NeedOrd}, OrdAlloc n → Canon n
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.pair _ _, ⟨hp, hq, hn⟩ => ⟨hn, canon_of_ordAlloc hp, canon_of_ordAlloc hq⟩
  | NeedOrd.both _ _, ⟨hh, ht, _⟩ => ⟨canon_of_ordAlloc hh, canon_of_ordAlloc ht⟩

/-- **`+bake-need-ord` builds shapes in the author's normal form** (track W12): its cells come out
of `+cons-need`, and a `%both` only from a cell of `+cons-need`. -/
theorem ordAlloc_bakeNeedOrd : ∀ (n : NeedOrd) (k : Sock), OrdAlloc (bakeNeedOrd n k)
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, k => by unfold bakeNeedOrd; split <;> trivial
  | NeedOrd.pair p q, k => by
    unfold bakeNeedOrd; split
    · trivial
    · exact ordAlloc_consOrd (ordAlloc_bakeNeedOrd p _) (ordAlloc_bakeNeedOrd q _)
  | NeedOrd.both h t, k => by
    unfold bakeNeedOrd; split
    · trivial
    · have hc := ordAlloc_consOrd (ordAlloc_bakeNeedOrd h (So.hed k)) (ordAlloc_bakeNeedOrd t (So.tel k))
      change OrdAlloc (consOrdB _ _) at hc
      split
      · next x y e => rw [e] at hc; exact hc
      · trivial

/-- **`+bake-need-ord` builds canonical shapes** (`ordAlloc_bakeNeedOrd`). -/
theorem canon_bakeNeedOrd (n : NeedOrd) (k : Sock) : Canon (bakeNeedOrd n k) :=
  canon_of_ordAlloc (ordAlloc_bakeNeedOrd n k)

/-- **The kept join keeps the author's normal form** (track W12; W9's open lemma), and gives
`[%none ~]` only from two.  Unlike `Canon` (`kept_canon`), the new shape must be in the form too:
`msgOrdKept [%both [%none ~] [%none ~]] [%none ~] [& &]` is the new shape itself (W9's witness). -/
theorem kept_alloc : ∀ (new old : NeedOrd) (less : Cape), OrdAlloc new → OrdAlloc old →
    OrdAlloc (msgOrdKept new old less) ∧
      (msgOrdKept new old less = NeedOrd.none → new = NeedOrd.none ∧ old = NeedOrd.none) := by
  intro new
  induction new with
  | none =>
    intro old less hn ho
    unfold msgOrdKept; split
    · rename_i e; subst e; exact ⟨hn, fun h => ⟨rfl, rfl⟩⟩
    · cases old with
      | none => exact absurd rfl ‹_›
      | this => exact ⟨trivial, fun h => by cases h⟩
      | pair p q => exact msgOrd_alloc _ _ _ hn ho
      | both h t => exact msgOrd_alloc _ _ _ hn ho
  | this =>
    intro old less hn ho
    unfold msgOrdKept; split
    · rename_i e; subst e; exact ⟨hn, fun h => by cases h⟩
    · cases old with
      | none => exact msgOrd_alloc _ _ _ hn ho
      | this => exact ⟨trivial, fun h => by cases h⟩
      | pair p q => exact msgOrd_alloc _ _ _ hn ho
      | both h t => exact msgOrd_alloc _ _ _ hn ho
  | pair p q ihp ihq =>
    intro old less hn ho
    obtain ⟨hp, hq, hpq⟩ := hn
    unfold msgOrdKept; split
    · rename_i e; subst e; exact ⟨⟨hp, hq, hpq⟩, fun h => by cases h⟩
    · cases old with
      | none => exact msgOrd_alloc _ _ _ ⟨hp, hq, hpq⟩ ho
      | this => exact ⟨trivial, fun h => by cases h⟩
      | pair p' q' =>
        obtain ⟨hp', hq', -⟩ := ho
        have h1 := ihp p' (capeHed less) hp hp'
        have h2 := ihq q' (capeTel less) hq hq'
        refine ⟨ordAlloc_consOrd h1.1 h2.1, fun e => ?_⟩
        by_cases e2 : msgOrdKept p p' (capeHed less) = NeedOrd.none ∧ msgOrdKept q q' (capeTel less) = NeedOrd.none
        · exact absurd ⟨(h1.2 e2.1).1, (h2.2 e2.2).1⟩ hpq
        · change consOrd (msgOrdKept p p' (capeHed less)) (msgOrdKept q q' (capeTel less)) = NeedOrd.none at e
          rw [consOrd_of_ne e2] at e; cases e
      | both h t =>
        obtain ⟨hh, ht, -⟩ := ho
        have h1 := ihp h (capeHed less) hp hh
        have h2 := ihq t (capeTel less) hq ht
        exact ⟨⟨h1.1, h2.1, fun e => hpq ⟨(h1.2 e.1).1, (h2.2 e.2).1⟩⟩, fun e => by cases e⟩
  | both h t ihh iht =>
    intro old less hn ho
    obtain ⟨hh, ht, hht⟩ := hn
    unfold msgOrdKept; split
    · rename_i e; subst e; exact ⟨⟨hh, ht, hht⟩, fun h => by cases h⟩
    · cases old with
      | none => exact msgOrd_alloc _ _ _ ⟨hh, ht, hht⟩ ho
      | this => exact ⟨trivial, fun h => by cases h⟩
      | pair p q =>
        obtain ⟨hp, hq, -⟩ := ho
        have h1 := ihh p (capeHed less) hh hp
        have h2 := iht q (capeTel less) ht hq
        exact ⟨⟨h1.1, h2.1, fun e => hht ⟨(h1.2 e.1).1, (h2.2 e.2).1⟩⟩, fun e => by cases e⟩
      | both h' t' =>
        obtain ⟨hh', ht', -⟩ := ho
        have h1 := ihh h' (capeHed less) hh hh'
        have h2 := iht t' (capeTel less) ht ht'
        exact ⟨⟨h1.1, h2.1, fun e => hht ⟨(h1.2 e.1).1, (h2.2 e.2).1⟩⟩, fun e => by cases e⟩

/-- **`Ranked` of a configuration whose join is `+msg-need-ord-kept` under the cape `cape b` of
each member and whose meet is `+meet-sure`, when every `%must` compile gives a canonical
`need-new`**: the invariant `Canon` (`kept_canon`), the potential `pot` (`kept_pot`), the size
`sureSz` (`meetSure_sz`). -/
def rankedKept {B : Type} [DecidableEq B] (c : Cfg B NeedOrd) (cape : B → Cape)
    (hmsg : c.msg = fun b a p => msgOrdKept a p (cape b)) (hmeet : c.meet = meetSure)
    (hcan : ∀ b (vn vs : B → NeedOrd), Canon (c.comp b Mode.must vn vs).nn) : Ranked c where
  inv _ p := Canon p
  pt b p := pot (cape b) p
  sz := sureSz
  inv_comp := hcan
  inv_msg b vn vs h := by rw [hmsg]; exact kept_canon _ _ _ h
  up b vn vs h hne := by rw [hmsg] at hne ⊢; exact (kept_pot _ _ _ h).resolve_left hne
  meet_lt s w h := by rw [hmeet] at h ⊢; exact (meetSure_sz s w).resolve_left h

/-- The `%done` compile of a member gives `+bake-need-ord` of a shape: every predicate `P` of
`+bake-need-ord`'s outputs holds of its `need-new` (the shape of `+bake-need` is `+bake-need-ord`
of the shape, `bakeGo_ord`). -/
theorem memDoneMS2_all {P : NeedOrd → Prop} (hb : ∀ n k, P (bakeNeedOrd n k)) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {m : MemInfo} {o : Out NeedOrd}
    (h : memDoneMS2 env snd m = some o) : P o.nn := by
  unfold memDoneMS2 at h
  obtain ⟨⟨nex, g1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨ord, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨nedF, _⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sur, -, rfl⟩ := Option.map_eq_some_iff.1 h
  show P (needToOrd (bakeGo nedF _ []).1)
  rw [bakeGo_ord]; exact hb _ _

/-- The `%done` compile of a member gives a canonical `need-new`. -/
theorem canon_memDoneMS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {m : MemInfo} {o : Out NeedOrd}
    (h : memDoneMS2 env snd m = some o) : Canon o.nn :=
  memDoneMS2_all canon_bakeNeedOrd h

/-- **Every compile of `cfgRealS2` gives `+bake-need-ord` of a shape or `[%none ~]`**, at every
mode (track W1 had `Canon` on `%must`; track W6 every mode; track W12 any predicate of these):
`+bake-need-ord` of the collapsed shape in a sweep, the shape of `+bake-need` on `%done`
(`memDoneMS2_all`), or `[%none ~]` where the model has no run. -/
theorem compRealS2_all {P : NeedOrd → Prop} (h0 : P NeedOrd.none) (hb : ∀ n k, P (bakeNeedOrd n k))
    (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (b : Noun) (mode : Mode)
    (vn vs : Noun → NeedOrd) : P (compRealS2 r snd b mode vn vs).nn := by
  cases mode with
  | done =>
    show P ((memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn
    cases e : memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b) with
    | none => exact h0
    | some o => exact memDoneMS2_all hb e
  | may =>
    show P ((sweepM r Mode.may (envView r.env r.scc vn vs) (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn
    simp only [sweepM]
    cases r.laze Mode.may (envView r.env r.scc vn vs) (r.info b) with
    | none => exact h0
    | some p => exact hb _ _
  | must =>
    show P ((sweepM r Mode.must (envView r.env r.scc vn vs) (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn
    simp only [sweepM]
    cases r.laze Mode.must (envView r.env r.scc vn vs) (r.info b) with
    | none => exact h0
    | some p => exact hb _ _

/-- **Every compile of `cfgRealS2` gives a canonical `need-new`** (`compRealS2_all`). -/
theorem canon_compRealS2 (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (b : Noun) (mode : Mode)
    (vn vs : Noun → NeedOrd) : Canon (compRealS2 r snd b mode vn vs).nn :=
  compRealS2_all (P := Canon) trivial canon_bakeNeedOrd r snd b mode vn vs

/-- **An `EntKeep` invariant of every real configuration** (track W12, generalizing W6's
`entKeep_real`): a predicate of shapes that `[%none ~]` and every output of `+bake-need-ord` have
(`compRealS2_all`) and that the kept join of two shapes that have it keeps.  So every entry of
`map-local` at every state the loop reaches from no entry has it. -/
theorem entKeep_of_bake {P : NeedOrd → Prop} (h0 : P NeedOrd.none) (hb : ∀ n k, P (bakeNeedOrd n k))
    (hk : ∀ a p less, P a → P p → P (msgOrdKept a p less))
    (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun) :
    EntKeep (cfgRealS2 r snd order kids) (fun _ p => P p) :=
  ⟨fun b m vn vs => compRealS2_all h0 hb r snd b m vn vs, fun _ a p ha hp => hk a p _ ha hp⟩

/-- **`Canon` is an `EntKeep` invariant of every real configuration** (track W6; `kept_canon`). -/
theorem entKeep_real (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun) :
    EntKeep (cfgRealS2 r snd order kids) (fun _ p => Canon p) :=
  entKeep_of_bake (P := Canon) trivial canon_bakeNeedOrd (fun a p less _ hp => kept_canon a p less hp) r snd order kids

/-- **The author's normal form `OrdAlloc` is an `EntKeep` invariant of every real configuration**
(track W12; `ordAlloc_bakeNeedOrd`, `kept_alloc`): every entry of `map-local` is accepted by
`+need-ord-alloc-regs`. -/
theorem entKeep_alloc (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun) :
    EntKeep (cfgRealS2 r snd order kids) (fun _ p => OrdAlloc p) :=
  entKeep_of_bake (P := OrdAlloc) trivial ordAlloc_bakeNeedOrd (fun a p less ha hp => (kept_alloc a p less ha hp).1)
    r snd order kids

/-- **THE REAL CONFIGURATION IS `Ranked`**: `cfgRealSS2`, the configuration of the loop gate
(`LoopOwn`, `LoopLeft`), at every `RealCfg`, laze, `+sound` test, order and kids. -/
noncomputable def ranked_real (r : RealCfg) (x : ShapeX) (snd : Nomm → NeedOrd → Bool)
    (order : List Noun) (kids : Noun → List Noun) : Ranked (cfgRealSS2 r x snd order kids) :=
  rankedKept _ (fun b => (r.info b).cape) rfl rfl
    (fun b vn vs => canon_compRealS2 { r with laze := lazeReal x } snd b Mode.must vn vs)

#check @ranked_real
#check @rankedKept
#check @meetSure_sz
#check @canon_bakeNeedOrd
#check @canon_compRealS2
#check @canon_of_ordAlloc
#check @ordAlloc_bakeNeedOrd
#check @kept_alloc
#check @memDoneMS2_all
#check @compRealS2_all
#check @entKeep_of_bake
#check @entKeep_alloc
#check @entKeep_real

end Formalization.SkaModel.SccLoop
