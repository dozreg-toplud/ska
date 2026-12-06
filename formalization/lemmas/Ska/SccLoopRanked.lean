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

/-- **`+bake-need-ord` builds canonical shapes**: its cells come out of `+cons-need`. -/
theorem canon_bakeNeedOrd : ∀ (n : NeedOrd) (k : Sock), Canon (bakeNeedOrd n k)
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, k => by unfold bakeNeedOrd; split <;> trivial
  | NeedOrd.pair p q, k => by
    unfold bakeNeedOrd; split
    · trivial
    · exact canon_consOrd (canon_bakeNeedOrd p _) (canon_bakeNeedOrd q _)
  | NeedOrd.both h t, k => by
    unfold bakeNeedOrd; split
    · trivial
    · have hc := canon_consOrd (canon_bakeNeedOrd h (So.hed k)) (canon_bakeNeedOrd t (So.tel k))
      change Canon (consOrdB _ _) at hc
      split
      · next x y e => rw [e] at hc; exact ⟨hc.2.1, hc.2.2⟩
      · trivial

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

/-- The `%done` compile of a member gives a canonical `need-new`: `+bake-need` of the need of the
registers, whose shape is `+bake-need-ord` of its shape (`bakeGo_ord`). -/
theorem canon_memDoneMS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {m : MemInfo} {o : Out NeedOrd}
    (h : memDoneMS2 env snd m = some o) : Canon o.nn := by
  unfold memDoneMS2 at h
  obtain ⟨⟨nex, g1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨ord, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨nedF, _⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨sur, -, rfl⟩ := Option.map_eq_some_iff.1 h
  show Canon (needToOrd (bakeGo nedF _ []).1)
  rw [bakeGo_ord]; exact canon_bakeNeedOrd _ _

/-- **Every compile of `cfgRealS2` gives a canonical `need-new`**, at every mode (track W1 had
`%must`; track W6 every mode): `+bake-need-ord` of the collapsed shape in a sweep, the shape of
`+bake-need` on `%done` (`canon_memDoneMS2`), or `[%none ~]` where the model has no run. -/
theorem canon_compRealS2 (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (b : Noun) (mode : Mode)
    (vn vs : Noun → NeedOrd) : Canon (compRealS2 r snd b mode vn vs).nn := by
  cases mode with
  | done =>
    show Canon ((memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn
    cases e : memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b) with
    | none => trivial
    | some o => exact canon_memDoneMS2 e
  | may =>
    show Canon ((sweepM r Mode.may (envView r.env r.scc vn vs) (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn
    simp only [sweepM]
    cases r.laze Mode.may (envView r.env r.scc vn vs) (r.info b) with
    | none => trivial
    | some p => exact canon_bakeNeedOrd _ _
  | must =>
    show Canon ((sweepM r Mode.must (envView r.env r.scc vn vs) (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn
    simp only [sweepM]
    cases r.laze Mode.must (envView r.env r.scc vn vs) (r.info b) with
    | none => trivial
    | some p => exact canon_bakeNeedOrd _ _

/-- **`Canon` is an `EntKeep` invariant of every real configuration** (track W6): every compile
gives a canonical `need-new` (`canon_compRealS2`) and the kept join keeps it (`kept_canon`).  So
every entry of `map-local` at every state the loop reaches from no entry is canonical. -/
theorem entKeep_real (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun) :
    EntKeep (cfgRealS2 r snd order kids) (fun _ p => Canon p) :=
  ⟨fun b m vn vs => canon_compRealS2 r snd b m vn vs, fun _ a p hp => kept_canon a p _ hp⟩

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
#check @entKeep_real

end Formalization.SkaModel.SccLoop
