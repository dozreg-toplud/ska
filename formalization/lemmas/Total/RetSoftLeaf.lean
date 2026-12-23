import lemmas.Total.RetKern
import lemmas.Total.RetLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run` at mono `|`: `+soft-from` returns, and the case `[%0 ax]` (track TOT, 2026-12-17)

At mono `|` a need can have entries at SOFT LABELS (`sofp.gen`), and `[%0 ax]` goes through `+soft-from` (Hoon
5330) before `+from`: every soft entry is named anew.  Its crash sites are `(~(got by sofp.gen) o.e)` and the
assertion `?>  (soft-sane o.e sure.e)` (`softSaneGot`).  The first is guarded by the test before it.  The second
is a clause on the goal:

* (SOFT-SANE), `SoftSaneE s e`: when the label of the entry `e` names a part, no look of `e` is inside the node
  of that part (`softLook p e.sure.lok = some true`).

`+soft-from` retires the label of an entry and puts a fresh one, so the clause has to survive for the entries
still to come: a label below `bo-gen` that names a part afterwards named the same part before (`KeepsS.sofp`),
and every entry is at a label below `bo-gen` (`e.o < s.g.bo`).

Executed (harness HT1, run two, sets `ss`, `cx`, `cy`, `ox`, 264 shards per mode, the goal of every sub-run):
`totSoftSane` 73,909 of 73,909 at mono `|` (22,222 of these goals have a soft entry) and 73,909 of 73,909 at
mono `&`; `totEntOld` the same counts.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The frame with `soft.gen` and `sofp.gen` -/

/-- (The field `bo` repeats `g.keep.bo`; it predates the field `bo` of `Keeps`.)  What an arm keeps of the state with the soft maps: `KeepsR` of `gen`, `bo-gen` does not fall, and a label
below the old `bo-gen` that names a part afterwards named that part before. -/
structure KeepsS (s s' : GenSf TM) : Prop where
  g : KeepsR s.g s'.g
  bo : s.g.bo ≤ s'.g.bo
  sofp : ∀ l, l < s.g.bo → ∀ p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p

theorem KeepsS.refl (s : GenSf TM) : KeepsS s s := ⟨KeepsR.refl _, Nat.le_refl _, fun _ _ _ h => h⟩

theorem KeepsS.trans {s s' s'' : GenSf TM} (h : KeepsS s s') (h' : KeepsS s' s'') : KeepsS s s'' :=
  ⟨h.g.trans h'.g, Nat.le_trans h.bo h'.bo,
    fun l hl p hp => h.sofp l hl p (h'.sofp l (Nat.lt_of_lt_of_le hl h.bo) p hp)⟩

/-- A step of `CM` lifted: the soft maps are the same. -/
theorem KeepsS.of_lift {s s' : GenSf TM} (k : KeepsR s.g s'.g) (b : s.g.bo ≤ s'.g.bo) (e : s'.sofp = s.sofp) :
    KeepsS s s' := ⟨k, b, fun _ _ p h => by rw [e] at h; exact h⟩

/-- `+emit` with `bo-gen`: it grows by one. -/
theorem emit_retB (b : Blob) (g : Gen TM) (hf : FinB g b) :
    Ret (emit b : CM TM Nat) g (fun o g' => KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.bo = g.bo + 1) := by
  refine ((emit_retR b g hf).of_law (Q := fun _ g' => g'.bo = g.bo + 1) fun o g' e => ?_).mono
    fun _ g' h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := e
  cases e'
  split <;> rfl

/-- `+bomb` returns, with `re-gen` and `bo-gen`. -/
theorem bombL_retB (miss : Option Nat) (g : Gen TM) (hm : ∀ x, miss = some x → Blk g x) :
    Ret (bombL miss : CM TM (NextL LS)) g (fun _ g' => KeepsR g g' ∧ g.bo ≤ g'.bo) :=
  Ret.bind (emit_retB _ g (FinB.bom hm)) fun _ _ h => Ret.pure ⟨h.1, by rw [h.2.2.2]; exact Nat.le_succ _⟩

/-- `+simple-next` returns: a goal with a need is handed back as it is, from the same state, and the need made
for another goal has no entry. -/
theorem simpleNextL_retB (goal : CGoalL LS) (g : Gen TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → Look0L laz) (hgb : GoalB g goal) :
    Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧ g.bo ≤ g'.bo ∧ Look0L nex.laz ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex.laz = laz ∧ g' = g) ∨ nex.laz.ents = [])) := by
  cases goal with
  | next laz th =>
    exact Ret.pure ⟨KeepsR.refl g, Nat.le_refl _, h0 laz th rfl, Or.inl ⟨laz, th, rfl, rfl, rfl⟩⟩
  | done =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retB _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans h2.1, by rw [h2.2.2.2]; exact Nat.le_succ _,
      look0L_ofSure_this _, Or.inr rfl⟩
  | pick z o =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retB _ _ (GoalB.brn hgb)) fun o' g2 h2 => ?_
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans h2.1, by rw [h2.2.2.2]; exact Nat.le_succ _,
      look0L_ofSure_this _, Or.inr rfl⟩

/-! ## `+soft-from` -/

/-- (SOFT-SANE) of an entry: when its label names a part, no look of the entry is inside the node of the
part. -/
def SoftSaneE (s : GenSf TM) (e : LazyEnt LS) : Prop :=
  ∀ p, HoonMap.get s.sofp e.o = some p → softLook p e.sure.lok = some true ∧ (p.node = 0 ∨ p.pre ≠ 0)

/-- `+soft-name` returns: the label is `bo-gen`. -/
theorem softName_ret (p : SoftPart) (s : GenSf TM) :
    Ret (softName p : CMS TM Nat) s (fun n s' => n = s.g.bo ∧
      s' = { g := { s.g with bo := s.g.bo + 1 }, soft := s.soft, sofp := HoonMap.put s.sofp s.g.bo p }) :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- The gate of `+soft-from` returns at an entry with (SOFT-SANE), and the entry keeps its need. -/
theorem softFromEnt_ret (ax : Nat) {e : LazyEnt LS} {s : GenSf TM} (h : SoftSaneE s e) :
    Ret (softFromEnt ax e : CMS TM (LazyEnt LS)) s (fun e' s' => e'.sure = e.sure ∧ KeepsS s s') := by
  unfold softFromEnt
  refine Ret.bind (P := fun p s' => HoonMap.get s.sofp e.o = p ∧ s = s') ⟨_, s, rfl, rfl, rfl⟩ fun q s1 hq => ?_
  obtain ⟨rfl, rfl⟩ := hq
  cases hq : HoonMap.get s.sofp e.o with
  | none => exact Ret.pure ⟨rfl, KeepsS.refl s⟩
  | some p =>
    have hl := (h p hq).1
    have hz : ¬ (p.node ≠ 0 ∧ p.pre = 0) := fun hc => (h p hq).2.elim hc.1 (fun h1 => h1 hc.2)
    refine Ret.bind (P := fun q s' => p = q ∧ s = s') ⟨p, s, by simp [softSaneGot, hq, hl], rfl, rfl⟩
      fun q s2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    simp only [if_neg hz]
    refine Ret.bind (P := fun _ s' => s' = { s with sofp := HoonMap.del s.sofp e.o }) ⟨(), _, rfl, rfl⟩
      fun _ s3 h3 => ?_
    subst h3
    refine Ret.bind (softName_ret _ _) fun n s4 h4 => ?_
    obtain ⟨rfl, rfl⟩ := h4
    refine Ret.pure ⟨rfl, ⟨⟨Keeps.same rfl rfl rfl (Nat.le_succ _), Nat.le_refl _⟩, Nat.le_succ _,
      fun l hl p' hp' => ?_⟩⟩
    have hp'' : HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo _) l = some p' := hp'
    rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hl), HoonMap.get_del] at hp''
    split at hp''
    · cases hp''
    · exact hp''

/-- The `spin` of `+soft-from` returns when every entry has (SOFT-SANE) and is at a label below `bo-gen`. -/
theorem softFromEnts_ret (ax : Nat) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, SoftSaneE s e ∧ e.o < s.g.bo) →
    Ret (softFromEnts ax es : CMS TM (List (LazyEnt LS))) s (fun es' s' => KeepsS s s' ∧
      ∀ e' ∈ es', ∃ e ∈ es, e'.sure = e.sure) := by
  intro es
  induction es with
  | nil => intro s _; exact Ret.pure ⟨KeepsS.refl s, fun _ h => by cases h⟩
  | cons e rest ih =>
    intro s h
    simp only [softFromEnts]
    refine Ret.bind (softFromEnt_ret ax (h e List.mem_cons_self).1) fun e1 s1 ⟨ee, k1⟩ => ?_
    have hrest : ∀ e2 ∈ rest, SoftSaneE s1 e2 ∧ e2.o < s1.g.bo := fun e2 he2 => by
      obtain ⟨hs, ho⟩ := h e2 (List.mem_cons_of_mem _ he2)
      exact ⟨fun p hp => hs p (k1.sofp _ ho p hp), Nat.lt_of_lt_of_le ho k1.bo⟩
    refine Ret.bind (ih s1 hrest) fun r s2 ⟨k2, hr⟩ => ?_
    refine Ret.pure ⟨k1.trans k2, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨e, List.mem_cons_self, ee⟩
    · obtain ⟨e2, he2, e2e⟩ := hr e' he'
      exact ⟨e2, List.mem_cons_of_mem _ he2, e2e⟩

/-- **`+soft-from` returns** when every entry of the need has (SOFT-SANE) and is at a label below `bo-gen`.  The
sure part is the same and every entry has the need of an old entry. -/
theorem softFrom_ret {ax : Nat} {laz : Lazy LS} {s : GenSf TM}
    (h : ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo) :
    Ret (softFrom ax laz : CMS TM (Lazy LS)) s (fun laz' s' => KeepsS s s' ∧ laz'.sure = laz.sure ∧
      ∀ e' ∈ laz'.ents, ∃ e ∈ laz.ents, e'.sure = e.sure) := by
  obtain ⟨es', s', e, k, hes⟩ := softFromEnts_ret ax laz.ents s h
  unfold softFrom
  by_cases hE : laz.ents.isEmpty = true
  · exact ⟨laz, s, by simp [hE], KeepsS.refl s, rfl, fun e' he' => ⟨e', he', rfl⟩⟩
  · by_cases hA : (!(laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true
    · exact ⟨laz, s, by simp only [hE, hA]; rfl, KeepsS.refl s, rfl, fun e' he' => ⟨e', he', rfl⟩⟩
    · refine ⟨⟨laz.sure, es'⟩, s', ?_, k, rfl, hes⟩
      simp only [hE, hA]
      show ((softFromEnts ax laz.ents s).bind fun p => some ((⟨laz.sure, p.1⟩ : Lazy LS), p.2)) = _
      rw [e]; rfl

/-! ## The case `[%0 ax]` at mono `|` -/

/-- **`[%0 ax]` returns at mono `|`** toward every goal whose need has (LOOK0), (SOFT-SANE) at every entry, and
every entry at a label below `bo-gen`. -/
theorem runLCS2_n0_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (ax : Nat)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th →
      Look0L laz ∧ ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo) (hgb : GoalB s.g goal) :
    Ret (runLCS2 env snd sup (Nomm.n0 ax) goal region) s (fun _ s' => KeepsS s s') := by
  simp only [runLCS2]
  split
  · exact (Ret.liftS (bombL_retB _ s.g (by miss_blk goal hgb))).mono fun _ s' h => KeepsS.of_lift h.1.1 h.1.2 h.2.2
  · rename_i hax0
    refine Ret.bind (Ret.liftS (simpleNextL_retB goal s.g (fun laz th e => (h0 laz th e).1) hgb)) fun nex s1 h => ?_
    obtain ⟨⟨k1, b1, l1, hc⟩, -, hsofp⟩ := h
    have ks1 : KeepsS s s1 := KeepsS.of_lift k1 b1 hsofp
    split
    · exact Ret.pure ks1
    · rename_i hax1
      have hents : ∀ e ∈ nex.laz.ents, SoftSaneE s1 e ∧ e.o < s1.g.bo := by
        rcases hc with ⟨laz, th, rfl, el, eg⟩ | hnil
        · intro e he
          rw [el] at he
          obtain ⟨hs, ho⟩ := (h0 laz th rfl).2 e he
          exact ⟨fun p hp => hs p (by rw [hsofp] at hp; exact hp), by rw [eg]; exact ho⟩
        · intro e he; rw [hnil] at he; cases he
      refine Ret.bind (softFrom_ret (ax := ax) hents) fun laz' s2 ⟨k2, es, hes⟩ => ?_
      have hl' : Look0L laz' :=
        ⟨by rw [es]; exact l1.1, fun e' he' => by
          obtain ⟨e, he, ee⟩ := hes e' he'
          rw [ee]; exact l1.2 e he⟩
      obtain ⟨laz'', e, -, -⟩ := fromL_ret (ax := ax) (by omega) hl'
      rw [e]
      exact Ret.pure (ks1.trans k2)

/-- **`runModel` at mono `|` returns on `[%0 ax]`**. -/
theorem runModel_soft_n0_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (ax : Nat)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (h0 : ∀ laz th, goal = CGoalL.next laz th →
      Look0L laz ∧ ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo) (hgb : GoalB s.g goal) :
    ∃ r, runModel false env snd sup (Nomm.n0 ax) goal region s = some r := by
  show ∃ r, runLCS2 env snd sup (Nomm.n0 ax) goal region s = some r
  exact (runLCS2_n0_ret env snd sup ax goal region s h0 hgb).some

end Formalization.SkaModel.Total
