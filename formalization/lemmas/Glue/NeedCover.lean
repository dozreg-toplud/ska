import lemmas.Glue.SoftReads
import lemmas.Ska.RunShape
import lemmas.Ska.ShapeColAlgFix
import lemmas.Glue.SweepNormal

/-! # `NeedCover` against `+run-shape` (track SR3)

`NeedCover lib k np f` (`Glue/SoftReads.lean`, kind C) asks that `+mink` on `f` give one result,
FUEL FOR FUEL, on two subjects of the sock `k` that differ only where `np` reads nothing; F2's link to
the compiler (`rebuildMink_of_kept`) asks it at the plain need `bakeNeedOrd n b.less`.

## 1. It is false where `+run-shape` drops a pure call

`+run-shape` (line 4474, model `Comp.runShape`, case `%2` with `info`) DROPS the subject need of a
call whose product is not used when the callee is `pure` ("no crashes + no hints", `eval-finalized`):
`$(nomm p.nomm, goal [%next none])`.  `+mink` still runs the dropped call, and the depth of that run
(the fuel of `minkF`, one level per recursion) depends on the subject the need no longer reads.  So two
subjects that differ only where the need reads nothing can run out of fuel at different levels:
**`not_needCover_drop`** (a witness: the callee `dropC`, `?:(=(0 .) 0 +(+(+(0))))` on its whole
subject, is pure and total, `dropC_total`; the caller `dropF` is `=>((dropC .) 0)`; `+run-shape` gives
the empty laze on it, `dropShape`, whose collapse and `+laze-may` are `%none`, `dropNeed`; and at fuel
`5` `+mink` gives `0` on the subject `0` and runs out on `1`).  The need is sound for the RESULT of
`+mink` (both runs end, with `0`); only the fuel differs.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Compiler

/-! ## 1. The witness -/

/-- The callee, `?:(=(0 .) 0 +(+(+(0))))`: `[6 [5 [0 1] [1 0]] [1 0] [4 [4 [4 [1 0]]]]]`; pure (no
crash, no hint) and total, with a depth that depends on its subject. -/
def dropC : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 0))))
    (C (C (A 1) (A 0)) (C (A 4) (C (A 4) (C (A 4) (C (A 1) (A 0)))))))

/-- The caller: `[7 [2 [0 1] [1 dropC]] [1 0]]`, the call's product unused. -/
def dropF : Noun := C (A 7) (C (C (A 2) (C (C (A 0) (A 1)) (C (A 1) dropC))) (C (A 1) (A 0)))

/-- The sock that knows nothing. -/
def sockNo : Sock := Sock.mk Cape.no (A 0)

/-- The callee's bell. -/
def dropBell : Bell := ⟨sockNo, dropC⟩

/-- The caller's nomm (the call known: `info = [dropBell ~]`). -/
def dropNomm : Nomm :=
  Nomm.n7 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 dropC) (some (dropBell, Option.none))) (Nomm.n1 (A 0))

/-- An environment in which the callee is pure (its need, sure need and code do not matter: the call
is dropped). -/
def dropEnv : ShapeEnv where
  need _ := some NeedOrd.this
  sure _ := NeedOrd.none
  jet _ := false
  pure _ := some true
  cod _ := Option.none

/-- A set as a list (local: no proof reads it but the witness). -/
structure DropSet where
  l : List Nat

instance : HoonSet DropSet where
  empty := ⟨[]⟩
  toList s := s.l
  put s x := if x ∈ s.l then s else ⟨s.l ++ [x]⟩
  uni a b := ⟨a.l ++ b.l.filter (fun x => x ∉ a.l)⟩
  isEmpty s := s.l.isEmpty
  small s := s.l.all (· == 1)
  toNoun _ := A 0
  mem_empty x := by simp
  mem_put s x y := by
    show y ∈ (if x ∈ s.l then s else (⟨s.l ++ [x]⟩ : DropSet)).l ↔ y = x ∨ y ∈ s.l
    by_cases h : x ∈ s.l
    · simp only [h, if_true]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact h
        · exact h'
    · simp only [h, if_false, List.mem_append, List.mem_singleton]
      exact Or.comm
  mem_uni a b y := by
    show y ∈ a.l ++ b.l.filter (fun x => x ∉ a.l) ↔ _
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases h : y ∈ a.l <;> simp [h]
  isEmpty_iff s := by simp [List.isEmpty_iff]
  small_iff s := by simp
  toNoun_empty := rfl

/-- **`+run-shape` drops the call**: on the caller, from the start state, the laze is empty. -/
theorem dropShape :
    runShape (S := DropSet) dropEnv Option.none dropNomm GoalS.done ⟨0, HoonSet.empty⟩
      = some (noneL, ⟨0, HoonSet.empty⟩) := by
  rfl

/-- **The plain need is `%none`**, collapsed (`%must`) or not (`%may`), and baked. -/
theorem dropNeed (fuel : Nat) :
    lazeCollapse (S := DropSet) (fuel + 1) noneL Cape.no = some NeedOrd.none ∧
    lazeMay (S := DropSet) noneL Cape.no = some NeedOrd.none ∧
    bakeNeedOrd NeedOrd.none sockNo = NeedOrd.none := by
  refine ⟨?_, rfl, rfl⟩
  rfl

/-- **The callee is pure and total**: on every subject `+mink` ends on it at fuel `5`, with `0` or
`3`, and no crash. -/
theorem dropC_total (lib : Lib) (gul : Noun) (tm : Trace) (s : Noun) :
    minkF lib gul 5 tm s dropC = some (Tone.zero (if s = A 0 then A 0 else A 3)) := by
  by_cases h : s = A 0
  · subst h; rfl
  · simp [minkF, minkStep, dropC, tbind, eqCode, h]

/-- **`NeedCover` IS FALSE AT A DROPPED PURE CALL**: the plain need of `dropF` is `%none`
(`dropShape`, `dropNeed`), every subject fits `sockNo` and `Diff NeedOrd.none` holds of any two, but
at fuel `5` `+mink` ends on the subject `0` and runs out on `1`. -/
theorem not_needCover_drop (lib : Lib) : ¬ NeedCover lib sockNo NeedOrd.none dropF := by
  intro h
  have e := h (A 0) (A 1) trivial trivial trivial (A 0) 5 []
  have e0 : minkF lib (A 0) 5 [] (A 0) dropF = some (Tone.zero (A 0)) := rfl
  have e1 : minkF lib (A 0) 5 [] (A 1) dropF = Option.none := rfl
  rw [e0, e1] at e
  cases e

/-! ## 2. The collapsed need reads at least what every branch reads

`+laze-collapse` (`%must`) joins the two branches of each fork by `+msg-need-ord-fix-aware`, and
`+laze-may` (`%may`) by `+uni-need-ord`.  On normal trees (no `[[%none ~] [%none ~]]`, what
`+cons-need` builds) every MSG reads at least what each side reads, and `+uni-need-ord` is the least
such: so a `%none` position of the collapsed need is `%none` in the may need, the union of the needs of
all the branches (**`coverLe_collapse_may`**; EXECUTED on the 109 compiles of
`Ska/SccLoopShapeCheck.lean`, `Glue/NeedCoverCheck.lean`, 61 of them with a collapse other than the
may need). -/

theorem coverLe_trans {a b c : NeedOrd} (h1 : coverLe a b = true) (h2 : coverLe b c = true) :
    coverLe a c = true := by
  induction a generalizing b c with
  | none =>
    have := eq_none_of_coverLe h1; subst this
    have := eq_none_of_coverLe h2; subst this; rfl
  | this => cases c <;> rfl
  | both _ _ _ _ => cases c <;> rfl
  | pair p q ihp ihq =>
    cases c with
    | none => rfl
    | pair c1 c2 =>
      cases b with
      | none => cases eq_none_of_coverLe h2
      | pair b1 b2 =>
        simp only [coverLe, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨ihp h1.1 h2.1, ihq h1.2 h2.2⟩
      | this => simp [coverLe] at h1
      | both _ _ => simp [coverLe] at h1
    | this =>
      cases b with
      | none => cases eq_none_of_coverLe h2
      | pair _ _ => simp [coverLe] at h2
      | this => simp [coverLe] at h1
      | both _ _ => simp [coverLe] at h1
    | both _ _ =>
      cases b with
      | none => cases eq_none_of_coverLe h2
      | pair _ _ => simp [coverLe] at h2
      | this => simp [coverLe] at h1
      | both _ _ => simp [coverLe] at h1

theorem uniBoth_whole (x y : NeedOrd) : ordWhole (uniBoth x y) = true := by
  unfold uniBoth; split <;> rfl

/-- **`+uni-need-ord` reads at least what its left side reads** (normal shapes). -/
theorem coverLe_uniOrd_l : ∀ {a b : NeedOrd}, ordNormal a = true → ordNormal b = true →
    coverLe (uniOrd a b) a = true
  | NeedOrd.none, _, _, _ => coverLe_none_r _
  | NeedOrd.this, b, _, _ => by cases b <;> simp [uniOrd, coverLe]
  | NeedOrd.both h t, b, _, _ => by
    apply coverLe_whole
    cases b with
    | none => rfl
    | this => simp [uniOrd, ordWhole]
    | pair p q => rw [uniOrd_bp]; exact uniBoth_whole _ _
    | both h' t' => rw [uniOrd_bb]; split
                    · rfl
                    · exact uniBoth_whole _ _
  | NeedOrd.pair p q, b, ha, hb => by
    cases b with
    | none => rw [uniOrd_none_right]; exact coverLe_refl _
    | this => simp [uniOrd, coverLe]
    | both h t => rw [uniOrd_pb]; exact coverLe_whole (uniBoth_whole _ _) _
    | pair p' q' =>
      rw [uniOrd_pp]
      split
      · exact coverLe_refl _
      · have ha' := (ordNormal_pair p q).1 ha
        have hb' := (ordNormal_pair p' q').1 hb
        have ihp := coverLe_uniOrd_l (b := p') ha'.2.1 hb'.2.1
        have ihq := coverLe_uniOrd_l (b := q') ha'.2.2 hb'.2.2
        unfold consOrd
        split
        · rename_i hn
          rw [hn.1] at ihp; rw [hn.2] at ihq
          exact absurd ⟨eq_none_of_coverLe ihp, eq_none_of_coverLe ihq⟩ ha'.1
        · simp only [coverLe, Bool.and_eq_true]; exact ⟨ihp, ihq⟩

theorem coverLe_uniOrd_r {a b : NeedOrd} (ha : ordNormal a = true) (hb : ordNormal b = true) :
    coverLe (uniOrd a b) b = true := by
  rw [uniOrd_comm]; exact coverLe_uniOrd_l hb ha

/-- **`+uni-need-ord` is the least**: what reads at least `a` and `b` reads at least their union. -/
theorem coverLe_uniOrd_lub : ∀ {x a b : NeedOrd}, coverLe x a = true → coverLe x b = true →
    coverLe x (uniOrd a b) = true
  | NeedOrd.none, a, b, h1, h2 => by
    rw [eq_none_of_coverLe h1, eq_none_of_coverLe h2]; rfl
  | NeedOrd.this, _, _, _, _ => coverLe_whole rfl _
  | NeedOrd.both _ _, _, _, _, _ => coverLe_whole rfl _
  | NeedOrd.pair x1 x2, a, b, h1, h2 => by
    cases a with
    | none => rw [uniOrd_none_left]; exact h2
    | this => simp [coverLe] at h1
    | both _ _ => simp [coverLe] at h1
    | pair a1 a2 =>
      cases b with
      | none => rw [uniOrd_none_right]; exact h1
      | this => simp [coverLe] at h2
      | both _ _ => simp [coverLe] at h2
      | pair b1 b2 =>
        rw [uniOrd_pp]
        split
        · exact h1
        · simp only [coverLe, Bool.and_eq_true] at h1 h2
          unfold consOrd
          split
          · exact coverLe_none_r _
          · simp only [coverLe, Bool.and_eq_true]
            exact ⟨coverLe_uniOrd_lub h1.1 h2.1, coverLe_uniOrd_lub h1.2 h2.2⟩

/-- `+msg-need-ord` of a single side against a cell reads at least the cell. -/
theorem coverLe_msgOne {s d : NeedOrd} (c : Cape) (hs : s = NeedOrd.this ∨ s = NeedOrd.none)
    (hd : ordNormal d = true) (hc : d ≠ NeedOrd.none ∧ d ≠ NeedOrd.this) :
    coverLe (msgOne s d c) d = true ∧ coverLe (msgOne s d c) s = true := by
  refine ⟨coverLe_of_ordLe _ _ (msgOne_le s d c hs ((canon_iff_ordNormal d).2 hd) hc), ?_⟩
  rcases hs with rfl | rfl
  · exact coverLe_whole (msgOne_whole _ _ _ (Or.inl rfl)) _
  · exact coverLe_none_r _

/-- **`+msg-need-ord` reads at least what each side reads** (normal shapes). -/
theorem coverLe_msgOrd : ∀ (a b : NeedOrd) (c : Cape), ordNormal a = true → ordNormal b = true →
    coverLe (msgOrd a b c) a = true ∧ coverLe (msgOrd a b c) b = true
  | NeedOrd.none, NeedOrd.none, _, _, _ => ⟨rfl, rfl⟩
  | NeedOrd.none, NeedOrd.this, _, _, _ => by simp [msgOrd, coverLe]
  | NeedOrd.this, NeedOrd.none, _, _, _ => by simp [msgOrd, coverLe]
  | NeedOrd.this, NeedOrd.this, _, _, _ => by simp [msgOrd, coverLe]
  | NeedOrd.none, NeedOrd.pair p q, c, _, hb => by
    have := coverLe_msgOne (s := NeedOrd.none) (d := NeedOrd.pair p q) c (Or.inr rfl) hb (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact ⟨this.2, this.1⟩
  | NeedOrd.none, NeedOrd.both h t, c, _, hb => by
    have := coverLe_msgOne (s := NeedOrd.none) (d := NeedOrd.both h t) c (Or.inr rfl) hb (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact ⟨this.2, this.1⟩
  | NeedOrd.this, NeedOrd.pair p q, c, _, hb => by
    have := coverLe_msgOne (s := NeedOrd.this) (d := NeedOrd.pair p q) c (Or.inl rfl) hb (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact ⟨this.2, this.1⟩
  | NeedOrd.this, NeedOrd.both h t, c, _, hb => by
    have := coverLe_msgOne (s := NeedOrd.this) (d := NeedOrd.both h t) c (Or.inl rfl) hb (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact ⟨this.2, this.1⟩
  | NeedOrd.pair p q, NeedOrd.none, c, ha, _ => by
    have := coverLe_msgOne (s := NeedOrd.none) (d := NeedOrd.pair p q) c (Or.inr rfl) ha (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact this
  | NeedOrd.both h t, NeedOrd.none, c, ha, _ => by
    have := coverLe_msgOne (s := NeedOrd.none) (d := NeedOrd.both h t) c (Or.inr rfl) ha (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact this
  | NeedOrd.pair p q, NeedOrd.this, c, ha, _ => by
    have := coverLe_msgOne (s := NeedOrd.this) (d := NeedOrd.pair p q) c (Or.inl rfl) ha (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact this
  | NeedOrd.both h t, NeedOrd.this, c, ha, _ => by
    have := coverLe_msgOne (s := NeedOrd.this) (d := NeedOrd.both h t) c (Or.inl rfl) ha (by simp)
    simp only [msgOrd, reduceCtorEq, if_false]; exact this
  | NeedOrd.both h t, NeedOrd.both h' t', c, _, _ => by
    unfold msgOrd; split <;> exact ⟨coverLe_whole rfl _, coverLe_whole rfl _⟩
  | NeedOrd.both h t, NeedOrd.pair p q, c, _, _ => by
    simp only [msgOrd, reduceCtorEq, if_false]; exact ⟨coverLe_whole rfl _, coverLe_whole rfl _⟩
  | NeedOrd.pair p q, NeedOrd.both h t, c, _, _ => by
    simp only [msgOrd, reduceCtorEq, if_false]; exact ⟨coverLe_whole rfl _, coverLe_whole rfl _⟩
  | NeedOrd.pair p q, NeedOrd.pair p' q', c, ha, hb => by
    unfold msgOrd
    split
    · rename_i he; rw [← he]; exact ⟨coverLe_refl _, coverLe_refl _⟩
    · have ha' := (ordNormal_pair p q).1 ha
      have hb' := (ordNormal_pair p' q').1 hb
      have ihp := coverLe_msgOrd p p' (capeHed c) ha'.2.1 hb'.2.1
      have ihq := coverLe_msgOrd q q' (capeTel c) ha'.2.2 hb'.2.2
      simp only
      unfold consOrd
      split
      · rename_i hn
        rw [hn.1] at ihp; rw [hn.2] at ihq
        exact absurd ⟨eq_none_of_coverLe ihp.1, eq_none_of_coverLe ihq.1⟩ ha'.1
      · simp only [coverLe, Bool.and_eq_true]; exact ⟨⟨ihp.1, ihq.1⟩, ⟨ihp.2, ihq.2⟩⟩

/-- The end of `+msg-need-ord-fix-aware` on a side that is not whole. -/
theorem coverLe_fixEnd1 {z X Y : NeedOrd} (hz : ordNormal z = true) (hw : ordWhole z = false)
    (hX : coverLe X (ordHed z) = true) (hY : coverLe Y (ordTel z) = true) :
    coverLe (fixEnd false (consOrd X Y)) z = true := by
  cases z with
  | none => exact coverLe_none_r _
  | this => simp [ordWhole] at hw
  | both _ _ => simp [ordWhole] at hw
  | pair z1 z2 =>
    have hz' := (ordNormal_pair z1 z2).1 hz
    simp only [ordHed, ordTel] at hX hY
    unfold consOrd
    split
    · rename_i hn
      rw [hn.1] at hX; rw [hn.2] at hY
      exact absurd ⟨eq_none_of_coverLe hX, eq_none_of_coverLe hY⟩ hz'.1
    · show coverLe (NeedOrd.pair X Y) (NeedOrd.pair z1 z2) = true
      simp only [coverLe, Bool.and_eq_true]; exact ⟨hX, hY⟩

theorem coverLe_fixEnd {a b X Y : NeedOrd} (ha : ordNormal a = true) (hb : ordNormal b = true)
    (hX : coverLe X (ordHed a) = true ∧ coverLe X (ordHed b) = true)
    (hY : coverLe Y (ordTel a) = true ∧ coverLe Y (ordTel b) = true) :
    coverLe (fixEnd (ordWhole a || ordWhole b) (consOrd X Y)) a = true ∧
    coverLe (fixEnd (ordWhole a || ordWhole b) (consOrd X Y)) b = true := by
  cases hw : (ordWhole a || ordWhole b) with
  | true =>
    have : ordWhole (fixEnd true (consOrd X Y)) = true := by
      unfold fixEnd; split <;> rfl
    exact ⟨coverLe_whole this _, coverLe_whole this _⟩
  | false =>
    simp only [Bool.or_eq_false_iff] at hw
    exact ⟨coverLe_fixEnd1 ha hw.1 hX.1 hY.1, coverLe_fixEnd1 hb hw.2 hX.2 hY.2⟩

/-- **`+msg-need-ord-fix-aware` reads at least what each side reads** (normal shapes; any `fix`). -/
theorem coverLe_msgFix : ∀ (fix a b : NeedOrd) (c : Cape), ordNormal a = true → ordNormal b = true →
    coverLe (msgFix a b fix c) a = true ∧ coverLe (msgFix a b fix c) b = true
  | NeedOrd.none, a, b, c, ha, hb => by
    unfold msgFix
    split
    · rename_i h; subst h; exact ⟨coverLe_refl _, coverLe_refl _⟩
    · exact coverLe_msgOrd a b c ha hb
  | NeedOrd.this, a, b, c, ha, hb => by
    unfold msgFix
    split
    · rename_i h; subst h; exact ⟨coverLe_refl _, coverLe_refl _⟩
    · exact coverLe_msgOrd a b c ha hb
  | NeedOrd.pair fh ft, a, b, c, ha, hb => by
    unfold msgFix
    split
    · rename_i h; subst h; exact ⟨coverLe_refl _, coverLe_refl _⟩
    · simp only
      split
      · rename_i _ h; rw [h.1]; exact ⟨coverLe_none_r _, coverLe_refl _⟩
      · split
        · rename_i _ _ h; rw [h.1]; exact ⟨coverLe_refl _, coverLe_none_r _⟩
        · exact coverLe_fixEnd ha hb
            (coverLe_msgFix fh (ordHed a) (ordHed b) (capeHed c) (ordNormal_hed ha) (ordNormal_hed hb))
            (coverLe_msgFix ft (ordTel a) (ordTel b) (capeTel c) (ordNormal_tel ha) (ordNormal_tel hb))
  | NeedOrd.both fh ft, a, b, c, ha, hb => by
    unfold msgFix
    split
    · rename_i h; subst h; exact ⟨coverLe_refl _, coverLe_refl _⟩
    · simp only
      split
      · rename_i _ h; rw [h.1]; exact ⟨coverLe_none_r _, coverLe_refl _⟩
      · split
        · rename_i _ _ h; rw [h.1]; exact ⟨coverLe_refl _, coverLe_none_r _⟩
        · exact coverLe_fixEnd ha hb
            (coverLe_msgFix fh (ordHed a) (ordHed b) (capeHed c) (ordNormal_hed ha) (ordNormal_hed hb))
            (coverLe_msgFix ft (ordTel a) (ordTel b) (capeTel c) (ordNormal_tel ha) (ordNormal_tel hb))

mutual
/-- **`+inter2-orig` reads at least the union of the branches** (`+laze-may`'s trap), and is normal. -/
theorem orig_cover (less : Cape) : ∀ (t fx : I2) (o : NeedOrd), I2.All (fun s => ordNormal s = true) t →
    orig less t fx = some o → coverLe o (mayGo t) = true ∧ ordNormal o = true
  | I2.mk s fk, I2.mk fs ffk, o, ht, h => by
    rw [I2.All] at ht
    rw [orig] at h
    rw [mayGo]
    exact origLoop_cover less fs fk ffk s s o ht.2 ht.1 (coverLe_refl s) h
theorem origLoop_cover (less : Cape) (fs : NeedOrd) : ∀ (f ff : List (I2 × I2)) (accO accM o : NeedOrd),
    I2.AllF (fun s => ordNormal s = true) f → ordNormal accO = true → coverLe accO accM = true →
    origLoop less fs f ff accO = some o → coverLe o (mayF f accM) = true ∧ ordNormal o = true
  | [], _, accO, accM, o, _, hn, hc, h => by
    rw [origLoop] at h; cases h; rw [mayF]; exact ⟨hc, hn⟩
  | _ :: _, [], _, _, _, _, _, _, h => by rw [origLoop] at h; cases h
  | (y, n) :: r, (fy, fn) :: fr, accO, accM, o, hf, hn, hc, h => by
    rw [I2.AllF] at hf
    rw [origLoop] at h
    cases ey : orig less y fy with
    | none => rw [ey] at h; cases h
    | some oy =>
      cases en : orig less n fn with
      | none => rw [ey, en] at h; cases h
      | some on =>
        rw [ey, en] at h
        simp only [Option.bind_some] at h
        obtain ⟨cy, ny⟩ := orig_cover less y fy oy hf.1 ey
        obtain ⟨cn, nn⟩ := orig_cover less n fn on hf.2.1 en
        have hm := coverLe_msgFix fs oy on less ny nn
        have hmn := ordNormal_msgFix fs oy on less ny nn
        have h0 := coverLe_uniOrd_l hn hmn
        have h1 := coverLe_uniOrd_r hn hmn
        rw [mayF]
        exact origLoop_cover less fs r fr _ _ o hf.2.2 (ordNormal_uniOrd hn hmn)
          (coverLe_uniOrd_lub (coverLe_uniOrd_lub (coverLe_trans h0 hc)
            (coverLe_trans h1 (coverLe_trans hm.1 cy))) (coverLe_trans h1 (coverLe_trans hm.2 cn))) h
end

/-- **THE COLLAPSED NEED READS AT LEAST WHAT EVERY BRANCH READS**: on a laze whose sures are normal,
the collapse (`%must`, any fuel) reads at least the may need (`%may`), the union of the needs of all
the branches of all the forks. -/
theorem coverLe_collapse_may {S : Type} [HoonSet S] {laz : Laze S} {less : Cape} {fuel : Nat}
    {c m : NeedOrd} (hn : I1.AllN (fun s => ordNormal s = true) (lazeToI1 laz))
    (hc : lazeCollapse fuel laz less = some c) (hm : lazeMay laz less = some m) : coverLe c m = true := by
  unfold lazeCollapse at hc
  unfold lazeMay at hm
  cases e : i12 less (lazeToI1 laz) with
  | none => rw [e] at hc; cases hc
  | some t =>
    rw [e] at hc hm
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc hm
    have ht := i12_normal less (fun axe n h => sureLook_normal axe n h) (lazeToI1 laz) t e hn
    unfold inter2Collapse at hc
    cases ef : fixLoop less fuel t with
    | none => rw [ef] at hc; cases hc
    | some fx =>
      rw [ef] at hc
      simp only [Option.bind_some] at hc
      subst hm
      exact (orig_cover less t fx c ht hc).1

/-- **At the sweeps' compile** (`collapseOf`, either mode) on the laze of `+run-shape` from `%done`, where
the environment's callee needs are normal: the compile's need reads at least the may need. -/
theorem coverLe_collapseOf_run {env : ShapeEnv} {sup : Option Nomm} {nm : Nomm} {st st1 : RSt Compiler.CSet}
    {l : Laze Compiler.CSet} (hN : Compiler.NeedNormal env)
    (h : runShape env sup nm GoalS.done st = some (l, st1)) {mode : SccLoop.Mode} {cape : Cape}
    {c m : NeedOrd} (hc : SccLoop.collapseOf mode l cape = some c) (hm : lazeMay l cape = some m) :
    coverLe c m = true := by
  have hn := Compiler.lazeToI1_normal l (Compiler.runShape_normal_all (goal := GoalS.done) hN trivial h)
  cases mode with
  | must => exact coverLe_collapse_may hn hc hm
  | may => simp only [SccLoop.collapseOf] at hc; rw [hc] at hm; cases hm; exact coverLe_refl _
  | done => simp only [SccLoop.collapseOf] at hc; rw [hc] at hm; cases hm; exact coverLe_refl _

#check @coverLe_trans
#check @coverLe_uniOrd_l
#check @coverLe_uniOrd_lub
#check @coverLe_msgOrd
#check @coverLe_msgFix
#check @orig_cover
#check @coverLe_collapse_may
#check @coverLe_collapseOf_run
#print axioms coverLe_collapse_may
#print axioms coverLe_collapseOf_run

#check @dropShape
#check @dropNeed
#check @dropC_total
#check @not_needCover_drop
#print axioms not_needCover_drop
#print axioms dropShape

end Glue
end SkaModel
end Formalization
