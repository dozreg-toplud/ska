import lemmas.RunS.RunSoftTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# `hardCut` against `softCut` (track RN1, 2026-12-17, Fable 5.2, twentieth run)

`hardCut` (`RunS/RunSoftEmitCut.lean`) is the cut as the ops of `+soft-cut` (Hoon line 5716) do it: a part at a
node that the callee does not read first thing is handed on whole (a top), and the closed code of `+soft-emit`
tries a top all or nothing (`+soft-try`).  `softCut` (`Run/RunSoft.lean`) is the cut of the meaning (`RunS`): a
try per cell.  This file relates the two.

* `softCut_hard`: the cut of the meaning is the cut of the ops followed by the cut of the meaning of every top
  (`HardSoft`): both crash, or the cut of a top crashes, or the tries are those of the tops in order and the
  registers that receive a noun are the same up to their order.  Its one premise: `+sure-at` answers at every
  node that is not 0 (true of a sock that is not void, `sureAt_some` of `lemmas/Ska/RunTotalEmit.lean`).
* `softCut_top`: the cut of the meaning of a top whose cells are at nodes that the callee does not read first
  thing (`cellNodes`) does not crash; it has no try exactly when the noun fits the need, and then its registers
  hold what the need filled with the noun holds (the good path of `+soft-try`).
* `softCut_fit`: the two together, for a request.

The premise on `cellNodes` is NOT a fact of `+sure-at` alone: for `sur = [%lax [%pair ..] ..]` and a sock that
knows nothing, `+sure-at` is no at the node and yes at its head.  It is executed at the tries of every open call
(harness H36, row `eCutSure`), not proved.

Executed before the proof (harness H36, rows `eCutSplit`, `eCutTop`, `eCutFlag`, `eCutStore`, `eCutCrash`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The cut of the meaning is the cut of the ops, then the cut of the meaning of every top -/

/-- The cut of the meaning of a top: the noun against the need at the node, with the prefix 1. -/
def topCut (sur : NeedOrd) (k : Sock) (t : Nat × Noun × Need) : Option Cut := softCut sur k t.2.2 t.2.1 t.1 1

/-- The cuts of the meaning of the tops in order, together; `none` when one of them crashes. -/
def topsCut (sur : NeedOrd) (k : Sock) : List (Nat × Noun × Need) → Option Cut
  | [] => some ⟨[], []⟩
  | t :: ts => (topCut sur k t).bind fun x => (topsCut sur k ts).map fun y => ⟨x.own ++ y.own, x.tries ++ y.tries⟩

theorem topsCut_append (sur : NeedOrd) (k : Sock) : ∀ (a b : List (Nat × Noun × Need)),
    topsCut sur k (a ++ b) =
      (topsCut sur k a).bind fun x => (topsCut sur k b).map fun y => ⟨x.own ++ y.own, x.tries ++ y.tries⟩
  | [], b => by
    show topsCut sur k b = (topsCut sur k b).map fun y => (⟨[] ++ y.own, [] ++ y.tries⟩ : Cut)
    cases topsCut sur k b <;> rfl
  | t :: a, b => by
    show topsCut sur k (t :: (a ++ b)) = _
    rw [topsCut, topsCut_append sur k a b, topsCut]
    cases topCut sur k t with
    | none => rfl
    | some x =>
      cases topsCut sur k a with
      | none => rfl
      | some y =>
        cases topsCut sur k b with
        | none => rfl
        | some z => simp [List.append_assoc]

/-- **The relation of the two cuts.**  The cut of the ops crashes and so does the cut of the meaning; or the cut
of the meaning of a top crashes and so does the cut of the meaning; or the cut of the meaning has the tries of
the tops in order, and its registers are those of the cut of the ops and of the tops, in some order. -/
inductive HardSoft (sur : NeedOrd) (k : Sock) : Option HCut → Option Cut → Prop
  | crash : HardSoft sur k Option.none Option.none
  | low (H : HCut) : topsCut sur k H.tops = Option.none → HardSoft sur k (some H) Option.none
  | ok (H : HCut) (T C : Cut) : topsCut sur k H.tops = some T → C.tries = T.tries →
      C.own.Perm (H.own ++ T.own) → HardSoft sur k (some H) (some C)

theorem perm4 {α : Type} (a b c d : List α) : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have h : (b ++ c).Perm (c ++ b) := List.perm_append_comm
  have h2 := ((List.Perm.refl a).append h).append (List.Perm.refl d)
  simpa [List.append_assoc] using h2

/-- The relation goes through a cell of the need (`pfx`: the register of a `%both`). -/
theorem HardSoft.go {sur : NeedOrd} {k : Sock} (pfx : List (Nat × Noun)) {hh ht : Option HCut} {sh st : Option Cut}
    (h1 : HardSoft sur k hh sh) (h2 : HardSoft sur k ht st) :
    HardSoft sur k (hh.bind fun X => ht.map fun Y => ⟨pfx ++ (X.own ++ Y.own), X.tops ++ Y.tops⟩)
      (sh.bind fun x => st.map fun y => ⟨pfx ++ (x.own ++ y.own), x.tries ++ y.tries⟩) := by
  cases h1 with
  | crash => exact HardSoft.crash
  | low X hx =>
    cases h2 with
    | crash => exact HardSoft.crash
    | low Y hy =>
      exact HardSoft.low _ (by show topsCut sur k (X.tops ++ Y.tops) = Option.none; rw [topsCut_append, hx]; rfl)
    | ok Y TY CY hy t2 p2 =>
      exact HardSoft.low _ (by show topsCut sur k (X.tops ++ Y.tops) = Option.none; rw [topsCut_append, hx]; rfl)
  | ok X TX CX hx t1 p1 =>
    cases h2 with
    | crash => exact HardSoft.crash
    | low Y hy =>
      exact HardSoft.low _ (by show topsCut sur k (X.tops ++ Y.tops) = Option.none; rw [topsCut_append, hx, hy]; rfl)
    | ok Y TY CY hy t2 p2 =>
      refine HardSoft.ok _ ⟨TX.own ++ TY.own, TX.tries ++ TY.tries⟩ _
        (by show topsCut sur k (X.tops ++ Y.tops) = _; rw [topsCut_append, hx, hy]; rfl)
        (by show CX.tries ++ CY.tries = TX.tries ++ TY.tries; rw [t1, t2]) ?_
      show (pfx ++ (CX.own ++ CY.own)).Perm ((pfx ++ (X.own ++ Y.own)) ++ (TX.own ++ TY.own))
      have q := ((p1.append p2).trans (perm4 X.own TX.own Y.own TY.own)).append_left pfx
      simpa [List.append_assoc] using q

/-- A top alone. -/
theorem hardSoft_top (sur : NeedOrd) (k : Sock) (t : Nat × Noun × Need) :
    HardSoft sur k (some ⟨[], [t]⟩) (topCut sur k t) := by
  cases h : topCut sur k t with
  | none => exact HardSoft.low _ (by show topsCut sur k [t] = Option.none; rw [topsCut, h]; rfl)
  | some C =>
    exact HardSoft.ok _ ⟨C.own ++ [], C.tries ++ []⟩ C (by show topsCut sur k [t] = _; rw [topsCut, h]; rfl)
      (by simp) (by simp)

/-- An atom against a cell of the need at a place that is no top: the cut of the meaning crashes too. -/
theorem soft_not_try {sur : NeedOrd} {k : Sock} (hk : ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none) {node pre : Nat}
    (hc : ¬(node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false)) :
    ¬(node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k ≠ some true) := by
  rintro ⟨hn, hp, hs⟩
  apply hc
  refine ⟨hn, hp, ?_⟩
  cases hq : sureAt node sur k with
  | none => exact absurd hq (hk node hn)
  | some b =>
    cases b with
    | false => rfl
    | true => exact absurd hq hs

/-- **`hardCut` against `softCut`.**  For a `+sure-at` that answers at every node, the cut of the meaning of a
request is the cut of the ops followed by the cut of the meaning of every top. -/
theorem softCut_hard (sur : NeedOrd) (k : Sock) (hk : ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none) :
    ∀ (ned : Need) (v : Noun) (node pre : Nat),
      HardSoft sur k (hardCut sur k ned v node pre) (softCut sur k ned v node pre)
  | Need.none, _, _, _ => by
    simp only [hardCut, softCut]
    exact HardSoft.ok _ ⟨[], []⟩ _ rfl rfl (List.Perm.refl _)
  | Need.lax _ _ _ _, _, _, _ => by
    simp only [hardCut, softCut]
    exact HardSoft.ok _ ⟨[], []⟩ _ rfl rfl (List.Perm.refl _)
  | Need.this r, v, node, pre => by
    by_cases hc : node ≠ 0 ∧ pre = 1
    · rw [hardCut, if_pos hc]
      simp only [softCut]
      exact HardSoft.ok _ ⟨[(r, v)], []⟩ _ rfl rfl (List.Perm.refl _)
    · rw [hardCut, if_neg hc]
      simp only [softCut]
      exact HardSoft.ok _ ⟨[], []⟩ _ rfl rfl (List.Perm.refl _)
  | Need.pair h t, v, node, pre => by
    by_cases hc : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · obtain ⟨hn, hp, hs⟩ := hc
      subst hp
      have e : hardCut sur k (Need.pair h t) v node 1 = some ⟨[], [(node, v, Need.pair h t)]⟩ := by
        cases v <;> rw [hardCut, if_pos ⟨hn, rfl, hs⟩]
      rw [e]
      exact hardSoft_top sur k (node, v, Need.pair h t)
    · cases v with
      | atom n =>
        rw [hardCut, if_neg hc, softCut, if_neg (soft_not_try hk hc)]
        exact HardSoft.crash
      | cell a b =>
        rw [hardCut, if_neg hc, softCut]
        exact HardSoft.go [] (softCut_hard sur k hk h a _ _) (softCut_hard sur k hk t b _ _)
  | Need.both r h t, v, node, pre => by
    by_cases hc : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · obtain ⟨hn, hp, hs⟩ := hc
      subst hp
      have e : hardCut sur k (Need.both r h t) v node 1 = some ⟨[], [(node, v, Need.both r h t)]⟩ := by
        cases v <;> rw [hardCut, if_pos ⟨hn, rfl, hs⟩]
      rw [e]
      exact hardSoft_top sur k (node, v, Need.both r h t)
    · cases v with
      | atom n =>
        rw [hardCut, if_neg hc, softCut, if_neg (soft_not_try hk hc)]
        exact HardSoft.crash
      | cell a b =>
        rw [hardCut, if_neg hc, softCut]
        exact HardSoft.go [(r, Noun.cell a b)] (softCut_hard sur k hk h a _ _) (softCut_hard sur k hk t b _ _)

/-! ## 2. The cut of the meaning of a top -/

/-- The nodes of the cells of a need at the node `a`. -/
def cellNodes : Need → Nat → List Nat
  | Need.pair h t, a => a :: (cellNodes h (2 * a) ++ cellNodes t (2 * a + 1))
  | Need.both _ h t, a => a :: (cellNodes h (2 * a) ++ cellNodes t (2 * a + 1))
  | Need.this _, _ => []
  | Need.none, _ => []
  | Need.lax _ _ _ _, _ => []

/-- **The cut of the meaning of a top.**  Every cell of the need is at a node that the callee does not read
first thing.  Then the cut does not crash; when the noun fits the need there is no try and the registers hold what
the need filled with the noun holds (a need with no `%lax`); when it does not fit there is a try. -/
theorem softCut_top (sur : NeedOrd) (k : Sock) : ∀ (n : Need) (x : Noun) (nd : Nat), nd ≠ 0 →
    (∀ a ∈ cellNodes n nd, sureAt a sur k = some false) →
    ∃ C, softCut sur k n x nd 1 = some C ∧
      (fits n x = true → C.tries = [] ∧
        (noLax n = true → ∀ m, fillNeed whole n x m = some (fillOwn C.own m))) ∧
      (fits n x = false → C.tries ≠ [])
  | Need.none, x, nd, _, _ =>
    ⟨⟨[], []⟩, by simp only [softCut], fun _ => ⟨rfl, fun _ _ => rfl⟩, fun h => by simp [fits] at h⟩
  | Need.lax _ _ _ _, x, nd, _, _ =>
    ⟨⟨[], []⟩, by simp only [softCut], fun _ => ⟨rfl, fun hl => by simp [noLax] at hl⟩,
      fun h => by simp [fits] at h⟩
  | Need.this r, x, nd, _, _ =>
    ⟨⟨[(r, x)], []⟩, by simp only [softCut], fun _ => ⟨rfl, fun _ _ => rfl⟩, fun h => by simp [fits] at h⟩
  | Need.pair h t, Noun.atom j, nd, hn, hd => by
    have hs : sureAt nd sur k = some false := hd nd (by simp [cellNodes])
    refine ⟨⟨[], [(nd, Noun.atom j, Need.pair h t)]⟩, ?_, fun hf => by simp [fits] at hf, fun _ => by simp⟩
    rw [softCut, if_pos ⟨hn, rfl, by rw [hs]; simp⟩]
  | Need.pair h t, Noun.cell a b, nd, hn, hd => by
    have e := softHalves_one hn
    obtain ⟨X, ex, fx, gx⟩ := softCut_top sur k h a (2 * nd) (by omega) (fun a ha => hd a (by simp [cellNodes, ha]))
    obtain ⟨Y, ey, fy, gy⟩ :=
      softCut_top sur k t b (2 * nd + 1) (by omega) (fun a ha => hd a (by simp [cellNodes, ha]))
    refine ⟨⟨X.own ++ Y.own, X.tries ++ Y.tries⟩, ?_, ?_, ?_⟩
    · rw [softCut]
      simp only [e, ex, ey]
      rfl
    · intro hf
      have hf' : fits h a = true ∧ fits t b = true := by simpa [fits] using hf
      obtain ⟨tx, ox⟩ := fx hf'.1
      obtain ⟨ty, oy⟩ := fy hf'.2
      refine ⟨by show X.tries ++ Y.tries = []; rw [tx, ty]; rfl, fun hl m => ?_⟩
      have hl' : noLax h = true ∧ noLax t = true := by simpa [noLax] using hl
      show fillNeed whole (Need.pair h t) (Noun.cell a b) m = some (fillOwn (X.own ++ Y.own) m)
      rw [fillNeed, ox hl'.1 m, fillOwn_append]
      exact oy hl'.2 _
    · intro hf e0
      have e1 : X.tries = [] ∧ Y.tries = [] := by simpa using e0
      cases hh : fits h a with
      | false => exact gx hh e1.1
      | true => exact gy (by simpa [fits, hh] using hf) e1.2
  | Need.both r h t, Noun.atom j, nd, hn, hd => by
    have hs : sureAt nd sur k = some false := hd nd (by simp [cellNodes])
    refine ⟨⟨[(r, Noun.atom j)], [(nd, Noun.atom j, Need.pair h t)]⟩, ?_, fun hf => by simp [fits] at hf,
      fun _ => by simp⟩
    rw [softCut, if_pos ⟨hn, rfl, by rw [hs]; simp⟩]
  | Need.both r h t, Noun.cell a b, nd, hn, hd => by
    have e := softHalves_one hn
    obtain ⟨X, ex, fx, gx⟩ := softCut_top sur k h a (2 * nd) (by omega) (fun a ha => hd a (by simp [cellNodes, ha]))
    obtain ⟨Y, ey, fy, gy⟩ :=
      softCut_top sur k t b (2 * nd + 1) (by omega) (fun a ha => hd a (by simp [cellNodes, ha]))
    refine ⟨⟨(r, Noun.cell a b) :: (X.own ++ Y.own), X.tries ++ Y.tries⟩, ?_, ?_, ?_⟩
    · rw [softCut]
      simp only [e, ex, ey]
      rfl
    · intro hf
      have hf' : fits h a = true ∧ fits t b = true := by simpa [fits] using hf
      obtain ⟨tx, ox⟩ := fx hf'.1
      obtain ⟨ty, oy⟩ := fy hf'.2
      refine ⟨by show X.tries ++ Y.tries = []; rw [tx, ty]; rfl, fun hl m => ?_⟩
      have hl' : noLax h = true ∧ noLax t = true := by simpa [noLax] using hl
      show fillNeed whole (Need.both r h t) (Noun.cell a b) m =
        some (fillOwn (X.own ++ Y.own) (HoonMap.put m r (some (Noun.cell a b))))
      rw [fillNeed, ox hl'.1 _, fillOwn_append]
      exact oy hl'.2 _
    · intro hf e0
      have e1 : X.tries = [] ∧ Y.tries = [] := by simpa using e0
      cases hh : fits h a with
      | false => exact gx hh e1.1
      | true => exact gy (by simpa [fits, hh] using hf) e1.2

/-! ## 3. The two together -/

/-- The registers of a list receive their nouns in any order, when no register is twice in it. -/
theorem fillOwn_perm {l l' : List (Nat × Noun)} (p : l.Perm l') :
    (l.map (·.1)).Nodup → ∀ m, fillOwn l m = fillOwn l' m := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons x _ ih =>
    intro hn m
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [fillOwn_cons, fillOwn_cons]
    exact ih hn.2 _
  | swap x y l =>
    intro hn m
    have hne : y.1 ≠ x.1 := by
      intro e
      simp [e] at hn
    show fillOwn l (HoonMap.put (HoonMap.put m y.1 (some y.2)) x.1 (some x.2)) =
      fillOwn l (HoonMap.put (HoonMap.put m x.1 (some x.2)) y.1 (some y.2))
    rw [put_comm m y.1 x.1 _ _ hne]
  | trans p1 _ ih1 ih2 =>
    intro hn m
    rw [ih1 hn m]
    exact ih2 ((p1.map _).nodup_iff.1 hn) m

/-- The store of the closed code after the tries of tops that all fit: each need filled with its noun. -/
def topsFill (tops : List (Nat × Noun × Need)) (m : Regs) : Regs :=
  tops.foldl (fun m t => (fillNeed whole t.2.2 t.2.1 m).getD m) m

/-- A top is low: it is at a node, and every cell of its need is at a node that the callee does not read first
thing. -/
def TopLow (sur : NeedOrd) (k : Sock) (t : Nat × Noun × Need) : Prop :=
  t.1 ≠ 0 ∧ ∀ a ∈ cellNodes t.2.2 t.1, sureAt a sur k = some false

/-- The cuts of the meaning of low tops: no crash; no try exactly when every noun fits its need, and then the
registers hold what the needs filled hold. -/
theorem topsCut_low (sur : NeedOrd) (k : Sock) : ∀ (tops : List (Nat × Noun × Need)),
    (∀ t ∈ tops, TopLow sur k t) →
    ∃ T, topsCut sur k tops = some T ∧ (T.tries = [] ↔ ∀ t ∈ tops, fits t.2.2 t.2.1 = true) ∧
      ((∀ t ∈ tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true) → ∀ m, fillOwn T.own m = topsFill tops m)
  | [], _ => ⟨⟨[], []⟩, rfl, by simp, fun _ _ => rfl⟩
  | t :: ts, hl => by
    obtain ⟨C, eC, fC, gC⟩ := softCut_top sur k t.2.2 t.2.1 t.1 (hl t (by simp)).1 (hl t (by simp)).2
    obtain ⟨T, eT, fT, gT⟩ := topsCut_low sur k ts (fun u hu => hl u (by simp [hu]))
    refine ⟨⟨C.own ++ T.own, C.tries ++ T.tries⟩, ?_, ?_, ?_⟩
    · have eC' : topCut sur k t = some C := eC
      rw [topsCut, eC', eT]
      rfl
    · show C.tries ++ T.tries = [] ↔ _
      constructor
      · intro e0
        have e1 : C.tries = [] ∧ T.tries = [] := by simpa using e0
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · cases hf : fits u.2.2 u.2.1 with
          | true => rfl
          | false => exact absurd e1.1 (gC hf)
        · exact fT.1 e1.2 u hu
      · intro hall
        rw [(fC (hall t (by simp))).1, fT.2 (fun u hu => hall u (by simp [hu]))]
        rfl
    · intro hall m
      show fillOwn (C.own ++ T.own) m = topsFill ts ((fillNeed whole t.2.2 t.2.1 m).getD m)
      rw [fillOwn_append, (fC (hall t (by simp)).1).2 (hall t (by simp)).2 m,
        gT (fun u hu => hall u (by simp [hu]))]
      rfl

/-- **The relation for tops that are low.**  The cut of the meaning does not crash; it has no try exactly when
every top fits its need (no flag of the closed code is set); and then, where no register receives a noun twice,
its registers hold what the closed code puts there: the registers of the cut of the ops, then every top filled
whole. -/
theorem HardSoft.fit {sur : NeedOrd} {k : Sock} {H : HCut} {sc : Option Cut} (h : HardSoft sur k (some H) sc)
    (hl : ∀ t ∈ H.tops, TopLow sur k t) :
    ∃ C, sc = some C ∧
      (C.tries = [] ↔ ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) ∧
      ((∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true) → (C.own.map (·.1)).Nodup →
        ∀ m, fillOwn C.own m = topsFill H.tops (fillOwn H.own m)) := by
  obtain ⟨T, eT, fT, gT⟩ := topsCut_low sur k H.tops hl
  cases h with
  | low _ hx => rw [eT] at hx; cases hx
  | ok _ T' C hx t1 p1 =>
    rw [eT] at hx
    cases hx
    exact ⟨C, rfl, by rw [t1]; exact fT, fun hall hn m => by
      rw [fillOwn_perm p1 hn m, fillOwn_append]; exact gT hall _⟩

/-- **`hardCut` against `softCut`, for a request whose tops are low.** -/
theorem softCut_fit {sur : NeedOrd} {k : Sock} (hk : ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none)
    {ned : Need} {v : Noun} {node pre : Nat} {H : HCut} (hH : hardCut sur k ned v node pre = some H)
    (hl : ∀ t ∈ H.tops, TopLow sur k t) :
    ∃ C, softCut sur k ned v node pre = some C ∧
      (C.tries = [] ↔ ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) ∧
      ((∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true) → (C.own.map (·.1)).Nodup →
        ∀ m, fillOwn C.own m = topsFill H.tops (fillOwn H.own m)) := by
  have h := softCut_hard sur k hk ned v node pre
  rw [hH] at h
  exact h.fit hl

/-! ## 4. The recorded requests of a call, in order -/

/-- The cuts of the meaning of the recorded requests of a call, in order (`hardCuts` with `softCut`): the noun of
the request with the source `src` is `V (og src)`. -/
def softCuts (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    List (Nat × Need × Nat × Nat) → Option Cut
  | [] => some ⟨[], []⟩
  | q :: rest => (softCut sur k q.2.1 (V (og q.1)) q.2.2.1 q.2.2.2).bind fun x =>
      (softCuts sur k og V rest).map fun y => (⟨x.own ++ y.own, x.tries ++ y.tries⟩ : Cut)

/-- **`hardCuts` against the cuts of the meaning**, for the recorded requests of a call in order. -/
theorem softCuts_hard (sur : NeedOrd) (k : Sock) (hk : ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none)
    (og : Nat → Nat) (V : Nat → Noun) : ∀ (reqs : List (Nat × Need × Nat × Nat)),
    HardSoft sur k (hardCuts sur k og V reqs) (softCuts sur k og V reqs)
  | [] => HardSoft.ok _ ⟨[], []⟩ _ rfl rfl (List.Perm.refl _)
  | q :: rest =>
    HardSoft.go [] (softCut_hard sur k hk q.2.1 (V (og q.1)) q.2.2.1 q.2.2.2) (softCuts_hard sur k hk og V rest)

/-- **`hardCuts` against the cuts of the meaning, for requests whose tops are low**: where the ops of the loop of
`+soft-emit` do not crash (`soft_cuts`), the cuts of the meaning do not crash; no try of the meaning fails exactly
when every top fits (no flag is set); and then the store of the meaning is the store of the closed code. -/
theorem softCuts_fit {sur : NeedOrd} {k : Sock} (hk : ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none)
    {og : Nat → Nat} {V : Nat → Noun} {reqs : List (Nat × Need × Nat × Nat)} {H : HCut}
    (hH : hardCuts sur k og V reqs = some H) (hl : ∀ t ∈ H.tops, TopLow sur k t) :
    ∃ C, softCuts sur k og V reqs = some C ∧
      (C.tries = [] ↔ ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) ∧
      ((∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true) → (C.own.map (·.1)).Nodup →
        ∀ m, fillOwn C.own m = topsFill H.tops (fillOwn H.own m)) := by
  have h := softCuts_hard sur k hk og V reqs
  rw [hH] at h
  exact h.fit hl

/-- The crash of the loop of the ops is a crash of the meaning. -/
theorem softCuts_none {sur : NeedOrd} {k : Sock} (hk : ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none)
    {og : Nat → Nat} {V : Nat → Noun} {reqs : List (Nat × Need × Nat × Nat)}
    (hH : hardCuts sur k og V reqs = Option.none) : softCuts sur k og V reqs = Option.none := by
  have h := softCuts_hard sur k hk og V reqs
  rw [hH] at h
  generalize softCuts sur k og V reqs = sc at h ⊢
  cases h
  rfl

/-- `softCuts` is `cutAll` (the cut of `RunS` on entry to the block of the bond) of the recorded requests as
taken nouns (`takeRec`: no looks). -/
theorem cutAll_recs (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)),
      cutAll sur k (reqs.map fun q => (⟨V (og q.1), q.2.1, [], q.2.2.1, q.2.2.2⟩ : Taken)) =
        softCuts sur k og V reqs
  | [] => by simp [cutAll, softCuts]
  | q :: rest => by
    have ih := cutAll_recs sur k og V rest
    unfold cutAll at ih ⊢
    have e1 : cutOne sur k (⟨V (og q.1), q.2.1, [], q.2.2.1, q.2.2.2⟩ : Taken) =
        softCut sur k q.2.1 (V (og q.1)) q.2.2.1 q.2.2.2 := by simp [cutOne]
    rw [softCuts, ← ih]
    simp only [List.map_cons, List.mapM_cons, e1]
    cases softCut sur k q.2.1 (V (og q.1)) q.2.2.1 q.2.2.2 with
    | none => simp
    | some x =>
      cases List.mapM (cutOne sur k)
          (List.map (fun q => (⟨V (og q.1), q.2.1, [], q.2.2.1, q.2.2.2⟩ : Taken)) rest) with
      | none => simp
      | some cs => simp

/-! ## 5. The hooks of `RunS` at the block of the bond, against the closed code -/

/-- The recorded requests are taken: no `%lax` in a need, and the source of each, seen through `u`, holds its
noun. -/
theorem takeRec_recs (u : Nat → Nat) (m : Regs) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)),
      (∀ q ∈ reqs, noLax q.2.1 = true ∧ read (u q.1) m = some (V (og q.1))) →
      reqs.mapM (takeRec u m) =
        some (reqs.map fun q => (⟨V (og q.1), q.2.1, [], q.2.2.1, q.2.2.2⟩ : Taken))
  | [], _ => by simp
  | q :: rest, h => by
    have ih := takeRec_recs u m og V rest (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have e : takeRec u m q = some ⟨V (og q.1), q.2.1, [], q.2.2.1, q.2.2.2⟩ := by
      obtain ⟨h1, h2⟩ := h q (List.mem_cons.2 (Or.inl rfl))
      simp [takeRec, h1, h2]
    simp [List.mapM_cons, ih, e]

/-- **The entry to the block of the bond in `RunS`** (`softFill`), with no request at a soft label of the call:
the cuts of the meaning of the recorded requests in order, then the registers and the tries. -/
theorem softFill_recs {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall} {m : Regs} (og : Nat → Nat)
    (V : Nat → Noun) (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1))) :
    softFill s rq o e m =
      some ((softCuts e.sur e.b.less og V e.req.reverse).map fun c => fillTries c.tries (fillOwn c.own m)) := by
  unfold softFill takenAt
  generalize e.req.reverse = reqs at hr ⊢
  rw [takeRec_recs _ m og V reqs hr, hp]
  simp [cutAll_recs]

/-- **A crash of the cuts of the closed code is a crash of `RunS` on entry to the block of the bond.** -/
theorem softFill_crash {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall} {m : Regs} {og : Nat → Nat}
    {V : Nat → Noun} (hk : ∀ a, a ≠ 0 → sureAt a e.sur e.b.less ≠ Option.none)
    (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1)))
    (hH : hardCuts e.sur e.b.less og V e.req.reverse = Option.none) :
    softFill s rq o e m = some Option.none := by
  rw [softFill_recs og V hp hr, softCuts_none hk hH]
  rfl

/-- **Where every top fits, `RunS` enters the block of the bond with the store of the closed code**: the
registers of the cuts of the ops, then every top filled whole (the good path of every `+soft-try`). -/
theorem softFill_fit {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall} {m : Regs} {og : Nat → Nat}
    {V : Nat → Noun} {H : HCut} (hk : ∀ a, a ≠ 0 → sureAt a e.sur e.b.less ≠ Option.none)
    (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1)))
    (hH : hardCuts e.sur e.b.less og V e.req.reverse = some H) (hl : ∀ t ∈ H.tops, TopLow e.sur e.b.less t)
    (hall : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true)
    (hn : ∀ C, softCuts e.sur e.b.less og V e.req.reverse = some C → (C.own.map (·.1)).Nodup) :
    softFill s rq o e m = some (some (topsFill H.tops (fillOwn H.own m))) := by
  obtain ⟨C, eC, tC, fC⟩ := softCuts_fit hk hH hl
  have t0 : C.tries = [] := tC.2 (fun t ht => (hall t ht).1)
  rw [softFill_recs og V hp hr, eC]
  show some (some (fillTries C.tries (fillOwn C.own m))) = _
  rw [t0, fC hall (hn C eC) m]
  rfl

/-- **Where every top fits, `RunS` goes on to the plain call after the body of the block of the bond**
(`softJump` answers that no try has failed), as the closed code does with no flag set.  `m`: the store after the
body. -/
theorem softJump_fit (O : Oracle σ) (scry : Noun) {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall}
    (st : σ) {m : Regs} (tr : Trace) {og : Nat → Nat} {V : Nat → Noun} {H : HCut}
    (hk : ∀ a, a ≠ 0 → sureAt a e.sur e.b.less ≠ Option.none) (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1)))
    (hH : hardCuts e.sur e.b.less og V e.req.reverse = some H) (hl : ∀ t ∈ H.tops, TopLow e.sur e.b.less t)
    (hall : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) :
    softJump O scry s rq o e st m tr = some Option.none := by
  obtain ⟨C, eC, tC, _⟩ := softCuts_fit hk hH hl
  have t0 : C.tries = [] := tC.2 hall
  unfold softJump takenAt
  generalize e.req.reverse = reqs at hr eC ⊢
  rw [takeRec_recs _ m og V reqs hr, hp]
  simp [cutAll_recs, eC, t0]

/-! ## 6. (SURE-LOW): the tops of a cut are low, for a sure need with no `%lax` -/

/-! `sureNoLax` (the sure need holds no `%lax`) is defined in `RunHop.lean` since the twenty-first Fable run: it
is a clause of `CallShape`. -/

theorem sureNoLax_hed {sur : NeedOrd} (h : sureNoLax sur = true) : sureNoLax (ordHed sur) = true := by
  cases sur <;> simp_all [sureNoLax, ordHed]

theorem sureNoLax_tel {sur : NeedOrd} (h : sureNoLax sur = true) : sureNoLax (ordTel sur) = true := by
  cases sur <;> simp_all [sureNoLax, ordTel]

/-- `+cell-sure` is no of a sure need with no `%lax`: it is no of both halves. -/
theorem cellSure_dry {sur : NeedOrd} {k : Sock} (hs : sureNoLax sur = true) (h : cellSure sur k = some false) :
    cellSure (ordHed sur) (So.hed k) = some false ∧ cellSure (ordTel sur) (So.tel k) = some false := by
  cases sur <;> cases k <;> simp_all [cellSure, sureNoLax, ordHed, ordTel]
  all_goals (rename_i c d; cases c <;> cases d <;> simp_all [cellSure, So.hed, So.tel, Sock.dunno])

theorem sureAt_one (sur : NeedOrd) (k : Sock) : sureAt 1 sur k = cellSure sur k := by
  rw [sureAt]; simp

theorem sureAt_step {a : Nat} (ha : 2 ≤ a) (sur : NeedOrd) (k : Sock) :
    sureAt a sur k = if cap a = 2 then sureAt (mas a) (ordHed sur) (So.hed k)
      else sureAt (mas a) (ordTel sur) (So.tel k) := by
  rw [sureAt]; simp [show a ≠ 1 by omega, show a ≠ 0 by omega]

theorem cap_child {a b : Nat} (ha : 2 ≤ a) (hb : b ≤ 1) : cap (2 * a + b) = cap a := by
  have e : 2 * a + b = (2 * a + b - 4) + 4 := by omega
  rw [e, cap]
  congr 1
  omega

theorem mas_child {a b : Nat} (ha : 2 ≤ a) (hb : b ≤ 1) : mas (2 * a + b) = 2 * mas a + b := by
  have e : 2 * a + b = (2 * a + b - 4) + 4 := by omega
  rw [e, mas]
  have e1 : (2 * a + b - 4 + 4) / 2 = a := by omega
  have e2 : (2 * a + b - 4 + 4) % 2 = b := by omega
  rw [e1, e2]
  omega

/-- **`+sure-at` goes down**, for a sure need with no `%lax`: no at a node is no at both nodes below it. -/
theorem sureAt_down (b : Nat) (hb : b ≤ 1) (a : Nat) (sur : NeedOrd) (k : Sock) (ha : a ≠ 0)
    (hs : sureNoLax sur = true) (h : sureAt a sur k = some false) : sureAt (2 * a + b) sur k = some false := by
  by_cases h1 : a = 1
  · subst h1
    rw [sureAt_one] at h
    obtain ⟨c1, c2⟩ := cellSure_dry hs h
    rw [sureAt_step (by omega)]
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · simp [cap, mas, sureAt_one, c1]
    · simp [cap, mas, sureAt_one, c2]
  · have ha2 : 2 ≤ a := by omega
    rw [sureAt_step ha2] at h
    rw [sureAt_step (show 2 ≤ 2 * a + b by omega), cap_child ha2 hb, mas_child ha2 hb]
    have hm : mas a < a := mas_lt a ha2
    have hp : mas a ≠ 0 := by have := mas_pos a ha2; omega
    by_cases hc : cap a = 2
    · rw [if_pos hc] at h ⊢
      exact sureAt_down b hb (mas a) _ _ hp (sureNoLax_hed hs) h
    · rw [if_neg hc] at h ⊢
      exact sureAt_down b hb (mas a) _ _ hp (sureNoLax_tel hs) h
termination_by a
decreasing_by all_goals first | assumption | omega

/-- Every cell of a need at a node where `+sure-at` is no is at a node where it is no. -/
theorem cellNodes_low {sur : NeedOrd} {k : Sock} (hs : sureNoLax sur = true) : ∀ (n : Need) (nd : Nat), nd ≠ 0 →
    sureAt nd sur k = some false → ∀ a ∈ cellNodes n nd, sureAt a sur k = some false
  | Need.pair h t, nd, hn, hf => by
    intro a ha
    simp only [cellNodes, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact hf
    · exact cellNodes_low hs h (2 * nd) (by omega)
        (by simpa using sureAt_down 0 (by omega) nd sur k hn hs hf) a ha
    · exact cellNodes_low hs t (2 * nd + 1) (by omega) (sureAt_down 1 (by omega) nd sur k hn hs hf) a ha
  | Need.both _ h t, nd, hn, hf => by
    intro a ha
    simp only [cellNodes, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact hf
    · exact cellNodes_low hs h (2 * nd) (by omega)
        (by simpa using sureAt_down 0 (by omega) nd sur k hn hs hf) a ha
    · exact cellNodes_low hs t (2 * nd + 1) (by omega) (sureAt_down 1 (by omega) nd sur k hn hs hf) a ha
  | Need.this _, _, _, _ => fun a ha => by simp [cellNodes] at ha
  | Need.none, _, _, _ => fun a ha => by simp [cellNodes] at ha
  | Need.lax _ _ _ _, _, _, _ => fun a ha => by simp [cellNodes] at ha

/-- **(SURE-LOW) for one request**: for a sure need with no `%lax`, every top of the cut of the ops is low. -/
theorem hardCut_low {sur : NeedOrd} {k : Sock} (hs : sureNoLax sur = true) :
    ∀ (ned : Need) (v : Noun) (node pre : Nat) (H : HCut), hardCut sur k ned v node pre = some H →
      ∀ t ∈ H.tops, TopLow sur k t
  | Need.none, _, _, _, H, hH => by
    simp only [hardCut, Option.some.injEq] at hH; subst hH
    exact fun _ ht => (by cases ht)
  | Need.lax _ _ _ _, _, _, _, H, hH => by
    simp only [hardCut, Option.some.injEq] at hH; subst hH
    exact fun _ ht => (by cases ht)
  | Need.this r, v, node, pre, H, hH => by
    by_cases hc : node ≠ 0 ∧ pre = 1
    · rw [hardCut, if_pos hc] at hH
      cases hH
      intro t ht
      have e : t = (node, v, Need.this r) := by simpa using ht
      subst e
      exact ⟨hc.1, fun a ha => by simp [cellNodes] at ha⟩
    · rw [hardCut, if_neg hc] at hH
      cases hH
      exact fun _ ht => (by cases ht)
  | Need.pair h t, v, node, pre, H, hH => by
    by_cases hc : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · have e : hardCut sur k (Need.pair h t) v node pre = some ⟨[], [(node, v, Need.pair h t)]⟩ := by
        cases v <;> rw [hardCut, if_pos hc]
      rw [e] at hH
      cases hH
      intro t' ht
      have e' : t' = (node, v, Need.pair h t) := by simpa using ht
      subst e'
      exact ⟨hc.1, cellNodes_low hs _ node hc.1 hc.2.2⟩
    · cases v with
      | atom n => rw [hardCut, if_neg hc] at hH; cases hH
      | cell a b =>
        rw [hardCut, if_neg hc] at hH
        cases hx : hardCut sur k h a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
            ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
        | none => rw [hx] at hH; cases hH
        | some X =>
          cases hy : hardCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
              ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
          | none => rw [hx, hy] at hH; cases hH
          | some Y =>
            rw [hx, hy] at hH
            have hH' : some (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut) = some H := hH
            cases hH'
            intro t' ht'
            rcases List.mem_append.1 ht' with h1 | h1
            · exact hardCut_low hs h a _ _ X hx t' h1
            · exact hardCut_low hs t b _ _ Y hy t' h1
  | Need.both r h t, v, node, pre, H, hH => by
    by_cases hc : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · have e : hardCut sur k (Need.both r h t) v node pre = some ⟨[], [(node, v, Need.both r h t)]⟩ := by
        cases v <;> rw [hardCut, if_pos hc]
      rw [e] at hH
      cases hH
      intro t' ht
      have e' : t' = (node, v, Need.both r h t) := by simpa using ht
      subst e'
      exact ⟨hc.1, cellNodes_low hs _ node hc.1 hc.2.2⟩
    · cases v with
      | atom n => rw [hardCut, if_neg hc] at hH; cases hH
      | cell a b =>
        rw [hardCut, if_neg hc] at hH
        cases hx : hardCut sur k h a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
            ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
        | none => rw [hx] at hH; cases hH
        | some X =>
          cases hy : hardCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
              ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
          | none => rw [hx, hy] at hH; cases hH
          | some Y =>
            rw [hx, hy] at hH
            have hH' : some (⟨(r, Noun.cell a b) :: (X.own ++ Y.own), X.tops ++ Y.tops⟩ : HCut) = some H := hH
            cases hH'
            intro t' ht'
            rcases List.mem_append.1 ht' with h1 | h1
            · exact hardCut_low hs h a _ _ X hx t' h1
            · exact hardCut_low hs t b _ _ Y hy t' h1

/-- **(SURE-LOW) for the recorded requests of a call**: for a sure need with no `%lax`, every top of the cuts of
the ops is low. -/
theorem hardCuts_low {sur : NeedOrd} {k : Sock} (hs : sureNoLax sur = true) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (H : HCut), hardCuts sur k og V reqs = some H →
      ∀ t ∈ H.tops, TopLow sur k t
  | [], H, hH => by
    have hH' : some (⟨[], []⟩ : HCut) = some H := hH
    cases hH'
    exact fun _ ht => (by cases ht)
  | q :: rest, H, hH => by
    rw [hardCuts] at hH
    cases hx : hardCut sur k q.2.1 (V (og q.1)) q.2.2.1 q.2.2.2 with
    | none => rw [hx] at hH; cases hH
    | some X =>
      cases hy : hardCuts sur k og V rest with
      | none => rw [hx, hy] at hH; cases hH
      | some Y =>
        rw [hx, hy] at hH
        have hH' : some (⟨X.own ++ Y.own, X.tops ++ Y.tops⟩ : HCut) = some H := hH
        cases hH'
        intro t' ht'
        rcases List.mem_append.1 ht' with h1 | h1
        · exact hardCut_low hs _ _ _ _ X hx t' h1
        · exact hardCuts_low hs og V rest Y hy t' h1

/-! ## 7. (SURE-SOME) and (SURE-LOW) of an open call of a `StOK` state (Fable 5.2, twenty-first run)

`CallShape` has the clauses `nolax` (`sureNoLax c.sur`) and `bell` (`c.b.less ≠ void`) since this run.  So, of an
open call of a `StOK` state, `+sure-at` answers at every node not 0 ((SURE-SOME), `sureAt_ans`, the lemma
`sureAt_some` of `lemmas/Ska/RunTotalEmit.lean` proved here again: that file is not below `RunS`), and every top
of the cuts of the ops is low ((SURE-LOW), `hardCut_low`).  The theorems of sections 3 to 5 are restated with
both discharged. -/

/-- `+cell-sure` answers on a sock that is not void. -/
theorem cellSure_ans (sur : NeedOrd) {k : Sock} (hk : k ≠ Sock.void) : ∃ c, cellSure sur k = some c := by
  unfold cellSure
  rcases k with _ | ⟨c, d⟩
  · exact absurd rfl hk
  · cases sur <;> simp only <;> first | exact ⟨_, rfl⟩ | (rcases c with _ | _ | _ <;> rcases d with _ | _ <;> simp)

theorem soHed_nv {k : Sock} (hk : k ≠ Sock.void) : So.hed k ≠ Sock.void := by
  rcases k with _ | ⟨c, d⟩
  · exact absurd rfl hk
  · rcases c with _ | _ | _ <;> rcases d with _ | _ <;> simp [So.hed, Sock.dunno]

theorem soTel_nv {k : Sock} (hk : k ≠ Sock.void) : So.tel k ≠ Sock.void := by
  rcases k with _ | ⟨c, d⟩
  · exact absurd rfl hk
  · rcases c with _ | _ | _ <;> rcases d with _ | _ <;> simp [So.tel, Sock.dunno]

/-- **(SURE-SOME)**: `+sure-at` answers at an axis not 0 of a sock that is not void. -/
theorem sureAt_ans (axe : Nat) (sur : NeedOrd) (k : Sock) (ha : axe ≠ 0) (hk : k ≠ Sock.void) :
    ∃ b, sureAt axe sur k = some b := by
  by_cases h1 : axe = 1
  · subst h1; rw [sureAt_one]; exact cellSure_ans sur hk
  · have ha2 : 2 ≤ axe := by omega
    rw [sureAt_step ha2]
    have hm : mas axe < axe := mas_lt axe ha2
    have hp : mas axe ≠ 0 := by have := mas_pos axe ha2; omega
    split
    · exact sureAt_ans _ _ _ hp (soHed_nv hk)
    · exact sureAt_ans _ _ _ hp (soTel_nv hk)
termination_by axe
decreasing_by all_goals first | assumption | omega

/-- (SURE-SOME) in the form that `softCut_hard` takes. -/
theorem sureAt_ne (sur : NeedOrd) {k : Sock} (hk : k ≠ Sock.void) :
    ∀ a, a ≠ 0 → sureAt a sur k ≠ Option.none := by
  intro a ha h
  obtain ⟨b, hb⟩ := sureAt_ans a sur k ha hk
  rw [hb] at h; cases h

/-- (SURE-SOME) of an open call of a `StOK` state. -/
theorem StOK.sure_some {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e) :
    ∀ a, a ≠ 0 → sureAt a e.sur e.b.less ≠ Option.none :=
  sureAt_ne e.sur (hok.dom.shape o e he).bell

/-- **`softCut_fit` at an open call of a `StOK` state**: no premise on `+sure-at` and none on the tops. -/
theorem softCut_fitS {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    {ned : Need} {v : Noun} {node pre : Nat} {H : HCut} (hH : hardCut e.sur e.b.less ned v node pre = some H) :
    ∃ C, softCut e.sur e.b.less ned v node pre = some C ∧
      (C.tries = [] ↔ ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) ∧
      ((∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true) → (C.own.map (·.1)).Nodup →
        ∀ m, fillOwn C.own m = topsFill H.tops (fillOwn H.own m)) :=
  softCut_fit (hok.sure_some he) hH (hardCut_low (hok.dom.shape o e he).nolax _ _ _ _ H hH)

/-- **`softCuts_fit` at an open call of a `StOK` state** (the recorded requests in order). -/
theorem softCuts_fitS {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    {og : Nat → Nat} {V : Nat → Noun} {reqs : List (Nat × Need × Nat × Nat)} {H : HCut}
    (hH : hardCuts e.sur e.b.less og V reqs = some H) :
    ∃ C, softCuts e.sur e.b.less og V reqs = some C ∧
      (C.tries = [] ↔ ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) ∧
      ((∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true) → (C.own.map (·.1)).Nodup →
        ∀ m, fillOwn C.own m = topsFill H.tops (fillOwn H.own m)) :=
  softCuts_fit (hok.sure_some he) hH (hardCuts_low (hok.dom.shape o e he).nolax og V reqs H hH)

/-- **`softFill_fit` at an open call of a `StOK` state**: with no request at a soft label of the call, where every
top of the cuts of the ops fits, `RunS` enters the block of the bond with the store of the closed code. -/
theorem softFill_fitS {s : GenSf TM} (hok : StOK s) {rq : List Req} {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) {m : Regs} {og : Nat → Nat} {V : Nat → Noun} {H : HCut}
    (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1)))
    (hH : hardCuts e.sur e.b.less og V e.req.reverse = some H)
    (hall : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true ∧ noLax t.2.2 = true)
    (hn : ∀ C, softCuts e.sur e.b.less og V e.req.reverse = some C → (C.own.map (·.1)).Nodup) :
    softFill s rq o e m = some (some (topsFill H.tops (fillOwn H.own m))) :=
  softFill_fit (hok.sure_some he) hp hr hH (hardCuts_low (hok.dom.shape o e he).nolax og V _ H hH) hall hn

/-- **`softJump_fit` at an open call of a `StOK` state**: where every top fits, `RunS` goes on to the plain call. -/
theorem softJump_fitS (O : Oracle σ) (scry : Noun) {s : GenSf TM} (hok : StOK s) {rq : List Req} {o : Nat}
    {e : SoftCall} (he : HoonMap.get s.soft o = some e) (st : σ) {m : Regs} (tr : Trace) {og : Nat → Nat}
    {V : Nat → Noun} {H : HCut} (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1)))
    (hH : hardCuts e.sur e.b.less og V e.req.reverse = some H)
    (hall : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true) :
    softJump O scry s rq o e st m tr = some Option.none :=
  softJump_fit O scry st tr (hok.sure_some he) hp hr hH (hardCuts_low (hok.dom.shape o e he).nolax og V _ H hH) hall

/-- **A crash of the cuts of the ops at an open call of a `StOK` state is a crash of `RunS` there.** -/
theorem softCuts_noneS {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    {og : Nat → Nat} {V : Nat → Noun} {reqs : List (Nat × Need × Nat × Nat)}
    (hH : hardCuts e.sur e.b.less og V reqs = Option.none) : softCuts e.sur e.b.less og V reqs = Option.none :=
  softCuts_none (hok.sure_some he) hH

/-- **A crash of the cuts of the ops of the recorded requests of an open call of a `StOK` state is a crash of
`RunS` at the block of its bond** (`softFill_crash`), with no request at a soft label of the call. -/
theorem softFill_crashS {s : GenSf TM} (hok : StOK s) {rq : List Req} {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) {m : Regs} {og : Nat → Nat} {V : Nat → Noun}
    (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1)))
    (hH : hardCuts e.sur e.b.less og V e.req.reverse = Option.none) : softFill s rq o e m = some Option.none :=
  softFill_crash (hok.sure_some he) hp hr hH

end Formalization.SkaModel.RunSpec
