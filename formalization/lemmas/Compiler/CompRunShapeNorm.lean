import lemmas.Compiler.CompRunShapeKeep
import lemmas.Compiler.CompShapeColTot
import lemmas.Compiler.CompShapeColRet
import lemmas.Compiler.CompShapeColSur
import lemmas.Ska.SccLoopShape

/-!
# The `laze` of `+run-shape`: normal, and no look at axis `0` (track W5)

The two instances of `runShape_all` (`CompRunShapeKeep.lean`):

* **no look at axis `0`** (`SureZ`): `sureKeep_nz`, NO premise.  `%0 0` gives `*laze`, `+laze-from`
  and `+laze-into` crash at `0`, the halves of `+laze-split` are `mas` of looks not in `1 2 3`, a
  `+peg` of two axes that are not `0` is not `0`, and a part of `+pass-both` has a second axis
  that is not `0` (a first axis `0` crashes `+gep`, or moves no look);
* **normal** (`SureN`, no `[%pair [%none ~] [%none ~]]`): `sureKeep_norm`, under ONE premise on
  the environment, `NeedNormal env`: every callee need `env.need` gives is normal.  It is needed:
  `[2 [0 1] [1 f]]` with a callee whose need is `[%pair [%none ~] [%none ~]]` returns that need as
  the root of its `laze` (`+uni-need-ord` with `[%none ~]` keeps it), so no theorem without it.

From them, at the `%done` run of a sweep: `+inter1-to-inter2` and `+sure-of` answer (`runShape_i12`,
`runShape_sureOf`), so `+laze-may` answers (`runShape_lazeMay`); with `NeedNormal`, the collapse to
its fixed point answers (`runShape_lazeCollapseT`).  **`lazeReal_some`**: `lazeReal` (the sweeps'
compile) answers where `runShape` does, on `%may` with nothing more, on `%must` where the
environment's needs are normal or the collapse answers.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A normal sure need: no `[%pair [%none ~] [%none ~]]` in its shape. -/
def SureN (s : SureO CSet) : Prop := ordNormal s.ned = true

/-- A sure need that looks at no axis `0`. -/
def SureZ (s : SureO CSet) : Prop := ∀ y ∈ HoonSet.toList s.lok, y ≠ 0

/-- Every callee need the environment gives is normal. -/
def NeedNormal (env : ShapeEnv) : Prop := ∀ b n, env.need b = some n → ordNormal n = true

/-! ## Normality at the nodes -/

theorem ordNormal_lazeMust {n : NeedOrd} (h : ordNormal n = true) : ordNormal (lazeMust n) = true := by
  cases n with
  | pair p q => exact (ordNormal_both p q).2 ⟨((ordNormal_pair p q).1 h).2.1, ((ordNormal_pair p q).1 h).2.2⟩
  | both a b => exact h
  | this => rfl
  | none => rfl

theorem ordNormal_splitNed {n : NeedOrd} (h : ordNormal n = true) :
    ordNormal (splitNed n).1 = true ∧ ordNormal (splitNed n).2 = true := by
  cases n with
  | pair p q => exact ⟨((ordNormal_pair p q).1 h).2.1, ((ordNormal_pair p q).1 h).2.2⟩
  | none => exact ⟨rfl, rfl⟩
  | this => exact ⟨rfl, rfl⟩
  | both a b =>
    exact ⟨ordNormal_lazeMust ((ordNormal_both a b).1 h).1, ordNormal_lazeMust ((ordNormal_both a b).1 h).2⟩

theorem ordNormal_tackFold : ∀ (tack : List (Bool × NeedOrd)) (acc : NeedOrd), ordNormal acc = true →
    (∀ e ∈ tack, ordNormal e.2 = true) →
    ordNormal (tack.foldl (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc)
      acc) = true
  | [], acc, ha, _ => ha
  | e :: t, acc, ha, ht => by
    rw [List.foldl_cons]
    apply ordNormal_tackFold t _ _ (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    have he := ht e List.mem_cons_self
    split
    · exact ordNormal_consOrd ha he
    · exact ordNormal_consOrd he ha

theorem ordNormal_intoGo : ∀ (axe : Nat) (ned : NeedOrd) (tack : List (Bool × NeedOrd)) (nd nr : NeedOrd),
    ordNormal ned = true → (∀ e ∈ tack, ordNormal e.2 = true) → intoGo axe ned tack = some (nd, nr) →
    ordNormal nd = true ∧ ordNormal nr = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned tack nd nr hn ht e
    rw [intoGo] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hn, ordNormal_tackFold tack _ rfl ht⟩
    split at e
    · cases e
    have hlt : mas axe < axe := mas_lt axe (by omega)
    have hcons : ∀ (b : Bool) (x : NeedOrd), ordNormal x = true → ∀ e ∈ (b, x) :: tack, ordNormal e.2 = true :=
      fun b x hx e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact hx
        · exact ht e he
    cases ned with
    | none => exact ih _ hlt _ _ _ _ hn (hcons _ _ hn) e
    | this => exact ih _ hlt _ _ _ _ hn (hcons _ _ hn) e
    | pair p q =>
      obtain ⟨-, hp, hq⟩ := (ordNormal_pair p q).1 hn
      simp only at e
      split at e
      · exact ih _ hlt _ _ _ _ hp (hcons _ _ hq) e
      · exact ih _ hlt _ _ _ _ hq (hcons _ _ hp) e
    | both a b =>
      obtain ⟨ha, hb⟩ := (ordNormal_both a b).1 hn
      simp only at e
      split at e
      · exact ih _ hlt _ _ _ _ (ordNormal_lazeMust ha) (hcons _ _ (ordNormal_lazeMust hb)) e
      · exact ih _ hlt _ _ _ _ (ordNormal_lazeMust hb) (hcons _ _ (ordNormal_lazeMust ha)) e

theorem ordNormal_intoNed {axe : Nat} {ned nd nr : NeedOrd} (hn : ordNormal ned = true)
    (e : intoNed axe ned = some (nd, nr)) : ordNormal nd = true ∧ ordNormal nr = true := by
  unfold intoNed at e
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, rfl⟩
  · exact ordNormal_intoGo axe ned [] nd nr hn (fun _ h => absurd h List.not_mem_nil) e

theorem ordNormal_fromOrd : ∀ (axe : Nat) (ned n : NeedOrd), ned ≠ NeedOrd.none → ordNormal ned = true →
    fromOrd axe ned = some n → n ≠ NeedOrd.none ∧ ordNormal n = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned n h0 hn e
    rw [fromOrd] at e
    split at e
    · simp only [Option.some.injEq] at e
      subst e
      exact ⟨h0, hn⟩
    split at e
    · cases e
    have hlt : mas axe < axe := mas_lt axe (by omega)
    cases ex : fromOrd (mas axe) ned with
    | none => split at e <;> (rw [ex] at e; cases e)
    | some x =>
      obtain ⟨hx0, hxn⟩ := ih _ hlt ned x h0 hn ex
      split at e
      · rw [ex, Option.map_some, Option.some.injEq] at e
        subst e
        exact ⟨fun h => NeedOrd.noConfusion h, (ordNormal_pair x NeedOrd.none).2 ⟨fun h => hx0 h.1, hxn, rfl⟩⟩
      · rw [ex, Option.map_some, Option.some.injEq] at e
        subst e
        exact ⟨fun h => NeedOrd.noConfusion h, (ordNormal_pair NeedOrd.none x).2 ⟨fun h => hx0 h.2, rfl, hxn⟩⟩

theorem ordNormal_fromSureS {axe : Nat} {s s' : SureO CSet} (hn : ordNormal s.ned = true)
    (e : fromSureS axe s = some s') : ordNormal s'.ned = true := by
  unfold fromSureS at e
  split at e
  · by_cases ha1 : axe = 1
    · rw [if_pos ha1] at e; cases e
    · rw [if_neg ha1, Option.some.injEq] at e
      subst e; rfl
  · rename_i h0
    cases ef : fromOrd axe s.ned with
    | none => rw [ef] at e; cases e
    | some n =>
      rw [ef, Option.map_some, Option.some.injEq] at e
      subst e
      exact (ordNormal_fromOrd axe s.ned n h0 hn ef).2

theorem ordNormal_needOrdCut : ∀ (axe : Nat) (ned d r : NeedOrd), ordNormal ned = true →
    needOrdCut axe ned = some (some (d, r)) → ordNormal d = true ∧ ordNormal r = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned d r hn e
    unfold needOrdCut at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hn, rfl⟩
    cases ned with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, rfl⟩
    | this => simp at e
    | both _ _ => simp at e
    | pair p q =>
      obtain ⟨-, hp, hq⟩ := (ordNormal_pair p q).1 hn
      simp only at e
      split at e
      · cases e
      have hlt : mas axe < axe := mas_lt axe (by omega)
      split at e
      · cases ek : needOrdCut (mas axe) p with
        | none => rw [ek] at e; cases e
        | some k =>
          cases k with
          | none => rw [ek] at e; simp at e
          | some kk =>
            obtain ⟨k1, k2⟩ := kk
            rw [ek] at e
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨h1, h2⟩ := ih _ hlt p k1 k2 hp ek
            exact ⟨h1, ordNormal_consOrd h2 hq⟩
      · cases ek : needOrdCut (mas axe) q with
        | none => rw [ek] at e; cases e
        | some k =>
          cases k with
          | none => rw [ek] at e; simp at e
          | some kk =>
            obtain ⟨k1, k2⟩ := kk
            rw [ek] at e
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨h1, h2⟩ := ih _ hlt q k1 k2 hq ek
            exact ⟨h1, ordNormal_consOrd hp h2⟩

theorem ordNormal_needOrdFrom {s : Nat} {d nf : NeedOrd} (hn : ordNormal d = true)
    (e : needOrdFrom s d = some nf) : ordNormal nf = true := by
  unfold needOrdFrom at e
  split at e
  · simp only [Option.some.injEq] at e; subst e; exact hn
  · rename_i h0
    exact (ordNormal_fromOrd s d nf h0 hn e).2

/-- **Normality is kept by every arm of `+run-shape`**, where the environment's callee needs are
normal. -/
theorem sureKeep_norm (env : ShapeEnv) (hN : NeedNormal env) : SureKeep env SureN where
  bunt := rfl
  this := rfl
  need := fun b n h => hN b n h
  uni := fun s s2 h1 h2 => ordNormal_uniOrd h1 h2
  split := fun s lh lt _ h => ordNormal_splitNed h
  into := fun axe s ld lr nd nr _ _ eN h => ordNormal_intoNed h eN
  frm := fun axe s s' _ e h => ordNormal_fromSureS h e
  leap := fun p s sur don rec lb lr nf _ e1 _ e4 h =>
    ⟨ordNormal_needOrdFrom (ordNormal_needOrdCut p sur.ned don rec h e1).1 e4,
      (ordNormal_needOrdCut p sur.ned don rec h e1).2⟩

/-! ## No look at axis `0` at the nodes -/

/-- `+laze-leap` at the part axis `0`: `+gep` crashes on every look, so there is none. -/
theorem leapLok_zero {s : Nat} {lok lb lr : CSet} (h : leapLok 0 s lok = some (lb, lr)) :
    lb = HoonSet.empty ∧ lr = HoonSet.empty := by
  unfold leapLok at h
  cases hl : HoonSet.toList lok with
  | nil =>
    rw [hl] at h
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | cons a t =>
    rw [hl, List.foldl_cons] at h
    simp only [Option.bind_some, gep, if_true, Option.map_none] at h
    -- the fold from `none` stays `none` (`Compiler.foldl_bind_none` of `OptLinkTotalMono` is not
    -- imported here)
    have hn : ∀ {α β : Type} (l : List α) (f : β → α → Option β),
        l.foldl (fun acc a => acc.bind fun b => f b a) Option.none = Option.none := by
      intro _ _ l f
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.foldl_cons]; exact ih
    rw [hn] at h
    cases h

/-- **No look at axis `0` is kept by every arm of `+run-shape`**: no premise. -/
theorem sureKeep_nz (env : ShapeEnv) : SureKeep env SureZ where
  bunt := fun y hy => absurd hy (HoonSet.mem_empty y)
  this := fun y hy => absurd hy (HoonSet.mem_empty y)
  need := fun _ _ _ y hy => absurd hy (HoonSet.mem_empty y)
  uni := fun s s2 h1 h2 y hy => by
    rcases (HoonSet.mem_uni _ _ y).1 hy with h | h
    · exact h1 y h
    · exact h2 y h
  split := fun s lh lt e h => by
    rw [splitLokS_eq s.lok h, Option.some.injEq] at e
    obtain ⟨n1, n2⟩ := ssFold_nz (HoonSet.toList s.lok) (HoonSet.empty, HoonSet.empty) h
      (fun y hy => absurd hy (HoonSet.mem_empty y)) (fun y hy => absurd hy (HoonSet.mem_empty y))
    rw [e] at n1 n2
    exact ⟨n1, n2⟩
  into := fun axe s ld lr nd nr ha e _ h => by
    rw [intoLokS_eq axe ha s.lok h, Option.some.injEq] at e
    have := lziF_nz axe ha s.lok h
    unfold lziF at this
    rw [e] at this
    exact this
  frm := fun axe s s' ha e h => fromSureS_nz axe s s' h ha e
  leap := fun p s sur don rec lb lr nf hs e1 e3 e4 h => by
    by_cases hp : p = 0
    · subst hp
      obtain ⟨rfl, rfl⟩ := leapLok_zero e3
      exact ⟨fun y hy => absurd hy (HoonSet.mem_empty y), fun y hy => absurd hy (HoonSet.mem_empty y)⟩
    · exact leapLok_lok hp hs h e3

/-! ## `+laze-to-inter1` -/

section
variable {R : Nat → Nat → Prop}

mutual
/-- Normal sure needs in a `laze`, normal needs in `+laze-to-inter1` of it. -/
theorem lazeToI1_normal : ∀ l : Laze CSet, LzAll SureN R l → I1.AllN (fun s => ordNormal s = true) (lazeToI1 l)
  | Laze.mk s f b, ⟨hs, hf, hb⟩ => by
    rw [lazeToI1]
    exact lazeToI1B_normal b hb s.ned s.lok (lazeToI1F f) hs (lazeToI1F_normal f hf)
theorem lazeToI1F_normal : ∀ f : List ((Nat × Laze CSet) × (Nat × Laze CSet)), LzAllF SureN R f →
    I1.AllNF (fun s => ordNormal s = true) (lazeToI1F f)
  | [], _ => by rw [lazeToI1F, I1.AllNF]; trivial
  | ((oy, y), (on, n)) :: r, ⟨_, hy, hn, hr⟩ => by
    rw [lazeToI1F, I1.AllNF]
    exact ⟨lazeToI1_normal y hy, lazeToI1_normal n hn, lazeToI1F_normal r hr⟩
theorem lazeToI1B_normal : ∀ b : List (Nat × Laze CSet), LzAllB SureN R b →
    ∀ (ned : NeedOrd) (lok : CSet) (fk : List (I1 CSet × I1 CSet)),
    ordNormal ned = true → I1.AllNF (fun s => ordNormal s = true) fk → I1.AllN (fun s => ordNormal s = true) (lazeToI1B b ned lok fk)
  | [], _, ned, lok, fk, hl, hf => by rw [lazeToI1B, I1.AllN]; exact ⟨hl, hf⟩
  | (ob, i) :: r, ⟨hi', hr⟩, ned, lok, fk, hl, hf => by
    have hi := lazeToI1_normal i hi'
    rw [lazeToI1B]
    apply lazeToI1B_normal r hr
    · generalize lazeToI1 i = J at hi
      obtain ⟨n', l', f'⟩ := J
      rw [I1.AllN] at hi
      exact ordNormal_uniOrd hi.1 hl
    · refine I1.allNF_append _ _ ?_ hf
      generalize lazeToI1 i = J at hi
      obtain ⟨n', l', f'⟩ := J
      rw [I1.AllN] at hi
      exact hi.2
end

mutual
/-- No look at `0` in a `laze`, none in `+laze-to-inter1` of it. -/
theorem lazeToI1_lokOk : ∀ l : Laze CSet, LzAll SureZ R l → I1.LokOk (lazeToI1 l)
  | Laze.mk s f b, ⟨hs, hf, hb⟩ => by
    rw [lazeToI1]
    exact lazeToI1B_lokOk b hb s.ned s.lok (lazeToI1F f) hs (lazeToI1F_lokOk f hf)
theorem lazeToI1F_lokOk : ∀ f : List ((Nat × Laze CSet) × (Nat × Laze CSet)), LzAllF SureZ R f →
    I1.LokOkF (lazeToI1F f)
  | [], _ => by rw [lazeToI1F, I1.LokOkF]; trivial
  | ((oy, y), (on, n)) :: r, ⟨_, hy, hn, hr⟩ => by
    rw [lazeToI1F, I1.LokOkF]
    exact ⟨lazeToI1_lokOk y hy, lazeToI1_lokOk n hn, lazeToI1F_lokOk r hr⟩
theorem lazeToI1B_lokOk : ∀ b : List (Nat × Laze CSet), LzAllB SureZ R b →
    ∀ (ned : NeedOrd) (lok : CSet) (fk : List (I1 CSet × I1 CSet)),
    (∀ y ∈ HoonSet.toList lok, y ≠ 0) → I1.LokOkF fk → I1.LokOk (lazeToI1B b ned lok fk)
  | [], _, ned, lok, fk, hl, hf => by rw [lazeToI1B, I1.LokOk]; exact ⟨hl, hf⟩
  | (ob, i) :: r, ⟨hi', hr⟩, ned, lok, fk, hl, hf => by
    have hi := lazeToI1_lokOk i hi'
    rw [lazeToI1B]
    apply lazeToI1B_lokOk r hr
    · intro y hy
      rcases (HoonSet.mem_uni lok (lazeToI1 i).lok y).1 hy with hy | hy
      · exact hl y hy
      · generalize lazeToI1 i = J at hi hy
        obtain ⟨n', l', f'⟩ := J
        rw [I1.LokOk] at hi
        exact hi.1 y hy
    · refine I1.lokOkF_append _ _ ?_ hf
      generalize lazeToI1 i = J at hi
      obtain ⟨n', l', f'⟩ := J
      rw [I1.LokOk] at hi
      exact hi.2
end
end

/-! ## The `laze` of a run -/

section
variable {env : ShapeEnv} {sup : Option Nomm} {nm : Nomm} {goal : GoalS CSet} {st st1 : RSt CSet}
  {l : Laze CSet}

/-- **What `+run-shape` returns looks at no axis `0`**, at every nomm, from a goal that does not. -/
theorem runShape_nz_all (hg : GoalA SureZ goal) (h : runShape env sup nm goal st = some (l, st1)) :
    LzAll SureZ NoLab l :=
  runShape_all (sureKeep_nz env) nm sup goal st l st1 hg h

/-- **What `+run-shape` returns is normal**, at every nomm, from a normal goal, where the
environment's callee needs are normal. -/
theorem runShape_normal_all (hN : NeedNormal env) (hg : GoalA SureN goal)
    (h : runShape env sup nm goal st = some (l, st1)) : LzAll SureN NoLab l :=
  runShape_all (sureKeep_norm env hN) nm sup goal st l st1 hg h

/-- `+inter1-to-inter2` answers on the `laze` of a run. -/
theorem runShape_i12 (hg : GoalA SureZ goal) (h : runShape env sup nm goal st = some (l, st1)) (cape : Cape) :
    (i12 cape (lazeToI1 l)).isSome :=
  i12_some cape _ (lazeToI1_lokOk l (runShape_nz_all hg h))

/-- `+sure-of` of the root answers on the `laze` of a run. -/
theorem runShape_sureOf (hg : GoalA SureZ goal) (h : runShape env sup nm goal st = some (l, st1)) (cape : Cape) :
    ∃ sur, sureOfS l.sure.ned l.sure.lok cape = some sur := by
  have hz := runShape_nz_all hg h
  obtain ⟨s, f, b⟩ := l
  obtain ⟨r, hr⟩ := sureOf_some cape s.lok hz.1 s.ned
  exact ⟨r, by simp only [Laze.sure]; rw [sureOfS_eq]; exact hr⟩

/-- **`+laze-may` answers on the `laze` of a run.** -/
theorem runShape_lazeMay (hg : GoalA SureZ goal) (h : runShape env sup nm goal st = some (l, st1)) (cape : Cape) :
    (lazeMay l cape).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (runShape_i12 hg h cape)
  unfold lazeMay
  rw [ht]
  rfl

/-- **The collapse to its fixed point answers on the `laze` of a run**, where the environment's
callee needs are normal. -/
theorem runShape_lazeCollapseT (hN : NeedNormal env) (h : runShape env sup nm GoalS.done st = some (l, st1))
    (cape : Cape) : (lazeCollapseT l cape).isSome :=
  lazeCollapseT_some (runShape_i12 (goal := GoalS.done) trivial h cape)
    (lazeToI1_normal l (runShape_normal_all (goal := GoalS.done) hN trivial h))
end

open SccLoop in
/-- **THE SWEEPS' COMPILE ANSWERS WHERE `+run-shape` DOES**: on `%may` with nothing more; on `%must`
where the environment's callee needs are normal (`NeedNormal`) or the collapse answers. -/
theorem lazeReal_some {x : ShapeX} {mode : Mode} {env : CallEnv} {m : MemInfo}
    (hr : (runShape (S := CSet) (shapeEnvOf x env) Option.none m.nm GoalS.done rsSt0).isSome)
    (hN : mode = Mode.must → NeedNormal (shapeEnvOf x env) ∨ (lazeReal x mode env m).isSome) :
    (lazeReal x mode env m).isSome := by
  obtain ⟨⟨l, st⟩, he⟩ := Option.isSome_iff_exists.1 hr
  obtain ⟨sur, hs⟩ := runShape_sureOf (goal := GoalS.done) trivial he m.cape
  have hcol : (collapseOf mode l m.cape).isSome ∨ (lazeReal x mode env m).isSome := by
    cases mode with
    | must =>
      rcases hN rfl with hn | hl
      · exact Or.inl (runShape_lazeCollapseT hn he m.cape)
      · exact Or.inr hl
    | may => exact Or.inl (runShape_lazeMay (goal := GoalS.done) trivial he m.cape)
    | done => exact Or.inl (runShape_lazeMay (goal := GoalS.done) trivial he m.cape)
  rcases hcol with hc | hl
  · obtain ⟨col, hc⟩ := Option.isSome_iff_exists.1 hc
    rw [lazeReal_eq x mode env m l st he col hc sur hs]
    rfl
  · exact hl

open SccLoop in
/-- The sweeps' compile answers only where `+run-shape` does (so the restated `SweepRunTotal` is
weaker than the old one). -/
theorem lazeReal_runShape {x : ShapeX} {mode : Mode} {env : CallEnv} {m : MemInfo}
    (h : (lazeReal x mode env m).isSome) :
    (runShape (S := CSet) (shapeEnvOf x env) Option.none m.nm GoalS.done rsSt0).isSome := by
  unfold lazeReal lazeRealG at h
  cases e : runShape (S := CSet) (shapeEnvOf x env) Option.none m.nm GoalS.done rsSt0 with
  | none => rw [e] at h; exact absurd h (by simp)
  | some _ => rfl

end Compiler
end Formalization

#check @Formalization.Compiler.runShape_nz_all
#check @Formalization.Compiler.runShape_normal_all
#check @Formalization.Compiler.runShape_lazeCollapseT
#check @Formalization.Compiler.runShape_lazeMay
#check @Formalization.Compiler.lazeReal_some
#check @Formalization.Compiler.lazeReal_runShape
#print axioms Formalization.Compiler.runShape_nz_all
#print axioms Formalization.Compiler.runShape_normal_all
#print axioms Formalization.Compiler.lazeReal_some
