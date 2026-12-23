import lemmas.Fin.FinDetLaw
import lemmas.Fin.FinProg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET) from the trees of `+run-shape` (track FIN, run sixteen, task 1)

The law at each node (`FinDetLaw.lean`) composed over a whole nomm, over the calls, and over the table.

* `Inl code nm nm'`: the graph of `+inlined` (`lemmas/Total/Inlined.lean`, `inlWalk`): `nm'` is `nm` with some
  direct calls `[%2 p q [c ~]]`, whose formula part is `+safe-fol-fol`, replaced by `[%7 p' m]`, `m` the inlined
  nomm of `c`.  The reference runs the nomm of the code table, `+run-shape` runs the inlined nomm.
* `Tr need PureB nm' g l`: a TREE of one run of `+run-shape` on the inlined nomm `nm'` under the goal `g` with the
  result `l`: at each node the trees of the parts and what the arms of the node do to the `laze`s, as plain
  implications between agreements (the conclusions of `lazeSplit_agr`, `lazeFrom_agr`, `lazeInto_agr`,
  `lazeCopy_agr`, .. of `FinDetSame.lean`).  At a kept call `[%2 p q [b k]]` the clause `hcl`: the call is DROPPED
  (the goal asks nothing of the product and `b` is pure, `PureB b`), or `p` is asked whole (a memo key), or the
  goal of `p` holds the need `need b` of the callee.
* `det_step`, **`det_all`**: under a tree, the law `DetAt` at every fuel, for the nomm of the code table against
  the inlined nomm.
* **`bellAt_all`**: with a table of trees (`TreeTab`: each bell with a need has a tree of its inlined nomm under
  `%done` whose root `laze` is COVERED by the need: two fitting subjects that agree at the need agree at the root
  `laze`), every bell obeys the law on two fitting subjects that agree at its need: at the same fuel, outcomes the
  same up to the content of mean frames (`BellAt`).
* **`needDet_of_trees`**: `NeedDet code need` (`FinProg.lean`); **`needDetT_of_trees`**: the converse half, with
  the same fuel (the statement of the backward track's `NeedDetT`, `lemmas/Bwd/BwdDef.lean`, written out: this
  file cannot import it).

Hypotheses left, each a statement about the compile and not about the reference, each executed (row E16, K16):
* `TreeTab code need PureB`: discharged by the walk over `+run-shape` (the tree of a run that returns, with
  `LazeOK` of the totality track and `KeyFn`) and by the coverage of `+laze-collapse` and the bake;
* `PureU code PureB`: a bell flagged pure returns a product at the SAME fuel on every subject that fits it
  (stronger than `PureBell`, `FinEnvPure.lean`, which has no fuel on the second subject);
* `CodeOK`, `FolOK`: theorems at the states of the pokes (`CodeOKS.folOK`, `FinInline.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

variable {S : Type} [HoonSet S]

/-! ## 1. The graph of `+inlined` -/

/-- The graph of the walk of `+inlined`. -/
inductive Inl (code : Bell → Option Nomm) : Nomm → Nomm → Prop where
  | cons {p q p' q'} : Inl code p p' → Inl code q q' → Inl code (Nomm.cons p q) (Nomm.cons p' q')
  | n0 {a} : Inl code (Nomm.n0 a) (Nomm.n0 a)
  | n1 {x} : Inl code (Nomm.n1 x) (Nomm.n1 x)
  | two {p q p' q'} : Inl code p p' → Inl code q q' → Inl code (Nomm.n2 p q Option.none) (Nomm.n2 p' q' Option.none)
  | call {p q p' q' c k} : Inl code p p' → Inl code q q' →
      Inl code (Nomm.n2 p q (some (c, k))) (Nomm.n2 p' q' (some (c, k)))
  | inline {p q p' c k nc m} : Inl code p p' → safeFolFol q = true → code c = some nc → Inl code nc m →
      Inl code (Nomm.n2 p q (some (c, k))) (Nomm.n7 p' m)
  | n3 {p p'} : Inl code p p' → Inl code (Nomm.n3 p) (Nomm.n3 p')
  | n4 {p p'} : Inl code p p' → Inl code (Nomm.n4 p) (Nomm.n4 p')
  | n5 {p q p' q'} : Inl code p p' → Inl code q q' → Inl code (Nomm.n5 p q) (Nomm.n5 p' q')
  | n6 {p q r p' q' r'} : Inl code p p' → Inl code q q' → Inl code r r' →
      Inl code (Nomm.n6 p q r) (Nomm.n6 p' q' r')
  | n7 {p q p' q'} : Inl code p p' → Inl code q q' → Inl code (Nomm.n7 p q) (Nomm.n7 p' q')
  | n10 {a v q v' q'} : Inl code v v' → Inl code q q' → Inl code (Nomm.n10 a v q) (Nomm.n10 a v' q')
  | n11s {tag q q' body} : Inl code q q' → Inl code (Nomm.n11s tag q body) (Nomm.n11s tag q' body)
  | n11d {tag h q h' q' body} : Inl code h h' → Inl code q q' →
      Inl code (Nomm.n11d tag h q body) (Nomm.n11d tag h' q' body)
  | n12 {p q p' q'} : Inl code p p' → Inl code q q' → Inl code (Nomm.n12 p q) (Nomm.n12 p' q')
  | mean {p q p' q' b body k} : Inl code p p' → Inl code q q' →
      Inl code (Nomm.mean p b q body k) (Nomm.mean p' b q' body k)

variable {code : Bell → Option Nomm}

/-- `+inlined` makes no nomm safe that was not. -/
theorem Inl.safe {nm nm' : Nomm} (h : Inl code nm nm') :
    (safeNomm nm' = true → safeNomm nm = true) ∧ (safeFolFol nm' = true → safeFolFol nm = true) := by
  induction h with
  | cons _ _ i1 i2 =>
    simp only [safeNomm, safeFolFol, Bool.and_eq_true]
    exact ⟨fun h => ⟨i1.1 h.1, i2.1 h.2⟩, fun h => ⟨i1.2 h.1, i2.2 h.2⟩⟩
  | n0 => exact ⟨id, id⟩
  | n1 => exact ⟨id, id⟩
  | n11s _ i =>
    simp only [safeNomm, safeFolFol, Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1, i.1 h.2⟩, fun h => ⟨h.1, i.2 h.2⟩⟩
  | n11d _ _ i1 i2 =>
    simp only [safeNomm, safeFolFol, Bool.and_eq_true]
    exact ⟨fun h => ⟨⟨h.1.1, i1.1 h.1.2⟩, i2.1 h.2⟩, fun h => ⟨⟨h.1.1, i1.1 h.1.2⟩, i2.2 h.2⟩⟩
  | mean _ _ i1 i2 =>
    simp only [safeNomm, safeFolFol, Bool.and_eq_true]
    exact ⟨fun h => ⟨i1.1 h.1, i2.1 h.2⟩, fun h => ⟨i1.1 h.1, i2.2 h.2⟩⟩
  | two _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | call _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | inline _ _ _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n3 _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n4 _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n5 _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n6 _ _ _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n7 _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n10 _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩
  | n12 _ _ _ _ => exact ⟨fun h => by simp [safeNomm] at h, fun h => by simp [safeFolFol] at h⟩

/-! ## 2. The tree of a run of `+run-shape` -/

/-- The clause of a kept direct call of `b`, the goal of its subject part `gp`, the goal of the call `g`. -/
def CallCl (need : Bell → Option NeedOrd) (PureB : Bell → Prop) (b : Bell) (g gp : GoalS S) : Prop :=
  ((∀ v v', RelV g v v') ∧ PureB b) ∨ (∀ s s', RelV gp s s' → s = s') ∨
    ∃ ned, need b = some ned ∧ ∀ s s', RelV gp s s' → agO ned s s'

/-- **The clause of a `%mean`** (run twenty-one): the bell `b` of the trap's arm, the goal `gp` of the trap.
`+mean-konst` gave a constant, and then `+run-shape` asks nothing of the trap (`[%none ~]`): the arm returns ONE
product on every trap that fits the bell (said of `+mink` on the bell's formula, with no gate, as `+mack` runs
it: no code table in the text, so the clause does not move when the table grows).  Or the goal of the trap holds
the need of the bell, as at a kept call.  It is what the walk of `+mink` reads to get `MackSame` of the two
traps (`FinDetMink.lean`); the coarse walk does not read it. -/
def MeanCl (need : Bell → Option NeedOrd) (b : Bell) (gp : GoalS S) : Prop :=
  (∃ v, ∀ x, SkaModel.Fits b.less x → Mink libT (A 0) [] x b.fol (Tone.zero v)) ∨
    ∃ ned, need b = some ned ∧ ∀ s s', RelV gp s s' → agO ned s s'

/-- **The tree of one run of `+run-shape`** on an inlined nomm, read for the law of two subjects. -/
inductive Tr (need : Bell → Option NeedOrd) (PureB : Bell → Prop) : Nomm → GoalS S → Laze S → Prop where
  | cons {p q g hed tel l1 l2 l} :
      (∀ a a' b b', AgrL hed a a' → AgrL tel b b' → RelV g (Noun.cell a b) (Noun.cell a' b')) →
      Tr need PureB p (GoalS.next hed) l1 → Tr need PureB q (GoalS.next tel) l2 →
      (∀ x y, AgrL l x y → AgrL l1 x y) → (∀ x y, AgrL l x y → AgrL l2 x y) → Tr need PureB (Nomm.cons p q) g l
  | n0 {ax g l} :
      (∀ x y, AgrL l x y → (slot? ax x = Option.none ∧ slot? ax y = Option.none) ∨
        ∃ v v', slot? ax x = some v ∧ slot? ax y = some v' ∧ RelV g v v') → Tr need PureB (Nomm.n0 ax) g l
  | n1 {k g l} : Tr need PureB (Nomm.n1 k) g l
  | two {p q g l1 l2 l} : Tr need PureB p (GoalS.next thisL) l1 → Tr need PureB q (GoalS.next thisL) l2 →
      (∀ x y, AgrL l x y → AgrL l1 x y) → (∀ x y, AgrL l x y → AgrL l2 x y) →
      Tr need PureB (Nomm.n2 p q Option.none) g l
  | callS {p q b k g gp l1 l} : Tr need PureB p gp l1 → safeFolFol q = true →
      (∀ x y, AgrL l x y → AgrL l1 x y) → CallCl need PureB b g gp → Tr need PureB (Nomm.n2 p q (some (b, k))) g l
  | callQ {p q b k g gp l1 l2 l} : Tr need PureB p gp l1 → Tr need PureB q (GoalS.next noneL) l2 →
      (∀ x y, AgrL l x y → AgrL l1 x y) → (∀ x y, AgrL l x y → AgrL l2 x y) → CallCl need PureB b g gp →
      Tr need PureB (Nomm.n2 p q (some (b, k))) g l
  | three {p g gp l1 l} : (∀ v v', RelV gp v v' → RelV g (wut v) (wut v')) → Tr need PureB p gp l1 →
      (∀ x y, AgrL l x y → AgrL l1 x y) → Tr need PureB (Nomm.n3 p) g l
  | four {p g l1 l} : Tr need PureB p (GoalS.next thisL) l1 → (∀ x y, AgrL l x y → AgrL l1 x y) →
      Tr need PureB (Nomm.n4 p) g l
  | five {p q g l1 l2 l} : Tr need PureB p (GoalS.next thisL) l1 → Tr need PureB q (GoalS.next thisL) l2 →
      (∀ x y, AgrL l x y → AgrL l1 x y) → (∀ x y, AgrL l x y → AgrL l2 x y) → Tr need PureB (Nomm.n5 p q) g l
  | six {p q r g gb lc l0 l1 l} : Tr need PureB p GoalS.pick lc → Tr need PureB q gb l0 → Tr need PureB r gb l1 →
      (∀ v v', RelV gb v v' → RelV g v v') → (∀ x y, AgrL l x y → AgrL lc x y) →
      (∀ x y, AgrL l x y → AgrL l0 x y) → (∀ x y, AgrL l x y → AgrL l1 x y) → Tr need PureB (Nomm.n6 p q r) g l
  | seven {p q g lq l} : Tr need PureB p (GoalS.next lq) l → Tr need PureB q g lq → Tr need PureB (Nomm.n7 p q) g l
  | ten {a v q g don rec lD lR l} :
      (∀ xv xv' tt tt' e e', edit? a xv tt = some e → edit? a xv' tt' = some e' → AgrL don xv xv' →
        AgrL rec tt tt' → RelV g e e') →
      (∀ tt tt', AgrL rec tt tt' → (slot? a tt = Option.none ∧ slot? a tt' = Option.none) ∨
        ∃ w w', slot? a tt = some w ∧ slot? a tt' = some w') →
      Tr need PureB v (GoalS.next don) lD → Tr need PureB q (GoalS.next rec) lR →
      (∀ x y, AgrL l x y → AgrL lD x y) → (∀ x y, AgrL l x y → AgrL lR x y) → Tr need PureB (Nomm.n10 a v q) g l
  | hintS {tag q body g gq lq l} : Tr need PureB q gq lq → (∀ v v', RelV gq v v' → RelV g v v') →
      (∀ x y, AgrL l x y → AgrL lq x y) → Tr need PureB (Nomm.n11s tag q body) g l
  | hintDS {tag h q body g gq lq l} : safeNomm h = true → stopTag tag = false → Tr need PureB q gq lq →
      (∀ v v', RelV gq v v' → RelV g v v') → (∀ x y, AgrL l x y → AgrL lq x y) →
      Tr need PureB (Nomm.n11d tag h q body) g l
  | hintD {tag h q body g gq gh lh lq l} : (∀ c c', RelV gh c c' → stopTag tag = true → c = c') →
      Tr need PureB h gh lh → Tr need PureB q gq lq → (∀ v v', RelV gq v v' → RelV g v v') →
      (∀ x y, AgrL l x y → AgrL lh x y) → (∀ x y, AgrL l x y → AgrL lq x y) →
      Tr need PureB (Nomm.n11d tag h q body) g l
  | mean {p b q body k g gq gp lp lq l} : Tr need PureB p gp lp → Tr need PureB q gq lq →
      (∀ v v', RelV gq v v' → RelV g v v') → (∀ x y, AgrL l x y → AgrL lp x y) →
      (∀ x y, AgrL l x y → AgrL lq x y) → MeanCl need b gp → Tr need PureB (Nomm.mean p b q body k) g l
  | twelve {p q g l1 l2 l} : Tr need PureB p (GoalS.next thisL) l1 → Tr need PureB q (GoalS.next thisL) l2 →
      (∀ x y, AgrL l x y → AgrL l1 x y) → (∀ x y, AgrL l x y → AgrL l2 x y) → Tr need PureB (Nomm.n12 p q) g l

/-! ## 3. The law over a tree -/

/-- **The law of a bell at one fuel**: on two subjects that fit it and agree at its need. -/
def BellAt (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (n : Nat) (gul : Noun := A 0) : Prop :=
  ∀ b nb nd, code b = some nb → need b = some nd → ∀ (s s' : Noun) (t t' : Trace) (r : Tone),
    SkaModel.Fits b.less s → SkaModel.Fits b.less s' → agO nd s s' → t.map blurFrame = t'.map blurFrame →
    nommF libT gul code n t s nb = some r →
    ∃ r', nommF libT gul code n t' s' nb = some r' ∧ RunSpec.blur (some r') = RunSpec.blur (some r)

/-- **(PURE-U)**: a bell flagged pure gives a product at the same fuel on every subject that fits it. -/
def PureU (code : Bell → Option Nomm) (PureB : Bell → Prop) (gul : Noun := A 0) : Prop :=
  ∀ b nb, PureB b → code b = some nb → ∀ (s s' : Noun) (t t' : Trace) (n : Nat) (r : Tone),
    SkaModel.Fits b.less s → SkaModel.Fits b.less s' → nommF libT gul code n t s nb = some r →
    ∃ v v', r = Tone.zero v ∧ nommF libT gul code n t' s' nb = some (Tone.zero v')

/-- A subject that fits a bell fits its nomm, in the sense (RUN) takes. -/
theorem fits_of_code (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {b : Bell} {nb : Nomm} {s : Noun}
    (hnb : code b = some nb) (hs : SkaModel.Fits b.less s) : Fits (gul := gul) code nb s :=
  ⟨⟨_, _, hc b nb hnb, hs⟩, hfol b nb s hnb hs⟩

/-- The clause of a kept call gives what `det_call` takes. -/
theorem callCl_hcal {need : Bell → Option NeedOrd} {PureB : Bell → Prop} (hpu : PureU (gul := gul) code PureB) {n : Nat}
    (hB : BellAt (gul := gul) code need n) {b : Bell} {g gp : GoalS S} (hcl : CallCl need PureB b g gp) :
    ∀ nb, code b = some nb → ∀ (s s' : Noun) (t t' : Trace) (r : Tone), SkaModel.Fits b.less s →
      SkaModel.Fits b.less s' → RelV gp s s' → t.map blurFrame = t'.map blurFrame →
      nommF libT gul code n t s nb = some r → ∃ r', nommF libT gul code n t' s' nb = some r' ∧ RelO g r r' := by
  intro nb hnb s s' t t' r fs fs' hrel ht hr
  rcases hcl with ⟨hg, hp⟩ | hsame | ⟨ned, hned, hag⟩
  · obtain ⟨v, v', rfl, e⟩ := hpu b nb hp hnb s s' t t' n r fs fs' hr
    exact ⟨_, e, hg v v'⟩
  · have es := hsame s s' hrel
    subst es
    have hb := nommF_blur code gul n t t' s nb ht
    rw [hr] at hb
    cases hy : nommF libT gul code n t' s nb with
    | none => rw [hy] at hb; cases r <;> simp [RunSpec.blur] at hb
    | some r' => rw [hy] at hb; exact ⟨r', rfl, relO_of_blur hb⟩
  · obtain ⟨r', e, hb⟩ := hB b nb ned hnb hned s s' t t' r fs fs' (hag s s' hrel) ht hr
    exact ⟨r', e, relO_of_blur hb.symm⟩

/-- **One more fuel.** -/
theorem det_step (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {need : Bell → Option NeedOrd} {PureB : Bell → Prop}
    (hpu : PureU (gul := gul) code PureB) {n : Nat}
    (hD : ∀ (nm nm' : Nomm) (g : GoalS S) (l : Laze S), Inl code nm nm' → Tr need PureB nm' g l →
      DetAt (gul := gul) code n nm g l)
    (hB : BellAt (gul := gul) code need n) :
    ∀ (nm nm' : Nomm) (g : GoalS S) (l : Laze S), Inl code nm nm' → Tr need PureB nm' g l →
      DetAt (gul := gul) code (n + 1) nm g l := by
  intro nm nm' g l hI hT
  cases hT with
  | cons hs h1 h2 t1 t2 =>
    cases hI with
    | cons i1 i2 => exact det_cons (gul := gul) hs ((hD _ _ _ _ i1 h1).mono t1) ((hD _ _ _ _ i2 h2).mono t2)
  | n0 hf => cases hI; exact det_n0 (gul := gul) hf
  | n1 => cases hI; exact det_n1 (gul := gul)
  | two h1 h2 t1 t2 =>
    cases hI with
    | two i1 i2 => exact det_two (gul := gul) ((hD _ _ _ _ i1 h1).mono t1) ((hD _ _ _ _ i2 h2).mono t2)
  | callS h1 hs t1 hcl =>
    cases hI with
    | call i1 i2 =>
      exact det_call (gul := gul) hc ((hD _ _ _ _ i1 h1).mono t1) (Or.inl (i2.safe.2 hs)) (callCl_hcal hpu hB hcl)
  | callQ h1 h2 t1 t2 hcl =>
    cases hI with
    | call i1 i2 =>
      exact det_call (gul := gul) hc ((hD _ _ _ _ i1 h1).mono t1) (Or.inr ((hD _ _ _ _ i2 h2).mono t2))
        (callCl_hcal hpu hB hcl)
  | three hrel h1 t1 =>
    cases hI with
    | n3 i1 => exact det_three (gul := gul) hrel ((hD _ _ _ _ i1 h1).mono t1)
  | four h1 t1 =>
    cases hI with
    | n4 i1 => exact det_four (gul := gul) ((hD _ _ _ _ i1 h1).mono t1)
  | five h1 h2 t1 t2 =>
    cases hI with
    | n5 i1 i2 => exact det_five (gul := gul) ((hD _ _ _ _ i1 h1).mono t1) ((hD _ _ _ _ i2 h2).mono t2)
  | six hp hq hr hg tc t0 t1 =>
    cases hI with
    | n6 i1 i2 i3 =>
      exact det_six (gul := gul) ((hD _ _ _ _ i1 hp).mono tc) (((hD _ _ _ _ i2 hq).mono t0).goal hg)
        (((hD _ _ _ _ i3 hr).mono t1).goal hg)
  | seven hp hq =>
    cases hI with
    | n7 i1 i2 => exact det_seven (gul := gul) hc (hD _ _ _ _ i1 hp) (hD _ _ _ _ i2 hq)
    | inline i1 hs hnc i2 =>
      refine det_call hc (hD _ _ _ _ i1 hp) (Or.inl hs) ?_
      intro nb hnb s s' t t' r fs fs' hrel ht hr
      rw [hnc] at hnb
      cases hnb
      exact (hD _ _ _ _ i2 hq) s s' t t' r (fits_of_code hc hfol hnc fs) (fits_of_code hc hfol hnc fs') hrel ht hr
  | ten hinto hslot hv hq tD tR =>
    cases hI with
    | n10 i1 i2 => exact det_ten (gul := gul) hinto hslot ((hD _ _ _ _ i1 hv).mono tD) ((hD _ _ _ _ i2 hq).mono tR)
  | hintS hq hg tq =>
    cases hI with
    | n11s i1 => exact det_hintS (gul := gul) (((hD _ _ _ _ i1 hq).mono tq).goal hg)
  | hintDS hsafe hst hq hg tq =>
    cases hI with
    | n11d i1 i2 =>
      exact det_hintD (gul := gul) (gh := GoalS.next noneL) (fun c c' _ hs => by rw [hst] at hs; cases hs)
        (det_safe (i1.safe.1 hsafe) l) (((hD _ _ _ _ i2 hq).mono tq).goal hg)
  | hintD htr hh hq hg th tq =>
    cases hI with
    | n11d i1 i2 =>
      exact det_hintD (gul := gul) htr ((hD _ _ _ _ i1 hh).mono th) (((hD _ _ _ _ i2 hq).mono tq).goal hg)
  | mean hp hq hg tp tq =>
    cases hI with
    | mean i1 i2 => exact det_mean (gul := gul) ((hD _ _ _ _ i1 hp).mono tp) (((hD _ _ _ _ i2 hq).mono tq).goal hg)
  | twelve h1 h2 t1 t2 =>
    cases hI with
    | n12 i1 i2 => exact det_twelve ((hD _ _ _ _ i1 h1).mono t1) ((hD _ _ _ _ i2 h2).mono t2)

/-! ## 4. The table -/

/-- **The table of trees**: each bell with a need has a tree of its inlined nomm under `%done`, and its need
covers the root `laze`: two subjects that fit the bell and agree at the need agree at the root `laze`. -/
def TreeTab (S : Type) [HoonSet S] (code : Bell → Option Nomm) (need : Bell → Option NeedOrd)
    (PureB : Bell → Prop) : Prop :=
  ∀ b nb nd, code b = some nb → need b = some nd → ∃ (nmI : Nomm) (lb : Laze S), Inl code nb nmI ∧
    Tr need PureB nmI GoalS.done lb ∧
    ∀ s s', SkaModel.Fits b.less s → SkaModel.Fits b.less s' → agO nd s s' → AgrL lb s s'

theorem bellAt_of_det (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {need : Bell → Option NeedOrd}
    {PureB : Bell → Prop} (htab : TreeTab S code need PureB) {n : Nat}
    (hD : ∀ (nm nm' : Nomm) (g : GoalS S) (l : Laze S), Inl code nm nm' → Tr need PureB nm' g l →
      DetAt (gul := gul) code n nm g l) : BellAt (gul := gul) code need n := by
  intro b nb nd hnb hnd s s' t t' r fs fs' hag ht hr
  obtain ⟨nmI, lb, hI, hT, hcov⟩ := htab b nb nd hnb hnd
  obtain ⟨r', e, hrel⟩ := hD nb nmI GoalS.done lb hI hT s s' t t' r (fits_of_code hc hfol hnb fs)
    (fits_of_code hc hfol hnb fs') (hcov s s' fs fs' hag) ht hr
  exact ⟨r', e, blur_of_relO hrel⟩

/-- **The law at every fuel, under every tree.** -/
theorem det_all (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {need : Bell → Option NeedOrd} {PureB : Bell → Prop}
    (hpu : PureU (gul := gul) code PureB) (htab : TreeTab S code need PureB) :
    ∀ (n : Nat) (nm nm' : Nomm) (g : GoalS S) (l : Laze S), Inl code nm nm' → Tr need PureB nm' g l →
      DetAt (gul := gul) code n nm g l
  | 0 => fun nm _ g l _ _ => detAt_zero (gul := gul) nm g l
  | n + 1 => det_step hc hfol hpu (det_all hc hfol hpu htab n) (bellAt_of_det hc hfol htab (det_all hc hfol hpu htab n))

/-- **The reference does not read a subject outside the need of its bell**: on two subjects that fit the bell
and agree at its need, at the same fuel, in traces the same up to the content of mean frames, the outcomes are
the same up to that content. -/
theorem bellAt_all (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {need : Bell → Option NeedOrd} {PureB : Bell → Prop}
    (hpu : PureU (gul := gul) code PureB) (htab : TreeTab S code need PureB) (n : Nat) : BellAt (gul := gul) code need n :=
  bellAt_of_det (gul := gul) hc hfol htab (det_all hc hfol hpu htab n)

/-! ## 5. (NEED-DET) and its converse -/

theorem agO_symm : ∀ (n : NeedOrd) (x y : Noun), agO n x y → agO n y x
  | NeedOrd.none, _, _, _ => trivial
  | NeedOrd.this, _, _, h => Eq.symm h
  | NeedOrd.both _ _, _, _, h => Eq.symm h
  | NeedOrd.pair p q, _, _, h => by
    rcases h with h | ⟨a, b, c, d, rfl, rfl, k1, k2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨c, d, a, b, rfl, rfl, agO_symm p a c k1, agO_symm q b d k2⟩
  | NeedOrd.lax p q, _, _, h => by
    rcases h with h | ⟨a, b, c, d, rfl, rfl, k1, k2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨c, d, a, b, rfl, rfl, agO_symm p a c k1, agO_symm q b d k2⟩

/-- **(NEED-DET)** from the table of trees. -/
theorem needDet_of_trees (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {need : Bell → Option NeedOrd}
    {PureB : Bell → Prop} (hpu : PureU (gul := gul) code PureB) (htab : TreeTab S code need PureB) : NeedDet (gul := gul) code need := by
  intro b nm nd x y t m r hnm hnd hx hreb hr
  exact bellAt_all hc hfol hpu htab m b nm nd hnm hnd x y t t r hx (Reb.fits hx hreb)
    (agO_of_sameOn nd x y (Reb.sameOn hreb)) rfl hr

/-- **The converse half** (the statement of `NeedDetT`, `lemmas/Bwd/BwdDef.lean`), with the same fuel: where
the reference returns on the rebuilt subject it returns on the subject. -/
theorem needDetT_of_trees (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {need : Bell → Option NeedOrd}
    {PureB : Bell → Prop} (hpu : PureU (gul := gul) code PureB) (htab : TreeTab S code need PureB) :
    ∀ b nm nd x y t m, code b = some nm → need b = some nd → SkaModel.Fits b.less x → Reb nd b.less x y →
      (nommF libT gul code m t y nm).isSome = true → ∃ m', (nommF libT gul code m' t x nm).isSome = true := by
  intro b nm nd x y t m hnm hnd hx hreb hr
  cases hy : nommF libT gul code m t y nm with
  | none => rw [hy] at hr; cases hr
  | some r =>
    obtain ⟨r', e, -⟩ := bellAt_all hc hfol hpu htab m b nm nd hnm hnd y x t t r (Reb.fits hx hreb) hx
      (agO_symm nd x y (agO_of_sameOn nd x y (Reb.sameOn hreb))) rfl hy
    exact ⟨m, by rw [e]; rfl⟩

#print axioms det_all
#print axioms bellAt_all
#print axioms needDet_of_trees
#print axioms needDetT_of_trees

end Drv
end Formalization.SkaModel.RunSpec
