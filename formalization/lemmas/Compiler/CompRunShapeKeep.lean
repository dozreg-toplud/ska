import lemmas.Compiler.CompRunShapeAllM

/-!
# What every `laze` of `+run-shape` keeps, at every nomm (track W5)

`runShape` (`Ska/RunShape.lean`) builds its `laze` from the goal's by a few arms (`+laze-split`,
`+laze-into`, `+laze-from`, `+laze-leap(s)`, `+laze-copy`, `+laze-branch`, `+laze-sect`, the three
`+laze-past`) and from the callee needs of the environment.  A property `P` of a sure need that
every arm keeps at the node it builds (`SureKeep env P`) is then kept by the whole run, at EVERY
nomm, every `sup`, goal and state (`runShape_all`): one induction over the nomm, with one lemma per
arm over any `P` (`lzAll_split`, `lzAll_into`, ...).  The two instances (`CompRunShapeNorm.lean`):
every sure need normal (`ordNormal`), and no look at axis `0`.

`LzAll P l`: every sure need of `l` (the root, the forks', the bonds', to any depth) meets `P`.
It is `LzNZ` of `CompRunShapeFrom.lean` at `P := no look at 0` (that tower is stated on classes of
nomms for the pill's link; the arms here ask no class).

`+laze-leaps` takes its parts from `+pass-both`; a part `(p, s)` has `s ≠ 0` at every nomm
(`passBoth_snd`, no `NoAx0`), which is all the arm needs (a part with `p = 0` crashes or moves
nothing).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

mutual
/-- **Every sure need of the `laze` meets `P`, and every fork pairs its labels by `R`** (track W7:
the parameter `R`; `NoLab` asks nothing of the labels, `LabRel` is the invariant of `+laze-copy`). -/
def LzAll (P : SureO CSet → Prop) (R : Nat → Nat → Prop) : Laze CSet → Prop
  | Laze.mk s f b => P s ∧ LzAllF P R f ∧ LzAllB P R b
def LzAllF (P : SureO CSet → Prop) (R : Nat → Nat → Prop) : List ((Nat × Laze CSet) × (Nat × Laze CSet)) → Prop
  | [] => True
  | ((oy, y), (on, n)) :: r => R oy on ∧ LzAll P R y ∧ LzAll P R n ∧ LzAllF P R r
def LzAllB (P : SureO CSet → Prop) (R : Nat → Nat → Prop) : List (Nat × Laze CSet) → Prop
  | [] => True
  | (_, l) :: r => LzAll P R l ∧ LzAllB P R r
end

/-- No condition on the fork labels (the `R` of `runShape_all`). -/
abbrev NoLab : Nat → Nat → Prop := fun _ _ => True

section
variable {P : SureO CSet → Prop} {R : Nat → Nat → Prop}

theorem lzAllF_iff : ∀ l : List ((Nat × Laze CSet) × (Nat × Laze CSet)),
    LzAllF P R l ↔ ∀ e ∈ l, R e.1.1 e.2.1 ∧ LzAll P R e.1.2 ∧ LzAll P R e.2.2
  | [] => by simp [LzAllF]
  | ((oy, y), (on, n)) :: r => by simp [LzAllF, lzAllF_iff r, and_assoc]

theorem lzAllB_iff : ∀ l : List (Nat × Laze CSet), LzAllB P R l ↔ ∀ e ∈ l, LzAll P R e.2
  | [] => by simp [LzAllB]
  | (o, x) :: r => by simp [LzAllB, lzAllB_iff r]

/-- The labels `+laze-branch` takes from `id-gen` from `m` to `n`: a yes-label `a` pairs with `a + 2`. -/
def FreshRel (m n : Nat) (a b : Nat) : Prop := m ≤ a ∧ a < n ∧ b = a + 2

theorem freshRel_mono {m n m' n' a b : Nat} (hm : m ≤ m') (hn : n' ≤ n) (h : FreshRel m' n' a b) :
    FreshRel m n a b := ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

mutual
/-- **`LzAll` is monotone in the label relation.** -/
theorem lzAll_mono {R' : Nat → Nat → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ l : Laze CSet, LzAll P R l → LzAll P R' l
  | Laze.mk _ f b, ⟨hs, hf, hb⟩ => ⟨hs, lzAllF_mono hR f hf, lzAllB_mono hR b hb⟩
theorem lzAllF_mono {R' : Nat → Nat → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ l : List ((Nat × Laze CSet) × (Nat × Laze CSet)), LzAllF P R l → LzAllF P R' l
  | [], _ => trivial
  | ((_, y), (_, n)) :: r, ⟨ho, hy, hn, hr⟩ =>
    ⟨hR _ _ ho, lzAll_mono hR y hy, lzAll_mono hR n hn, lzAllF_mono hR r hr⟩
theorem lzAllB_mono {R' : Nat → Nat → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ l : List (Nat × Laze CSet), LzAllB P R l → LzAllB P R' l
  | [], _ => trivial
  | (_, x) :: r, ⟨hx, hr⟩ => ⟨lzAll_mono hR x hx, lzAllB_mono hR r hr⟩
end

/-- Forget the labels. -/
theorem lzAll_noLab {l : Laze CSet} (h : LzAll P R l) : LzAll P NoLab l := lzAll_mono (fun _ _ _ => trivial) l h

theorem lzAll_leaf {s : SureO CSet} (h : P s) : LzAll P R (Laze.mk s [] []) := ⟨h, trivial, trivial⟩

/-- `[[~ ~] ~ [i l] ~]`: one bond. -/
theorem lzAll_bond (hbu : P SureO.bunt) (i : Nat) {l : Laze CSet} (h : LzAll P R l) :
    LzAll P R (Laze.mk SureO.bunt [] [(i, l)]) := ⟨hbu, trivial, h, trivial⟩

theorem lzAll_prune : ∀ l : Laze CSet, LzAll P R l → LzAll P R (lazePrune l)
  | Laze.mk s f b, ⟨hs, hf, hb⟩ => by
    rw [lazePrune]
    exact ⟨hs, (lzAllF_iff _).2 fun e he => (lzAllF_iff f).1 hf e (List.mem_filter.1 he).1,
      (lzAllB_iff _).2 fun e he => (lzAllB_iff b).1 hb e (List.mem_filter.1 he).1⟩

/-! ## The arms on the tree -/

section
variable (hsp : ∀ s lh lt, splitLokS s.lok = some (lh, lt) → P s →
    P ⟨(splitNed s.ned).1, lh⟩ ∧ P ⟨(splitNed s.ned).2, lt⟩)
include hsp

mutual
/-- **`+laze-split` keeps `LzAll P`** where its node does. -/
theorem lzAll_split : ∀ (l : Laze CSet), LzAll P R l → ∀ h t, lazeSplit l = some (h, t) → LzAll P R h ∧ LzAll P R t
  | Laze.mk s fk bd, ⟨hs, hfk, hbd⟩, h, t, e => by
    rw [lazeSplit, splitF_mapM, splitB_mapM] at e
    cases eL : splitLokS s.lok with
    | none => simp [eL] at e
    | some p =>
      obtain ⟨lh, lt⟩ := p
      obtain ⟨n1, n2⟩ := hsp s lh lt eL hs
      simp only [eL, Option.bind_some] at e
      split at e
      · simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨lzAll_leaf n1, lzAll_leaf n2⟩
      · cases e3 : fk.mapM lsF with
        | none => simp [e3] at e
        | some fs =>
          cases e4 : bd.mapM lsB with
          | none => simp [e3, e4] at e
          | some bs =>
            simp only [e3, e4, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨hf1, hf2⟩ := lzAll_splitF fk hfk fs e3
            obtain ⟨hb1, hb2⟩ := lzAll_splitB bd hbd bs e4
            exact ⟨lzAll_prune _ ⟨n1, hf1, hb1⟩, lzAll_prune _ ⟨n2, hf2, hb2⟩⟩

theorem lzAll_splitF : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R fk →
    ∀ fs, fk.mapM lsF = some fs → LzAllF P R (fs.map Prod.fst) ∧ LzAllF P R (fs.map Prod.snd)
  | [], _, fs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨trivial, trivial⟩
  | ((oy, y), (on, n)) :: rest, ⟨ho, hy, hn, hr⟩, fs, h => by
    simp only [List.mapM_cons] at h
    cases e1 : lazeSplit y with
    | none => simp [lsF, e1] at h
    | some yy =>
      obtain ⟨yh, yt⟩ := yy
      cases e2 : lazeSplit n with
      | none => simp [lsF, e1, e2] at h
      | some nn =>
        obtain ⟨nh, nt⟩ := nn
        cases e3 : rest.mapM lsF with
        | none => simp [lsF, e1, e2, e3] at h
        | some rs =>
          simp [lsF, e1, e2, e3] at h
          subst h
          obtain ⟨y1, y2⟩ := lzAll_split y hy yh yt e1
          obtain ⟨n1, n2⟩ := lzAll_split n hn nh nt e2
          obtain ⟨r1, r2⟩ := lzAll_splitF rest hr rs e3
          exact ⟨⟨ho, y1, n1, r1⟩, ⟨ho, y2, n2, r2⟩⟩

theorem lzAll_splitB : ∀ (bd : List (Nat × Laze CSet)), LzAllB P R bd →
    ∀ bs, bd.mapM lsB = some bs → LzAllB P R (bs.map Prod.fst) ∧ LzAllB P R (bs.map Prod.snd)
  | [], _, bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨trivial, trivial⟩
  | (ob, l) :: rest, ⟨hl, hr⟩, bs, h => by
    simp only [List.mapM_cons] at h
    cases e1 : lazeSplit l with
    | none => simp [lsB, e1] at h
    | some bb =>
      obtain ⟨lh, lt⟩ := bb
      cases e3 : rest.mapM lsB with
      | none => simp [lsB, e1, e3] at h
      | some rs =>
        simp [lsB, e1, e3] at h
        subst h
        obtain ⟨l1, l2⟩ := lzAll_split l hl lh lt e1
        obtain ⟨r1, r2⟩ := lzAll_splitB rest hr rs e3
        exact ⟨⟨l1, r1⟩, ⟨l2, r2⟩⟩
end
end

section
variable (axe : Nat) (hin : ∀ s ld lr nd nr, axe ≠ 0 → intoLokS axe s.lok = some (ld, lr) →
    intoNed axe s.ned = some (nd, nr) → P s → P ⟨nd, ld⟩ ∧ P ⟨nr, lr⟩)
include hin

mutual
/-- **`+laze-into` keeps `LzAll P`** where its node does. -/
theorem lzAll_into : ∀ (l : Laze CSet), LzAll P R l → ∀ d r, lazeInto axe l = some (d, r) → LzAll P R d ∧ LzAll P R r
  | Laze.mk s fk bd, ⟨hs, hfk, hbd⟩, d, r, e => by
    rw [lazeInto, intoF_mapM, intoB_mapM] at e
    by_cases ha : axe = 0
    · simp [ha] at e
    rw [if_neg ha] at e
    cases eL : intoLokS axe s.lok with
    | none => simp [eL] at e
    | some p =>
      obtain ⟨ld, lr⟩ := p
      cases eN : intoNed axe s.ned with
      | none => simp [eL, eN] at e
      | some q =>
        obtain ⟨nd, nr⟩ := q
        obtain ⟨n1, n2⟩ := hin s ld lr nd nr ha eL eN hs
        simp only [eL, eN, Option.bind_some] at e
        split at e
        · simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨lzAll_leaf n1, lzAll_leaf n2⟩
        · cases e3 : fk.mapM (liF axe) with
          | none => simp [e3] at e
          | some fs =>
            cases e4 : bd.mapM (liB axe) with
            | none => simp [e3, e4] at e
            | some bs =>
              simp only [e3, e4, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              obtain ⟨hf1, hf2⟩ := lzAll_intoF fk hfk fs e3
              obtain ⟨hb1, hb2⟩ := lzAll_intoB bd hbd bs e4
              exact ⟨lzAll_prune _ ⟨n1, hf1, hb1⟩, lzAll_prune _ ⟨n2, hf2, hb2⟩⟩

theorem lzAll_intoF : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R fk →
    ∀ fs, fk.mapM (liF axe) = some fs → LzAllF P R (fs.map Prod.fst) ∧ LzAllF P R (fs.map Prod.snd)
  | [], _, fs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨trivial, trivial⟩
  | ((oy, y), (on, n)) :: rest, ⟨ho, hy, hn, hr⟩, fs, h => by
    simp only [List.mapM_cons] at h
    cases e1 : lazeInto axe y with
    | none => simp [liF, e1] at h
    | some yy =>
      obtain ⟨yh, yt⟩ := yy
      cases e2 : lazeInto axe n with
      | none => simp [liF, e1, e2] at h
      | some nn =>
        obtain ⟨nh, nt⟩ := nn
        cases e3 : rest.mapM (liF axe) with
        | none => simp [liF, e1, e2, e3] at h
        | some rs =>
          simp [liF, e1, e2, e3] at h
          subst h
          obtain ⟨y1, y2⟩ := lzAll_into y hy yh yt e1
          obtain ⟨n1, n2⟩ := lzAll_into n hn nh nt e2
          obtain ⟨r1, r2⟩ := lzAll_intoF rest hr rs e3
          exact ⟨⟨ho, y1, n1, r1⟩, ⟨ho, y2, n2, r2⟩⟩

theorem lzAll_intoB : ∀ (bd : List (Nat × Laze CSet)), LzAllB P R bd →
    ∀ bs, bd.mapM (liB axe) = some bs → LzAllB P R (bs.map Prod.fst) ∧ LzAllB P R (bs.map Prod.snd)
  | [], _, bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨trivial, trivial⟩
  | (ob, l) :: rest, ⟨hl, hr⟩, bs, h => by
    simp only [List.mapM_cons] at h
    cases e1 : lazeInto axe l with
    | none => simp [liB, e1] at h
    | some bb =>
      obtain ⟨lh, lt⟩ := bb
      cases e3 : rest.mapM (liB axe) with
      | none => simp [liB, e1, e3] at h
      | some rs =>
        simp [liB, e1, e3] at h
        subst h
        obtain ⟨l1, l2⟩ := lzAll_into l hl lh lt e1
        obtain ⟨r1, r2⟩ := lzAll_intoB rest hr rs e3
        exact ⟨⟨l1, r1⟩, ⟨l2, r2⟩⟩
end
end

section
variable (axe : Nat) (hfr : ∀ s s', axe ≠ 0 → fromSureS axe s = some s' → P s → P s')
include hfr

mutual
/-- **`+laze-from` keeps `LzAll P`** where its node does. -/
theorem lzAll_from : ∀ (l : Laze CSet), LzAll P R l → ∀ l', lazeFrom axe l = some l' → LzAll P R l'
  | Laze.mk s fk bd, ⟨hs, hfk, hbd⟩, l', e => by
    rw [lazeFrom] at e
    by_cases ha : axe = 0
    · simp [ha] at e
    rw [if_neg ha] at e
    cases eS : fromSureS axe s with
    | none => simp [eS] at e
    | some sur =>
      have hsur := hfr s sur ha eS hs
      simp only [eS, Option.bind_some] at e
      split at e
      · simp only [Option.some.injEq] at e; subst e; exact lzAll_leaf hsur
      · cases e3 : fromF axe fk with
        | none => simp [e3] at e
        | some fs =>
          cases e4 : fromB axe bd with
          | none => simp [e3, e4] at e
          | some bs =>
            simp only [e3, e4, Option.bind_some, Option.map_some, Option.some.injEq] at e
            subst e
            exact ⟨hsur, lzAll_fromF fk hfk fs e3, lzAll_fromB bd hbd bs e4⟩

theorem lzAll_fromF : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R fk →
    ∀ fs, fromF axe fk = some fs → LzAllF P R fs
  | [], _, fs, e => by simp only [fromF, Option.some.injEq] at e; subst e; trivial
  | ((oy, y), (on, n)) :: rest, ⟨ho, hy, hn, hr⟩, fs, e => by
    simp only [fromF] at e
    cases e1 : lazeFrom axe y with
    | none => simp [e1] at e
    | some y' =>
      cases e2 : lazeFrom axe n with
      | none => simp [e1, e2] at e
      | some n' =>
        cases e3 : fromF axe rest with
        | none => simp [e1, e2, e3] at e
        | some rs =>
          simp only [e1, e2, e3, Option.bind_some, Option.map_some, Option.some.injEq] at e
          subst e
          exact ⟨ho, lzAll_from y hy y' e1, lzAll_from n hn n' e2, lzAll_fromF rest hr rs e3⟩

theorem lzAll_fromB : ∀ (bd : List (Nat × Laze CSet)), LzAllB P R bd →
    ∀ bs, fromB axe bd = some bs → LzAllB P R bs
  | [], _, bs, e => by simp only [fromB, Option.some.injEq] at e; subst e; trivial
  | (o, l) :: rest, ⟨hl, hr⟩, bs, e => by
    simp only [fromB] at e
    cases e1 : lazeFrom axe l with
    | none => simp [e1] at e
    | some l' =>
      cases e3 : fromB axe rest with
      | none => simp [e1, e3] at e
      | some rs =>
        simp only [e1, e3, Option.bind_some, Option.map_some, Option.some.injEq] at e
        subst e
        exact ⟨lzAll_from l hl l' e1, lzAll_fromB rest hr rs e3⟩
end
end

section
variable (hun : ∀ s s2, P s → P s2 → P ⟨uniOrd s.ned s2.ned, HoonSet.uni s.lok s2.lok⟩)
include hun

mutual
/-- **`+laze-copy` keeps `LzAll P`** where the union of two sure needs does. -/
theorem lzAll_copy : ∀ (f s r : Laze CSet), LzAll P R f → LzAll P R s → lazeCopy f s = some r → LzAll P R r
  | Laze.mk sf ff bf, Laze.mk ss fs bs, r, ⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩, e => by
    rw [lazeCopy_eq] at e
    obtain ⟨fk, eF, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bd, eB, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨hun sf ss h1 k1, ?_, ?_⟩
    · unfold lcFP at eF
      split at eF
      · cases eF; exact h2
      split at eF
      · cases eF; exact k2
      obtain ⟨m, eM, rfl⟩ := Option.map_eq_some_iff.1 eF
      have hm := (lzAllF_iff m).1 (lzAll_copyF ff h2 fs k2 m eM)
      have hk := (lzAllF_iff fs).1 k2
      refine (lzAllF_iff _).2 fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact hm x hx
      · exact hk x (List.mem_filter.1 hx).1
    · unfold lcBP at eB
      split at eB
      · cases eB; exact h3
      split at eB
      · cases eB; exact k3
      obtain ⟨m, eM, rfl⟩ := Option.map_eq_some_iff.1 eB
      have hm := (lzAllB_iff m).1 (lzAll_copyB bf h3 bs k3 m eM)
      have hk := (lzAllB_iff bs).1 k3
      refine (lzAllB_iff _).2 fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact hm x hx
      · exact hk x (List.mem_filter.1 hx).1

theorem lzAll_copyF : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R fk →
    ∀ (sec : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R sec → ∀ m, copyF fk sec = some m →
      LzAllF P R m
  | [], _, sec, _, m, e => by
    simp only [copyF, Option.some.injEq] at e; subst e; trivial
  | ((oy, y), (on, n)) :: rest, ⟨ho, hy, hn, hr⟩, sec, hs, m, e => by
    simp only [copyF] at e
    cases el : lastF sec oy with
    | none =>
      rw [el] at e
      obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨ho, hy, hn, lzAll_copyF rest hr sec hs r er⟩
    | some v =>
      obtain ⟨⟨oy', my⟩, ⟨mon, mn⟩⟩ := v
      rw [el] at e
      have hv := (lzAllF_iff sec).1 hs _ (lastF_mem el)
      simp only at e hv
      split at e
      · cases e
      obtain ⟨y', ey, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨n', en, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨ho, lzAll_copy y my y' hy hv.2.1 ey, lzAll_copy n mn n' hn hv.2.2 en, lzAll_copyF rest hr sec hs r er⟩

theorem lzAll_copyB : ∀ (bd : List (Nat × Laze CSet)), LzAllB P R bd →
    ∀ (sec : List (Nat × Laze CSet)), LzAllB P R sec → ∀ m, copyB bd sec = some m → LzAllB P R m
  | [], _, sec, _, m, e => by
    simp only [copyB, Option.some.injEq] at e; subst e; trivial
  | (o, l) :: rest, ⟨hl, hr⟩, sec, hs, m, e => by
    simp only [copyB] at e
    cases el : lastB sec o with
    | none =>
      rw [el] at e
      obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨hl, lzAll_copyB rest hr sec hs r er⟩
    | some v =>
      obtain ⟨o', mm⟩ := v
      rw [el] at e
      have hv := (lzAllB_iff sec).1 hs _ (lastB_mem el)
      simp only at e hv
      obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨lzAll_copy l mm c hl hv ec, lzAll_copyB rest hr sec hs r er⟩
end

/-- The end of most cases: `+laze-copy` of two `laze`s of `LzAll P`, lifted. -/
theorem lzAll_copyEnd {a b l : Laze CSet} {st st1 : RSt CSet} (ha : LzAll P R a) (hb : LzAll P R b)
    (h : (shLiftS (lazeCopy a b) : SM CSet (Laze CSet)) st = some (l, st1)) : LzAll P R l := by
  obtain ⟨c, ec, rc⟩ := shLiftS_some h
  simp only [Prod.mk.injEq] at rc
  rw [rc.1]; exact lzAll_copy hun a b c ha hb ec

/-- The fold of `+laze-copy` over the `by`s of `+laze-leaps`. -/
theorem lzAll_foldCopy : ∀ (bys : List (Laze CSet)) (l r : Laze CSet), LzAll P R l → (∀ b ∈ bys, LzAll P R b) →
    bys.foldlM (fun acc b => lazeCopy acc b) l = some r → LzAll P R r
  | [], l, r, hl, _, e => by simp at e; subst e; exact hl
  | b :: bs, l, r, hl, hb, e => by
    simp only [List.foldlM_cons] at e
    cases e1 : lazeCopy l b with
    | none => rw [e1] at e; cases e
    | some c =>
      rw [e1] at e
      exact lzAll_foldCopy bs c r (lzAll_copy hun l b c hl (hb b (by simp)) e1) (fun x hx => hb x (by simp [hx])) e
end

mutual
/-- **`+laze-branch` keeps `LzAll P`**: each half has the same sure needs. -/
theorem lzAll_branch : ∀ (laz : Laze CSet) (st : RSt CSet) (r : Laze CSet × Laze CSet) (st1 : RSt CSet),
    LzAll P R laz → lazeBranch laz st = some (r, st1) →
      st.idg ≤ st1.idg ∧ LzAll P (FreshRel st.idg st1.idg) r.1 ∧ LzAll P (FreshRel st.idg st1.idg) r.2
  | Laze.mk s f b, st, r, st1, ⟨hs, hf, hb⟩, e => by
    have e' : (do
        let fs ← branchF f
        let bs ← branchB b
        pure (Laze.mk s (fs.map Prod.fst) (bs.map Prod.fst), Laze.mk s (fs.map Prod.snd) (bs.map Prod.snd))
          : SM CSet (Laze CSet × Laze CSet)) st = some (r, st1) := by
      rw [← e]; simp only [lazeBranch]
    simp only [bind, StateT.bind, branchF_spin, branchB_spin] at e'
    cases eF : spinM lbrFE f st with
    | none => simp [eF] at e'
    | some p =>
      obtain ⟨fs, s1⟩ := p
      cases eB : spinM lbrBE b s1 with
      | none => simp [eF, eB] at e'
      | some q =>
        obtain ⟨bs, s2⟩ := q
        simp [eF, eB, pure, StateT.pure] at e'
        obtain ⟨rfl, rfl⟩ := e'
        obtain ⟨m1, hf1, hf2⟩ := lzAll_branchF f st fs s1 hf eF
        obtain ⟨m2, hb1, hb2⟩ := lzAll_branchB b s1 bs s2 hb eB
        exact ⟨Nat.le_trans m1 m2,
          ⟨hs, lzAllF_mono (fun a b h => freshRel_mono (Nat.le_refl _) m2 h) _ hf1,
            lzAllB_mono (fun a b h => freshRel_mono m1 (Nat.le_refl _) h) _ hb1⟩,
          ⟨hs, lzAllF_mono (fun a b h => freshRel_mono (Nat.le_refl _) m2 h) _ hf2,
            lzAllB_mono (fun a b h => freshRel_mono m1 (Nat.le_refl _) h) _ hb2⟩⟩

theorem lzAll_branchF : ∀ (f : List ((Nat × Laze CSet) × (Nat × Laze CSet))) (st : RSt CSet)
    (fs : List (((Nat × Laze CSet) × (Nat × Laze CSet)) × ((Nat × Laze CSet) × (Nat × Laze CSet))))
    (st1 : RSt CSet), LzAllF P R f → spinM lbrFE f st = some (fs, st1) →
      st.idg ≤ st1.idg ∧ LzAllF P (FreshRel st.idg st1.idg) (fs.map Prod.fst) ∧
        LzAllF P (FreshRel st.idg st1.idg) (fs.map Prod.snd)
  | [], st, fs, st1, _, e => by
    simp only [spinM, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1, ← e.2]; exact ⟨Nat.le_refl _, trivial, trivial⟩
  | ((oy, y), (on, n)) :: rest, st, fs, st1, ⟨ho, hy, hn, hr⟩, e => by
    simp only [spinM] at e
    cases e1 : lbrFE ((oy, y), (on, n)) st with
    | none => simp [e1] at e
    | some p =>
      obtain ⟨x, s1⟩ := p
      cases e2 : spinM lbrFE rest s1 with
      | none => simp [e1, e2] at e
      | some q =>
        obtain ⟨xs, s2⟩ := q
        simp [e1, e2] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨mr, hr1, hr2⟩ := lzAll_branchF rest s1 xs s2 hr e2
        unfold lbrFE at e1
        cases ey : lazeBranch y { idg := st.idg + 1 + 1 + 1 + 1, sofs := st.sofs } with
        | none => simp [ey] at e1
        | some ry =>
          obtain ⟨ly, sy⟩ := ry
          cases en : lazeBranch n sy with
          | none => simp [ey, en] at e1
          | some rn =>
            obtain ⟨ln, sn⟩ := rn
            simp [ey, en] at e1
            obtain ⟨rfl, rfl⟩ := e1
            obtain ⟨my, hy1, hy2⟩ := lzAll_branch y _ ly sy hy ey
            obtain ⟨mn, hn1, hn2⟩ := lzAll_branch n sy ln sn hn en
            simp only at my mn
            refine ⟨by omega,
              ⟨⟨by omega, by omega, rfl⟩, lzAll_mono (fun a b h => freshRel_mono (by dsimp only at *; omega) (by dsimp only at *; omega) h) _ hy1,
                lzAll_mono (fun a b h => freshRel_mono (by dsimp only at *; omega) (by dsimp only at *; omega) h) _ hn1,
                lzAllF_mono (fun a b h => freshRel_mono (by omega) (Nat.le_refl _) h) _ hr1⟩,
              ⟨⟨by omega, by omega, rfl⟩, lzAll_mono (fun a b h => freshRel_mono (by dsimp only at *; omega) (by dsimp only at *; omega) h) _ hy2,
                lzAll_mono (fun a b h => freshRel_mono (by dsimp only at *; omega) (by dsimp only at *; omega) h) _ hn2,
                lzAllF_mono (fun a b h => freshRel_mono (by omega) (Nat.le_refl _) h) _ hr2⟩⟩

theorem lzAll_branchB : ∀ (b : List (Nat × Laze CSet)) (st : RSt CSet)
    (bs : List ((Nat × Laze CSet) × (Nat × Laze CSet))) (st1 : RSt CSet), LzAllB P R b →
      spinM lbrBE b st = some (bs, st1) → st.idg ≤ st1.idg ∧
        LzAllB P (FreshRel st.idg st1.idg) (bs.map Prod.fst) ∧ LzAllB P (FreshRel st.idg st1.idg) (bs.map Prod.snd)
  | [], st, bs, st1, _, e => by
    simp only [spinM, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1, ← e.2]; exact ⟨Nat.le_refl _, trivial, trivial⟩
  | (o, l) :: rest, st, bs, st1, ⟨hl, hr⟩, e => by
    simp only [spinM] at e
    cases e1 : lbrBE (o, l) st with
    | none => simp [e1] at e
    | some p =>
      obtain ⟨x, s1⟩ := p
      cases e2 : spinM lbrBE rest s1 with
      | none => simp [e1, e2] at e
      | some q =>
        obtain ⟨xs, s2⟩ := q
        simp [e1, e2] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨mr, hr1, hr2⟩ := lzAll_branchB rest s1 xs s2 hr e2
        unfold lbrBE at e1
        cases el : lazeBranch l { idg := st.idg + 1 + 1, sofs := st.sofs } with
        | none => simp [el] at e1
        | some rl =>
          obtain ⟨ll, sl⟩ := rl
          simp [el] at e1
          obtain ⟨rfl, rfl⟩ := e1
          obtain ⟨ml, hl1, hl2⟩ := lzAll_branch l _ ll sl hl el
          simp only at ml
          exact ⟨by omega,
            ⟨lzAll_mono (fun a b h => freshRel_mono (by dsimp only at *; omega) (by dsimp only at *; omega) h) _ hl1,
              lzAllB_mono (fun a b h => freshRel_mono (by omega) (Nat.le_refl _) h) _ hr1⟩,
            ⟨lzAll_mono (fun a b h => freshRel_mono (by dsimp only at *; omega) (by dsimp only at *; omega) h) _ hl2,
              lzAllB_mono (fun a b h => freshRel_mono (by omega) (Nat.le_refl _) h) _ hr2⟩⟩
end

section
variable (hbu : P SureO.bunt)
include hbu

theorem lzAll_sect (l0 l1 : Laze CSet) (st : RSt CSet) (r : Laze CSet) (st1 : RSt CSet) (h0 : LzAll P R l0)
    (h1 : LzAll P R l1) (hR : R st.idg (st.idg + 1)) (e : lazeSect l0 l1 st = some (r, st1)) : LzAll P R r := by
  simp [lazeSect, idS, bind, StateT.bind, pure, StateT.pure] at e
  obtain ⟨h, -⟩ := e
  subst h
  exact ⟨hbu, ⟨hR, h0, h1, trivial⟩, trivial⟩

theorem lzAll_pastFork (env : ShapeEnv) (laz : Laze CSet) (nom : Nomm) (r : Laze CSet) (hl : LzAll P R laz)
    (e : lazePastFork env laz nom = some r) : LzAll P R r := by
  unfold lazePastFork at e
  obtain ⟨s, f, bd⟩ := laz
  obtain ⟨hs, hf, hb⟩ := hl
  cases eh : hinted env.pure nom with
  | none => simp [eh] at e
  | some b =>
    cases b
    · simp [eh] at e; subst e; exact ⟨hs, hf, hb⟩
    · simp [eh, Laze.sure, Laze.fork, Laze.bond] at e; subst e
      refine ⟨hs, (lzAllF_iff _).2 fun x hx => ?_, hb⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := (lzAllF_iff f).1 hf y hy
      exact ⟨this.1, lzAll_bond hbu _ this.2.1, lzAll_bond hbu _ this.2.2⟩

theorem lzAll_past (env : ShapeEnv) (laz : Laze CSet) (nom : Nomm) (st : RSt CSet) (r : Laze CSet)
    (st1 : RSt CSet) (hl : LzAll P R laz) (e : lazePast env laz nom st = some (r, st1)) : LzAll P R r := by
  unfold lazePast at e
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]; exact hl
  · simp only [bind, StateT.bind, shLiftS] at e
    cases e1 : hinted env.pure nom with
    | none => rw [e1] at e; cases e
    | some b =>
      rw [e1] at e
      cases b
      · simp only [Option.map_some, Option.bind_some, Bool.not_false, if_true, pure, StateT.pure,
          Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; exact hl
      · obtain ⟨s, f, bd⟩ := laz
        obtain ⟨hs, hf, hb⟩ := hl
        simp [Option.map_some, Option.bind_some, Bool.not_true, idS, pure, StateT.pure, StateT.bind,
          Laze.sure, Laze.fork, Laze.bond] at e
        rw [← e.1]
        exact ⟨hbu, trivial, ⟨hs, hf, trivial⟩, hb⟩

theorem lzAll_pastIf (env : ShapeEnv) (laz : Laze CSet) (nom : Nomm) (st : RSt CSet) (r : Laze CSet)
    (st1 : RSt CSet) (hl : LzAll P R laz) (e : lazePastIf env laz nom st = some (r, st1)) : LzAll P R r := by
  unfold lazePastIf at e
  obtain ⟨s, f, bd⟩ := laz
  obtain ⟨hs, hf, hb⟩ := hl
  cases hsm : HoonSet.small s.lok <;> simp only [Laze.sure, hsm, if_false, if_true] at e
  · simp [bind, StateT.bind, pure, StateT.pure, idS, Laze.fork, Laze.bond] at e
    rw [← e.1]
    exact ⟨hbu, hf, ⟨hs, trivial, trivial⟩, hb⟩
  · cases e1 : soundS env nom s.ned with
    | none => simp [bind, StateT.bind, shLiftS, e1] at e
    | some k =>
      cases k
      · simp [bind, StateT.bind, shLiftS, e1, pure, StateT.pure, idS, Laze.fork, Laze.bond] at e
        rw [← e.1]
        exact ⟨hbu, hf, ⟨hs, trivial, trivial⟩, hb⟩
      · simp [bind, StateT.bind, shLiftS, e1, pure, StateT.pure] at e
        rw [← e.1]
        exact ⟨hs, hf, hb⟩
end

/-! ## `+laze-leap`, `+laze-leaps` -/

section
variable (hbu : P SureO.bunt)
  (hlp : ∀ p s sur don rec lb lr nf, s ≠ 0 → needOrdCut p sur.ned = some (some (don, rec)) →
    leapLok p s sur.lok = some (lb, lr) → needOrdFrom s don = some nf → P sur → P ⟨nf, lb⟩ ∧ P ⟨rec, lr⟩)
include hbu hlp

section
variable {p s : Nat} (hs : s ≠ 0)
include hs

mutual
/-- **`+laze-leap` keeps `LzAll P`** where its node does. -/
theorem lzAll_leap : ∀ (laz b r : Laze CSet), LzAll P R laz → lazeLeap p s laz = some (b, r) → LzAll P R b ∧ LzAll P R r
  | Laze.mk sur fk bd, b, r, ⟨hs0, hfk, hbd⟩, h => by
    rw [lazeLeap_eq] at h
    cases e1 : needOrdCut p sur.ned with
    | none => simp [e1] at h
    | some cut =>
      cases e2 : llpSurM p s sur cut with
      | none => simp [e1, e2] at h
      | some ss =>
        obtain ⟨sb, sr⟩ := ss
        have hss : P sb ∧ P sr := by
          cases cut with
          | none =>
            simp only [llpSurM, Option.some.injEq, Prod.mk.injEq] at e2
            obtain ⟨rfl, rfl⟩ := e2
            exact ⟨hbu, hs0⟩
          | some dr =>
            obtain ⟨don, rec⟩ := dr
            simp only [llpSurM] at e2
            cases e3 : leapLok p s sur.lok with
            | none => simp [e3] at e2
            | some lbr =>
              obtain ⟨lb, lr⟩ := lbr
              cases e4 : needOrdFrom s don with
              | none => simp [e3, e4] at e2
              | some nf =>
                simp only [e3, e4, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
                obtain ⟨rfl, rfl⟩ := e2
                exact hlp p s sur don rec lb lr nf hs e1 e3 e4 hs0
        cases e3 : fk.mapM (llpFE p s) with
        | none => simp [e1, e2, e3] at h
        | some fs =>
          cases e4 : bd.mapM (llpBE p s) with
          | none => simp [e1, e2, e3, e4] at h
          | some bs =>
            simp only [e1, e2, e3, e4, Option.bind_some, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hf1, hf2⟩ := lzAll_leapF fk hfk fs e3
            obtain ⟨hb1, hb2⟩ := lzAll_leapB bd hbd bs e4
            exact ⟨lzAll_prune _ ⟨hss.1, hf1, hb1⟩, lzAll_prune _ ⟨hss.2, hf2, hb2⟩⟩

theorem lzAll_leapF : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF P R fk →
    ∀ fs, fk.mapM (llpFE p s) = some fs → LzAllF P R (fs.map Prod.fst) ∧ LzAllF P R (fs.map Prod.snd)
  | [], _, fs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨trivial, trivial⟩
  | ((oy, y), (on, n)) :: rest, ⟨ho, hy, hn, hr⟩, fs, h => by
    simp only [List.mapM_cons] at h
    cases e1 : lazeLeap p s y with
    | none => simp [llpFE, e1] at h
    | some yy =>
      obtain ⟨yb, yr⟩ := yy
      cases e2 : lazeLeap p s n with
      | none => simp [llpFE, e1, e2] at h
      | some nn =>
        obtain ⟨nb, nr⟩ := nn
        cases e3 : rest.mapM (llpFE p s) with
        | none => simp [llpFE, e1, e2, e3] at h
        | some rs =>
          simp [llpFE, e1, e2, e3] at h
          subst h
          obtain ⟨y1, y2⟩ := lzAll_leap y yb yr hy e1
          obtain ⟨n1, n2⟩ := lzAll_leap n nb nr hn e2
          obtain ⟨r1, r2⟩ := lzAll_leapF rest hr rs e3
          exact ⟨⟨ho, y1, n1, r1⟩, ⟨ho, y2, n2, r2⟩⟩

theorem lzAll_leapB : ∀ (bd : List (Nat × Laze CSet)), LzAllB P R bd →
    ∀ bs, bd.mapM (llpBE p s) = some bs → LzAllB P R (bs.map Prod.fst) ∧ LzAllB P R (bs.map Prod.snd)
  | [], _, bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨trivial, trivial⟩
  | (ob, l) :: rest, ⟨hl', hr⟩, bs, h => by
    simp only [List.mapM_cons] at h
    cases e1 : lazeLeap p s l with
    | none => simp [llpBE, e1] at h
    | some bb =>
      obtain ⟨lb, lr⟩ := bb
      cases e3 : rest.mapM (llpBE p s) with
      | none => simp [llpBE, e1, e3] at h
      | some rs =>
        simp [llpBE, e1, e3] at h
        subst h
        obtain ⟨l1, l2⟩ := lzAll_leap l lb lr hl' e1
        obtain ⟨r1, r2⟩ := lzAll_leapB rest hr rs e3
        exact ⟨⟨l1, r1⟩, ⟨l2, r2⟩⟩
end
end

/-- The loop of `+laze-leaps` keeps `LzAll P`, of `rest` and of every `by`. -/
theorem lzAll_leapsLoop (sur : SureO CSet) (hsur : P sur) :
    ∀ (pas : List (Nat × Nat)) (lab : Laze CSet) (bys : List (Laze CSet)) (res : Laze CSet × List (Laze CSet)),
    (∀ e ∈ pas, e.2 ≠ 0) → LzAll P R lab → (∀ b ∈ bys, LzAll P R b) → leapsLoop sur pas lab bys = some (some res) →
    LzAll P R res.1 ∧ ∀ b ∈ res.2, LzAll P R b
  | [], lab, bys, res, _, hl, hb, h => by
    obtain ⟨ls, lf, lb⟩ := lab
    simp only [leapsLoop] at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨⟨hsur, hl.2.1, hl.2.2⟩, hb⟩
  | (p, s) :: rest, lab, bys, res, hpos, hl, hb, h => by
    have hs : s ≠ 0 := hpos (p, s) List.mem_cons_self
    have hrest : ∀ e ∈ rest, e.2 ≠ 0 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [leapsLoop] at h
    cases e : lazeLeap p s lab with
    | none => simp [e] at h
    | some br =>
      obtain ⟨b, r⟩ := br
      obtain ⟨h1, h2⟩ := lzAll_leap hbu hlp hs lab b r hl e
      simp only [e, Option.bind_some] at h
      split at h
      · exact lzAll_leapsLoop sur hsur rest lab bys res hrest hl hb h
      · refine lzAll_leapsLoop sur hsur rest r (b :: bys) res hrest h2 ?_ h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h1
        · exact hb y hy
end

/-! ## The parts of `+pass-both`: the second axis is never `0` (no class) -/

theorem turnO_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, turnO f l = some r →
    ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by simp only [turnO, Option.some.injEq] at h; subst h; simp at hy
  | x :: xs, r, h, y, hy => by
    simp only [turnO] at h
    cases e1 : f x with
    | none => simp [e1] at h
    | some z =>
      cases e2 : turnO f xs with
      | none => simp [e1, e2] at h
      | some zs =>
        simp only [e1, e2, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, e1⟩
        · obtain ⟨w, hw, ew⟩ := turnO_mem e2 y hy
          exact ⟨w, List.mem_cons_of_mem _ hw, ew⟩

theorem murnO_mem {α β : Type} {f : α → Option (Option β)} : ∀ {l : List α} {r : List β}, murnO f l = some r →
    ∀ y ∈ r, ∃ x ∈ l, f x = some (some y)
  | [], r, h, y, hy => by simp only [murnO, Option.some.injEq] at h; subst h; simp at hy
  | x :: xs, r, h, y, hy => by
    simp only [murnO] at h
    cases e1 : f x with
    | none => simp [e1] at h
    | some z =>
      cases e2 : murnO f xs with
      | none => simp [e1, e2] at h
      | some zs =>
        simp only [e1, e2, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        cases z with
        | none =>
          obtain ⟨w, hw, ew⟩ := murnO_mem e2 y hy
          exact ⟨w, List.mem_cons_of_mem _ hw, ew⟩
        | some b =>
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨x, List.mem_cons_self, e1⟩
          · obtain ⟨w, hw, ew⟩ := murnO_mem e2 y hy
            exact ⟨w, List.mem_cons_of_mem _ hw, ew⟩

/-- The second axes of a list of parts are not `0`. -/
def SndL (l : List (Nat × Nat)) : Prop := ∀ e ∈ l, e.2 ≠ 0

theorem passThen_snd {a b r : List (Nat × Nat)} (ha : SndL a) (h : passThen a b = some r) (hb : SndL b) :
    SndL r := by
  unfold passThen at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; intro e he; simp at he
  · obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 h
    intro e he
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
    obtain ⟨x, hx, ex⟩ := turnO_mem hrs l hl
    obtain ⟨y, hy, ey⟩ := murnO_mem ex e hel
    rcases e1 : gep y.1 x.2 with _ | _ | d
    · simp [e1] at ey
    · simp only [e1, Option.bind_some] at ey
      rcases e2 : gep x.2 y.1 with _ | _ | d'
      · simp [e2] at ey
      · simp [e2] at ey
      · simp only [e2, Option.map_some, Option.some.injEq] at ey
        subst ey; exact ha y hy
    · simp only [e1, Option.bind_some, Option.some.injEq] at ey
      subst ey; exact pegF_ne (ha y hy) (lq_gep_ss e1)

theorem editLoop_snd : ∀ (d p s : Nat), s ≠ 0 → SndL (editLoop p s d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p s hs
    rw [editLoop.eq_def]
    split
    · intro e he; simp at he
    · rename_i h
      intro e he
      simp only [List.mem_cons] at he
      have hk : cap d = 2 ∨ cap d = 3 := by rw [← capF_eq_cap]; exact capF_cases d (by omega)
      rcases he with rfl | he
      · exact pegF_ne hs (by split <;> omega)
      · exact ih (mas d) (mas_lt d (by omega)) _ _ (pegF_ne hs (by omega)) e he

theorem passEdit_snd {axe : Nat} {don rec r : List (Nat × Nat)} (hd : SndL don) (hr : SndL rec)
    (h : passEdit axe don rec = some r) : SndL r := by
  unfold passEdit at h
  obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 h
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact hd x hx
  · obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
    obtain ⟨x, hx, ex⟩ := turnO_mem hrs l hl
    rcases e1 : gep axe x.1 with _ | _ | d
    · simp [e1] at ex
    · simp only [e1, Option.bind_some] at ex
      rcases e2 : gep x.1 axe with _ | _ | d'
      · simp [e2] at ex
      · simp only [e2, Option.map_some, Option.some.injEq] at ex
        subst ex; simp only [List.mem_singleton] at hel; rw [hel]; exact hr x hx
      · simp only [e2, Option.map_some, Option.some.injEq] at ex
        subst ex; exact editLoop_snd d' x.1 x.2 (hr x hx) e hel
    · simp only [e1, Option.bind_some, Option.some.injEq] at ex
      subst ex; simp at hel

theorem passBothW_snd {bq br : Bool} {pq pr : Option (List (Nat × Nat))} {r : List (Nat × Nat)}
    (hq : ∀ a, pq = some a → SndL a) (hr : ∀ b, pr = some b → SndL b) (h : passBothW bq br pq pr = some r) :
    SndL r := by
  unfold passBothW at h
  split at h
  · exact hr r h
  split at h
  · exact hq r h
  cases eq : pq with
  | none => simp [eq] at h
  | some a =>
    rw [eq, Option.bind_some] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; intro e he; simp at he
    cases er : pr with
    | none => simp [er] at h
    | some b =>
      rw [er, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; intro e he; simp at he
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 h
      intro e he
      obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
      obtain ⟨x, hx, ex⟩ := turnO_mem hrs l hl
      obtain ⟨y, hy, ey⟩ := murnO_mem ex e hel
      unfold passBothOne at ey
      rcases e1 : gep x.1 y.1 with _ | _ | d
      · simp [e1] at ey
      · simp only [e1, Option.bind_some] at ey
        rcases e2 : gep y.1 x.1 with _ | _ | d'
        · simp [e2] at ey
        · simp [e2] at ey
        · simp only [e2, Option.map_some, Option.some.injEq] at ey
          split at ey
          · simp only [Option.some.injEq] at ey; subst ey; exact hq a eq x hx
          · cases ey
      · simp only [e1, Option.bind_some, Option.some.injEq] at ey
        split at ey
        · simp only [Option.some.injEq] at ey; subst ey; exact hr b er y hy
        · cases ey

/-- **The parts of `+pass` have a second axis that is not `0`**, at every nomm. -/
theorem passN_snd : ∀ (n : Nomm) (l : List (Nat × Nat)), passN n = some l → SndL l
  | Nomm.cons a b, l, h => by
    simp only [passN] at h
    cases ea : passN a with
    | none => simp [ea] at h
    | some x =>
      cases eb : passN b with
      | none => simp [ea, eb] at h
      | some y =>
        simp only [ea, eb, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; exact passN_snd a x ea z hz
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; exact passN_snd b y eb z hz
  | Nomm.n0 a, l, h => by
    simp only [passN] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; intro e he; simp at he
    · rename_i ha
      simp only [Option.some.injEq] at h; subst h; intro e he
      simp only [List.mem_singleton] at he; subst he; exact ha
  | Nomm.n6 _ q r, l, h => by
    simp only [passN] at h
    exact passBothW_snd (fun a ha => passN_snd q a ha) (fun b hb => passN_snd r b hb) h
  | Nomm.n7 p q, l, h => by
    simp only [passN] at h
    cases ep : passN p with
    | none => simp [ep] at h
    | some a =>
      cases eq : passN q with
      | none => simp [ep, eq] at h
      | some b =>
        simp only [ep, eq, Option.bind_some] at h
        exact passThen_snd (passN_snd p a ep) h (passN_snd q b eq)
  | Nomm.n10 ax v q, l, h => by
    simp only [passN] at h
    cases ev : passN v with
    | none => simp [ev] at h
    | some d =>
      cases eq : passN q with
      | none => simp [ev, eq] at h
      | some r =>
        simp only [ev, eq, Option.bind_some] at h
        exact passEdit_snd (passN_snd v d ev) (passN_snd q r eq) h
  | Nomm.n11s _ q _, l, h => by simp only [passN] at h; exact passN_snd q l h
  | Nomm.n11d _ _ q _, l, h => by simp only [passN] at h; exact passN_snd q l h
  | Nomm.n1 _, l, h | Nomm.n2 _ _ _, l, h | Nomm.n3 _, l, h | Nomm.n4 _, l, h | Nomm.n5 _ _, l, h
  | Nomm.n12 _ _, l, h | Nomm.mean _ _ _ _ _, l, h => by
    simp only [passN, Option.some.injEq] at h; subst h; intro e he; simp at he

theorem passBoth_snd {q r : Nomm} {pas : List (Nat × Nat)} (h : passBoth q r = some pas) : SndL pas :=
  passBothW_snd (fun a ha => passN_snd q a ha) (fun b hb => passN_snd r b hb) h

theorem lzAll_leaps (hbu : P SureO.bunt)
    (hlp : ∀ p s sur don rec lb lr nf, s ≠ 0 → needOrdCut p sur.ned = some (some (don, rec)) →
      leapLok p s sur.lok = some (lb, lr) → needOrdFrom s don = some nf → P sur → P ⟨nf, lb⟩ ∧ P ⟨rec, lr⟩)
    {laz : Laze CSet} {q r : Nomm} {res : Laze CSet × List (Laze CSet)} (hl : LzAll P R laz)
    (h : lazeLeaps laz q r = some (some res)) : LzAll P R res.1 ∧ ∀ b ∈ res.2, LzAll P R b := by
  obtain ⟨sur, fk, bd⟩ := laz
  simp only [lazeLeaps, Laze.fork, Laze.bond, Laze.sure] at h
  cases hc : (fk.isEmpty && bd.isEmpty)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases ep : passBoth q r with
    | none => simp [ep] at h
    | some pas =>
      rw [ep, Option.bind_some] at h
      exact lzAll_leapsLoop hbu hlp sur hl.1 pas (Laze.mk SureO.bunt fk bd) [] res (passBoth_snd ep)
        ⟨hbu, hl.2.1, hl.2.2⟩ (fun _ hb => absurd hb List.not_mem_nil) h
  · simp only [hc, ↓reduceIte] at h; cases h

/-! ## The run -/

/-- The goal's `laze` (if any) has `LzAll P`. -/
def GoalA (P : SureO CSet → Prop) : GoalS CSet → Prop
  | GoalS.next l => LzAll P NoLab l
  | _ => True

/-- **What a property of sure needs asks to be kept by `+run-shape`**: the sure needs the run makes
from nothing (`*sure-ordered`, `[%this ~]`, a callee's need from the environment) have it, and each
arm keeps it at the node it builds (`+uni-need-ord` with the union of the looks, the halves of
`+laze-split`, `+laze-into`, the need of `+laze-from`, the two parts of `+laze-leap` at a second
axis that is not `0`). -/
structure SureKeep (env : ShapeEnv) (P : SureO CSet → Prop) : Prop where
  bunt : P SureO.bunt
  this : P ⟨NeedOrd.this, HoonSet.empty⟩
  need : ∀ b n, env.need b = some n → P ⟨n, HoonSet.empty⟩
  uni : ∀ s s2, P s → P s2 → P ⟨uniOrd s.ned s2.ned, HoonSet.uni s.lok s2.lok⟩
  split : ∀ s lh lt, splitLokS s.lok = some (lh, lt) → P s →
    P ⟨(splitNed s.ned).1, lh⟩ ∧ P ⟨(splitNed s.ned).2, lt⟩
  into : ∀ axe s ld lr nd nr, axe ≠ 0 → intoLokS axe s.lok = some (ld, lr) →
    intoNed axe s.ned = some (nd, nr) → P s → P ⟨nd, ld⟩ ∧ P ⟨nr, lr⟩
  frm : ∀ axe s s', axe ≠ 0 → fromSureS axe s = some s' → P s → P s'
  leap : ∀ p s sur don rec lb lr nf, s ≠ 0 → needOrdCut p sur.ned = some (some (don, rec)) →
    leapLok p s sur.lok = some (lb, lr) → needOrdFrom s don = some nf → P sur → P ⟨nf, lb⟩ ∧ P ⟨rec, lr⟩

/-- The runs a case makes keep `LzAll P`. -/
def RunKeeps (P : SureO CSet → Prop) (rp : GoalS CSet → SM CSet (Laze CSet)) : Prop :=
  ∀ g st l st1, GoalA P g → rp g st = some (l, st1) → LzAll P NoLab l

section
variable {env : ShapeEnv} (K : SureKeep env P)
include K

theorem lzAll_noneL : LzAll P NoLab (noneL : Laze CSet) := lzAll_leaf K.bunt
theorem lzAll_thisL : LzAll P NoLab (thisL : Laze CSet) := lzAll_leaf K.this

theorem lzAll_simple : ∀ g : GoalS CSet, GoalA P g → LzAll P NoLab (simpleS g)
  | GoalS.next l, h => h
  | GoalS.pick, _ => (lzAll_thisL K)
  | GoalS.done, _ => (lzAll_thisL K)

theorem lzAll_consNext (rp rq : GoalS CSet → SM CSet (Laze CSet)) (p q : Nomm)
    (hrp : RunKeeps P rp) (hrq : RunKeeps P rq) (laz : Laze CSet) (hl : LzAll P NoLab laz) (st : RSt CSet)
    (l : Laze CSet) (st1 : RSt CSet) (e : consNext env rp rq p q laz st = some (l, st1)) : LzAll P NoLab l := by
  unfold consNext at e
  cases e1 : lazeSplit laz with
  | none => simp [e1, shLiftS, bind, StateT.bind] at e
  | some ht =>
    obtain ⟨hed, tel⟩ := ht
    obtain ⟨hnz, tnz⟩ := lzAll_split K.split laz hl hed tel e1
    cases e2 : lazePast env hed q st with
    | none => simp [e1, e2, shLiftS, bind, StateT.bind] at e
    | some r2 =>
      obtain ⟨hed', s2⟩ := r2
      have h1 := lzAll_past K.bunt env hed q st hed' s2 hnz e2
      cases e3 : rq (GoalS.next tel) s2 with
      | none => simp [e1, e2, e3, shLiftS, bind, StateT.bind] at e
      | some r3 =>
        obtain ⟨l2, s3⟩ := r3
        have h2 := hrq (GoalS.next tel) s2 l2 s3 tnz e3
        cases e4 : lazePast env l2 p s3 with
        | none => simp [e1, e2, e3, e4, shLiftS, bind, StateT.bind] at e
        | some r4 =>
          obtain ⟨l2', s4⟩ := r4
          have h3 := lzAll_past K.bunt env l2 p s3 l2' s4 h2 e4
          cases e5 : rp (GoalS.next hed') s4 with
          | none => simp [e1, e2, e3, e4, e5, shLiftS, bind, StateT.bind] at e
          | some r5 =>
            obtain ⟨l1, s5⟩ := r5
            have h4 := hrp (GoalS.next hed') s4 l1 s5 h1 e5
            cases e6 : lazeCopy l1 l2' with
            | none => simp [e1, e2, e3, e4, e5, e6, shLiftS, bind, StateT.bind] at e
            | some c =>
              simp [e1, e2, e3, e4, e5, e6, shLiftS, bind, StateT.bind] at e
              rw [← e.1]; exact lzAll_copy K.uni l1 l2' c h4 h3 e6

/-- The end of `%6`: the branches, `+laze-sect`, `+laze-past-fork`, `+laze-big`, the test. -/
theorem lzAll_sixEnd (rp rq rr : GoalS CSet → SM CSet (Laze CSet)) (p : Nomm) (gp gq gr : GoalS CSet)
    (hrp : ∀ st l st1, rp gp st = some (l, st1) → LzAll P NoLab l)
    (hrq : ∀ st l st1, rq gq st = some (l, st1) → LzAll P NoLab l)
    (hrr : ∀ st l st1, rr gr st = some (l, st1) → LzAll P NoLab l) (st : RSt CSet) (l : Laze CSet) (st1 : RSt CSet)
    (e : (do
      let l1 ← rr gr
      let l0 ← rq gq
      let lazy ← lazeSect l0 l1
      let lazy ← shLiftS (lazePastFork env lazy p)
      let st ← get
      let lazy := if lazeBig (sofsHas st.sofs) lazy then thisL else lazy
      let lc ← rp gp
      shLiftS (lazeCopy lc lazy) : SM CSet (Laze CSet)) st = some (l, st1)) : LzAll P NoLab l := by
  obtain ⟨l1, s1, e1, k1⟩ := sm_bind_some e
  obtain ⟨l0, s2, e2, k2⟩ := sm_bind_some k1
  obtain ⟨lz, s3, e3, k3⟩ := sm_bind_some k2
  obtain ⟨lz', s4, e4, k4⟩ := sm_bind_some k3
  obtain ⟨st', s5, e5, k5⟩ := sm_bind_some k4
  obtain ⟨lc, s6, e6, k6⟩ := sm_bind_some k5
  have h3 := lzAll_sect K.bunt l0 l1 s2 lz s3 (hrq _ _ _ e2) (hrr _ _ _ e1) trivial e3
  obtain ⟨a, ea, ra⟩ := shLiftS_some e4
  simp only [Prod.mk.injEq] at ra
  have h4 : LzAll P NoLab lz' := by rw [ra.1]; exact lzAll_pastFork K.bunt env lz p a h3 ea
  have hbig : LzAll P NoLab (if lazeBig (sofsHas st'.sofs) lz' = true then thisL else lz') := by
    split
    · exact (lzAll_thisL K)
    · exact h4
  exact lzAll_copyEnd K.uni (hrp _ _ _ e6) hbig k6

theorem lzAll_sixShape (rp rq rr : GoalS CSet → SM CSet (Laze CSet)) (p q r : Nomm)
    (hrp : RunKeeps P rp) (hrq : RunKeeps P rq) (hrr : RunKeeps P rr) :
    ∀ (f : Nat) (laz : Laze CSet) (st : RSt CSet) (l : Laze CSet) (st1 : RSt CSet), LzAll P NoLab laz →
      sixShape env rp rq rr p q r f laz st = some (l, st1) → LzAll P NoLab l
  | 0, _, _, _, _, _, e => by simp [sixShape] at e
  | f + 1, laz, st, l, st1, hl, e => by
    simp only [sixShape] at e
    obtain ⟨lep, s1, e1, e⟩ := sm_bind_some e
    obtain ⟨a, ea, ra⟩ := shLiftS_some e1
    simp only [Prod.mk.injEq] at ra
    obtain ⟨ra1, ra2⟩ := ra
    simp only [ra1] at e
    clear e1
    cases a with
    | some rb =>
      obtain ⟨rest, bys⟩ := rb
      obtain ⟨hrest, hbys⟩ := lzAll_leaps K.bunt K.leap hl ea
      obtain ⟨l0, s2, e2, e⟩ := sm_bind_some e
      have h0 := lzAll_sixShape rp rq rr p q r hrp hrq hrr f rest _ l0 s2 hrest e2
      obtain ⟨c, ec, rc⟩ := shLiftS_some e
      simp only [Prod.mk.injEq] at rc
      have hlc : l = c := by first | exact rc.1.symm | exact rc.1
      rw [hlc]
      exact lzAll_foldCopy K.uni bys l0 c h0 hbys ec
    | none =>
      obtain ⟨sur, fk, bd⟩ := laz
      simp only [Laze.fork, Laze.bond, Laze.sure] at e
      cases hne : noneEq (Laze.mk SureO.bunt fk bd : Laze CSet) with
      | false =>
        simp only [hne, Bool.not_false, ↓reduceIte] at e
        obtain ⟨st', s2, e2, e⟩ := sm_bind_some e
        obtain ⟨kerf, s3, e3, e⟩ := sm_bind_some e
        cases kerf with
        | true =>
          simp only [↓reduceIte] at e
          exact lzAll_sixShape rp rq rr p q r hrp hrq hrr f thisL _ l st1 (lzAll_thisL K) e
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at e
          unfold sixFork at e
          obtain ⟨gs, s4, e4, e⟩ := sm_bind_some e
          have hnz := lzAll_branch (Laze.mk sur fk bd) s3 gs s4 hl e4
          obtain ⟨g0, g1⟩ := gs
          exact lzAll_sixEnd K rp rq rr p (GoalS.next thisL) (GoalS.next g0) (GoalS.next g1)
            (fun st l st1 e => hrp (GoalS.next thisL) st l st1 (lzAll_thisL K) e)
            (fun st l st1 e => hrq (GoalS.next g0) st l st1 (lzAll_noLab hnz.2.1) e)
            (fun st l st1 e => hrr (GoalS.next g1) st l st1 (lzAll_noLab hnz.2.2) e) s4 l st1 e
      | true =>
        simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
        have hl0 : LzAll P NoLab (Laze.mk sur [] [] : Laze CSet) := ⟨hl.1, trivial, trivial⟩
        unfold sixBranch at e
        exact lzAll_sixEnd K rp rq rr p GoalS.pick _ _ (fun st l st1 e => hrp GoalS.pick st l st1 trivial e)
          (fun st l st1 e => hrq (GoalS.next (Laze.mk sur [] [])) st l st1 hl0 e)
          (fun st l st1 e => hrr (GoalS.next (Laze.mk sur [] [])) st l st1 hl0 e) _ l st1 e

/-- The need `+run-shape` gives the argument of a direct call (`%2` with a callee). -/
theorem lzAll_nedM {b : Bell} {k : Option Noun} {st : RSt CSet} {ned : NeedOrd} {st1 : RSt CSet}
    (e : rsdNedM env b k st = some (ned, st1)) : LzAll P NoLab (nedL ned) := by
  unfold rsdNedM at e
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]; exact (lzAll_thisL K)
  · obtain ⟨a, ea, ra⟩ := shLiftS_some e
    simp only [Prod.mk.injEq] at ra
    rw [ra.1]; exact lzAll_leaf (K.need b a ea)

/-- The need `+run-shape` gives the argument of a `%mean`. -/
theorem lzAll_meanNed {b : Bell} {k : Option Noun} {st : RSt CSet} {ned : NeedOrd} {st1 : RSt CSet}
    (e : rsmNedM env b k st = some (ned, st1)) : LzAll P NoLab (nedL ned) := by
  unfold rsmNedM at e
  obtain ⟨kon, s1, e1, e⟩ := sm_bind_some e
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]; exact (lzAll_noneL K)
  · obtain ⟨a, ea, ra⟩ := shLiftS_some e
    simp only [Prod.mk.injEq] at ra
    rw [ra.1]; exact lzAll_leaf (K.need b a ea)

/-- **EVERY `laze` OF `+run-shape` KEEPS `P`**, at every nomm (no class), every `sup`, goal and
state, where the arms do (`SureKeep`). -/
theorem runShape_all : ∀ (n : Nomm) (sup : Option Nomm) (goal : GoalS CSet) (st : RSt CSet) (l : Laze CSet)
    (st1 : RSt CSet), GoalA P goal → runShape env sup n goal st = some (l, st1) → LzAll P NoLab l
  | Nomm.n0 a, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    by_cases h0 : a = 0
    · rw [if_pos h0] at e
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact (lzAll_noneL K)
    rw [if_neg h0] at e
    by_cases h1 : a = 1
    · rw [if_pos h1] at e
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact lzAll_simple K goal hg
    · rw [if_neg h1] at e
      obtain ⟨c, ec, rc⟩ := shLiftS_some e
      simp only [Prod.mk.injEq] at rc
      rw [rc.1]; exact lzAll_from a (K.frm a) _ (lzAll_simple K goal hg) c ec
  | Nomm.n1 k, sup, goal, st, l, st1, hg, e => by
    simp only [runShape, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]; exact (lzAll_noneL K)
  | Nomm.n3 p, sup, goal, st, l, st1, hg, e => by
    cases goal with
    | next l0 =>
      by_cases hn : noneEq l0 = true
      · simp only [runShape, hn, if_true] at e; exact runShape_all p sup _ st l st1 hg e
      · simp only [runShape, hn] at e
        exact runShape_all p sup (GoalS.next thisL) st l st1 (lzAll_thisL K) e
    | pick => simp only [runShape] at e; exact runShape_all p sup (GoalS.next thisL) st l st1 (lzAll_thisL K) e
    | done => simp only [runShape] at e; exact runShape_all p sup (GoalS.next thisL) st l st1 (lzAll_thisL K) e
  | Nomm.n4 p, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    exact runShape_all p sup (GoalS.next thisL) st l st1 (lzAll_thisL K) e
  | Nomm.n7 p q, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    obtain ⟨l1, s1, e1, e⟩ := sm_bind_some e
    exact runShape_all p sup (GoalS.next l1) s1 l st1 (runShape_all q (some p) goal st l1 s1 hg e1) e
  | Nomm.cons p q, sup, goal, st, l, st1, hg, e => by
    have hrp : RunKeeps P (runShape env sup p) := fun g st l st1 hg e => runShape_all p sup g st l st1 hg e
    have hrq : RunKeeps P (runShape env sup q) := fun g st l st1 hg e => runShape_all q sup g st l st1 hg e
    cases goal with
    | next laz => simp only [runShape] at e; exact lzAll_consNext K _ _ p q hrp hrq laz hg st l st1 e
    | done => simp only [runShape] at e; exact lzAll_consNext K _ _ p q hrp hrq thisL (lzAll_thisL K) st l st1 e
    | pick =>
      simp only [runShape] at e
      obtain ⟨l2, s1, e1, e⟩ := sm_bind_some e
      obtain ⟨l2', s2, e2, e⟩ := sm_bind_some e
      obtain ⟨l1, s3, e3, e⟩ := sm_bind_some e
      have h2 := hrq (GoalS.next noneL) _ _ _ (lzAll_noneL K) e1
      exact lzAll_copyEnd K.uni (hrp (GoalS.next noneL) _ _ _ (lzAll_noneL K) e3)
        (lzAll_past K.bunt env l2 p _ l2' s2 h2 e2) e
  | Nomm.n5 p q, sup, goal, st, l, st1, hg, e
  | Nomm.n12 p q, sup, goal, st, l, st1, hg, e
  | Nomm.n2 p q Option.none, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    obtain ⟨l2, s1, e1, e⟩ := sm_bind_some e
    obtain ⟨l2', s2, e2, e⟩ := sm_bind_some e
    obtain ⟨l1, s3, e3, e⟩ := sm_bind_some e
    have h2 := runShape_all q sup (GoalS.next thisL) _ _ _ (lzAll_thisL K) e1
    exact lzAll_copyEnd K.uni (runShape_all p sup (GoalS.next thisL) _ _ _ (lzAll_thisL K) e3)
      (lzAll_past K.bunt env l2 p _ l2' s2 h2 e2) e
  | Nomm.n2 p q (some (b, k)), sup, goal, st, l, st1, hg, e => by
    rw [runShape_n2d] at e
    obtain ⟨pu, s1, e1, e⟩ := sm_bind_some e
    obtain ⟨lf, s2, e2, e⟩ := sm_bind_some e
    obtain ⟨lf', s3, e3, e⟩ := sm_bind_some e
    obtain ⟨ls, s4, e4, e⟩ := sm_bind_some e
    have h2 : LzAll P NoLab lf := by
      unfold rsdFolM at e2
      cases hs : safeFolFol q with
      | true =>
        simp only [hs, if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e2
        rw [← e2.1]; exact (lzAll_noneL K)
      | false =>
        simp only [hs, Bool.false_eq_true, if_false] at e2
        exact runShape_all q sup (GoalS.next noneL) s1 lf s2 (lzAll_noneL K) e2
    have h3 := lzAll_past K.bunt env lf p s2 lf' s3 h2 e3
    have h4 : LzAll P NoLab ls := by
      unfold rsdSubM at e4
      split at e4
      · exact runShape_all p sup (GoalS.next noneL) s3 ls s4 (lzAll_noneL K) e4
      · unfold rsdNdM at e4
        obtain ⟨ned, t1, f1, e4⟩ := sm_bind_some e4
        have hn := lzAll_nedM K f1
        obtain ⟨soft, t2, f2, e4⟩ := sm_bind_some e4
        cases soft with
        | false => exact runShape_all p sup (GoalS.next (nedL ned)) t2 ls s4 hn e4
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, if_false] at e4
          obtain ⟨i, t3, f3, e4⟩ := sm_bind_some e4
          obtain ⟨u, t4, f4, e4⟩ := sm_bind_some e4
          exact runShape_all p sup (GoalS.next (Laze.mk SureO.bunt [] [(i, nedL ned)])) t4 ls s4
            (lzAll_bond K.bunt i hn) e4
    exact lzAll_copyEnd K.uni h4 h3 e
  | Nomm.n6 p q r, sup, goal, st, l, st1, hg, e => by
    have hrp : RunKeeps P (runShape env sup p) := fun g st l st1 hg e => runShape_all p sup g st l st1 hg e
    have hrq : RunKeeps P (runShape env sup q) := fun g st l st1 hg e => runShape_all q sup g st l st1 hg e
    have hrr : RunKeeps P (runShape env sup r) := fun g st l st1 hg e => runShape_all r sup g st l st1 hg e
    cases goal with
    | next laz =>
      simp only [runShape] at e
      exact lzAll_sixShape K _ _ _ p q r hrp hrq hrr sixFuel laz st l st1 hg e
    | done =>
      simp only [runShape] at e
      unfold sixBranch at e
      exact lzAll_sixEnd K _ _ _ p GoalS.pick GoalS.done GoalS.done (fun st l st1 e => hrp GoalS.pick st l st1 trivial e)
        (fun st l st1 e => hrq GoalS.done st l st1 trivial e) (fun st l st1 e => hrr GoalS.done st l st1 trivial e)
        st l st1 e
    | pick =>
      simp only [runShape] at e
      unfold sixBranch at e
      exact lzAll_sixEnd K _ _ _ p GoalS.pick GoalS.pick GoalS.pick (fun st l st1 e => hrp GoalS.pick st l st1 trivial e)
        (fun st l st1 e => hrq GoalS.pick st l st1 trivial e) (fun st l st1 e => hrr GoalS.pick st l st1 trivial e)
        st l st1 e
  | Nomm.n10 a v q, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    obtain ⟨⟨don, rec⟩, s1, e1, e⟩ := sm_bind_some e
    obtain ⟨c, ec, rc⟩ := shLiftS_some e1
    simp only [Prod.mk.injEq] at rc
    rw [← rc.1] at ec
    dsimp only at e
    obtain ⟨hd, hr⟩ := lzAll_into a (K.into a) _ (lzAll_simple K goal hg) don rec ec
    obtain ⟨rec', s2, e2, e⟩ := sm_bind_some e
    obtain ⟨lD, s3, e3, e⟩ := sm_bind_some e
    obtain ⟨lD', s4, e4, e⟩ := sm_bind_some e
    obtain ⟨lR, s5, e5, e⟩ := sm_bind_some e
    have h2 := lzAll_past K.bunt env rec v _ rec' s2 hr e2
    have h3 := runShape_all v sup (GoalS.next don) _ lD s3 hd e3
    have h4 := lzAll_past K.bunt env lD q _ lD' s4 h3 e4
    exact lzAll_copyEnd K.uni (runShape_all q sup (GoalS.next rec') _ lR s5 h2 e5) h4 e
  | Nomm.n11s tag q body, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    cases hs : hintStatic tag
    · simp only [hs, Bool.not_false, if_true] at e; exact runShape_all q sup goal st l st1 hg e
    · simp only [hs, Bool.not_true, Bool.false_eq_true, if_false] at e
      obtain ⟨gol, s1, e1, e⟩ := sm_bind_some e
      obtain ⟨lf, s2, e2, e⟩ := sm_bind_some e
      obtain ⟨i, s3, e3, e⟩ := sm_bind_some e
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]
      exact lzAll_bond K.bunt i (runShape_all q sup (GoalS.next gol) _ lf s2
        (lzAll_pastIf K.bunt env _ q st gol s1 (lzAll_simple K goal hg) e1) e2)
  | Nomm.n11d tag h q body, sup, goal, st, l, st1, hg, e => by
    simp only [runShape] at e
    cases hs : hintDynamic tag
    · simp only [hs, Bool.not_false, if_true] at e
      obtain ⟨lf, s1, e1, e⟩ := sm_bind_some e
      have hf := runShape_all q sup goal st lf s1 hg e1
      cases hsn : safeNomm h
      · simp only [hsn, Bool.false_eq_true, if_false] at e
        obtain ⟨lf', s2, e2, e⟩ := sm_bind_some e
        obtain ⟨lt, s3, e3, e⟩ := sm_bind_some e
        exact lzAll_copyEnd K.uni (runShape_all h sup (GoalS.next noneL) _ lt s3 (lzAll_noneL K) e3)
          (lzAll_past K.bunt env lf h _ lf' s2 hf e2) e
      · simp only [hsn, if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; exact hf
    · simp only [hs, Bool.not_true, Bool.false_eq_true, if_false] at e
      obtain ⟨gol, s1, e1, e⟩ := sm_bind_some e
      obtain ⟨lf, s2, e2, e⟩ := sm_bind_some e
      obtain ⟨i, s3, e3, e⟩ := sm_bind_some e
      obtain ⟨lt, s4, e4, e⟩ := sm_bind_some e
      have hf := runShape_all q sup (GoalS.next gol) _ lf s2
        (lzAll_pastIf K.bunt env _ q st gol s1 (lzAll_simple K goal hg) e1) e2
      exact lzAll_copyEnd K.uni (runShape_all h sup (GoalS.next thisL) _ lt s4 (lzAll_thisL K) e4)
        (lzAll_bond K.bunt i hf) e
  | Nomm.mean p b q body k, sup, goal, st, l, st1, hg, e => by
    rw [runShape_mean] at e
    obtain ⟨gol, s1, e1, e⟩ := sm_bind_some e
    obtain ⟨lf, s2, e2, e⟩ := sm_bind_some e
    obtain ⟨i, s3, e3, e⟩ := sm_bind_some e
    obtain ⟨ned, s4, e4, e⟩ := sm_bind_some e
    obtain ⟨la, s5, e5, e⟩ := sm_bind_some e
    obtain ⟨lt, s6, e6, e⟩ := sm_bind_some e
    have hf := runShape_all q sup (GoalS.next gol) _ _ _
      (lzAll_pastIf K.bunt env _ q st gol s1 (lzAll_simple K goal hg) e1) e2
    have hn := lzAll_meanNed K e4
    have ha : LzAll P NoLab la := by
      unfold rsmArgM at e5
      obtain ⟨snd, t1, f1, e5⟩ := sm_bind_some e5
      cases snd
      · simp [bind, StateT.bind, idS, putSofs, pure, StateT.pure] at e5
        rw [← e5.1]; exact lzAll_bond K.bunt _ hn
      · simp [pure, StateT.pure] at e5
        rw [← e5.1]; exact hn
    exact lzAll_copyEnd K.uni (runShape_all p sup (GoalS.next la) _ _ _ ha e6) (lzAll_bond K.bunt i hf) e
end

end

end Compiler
end Formalization

#check @Formalization.Compiler.runShape_all
#check @Formalization.Compiler.SureKeep
#check @Formalization.Compiler.passBoth_snd
#print axioms Formalization.Compiler.runShape_all
