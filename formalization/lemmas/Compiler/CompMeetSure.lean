import lemmas.Compiler.CompShapeColMsg

/-! # `+meet-sure` in the pill

```hoon
++  meet-sure
  |=  [a=need-ordered b=need-ordered]
  ^-  need-ordered
  ?:  =(a b)  a
  ?:  |(?=(%none -.a) ?=(%none -.b))  [%none ~]
  ?:  |(?=(%this -.a) ?=(%this -.b))  [%this ~]
  =/  x
    %+  cons-need
      $(a (hed-need-ord a), b (hed-need-ord b))
    $(a (tel-need-ord a), b (tel-need-ord b))
  ?@  -.x  [%this ~]
  ?:  &(?=(%both -.a) ?=(%both -.b))  [%both x]
  x
```

The arm `s6/meet-sure` of `K` (new with the Hoon of 2b315ccb: the sweep loop of
`+compile-scc-in` meets a member's `sur` with its entry of `sure.cache`, `memSurK` of
`CompMember.lean`), a plain gate, cut by `tools/gen/meetsure.py`.

* `ms_at`: the arm in the pill, cited by its Hoon path;
* `ms_top`, `ms_cons`, `ms_end`, `ms_rest`: the parts of the gate body;
* **`ms_gate`**: the gate on two shapes returns `meetSure` (`Ska/ShapeCol.lean`), by induction on
  the first, in any core `KC` that holds `+cons-need`, `+hed-need-ord` and `+tel-need-ord`
  (`FixK`); `ms_gate_K`: in `K`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

-- BEGIN gen meetsure:meetsure
/-- `|(?=(%none -.a) ?=(%none -.b))`. -/
def msNone : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))

/-- `|(?=(%this -.a) ?=(%this -.b))`. -/
def msThis : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))

/-- `x`: `+cons-need` of the two recursive calls, on the `+hed-need-ord`s and on the `+tel-need-ord`s. -/
def msCons : Noun :=
  (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 374) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 374) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))

/-- `?@  -.x  [%this ~]`, then `[%both x]` when both sides are `%both`, else `x`. -/
def msEnd : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (C (A 0x73696874) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 56)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 58)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 2))) (C (A 0) (A 2))))))))

/-- Past the tests on `%none` and `%this`: the push of `x` and the end. -/
def msRest : Noun :=
  (C (A 8) (C msCons msEnd))

/-- The gate body of `+meet-sure`. -/
def msBody : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C msNone (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (A 6) (C msThis (C (C (A 1) (C (A 0x73696874) (A 0))) msRest)))))))))

/-- Its sample bunt. -/
def msBunt : Noun :=
  (C (C (A 0x656e6f6e) (A 0)) (C (A 0x656e6f6e) (A 0)))
-- END gen meetsure:meetsure

/-- The arm `+meet-sure`. -/
def msArm : Noun := C (A 8) (C (C (A 1) msBunt) (C (C (A 1) msBody) (C (A 0) (A 1))))

/-- `+meet-sure` in `K`. -/
theorem ms_at : slot? armtab.«s6/meet-sure».cax compK = some msArm := by kernel_rfl

theorem ms_arm (d : Noun) : nock d msArm = some (C msBody (C msBunt d)) := by
  unfold msArm; generalize msBody = B; generalize msBunt = U; simp [nock_exec]

/-- The subject of the gate body of `+meet-sure`. -/
def msS (a b : NeedOrd) (KC : Noun) : Noun := C msBody (C (C a.toNoun b.toNoun) KC)

/-- The top of the gate: `=(a b)`, a `%none` on either side, a `%this` on either side. -/
theorem ms_top (KC : Noun) (a b : NeedOrd) :
    nock (msS a b KC) msBody =
      if a = b then some a.toNoun
      else if a = NeedOrd.none ∨ b = NeedOrd.none then some NeedOrd.none.toNoun
      else if a = NeedOrd.this ∨ b = NeedOrd.this then some NeedOrd.this.toNoun
      else nock (msS a b KC) msRest := by
  unfold msS
  conv => { lhs; arg 2; unfold msBody }
  generalize msBody = MB
  generalize msRest = R
  by_cases e : a = b
  · subst e; simp [nock_exec, eqCode_self]
  · have hab : ¬ a.toNoun = b.toNoun := fun h => e (nord_inj a b h)
    cases a <;> cases b <;>
      simp [nock_exec, eqCode, hab, msNone, msThis, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both,
        ord_eqCode, atom_eq_nord, nord_eq_atom] at e ⊢
    all_goals
      simp [NeedOrd.toNoun, Tag.both] at hab
      rw [if_neg (not_and.mpr hab), if_neg (not_and.mpr e)]
      simp [nock_exec, eqCode, msNone, msThis, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both,
        ord_eqCode, atom_eq_nord, nord_eq_atom]

/-- `x`: the `+cons-need` of the two recursive calls. -/
theorem ms_cons (KC : Noun) (FK : FixK KC) (a b r1 r2 : NeedOrd)
    (h1 : nock (msS (ordHed a) (ordHed b) KC) msBody = some r1.toNoun)
    (h2 : nock (msS (ordTel a) (ordTel b) KC) msBody = some r2.toNoun) :
    nock (msS a b KC) msCons = some (consOrd r1 r2).toNoun := by
  have hc := cn_gate_ord KC r1 r2
  have hcn := FK.cn
  have hh := FK.hon
  have ht := FK.ton
  unfold msS at h1 h2 ⊢
  unfold msCons
  generalize msBody = MB at h1 h2 ⊢
  simp [nock_exec, hh, ht, hon_arm, ton_arm, hon_gate, ton_gate, h1, h2, hcn, cnArm, hc]

/-- The end, on a `+cons-need`: `meetEnd`. -/
theorem ms_end (MB KC : Noun) (a b l r : NeedOrd) :
    nock (C (consOrd l r).toNoun (C MB (C (C a.toNoun b.toNoun) KC))) msEnd
      = some (meetEnd (ordBoth a && ordBoth b) l r).toNoun := by
  unfold msEnd meetEnd
  obtain ⟨u, v, e'⟩ := nord_cell l
  rcases consOrd_cases l r with ⟨e, -, -⟩ | e <;> rw [e] <;> cases a <;> cases b <;>
    simp [nock_exec, eqCode, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, ordBoth, e', ord_eqCode,
      atom_eq_nord, nord_eq_atom]

/-- Past the tests on `%none` and `%this`, from the two recursive calls. -/
theorem ms_rest (KC : Noun) (FK : FixK KC) (a b r1 r2 : NeedOrd)
    (h1 : nock (msS (ordHed a) (ordHed b) KC) msBody = some r1.toNoun)
    (h2 : nock (msS (ordTel a) (ordTel b) KC) msBody = some r2.toNoun) :
    nock (msS a b KC) msRest = some (meetEnd (ordBoth a && ordBoth b) r1 r2).toNoun := by
  have hc := ms_cons KC FK a b r1 r2 h1 h2
  have he := ms_end msBody KC a b r1 r2
  unfold msS at hc ⊢
  unfold msRest
  generalize msCons = CF at hc ⊢
  generalize msEnd = EF at he ⊢
  simp [nock_exec, hc, he]

/-- One level of the gate, from the two recursive calls. -/
theorem ms_step (KC : Noun) (FK : FixK KC) (a b : NeedOrd)
    (h1 : nock (msS (ordHed a) (ordHed b) KC) msBody = some (meetSure (ordHed a) (ordHed b)).toNoun)
    (h2 : nock (msS (ordTel a) (ordTel b) KC) msBody = some (meetSure (ordTel a) (ordTel b)).toNoun) :
    nock (msS a b KC) msBody = some (meetSure a b).toNoun := by
  rw [ms_top, meetSure_eq]
  by_cases e1 : a = b
  · simp only [if_pos e1]
  · simp only [if_neg e1]
    by_cases e2 : a = NeedOrd.none ∨ b = NeedOrd.none
    · simp only [if_pos e2]
    · simp only [if_neg e2]
      by_cases e3 : a = NeedOrd.this ∨ b = NeedOrd.this
      · simp only [if_pos e3]
      · simp only [if_neg e3]
        exact ms_rest KC FK a b _ _ h1 h2

/-- **`+meet-sure` on two shapes** is `meetSure`. -/
theorem ms_gate (KC : Noun) (FK : FixK KC) :
    ∀ a b : NeedOrd, nock (msS a b KC) msBody = some (meetSure a b).toNoun := by
  intro a
  induction a with
  | none =>
    intro b
    rw [ms_top, meetSure_eq]
    by_cases e1 : NeedOrd.none = b <;> simp [e1]
  | this =>
    intro b
    rw [ms_top, meetSure_eq]
    by_cases e1 : NeedOrd.this = b <;> by_cases e2 : b = NeedOrd.none <;> simp [e1, e2]
  | pair p q ihp ihq => intro b; exact ms_step KC FK _ b (ihp (ordHed b)) (ihq (ordTel b))
  | both h t ihh iht => intro b; exact ms_step KC FK _ b (ihh (ordHed b)) (iht (ordTel b))

/-- **`+meet-sure` in `K`**: the slam of the gate of the arm `s6/meet-sure` on `[a b]`. -/
theorem ms_gate_K (a b : NeedOrd) :
    nock (C msBody (C (C a.toNoun b.toNoun) compK)) msBody = some (meetSure a b).toNoun :=
  ms_gate compK fixK_compK a b

end Compiler
end Formalization
