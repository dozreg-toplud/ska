import proofs.Link.Restated.AliasRel

/-!
# `+alias`: the body on the restated function against the model

* `RegOf.mk'` and the lenses (`setDecOf`, `setHasHed`, `setHasTel`, `setIsCell`, `setIsLoob`, `setImm`, `addHed`,
  `addTel`): every write of the body and of the start to an `info-reg` keeps `RegOf`.
* **`aliasOpB_rel`**: one op.  From related states (`BRel`) the restated function's `aliasOpB` and the model's `aliasOp
  (pickT M)` crash together, or keep / drop THE SAME op and return related states.  The slack of `is-loob` is
  met once: `%lob` reads `|(is-loob ?=([~ ?] has-imm))`, which is what `RegOf.loob` fixes.
* `aliasBodyB_rel`: the `+roll` (the ops kept in reversed order) against the model's recursion.
* **`aliasBodyT_rel`**: the body on `gen`: the same ops, and `gen` changed only in `old`, `info-local`,
  `imms-local`, related to the model's `ABody`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

variable {Map : Type → Type} [HoonMap Map] {M : Type → Type → Type} [Treap M] [TKey Nat] [TKey Noun]

/-! ## Writes to an `info-reg` -/

theorem loobImm_eq {x : InfoRegT M} {y : InfoReg} (h : x.hasImm = y.hasImm) : x.loobImm = y.loobImm := by
  unfold InfoRegT.loobImm InfoReg.loobImm
  rw [h]
  generalize y.hasImm = o
  rcases o with _ | (n | ⟨p, q⟩)
  · rfl
  · rcases n with _ | _ | n <;> rfl
  · rfl

/-- `RegOf` from EQUAL `is-loob` (a fact as the restated function and the model write it). -/
theorem RegOf.mk' {x : InfoRegT M} {y : InfoReg} (cell : x.isCell = y.isCell) (isLoob : x.isLoob = y.isLoob)
    (hed : NSetOf x.hedOf y.hedOf) (tel : NSetOf x.telOf y.telOf) (hasHed : x.hasHed = y.hasHed)
    (hasTel : x.hasTel = y.hasTel) (decOf : x.decOf = y.decOf) (hasImm : x.hasImm = y.hasImm) : RegOf x y :=
  ⟨cell, by unfold InfoReg.loobC; rw [isLoob, loobImm_eq hasImm], hed, tel, hasHed, hasTel, decOf, hasImm⟩

theorem RegOf.setDecOf {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (d : Nat) :
    RegOf { x with decOf := some d } { y with decOf := some d } :=
  ⟨h.cell, h.loob, h.hed, h.tel, h.hasHed, h.hasTel, rfl, h.hasImm⟩

theorem RegOf.setHasHed {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (d : Nat) :
    RegOf { x with hasHed := some d } { y with hasHed := some d } :=
  ⟨h.cell, h.loob, h.hed, h.tel, rfl, h.hasTel, h.decOf, h.hasImm⟩

theorem RegOf.setHasTel {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (d : Nat) :
    RegOf { x with hasTel := some d } { y with hasTel := some d } :=
  ⟨h.cell, h.loob, h.hed, h.tel, h.hasHed, rfl, h.decOf, h.hasImm⟩

theorem RegOf.setIsCell {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) :
    RegOf { x with isCell := true } { y with isCell := true } :=
  ⟨rfl, h.loob, h.hed, h.tel, h.hasHed, h.hasTel, h.decOf, h.hasImm⟩

theorem RegOf.setIsLoob {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) :
    RegOf { x with isLoob := true } { y with isLoob := true } :=
  ⟨h.cell, by simp [InfoReg.loobC], h.hed, h.tel, h.hasHed, h.hasTel, h.decOf, h.hasImm⟩

/-- A new `has-imm`: both sides then read `is-loob` beside the SAME immediate, and the model's `is-loob` may
differ from the restated function's only where the old immediate was a loobean; the new class is that of the new
immediate or the old `is-loob`, so the write is stated where the new immediate is a loobean (the two writes of the
start: `&` and `|`). -/
theorem RegOf.setImm {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (b : Nat) (hb : b = 0 ∨ b = 1) :
    RegOf { x with hasImm := some (Noun.atom b) } { y with hasImm := some (Noun.atom b) } := by
  refine ⟨h.cell, ?_, h.hed, h.tel, h.hasHed, h.hasTel, h.decOf, rfl⟩
  rcases hb with rfl | rfl <;> simp [InfoReg.loobC, InfoRegT.loobImm, InfoReg.loobImm]

theorem RegOf.addHed {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (d : Nat) :
    RegOf { x with hedOf := Treap.put x.hedOf d () } { y with hedOf := insN y.hedOf d } :=
  ⟨h.cell, h.loob, h.hed.put d, h.tel, h.hasHed, h.hasTel, h.decOf, h.hasImm⟩

theorem RegOf.addTel {x : InfoRegT M} {y : InfoReg} (h : RegOf x y) (d : Nat) :
    RegOf { x with telOf := Treap.put x.telOf d () } { y with telOf := insN y.telOf d } :=
  ⟨h.cell, h.loob, h.hed, h.tel.put d, h.hasHed, h.hasTel, h.decOf, h.hasImm⟩

/-! ## One op -/

/-- The same op kept or dropped, and related states. -/
def AOpR (r : Option Pole × ABodyT Map M) (r' : Option Pole × ABody) : Prop := r.1 = r'.1 ∧ BRel r.2 r'.2

/-- **One op of the body on the restated function against the model.** -/
theorem aliasOpB_rel {st : ABodyT Map M} {st' : ABody} (h : BRel st st') (op : Pole) :
    OptRel AOpR (aliasOpB st op) (aliasOp (pickT M) st' op) := by
  cases op with
  | imm n d =>
    simp only [aliasOpB, aliasOp]
    have hs := h.imml n
    by_cases hl : st'.imml n = []
    · rw [ite_eq_right (fun hc => hs.nonempty.1 hc hl), ite_eq_right (fun hc => hc hl)]
      exact ⟨rfl, ⟨h.old, MapFn.put h.loc d (RegOf.mk' rfl rfl NSetOf.empty NSetOf.empty rfl rfl rfl rfl),
        h.imml.put n d⟩⟩
    · rw [ite_eq_left (hs.nonempty.2 hl), ite_eq_left hl, hs.root]
      exact ⟨rfl, ⟨h.old.put _ _, h.loc, h.imml⟩⟩
  | mov s d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old.put _ _, h.loc, h.imml⟩⟩
  | inc s d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    refine OptRel.bind (h.loc _) fun ai ai' hai => ?_
    rw [RegOf.decOf hai]
    cases ai'.decOf with
    | some x => exact ⟨rfl, ⟨h.old.put _ _, h.loc, h.imml⟩⟩
    | none =>
      exact OptRel.map (InfoOf.jab (MapFn.put h.loc d RegOf.bunt) _ fun x y hxy => hxy.setDecOf d)
        fun l l' hl => ⟨rfl, ⟨h.old, hl, h.imml⟩⟩
  | con hh t d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    refine OptRel.bind (h.loc _) fun hi hi' hhi => ?_
    refine OptRel.bind (h.loc _) fun ti ti' hti => ?_
    have hI := NSetOf.int (RegOf.hed hhi) (RegOf.tel hti)
    by_cases hl : hi'.hedOf.filter (· ∈ ti'.telOf) = []
    · rw [ite_eq_right (fun hc => hI.nonempty.1 hc hl), ite_eq_right (fun hc => hc hl)]
      refine OptRel.bind (InfoOf.jab (MapFn.put h.loc d
        (RegOf.mk' rfl rfl NSetOf.empty NSetOf.empty rfl rfl rfl rfl)) _ fun x y hxy => hxy.addHed d)
        fun l1 l1' hl1 => ?_
      exact OptRel.map (InfoOf.jab hl1 _ fun x y hxy => hxy.addTel d)
        fun l2 l2' hl2 => ⟨rfl, ⟨h.old, hl2, h.imml⟩⟩
    · rw [ite_eq_left (hI.nonempty.2 hl), ite_eq_left hl, hI.root]
      exact ⟨rfl, ⟨h.old.put _ _, h.loc, h.imml⟩⟩
  | hed s d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    refine OptRel.bind (h.loc _) fun ai ai' hai => ?_
    rw [RegOf.hasHed hai]
    cases ai'.hasHed with
    | some x => exact ⟨rfl, ⟨h.old.put _ _, h.loc, h.imml⟩⟩
    | none =>
      exact OptRel.map (InfoOf.jab (MapFn.put h.loc d
        (RegOf.mk' rfl rfl (NSetOf.single _) NSetOf.empty rfl rfl rfl rfl)) _ fun x y hxy => hxy.setHasHed d)
        fun l l' hl => ⟨rfl, ⟨h.old, hl, h.imml⟩⟩
  | tal s d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    refine OptRel.bind (h.loc _) fun ai ai' hai => ?_
    rw [RegOf.hasTel hai]
    cases ai'.hasTel with
    | some x => exact ⟨rfl, ⟨h.old.put _ _, h.loc, h.imml⟩⟩
    | none =>
      exact OptRel.map (InfoOf.jab (MapFn.put h.loc d
        (RegOf.mk' rfl rfl NSetOf.empty (NSetOf.single _) rfl rfl rfl rfl)) _ fun x y hxy => hxy.setHasTel d)
        fun l l' hl => ⟨rfl, ⟨h.old, hl, h.imml⟩⟩
  | cel p =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    refine OptRel.bind (h.loc _) fun ai ai' hai => ?_
    rw [RegOf.cell hai]
    by_cases hc : ai'.isCell = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact OptRel.map (InfoOf.jab h.loc _ fun x y hxy => hxy.setIsCell)
        fun l l' hl => ⟨rfl, ⟨h.old, hl, h.imml⟩⟩
  | lob p =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    refine OptRel.bind (h.loc _) fun ai ai' hai => ?_
    rw [RegOf.lobTest hai]
    by_cases hc : (ai'.isLoob || ai'.loobImm) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact OptRel.map (InfoOf.jab h.loc _ fun x y hxy => hxy.setIsLoob)
        fun l l' hl => ⟨rfl, ⟨h.old, hl, h.imml⟩⟩
  | equ l r =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    by_cases hc : st'.old l = st'.old r
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact ⟨rfl, h⟩
  | hsp n f => exact ⟨rfl, h⟩
  | hse n f => exact ⟨rfl, h⟩
  | hdp n p f =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, h⟩
  | hde n p f =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, h⟩
  | hmp a v f =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, h⟩
  | htp n p f =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, h⟩
  | hcp n f => exact ⟨rfl, h⟩
  | hte => exact ⟨rfl, h⟩
  | spy e p d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | nok u f d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | cal a v d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | caf a v d n =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | cam a v d k =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | csl a s d =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | csf a s d n =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | csm a s d k =>
    simp only [aliasOpB, aliasOp, h.old.fn]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩
  | rtl i d =>
    simp only [aliasOpB, aliasOp]
    exact ⟨rfl, ⟨h.old, MapFn.put h.loc d RegOf.bunt, h.imml⟩⟩

/-! ## The body -/

theorem aliasStepB_rel {st : ABodyT Map M} {st' : ABody} (h : BRel st st') (acc : List Pole) (op : Pole) :
    OptRel (fun (r : List Pole × ABodyT Map M) (r' : Option Pole × ABody) =>
        r.1 = r'.1.toList ++ acc ∧ BRel r.2 r'.2)
      (aliasStepB (acc, st) op) (aliasOp (pickT M) st' op) := by
  have h1 := aliasOpB_rel h op
  unfold aliasStepB
  revert h1
  cases aliasOpB st op <;> cases aliasOp (pickT M) st' op <;> simp only [OptRel, Option.map_some, Option.map_none]
  · exact fun h => h
  · exact fun h => h
  · exact fun h => h
  · rintro ⟨e, hb⟩
    exact ⟨by rw [e], hb⟩

theorem toList_reverse (o : Option Pole) : o.toList.reverse = o.toList := by cases o <;> rfl

/-- The `+roll` of the body (the ops kept in reversed order) against the model's recursion. -/
theorem aliasBodyB_rel : ∀ (body : List Pole) (acc : List Pole) {st : ABodyT Map M} {st' : ABody}, BRel st st' →
    OptRel (fun (r : List Pole × ABodyT Map M) (r' : List Pole × ABody) =>
        r.1 = r'.1.reverse ++ acc ∧ BRel r.2 r'.2)
      (body.foldlM aliasStepB (acc, st)) (aliasBody (pickT M) body st')
  | [], acc, st, st', h => by
    simp only [List.foldlM_nil, aliasBody]
    exact ⟨by simp, h⟩
  | op :: body, acc, st, st', h => by
    rw [List.foldlM_cons, aliasBody]
    have h1 := aliasStepB_rel h acc op
    revert h1
    cases aliasStepB (acc, st) op <;> cases aliasOp (pickT M) st' op <;>
      simp only [OptRel, Option.bind_some, Option.bind_none, Option.bind_eq_bind]
    · exact fun h => h
    · exact fun h => h.elim
    · exact fun h => h.elim
    · rename_i r r'
      rintro ⟨e, hb⟩
      have ih := aliasBodyB_rel body r.1 hb
      obtain ⟨a1, s1⟩ := r
      simp only at e ih
      subst e
      revert ih
      cases List.foldlM aliasStepB (r'.1.toList ++ acc, s1) body <;> cases aliasBody (pickT M) body r'.2 <;>
        simp only [OptRel, Option.map_some, Option.map_none]
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
      · rintro ⟨e2, hb2⟩
        refine ⟨?_, hb2⟩
        rw [e2, List.reverse_append, toList_reverse, List.append_assoc]

theorem foldlM_aliasOpT : ∀ (body : List Pole) (acc : List Pole) (gen : AGenT Map M),
    body.foldlM aliasOpT (acc, gen)
      = (body.foldlM aliasStepB (acc, gen.body)).map fun r => (r.1, gen.withBody r.2)
  | [], acc, gen => by
    simp only [List.foldlM_nil]
    rfl
  | op :: body, acc, gen => by
    rw [List.foldlM_cons, List.foldlM_cons]
    have e : aliasOpT (acc, gen) op
        = (aliasStepB (acc, gen.body) op).map fun r => (r.1, gen.withBody r.2) := rfl
    rw [e]
    cases aliasStepB (acc, gen.body) op with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind]
      rw [foldlM_aliasOpT body r.1 (gen.withBody r.2)]
      rfl

/-- **The body on `gen`**: the same ops as the model's, and `gen` changed only in `old`, `info-local`,
`imms-local`, which are related to the model's `ABody`. -/
theorem aliasBodyT_rel (gen : AGenT Map M) {st' : ABody} (h : BRel gen.body st') (body : List Pole) :
    OptRel (fun (r : List Pole × AGenT Map M) (r' : List Pole × ABody) =>
        r.1 = r'.1 ∧ ∃ st, r.2 = gen.withBody st ∧ BRel st r'.2)
      (aliasBodyT gen body) (aliasBody (pickT M) body st') := by
  unfold aliasBodyT
  rw [foldlM_aliasOpT]
  have h1 := aliasBodyB_rel body [] h
  revert h1
  cases List.foldlM aliasStepB ([], gen.body) body <;> cases aliasBody (pickT M) body st' <;>
    simp only [OptRel, Option.map_some, Option.map_none]
  · exact fun h => h
  · exact fun h => h
  · exact fun h => h
  · rintro ⟨e, hb⟩
    exact ⟨by rw [e]; simp, _, rfl, hb⟩

end Link
end Formalization
