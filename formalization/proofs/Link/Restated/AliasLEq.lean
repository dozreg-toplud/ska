import proofs.Link.Restated.AliasGateLink
import proofs.Link.Optimizer.DoxNe
import proofs.Link.Restated.AliasJoin
import proofs.Total.OptPickRoot
import proofs.Total.OptPasses
import proofs.Sound.Optimizer.OptAliasLti

/-!
# `+alias`: the link model IS the driver's pass

`aliasL` (`proofs/Link/Restated/AliasGateLink.lean`) is the function that the pill's Nock of `+alias` computes
(`«s5/alias».link`).  The driver's model of `+optimize` takes the pass `(Total.passesH sfuel).alias`, which is
`Opt.aliasM pickH`.  This file proves the two equal on blocks with no `%lti` and no `%dox` of an empty
list (`DoxNe`: the Hoon reads `i.v.fin`, so the Nock crashes there and the restated function returns):

* `refineFinL_eq`, `aliasStartL_eq`: the refinement after a one-predecessor `%brn`, `%brz`, `%clq` (the link model nests
  the two tests in the Nock's order, the restated function writes conjunctions);
* `edgesL_eq`: the edges (`+get-jmps` as the Nock answers, `getJmpsH`, against `getJmps`: the one place that needs
  `Opt.NoLti`, here of the NEW blocks; the dead block needs it of the old ones);
* `aliasBodyL_eq`: the fold over the body (the triple `old`, `info-local`, `imms-local` against the fields of `gen`);
* `finL_eq`: the end, case by case (the one place that needs `DoxNe`, of the old blocks);
* `aliasLiveL_eq`, `aliasBlockL_eq`: one block;
* `finL_nolti`, `aliasBlockL_nolti`: the walk keeps `Opt.NoLti` of the new blocks;
* `aliasWalkL_eq`: the walk; **`aliasL_eq`**: the gate, by `aliasT_eq_pill` and `pickH_eq_pickR`.

The hypotheses of `aliasL_eq` are `Opt.NoLti bl` and `DoxNe bl`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-! ## The refinement -/

/-- The restated function's refinement on the end of the one predecessor (the `match` of `aliasStartT`, under a name).
-/
noncomputable def refineFinT (o : Nat) (inf : TreapMap mugF (InfoRegT FinMap)) :
    Termin → Option (TreapMap mugF (InfoRegT FinMap))
  | Termin.brn s z o' =>
    if z.there = o ∧ o'.there ≠ o then jabT inf s fun i => { i with hasImm := some (Noun.atom 0) }
    else if o'.there = o ∧ z.there ≠ o then jabT inf s fun i => { i with hasImm := some (Noun.atom 1) }
    else if z.there = o'.there ∧ z.there = o then jabT inf s fun i => { i with isLoob := true }
    else none
  | Termin.brz s z o' =>
    if z.there = o ∧ o'.there ≠ o then jabT inf s fun i => { i with hasImm := some (Noun.atom 0) }
    else if o'.there = o ∧ z.there ≠ o then
      (HoonMap.get inf s).bind fun si =>
        if si.isLoob then jabT inf s fun i => { i with hasImm := some (Noun.atom 1) } else some inf
    else some inf
  | Termin.clq s z o' =>
    if z.there = o ∧ o'.there ≠ o then jabT inf s fun i => { i with isCell := true }
    else if o'.there = o then some inf else none
  | _ => some inf

theorem refineFinL_eq (o : Nat) (inf : TreapMap mugF (InfoRegT FinMap)) (fin : Termin) :
    refineFinL o inf fin = refineFinT o inf fin := by
  cases fin with
  | brn s z o' =>
    unfold refineFinL refineFinT
    by_cases h1 : z.there = o <;> by_cases h2 : o'.there = o <;> simp [h1, h2]
    all_goals first | rfl | (intro e; exact absurd (e ▸ h1) h2) | skip
  | brz s z o' =>
    unfold refineFinL refineFinT
    by_cases h1 : z.there = o <;> by_cases h2 : o'.there = o <;> simp [h1, h2]
  | clq s z o' =>
    unfold refineFinL refineFinT
    by_cases h1 : z.there = o <;> by_cases h2 : o'.there = o <;> simp [h1, h2]
  | _ => rfl

/-- The restated function's start of a block with predecessors `p :: t`, the refinement under its name. -/
theorem aliasStartT_cons (o p : Nat) (t : List Nat) (info : InfoMaps) (new : TreapMap mugF Blob) :
    aliasStartT (M := FinMap) (joinInfoT joinRegT) info new o (p :: t) =
      (HoonMap.get info p).bind fun i0 =>
      (t.foldlM (fun acc o1 => (HoonMap.get info o1).map fun i1 => joinInfoT joinRegT acc i1) i0).bind fun inf =>
      if t ≠ [] then some inf else (HoonMap.get new p).bind fun pb => refineFinT o inf pb.fin := by
  unfold aliasStartT
  rfl

/-- **The join and the refinement of the link model are the restated function's start.** -/
theorem aliasStartL_eq (g : AGenL) (o p : Nat) (t : List Nat) :
    ((HoonMap.get g.info p).bind fun i0 =>
      (t.foldlM (fun acc o1 => jiStepT g.info acc o1) i0).bind fun inf0 => refineL g o p inf0 t)
      = aliasStartT (M := FinMap) (joinInfoT joinRegT) g.info g.new o (p :: t) := by
  rw [aliasStartT_cons]
  congr 1; funext i0
  show ((t.foldlM (fun acc o1 => (HoonMap.get g.info o1).map fun i1 => joinInfoT joinRegT acc i1) i0).bind
      fun inf0 => refineL g o p inf0 t) = _
  congr 1; funext inf
  cases t with
  | nil =>
    show ((HoonMap.get g.new p).bind fun pb => refineFinL o inf pb.fin) = _
    rw [ite_eq_right (by simp)]
    congr 1; funext pb
    exact refineFinL_eq o inf pb.fin
  | cons a t => rw [ite_eq_left (by simp)]; rfl

/-! ## The edges -/

/-- **The edges of the link model, flattened, are the restated function's**, on new blocks with no `%lti`. -/
theorem edgesL_eq (new : TreapMap mugF Blob) (hn : Opt.NoLti new) (o : Nat) (pre : List Nat) :
    (edgesL new o pre).map List.flatten = edgesOf new o pre := by
  have hf : edgeStepT new o = fun p => (HoonMap.get new p).map fun pb =>
      (getJmps pb.fin).filterMap fun j => if j.there = o then some (p, j.args) else none := by
    funext p
    unfold edgeStepT
    cases hp : HoonMap.get new p with
    | none => rfl
    | some pb => rw [Option.map_some, Option.map_some, getJmpsH_eq pb.fin (hn p pb hp)]
  unfold edgesL edgesOf
  rw [hf]

/-! ## The body -/

/-- The fold of the restated function's gate over the body is the fold of `aliasStepB` on the part of `gen` it
changes. -/
theorem aliasBodyT_fold (gen : AGenL) : ∀ (body : List Pole) (acc : List Pole) (st : ABodyL),
    body.foldlM aliasOpT (acc, gen.withBody st)
      = (body.foldlM aliasStepB (acc, st)).map fun r => (r.1, gen.withBody r.2)
  | [], acc, st => rfl
  | op :: body, acc, st => by
    rw [List.foldlM_cons, List.foldlM_cons]
    show ((aliasStepB (acc, st) op).map fun r => (r.1, gen.withBody r.2)) >>= _ = _
    cases hs : aliasStepB (acc, st) op with
    | none => rfl
    | some r =>
      obtain ⟨a, st'⟩ := r
      exact aliasBodyT_fold gen body a st'

/-- **The body of the link model is the restated function's**: the roll of `aliasStepL` on the triple against
`aliasBodyT`. -/
theorem aliasBodyL_eq (gen : AGenL) (body : List Pole) :
    aliasBodyT gen body =
      (body.foldlM (fun (s : BodyS) op => aliasStepL s.1 s.2.old s.2.loc s.2.imml op)
        (([], gen.body) : BodyS)).map fun rb => (rb.1.reverse, gen.withBody rb.2) := by
  unfold aliasBodyT
  have h := aliasBodyT_fold gen body [] gen.body
  have e : gen.withBody gen.body = gen := rfl
  rw [e] at h
  rw [h]
  show _ = ((body.foldlM aliasStepB (([], gen.body) : BodyS)).map fun rb => (rb.1.reverse, gen.withBody rb.2))
  cases body.foldlM aliasStepB (([], gen.body) : BodyS) <;> rfl

/-! ## The end -/

theorem foldL_eq (g : AGenL) (o go cut : Nat) :
    foldL g o go cut =
      ((aliasFoldT g.rev o go cut).1,
        { g with rev := (aliasFoldT g.rev o go cut).2.1, folded := (aliasFoldT g.rev o go cut).2.2 }) := by
  unfold foldL aliasFoldT
  by_cases h : cut = go
  · subst h; simp
  · have h' : ¬ go = cut := fun e => h e.symm
    simp [h, h']

/-- **The end of the link model is the restated function's**, where it is no `%dox` of an empty list. -/
theorem finL_eq (g : AGenL) (o : Nat) (fin : Termin) (hd : ∀ n, fin ≠ Termin.dox [] n) :
    finL g o fin = aliasFinT g o fin := by
  cases fin with
  | clq s z o' =>
    unfold finL aliasFinT aliasFinB
    by_cases h1 : z.args = [] <;> by_cases h2 : o'.args = [] <;> simp only [h1, h2, ite_true, ite_false, ne_eq,
      not_true_eq_false, not_false_eq_true, or_self, or_true, or_false, true_or, false_or, Option.map_none]
    cases HoonMap.get g.infoLocal (rnT g.old s) with
    | none => rfl
    | some ic =>
      simp only [Option.bind_some, Option.map_some, foldL_eq]
      generalize ic.cellImm = c1
      generalize ic.atomImm = c2
      cases ic.isCell <;> cases c1 <;> cases ic.isLoob <;> cases c2 <;> rfl
  | eqq l r z o' =>
    unfold finL aliasFinT aliasFinB
    by_cases h1 : z.args = [] <;> by_cases h2 : o'.args = [] <;> simp only [h1, h2, ite_true, ite_false, ne_eq,
      not_true_eq_false, not_false_eq_true, or_self, or_true, or_false, true_or, false_or, Option.map_none]
    by_cases h3 : rnT g.old l = rnT g.old r
    · simp only [h3, ite_true, not_true_eq_false, ite_false, Option.map_some, foldL_eq]
    · simp only [h3, ite_false, not_false_eq_true, ite_true, Option.map_some]
  | brn s z o' =>
    unfold finL aliasFinT aliasFinB
    by_cases h1 : z.args = [] <;> by_cases h2 : o'.args = [] <;> simp only [h1, h2, ite_true, ite_false, ne_eq,
      not_true_eq_false, not_false_eq_true, or_self, or_true, or_false, true_or, false_or, Option.map_none]
    cases HoonMap.get g.infoLocal (rnT g.old s) with
    | none => rfl
    | some ic =>
      simp only [Option.bind_some, Option.map_some]
      cases hi : ic.hasImm with
      | none => cases ic.isLoob <;> rfl
      | some v =>
        cases v with
        | cell a b => simp [A]
        | atom n =>
          rcases n with _ | _ | n
          · simp [A, foldL_eq]
          · simp [A, foldL_eq]
          · simp [A]
  | brz s z o' =>
    unfold finL aliasFinT aliasFinB
    by_cases h1 : z.args = [] <;> by_cases h2 : o'.args = [] <;> simp only [h1, h2, ite_true, ite_false, ne_eq,
      not_true_eq_false, not_false_eq_true, or_self, or_true, or_false, true_or, false_or, Option.map_none]
    cases HoonMap.get g.infoLocal (rnT g.old s) with
    | none => rfl
    | some ic =>
      simp only [Option.bind_some, Option.map_some]
      cases hi : ic.hasImm with
      | none => cases ic.isCell <;> simp [foldL_eq]
      | some v => by_cases hv : v = A 0 <;> simp [hv, A, foldL_eq]
  | hop t => rfl
  | jmp a v => rfl
  | jmf a v n => rfl
  | jsp a s => rfl
  | jsf a s n => rfl
  | don s => rfl
  | dox v n =>
    cases v with
    | nil => exact absurd rfl (hd n)
    | cons r v => rfl
  | bom b => rfl
  | lti n s z o' => rfl

/-! ## One block -/

/-- **A live block of the link model is the restated function's**, on new blocks with no `%lti`. -/
theorem aliasLiveL_eq (g : AGenL) (hn : Opt.NoLti g.new) (o : Nat) (b : Blob) (hd : ∀ n, b.fin ≠ Termin.dox [] n)
    (pre : List Nat)
    (inf : TreapMap mugF (InfoRegT FinMap)) (imms : FinMap Noun (FinMap Nat Unit)) :
    aliasLiveL g o b pre inf imms =
      (edgesOf g.new o pre).bind fun edges =>
      (aliasParsT { g with infoLocal := inf, immsLocal := imms } [] b.par edges).bind fun rp =>
      (aliasBodyT rp.2 b.body).bind fun rb =>
      (aliasFinT rb.2 o b.fin).map fun rf =>
        { rf.2 with new := HoonMap.put rf.2.new o { par := rp.1, body := rb.1, fin := rf.1 }
                    info := HoonMap.put rf.2.info o rf.2.infoLocal
                    imms := HoonMap.put rf.2.imms o rf.2.immsLocal } := by
  unfold aliasLiveL
  rw [← edgesL_eq g.new hn o pre]
  cases edgesL g.new o pre with
  | none => rfl
  | some es =>
    simp only [Option.map_some, Option.bind_some]
    rw [aliasParsL_eq]
    unfold aliasParsT
    cases aliasParsB (Map := TreapMap mugF) (M := FinMap) g.info [] b.par es.flatten inf with
    | none => rfl
    | some rp =>
      simp only [Option.map_some, Option.bind_some]
      rw [aliasBodyL_eq]
      show ((b.body.foldlM (fun (s : BodyS) op => aliasStepL s.1 s.2.old s.2.loc s.2.imml op)
        (([], ⟨g.old, rp.2, imms⟩) : BodyS)).bind _) = (Option.map _
          (b.body.foldlM (fun (s : BodyS) op => aliasStepL s.1 s.2.old s.2.loc s.2.imml op)
            (([], ⟨g.old, rp.2, imms⟩) : BodyS))).bind _
      cases b.body.foldlM (fun (s : BodyS) op => aliasStepL s.1 s.2.old s.2.loc s.2.imml op)
          (([], ⟨g.old, rp.2, imms⟩) : BodyS) with
      | none => rfl
      | some rb =>
        simp only [Option.map_some, Option.bind_some]
        rw [finL_eq _ _ _ hd]
        rfl

/-- **One block of the link model is the restated function's**, on blocks with no `%lti`, old and new. -/
theorem aliasBlockL_eq (nargs : Nat) (bl : TreapMap mugF Blob) (hbl : Opt.NoLti bl) (hbd : DoxNe bl)
    (g : AGenL) (hn : Opt.NoLti g.new) (o : Nat) :
    aliasBlockL nargs bl g o = aliasBlockT (joinInfoT joinRegT) joinImmsT nargs bl g o := by
  unfold aliasBlockL aliasBlockT
  cases hpre : preOf g.rev o with
  | nil =>
    by_cases ho : o = 0
    · subst ho
      unfold aliasBlockP
      simp only [ite_true, ne_eq, not_true_eq_false, and_false, ite_false, entryLoopT_run, Option.bind_some]
      show _ = ((aliasStartImmsT (M := FinMap) joinImmsT g.imms []).bind _)
      show _ = (HoonMap.get bl 0).bind _
      refine Option.bind_congr fun b hb => ?_
      exact aliasLiveL_eq g hn 0 b (hbd 0 b hb) [] _ _
    · unfold aliasBlockP
      simp only [ho, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
      cases hb : HoonMap.get bl o with
      | none => rfl
      | some b => rw [Option.map_some, Option.map_some, getJmpsH_eq b.fin (hbl o b hb)]
  | cons p t =>
    unfold aliasBlockP
    simp only [reduceCtorEq, false_and, ite_false]
    rw [← aliasStartL_eq g o p t]
    cases HoonMap.get g.info p with
    | none => rfl
    | some i0 =>
      simp only [Option.bind_some]
      cases t.foldlM (fun acc o1 => jiStepT g.info acc o1) i0 with
      | none => rfl
      | some inf0 =>
        simp only [Option.bind_some]
        cases refineL g o p inf0 t with
        | none => rfl
        | some inf =>
          simp only [Option.bind_some]
          show _ = ((HoonMap.get g.imms p).bind fun m0 =>
            t.foldlM (fun acc o1 => jmStepT g.imms acc o1) m0).bind _
          cases HoonMap.get g.imms p with
          | none => rfl
          | some m0 =>
            simp only [Option.bind_some]
            cases t.foldlM (fun acc o1 => jmStepT g.imms acc o1) m0 with
            | none => rfl
            | some imms =>
              simp only [Option.bind_some]
              refine Option.bind_congr fun b hb => ?_
              exact aliasLiveL_eq g hn o b (hbd o b hb) (p :: t) inf imms

/-! ## The walk keeps `NoLti` of the new blocks -/

theorem aliasFinT_new (g : AGenL) (o : Nat) (fin : Termin) (rf : Termin × AGenL) (h : aliasFinT g o fin = some rf) :
    rf.2.new = g.new ∧ rf.2.info = g.info ∧ rf.2.imms = g.imms := by
  unfold aliasFinT at h
  cases hb : aliasFinB g.old g.infoLocal g.rev g.folded o fin with
  | none => rw [hb] at h; cases h
  | some r => rw [hb] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-- The end is `%lti`. -/
def aliasIsLti : Termin → Bool
  | Termin.lti _ _ _ _ => true
  | _ => false

/-- The end of the link model returns `%lti` exactly from `%lti`. -/
theorem finL_lti (g : AGenL) (o : Nat) (fin : Termin) (rf : Termin × AGenL) (h : finL g o fin = some rf) :
    aliasIsLti rf.1 = aliasIsLti fin := by
  cases fin with
  | clq s1 z1 o1 =>
    revert h
    simp only [finL]
    repeat' split
    all_goals intro h
    all_goals first
      | cases h
      | (obtain ⟨ic, -, h⟩ := Option.bind_eq_some_iff.1 h
         revert h
         repeat' split
         all_goals (intro h; cases h; rfl))
  | eqq l r z1 o1 =>
    revert h
    simp only [finL]
    repeat' split
    all_goals intro h
    all_goals first
      | (cases h; rfl)
      | cases h
  | brn s1 z1 o1 =>
    revert h
    simp only [finL]
    repeat' split
    all_goals intro h
    all_goals first
      | cases h
      | (obtain ⟨ic, -, h⟩ := Option.bind_eq_some_iff.1 h
         revert h
         repeat' split
         all_goals (intro h; cases h; rfl))
  | brz s1 z1 o1 =>
    revert h
    simp only [finL]
    repeat' split
    all_goals intro h
    all_goals first
      | cases h
      | (obtain ⟨ic, -, h⟩ := Option.bind_eq_some_iff.1 h
         revert h
         repeat' split
         all_goals (intro h; cases h; rfl))
  | hop t => cases h; rfl
  | jmp a v => cases h; rfl
  | jmf a v n1 => cases h; rfl
  | jsp a s1 => cases h; rfl
  | jsf a s1 n1 => cases h; rfl
  | don s1 => cases h; rfl
  | dox v n1 => cases v <;> (cases h; try rfl)
  | bom b => cases h; rfl
  | lti n1 s1 z1 o1 => cases h; rfl

/-- The end of the link model returns `%lti` only from `%lti`. -/
theorem finL_nolti (g : AGenL) (o : Nat) (fin : Termin) (rf : Termin × AGenL) (h : finL g o fin = some rf)
    (hf : ∀ n s z o', fin ≠ Termin.lti n s z o') : ∀ n s z o', rf.1 ≠ Termin.lti n s z o' := by
  intro n s z o' e
  have hl := finL_lti g o fin rf h
  rw [e] at hl
  cases fin with
  | lti n1 s1 z1 o1 => exact hf _ _ _ _ rfl
  | _ => cases hl

theorem aliasNoLti_put {m : TreapMap mugF Blob} (hm : Opt.NoLti m) (o : Nat) (b : Blob)
    (hb : ∀ n s z o', b.fin ≠ Termin.lti n s z o') : Opt.NoLti (HoonMap.put m o b) := by
  intro k b' hk
  rw [HoonMap.get_put] at hk
  by_cases e : k = o
  · rw [ite_eq_left e] at hk; cases hk; exact hb
  · rw [ite_eq_right e] at hk; exact hm k b' hk

theorem aliasLiveL_nolti (bl : TreapMap mugF Blob) (hbl : Opt.NoLti bl) (g : AGenL) (hn : Opt.NoLti g.new)
    (o : Nat) (b : Blob) (hb : HoonMap.get bl o = some b) (pre : List Nat)
    (inf : TreapMap mugF (InfoRegT FinMap)) (imms : FinMap Noun (FinMap Nat Unit)) (g' : AGenL)
    (h : aliasLiveL g o b pre inf imms = some g') : Opt.NoLti g'.new := by
  unfold aliasLiveL at h
  obtain ⟨es, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rp, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rb, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rf, hrf, h⟩ := Option.map_eq_some_iff.1 h
  subst h
  have hnew := (aliasFinT_new _ o b.fin rf ((finL_eq _ o b.fin fun n e => by rw [e] at hrf; cases hrf) ▸ hrf)).1
  show Opt.NoLti (HoonMap.put rf.2.new o _)
  refine aliasNoLti_put ?_ o _ (finL_nolti _ o b.fin rf hrf (hbl o b hb))
  rw [hnew]; exact hn

/-- **One block keeps `NoLti` of the new blocks.** -/
theorem aliasBlockL_nolti (nargs : Nat) (bl : TreapMap mugF Blob) (hbl : Opt.NoLti bl) (g : AGenL)
    (hn : Opt.NoLti g.new) (o : Nat) (g' : AGenL) (h : aliasBlockL nargs bl g o = some g') :
    Opt.NoLti g'.new := by
  unfold aliasBlockL at h
  generalize preOf g.rev o = pre at h
  cases pre with
  | nil =>
    simp only [aliasBlockP] at h
    by_cases ho : o = 0
    · rw [ite_eq_left ho] at h
      obtain ⟨inf, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
      exact aliasLiveL_nolti bl hbl g hn o b hb [] inf _ g' h
    · rw [ite_eq_right ho] at h
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
      subst h; exact hn
  | cons p t =>
    simp only [aliasBlockP] at h
    obtain ⟨i0, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨inf0, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨inf, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m0, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    exact aliasLiveL_nolti bl hbl g hn o b hb (p :: t) inf imms g' h

/-! ## The walk and the gate -/

/-- **The walk of the link model is the restated function's walk**, on blocks with no `%lti`, from a state whose new
blocks have none. -/
theorem aliasWalkL_eq (nargs : Nat) (bl : TreapMap mugF Blob) (hbl : Opt.NoLti bl)
    (hbd : DoxNe bl) : ∀ (topo : List Nat) (g : AGenL), Opt.NoLti g.new →
      aliasWalkL nargs bl topo g =
        (aliasWalkT (joinInfoT joinRegT) joinImmsT nargs bl topo g).map fun g => (g.folded, g.new)
  | [], g, _ => rfl
  | o :: topo, g, hn => by
    unfold aliasWalkL aliasWalkT
    rw [← aliasBlockL_eq nargs bl hbl hbd g hn o]
    cases hb : aliasBlockL nargs bl g o with
    | none => rfl
    | some g' =>
      simp only [Option.bind_some]
      exact aliasWalkL_eq nargs bl hbl hbd topo g' (aliasBlockL_nolti nargs bl hbl g hn o g' hb)

section top

attribute [local instance] SkaModel.Ana.tkeyNat

/-- **The link model of `+alias` IS the driver's pass**, on blocks with no `%lti` and no `%dox` of an empty list. -/
theorem aliasL_eq (sfuel nargs : Nat) (bl : TreapMap mugF Blob) (rev : TreapMap mugF (List Nat))
    (topo : List Nat) (h : Opt.NoLti bl) (hd : DoxNe bl) :
    aliasL nargs bl rev topo = (Total.passesH sfuel).alias nargs bl rev topo := by
  have hw := aliasWalkL_eq nargs bl h hd topo (aliasInitT rev) (by
    intro o b hb
    have : HoonMap.get (HoonMap.empty : TreapMap mugF Blob) o = some b := hb
    rw [HoonMap.get_empty] at this
    cases this)
  have hp := aliasT_eq_pill nargs bl rev topo
  show aliasWalkL nargs bl topo (aliasInitT rev) = Opt.aliasM Total.pickH nargs bl rev topo
  rw [hw, Total.pickH_eq_pickR]
  exact hp

end top

end Link
end Formalization
