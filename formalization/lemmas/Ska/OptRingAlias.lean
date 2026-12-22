import lemmas.Ska.OptRingBase
import lemmas.Ska.OptAliasBack
import lemmas.Ska.OptTrim

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` and the rings: `+alias` and `+trim-trace-hints` (track O1)

`aliasM_re`: **`+alias` does NOT read the rings and does not read uniformity.**  Its walk reads
registers and facts about them, renames the registers of every op it keeps (`aliasOp`: a ring op
`%caf a v d n` is kept as `%caf a (v renamed) d n`), folds a two-way end from the facts of its
test register, and never compares two ops or two blocks.  (The docstring of `Glue.OptRing` names
`+alias` as the pass uniformity protects: it is `+remove-useless-branching`,
`OptRingBranch.lean`.)

`trimTraceHints_re`: the pass reads the trace-hint ops (`traceKey`), whether an op can crash
(`notCrashing`: a call can, with or without a ring) and whether an end is quiet; it drops hint
ops only.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Comp

variable {rg : Bell → Option Ring} {Map : Type → Type} [HoonMap Map]

/-! ## `+alias` -/

theorem reP_renameP (f : Nat → Nat) (p : Pole) : reP rg (renameP f p) = renameP f (reP rg p) := by
  cases p <;> first | rfl | (simp only [reP, renameP]; generalize rg _ = o; cases o <;> rfl)

/-- **One op**: the op kept is the re-ringed op kept, the state is the same.  The op kept is the
op before with its reads renamed (`aop_rename`), and renaming commutes with re-ringing. -/
theorem aliasOp_re (pick : List Nat → Nat) (st : ABody) (p : Pole) :
    aliasOp pick st (reP rg p) = (aliasOp pick st p).map fun r => (r.1.map (reP rg), r.2) := by
  have key : reP rg p = p →
      aliasOp pick st p = (aliasOp pick st p).map fun r => (r.1.map (reP rg), r.2) := by
    intro hp
    cases h : aliasOp pick st p with
    | none => rfl
    | some r =>
      obtain ⟨q, st2⟩ := r
      cases q with
      | none => rfl
      | some op' =>
        have e := aop_rename h
        subst e
        show _ = some (some (reP rg (renameP st.old p)), st2)
        rw [reP_renameP, hp]
  cases p with
  | cal a v d => cases hr : rg a <;> simp [reP, calR, hr, aliasOp]
  | caf a v d n => cases hr : rg a <;> simp [reP, calR, hr, aliasOp]
  | csl a s d => cases hr : rg a <;> simp [reP, cslR, hr, aliasOp]
  | csf a s d n => cases hr : rg a <;> simp [reP, cslR, hr, aliasOp]
  | _ => exact key rfl

theorem aliasBody_re (pick : List Nat → Nat) : ∀ (l : List Pole) (st : ABody),
    aliasBody pick (l.map (reP rg)) st = (aliasBody pick l st).map fun r => (r.1.map (reP rg), r.2)
  | [], _ => rfl
  | op :: l, st => by
    simp only [List.map_cons, aliasBody, aliasOp_re]
    cases aliasOp pick st op with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some, aliasBody_re pick l]
      cases aliasBody pick l r.2 with
      | none => rfl
      | some r2 =>
        obtain ⟨q, st1⟩ := r
        cases q <;> simp

/-- **The end**: the new end is the re-ringed new end. -/
theorem aliasFin_re (old : Nat → Nat) (loc : AInfo) (rev : Nat → List Nat) (f : Bool) (o : Nat) (t : Termin) :
    aliasFin old loc rev f o (reT rg t) = (aliasFin old loc rev f o t).map fun r => (reT rg r.1, r.2) := by
  cases t with
  | jmp a v => cases hr : rg a <;> simp [reT, jmpR, hr, aliasFin]
  | jmf a v n => cases hr : rg a <;> simp [reT, jmpR, hr, aliasFin]
  | jsp a s => cases hr : rg a <;> simp [reT, jspR, hr, aliasFin]
  | jsf a s n => cases hr : rg a <;> simp [reT, jspR, hr, aliasFin]
  | hop t => rfl
  | don s => rfl
  | bom b => rfl
  | lti n s z o' => rfl
  | eqq l r z o' =>
    show aliasFin old loc rev f o (Termin.eqq l r z o') = _
    simp only [aliasFin]
    (repeat' split) <;> rfl
  | clq s z o' =>
    show aliasFin old loc rev f o (Termin.clq s z o') = _
    simp only [aliasFin]
    split
    · rfl
    · generalize loc (old s) = x
      cases x with
      | none => rfl
      | some ic => simp only [Option.map_some]; (repeat' split) <;> rfl
  | brn s z o' =>
    show aliasFin old loc rev f o (Termin.brn s z o') = _
    simp only [aliasFin]
    split
    · rfl
    · generalize loc (old s) = x
      cases x with
      | none => rfl
      | some ic => simp only [Option.map_some]; (repeat' split) <;> rfl
  | brz s z o' =>
    show aliasFin old loc rev f o (Termin.brz s z o') = _
    simp only [aliasFin]
    split
    · rfl
    · generalize loc (old s) = x
      cases x with
      | none => rfl
      | some ic => simp only [Option.map_some]; (repeat' split) <;> rfl

section Walk

variable {new' : Map Blob}

theorem aliasStart_re (g : AGen Map) (hn : MR rg g.new new') (o : Nat) (pre : List Nat) :
    aliasStart { g with new := new' } o pre = aliasStart g o pre := by
  cases pre with
  | nil => rfl
  | cons p t =>
    simp only [aliasStart]
    refine congrArg (Option.bind _) (funext fun i0 => ?_)
    refine congrArg (Option.bind _) (funext fun info => ?_)
    split
    · rfl
    · rw [hn p]
      cases HoonMap.get g.new p with
      | none => rfl
      | some pb =>
        obtain ⟨par, body, fin⟩ := pb
        cases fin with
        | jmp a v => cases hr : rg a <;> simp [reB, reT, jmpR, hr]
        | jmf a v n => cases hr : rg a <;> simp [reB, reT, jmpR, hr]
        | jsp a s => cases hr : rg a <;> simp [reB, reT, jspR, hr]
        | jsf a s n => cases hr : rg a <;> simp [reB, reT, jspR, hr]
        | _ => rfl

theorem aliasEdges_re (g : AGen Map) (hn : MR rg g.new new') (o : Nat) (pre : List Nat) :
    aliasEdges { g with new := new' } o pre = aliasEdges g o pre := by
  unfold aliasEdges
  have e : (fun p => (HoonMap.get new' p).map fun pb =>
      (getJmps pb.fin).filterMap fun j => if j.there = o then some (p, j.args) else none) =
      fun p => (HoonMap.get g.new p).map fun pb =>
        (getJmps pb.fin).filterMap fun j => if j.there = o then some (p, j.args) else none := by
    funext p
    rw [hn p]
    cases HoonMap.get g.new p with
    | none => rfl
    | some pb => simp only [Option.map_some, reB_fin, getJmps_reT]
  exact congrArg (fun F => (pre.mapM F).map List.flatten) e

theorem aliasPars_re (g : AGen Map) : ∀ (ps : List Nat) (edges : List (Nat × List (Option Nat))) (loc : AInfo),
    aliasPars { g with new := new' } ps edges loc = aliasPars g ps edges loc
  | [], _, _ => rfl
  | x :: ps, edges, loc => by
    have e : aliasIn { g with new := new' } = aliasIn g := by
      funext x
      obtain ⟨p, args⟩ := x
      rcases args with _ | ⟨a, t⟩
      · rfl
      · cases a <;> rfl
    simp only [aliasPars, e, aliasPars_re g ps]

/-- **One block of the walk.** -/
theorem aliasBlock_re (pick : List Nat → Nat) (nargs : Nat) {bl bl' : Map Blob} (h : MR rg bl bl')
    {g g1 : AGen Map} (hn : MR rg g.new new') (o : Nat) (hb : aliasBlock pick nargs bl g o = some g1) :
    ∃ new1, aliasBlock pick nargs bl' { g with new := new' } o = some { g1 with new := new1 } ∧
      MR rg g1.new new1 := by
  unfold aliasBlock at hb ⊢
  simp only [] at hb ⊢
  by_cases hc : g.rev o = [] ∧ o ≠ 0
  · rw [if_pos hc] at hb ⊢
    obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [h o, hb0]
    exact ⟨new', by simp only [Option.map_some, reB_fin, getJmps_reT], hn⟩
  · rw [if_neg hc] at hb ⊢
    obtain ⟨info, h1, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨imms, h2, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨b, h3, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨edges, h4, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨loc0, h5, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨rb, h6, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨rf, h7, rfl⟩ := Option.map_eq_some_iff.1 hb
    have e1 : (if g.rev o = [] then some (entryInfo nargs) else aliasStart { g with new := new' } o (g.rev o)) =
        some info := by rw [aliasStart_re g hn]; exact h1
    have e2 : aliasStartImms { g with new := new' } (g.rev o) = some imms := h2
    have e6 := aliasBody_re (rg := rg) pick b.body { old := g.old, loc := loc0, imml := imms }
    rw [h6, Option.map_some] at e6
    have e7 := aliasFin_re (rg := rg) rb.2.old rb.2.loc g.rev g.folded o b.fin
    rw [h7, Option.map_some] at e7
    refine ⟨HoonMap.put new' o (reB rg { par := b.par, body := rb.1, fin := rf.1 }), ?_, mr_put hn o _⟩
    rw [e1, e2, h o, h3]
    simp only [Option.map_some, Option.bind_some, aliasEdges_re g hn, h4, aliasPars_re, reB_par, h5, reB_body,
      e6, reB_fin, e7]
    rfl

theorem aliasWalk_re (pick : List Nat → Nat) (nargs : Nat) {bl bl' : Map Blob} (h : MR rg bl bl') :
    ∀ (topo : List Nat) (g g1 : AGen Map) (new' : Map Blob), MR rg g.new new' →
      aliasWalk pick nargs bl topo g = some g1 →
      ∃ new1, aliasWalk pick nargs bl' topo { g with new := new' } = some { g1 with new := new1 } ∧
        MR rg g1.new new1
  | [], g, g1, new', hn, hw => by
    cases hw
    exact ⟨new', rfl, hn⟩
  | o :: topo, g, g1, new', hn, hw => by
    simp only [aliasWalk] at hw ⊢
    obtain ⟨g2, h2, hw⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨new2, e2, hn2⟩ := aliasBlock_re pick nargs h hn o h2
    rw [e2, Option.bind_some]
    exact aliasWalk_re pick nargs h topo g2 g1 new2 hn2 hw

end Walk

/-- **`+alias` commutes with re-ringing** (no uniformity asked). -/
theorem aliasM_re (pick : List Nat → Nat) (nargs : Nat) {bl bl' : Map Blob} (h : MR rg bl bl')
    (rev : Map (List Nat)) (topo : List Nat) {r : Bool × Map Blob} (hr : aliasM pick nargs bl rev topo = some r) :
    ∃ bl2, aliasM pick nargs bl' rev topo = some (r.1, bl2) ∧ MR rg r.2 bl2 := by
  unfold aliasM at hr ⊢
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨new1, e1, hn1⟩ := aliasWalk_re pick nargs h topo _ g HoonMap.empty (mr_empty (rg := rg)) hg
  exact ⟨new1, by rw [e1]; rfl, hn1⟩

/-! ## `+trim-trace-hints` -/

@[simp] theorem traceKey_reP (p : Pole) : traceKey (reP rg p) = traceKey p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

@[simp] theorem notCrashing_reP (p : Pole) : notCrashing (reP rg p) = notCrashing p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

@[simp] theorem finQuiet_reT (t : Termin) : finQuiet (reT rg t) = finQuiet t := by
  cases t <;> first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)

theorem trimBody_re : ∀ (l : List Pole) (opn : Cnt) (uns : Uns),
    trimBody (l.map (reP rg)) opn uns = trimBody l opn uns
  | [], _, _ => rfl
  | op :: l, opn, uns => by
    simp only [List.map_cons, trimBody, traceKey_reP, notCrashing_reP, trimBody_re l]

theorem trimWalk_re {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) :
    ∀ (topo : List Nat) (out : Map Cnt) (uns : Uns), trimWalk bl' rev topo out uns = trimWalk bl rev topo out uns
  | [], _, _ => rfl
  | o :: topo, out, uns => by
    simp only [trimWalk, h o]
    cases HoonMap.get bl o with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.bind_some, reB_body, reB_fin, trimBody_re, finQuiet_reT]
      exact trimWalk_re h rev topo _ _

theorem trimOpened_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') :
    trimOpened bl' = trimOpened bl := by
  unfold trimOpened
  rw [mr_keys KC h]
  refine congrArg (fun F => (MapKeys.keys bl).foldl F []) (funext fun acc => funext fun o => ?_)
  rw [h o]
  cases HoonMap.get bl o with
  | none => rfl
  | some b => simp only [Option.map_some, reB_body, List.foldl_map, traceKey_reP]

theorem trimDrop_re (uns : Uns) (opened : List TKey) (op : Pole) :
    trimDrop uns opened (reP rg op) = trimDrop uns opened op := by
  simp only [trimDrop, traceKey_reP]

/-- A `foldl` carries a relation of the two accumulators that each step carries. -/
theorem foldl_step_rel {α α' β : Type} (R : α → α' → Prop) (G : α → β → α) (G' : α' → β → α')
    (hstep : ∀ o a a', R a a' → R (G a o) (G' a' o)) :
    ∀ (ks : List β) (a : α) (a' : α'), R a a' → R (ks.foldl G a) (ks.foldl G' a')
  | [], _, _, ha => ha
  | o :: ks, a, a', ha => foldl_step_rel R G G' hstep ks _ _ (hstep o a a' ha)

theorem trimRun_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (uns : Uns)
    (opened : List TKey) : MR rg (trimRun bl uns opened) (trimRun bl' uns opened) := by
  unfold trimRun
  rw [mr_keys KC h]
  refine foldl_step_rel (MR rg) _ _ (fun o a a' ha => ?_) (MapKeys.keys bl) bl bl' h
  rw [h o]
  cases HoonMap.get bl o with
  | none => exact ha
  | some b =>
    have e : ((b.body.map (reP rg)).filter fun op => !trimDrop uns opened op) =
        (b.body.filter fun op => !trimDrop uns opened op).map (reP rg) := by
      rw [List.filter_map]
      refine congrArg (List.map (reP rg)) (List.filter_congr fun x _ => ?_)
      simp only [Function.comp, trimDrop_re]
    simp only [Option.map_some, reB_body, e]
    exact mr_put ha o _

/-- **`+trim-trace-hints` commutes with re-ringing.** -/
theorem trimTraceHints_re [MapKeys Map] (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl')
    (topo : List Nat) (rev : Map (List Nat)) {r : Map Blob} (hr : trimTraceHints bl topo rev = some r) :
    ∃ r', trimTraceHints bl' topo rev = some r' ∧ MR rg r r' := by
  unfold trimTraceHints at hr ⊢
  obtain ⟨uns, hu, rfl⟩ := Option.map_eq_some_iff.1 hr
  rw [trimWalk_re h, hu, trimOpened_re KC h]
  exact ⟨_, rfl, trimRun_re KC h uns _⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.aliasOp_re
#check @Formalization.SkaModel.Opt.aliasFin_re
#check @Formalization.SkaModel.Opt.aliasM_re
#check @Formalization.SkaModel.Opt.trimTraceHints_re
