import lemmas.Ska.OptRingBranch
import lemmas.Ska.OptSwitch

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` and the rings: `+switch-chains` (track O1)

`switchChains_re`: **`+switch-chains` does not read the rings.**  Its readers (`testOf`,
`chainOf`, `plainOf`, `plainsOf`) look at two-way ends (`%clq`, `%eqq`), at `%hed` and `%imm`
ops, at parameters, at whether a body is empty or one `%imm`, and at counts of register
mentions (`usesOf`): each is the same on a block and on the block re-ringed.  Its writers
(`stree`, `switchTag`, `switchPlain`) put new blocks made of `%imm`, `%hed`, `%eqq`, `%lti`
(no call), and one old block with its end replaced (`switchTag`) or with `%imm` ops dropped from
its body (`switchPlain`): the filter reads no ring.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Comp

variable {rg : Bell → Option Ring} {Map : Type → Type} [HoonMap Map] [MapKeys Map]

@[simp] theorem reT_clq (s : Nat) (z o : Jmp) : reT rg (Termin.clq s z o) = Termin.clq s z o := rfl
@[simp] theorem reT_eqq (l r : Nat) (z o : Jmp) : reT rg (Termin.eqq l r z o) = Termin.eqq l r z o := rfl

/-! ## The readers -/

theorem blobMentions_re (b : Blob) : blobMentions (reB rg b) = blobMentions b := by
  simp only [blobMentions, reB_par, reB_fin, reB_body, finRegs_reT, flatRegs_re]

theorem usesOf_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (r : Nat) :
    usesOf bl' r = usesOf bl r := by
  have e : (fun o => ((HoonMap.get bl' o).map blobMentions).getD []) =
      fun o => ((HoonMap.get bl o).map blobMentions).getD [] := by
    funext o
    rw [h o]
    cases HoonMap.get bl o with
    | none => rfl
    | some b => exact blobMentions_re b
  unfold usesOf
  rw [mr_keys KC h, e]

theorem nexOf_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') : nexOf bl' = nexOf bl := by
  unfold nexOf
  rw [mr_keys KC h]

/-- The `%hed` an op is. -/
def asHed : Pole → Option (Nat × Nat)
  | Pole.hed s d => some (s, d)
  | _ => none

/-- The `%imm` an op is. -/
def asImm : Pole → Option (Noun × Nat)
  | Pole.imm n d => some (n, d)
  | _ => none

theorem asHed_re (p : Pole) : asHed (reP rg p) = asHed p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

theorem asImm_re (p : Pole) : asImm (reP rg p) = asImm p := by
  cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)

theorem hedOf2_eq (i0 i1 : Pole) : hedOf2 i0 i1 = (asHed i0).orElse fun _ => asHed i1 := by
  cases i0 <;> first | rfl | (cases i1 <;> rfl)

theorem immOf2_eq (i0 i1 : Pole) : immOf2 i0 i1 = (asImm i0).orElse fun _ => asImm i1 := by
  cases i0 <;> first | rfl | (cases i1 <;> rfl)

theorem hedOf2_re (i0 i1 : Pole) : hedOf2 (reP rg i0) (reP rg i1) = hedOf2 i0 i1 := by
  rw [hedOf2_eq, hedOf2_eq, asHed_re, asHed_re]

theorem immOf2_re (i0 i1 : Pole) : immOf2 (reP rg i0) (reP rg i1) = immOf2 i0 i1 := by
  rw [immOf2_eq, immOf2_eq, asImm_re, asImm_re]

theorem testOf_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) (p : Nat) :
    testOf bl' rev p = testOf bl rev p := by
  unfold testOf
  rw [h p]
  cases HoonMap.get bl p with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.bind_some, reB_fin]
    generalize b.fin = fin
    cases fin with
    | clq s z o' =>
      obtain ⟨za, y⟩ := z
      obtain ⟨oa, n⟩ := o'
      cases za with
      | cons _ _ => rfl
      | nil =>
        cases oa with
        | cons _ _ => rfl
        | nil =>
          simp only [reT_clq]
          split
          · rfl
          · rw [h y]
            cases HoonMap.get bl y with
            | none => rfl
            | some yb =>
              simp only [Option.map_some, Option.bind_some, reB_fin, reB_body]
              by_cases hc : yb.par ≠ []
              · rw [if_pos (show (reB rg yb).par ≠ [] from hc), if_pos hc]
              · rw [if_neg (show ¬ (reB rg yb).par ≠ [] from hc), if_neg hc]
                generalize yb.fin = yfin
                cases yfin with
                | eqq l r z2 o2 =>
                  obtain ⟨za, hit⟩ := z2
                  obtain ⟨oa, n'⟩ := o2
                  cases za with
                  | cons _ _ => rfl
                  | nil =>
                    cases oa with
                    | cons _ _ => rfl
                    | nil =>
                      simp only [reT_eqq]
                      by_cases hn : n ≠ n'
                      · simp only [if_pos hn]
                      · simp only [if_neg hn]
                        generalize yb.body = ybody
                        match ybody with
                        | [] => rfl
                        | [_] => rfl
                        | [i0, i1] =>
                          simp only [List.map_cons, List.map_nil, hedOf2_re, immOf2_re, usesOf_re KC h]
                        | _ :: _ :: _ :: _ => rfl
                | _ => first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)
    | _ => first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)

theorem chainOf_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) :
    ∀ (n p : Nat), chainOf bl' rev n p = chainOf bl rev n p
  | 0, _ => rfl
  | n + 1, p => by
    simp only [chainOf, testOf_re KC h, chainOf_re KC h rev n]
    cases testOf bl rev p with
    | none => rfl
    | some t =>
      cases t with
      | none => rfl
      | some t =>
        simp only [Option.bind_some]
        rw [h t.miss]
        cases HoonMap.get bl t.miss with
        | none => rfl
        | some nb =>
          simp only [Option.map_some, Option.bind_some]
          have e : ((reB rg nb).par = [] ∧ (reB rg nb).body = []) ↔ (nb.par = [] ∧ nb.body = []) := by
            simp only [reB_par, reB_body, List.map_eq_nil_iff]
          by_cases hc : nb.par = [] ∧ nb.body = []
          · rw [if_neg (not_not_intro (e.2 hc)), if_neg (not_not_intro hc)]
          · rw [if_pos (mt e.1 hc), if_pos hc]

theorem immInto_re (l r : Nat) : ∀ body : List Pole, immInto l r (body.map (reP rg)) = immInto l r body
  | [] => rfl
  | p :: t => by
    have ih := immInto_re l r t
    cases p with
    | imm n d =>
      show (if d = l ∨ d = r then some (n, d) else immInto l r (t.map (reP rg))) =
        (if d = l ∨ d = r then some (n, d) else immInto l r t)
      rw [ih]
    | cal a v d =>
      show immInto l r (calR (rg a) a v d :: t.map (reP rg)) = _
      generalize rg a = o
      cases o <;> exact ih
    | caf a v d n =>
      show immInto l r (calR (rg a) a v d :: t.map (reP rg)) = _
      generalize rg a = o
      cases o <;> exact ih
    | csl a s d =>
      show immInto l r (cslR (rg a) a s d :: t.map (reP rg)) = _
      generalize rg a = o
      cases o <;> exact ih
    | csf a s d n =>
      show immInto l r (cslR (rg a) a s d :: t.map (reP rg)) = _
      generalize rg a = o
      cases o <;> exact ih
    | _ => exact ih

theorem plainOf_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (p : Nat) :
    plainOf bl' p = plainOf bl p := by
  unfold plainOf
  rw [h p]
  cases HoonMap.get bl p with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.bind_some, reB_fin, reB_body, immInto_re, usesOf_re KC h]
    generalize b.fin = fin
    cases fin <;> first | rfl | (simp only [reT]; generalize rg _ = o; cases o <;> rfl)

theorem plainsOf_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat)) :
    ∀ (n p : Nat), plainsOf bl' rev n p = plainsOf bl rev n p
  | 0, _ => rfl
  | n + 1, p => by
    simp only [plainsOf, plainOf_re KC h, plainsOf_re KC h rev n]
    cases plainOf bl p with
    | none => rfl
    | some t =>
      cases t with
      | none => rfl
      | some t =>
        simp only [Option.bind_some]
        rw [h t.miss]
        cases HoonMap.get bl t.miss with
        | none => rfl
        | some nb =>
          simp only [Option.map_some, Option.bind_some, reB_body]
          by_cases hc : nb.par ≠ []
          · rw [if_pos (show (reB rg nb).par ≠ [] from hc), if_pos hc]
          · rw [if_neg (show ¬ (reB rg nb).par ≠ [] from hc), if_neg hc]
            generalize nb.body = body
            match body with
            | [] => rfl
            | q :: tl =>
              cases q <;> first
                | rfl
                | (cases tl <;> rfl)
                | (simp only [List.map_cons, reP]; generalize rg _ = o; cases o <;> rfl)

/-! ## The writers -/

theorem mr_foldl_del : ∀ (l : List Nat) {out out2 : Map Blob}, MR rg out out2 →
    MR rg (l.foldl HoonMap.del out) (l.foldl HoonMap.del out2)
  | [], _, _, h => h
  | k :: l, _, _, h => mr_foldl_del l (mr_del h k)

theorem reB_mk_plain {par : List Nat} {body : List Pole} {fin : Termin} (h1 : body.map (reP rg) = body)
    (h2 : reT rg fin = fin) : reB rg ⟨par, body, fin⟩ = ⟨par, body, fin⟩ := by
  show (⟨par, body.map (reP rg), reT rg fin⟩ : Blob) = _
  rw [h1, h2]

theorem mr_put_plain {bl bl' : Map Blob} (h : MR rg bl bl') (k : Nat) (b : Blob) (hb : reB rg b = b) :
    MR rg (HoonMap.put bl k b) (HoonMap.put bl' k b) := by
  have e := mr_put h k b
  rwa [hb] at e

/-- **`tree`**: the same root and labels, the new blocks have no call. -/
theorem stree_re (d mis : Nat) : ∀ (n : Nat) (cas : List SCase) (ids : List Nat) (out out2 : Map Blob)
    (r : List Pole × Termin × List Nat × Map Blob), MR rg out out2 → stree d mis n cas ids out = some r →
    ∃ out2', stree d mis n cas ids out2 = some (r.1, r.2.1, r.2.2.1, out2') ∧ MR rg r.2.2.2 out2' ∧
      r.1.map (reP rg) = r.1 ∧ reT rg r.2.1 = r.2.1
  | 0, _, _, _, _, _, _, hr => by simp [stree] at hr
  | _ + 1, [], _, _, _, _, _, hr => by simp [stree] at hr
  | n + 1, [x], ids, out, out2, r, h, hr => by
    simp only [stree, Option.some.injEq] at hr
    subst hr
    exact ⟨out2, by simp only [stree], h, rfl, rfl⟩
  | n + 1, x :: y :: rest, ids, out, out2, r, h, hr => by
    simp only [stree] at hr ⊢
    generalize List.drop ((x :: y :: rest).length / 2) (x :: y :: rest) = hi at hr ⊢
    generalize List.take ((x :: y :: rest).length / 2) (x :: y :: rest) = lo at hr ⊢
    cases hi with
    | nil => simp at hr
    | cons hh tl =>
      cases ids with
      | nil => simp at hr
      | cons lid ids1 =>
        cases ids1 with
        | nil => simp at hr
        | cons rid rest' =>
          dsimp only at hr ⊢
          obtain ⟨⟨lb, lf, lids, lout⟩, e1, hr⟩ := Option.bind_eq_some_iff.1 hr
          dsimp only at hr
          obtain ⟨⟨rb, rf, rids, rout⟩, e2, hr⟩ := Option.map_eq_some_iff.1 hr
          dsimp only at hr
          subst hr
          obtain ⟨lout2, f1, m1, p1, q1⟩ := stree_re d mis n lo rest' out out2 _ h e1
          have f1' : stree d mis n lo rest' out2 = some (lb, lf, lids, lout2) := f1
          obtain ⟨rout2, f2, m2, p2, q2⟩ := stree_re d mis n (hh :: tl) lids _ _ _
            (mr_put_plain m1 lid ⟨[], lb, lf⟩ (reB_mk_plain p1 q1)) e2
          have f2' : stree d mis n (hh :: tl) lids (HoonMap.put lout2 lid ⟨[], lb, lf⟩) =
            some (rb, rf, rids, rout2) := f2
          refine ⟨_, ?_, mr_put_plain m2 rid ⟨[], rb, rf⟩ (reB_mk_plain p2 q2), rfl, rfl⟩
          rw [f1', Option.bind_some]
          dsimp only
          rw [f2', Option.map_some]

theorem switchTag_re {bl bl' out out2 : Map Blob} (h : MR rg bl bl') (ho : MR rg out out2) (fuel o : Nat)
    (cs : List STest) (done : List Nat) {r : Map Blob × List Nat}
    (hr : switchTag bl out fuel o cs done = some r) :
    ∃ out2', switchTag bl' out2 fuel o cs done = some (out2', r.2) ∧ MR rg r.1 out2' := by
  cases cs with
  | nil => simp [switchTag] at hr
  | cons t0 tl =>
    simp only [switchTag] at hr
    obtain ⟨cas, e0, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨⟨nb, nf, x, nout⟩, e1, hr⟩ := Option.bind_eq_some_iff.1 hr
    dsimp only at hr
    obtain ⟨b, e2, hr⟩ := Option.map_eq_some_iff.1 hr
    subst hr
    obtain ⟨nout2, f1, m1, p1, q1⟩ := stree_re _ _ fuel cas _ _ _ _ (mr_foldl_del _ ho) e1
    have f1' : stree _ _ fuel cas _ _ = some (nb, nf, x, nout2) := f1
    have pb : (Pole.hed t0.s t0.d :: nb).map (reP rg) = Pole.hed t0.s t0.d :: nb := by
      rw [List.map_cons, p1]
      rfl
    refine ⟨_, ?_, mr_put (mr_put_plain m1 t0.y ⟨[], Pole.hed t0.s t0.d :: nb, nf⟩ (reB_mk_plain pb q1)) o _⟩
    first
      | (simp only [switchTag, e0, f1', h o, e2, Option.bind_some, Option.map_some]; done)
      | (simp only [switchTag, e0, f1', h o, e2, Option.bind_some, Option.map_some]; rfl)

theorem reB_filter (pred : Pole → Bool) (hp : ∀ p, pred (reP rg p) = pred p) (b : Blob) (nb : List Pole)
    (nf : Termin) (p1 : nb.map (reP rg) = nb) (q1 : reT rg nf = nf) :
    (⟨(reB rg b).par, (reB rg b).body.filter pred ++ nb, nf⟩ : Blob) =
      reB rg ⟨b.par, b.body.filter pred ++ nb, nf⟩ := by
  have e : (pred ∘ reP rg) = pred := funext hp
  show (⟨b.par, (b.body.map (reP rg)).filter pred ++ nb, nf⟩ : Blob) =
    ⟨b.par, (b.body.filter pred ++ nb).map (reP rg), reT rg nf⟩
  rw [List.map_append, p1, q1, List.filter_map, e]

theorem switchPlain_re {bl bl' out out2 : Map Blob} (h : MR rg bl bl') (ho : MR rg out out2) (fuel o : Nat)
    (ps : List (Nat × SPlain)) (done : List Nat) (nex : Nat) {r : Map Blob × List Nat × Nat}
    (hr : switchPlain bl out fuel o ps done nex = some r) :
    ∃ out2', switchPlain bl' out2 fuel o ps done nex = some (out2', r.2) ∧ MR rg r.1 out2' := by
  cases ps with
  | nil => simp [switchPlain] at hr
  | cons p0 pl =>
    simp only [switchPlain] at hr
    obtain ⟨cas, e0, hr⟩ := Option.bind_eq_some_iff.1 hr
    generalize hfi : freshIds _ _ _ _ = fi at hr
    obtain ⟨ids, nex2⟩ := fi
    dsimp only at hr
    obtain ⟨⟨nb, nf, x, nout⟩, e1, hr⟩ := Option.bind_eq_some_iff.1 hr
    dsimp only at hr
    obtain ⟨b, e2, hr⟩ := Option.map_eq_some_iff.1 hr
    subst hr
    obtain ⟨nout2, f1, m1, p1, q1⟩ := stree_re _ _ fuel cas ids _ _ _ (mr_foldl_del _ ho) e1
    have f1' : stree _ _ fuel cas ids _ = some (nb, nf, x, nout2) := f1
    refine ⟨_, ?_, mr_put m1 o _⟩
    rw [← reB_filter _ ?hp b nb nf p1 q1]
    case hp =>
      intro p
      cases p <;> first | rfl | (simp only [reP]; generalize rg _ = o; cases o <;> rfl)
    simp only [switchPlain, e0, hfi, f1', h o, e2, Option.bind_some, Option.map_some]

/-! ## The walk and the pass -/

theorem switchWalk_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (rev : Map (List Nat))
    (fuel : Nat) : ∀ (topo : List Nat) (out out2 : Map Blob) (done : List Nat) (nex : Nat) (r : Map Blob),
    MR rg out out2 → switchWalk bl rev fuel topo out done nex = some r →
    ∃ r', switchWalk bl' rev fuel topo out2 done nex = some r' ∧ MR rg r r'
  | [], out, out2, done, nex, r, ho, hr => by
    simp only [switchWalk, Option.some.injEq] at hr
    subst hr
    exact ⟨out2, rfl, ho⟩
  | o :: rest, out, out2, done, nex, r, ho, hr => by
    simp only [switchWalk] at hr ⊢
    simp only [chainOf_re KC h, plainsOf_re KC h]
    by_cases hd : o ∈ done
    · rw [if_pos hd] at hr ⊢
      exact switchWalk_re KC h rev fuel rest out out2 done nex r ho hr
    · rw [if_neg hd] at hr ⊢
      obtain ⟨cs, e1, hr⟩ := Option.bind_eq_some_iff.1 hr
      rw [e1, Option.bind_some]
      by_cases h4 : cs.length ≥ 4
      · rw [if_pos h4] at hr ⊢
        obtain ⟨⟨o1, d1⟩, e2, hr⟩ := Option.bind_eq_some_iff.1 hr
        obtain ⟨o2, f2, m2⟩ := switchTag_re h ho fuel o cs done e2
        rw [f2, Option.bind_some]
        exact switchWalk_re KC h rev fuel rest o1 o2 d1 nex r m2 hr
      · rw [if_neg h4] at hr ⊢
        obtain ⟨ps, e3, hr⟩ := Option.bind_eq_some_iff.1 hr
        rw [e3, Option.bind_some]
        by_cases h5 : ps.length < 4
        · rw [if_pos h5] at hr ⊢
          exact switchWalk_re KC h rev fuel rest out out2 done nex r ho hr
        · rw [if_neg h5] at hr ⊢
          obtain ⟨⟨o1, d1, n1⟩, e4, hr⟩ := Option.bind_eq_some_iff.1 hr
          obtain ⟨o2, f4, m4⟩ := switchPlain_re h ho fuel o ps done nex e4
          rw [f4, Option.bind_some]
          exact switchWalk_re KC h rev fuel rest o1 o2 d1 n1 r m4 hr

/-- **`+switch-chains` commutes with re-ringing.** -/
theorem switchChains_re (KC : KeysCongr Map) {bl bl' : Map Blob} (h : MR rg bl bl') (fuel : Nat) {r : Map Blob}
    (hr : switchChains fuel bl = some r) : ∃ r', switchChains fuel bl' = some r' ∧ MR rg r r' := by
  unfold switchChains at hr ⊢
  obtain ⟨topo, e1, hr⟩ := Option.bind_eq_some_iff.1 hr
  rw [bbTopo_re h fuel, e1, Option.bind_some, revCfg_re KC h, nexOf_re KC h]
  exact switchWalk_re KC h _ fuel topo bl bl' [] _ r h hr

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.testOf_re
#check @Formalization.SkaModel.Opt.stree_re
#check @Formalization.SkaModel.Opt.switchChains_re
#print axioms Formalization.SkaModel.Opt.switchChains_re
