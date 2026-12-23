import lemmas.RunS.RunSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The order of the requests at the labels of one soft call does not matter

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 7.15.  `RunS` takes the requests at the soft labels of
a call in the order of the list.  By (NODES) (`NodesOK`, a clause of `StOK`) the failing tries of requests at
different labels of one call are at different nodes, and by (PIECE) (c) their registers are different, so the
order of the list is not seen.  Executed first: harness H19, rows `sgRev`, `igRev`.

1. `cutAll_apart`: the cut of nouns whose needs name every register once names every register once, and none in
   the need of a failed try.
2. `SoftReqs`: what the law asks of the requests at soft labels.
3. `RunS_perm`: **a run does not tell apart two orders of its requests.**
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- The cut of nouns whose needs name every register once: the registers that receive a noun are named once, and
none is in the need of a failed try. -/
theorem cutAll_apart (sur : NeedOrd) (k : Sock) : ∀ (ts : List Taken) (c : Cut),
    (ts.flatMap fun t => flattenNeed t.ned).Nodup → cutAll sur k ts = some c →
    (c.own.map (·.1)).Nodup ∧ ∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2
  | [], c, _, h => by
    rw [cutAll_nil] at h; cases h
    exact ⟨List.nodup_nil, fun o ho => (by cases ho)⟩
  | a :: rest, c, hnd, h => by
    have hnd' : (flattenNeed a.ned ++ rest.flatMap fun t => flattenNeed t.ned).Nodup := hnd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    rw [show a :: rest = [a] ++ rest from rfl, cutAll_append] at h
    cases ha : cutAll sur k [a] with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hr : cutAll sur k rest with
      | none => rw [ha, hr] at h; cases h
      | some y =>
        rw [ha, hr] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨i1, i2⟩ := cutAll_apart sur k rest y n2 hr
        have yo := cutAll_own_regs hr
        have yt := cutAll_regs hr
        rw [cutAll_one] at ha
        cases hc1 : cutOne sur k a with
        | none => rw [hc1] at ha; cases ha
        | some c0 =>
          rw [hc1] at ha
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          have hsc : softCut sur k a.ned a.v a.node a.pre = some c0 := by
            unfold cutOne at hc1
            split at hc1
            · exact hc1
            · cases hc1
          have ok := softCut_ok sur k a.ned a.v a.node a.pre c0 hsc
          have inR : ∀ {r : Nat}, (∃ tk ∈ rest, r ∈ flattenNeed tk.ned) →
              r ∈ rest.flatMap fun t => flattenNeed t.ned := fun ⟨tk, h1, h2⟩ => List.mem_flatMap.2 ⟨tk, h1, h2⟩
          show (((c0.own ++ []) ++ y.own).map (fun (o : Nat × Noun) => o.1)).Nodup ∧
            ∀ o ∈ (c0.own ++ []) ++ y.own, ∀ t ∈ (c0.tries ++ []) ++ y.tries, o.1 ∉ flattenNeed t.2.2
          rw [List.append_nil, List.append_nil]
          refine ⟨?_, fun o ho t ht => ?_⟩
          · rw [List.map_append]
            refine List.nodup_append.2 ⟨ok.nodup n1, i1, fun u hu v hv e => ?_⟩
            obtain ⟨o1, ho1, rfl⟩ := List.mem_map.1 hu
            obtain ⟨o2, ho2, rfl⟩ := List.mem_map.1 hv
            exact n3 _ (ok.mem ho1) _ (inR (yo o2 ho2)) e
          · rcases List.mem_append.1 ho with ho | ho <;> rcases List.mem_append.1 ht with ht | ht
            · exact ok.apart n1 o ho t ht
            · intro hm; exact n3 _ (ok.mem ho) _ (inR (yt t ht _ hm)) rfl
            · intro hm; exact n3 _ (ok.tries t ht _ hm) _ (inR (yo o ho)) rfl
            · exact i2 o ho t ht

/-- **What the order law asks of the requests at soft labels** among the requests `rq`: each label
holds one request ((LABEL) clause 1), their registers are below `re-gen`, each named once, and none is in the need
of a recorded request of its call ((PIECE) (c)). -/
structure SoftReqs (s : GenSf TM) (rq : List Req) : Prop where
  lab : ((labs s rq).map (·.o)).Nodup
  nodup : (regsOf (labs s rq)).Nodup
  lt : ∀ q ∈ labs s rq, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re
  recs : ∀ q ∈ labs s rq, ∀ p c, HoonMap.get s.sofp q.o = some p → HoonMap.get s.soft p.o = some c →
    ∀ z ∈ c.req, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed z.2.1

theorem atBond_labs {s : GenSf TM} {o : Nat} {q : Req} (h : atBond s o q = true) :
    (HoonMap.get s.sofp q.o).isSome = true := by
  unfold atBond at h
  cases hp : HoonMap.get s.sofp q.o with
  | none => rw [hp] at h; cases h
  | some p => rfl

theorem filter_atBond_sub (s : GenSf TM) (rq : List Req) (o : Nat) :
    (rq.filter (atBond s o)).Sublist (labs s rq) := by
  have e : rq.filter (atBond s o) = (labs s rq).filter (atBond s o) := by
    unfold labs
    rw [List.filter_filter]
    refine List.filter_congr (fun q _ => ?_)
    cases hb : atBond s o q with
    | false => simp
    | true => simp [atBond_labs hb]
  rw [e]
  exact List.filter_sublist

theorem sublist_regsOf {A B : List Req} (h : A.Sublist B) : (regsOf A).Sublist (regsOf B) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | @cons l1 l2 a _ ih =>
    show (regsOf l1).Sublist (flattenNeed a.sur.ned ++ regsOf l2)
    exact ih.trans (List.sublist_append_right _ _)
  | @cons_cons l1 l2 a _ ih =>
    show (flattenNeed a.sur.ned ++ regsOf l1).Sublist (flattenNeed a.sur.ned ++ regsOf l2)
    exact List.Sublist.append (List.Sublist.refl _) ih

set_option maxHeartbeats 800000 in
/-- **A run does not tell apart two orders of its requests**, from a block that is no block of a bond.  The
requests `L` that change places are apart in their registers pairwise, and those of them at soft labels meet
`SoftReqs`; the requests `T` behind them and those of the frames stay where they are, and those of them at soft
labels name registers below `re-gen` that no request of `L` at a soft label names.  At a block the requests fill
different registers (`reqEq_of_perm`).  At the block of a bond the cuts of the nouns of the requests at the
labels of the call are the same up to order (`splitCut_perm`), by (NODES). -/
theorem RunS_perm (w : World σ) {s : GenSf TM} (hok : StOK s) {L L' : List Req} (T : List Req) (hp : L'.Perm L)
    (hA : L.Pairwise ApartR) (hS : SoftReqs s L)
    (hT : ∀ q ∈ labs s (T ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ regsOf (labs s L))
    (o : Nat) (ho : o < s.g.bo) (hso : HoonMap.get s.soft o = none) :
    RunS (gul := gul) w s (jmp0 o) (L' ++ T) = RunS (gul := gul) w s (jmp0 o) (L ++ T) := by
  have hA' : L'.Pairwise ApartR := (hp.pairwise_iff (fun {a b} h => ApartR.symm h)).2 hA
  have hRE : ReqEq ((L ++ T) ++ w.frames) ((L' ++ T) ++ w.frames) :=
    ReqEq.append (ReqEq.append (reqEq_of_perm hp hA').symm (ReqEq.refl _)) (ReqEq.refl _)
  refine RunS_prepK hok (fun _ => []) ?hunp o ho hso w (L ++ T) (L' ++ T) (fun x hx => hx) ?hR ?hE ?hEB
  case hunp =>
    intro x
    cases HoonMap.get (unpM s.g) x with
    | none => rfl
    | some b => cases b; rfl
  case hE =>
    intro x _ _ st tr a a' hA0
    exact entryRel_same w.O gul st tr (hRE x a) hA0
  case hEB =>
    intro x _ _ st tr a a' hA0
    exact entryRel_same w.O gul st tr (hRE x a) hA0
  case hR =>
    intro x e he J hJ
    have hsub := filter_atBond_sub s L x
    have hsrc : ∀ z ∈ e.req, unproxy s.g.cond z.1 < s.g.re := by
      intro z hz
      have h1 := (hok.soft.req x e he z hz).1
      unfold unproxy
      cases hcz : HoonMap.get s.g.cond z.1 with
      | none => exact h1
      | some w' => exact (hok.cond _ w' hcz).2
    have eL : pend s ((L ++ T) ++ w.frames) x =
        (pend s L x).bind fun a => (pend s (T ++ w.frames) x).map fun b => a ++ b := by
      rw [List.append_assoc, pend_append]
    have eL' : pend s ((L' ++ T) ++ w.frames) x =
        (pend s L' x).bind fun a => (pend s (T ++ w.frames) x).map fun b => a ++ b := by
      rw [List.append_assoc, pend_append]
    have hGq : ∀ {G : List Taken}, pend s L x = some G → ∀ y, TReg G y →
        ∃ q ∈ labs s L, (∃ p, HoonMap.get s.sofp q.o = some p ∧ p.o = x) ∧ y ∈ flattenNeed q.sur.ned := by
      intro G hG y ⟨t, ht, hy⟩
      rw [pend_filter] at hG
      obtain ⟨q, hq, e1⟩ := pend_regs hG t ht
      have hq' := (List.mem_filter.1 hq).1
      have hb := (List.mem_filter.1 hq').2
      refine ⟨q, hsub.subset hq', ?_, by rw [← e1]; exact hy⟩
      unfold atBond at hb
      cases hpq : HoonMap.get s.sofp q.o with
      | none => rw [hpq] at hb; cases hb
      | some p => rw [hpq] at hb; exact ⟨p, rfl, by simpa using hb⟩
    have hRq : ∀ {R : List Taken}, pend s (T ++ w.frames) x = some R → ∀ y, TReg R y →
        y < s.g.re ∧ y ∉ regsOf (labs s L) := by
      intro R hR y ⟨t, ht, hy⟩
      obtain ⟨q, hq, e1⟩ := pend_regs hR t ht
      exact hT q hq y (by rw [← e1]; exact hy)
    rcases mapM_perm_opt (takePend s) (hp.filter (atBond s x)) with ⟨e1, e2⟩ | ⟨G, G', e1, e2, hpp⟩
    · -- both stuck
      have h1 : pend s L x = Option.none := e2
      have h2 : pend s L' x = Option.none := e1
      exact softX_respKS (G := []) (G' := []) (Stable.true _) w.O gul Option.none he he (fun _ _ => rfl)
        (by rw [eL, h1]; rfl) (by rw [eL', h2]; rfl) hsrc (hok.soft.regs x e he).1
        (hok.soft.regs x e he).2 (fun z hz => (hok.soft.req x e he z hz).2) (fun R hR => by cases hR)
        (fun y ⟨t, ht, _⟩ => by cases ht)
        (splitCut_perm w.O gul e.sur e.b.less (List.Perm.refl _) (fun c hc => by
          rw [cutAll_nil] at hc; cases hc
          exact ⟨List.nodup_nil, List.nodup_nil, fun o ho => (by cases ho)⟩))
        (fun _ _ _ _ _ => trivial)
        (fun y hy => by rcases hy with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ <;> cases ht)
        (fun R hR => by cases hR) J hJ
    · have hG : pend s L x = some G := e1
      have hG' : pend s L' x = some G' := e2
      have hpx : pend s (L.filter (atBond s x)) x = some G := by rw [← pend_filter]; exact hG
      have hGnd : (G.flatMap fun t => flattenNeed t.ned).Nodup := by
        -- the needs of the nouns are the needs of the requests, in order
        have key : ∀ (M : List Req) (T : List Taken), M.mapM (takePend s) = some T →
            (T.flatMap fun t => flattenNeed t.ned) = regsOf M := by
          intro M
          induction M with
          | nil => intro T h; cases h; rfl
          | cons q M ih =>
            intro T h
            rw [List.mapM_cons] at h
            cases hq : takePend s q with
            | none => rw [hq] at h; cases h
            | some t =>
              cases hM : M.mapM (takePend s) with
              | none => rw [hq, hM] at h; cases h
              | some T0 =>
                rw [hq, hM] at h
                have h' : some (t :: T0) = some T := h
                cases h'
                have et : t.ned = q.sur.ned := by
                  unfold takePend at hq
                  cases hpq : HoonMap.get s.sofp q.o with
                  | none => rw [hpq] at hq; cases hq
                  | some p =>
                    rw [hpq] at hq
                    simp only [Option.bind_some] at hq
                    split at hq
                    · cases hq; rfl
                    · cases hq
                show flattenNeed t.ned ++ (T0.flatMap fun t => flattenNeed t.ned) =
                  flattenNeed q.sur.ned ++ regsOf M
                rw [et, ih T0 hM]
        rw [key _ G e1]
        exact (sublist_regsOf hsub).nodup hS.nodup
      have hK : SplitCut w.O gul s.g.re (fun _ => True) e.sur e.b.less [] G G' :=
        splitCut_perm w.O gul e.sur e.b.less hpp (fun c hc => by
          obtain ⟨a1, a2⟩ := cutAll_apart e.sur e.b.less G c hGnd hc
          exact ⟨nodes_tries hok e.sur e.b.less x ((hsub.map _).nodup hS.lab) hpx hc, a1, a2⟩)
      have hTR : ∀ y, TReg G y ∨ TReg G' y → TReg G y := by
        intro y hy
        rcases hy with hy | ⟨t, ht, hyt⟩
        · exact hy
        · exact ⟨t, hpp.subset ht, hyt⟩
      refine softX_respKS (G := G) (G' := G') (Stable.true _) w.O gul (pend s (T ++ w.frames) x) he he
        (fun _ _ => rfl) (by rw [eL, hG]; rfl) (by rw [eL', hG']; rfl) hsrc (hok.soft.regs x e he).1
        (hok.soft.regs x e he).2 (fun z hz => (hok.soft.req x e he z hz).2)
        (fun R hR t ht r hr => (hRq hR r ⟨t, ht, hr⟩).1) ?_ hK (fun _ _ _ _ _ => trivial) ?_ ?_ J hJ
      · intro y hy
        obtain ⟨q, hq, _, hyq⟩ := hGq hG y hy
        exact hS.lt q hq y hyq
      · intro y hy z hz hyz
        obtain ⟨q, hq, ⟨p, hpq, hpo⟩, hyq⟩ := hGq hG y (hTR y hy)
        exact hS.recs q hq p e hpq (by rw [hpo]; exact he) z hz y hyq hyz
      · intro R hR y hy hyR
        obtain ⟨q, hq, _, hyq⟩ := hGq hG y (hTR y hy)
        exact (hRq hR y hyR).2 (List.mem_flatMap.2 ⟨q, hq, hyq⟩)

end Formalization.SkaModel.RunSpec
