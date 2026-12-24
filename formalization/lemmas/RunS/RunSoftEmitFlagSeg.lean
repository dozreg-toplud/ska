import lemmas.RunS.RunSoftEmitTail

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The closed segment of the flag path of `+soft-emit` (Fable 5.2, 2026-12-17, track RN1, twenty-fourth run)

Item B of the plan, debt D23.  A call that `+soft-emit` closes with tries on the flag path (`flag`, Hoon line
5361; the model `softFlag`) has, behind the body of its head, the ops of the cuts, the moves and the first flag,
then the blocks of the tries, which go on to the block of the bond.  This file runs that segment for every kind
of call: from the end of the body of the head to the entry of the block of the bond.

1. `softSubj`: the subject that `softJump` gives the callee, apart from the kind (`softJump_subj`).
2. Lists: the tries of the static tops against the tries of the cut (`tries_all2`), `fits_tops`.
3. `TopsFacts`: what the tops of the cuts of an open call are, from `CutsPost` and the request clauses.
4. `flag_seg`: the closed segment.  Where the cuts crash, the ops crash.  Else the closed code reaches the block
   of the bond with a store that below `re-gen` is `closedFill` of the cut, with the last flag 0 exactly when
   every part handed on fits, and with every part handed on still in its register.

Nothing here is executed. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The subject of the callee -/

/-- **The subject that `softJump` gives the callee** after the body of the block of the bond: `some none` when no
try has failed, else `subjectOf` with the failed atoms at their nodes.  `none`: stuck. -/
def softSubj (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (m : Regs) : Option (Option Noun) :=
  (takenAt s rq o e m).bind fun ts =>
    (cutAll e.sur e.b.less ts).bind fun c =>
      let tom := (c.tries.filter tryFails).map fun t => (t.1, t.2.1)
      if tom = [] then some Option.none else
      (subjectOf tom m e.ned 1 (softKno e)).map some

/-- `softJump` by `softSubj`: the kinds differ only in what is done with the subject. -/
theorem softJump_subj (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (st : σ)
    (m : Regs) (tr : Trace) :
    softJump O scry s rq o e st m tr =
      (softSubj s rq o e m).bind fun w =>
        match w with
        | Option.none => some Option.none
        | some S =>
          if e.kin = 1 then (O.call st e.b true [S] tr scry).map fun r => some (Sum.inl r)
          else if e.kin = 0 then
            (O.call st e.b true [S] tr scry).bind fun r =>
              (afterCall r.2 m tr e.pro r.1).map fun x =>
                some (match x.1 with
                  | Tone.zero _ => Sum.inr (x.2.2.2, x.2.1, x.2.2.1, jmp0 e.out)
                  | _ => Sum.inl (x.1, x.2.2.2))
          else if e.kin = 2 then some (some (Sum.inr (st, m, (Tag.mean, S) :: tr, jmp0 e.out)))
          else Option.none := by
  unfold softJump softSubj
  cases takenAt s rq o e m with
  | none => rfl
  | some ts =>
    simp only [Option.bind_some]
    cases cutAll e.sur e.b.less ts with
    | none => rfl
    | some c =>
      simp only [Option.bind_some]
      split
      · rfl
      · cases subjectOf _ m e.ned 1 (softKno e) <;> rfl

/-! ## 2. Lists -/

theorem All2.reverse {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    All2 R l.reverse l'.reverse := by
  induction h with
  | nil => exact All2.nil
  | cons h _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact All2.append ih (All2.cons h All2.nil)

theorem All2.length {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : All2 R l l') :
    l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The try of a static top, as `softTriesP` makes it. -/
def topTryS (t : Nat × Nat × Need) : Option (Nat × Nat × Need) :=
  match t.2.2 with
  | Need.pair h t' => some (t.1, t.2.1, Need.pair h t')
  | Need.both _ h t' => some (t.1, t.2.1, Need.pair h t')
  | _ => Option.none

theorem softTriesP_eq (tops : List (Nat × Nat × Need)) : softTriesP tops = tops.filterMap topTryS := by
  unfold softTriesP
  congr 1
  funext t
  obtain ⟨q, r, ned⟩ := t
  cases ned <;> rfl

theorem topTryS_sub {t t0 : Nat × Nat × Need} (h : topTryS t = some t0) :
    t0.1 = t.1 ∧ t0.2.1 = t.2.1 ∧ ∀ x ∈ flattenNeed t0.2.2, x ∈ flattenNeed t.2.2 := by
  obtain ⟨q, r, ned⟩ := t
  unfold topTryS at h
  cases ned with
  | none => cases h
  | this d => cases h
  | lax a b c d => cases h
  | pair a b =>
    have e := Option.some.inj h
    subst e
    exact ⟨rfl, rfl, fun x hx => hx⟩
  | both d a b =>
    have e := Option.some.inj h
    subst e
    exact ⟨rfl, rfl, fun x hx => by
      simp only [flattenNeed] at hx ⊢
      exact List.mem_cons_of_mem _ hx⟩

/-- A try of the static tops is the try of one of them. -/
theorem softTriesP_mem {tops : List (Nat × Nat × Need)} {t0 : Nat × Nat × Need} (h : t0 ∈ softTriesP tops) :
    ∃ t ∈ tops, t0.1 = t.1 ∧ t0.2.1 = t.2.1 ∧ ∀ x ∈ flattenNeed t0.2.2, x ∈ flattenNeed t.2.2 := by
  rw [softTriesP_eq] at h
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 h
  exact ⟨t, ht, topTryS_sub e⟩

/-- The tries of the static tops against the tries of the tops of the cut. -/
theorem tries_all2 {m : Regs} {u : Nat → Nat}
    {tops : List (Nat × Nat × Need)} {ctops : List (Nat × Noun × Need)}
    (h : All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (u t.2.1) m = some c.2.1) tops ctops) :
    All2 (fun t c => t.2.2 = c.2.2 ∧ read (u t.2.1) m = some c.2.1) (softTriesP tops) (ctops.filterMap topTry) := by
  rw [softTriesP_eq]
  induction h with
  | nil => exact All2.nil
  | @cons t c l l' hr _ ih =>
    obtain ⟨q, r, ned⟩ := t
    obtain ⟨q', v, ned'⟩ := c
    obtain ⟨_, e2, e3⟩ := hr
    have e2' : ned = ned' := e2
    subst e2'
    cases ned with
    | none => exact ih
    | this d => exact ih
    | lax a b c d => exact ih
    | pair a b => exact All2.cons ⟨rfl, e3⟩ ih
    | both d a b => exact All2.cons ⟨rfl, e3⟩ ih

/-- Every try of the tops fits exactly when every top fits. -/
theorem fits_tops : ∀ (ctops : List (Nat × Noun × Need)),
    ((ctops.filterMap topTry).all fun c => fits c.2.2 c.2.1) = ctops.all fun c => fits c.2.2 c.2.1
  | [] => rfl
  | (q, v, ned) :: l => by
    have ih := fits_tops l
    cases ned with
    | none => simpa [topTry, fits] using ih
    | this d => simpa [topTry, fits] using ih
    | lax a b c d => simpa [topTry, fits] using ih
    | pair a b =>
      simp only [List.filterMap_cons, topTry, List.all_cons, ih]
    | both d a b =>
      simp only [List.filterMap_cons, topTry, List.all_cons, ih]
      cases v <;> rfl

/-! ## 3. The closed segment -/

/-- A register at or above `re-gen` is no proxy. -/
theorem cond_none_ge {s : GenSf TM} (hok : StOK s) {d : Nat} (hd : s.g.re ≤ d) : HoonMap.get s.g.cond d = none := by
  cases h : HoonMap.get s.g.cond d with
  | none => rfl
  | some e => have := (hok.cond d e h).1; omega

set_option maxHeartbeats 1600000 in
/-- **The closed segment of the flag path**, for an open call of a `StOK` state `s` whose cuts are `opsC`,
`topsC`: the ops behind the body of the head (the cuts, the moves, the first flag `f0`), then the blocks of the
tries, made by `softFlagLoop` on a state `sA` with no call open, toward the block `o` of the bond.  On a store
`a'` that agrees below `re-gen` with a store `a` in which every source holds its noun (`V`): where the cuts of
the nouns crash, the ops crash; else the closed code `bl'` reaches the block of the bond with a store `mc` that
below `re-gen` is `closedFill` of the cut, the last flag `f` holding 0 exactly when every part handed on fits,
and every part handed on still in its register. -/
theorem flag_seg {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {sA sL : GenSf TM} {f0 first f : Nat} {F : List Nat}
    (hA : StOK sA) (hAs : ∀ x, HoonMap.get sA.soft x = none) (hAc : sA.g.cond = s.g.cond)
    (hf0 : g1.re ≤ f0 ∧ f0 < sA.g.re) (hF : ∀ fl ∈ F, g1.re ≤ fl ∧ fl < sA.g.re) (hFn : F.Nodup) (hf0F : f0 ∉ F)
    (hFl : F.length = (softTriesP topsC).length) (ho : o < sA.g.bo)
    (hloop : liftS (softFlagLoop f0 (softTriesP topsC).reverse F o) sA = some ((first, f), sL))
    (O : Oracle σ) (scry : Noun) (bl' : TM Blob) (X' : Hook σ) (rq : List Req)
    (hbl : ∀ y, sA.g.bo ≤ y → y < sL.g.bo →
      HoonMap.get bl' y = HoonMap.get (unpM sL.g) y ∧ X'.Inert y ∧ rq.filter (·.o == y) = [])
    (st : σ) (tr : Trace) (a a' : Regs) (hag : Agree s.g.re a a') (V : Nat → Noun)
    (hr : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1))) :
    match hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
    | none => tailK O scry (((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) f0]).map (renPole (unproxy s.g.cond)))
        (jmp0 first) (.inr (st, a', tr, jmp0 o)) = some (.inl (Tone.two tr, st))
    | some H => ∃ mc,
        (tailK O scry (((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) f0]).map (renPole (unproxy s.g.cond)))
          (jmp0 first) (.inr (st, a', tr, jmp0 o))).bind (runCont (runSoft O bl' X' rq scry)) =
          runSoft O bl' X' rq scry st mc tr (jmp0 o) ∧
        (∀ y, y < s.g.re → HoonMap.get mc y = HoonMap.get (closedFill H.tops (fillOwn H.own a)) y) ∧
        read f mc = some (if (H.tops.all fun c => fits c.2.2 c.2.1) = true then A 0 else A 1) ∧
        All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mc = some c.2.1) topsC
          H.tops := by
  have hreq := hok.soft.req o e he
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have hr' : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) a' = some (V (condOrg s.g.cond q.1)) := by
    intro q hq
    rw [read_agree hag (unproxy_lt hok (hreq q (List.mem_reverse.1 hq)).1)]
    exact hr q hq
  have hu0 : unproxy s.g.cond f0 = f0 := unproxy_ge hok (by omega)
  have hK : ((opsC ++ softMoves topsC) ++ [Pole.imm (A 0) f0]).map (renPole (unproxy s.g.cond)) =
      opsC.map (renPole (unproxy s.g.cond)) ++
        ((softMoves topsC).map (renPole (unproxy s.g.cond)) ++ [Pole.imm (A 0) f0]) := by
    simp [renPole, hu0]
  obtain ⟨_, _, R⟩ := cuts_run hok he hR hc O scry st tr a'
    ((softMoves topsC).map (renPole (unproxy s.g.cond)) ++ [Pole.imm (A 0) f0]) V hr'
  rw [hK]
  cases hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
  | none =>
    rw [hH] at R
    obtain ⟨mc, hmc⟩ := R
    show tailK O scry _ (jmp0 first) (.inr (st, a', tr, jmp0 o)) = some (.inl (Tone.two tr, st))
    simp only [tailK, hmc, Option.bind_some]
  | some H =>
    rw [hH] at R
    obtain ⟨m1, er, P⟩ := R
    have P' : CutsPost (unproxy s.g.cond) s.g.re s.g.re e.req.reverse a' m1 H topsC := P
    have hT := hardCuts_tops _ _ _ _ _ H hH
    have hreg : ∀ t ∈ topsC, ∀ d ∈ flattenNeed t.2.2, ∃ q ∈ e.req, d ∈ flattenNeed q.2.1 := by
      intro t ht d hd
      obtain ⟨c, hc', hr1⟩ := P'.tops.mem_left t ht
      obtain ⟨⟨q, hq, hsub⟩, _⟩ := hT c hc'
      exact ⟨q, List.mem_reverse.1 hq, hsub d (by rw [← hr1.2.1]; exact hd)⟩
    have hsrcN : ∀ t ∈ topsC, ∀ q' ∈ e.req, unproxy s.g.cond t.2.1 ∉ flattenNeed q'.2.1 := by
      intro t ht q' hq' hm
      obtain ⟨c, hc', hr1⟩ := P'.tops.mem_left t ht
      rcases hr1.2.2.2 with ⟨q, hq, e1⟩ | hge
      · rw [e1] at hm; exact hR.src q (List.mem_reverse.1 hq) q' hq' hm
      · rw [unproxy_ge hok hge] at hm
        have := (hreq q' hq').2 _ hm
        omega
    have hsrcU : ∀ t ∈ topsC, unproxy s.g.cond t.2.1 < g1.re := by
      intro t ht
      obtain ⟨c, hc', hr1⟩ := P'.tops.mem_left t ht
      rcases hr1.2.2.2 with ⟨q, hq, e1⟩ | hge
      · rw [e1]; exact Nat.lt_of_lt_of_le (unproxy_lt hok (hreq q (List.mem_reverse.1 hq)).1) hre1
      · rw [unproxy_ge hok hge]; exact hsrc t ht
    obtain ⟨m2, hr2, hfr2, hf2⟩ := soft_moves (unproxy s.g.cond) s.g.re O scry st tr e.req.reverse topsC H.tops
      m1 (fillOwn H.own a) P'.tops
      (fun t ht d hd => by
        obtain ⟨q, hq, hm⟩ := hreg t ht d (headReg_mem hd)
        exact unproxy_fix (hR.nprox q hq d hm))
      (fun t ht t' ht' d hd e2 => by
        obtain ⟨q', hq', hm'⟩ := hreg t' ht' d (headReg_mem hd)
        exact hsrcN t ht q' hq' (by rw [e2]; exact hm'))
    have eK : runOps O scry st a' tr (opsC.map (renPole (unproxy s.g.cond)) ++
        ((softMoves topsC).map (renPole (unproxy s.g.cond)) ++ [Pole.imm (A 0) f0])) =
        some (Tone.zero (A 0), HoonMap.put m2 f0 (some (A 0)), tr, st) := by
      rw [er, runOps_append, hr2]
      simp only [Option.bind_some]
      rw [runOps_imm_cons]
      rfl
    generalize hmK : HoonMap.put m2 f0 (some (A 0)) = mK at eK
    -- the parts handed on are in their registers after the moves and the first flag
    have hrdK : All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mK = some c.2.1)
        topsC H.tops := by
      refine P'.tops.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, ?_⟩)
      rw [← hmK, read_put_ne _ _ _ _ (by have := hsrcU t ht; omega)]
      rw [read_congr (hfr2 _ (fun t' ht' e2 => by
        obtain ⟨q', hq', hm'⟩ := hreg t' ht' _ (headReg_mem e2)
        exact hsrcN t ht q' hq' hm'))]
      exact hr1.2.2.1
    have hmemL : ∀ t ∈ (softTriesP topsC).reverse, ∃ t0 ∈ topsC, t.1 = t0.1 ∧ t.2.1 = t0.2.1 ∧
        ∀ x ∈ flattenNeed t.2.2, x ∈ flattenNeed t0.2.2 := fun t ht => softTriesP_mem (List.mem_reverse.1 ht)
    obtain ⟨mE, hsem, hEoff, hEf⟩ := flagSem_tries (unproxy s.g.cond) f0 (A 0) hu0 (softTriesP topsC).reverse
      (H.tops.filterMap topTry).reverse F mK (tries_all2 hrdK).reverse
      (by rw [List.length_reverse]; exact hFl.symm)
      (by rw [← hmK]; exact read_put _ _ _) (fun fl hfl => unproxy_ge hok (by have := (hF fl hfl).1; omega)) hf0F
      (fun t ht => by
        obtain ⟨t0, ht0, _, e2, _⟩ := hmemL t ht
        rw [e2]
        refine ⟨fun hm => ?_, fun t' ht' hm => ?_⟩
        · have := hsrcU t0 ht0
          have := (hF _ hm).1
          omega
        · obtain ⟨t0', ht0', _, _, hs'⟩ := hmemL t' ht'
          obtain ⟨q', hq', hm'⟩ := hreg t0' ht0' _ (hs' _ hm)
          exact hsrcN t0 ht0 q' hq' hm')
      (fun t ht => by
        obtain ⟨t0, ht0, _, _, hs⟩ := hmemL t ht
        refine ⟨fun hm => ?_, fun fl hfl hm => ?_⟩
        · obtain ⟨q, hq, hm'⟩ := hreg t0 ht0 _ (hs _ hm)
          have := (hreq q hq).2 _ hm'
          omega
        · obtain ⟨q, hq, hm'⟩ := hreg t0 ht0 _ (hs _ hm)
          have := (hreq q hq).2 _ hm'
          have := (hF fl hfl).1
          omega)
    obtain ⟨_, hL0, hfe, _, hrun⟩ := soft_flag_loop f0 sA.g.re (softTriesP topsC).reverse F o sA sL first f hloop hA
      hAs ho (Nat.le_refl _) hf0.2 (by rw [hAc]; exact cond_none_ge hok (by omega))
      (fun fl hfl => ⟨(hF fl hfl).2, by rw [hAc]; exact cond_none_ge hok (by have := (hF fl hfl).1; omega)⟩)
      hFn hf0F
      (fun t ht => by
        obtain ⟨t0, ht0, _, e2, hs⟩ := hmemL t ht
        rw [e2, hAc]
        refine ⟨by have := hsrc t0 ht0; omega, by have := hsrcU t0 ht0; omega, fun k hk => ?_⟩
        obtain ⟨q, hq, hm'⟩ := hreg t0 ht0 _ (hs _ hk)
        have hlt := (hreq q hq).2 _ hm'
        refine ⟨by omega, hR.nprox q hq k hm', by omega, fun hkF => ?_⟩
        have := (hF k hkF).1
        omega)
    obtain ⟨m', hm'r, hm'a⟩ := hrun O scry bl' X' rq hbl st mK mK mE tr (fun _ _ => rfl) (by rw [hAc]; exact hsem)
    have hfF : f = F.headD f0 := by
      by_cases hn : (softTriesP topsC).reverse = []
      · have hF0 : F = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [hFl, ← List.length_reverse, hn]; rfl
        rw [hF0]; exact (hL0 hn).1
      · exact hfe hn
    have hfB : f < sA.g.re := by
      rw [hfF]
      cases F with
      | nil => exact hf0.2
      | cons fl _ => exact (hF fl (List.mem_cons_self ..)).2
    have hfre : g1.re ≤ f := by
      rw [hfF]
      cases F with
      | nil => exact hf0.1
      | cons fl _ => exact (hF fl (List.mem_cons_self ..)).1
    refine ⟨m', ?_, fun y hy => ?_, ?_, ?_⟩
    · show (tailK O scry _ (jmp0 first) (.inr (st, a', tr, jmp0 o))).bind _ = _
      simp only [tailK, eK, Option.bind_some]
      exact hm'r
    · have hyB : y < sA.g.re := by omega
      have hyF : y ∉ F := fun h => by have := (hF y h).1; omega
      rw [hm'a y hyB, hEoff y hyF, List.reverse_reverse]
      unfold closedFill
      refine fillTries_agree (N := s.g.re) _ _ _ (fun x hx => ?_) y hy
      rw [← hmK, HoonMap.get_put, if_neg (by omega)]
      exact hf2 (fun y => y < s.g.re)
        (fun y hy => (P'.frame y hy).trans (fillOwn_agree H.own a a' hag y hy)) x hx
    · rw [read_agree hm'a hfB, hfF, hEf, List.all_reverse, fits_tops]
    · refine hrdK.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, ?_⟩)
      have hlt := hsrcU t ht
      rw [read_agree hm'a (by omega)]
      rw [read_congr (hEoff _ (fun h => by have := (hF _ h).1; omega)), List.reverse_reverse]
      rw [read_congr (fillTries_get_out _ _ _ (fun c' hc' hm => by
        obtain ⟨c0, hc0, e0⟩ := List.mem_filterMap.1 hc'
        obtain ⟨⟨q, hq, hsub⟩, _⟩ := hT c0 hc0
        exact hsrcN t ht q (List.mem_reverse.1 hq) (hsub _ (topTry_sub e0 _ hm))))]
      exact hr1.2.2

end Formalization.SkaModel.RunSpec
