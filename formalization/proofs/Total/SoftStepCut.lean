import proofs.Total.SoftStepNoTry
import proofs.Total.GAvStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cuts of one `softEmit`, whatever they hand on

`softStep_cut`: the first half of the step `SoftStepN` (`SoftFold.lean`) for an open call with tries.  The state
`gA` behind the cuts, with the ops of `+soft-cut` and the moves put at the end of the head block (what
`+soft-emit` writes there at its end), has `MidN` in the view where the head block of the call still must give the ops
of the tries (`tryOps`: a cell test of the source of every try, a fill of every register of the need of a try).
The chain of the tries and the cold blocks are the second half (`GFree.lean`, `GFreeReg.lean`).

`softStep_notry` (`SoftStepNoTry.lean`) is the case without a try, proved before; the proof here follows it, with
the ops of the tries behind those of the cuts in the exchange `gInv_swap`.

Statics of `softTriesP`: `tries_mem` (a try is a part handed on, its need a part of the need there),
`tries_static` (the registers of the needs of the tries are distinct and no move defines one).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.Opt (ReadAt)

/-! ## The ops that stand for the tries -/

/-- **The ops of the tries in the view**: a cell test of the source of every try, then a fill of every register
of the need of a try. -/
def tryOps (tries : List (Nat × Nat × Need)) : List Pole :=
  (tries.map fun t => Pole.cel t.2.1) ++ fillOps (tries.flatMap fun t => flattenNeed t.2.2)

theorem tryOps_dsts (tries : List (Nat × Nat × Need)) :
    (tryOps tries).filterMap aliasDst = tries.flatMap fun t => flattenNeed t.2.2 := by
  unfold tryOps
  rw [List.filterMap_append]
  have e1 : (tries.map fun t => Pole.cel t.2.1).filterMap aliasDst = [] := by
    induction tries with
    | nil => rfl
    | cons a l ih => exact ih
  have e2 := blockDefs_fill (tries.flatMap fun t => flattenNeed t.2.2) (Termin.hop ⟨[], 0⟩)
  have e2 : (fillOps (tries.flatMap fun t => flattenNeed t.2.2)).filterMap aliasDst =
      tries.flatMap fun t => flattenNeed t.2.2 := e2
  rw [e1, e2, List.nil_append]

theorem tryOps_reads {tries : List (Nat × Nat × Need)} {op : Pole} {r : Nat} (hop : op ∈ tryOps tries)
    (hr : r ∈ aliasReads op) : ∃ t ∈ tries, r = t.2.1 := by
  unfold tryOps at hop
  rcases List.mem_append.1 hop with c | c
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 c
    exact ⟨t, ht, reads_cel hr⟩
  · unfold fillOps at c
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 c
    rw [reads_imm] at hr
    cases hr

/-- The ops of the requests at the blocks of the other calls, the ops `X` at the block `h`. -/
def preCut (soft : TM SoftCall) (h : Nat) (X : List Pole) (k : Nat) : List Pole :=
  if k = h then X else reqOps soft k

theorem preCut_head (soft : TM SoftCall) (h : Nat) (X : List Pole) : preCut soft h X h = X := ite_eq_left rfl

theorem preCut_ne (soft : TM SoftCall) {h k : Nat} (X : List Pole) (hk : k ≠ h) :
    preCut soft h X k = reqOps soft k := ite_eq_right hk

/-! ## The tries among the parts handed on -/

theorem tries_mem {tops : List (Nat × Nat × Need)} {t' : Nat × Nat × Need} (h : t' ∈ softTriesP tops) :
    ∃ t ∈ tops, t'.2.1 = t.2.1 ∧ ∀ x ∈ flattenNeed t'.2.2, x ∈ flattenNeed t.2.2 := by
  unfold softTriesP at h
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 h
  obtain ⟨q, r, ned⟩ := t
  cases ned with
  | none =>
    have e : (Option.none : Option (Nat × Nat × Need)) = some t' := e
    cases e
  | this d =>
    have e : (Option.none : Option (Nat × Nat × Need)) = some t' := e
    cases e
  | lax a b c d =>
    have e : (Option.none : Option (Nat × Nat × Need)) = some t' := e
    cases e
  | pair h' tt =>
    have e : some (q, r, Need.pair h' tt) = some t' := e
    cases e
    exact ⟨_, ht, rfl, fun x hx => hx⟩
  | both d h' tt =>
    have e : some (q, r, Need.pair h' tt) = some t' := e
    cases e
    exact ⟨_, ht, rfl, fun x hx => List.mem_cons_of_mem _ hx⟩

set_option maxHeartbeats 800000 in
/-- **The registers of the needs of the tries are distinct, and no move defines one**, when those of the parts
handed on are distinct. -/
theorem tries_static : ∀ (tops : List (Nat × Nat × Need)), (tops.flatMap fun t => flattenNeed t.2.2).Nodup →
    ((softTriesP tops).flatMap fun t => flattenNeed t.2.2).Nodup ∧
    ∀ x ∈ (softTriesP tops).flatMap (fun t => flattenNeed t.2.2), x ∉ (softMoves tops).filterMap aliasDst
  | [], _ => ⟨List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩
  | (q, r, ned) :: rest, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨hna, hnr, hdis⟩ := List.nodup_append.1 h
    have hna : (flattenNeed ned).Nodup := hna
    have hdis : ∀ a ∈ flattenNeed ned, ∀ b ∈ rest.flatMap (fun t => flattenNeed t.2.2), a ≠ b := hdis
    obtain ⟨ih1, ih2⟩ := tries_static rest hnr
    have restIn : ∀ x ∈ (softTriesP rest).flatMap (fun t => flattenNeed t.2.2),
        x ∈ rest.flatMap fun t => flattenNeed t.2.2 := by
      intro x hx
      obtain ⟨t', ht', hxt⟩ := List.mem_flatMap.1 hx
      obtain ⟨t, ht, _, hs⟩ := tries_mem ht'
      exact List.mem_flatMap.2 ⟨t, ht, hs x hxt⟩
    have movIn : ∀ x ∈ (softMoves rest).filterMap aliasDst, x ∈ rest.flatMap fun t => flattenNeed t.2.2 := by
      intro x hx
      obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 hx
      obtain ⟨t, ht, d, e, _, hd⟩ := softMoves_mem hop
      rw [e] at hod
      have ed : d = x := Option.some.inj hod
      rw [← ed]
      exact List.mem_flatMap.2 ⟨t, ht, hd⟩
    have key : softTriesP ((q, r, ned) :: rest) = softTriesP rest ∨
        ∃ h' t', (ned = Need.pair h' t' ∨ ∃ d, ned = Need.both d h' t') ∧
          softTriesP ((q, r, ned) :: rest) = (q, r, Need.pair h' t') :: softTriesP rest := by
      cases ned with
      | none => exact Or.inl rfl
      | this _ => exact Or.inl rfl
      | lax _ _ _ _ => exact Or.inl rfl
      | pair h' t' => exact Or.inr ⟨h', t', Or.inl rfl, rfl⟩
      | both d h' t' => exact Or.inr ⟨h', t', Or.inr ⟨d, rfl⟩, rfl⟩
    have mv : ∀ x ∈ (softMoves ((q, r, ned) :: rest)).filterMap aliasDst,
        x ∈ (softMoves rest).filterMap aliasDst ∨ (ned = Need.this x ∨ ∃ h' t', ned = Need.both x h' t') := by
      intro x hx
      rcases softMoves_cons (q, r, ned) rest with e | ⟨d, e, _, hd⟩
      · rw [e] at hx
        exact Or.inl hx
      · rw [e] at hx
        have hx : x ∈ d :: (softMoves rest).filterMap aliasDst := hx
        rcases List.mem_cons.1 hx with c | c
        · subst c
          -- the move of the head: its need is a `%this` or a `%both` of the register
          right
          cases ned with
          | none =>
            have e0 : softMoves ((q, r, Need.none) :: rest) = softMoves rest := rfl
            rw [e0] at e
            exact absurd (congrArg List.length e) (by simp)
          | lax g0 r0 h0 t0 =>
            have e0 : softMoves ((q, r, Need.lax g0 r0 h0 t0) :: rest) = softMoves rest := rfl
            rw [e0] at e
            exact absurd (congrArg List.length e) (by simp)
          | pair h0 t0 =>
            have e0 : softMoves ((q, r, Need.pair h0 t0) :: rest) = softMoves rest := rfl
            rw [e0] at e
            exact absurd (congrArg List.length e) (by simp)
          | this d' =>
            have hd : x ∈ [d'] := hd
            rw [List.mem_singleton.1 hd]
            exact Or.inl rfl
          | both d' h' t' =>
            by_cases hrd : r = d'
            · have e0 : softMoves ((q, r, Need.both d' h' t') :: rest) = softMoves rest := by
                unfold softMoves
                rw [List.filterMap_cons]
                simp [hrd]
              rw [e0] at e
              exact absurd (congrArg List.length e) (by simp)
            · have e0 : softMoves ((q, r, Need.both d' h' t') :: rest) = Pole.mov r d' :: softMoves rest := by
                unfold softMoves
                rw [List.filterMap_cons]
                simp [hrd]
              rw [e0] at e
              have e1 : Pole.mov r d' = Pole.mov r x := (List.cons.inj e).1
              cases e1
              exact Or.inr ⟨h', t', rfl⟩
        · exact Or.inl c
    have whole : ∀ x, (ned = Need.this x ∨ ∃ h' t', ned = Need.both x h' t') → x ∈ flattenNeed ned := by
      intro x c
      rcases c with c | ⟨h', t', c⟩
      · rw [c]; exact List.mem_singleton.2 rfl
      · rw [c]; exact List.mem_cons_self
    rcases key with e | ⟨h', t', hned, e⟩
    · rw [e]
      refine ⟨ih1, fun x hx hm => ?_⟩
      rcases mv x hm with c | c
      · exact ih2 x hx c
      · exact hdis x (whole x c) x (restIn x hx) rfl
    · rw [e, List.flatMap_cons]
      have hsub : ∀ x ∈ flattenNeed (Need.pair h' t'), x ∈ flattenNeed ned := by
        intro x hx
        rcases hned with c | ⟨d, c⟩
        · rw [c]; exact hx
        · rw [c]; exact List.mem_cons_of_mem _ hx
      have hnp : (flattenNeed (Need.pair h' t')).Nodup := by
        rcases hned with c | ⟨d, c⟩
        · rw [c] at hna; exact hna
        · rw [c] at hna; exact (List.nodup_cons.1 hna).2
      refine ⟨nodup_app hnp ih1 (fun x hx hb => hdis x (hsub x hx) x (restIn x hb) rfl), fun x hx hm => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · rcases mv x hm with c | c
        · exact hdis x (hsub x hx) x (movIn x c) rfl
        · rcases c with c | ⟨h2, t2, c⟩
          · rcases hned with c' | ⟨d, c'⟩
            · rw [c'] at c; cases c
            · rw [c'] at c; cases c
          · rcases hned with c' | ⟨d, c'⟩
            · rw [c'] at c; cases c
            · rw [c'] at c
              cases c
              rw [c'] at hna
              exact (List.nodup_cons.1 hna).1 hx
      · rcases mv x hm with c | c
        · exact ih2 x hx c
        · exact hdis x (whole x c) x (restIn x hx) rfl

/-! ## The step -/

set_option maxHeartbeats 3200000 in
/-- **The cuts of one `softEmit`**: the state behind them, with the ops of the cuts and the moves at the end of
the head block, has `MidN` in the view where the head block owes the ops of the tries. -/
theorem softStep_cut {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} (hA : AllOK mine need s) (he : HoonMap.get s.soft o = some e)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Comp.Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    {bH : Blob} (hbH : HoonMap.get s.g.blocks e.head = some bH)
    (hM : MidN s.g ent giv (reqOps s.soft)) :
    MidN { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
      (preCut s.soft e.head (tryOps (softTriesP topsC))) ∧
    (e.head ≠ 0 → GFrom (midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
        (preCut s.soft e.head (tryOps (softTriesP topsC)))) 0 e.head → ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∈ (bH.body.map (renPole (unproxy s.g.cond))).filterMap aliasDst ∨
      avOf (midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
        (preCut s.soft e.head (tryOps (softTriesP topsC)))) 0 e.head (unproxy s.g.cond q.1)) := by
  have hok := hA.ok
  have hinj := headInj_of hA
  have hR := (hA.call o e he).req
  obtain ⟨bH', hbH', hpH, hfH⟩ := (hok.dom.shape o e he).head
  rw [hbH] at hbH'
  cases hbH'
  have hsreq := hok.soft.req o e he
  have hsrcN : ∀ q ∈ e.req, ∀ q' ∈ e.req, q.1 ∉ flattenNeed q'.2.1 := fun q hq q' hq' hm =>
    hR.src q hq q' hq' (by rw [unproxy_fix (hR.nprox q' hq' _ hm)]; exact hm)
  obtain ⟨⟨gotF, CS⟩, hle, hg1⟩ := softCuts_static s.g.re (fun r => ∃ q ∈ e.req, r = q.1) axs e.sur e.b.less
    e.req.reverse [] [] [] ([], []) s.g ((opsC, topsC), g1) (cutsS_nil _ _ _) (Nat.le_refl _)
    (by simpa using hR.nodup)
    (fun x hx => by
      rw [List.nil_append] at hx
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      exact (hsreq q (List.mem_reverse.1 hq)).2 x hxq)
    (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩,
      hsrcN q (List.mem_reverse.1 hq) q (List.mem_reverse.1 hq)⟩) hc
  have hle : s.g.re ≤ g1.re := hle
  have hg1 : g1 = { s.g with re := g1.re } := hg1
  have hbl : g1.blocks = s.g.blocks := by have := congrArg Comp.Gen.blocks hg1; exact this
  have hcd : g1.cond = s.g.cond := by have := congrArg Comp.Gen.cond hg1; exact this
  have hdr : g1.drop = false := by have := congrArg Comp.Gen.drop hg1; exact this.trans hM.live
  -- the needs cut are the needs of the requests
  have hNmem : ∀ {x : Nat}, x ∈ ([] : List Nat) ++ (e.req.reverse.flatMap fun q => flattenNeed q.2.1) ↔
      ∃ q ∈ e.req, x ∈ flattenNeed q.2.1 := by
    intro x
    rw [List.nil_append, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.1 hq, hx⟩
    · rintro ⟨q, hq, hx⟩; exact ⟨q, List.mem_reverse.2 hq, hx⟩
  -- the tries
  obtain ⟨dtnd, dtmv⟩ := tries_static topsC CS.topnd
  have dtN : ∀ r ∈ (softTriesP topsC).flatMap (fun t => flattenNeed t.2.2),
      (∃ q ∈ e.req, r ∈ flattenNeed q.2.1) ∧ r ∉ (opsC ++ softMoves topsC).filterMap aliasDst := by
    intro r hr
    obtain ⟨t', ht', hx⟩ := List.mem_flatMap.1 hr
    obtain ⟨t, ht, _, hsub⟩ := tries_mem ht'
    have h1 := CS.topr t ht r (hsub r hx)
    refine ⟨hNmem.1 h1.1, fun hm => ?_⟩
    rw [List.filterMap_append] at hm
    rcases List.mem_append.1 hm with c | c
    · exact h1.2 c
    · exact dtmv r hr c
  -- the ops put at the end of the head block, and the ops of the tries behind them
  have wdstW : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst,
      (∃ q ∈ e.req, d ∈ flattenNeed q.2.1) ∨ (s.g.re ≤ d ∧ d < g1.re) := by
    intro d hd
    rw [List.filterMap_append] at hd
    rcases List.mem_append.1 hd with c | c
    · exact (CS.dst d c).imp (fun h => hNmem.1 h) id
    · obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 c
      obtain ⟨t, ht, d', e', _, hd'⟩ := softMoves_mem hop
      rw [e'] at hod
      have ed : d' = d := Option.some.inj hod
      rw [ed] at hd'
      exact Or.inl (hNmem.1 (CS.topr t ht d hd').1)
  have wdst : ∀ d ∈ ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst,
      (∃ q ∈ e.req, d ∈ flattenNeed q.2.1) ∨ (s.g.re ≤ d ∧ d < g1.re) := by
    intro d hd
    rw [List.filterMap_append] at hd
    rcases List.mem_append.1 hd with c | c
    · exact wdstW d c
    · rw [tryOps_dsts] at c
      exact Or.inl (dtN d c).1
  have wndW : ((opsC ++ softMoves topsC).filterMap aliasDst).Nodup := by
    rw [List.filterMap_append]
    refine nodup_app CS.nd (softMoves_nd topsC CS.topnd) fun a ha hb => ?_
    obtain ⟨op, hop, hod⟩ := List.mem_filterMap.1 hb
    obtain ⟨t, ht, d', e', _, hd'⟩ := softMoves_mem hop
    rw [e'] at hod
    have ed : d' = a := Option.some.inj hod
    rw [ed] at hd'
    exact (CS.topr t ht a hd').2 ha
  have wnd : (((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst).Nodup := by
    rw [List.filterMap_append, tryOps_dsts]
    exact nodup_app wndW dtnd fun a ha hb => (dtN a hb).2 ha
  have wcov : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∈ ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst := by
    intro q hq r hr
    rw [List.filterMap_append, List.filterMap_append, tryOps_dsts]
    rcases CS.cov r (hNmem.2 ⟨q, hq, hr⟩) with c | ⟨t, ht, c⟩
    · exact List.mem_append_left _ (List.mem_append_left _ c)
    · obtain ⟨nd, sr, ned'⟩ := t
      have hsr : ∀ d, d ∈ flattenNeed ned' → sr ≠ d := by
        intro d hd hsd
        rcases CS.tsrc _ ht with ⟨q', hq', e'⟩ | c'
        · obtain ⟨q2, hq2, hd2⟩ := hNmem.1 (CS.topr _ ht d hd).1
          exact hsrcN q' hq' q2 hq2 (by rw [← e', hsd]; exact hd2)
        · exact (CS.topr _ ht d hd).2 (by rw [← hsd]; exact c'.1)
      cases ned' with
      | none => exact absurd c List.not_mem_nil
      | lax a b c' d => exact absurd rfl (CS.topk _ ht a b c' d)
      | this d =>
        have hrd : r = d := List.mem_singleton.1 c
        subst hrd
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨Pole.mov sr r, ?_, rfl⟩))
        unfold softMoves
        exact List.mem_filterMap.2 ⟨_, ht, by simp [hsr r c]⟩
      | pair h t' =>
        have : (nd, sr, Need.pair h t') ∈ softTriesP topsC := List.mem_filterMap.2 ⟨_, ht, rfl⟩
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, this, c⟩)
      | both d h t' =>
        have : (nd, sr, Need.pair h t') ∈ softTriesP topsC := List.mem_filterMap.2 ⟨_, ht, rfl⟩
        have c : r ∈ d :: (flattenNeed h ++ flattenNeed t') := c
        rcases List.mem_cons.1 c with c1 | c1
        · subst c1
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨Pole.mov sr r, ?_, rfl⟩))
          unfold softMoves
          exact List.mem_filterMap.2 ⟨_, ht, by simp [hsr r c]⟩
        · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, this, c1⟩)
  have wrdW : RdOK (fun r => ∃ q ∈ e.req, r = q.1) (opsC ++ softMoves topsC) := by
    refine RdOK.append CS.rd (rdOK_of_all fun op hop r hr => ?_)
    obtain ⟨t, ht, d, e', _, _⟩ := softMoves_mem hop
    rw [e'] at hr
    rw [reads_mov hr]
    exact (CS.tsrc t ht).imp id And.left
  have wrd : RdOK (fun r => ∃ q ∈ e.req, r = q.1) ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)) := by
    refine RdOK.append wrdW (rdOK_of_all fun op hop r hr => ?_)
    obtain ⟨t', ht', e1⟩ := tryOps_reads hop hr
    obtain ⟨t, ht, e2, _⟩ := tries_mem ht'
    rw [e1, e2]
    refine (CS.tsrc t ht).imp id fun c => ?_
    rw [List.filterMap_append]
    exact List.mem_append_left _ c.1
  have wreg : ∀ op ∈ (opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC), ∀ x ∈ poleRegs op, x < g1.re := by
    intro op hop x hx
    have hdlt : ∀ d ∈ ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst, d < g1.re := by
      intro d hd
      rcases wdst d hd with ⟨q, hq, c⟩ | c
      · have := (hsreq q hq).2 d c; omega
      · exact c.2
    rcases regs_cases hx with c | c
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
      rcases wrd.get i op x hi c with ⟨q, hq, e'⟩ | c'
      · have := (hsreq q hq).1; omega
      · obtain ⟨y, hy, hyd⟩ := List.mem_filterMap.1 c'
        exact hdlt x (List.mem_filterMap.2 ⟨y, List.mem_of_mem_take hy, hyd⟩)
    · exact hdlt x (List.mem_filterMap.2 ⟨op, hop, c⟩)
  have ufix : ∀ d ∈ ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst,
      unproxy s.g.cond d = d := by
    intro d hd
    rcases wdst d hd with ⟨q, hq, c⟩ | c
    · exact unproxy_fix (hR.nprox q hq d c)
    · exact unproxy_ge hok c.1
  have wnp : ∀ d ∈ (opsC ++ softMoves topsC).filterMap aliasDst, HoonMap.get s.g.cond d = none := by
    intro d hd
    rcases wdstW d hd with ⟨q, hq, c⟩ | c
    · exact hR.nprox q hq d c
    · cases hcn : HoonMap.get s.g.cond d with
      | none => rfl
      | some v => have := (hM.regs.2.2 d v hcn).1; omega
  -- the blocks behind
  have hget : ∀ k, HoonMap.get (HoonMap.put g1.blocks e.head
      (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k =
      if k = e.head then some (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)
      else HoonMap.get s.g.blocks k := by
    intro k
    rw [HoonMap.get_put, hbl]
  have hcase : ∀ k b, HoonMap.get (HoonMap.put g1.blocks e.head
      (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k = some b →
      (k = e.head ∧ b = Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) ∨
      (k ≠ e.head ∧ HoonMap.get s.g.blocks k = some b) := by
    intro k b hb
    rw [hget] at hb
    split at hb
    · rename_i hk
      exact Or.inl ⟨hk, (Option.some.inj hb).symm⟩
    · rename_i hk
      exact Or.inr ⟨hk, hb⟩
  -- an old block with the same end and parameters
  have hold : ∀ k b, HoonMap.get (HoonMap.put g1.blocks e.head
      (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) k = some b →
      ∃ b0, HoonMap.get s.g.blocks k = some b0 ∧ b0.fin = b.fin ∧ b0.par = b.par := by
    intro k b hb
    rcases hcase k b hb with ⟨hk, hbe⟩ | ⟨_, hb0⟩
    · exact ⟨bH, by rw [hk]; exact hbH, by rw [hbe], by rw [hbe]; exact hpH⟩
    · exact ⟨b, hb0, rfl, rfl⟩
  -- an op of the view that defines a register is an op of the requests that defines it
  have DS : ∀ k', ∀ d ∈ (preCut s.soft e.head (tryOps (softTriesP topsC)) k').filterMap aliasDst,
      ∃ k'', d ∈ (reqOps s.soft k'').filterMap aliasDst := by
    intro k' d hd
    by_cases hk : k' = e.head
    · rw [hk, preCut_head, tryOps_dsts] at hd
      obtain ⟨⟨q, hq, hx⟩, _⟩ := dtN d hd
      exact ⟨e.head, by rw [reqOps_some hinj he, reqOne_dsts]; exact List.mem_flatMap.2 ⟨q, hq, hx⟩⟩
    · rw [preCut_ne _ _ hk] at hd
      exact ⟨k', hd⟩
  have dlt : ∀ k'' d, d ∈ (reqOps s.soft k'').filterMap aliasDst → d < s.g.re := by
    intro k'' d hd
    obtain ⟨op2, hop2, hd2⟩ := List.mem_filterMap.1 hd
    exact reqOps_lt hok hinj k'' op2 hop2 d (aliasDst_regs hd2)
  have hsame := midView_same (o := ent) (giv := giv) (pre := reqOps s.soft)
    (pre' := preCut s.soft e.head (tryOps (softTriesP topsC))) (g := s.g)
    (g' := { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) })
    hcd hold
  -- the exchange at the head block, and the sources of the requests behind it
  have hvothG : ∀ k, k ≠ e.head →
      midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
        (preCut s.soft e.head (tryOps (softTriesP topsC))) k = midView s.g ent giv (reqOps s.soft) k := by
    intro k hk
    unfold midView
    by_cases h0 : k = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      show (HoonMap.get (HoonMap.put g1.blocks e.head _) k).map _ = _
      rw [hget, ite_eq_right hk, preCut_ne _ _ hk, hcd]
  have hhG : e.head ≠ 0 → midView s.g ent giv (reqOps s.soft) e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++ (reqOne e).map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) bH.fin⟩ := by
    intro h0
    unfold midView
    rw [ite_eq_right h0, hbH, reqOps_some hinj he]
    simp only [Option.map_some, hpH, List.map_nil, List.map_append]
  have hhG' : e.head ≠ 0 → midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
      (preCut s.soft e.head (tryOps (softTriesP topsC))) e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++
        ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)), renFin (unproxy s.g.cond) bH.fin⟩ := by
    intro h0
    unfold midView
    rw [ite_eq_right h0]
    show (HoonMap.get (HoonMap.put g1.blocks e.head _) e.head).map _ = _
    rw [hget, ite_eq_left rfl, preCut_head, hcd]
    simp only [Option.map_some, List.map_nil, List.map_append, List.append_assoc]
  have hsubG : ∀ r ∈ ((reqOne e).map (renPole (unproxy s.g.cond))).filterMap aliasDst,
      r ∈ (((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond))).filterMap aliasDst := by
    intro r hr
    rw [defs_ren, reqOne_dsts] at hr
    rw [defs_ren]
    obtain ⟨x, hx, e'⟩ := List.mem_map.1 hr
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
    exact List.mem_map.2 ⟨x, wcov q hq x hxq, e'⟩
  have hAV : e.head ≠ 0 → GFrom (midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
        (preCut s.soft e.head (tryOps (softTriesP topsC)))) 0 e.head → ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∈ (bH.body.map (renPole (unproxy s.g.cond))).filterMap aliasDst ∨
      avOf (midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
        (preCut s.soft e.head (tryOps (softTriesP topsC)))) 0 e.head (unproxy s.g.cond q.1) := by
    intro h0 hx q hq
    have hmem : renPole (unproxy s.g.cond) (Pole.cel q.1) ∈ (reqOne e).map (renPole (unproxy s.g.cond)) :=
      List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
    have hrd : unproxy s.g.cond q.1 ∈ aliasReads (renPole (unproxy s.g.cond) (Pole.cel q.1)) := by
      show unproxy s.g.cond q.1 ∈ [unproxy s.g.cond q.1]
      exact List.mem_singleton.2 rfl
    have hnA : unproxy s.g.cond q.1 ∉ ((reqOne e).map (renPole (unproxy s.g.cond))).filterMap aliasDst := by
      intro hB
      rw [defs_ren, reqOne_dsts] at hB
      obtain ⟨d, hd, e'⟩ := List.mem_map.1 hB
      obtain ⟨q', hq', c⟩ := List.mem_flatMap.1 hd
      rw [unproxy_fix (hR.nprox q' hq' d c)] at e'
      exact hR.src q hq q' hq' (by rw [← e']; exact c)
    rcases swap_read_av hM.view (hhG h0) (hhG' h0) hvothG hsubG (swap_from (hhG h0) (hhG' h0) hvothG hx) hmem hrd
      hnA with c | c | c
    · cases c
    · exact Or.inl c
    · exact Or.inr c
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨hM.given.1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hdr, ?_, ?_, ?_, ?_, ?_⟩, hAV⟩
  rotate_right 2
  · -- psrc
    intro k op r z bz hop hr hf hz
    obtain ⟨bz0, hz0, _, hpz⟩ := hsame z bz hz
    rw [← hpz]
    have hr : r ∈ aliasReads (renPole (unproxy g1.cond) op) := hr
    rw [hcd] at hr
    have hf0 : GFrom (midView s.g ent giv (reqOps s.soft)) k z :=
      gFrom_same (fun k b' hb' => by
        obtain ⟨b0, hb0, hfin, _⟩ := hsame k b' hb'
        exact ⟨b0, hb0, hfin⟩) hf
    by_cases hk : k = e.head
    · rw [hk, preCut_head] at hop
      obtain ⟨x, hx, e1⟩ := reads_ren _ hr
      obtain ⟨t', ht', e2⟩ := tryOps_reads hop hx
      obtain ⟨t, ht, e3, _⟩ := tries_mem ht'
      rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨_, hge⟩
      · refine hM.psrc e.head (Pole.cel q.1) r z bz0 ?_ ?_ (hk ▸ hf0) hz0
        · rw [reqOps_some hinj he]
          unfold reqOne
          exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
        · show r ∈ [unproxy s.g.cond q.1]
          rw [e1, e2, e3, e4]
          exact List.mem_singleton.2 rfl
      · intro hpar
        have hlt := (midView_lt hM (reqOps_lt hok hinj) hz0).1 r (List.mem_append_left _ hpar)
        rw [e1, e2, e3, unproxy_ge hok hge] at hlt
        omega
    · rw [preCut_ne _ _ hk] at hop
      exact hM.psrc k op r z bz0 hop hr hf0 hz0
  · -- rsrc
    intro k k' op r hop hr
    show unproxy g1.cond r ∉ _
    rw [hcd]
    intro hmem
    obtain ⟨k'', hd''⟩ := DS k' _ hmem
    by_cases hk : k = e.head
    · rw [hk, preCut_head] at hop
      obtain ⟨t', ht', e2⟩ := tryOps_reads hop hr
      obtain ⟨t, ht, e3, _⟩ := tries_mem ht'
      rcases CS.tsrc t ht with ⟨q, hq, e4⟩ | ⟨_, hge⟩
      · rw [e2, e3, e4] at hd''
        refine hM.rsrc e.head k'' (Pole.cel q.1) q.1 ?_ ?_ hd''
        · rw [reqOps_some hinj he]
          unfold reqOne
          exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
        · show q.1 ∈ [q.1]
          exact List.mem_singleton.2 rfl
      · have := dlt k'' _ hd''
        rw [e2, e3, unproxy_ge hok hge] at this
        omega
    · rw [preCut_ne _ _ hk] at hop
      exact hM.rsrc k k'' op r hop hr hd''
  · -- par
    intro k b hb
    rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
    · rw [hbe]; exact List.nodup_nil
    · exact hM.par k b hb0
  · -- two
    intro k b j hb htw hj
    obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
    exact hM.two k b0 j hb0 (by rw [hfin]; exact htw) (by rw [hfin]; exact hj)
  · -- arity
    intro k b j b2 hb hj hb2
    obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
    obtain ⟨b20, hb20, _, hpar⟩ := hold j.there b2 hb2
    rw [← hpar]
    exact hM.arity k b0 j b20 hb0 (by rw [hfin]; exact hj) hb20
  · -- proxy, the definitions
    intro k b hb r hr
    show HoonMap.get g1.cond r = none
    rw [hcd]
    rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
    · rw [hbe] at hr
      have hr : r ∈ ([] : List Nat) ++ (bH.body ++ (opsC ++ softMoves topsC)).filterMap aliasDst := hr
      rw [List.nil_append, List.filterMap_append] at hr
      rcases List.mem_append.1 hr with c | c
      · exact hM.proxy.1 e.head bH hbH r (List.mem_append_right _ c)
      · exact wnp r c
    · exact hM.proxy.1 k b hb0 r hr
  · -- proxy, the bases
    intro k e' hk
    have hk : HoonMap.get g1.cond k = some e' := hk
    show HoonMap.get g1.cond e'.1 = none
    rw [hcd] at hk ⊢
    exact hM.proxy.2 k e' hk
  · -- given, below re-gen
    intro r hr
    have := hM.given.2.1 r hr
    refine ⟨by show HoonMap.get g1.cond r = none; rw [hcd]; exact this.1, ?_⟩
    show r < g1.re
    omega
  · -- given, no block defines one
    intro r hr k b hb hd
    rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
    · rw [hbe] at hd
      have hd : r ∈ ([] : List Nat) ++ (bH.body ++ (opsC ++ softMoves topsC)).filterMap aliasDst := hd
      rw [List.nil_append, List.filterMap_append] at hd
      rcases List.mem_append.1 hd with c | c
      · exact hM.given.2.2 r hr e.head bH hbH (List.mem_append_right _ c)
      · rcases wdstW r c with ⟨q, hq, c'⟩ | c'
        · refine hM.gpre r hr e.head ?_
          rw [reqOps_some hinj he, reqOne_dsts]
          exact List.mem_flatMap.2 ⟨q, hq, c'⟩
        · have := (hM.given.2.1 r hr).2; omega
    · exact hM.given.2.2 r hr k b hb0 hd
  · -- ent
    obtain ⟨b, hb, hp⟩ := hM.ent
    by_cases hk : ent = e.head
    · exact ⟨_, by rw [hget, ite_eq_left hk], rfl⟩
    · exact ⟨b, by rw [hget, ite_eq_right hk]; exact hb, hp⟩
  · -- regs, the definitions
    intro k b hb x hx
    show x < g1.re
    rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
    · rw [hbe] at hx
      have hx : x ∈ ([] : List Nat) ++ (([] : List Nat) ++
          (bH.body ++ (opsC ++ softMoves topsC)).filterMap aliasDst) := hx
      rw [List.nil_append, List.nil_append, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with c | c
      · have := hM.regs.1 e.head bH hbH x (List.mem_append_right _ (List.mem_append_right _ c)); omega
      · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
        exact wreg op (List.mem_append_left _ hop) x (aliasDst_regs hd)
    · have := hM.regs.1 k b hb0 x hx; omega
  · -- regs, the registers named
    intro k b hb x hx
    show x < g1.re
    rcases hcase k b hb with ⟨_, hbe⟩ | ⟨_, hb0⟩
    · rw [hbe] at hx
      have hx : x ∈ (bH.body ++ (opsC ++ softMoves topsC)).flatMap poleRegs ++ finRegs bH.fin := hx
      rw [List.flatMap_append] at hx
      rcases List.mem_append.1 hx with c | c
      · rcases List.mem_append.1 c with c | c
        · have := hM.regs.2.1 e.head bH hbH x (List.mem_append_left _ c); omega
        · obtain ⟨op, hop, hxo⟩ := List.mem_flatMap.1 c
          exact wreg op (List.mem_append_left _ hop) x hxo
      · have := hM.regs.2.1 e.head bH hbH x (List.mem_append_right _ c); omega
    · have := hM.regs.2.1 k b hb0 x hx; omega
  · -- regs, cond
    intro k e' hk
    have hk : HoonMap.get g1.cond k = some e' := hk
    rw [hcd] at hk
    have := hM.regs.2.2 k e' hk
    show k < g1.re ∧ e'.1 < g1.re
    omega
  · -- args
    intro k b j r hb hj hr k'
    obtain ⟨b0, hb0, hfin, _⟩ := hold k b hb
    show unproxy g1.cond r ∉ _
    rw [hcd]
    intro hmem
    obtain ⟨k'', hd''⟩ := DS k' _ hmem
    exact hM.args k b0 j r hb0 (by rw [hfin]; exact hj) hr k'' hd''
  · -- gpre
    intro r hr k hmem
    obtain ⟨k'', hd''⟩ := DS k _ hmem
    exact hM.gpre r hr k'' hd''
  · -- view
    have hvoth : ∀ k, k ≠ e.head →
        midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
          (preCut s.soft e.head (tryOps (softTriesP topsC))) k = midView s.g ent giv (reqOps s.soft) k := by
      intro k hk
      unfold midView
      by_cases h0 : k = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        show (HoonMap.get (HoonMap.put g1.blocks e.head _) k).map _ = _
        rw [hget, ite_eq_right hk, preCut_ne _ _ hk, hcd]
    by_cases h0 : e.head = 0
    · have : midView { g1 with blocks := HoonMap.put g1.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin) } ent giv
          (preCut s.soft e.head (tryOps (softTriesP topsC))) = midView s.g ent giv (reqOps s.soft) := by
        funext k
        by_cases hk : k = e.head
        · unfold midView
          rw [ite_eq_left (hk.trans h0), ite_eq_left (hk.trans h0)]
        · exact hvoth k hk
      rw [this]
      exact hM.view
    · refine gInv_swap (h := e.head) (par := []) (body := bH.body.map (renPole (unproxy s.g.cond)))
        (A := (reqOne e).map (renPole (unproxy s.g.cond)))
        (B := ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).map (renPole (unproxy s.g.cond)))
        (fin := renFin (unproxy s.g.cond) bH.fin) hM.view ?_ ?_ hvoth ?_ ?_ ?_ ?_
      · unfold midView
        rw [ite_eq_right h0, hbH, reqOps_some hinj he]
        simp only [Option.map_some, hpH, List.map_nil, List.map_append]
      · unfold midView
        rw [ite_eq_right h0]
        show (HoonMap.get (HoonMap.put g1.blocks e.head _) e.head).map _ = _
        rw [hget, ite_eq_left rfl, preCut_head, hcd]
        simp only [Option.map_some, List.map_nil, List.map_append, List.append_assoc]
      · -- hsub
        intro r hr
        rw [defs_ren, reqOne_dsts] at hr
        rw [defs_ren]
        obtain ⟨x, hx, e'⟩ := List.mem_map.1 hr
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
        exact List.mem_map.2 ⟨x, wcov q hq x hxq, e'⟩
      · -- hnd
        rw [defs_ren]
        have : (((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst).map
            (unproxy s.g.cond) =
            ((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst := by
          conv => rhs; rw [← List.map_id (((opsC ++ softMoves topsC) ++ tryOps (softTriesP topsC)).filterMap aliasDst)]
          exact List.map_congr_left fun d hd => ufix d hd
        rw [this]
        exact wnd
      · -- hnew
        intro r hr hnA
        rw [defs_ren] at hr
        obtain ⟨d, hd, e'⟩ := List.mem_map.1 hr
        rw [ufix d hd] at e'
        subst e'
        have hge : s.g.re ≤ d := by
          rcases wdst d hd with ⟨q, hq, c⟩ | c
          · refine absurd ?_ hnA
            rw [defs_ren, reqOne_dsts]
            exact List.mem_map.2 ⟨d, List.mem_flatMap.2 ⟨q, hq, c⟩, unproxy_fix (hR.nprox q hq d c)⟩
          · exact c.1
        refine ⟨fun hdf => ?_, fun k b i hb hrd => ?_⟩
        · obtain ⟨k, b, hb, hdb⟩ := hdf
          have := (midView_lt hM (reqOps_lt hok hinj) hb).1 d hdb
          omega
        · have := (midView_lt hM (reqOps_lt hok hinj) hb).2 i d hrd
          omega
      · -- hread
        intro i op r hop hr
        rcases (wrd.ren (unproxy s.g.cond)).get i op r hop hr with ⟨x, ⟨q, hq, e1⟩, e2⟩ | c
        · right
          subst e1
          subst e2
          refine ⟨fun hB => ?_, ?_⟩
          · rw [defs_ren] at hB
            obtain ⟨d, hd, e'⟩ := List.mem_map.1 hB
            rw [ufix d hd] at e'
            rcases wdst d hd with ⟨q', hq', c⟩ | c
            · exact hR.src q hq q' hq' (by rw [← e']; exact c)
            · have := unproxy_lt hM.regs.2.2 (hsreq q hq).1
              omega
          · have hmem : renPole (unproxy s.g.cond) (Pole.cel q.1) ∈
                (reqOne e).map (renPole (unproxy s.g.cond)) :=
              List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
            obtain ⟨i', hi'⟩ := List.getElem?_of_mem hmem
            refine ⟨i', _, hi', ?_⟩
            show unproxy s.g.cond q.1 ∈ [unproxy s.g.cond q.1]
            exact List.mem_singleton.2 rfl
        · exact Or.inl c

end Formalization.SkaModel.Total
