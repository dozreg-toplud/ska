import lemmas.RunS.RunSimSet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for a tail call on the free path (Fable 5.2, 2026-12-17, track RN1, twenty-fourth run)

Item B of the plan, debt D23.  A tail call (kind 1) that `+soft-emit` closes with tries on the FREE path
(`+soft-free` says yes, Hoon lines 5600 to 5612): the cuts and the moves stay in the head, the block of the bond
is as it was, and `last` goes on to the tries, each of which fills as far as its noun goes and leaves for `fail`
when it does not fit.  In the executed sets this is the path of EVERY open call with a try (harness H41, row
`eFreeYes`: 36,273 calls, 0 on the flag path).

1. `softFreeF_body`: what `+soft-free` says of the block of the bond; `fillTries_rel`, `fillTries_uniq_get`:
   the tries in any order; `freeSem_tries`: the tries of the free path are `fillTries` when every noun fits.
2. `free_seg`: the closed segment (the cuts and the moves); `softFree_static`, `freeFold_ext`: the text.
3. `SubjFreeOK`: (SUBJ) on the free path, the one hypothesis about the path where a part handed on does not
   fit (executed: rows `eFree*` of harness H41, 0 false).
4. `free_bond`: the block of the bond on the free path FOR EVERY KIND, against the closed ops of the cuts and
   the moves: a result on both sides; or every part fits and the closed code is at `plain` behind its tries; or a
   part does not fit, the open code has the subject of `softSubj` and the closed code is at `pes`, behind the
   walks and the ops of `+soft-cons`, with THAT noun, the two stores agreeing on `FailD` (below `re-gen`, off the needs of
   the requests and off what the body of the bond writes).  With it `softCuts_tries_regs`, `topMoves_get_out`,
   `softConsM_dst`, `hardCuts_own_req`.
5. `free1_run`: the law for a tail call, by `runSoft_sim_le` with `head_step` at the head of the call and
   `free_bond`.  Beside the premises of `flag1_run` it takes (NED-NOPROXY) (`hNP`, row `eProxyNed` of harness
   H42): `+soft-free` tests the registers as written, the run reads them through `cond.gen`.
6. `soft_emit_free1`: the same from the text of `+soft-emit`, under (FREE-YES).

Nothing here is executed. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `+soft-free` and the tries -/

/-- **`+soft-free` says yes**: no op of the first block names a register of `dfn`. -/
theorem softFreeF_body {blocks : TM Blob} {las o : Nat} {dfn : List Nat} {n : Nat} {b : Blob}
    (h : softFreeF blocks las dfn n [o] [] = some true) (hol : o ≠ las) (hb : HoonMap.get blocks o = some b) :
    ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x ∉ dfn := by
  cases n with
  | zero => simp [softFreeF] at h
  | succ n =>
    rw [softFreeF] at h
    rw [if_neg (by simp [hol])] at h
    simp only [hb] at h
    split at h
    · cases h
    · rename_i hany
      intro p hp x hx hd
      apply hany
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨p, hp, x, hx, hd⟩

/-- The registers that `+soft-emit` hands to `+soft-free`. -/
theorem mem_dfn {L : List (Nat × Nat × Need)} {y : Nat} :
    y ∈ (L.map fun (_, _, n) => flattenNeed n).flatten ↔ ∃ t ∈ L, y ∈ flattenNeed t.2.2 := by
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l, ⟨⟨q, r, n⟩, ht, rfl⟩, hy⟩
    exact ⟨(q, r, n), ht, hy⟩
  · rintro ⟨⟨q, r, n⟩, ht, hy⟩
    exact ⟨_, ⟨(q, r, n), ht, rfl⟩, hy⟩

theorem flatMap_nodup_uniq {α β : Type} (f : α → List β) : ∀ (l : List α), (l.flatMap f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, ∀ y, y ∈ f a → y ∈ f b → a = b
  | [], _, a, ha, _, _, _, _, _ => by cases ha
  | x :: l, hn, a, ha, b, hb, y, hya, hyb => by
    rw [List.flatMap_cons] at hn
    obtain ⟨_, n2, n3⟩ := List.nodup_append.1 hn
    rcases List.mem_cons.1 ha with e1 | ha <;> rcases List.mem_cons.1 hb with e2 | hb
    · rw [e1, e2]
    · rw [e1] at hya
      exact (n3 y hya y (List.mem_flatMap.2 ⟨b, hb, hyb⟩) rfl).elim
    · rw [e2] at hyb
      exact (n3 y hyb y (List.mem_flatMap.2 ⟨a, ha, hya⟩) rfl).elim
    · exact flatMap_nodup_uniq f l n2 a ha b hb y hya hyb

/-- One try on two stores: the same at a register of its need, and where the stores are the same. -/
theorem tryStep_rel (t : Nat × Noun × Need) (m1 m2 : Regs) (x : Nat)
    (hx : x ∈ flattenNeed t.2.2 ∨ HoonMap.get m1 x = HoonMap.get m2 x) :
    HoonMap.get (tryStep t m1) x = HoonMap.get (tryStep t m2) x := by
  unfold tryStep
  have h1 := fillNeed_isSome whole t.2.2 t.2.1 m1
  have h2 := fillNeed_isSome whole t.2.2 t.2.1 m2
  cases e1 : fillNeed whole t.2.2 t.2.1 m1 with
  | none =>
    cases e2 : fillNeed whole t.2.2 t.2.1 m2 with
    | none =>
      show HoonMap.get (rests _ _ m1) x = HoonMap.get (rests _ _ m2) x
      by_cases hin : x ∈ flattenNeed t.2.2
      · rw [rests_get_mem _ _ _ _ hin, rests_get_mem _ _ _ _ hin]
      · rw [rests_get _ _ _ _ hin, rests_get _ _ _ _ hin]
        exact hx.resolve_left hin
    | some a2 =>
      rw [e1] at h1; rw [e2] at h2; rw [← h2] at h1; cases h1
  | some a1 =>
    cases e2 : fillNeed whole t.2.2 t.2.1 m2 with
    | none =>
      rw [e1] at h1; rw [e2] at h2; rw [← h2] at h1; cases h1
    | some a2 => exact fillNeed_rel whole _ _ m1 m2 a1 a2 e1 e2 x hx

/-- The tries on two stores: the same at a register of a need, and where the stores are the same. -/
theorem fillTries_rel : ∀ (T : List (Nat × Noun × Need)) (m1 m2 : Regs) (x : Nat),
    ((∃ t ∈ T, x ∈ flattenNeed t.2.2) ∨ HoonMap.get m1 x = HoonMap.get m2 x) →
    HoonMap.get (fillTries T m1) x = HoonMap.get (fillTries T m2) x
  | [], m1, m2, x, h => h.elim (fun ⟨t, ht, _⟩ => by cases ht) id
  | t :: T, m1, m2, x, h => by
    rw [fillTries_cons, fillTries_cons]
    apply fillTries_rel T
    by_cases hT : ∃ t' ∈ T, x ∈ flattenNeed t'.2.2
    · exact Or.inl hT
    · refine Or.inr (tryStep_rel t m1 m2 x ?_)
      rcases h with ⟨t', ht', hx⟩ | h
      · rcases List.mem_cons.1 ht' with e | ht'
        · rw [← e]; exact Or.inl hx
        · exact (hT ⟨t', ht', hx⟩).elim
      · exact Or.inr h

/-- A register that one try alone names holds, behind the tries in any order and on any store, what that try
puts there. -/
theorem fillTries_uniq_get : ∀ (T : List (Nat × Noun × Need)) (t : Nat × Noun × Need) (y : Nat), t ∈ T →
    y ∈ flattenNeed t.2.2 → (∀ t' ∈ T, y ∈ flattenNeed t'.2.2 → t' = t) → ∀ (m m0 : Regs),
    HoonMap.get (fillTries T m) y = HoonMap.get (tryStep t m0) y
  | [], t, y, ht, _, _, _, _ => by cases ht
  | t0 :: T, t, y, ht, hy, hu, m, m0 => by
    rw [fillTries_cons]
    by_cases hT : ∃ t' ∈ T, y ∈ flattenNeed t'.2.2
    · obtain ⟨t', ht', hy'⟩ := hT
      have e := hu t' (List.mem_cons_of_mem _ ht') hy'
      rw [← e]
      exact fillTries_uniq_get T t' y ht' hy'
        (fun t'' h1 h2 => (hu t'' (List.mem_cons_of_mem _ h1) h2).trans e.symm) _ m0
    · have e0 : t0 = t := by
        rcases List.mem_cons.1 ht with e | h
        · exact e.symm
        · exact (hT ⟨t, h, hy⟩).elim
      rw [← e0]
      rw [fillTries_get_out T _ y (fun t' ht' hy' => hT ⟨t', ht', hy'⟩)]
      exact tryStep_rel t0 m m0 y (Or.inl (by rw [e0]; exact hy))

/-- **The tries of the free path** on a store where the sources hold the nouns `LV`: `freeSem` answers, with
the flag "every noun fits"; it changes registers of the needs only; and where every noun fits its store is
`fillTries` of the tries, last first. -/
theorem freeSem_tries (u : Nat → Nat) (m : Regs) : ∀ {L : List (Nat × Nat × Need)}
    {LV : List (Nat × Noun × Need)},
    All2 (fun t c => t.2.2 = c.2.2 ∧ read (u t.2.1) m = some c.2.1) L LV →
    (∀ t ∈ L, ∀ t' ∈ L, u t.2.1 ∉ flattenNeed t'.2.2) →
    ∃ mE, freeSem u L m = some (mE, LV.all fun c => fits c.2.2 c.2.1) ∧
      (∀ y, (∀ t ∈ L, y ∉ flattenNeed t.2.2) → HoonMap.get mE y = HoonMap.get m y) ∧
      ((LV.all fun c => fits c.2.2 c.2.1) = true →
        ∀ y, HoonMap.get mE y = HoonMap.get (fillTries LV.reverse m) y) := by
  intro L LV h
  induction h with
  | nil => intro _; exact ⟨m, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | @cons t c l l' hr _ ih =>
    intro hs
    obtain ⟨q, r, ned⟩ := t
    obtain ⟨q', v, ned'⟩ := c
    obtain ⟨e2, e3⟩ := hr
    have e2' : ned = ned' := e2
    subst e2'
    have e3' : read (u r) m = some v := e3
    obtain ⟨mE', h1, hfr, hal⟩ := ih (fun t ht t' ht' => hs t (List.mem_cons_of_mem _ ht) t'
      (List.mem_cons_of_mem _ ht'))
    have hstep : freeSem u ((q, r, ned) :: l) m = (freeSem u l m).bind fun p =>
        if p.2 = true then
          (read (u r) p.1).bind fun x => (fillNeed whole (trim ned x) x p.1).map fun mF => (mF, fits ned x)
        else some p := rfl
    rw [hstep, h1]
    simp only [Option.bind_some, List.all_cons]
    cases hall : (l'.all fun c => fits c.2.2 c.2.1) with
    | false =>
      refine ⟨mE', by simp, fun y hy => hfr y (fun t ht => hy t (List.mem_cons_of_mem _ ht)), fun hc => ?_⟩
      simp at hc
    | true =>
      have hrd : read (u r) mE' = some v := by
        rw [read_congr (hfr _ (fun t ht => hs (q, r, ned) (List.mem_cons_self ..) t (List.mem_cons_of_mem _ ht)))]
        exact e3'
      have hsm : (fillNeed whole (trim ned v) v mE').isSome = true := by
        rw [fillNeed_isSome]; exact fits_trim ned v
      cases hf : fillNeed whole (trim ned v) v mE' with
      | none => rw [hf] at hsm; cases hsm
      | some mF =>
        refine ⟨mF, by simp [hrd, hf], fun y hy => ?_, fun hc y => ?_⟩
        · rw [fillNeed_get whole _ _ _ _ hf y (fun hm => hy (q, r, ned) (List.mem_cons_self ..)
            (trim_regs ned v y hm))]
          exact hfr y (fun t ht => hy t (List.mem_cons_of_mem _ ht))
        · have hfit : fits ned v = true := by simpa using hc
          rw [trim_fits ned v hfit] at hf
          rw [List.reverse_cons, fillTries_append]
          show HoonMap.get mF y = HoonMap.get (tryStep (q', v, ned) (fillTries l'.reverse m)) y
          have hsm2 : (fillNeed whole ned v (fillTries l'.reverse m)).isSome = true := by
            rw [fillNeed_isSome]; exact hfit
          unfold tryStep
          cases hf2 : fillNeed whole ned v (fillTries l'.reverse m) with
          | none => rw [hf2] at hsm2; cases hsm2
          | some a2 => exact fillNeed_rel whole _ _ _ _ _ _ hf hf2 y (Or.inr (hal hall y))

/-! ## 2. The closed segment and the text -/

/-- **The closed segment of the free path**: the ops of the cuts and the moves, behind the body of the head.
Where the cuts crash, they crash.  Else they leave a store that below `re-gen` is the moves of the parts handed
on over `fillOwn`, with every part handed on in its register; and the registers of the static tops are those of
the needs of the requests, their sources apart from them. -/
theorem free_seg {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (a a' : Regs) (hag : Agree s.g.re a a') (V : Nat → Noun)
    (hr : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1))) :
    match hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
    | none => ∃ mX, runOps O scry st a' tr ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) =
        some (Tone.two tr, mX, tr, st)
    | some H => ∃ mK, runOps O scry st a' tr ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) =
          some (Tone.zero (A 0), mK, tr, st) ∧
        (∀ y, y < s.g.re → HoonMap.get mK y =
          HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a)) y) ∧
        All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mK = some c.2.1) topsC
          H.tops ∧
        ∀ t ∈ topsC, (∀ d ∈ flattenNeed t.2.2, ∃ q ∈ e.req, d ∈ flattenNeed q.2.1) ∧
          (∀ q' ∈ e.req, unproxy s.g.cond t.2.1 ∉ flattenNeed q'.2.1) ∧ unproxy s.g.cond t.2.1 < g1.re ∧
          ((∃ q ∈ e.req, t.2.1 = q.1) ∨ s.g.re ≤ t.2.1) := by
  have hreq := hok.soft.req o e he
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have hr' : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) a' = some (V (condOrg s.g.cond q.1)) := by
    intro q hq
    rw [read_agree hag (unproxy_lt hok (hreq q (List.mem_reverse.1 hq)).1)]
    exact hr q hq
  have hK : (opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)) =
      opsC.map (renPole (unproxy s.g.cond)) ++ (softMoves topsC).map (renPole (unproxy s.g.cond)) :=
    List.map_append
  obtain ⟨_, _, R⟩ := cuts_run hok he hR hc O scry st tr a'
    ((softMoves topsC).map (renPole (unproxy s.g.cond))) V hr'
  rw [hK]
  cases hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
  | none =>
    rw [hH] at R
    exact R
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
    refine ⟨m2, er.trans hr2, fun y hy => ?_, ?_, fun t ht => ⟨hreg t ht, hsrcN t ht, hsrcU t ht, ?_⟩⟩
    · exact hf2 (fun y => y < s.g.re)
        (fun y hy => (P'.frame y hy).trans (fillOwn_agree H.own a a' hag y hy)) y hy
    · refine P'.tops.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, ?_⟩)
      rw [read_congr (hfr2 _ (fun t' ht' e2 => by
        obtain ⟨q', hq', hm'⟩ := hreg t' ht' _ (headReg_mem e2)
        exact hsrcN t ht q' hq' hm'))]
      exact hr1.2.2.1
    · obtain ⟨c, hc', hr1⟩ := P'.tops.mem_left t ht
      rcases hr1.2.2.2 with ⟨q, hq, e1⟩ | hge
      · exact Or.inl ⟨q, List.mem_reverse.1 hq, e1⟩
      · exact Or.inr hge

/-- **The free path of `+soft-emit`, unfolded**: the fold of `+mono-try-call`, then the head and `last`. -/
theorem softFree_static {c : SoftCall} {ops : List Pole} {fin : Termin} {tries : List (Nat × Nat × Need)}
    {nxt fail : Nat} {g g' : Gen TM}
    (h : (do
        let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) nxt
        emir c.head ⟨[], ops, fin⟩
        emir c.last ⟨[], [], Termin.hop (jmp0 first)⟩ : CM TM Unit) g = some ((), g')) :
    ∃ first gL, tries.foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) nxt g = some (first, gL) ∧
      (gL.drop = false →
        g' = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks c.head (Blob.mk [] ops fin)) c.last (Blob.mk [] [] (Termin.hop (jmp0 first))) }) := by
  obtain ⟨first, gL, h3, hc⟩ := bindC_some h
  obtain ⟨u1, g4, h4, h5⟩ := bindC_some hc
  have efun : (fun (nxt : Nat) (x : Nat × Nat × Need) => match x with
      | (_, r, n) => monoTryCall (Map := TM) n nxt r fail) = fun nx t => monoTryCall t.2.2 nx t.2.1 fail := by
    funext nx ⟨_, r, n⟩; rfl
  refine ⟨first, gL, by rw [← efun]; exact h3, fun hd => ?_⟩
  have h4' : some ((), if gL.drop then gL else
      { gL with blocks := HoonMap.put gL.blocks c.head (Blob.mk [] ops fin) }) = some (u1, g4) := h4
  have e4 := (Prod.mk.inj (Option.some.inj h4')).2
  have h5' : some ((), if g4.drop then g4 else
      { g4 with blocks := HoonMap.put g4.blocks c.last (Blob.mk [] [] (Termin.hop (jmp0 first))) }) =
      some ((), g') := h5
  have e5 := (Prod.mk.inj (Option.some.inj h5')).2
  rw [← e5, ← e4]
  simp [hd]

/-- The fold of `+mono-try-call`, statically. -/
theorem freeFold_ext (fail : Nat) : ∀ (L : List (Nat × Nat × Need)) (nxt : Nat) (g g' : Gen TM) (first : Nat),
    L.foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) nxt g = some (first, g') → g.drop = false →
    GExt g g'
  | [], nxt, g, g', first, h, hd => by
    have e : some (nxt, g) = some (first, g') := h
    cases e
    exact GExt.refl hd
  | t :: L, nxt, g, g', first, h, hd => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bindC_some h
    have x1 : GExt g g1 := monoTryLoop_ext fail t.2.2 t.2.1 nxt g g1 o1 h1 hd
    exact x1.trans (freeFold_ext fail L o1 g1 g' first h2 x1.drop)

/-! ## 3. (SUBJ) on the free path -/

/-- **(SUBJ) on the free path**, the path of an open call `e` at the block `o` where a part handed on does not
fit, as one hypothesis (the rows `eFree*` of harness H41 execute it at sample stores: `FreeBody`, `FreeSem`,
`FreeFlag`, `FreeSome`, `FreeSame`; 0 false).  `a` is a store at the end of the body of the head, in which the
sources of the recorded requests hold the nouns `V`; the cuts of the ops give `H` and a part does not fit; `mo`
is the store of the open code on entry to the block of the bond (`softFill`: a try per cell); `mK` is a store
of the closed code there: below `re-gen` the moves of the parts handed on over `fillOwn` (NO try has run), every
part handed on in its register.  Then the body `bodyO` of the block of the bond does not crash on `mo`; where
`softSubj` answers behind it, it answers a subject `S`; and the closed code runs the body on `mK` with the same
trace and state, its tries (`freeSem`) end with a failure on a store `mE`, and behind it the walks `wal` and the
ops `kon` of `+soft-cons` leave in `rub` the noun `S` itself (`KonOK`; the round of 2026-12-20: an equality of
subjects). -/
def SubjFreeOK (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall)
    (topsC : List (Nat × Nat × Need)) (N : Nat) (wal : List SoftWalk) (bodyO kon : List Pole) (rub : Nat) :
    Prop :=
  ∀ (V : Nat → Noun) (H : HCut) (st : σ) (tr : Trace) (a mo mK : Regs),
    (∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
      read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1))) →
    hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some H →
    (H.tops.all fun c => fits c.2.2 c.2.1) = false →
    softFill s rq o e a = some (some mo) →
    (∀ y, y < s.g.re → HoonMap.get mK y =
      HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a)) y) →
    All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mK = some c.2.1) topsC H.tops →
    ∀ (t : Tone) (mo3 : Regs) (tr2 : Trace) (st2 : σ),
      runOps O scry st mo tr bodyO = some (t, mo3, tr2, st2) →
      ∃ p, t = Tone.zero p ∧ ∀ w, softSubj s rq o e mo3 = some w → ∃ S, w = some S ∧
        ∃ p' mc3 mE, runOps O scry st mK tr bodyO = some (Tone.zero p', mc3, tr2, st2) ∧
          freeSem (unproxy s.g.cond) (softTriesP topsC) mc3 = some (mE, false) ∧
          KonOK O scry (unproxy s.g.cond) N wal kon rub st2 tr2 mE S

/-! ## 4. The block of the bond on the free path, for every kind -/

/-- The registers of the tries of the cut per cell of the requests in order are registers of their needs. -/
theorem softCuts_tries_regs (sur : NeedOrd) (k : Sock) (og : Nat → Nat) (V : Nat → Noun) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (C : Cut), softCuts sur k og V reqs = some C →
      ∀ t ∈ C.tries, ∀ r ∈ flattenNeed t.2.2, ∃ q ∈ reqs, r ∈ flattenNeed q.2.1
  | [], C, h, t, ht => by
    simp only [softCuts, Option.some.injEq] at h; subst h; cases ht
  | q :: rest, C, h, t, ht => by
    simp only [softCuts] at h
    obtain ⟨X, hX, h⟩ := optB_some h
    obtain ⟨Y, hY, h⟩ := optM_some h
    subst h
    intro r hr
    rcases List.mem_append.1 ht with h1 | h2
    · exact ⟨q, List.mem_cons.2 (Or.inl rfl), (softCut_regs sur k _ _ _ _ X hX).2 t h1 r hr⟩
    · obtain ⟨q', hq', hm⟩ := softCuts_tries_regs sur k og V rest Y hY t h2 r hr
      exact ⟨q', List.mem_cons_of_mem _ hq', hm⟩

/-- The moves of the parts handed on write the registers at the heads of their needs only. -/
theorem topMoves_get_out : ∀ (T : List (Nat × Noun × Need)) (m : Regs) (y : Nat),
    (∀ t ∈ T, headReg t.2.2 ≠ some y) →
    HoonMap.get (T.foldl (fun m t => topMove t m) m) y = HoonMap.get m y
  | [], _, _, _ => rfl
  | t :: T, m, y, h => by
    rw [List.foldl_cons, topMoves_get_out T _ y (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    have ht := h t (List.mem_cons_self ..)
    unfold topMove
    cases hh : headReg t.2.2 with
    | none => rfl
    | some d =>
      rw [hh] at ht
      have hne : y ≠ d := fun e => ht (by rw [e])
      simp [HoonMap.get_put, hne]

/-- **`+soft-cons` writes new registers only**: every register that an op of it writes is at or above `re-gen`
before (the ops are `%imm`s and `%con`s into registers that `+re` gave). -/
theorem softConsM_dst (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat),
      softConsM tom ned axe k g = some ((wal, kon, rub), g') →
      g.re ≤ g'.re ∧ ∀ d ∈ kon.filterMap Opt.aliasDst, g.re ≤ d ∧ d < g'.re
  | ned, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      cases hnn : needHasNone ned with
      | false =>
        simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hk
        have hk' : some ((([] : List SoftWalk), ([] : List Pole), r'), g) = some ((wal, kon, rub), g') := hk
        cases hk'
        exact ⟨Nat.le_refl _, fun d hd => by simp at hd⟩
      | true =>
        simp only [hnn, ↓reduceIte] at hk
        obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, { g with re := g.re + 1 }) = some (res, g1) := e1
        cases e1'
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨Nat.le_succ _, fun d hd => by simp at hd⟩
    | none =>
      cases ned with
      | this r =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨Nat.le_refl _, fun d hd => by simp at hd⟩
      | both r h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨Nat.le_refl _, fun d hd => by simp at hd⟩
      | lax a b c d =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        simp [crashM] at hk
      | none =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := e1
        cases e1'
        cases k with
        | void => simp [crashM] at hk
        | mk c d =>
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨Nat.le_succ _, fun x hx => ?_⟩
          simp [Opt.aliasDst] at hx
          subst hx
          exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      | pair h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
        obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
        obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
        have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (r, g3) := e3
        cases e3'
        have hk' := Option.some.inj hk
        cases hk'
        obtain ⟨l1, p1⟩ := softConsM_dst tom h _ _ g g1 wh oh rh e1
        obtain ⟨l2, p2⟩ := softConsM_dst tom t _ _ g1 g2 wt ot rt e2
        refine ⟨by show g.re ≤ g2.re + 1; omega, fun x hx => ?_⟩
        show g.re ≤ x ∧ x < g2.re + 1
        rw [List.filterMap_append, List.filterMap_append] at hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · have := p1 x hx; omega
        · have := p2 x hx; omega
        · simp [Opt.aliasDst] at hx
          subst hx; omega

/-- The registers that the cuts of the ops fill are registers of the needs of the requests. -/
theorem hardCuts_own_req {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole}
    {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (a : Regs) (V : Nat → Noun)
    (hr : ∀ q ∈ e.req.reverse, read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1)))
    {H : HCut} (hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some H) :
    ∀ x ∈ H.own, ∃ q ∈ e.req, x.1 ∈ flattenNeed q.2.1 := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨_, _, R⟩ := cuts_run hok he hR hc O scry st tr a [] V hr
  rw [hH] at R
  obtain ⟨m1, _, P⟩ := R
  have P' : CutsPost (unproxy s.g.cond) s.g.re s.g.re e.req.reverse a m1 H topsC := P
  intro x hx
  obtain ⟨q, hq, hm⟩ := P'.own x hx
  exact ⟨q, List.mem_reverse.1 hq, hm⟩

/-- **The registers on which the two codes agree behind a part that did not fit**: below `re-gen`, in the need
of no request, and not written by the body `bodyO` of the block of the bond. -/
def FailD (s : GenSf TM) (e : SoftCall) (bodyO : List Pole) (x : Nat) : Prop :=
  x < s.g.re ∧ (∀ q ∈ e.req, x ∉ flattenNeed q.2.1) ∧ x ∉ bodyO.filterMap Opt.aliasDst

set_option maxHeartbeats 6400000 in
/-- **The block of the bond of an open call on the free path, for every kind.**  `sP` is a state behind
`+soft-cons` with `fail0` (the ops `kon`, then a hop to `pes`) and the walks in front of it emitted (their head
is `fail`), the fold of `+mono-try-call` over it gives `first` and `gL`, and `bl'` is closed code that has the
block of the bond as it was, `last` as a hop to `first`, `fail0`, the walks (`WalksRun`), and the blocks of the
tries.  For a run of the block of the bond of the open code from a store `a3`
(`restX`: `softFill`, the body, `softJump` or the hop to `last`) and the closed ops of the cuts and the moves
on a store `a3'` that agrees with `a3` below `re-gen`, one of three:
* the open code ends there with a result (the cuts crash, or the body crashes or exits), and the closed code
  ends with the same;
* every part handed on fits: the open code is at `last`, the closed code is at `plain` behind its tries, and
  the stores agree below `re-gen`;
* a part does not fit: `softSubj` answers a subject `S` behind the body, the outcome of the open code is that
  of `softJump` there, and the closed code is at `pes` with `S` in `rubU`; where `kon` writes registers at or
  above `re-gen` only, the two stores agree on `FailD`. -/
theorem free_bond {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} {wal : List SoftWalk} {kon : List Pole} {N B rubU : Nat} {gL : Gen TM} {bl' : TM Blob}
    {first fail fail0 pes : Nat} {sP : GenSf TM}
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hreB : g1.re ≤ B) (hBP : B ≤ sP.g.re)
    (hokP : StOK sP) (pCond : sP.g.cond = s.g.cond) (pSoft : ∀ x, HoonMap.get sP.soft x = none)
    (hplP : e.plain < sP.g.bo) (hflP : fail < sP.g.bo)
    (hfold : (softTriesP topsC).foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) e.plain sP.g =
      some (first, gL))
    (hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
    (O : Oracle σ) (scry : Noun) (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o) (hXo' : X'.Inert o)
    (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXf : X'.Inert fail0) (hrqf : rq.filter (·.o == fail0) = [])
    (kO : HoonMap.get bl' o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩)
    (kL : HoonMap.get bl' e.last = some ⟨[], [], Termin.hop (jmp0 first)⟩)
    (kF : HoonMap.get bl' fail0 = some ⟨[], kon.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 pes)⟩)
    {MW : Nat} (hWR : WalksRun O scry bl' X' rq (unproxy s.g.cond) B MW wal fail fail0)
    (hwS : ∀ j ∈ wal, unproxy s.g.cond j.1 < B ∧ N ≤ j.2.2.2) (hsN : s.g.re ≤ N) (hNB : N ≤ B)
    (hbl : ∀ y, sP.g.bo ≤ y → y < gL.bo →
      HoonMap.get bl' y = HoonMap.get (unpM (⟨gL, sP.soft, sP.sofp⟩ : GenSf TM).g) y ∧ X'.Inert y ∧
        rq.filter (·.o == y) = [])
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hSubj : SubjFreeOK O scry s rq o e topsC N wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) rubU) :
    ∀ (st1 : σ) (tr1 : Trace) (a3 a3' : Regs) (x : BOut σ), Agree s.g.re a3 a3' →
      restX O scry X o ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ st1 a3 tr1 =
        some x →
      (∃ r, x = .inl r ∧
        (tailK O scry ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) (jmp0 o)
          (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O bl' X' rq scry)) = some r) ∨
      (∃ st2 a m' tr2, x = .inr (st2, a, tr2, jmp0 e.last) ∧
        (tailK O scry ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) (jmp0 o)
          (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O bl' X' rq scry)) =
          runSoft O bl' X' rq scry st2 m' tr2 (jmp0 e.plain) ∧ Agree s.g.re a m') ∨
      (∃ st2 mo3 b2 tr2 S, softSubj s rq o e mo3 = some (some S) ∧
        (∃ w, softJump O scry s rq o e st2 mo3 tr2 = some w ∧
          (match w with
            | some y => some y
            | Option.none => finStep O scry (Termin.hop (jmp0 e.last)) st2 mo3 tr2) = some x) ∧
        (tailK O scry ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) (jmp0 o)
          (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O bl' X' rq scry)) =
          runSoft O bl' X' rq scry st2 b2 tr2 (jmp0 pes) ∧
        read rubU b2 = some S ∧
        ((∀ d ∈ (kon.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, s.g.re ≤ d) →
          AgreeD (FailD s e (bO.body.map (renPole (unproxy s.g.cond)))) mo3 b2)) := by
  have sh := hok.dom.shape o e he
  obtain ⟨bO', hbO', hpO, hfO⟩ := sh.bond
  rw [hbO] at hbO'
  cases hbO'
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have hreq := hok.soft.req o e he
  have hloop : liftS ((softTriesP topsC).foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) e.plain)
      sP = some (first, ⟨gL, sP.soft, sP.sofp⟩) := by
    unfold liftS
    rw [hfold]
    rfl
  have uO : HoonMap.get (unpM s.g) o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [get_unpM, hbO]
    show some (renBlob _ bO) = _
    unfold renBlob; rw [hpO, hfO]; rfl
  have hRO := unpM_regs hok uO
  have hmemL : ∀ t ∈ softTriesP topsC, ∃ t0 ∈ topsC, t.1 = t0.1 ∧ t.2.1 = t0.2.1 ∧
      ∀ x ∈ flattenNeed t.2.2, x ∈ flattenNeed t0.2.2 := fun t ht => softTriesP_mem ht
  intro st1 tr1 a3 a3' x hag hx
  unfold restX at hx
  rw [hXo.1 a3] at hx
  simp only [softX, he] at hx
  cases hm : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a3) with
  | none =>
    have : softFill s rq o e a3 = none := by unfold softFill takenAt; rw [hm]; rfl
    rw [this] at hx; cases hx
  | some ts =>
    have hr := takeRec_reads hm
    generalize hV : (fun x => (read x a3).getD (A 0)) = V at hr
    have seg := free_seg hok he hR hc hsrc O scry st1 tr1 a3 a3' hag V (fun q hq => (hr q hq).2)
    cases hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse with
    | none =>
      rw [hH] at seg
      obtain ⟨mX, hmX⟩ := seg
      rw [softFill_crashS hok he hp hr hH] at hx
      simp only [Option.bind_some] at hx
      have ex := (Option.some.inj hx).symm
      subst ex
      refine Or.inl ⟨(Tone.two tr1, st1), rfl, ?_⟩
      show _ = runCont (runSoft O bl' X' rq scry) (.inl (Tone.two tr1, st1))
      simp only [tailK, hmX, Option.bind_some]
    | some H =>
      rw [hH] at seg
      obtain ⟨mK, eK, hlow, htops, hstat⟩ := seg
      have hrunK : (tailK O scry ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond))) (jmp0 o)
          (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O bl' X' rq scry)) =
          runSoft O bl' X' rq scry st1 mK tr1 ⟨[], o⟩ := by
        simp only [tailK, eK, Option.bind_some]
        rfl
      -- the run law of the tries
      obtain ⟨_, _, PL⟩ := soft_free_loop fail B (softTriesP topsC) e.plain sP
        ⟨gL, sP.soft, sP.sofp⟩ first hloop hokP (pSoft _) (pSoft _) hplP hflP hBP
        (fun t ht => by
          obtain ⟨t0, ht0, _, e2, hs⟩ := hmemL t ht
          rw [e2, pCond]
          refine ⟨by have := hsrc t0 ht0; omega, by have := (hstat t0 ht0).2.2.1; omega, fun k hk => ?_⟩
          obtain ⟨q, hq, hm'⟩ := (hstat t0 ht0).1 _ (hs _ hk)
          have hlt := (hreq q hq).2 _ hm'
          exact ⟨by omega, hR.nprox q hq k hm'⟩)
      obtain ⟨C, eC, tC, fC⟩ := softCuts_fitS hok he hH
      have esf : softFill s rq o e a3 = some (some (fillTries C.tries (fillOwn C.own a3))) := by
        rw [softFill_recs (condOrg s.g.cond) V hp hr, eC]; rfl
      rw [esf] at hx
      simp only [Option.bind_some] at hx
      have hT := hardCuts_tops _ _ _ _ _ H hH
      obtain ⟨ndC, ownC⟩ := softCuts_own_nodup _ _ _ _ _ C eC hR.nodup
      -- the body of the block of the bond writes no source of a part handed on
      have hsrcG : ∀ (t' : Tone) (mB : Regs) (tr' : Trace) (st' : σ),
          runOps O scry st1 mK tr1 (bO.body.map (renPole (unproxy s.g.cond))) = some (t', mB, tr', st') →
          ∀ t ∈ topsC, read (unproxy s.g.cond t.2.1) mB = read (unproxy s.g.cond t.2.1) mK := by
        intro t' mB tr' st' e2 t ht
        refine read_congr ((runOps_wrote _ _ _ _ _ _ _ _ e2).1 _ ?_)
        rcases (hstat t ht).2.2.2 with ⟨q, hq, e1'⟩ | hge
        · rw [e1']; exact hSB q hq
        · rw [unproxy_ge hok hge]
          intro hmem
          obtain ⟨p, hp1, hd⟩ := List.mem_filterMap.1 hmem
          have := hRO.body p hp1 _ (aliasDst_mem hd)
          omega
      have hfree0 : ∀ t ∈ softTriesP topsC, ∀ t' ∈ softTriesP topsC,
          unproxy s.g.cond t.2.1 ∉ flattenNeed t'.2.2 := by
        intro t ht t' ht' hm'
        obtain ⟨t0a, ht0a, _, e2a, _⟩ := hmemL t ht
        obtain ⟨t0b, ht0b, _, _, hsb⟩ := hmemL t' ht'
        obtain ⟨q', hq', hm2⟩ := (hstat t0b ht0b).1 _ (hsb _ hm')
        rw [e2a] at hm2
        exact (hstat t0a ht0a).2.1 q' hq' hm2
      cases hall : (H.tops.all fun c => fits c.2.2 c.2.1) with
      | true =>
        have hall' : ∀ t ∈ H.tops, fits t.2.2 t.2.1 = true := fun t ht => (List.all_eq_true.1 hall) t ht
        have t0 : C.tries = [] := tC.2 hall'
        have hnl := hardCuts_tops_nolax _ _ _ _ _ H hH (fun q hq => (hr q hq).1)
        have emo : fillTries C.tries (fillOwn C.own a3) = topsFill H.tops (fillOwn H.own a3) := by
          rw [t0, ← fC (fun t ht => ⟨hall' t ht, hnl t ht⟩) ndC a3]; rfl
        have hTnd := (hardCuts_tops_nodup _ _ _ _ _ H hH).nodup hR.nodup
        have hmoCF : ∀ y, HoonMap.get (fillTries C.tries (fillOwn C.own a3)) y =
            HoonMap.get (fillTries (H.tops.filterMap topTry)
              (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a3))) y := by
          intro y
          rw [emo]
          exact (closedFill_fit H.tops _ (fun t ht => ⟨hall' t ht, (hT t ht).2⟩) hTnd y).symm
        have hTA := tries_all2 htops
        have hLVdfn : ∀ c ∈ H.tops.filterMap topTry, ∀ y ∈ flattenNeed c.2.2,
            y ∈ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten := by
          intro c hc' y hy
          obtain ⟨t, ht, hrt⟩ := hTA.mem_right c hc'
          exact mem_dfn.2 ⟨t, ht, by rw [hrt.1]; exact hy⟩
        have huq : ∀ c1 ∈ H.tops.filterMap topTry, ∀ c2 ∈ H.tops.filterMap topTry, ∀ y,
            y ∈ flattenNeed c1.2.2 → y ∈ flattenNeed c2.2.2 → c2 = c1 := by
          intro c1 h1 c2 h2 y y1 y2
          obtain ⟨d1, hd1, e1⟩ := List.mem_filterMap.1 h1
          obtain ⟨d2, hd2, e2⟩ := List.mem_filterMap.1 h2
          have ed := flatMap_nodup_uniq (fun t : Nat × Noun × Need => flattenNeed t.2.2) H.tops hTnd d1 hd1
            d2 hd2 y (topTry_sub e1 y y1) (topTry_sub e2 y y2)
          rw [ed] at e1
          rw [e1] at e2
          exact (Option.some.inj e2).symm
        have hbody : ∀ p ∈ bO.body.map (renPole (unproxy s.g.cond)), ∀ x ∈ Opt.poleRegs p,
            x < s.g.re ∧ x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten := by
          intro p hp' x hx'
          refine ⟨hRO.body p hp' x hx', fun hd => ?_⟩
          obtain ⟨p0, hp0, ep⟩ := List.mem_map.1 hp'
          rw [← ep, poleRegs_renPole] at hx'
          obtain ⟨x0, hx0, ex0⟩ := List.mem_map.1 hx'
          have hraw := hFB p0 hp0 x0 hx0
          rw [← ex0] at hd
          obtain ⟨t, ht, hy⟩ := mem_dfn.1 hd
          obtain ⟨t0', ht0, _, _, hs⟩ := hmemL t ht
          obtain ⟨q, hq, hm'⟩ := (hstat t0' ht0).1 _ (hs _ hy)
          cases hcx : HoonMap.get s.g.cond x0 with
          | none =>
            have eu : unproxy s.g.cond x0 = x0 := by unfold unproxy; rw [hcx]
            rw [eu] at hd; exact hraw hd
          | some c =>
            have eu : unproxy s.g.cond x0 = c.1 := by unfold unproxy; rw [hcx]
            rw [eu] at hm'; exact hNP x0 c hcx q hq hm'
        have hAD : AgreeD (fun x => x < s.g.re ∧
            x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
            (fillTries C.tries (fillOwn C.own a3)) mK := by
          intro y hy
          rw [hlow y hy.1, hmoCF y]
          exact (fillTries_get_out _ _ y (fun c hc' hm' => hy.2 (hLVdfn c hc' y hm'))).symm
        rcases (runOps_agreeD O scry _ hbody st1 _ mK tr1 hAD).cases with
          ⟨e1, _⟩ | ⟨t, a, a', tr2, st2, e1, e2, hA2, hU, hU'⟩
        · rw [e1] at hx; cases hx
        · rw [e1] at hx
          simp only [Option.bind_some] at hx
          cases t with
          | zero v =>
            simp only at hx
            rw [hXo.2] at hx
            simp only [softX, he] at hx
            have hr3 : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
                read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1)) := by
              intro q hq
              refine ⟨(hr q hq).1, ?_⟩
              have hq' := List.mem_reverse.1 hq
              have w := (runOps_wrote _ _ _ _ _ _ _ _ e1).1 _ (hSB q hq')
              rw [read_congr w, t0]
              show read _ (fillOwn C.own a3) = _
              rw [read_congr (fillOwn_get_notin C.own a3 _ (fun x hx' e2 => by
                obtain ⟨q2, hq2, hm2⟩ := ownC x hx'
                exact hR.src q hq' q2 (List.mem_reverse.1 hq2) (by rw [← e2]; exact hm2)))]
              exact (hr q hq).2
            rw [softJump_fitS O scry hok he st2 tr2 hp hr3 hH hall'] at hx
            simp only [Option.bind_some, finStep] at hx
            have ex := (Option.some.inj hx).symm
            subst ex
            -- the tries of the closed code, behind the body
            have hTA' : All2 (fun t c => t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) a' = some c.2.1)
                (softTriesP topsC) (H.tops.filterMap topTry) :=
              tries_all2 (htops.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, by
                rw [hsrcG _ _ _ _ e2 t ht]; exact hr1.2.2⟩))
            obtain ⟨mE, hsem, hEfr, hEall⟩ := freeSem_tries (unproxy s.g.cond) a' hTA' hfree0
            have hfa : ((H.tops.filterMap topTry).all fun c => fits c.2.2 c.2.1) = true := by
              rw [fits_tops]; exact hall
            rw [hfa] at hsem
            have hEall' := hEall hfa
            obtain ⟨m', hm'r, hm'a⟩ := PL O scry bl' X' rq hbl st2 a' a' mE tr2 true (fun _ _ => rfl)
              (by rw [pCond]; exact hsem)
            rw [if_pos rfl] at hm'r
            refine Or.inr (Or.inl ⟨st2, a, m', tr2, rfl, ?_, ?_⟩)
            · rw [hrunK]
              exact (runSoft_hopB kO hXo' hrqo e2).trans
                ((runSoft_hopB kL hXl' hrql (v := A 0) (m2 := a') (tr2 := tr2) (st2 := st2) rfl).trans hm'r)
            · intro y hy
              rw [hm'a y (by omega)]
              by_cases hd : y ∈ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
              · obtain ⟨t, ht, hyt⟩ := mem_dfn.1 hd
                obtain ⟨c, hc', hrc⟩ := hTA'.mem_left t ht
                have hyc : y ∈ flattenNeed c.2.2 := by rw [← hrc.1]; exact hyt
                rw [hEall' y, hU y (fun h => h.2 hd), hmoCF y]
                rw [fillTries_uniq_get _ c y (List.mem_reverse.2 hc') hyc
                    (fun c' hc2 hy2 => huq c hc' c' (List.mem_reverse.1 hc2) y hyc hy2) _ a',
                  fillTries_uniq_get _ c y hc' hyc (fun c' hc2 hy2 => huq c hc' c' hc2 y hyc hy2) _ a']
              · rw [hEfr y (fun t ht hm' => hd (mem_dfn.2 ⟨t, ht, hm'⟩))]
                exact hA2 y ⟨hy, hd⟩
          | one v =>
            simp only at hx
            have ex := (Option.some.inj hx).symm
            subst ex
            refine Or.inl ⟨(Tone.one v, st2), rfl, ?_⟩
            rw [hrunK]
            exact runSoft_hop_stop kO hXo' hrqo e2 (fun v h => by cases h)
          | two v =>
            simp only at hx
            have ex := (Option.some.inj hx).symm
            subst ex
            refine Or.inl ⟨(Tone.two v, st2), rfl, ?_⟩
            rw [hrunK]
            exact runSoft_hop_stop kO hXo' hrqo e2 (fun v h => by cases h)
      | false =>
        have SJ := hSubj V H st1 tr1 a3 _ mK hr hH hall esf hlow htops
        cases hbo : runOps O scry st1 (fillTries C.tries (fillOwn C.own a3)) tr1
            (bO.body.map (renPole (unproxy s.g.cond))) with
        | none => rw [hbo] at hx; cases hx
        | some w0 =>
          obtain ⟨t, mo3, tr2, st2⟩ := w0
          rw [hbo] at hx
          obtain ⟨p, ep, SJ2⟩ := SJ t mo3 tr2 st2 hbo
          subst ep
          simp only [Option.bind_some] at hx
          rw [hXo.2] at hx
          simp only [softX, he] at hx
          obtain ⟨w, hw, hF⟩ := optB_some hx
          have hw' := hw
          rw [softJump_subj] at hw'
          cases hsub : softSubj s rq o e mo3 with
          | none => rw [hsub] at hw'; cases hw'
          | some ws =>
            obtain ⟨S, eS, p', mc3, mE, hb2, hsem, hK⟩ := SJ2 ws hsub
            subst eS
            obtain ⟨m', hm'r, hm'a⟩ := PL O scry bl' X' rq hbl st2 mc3 mc3 mE tr2 false (fun _ _ => rfl)
              (by rw [pCond]; exact hsem)
            rw [if_neg (by decide)] at hm'r
            obtain ⟨mW, b2, rW, fW, e2, hrb'⟩ := walks_kon hWR (fun j hj => (hwS j hj).1)
              (fun j hj => (hwS j hj).2) hNB hK m' hm'a
            · refine Or.inr (Or.inr ⟨st2, mo3, b2, tr2, S, hsub, ⟨w, hw, hF⟩, ?_, hrb', ?_⟩)
              · rw [hrunK]
                exact (runSoft_hopB kO hXo' hrqo hb2).trans
                  ((runSoft_hopB kL hXl' hrql (v := A 0) (m2 := mc3) (tr2 := tr2) (st2 := st2) rfl).trans
                    (hm'r.trans (rW.trans (runSoft_hopB kF hXf hrqf e2))))
              · intro hkonD y hy
                obtain ⟨hy1, hy2, hy3⟩ := hy
                have hTA' : All2 (fun t c => t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mc3 = some c.2.1)
                    (softTriesP topsC) (H.tops.filterMap topTry) :=
                  tries_all2 (htops.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, by
                    rw [hsrcG _ _ _ _ hb2 t ht]; exact hr1.2.2⟩))
                obtain ⟨mE0, hsem0, hEfr, _⟩ := freeSem_tries (unproxy s.g.cond) mc3 hTA' hfree0
                rw [hsem] at hsem0
                have eE : mE = mE0 := (Prod.mk.inj (Option.some.inj hsem0)).1
                rw [← eE] at hEfr
                have hreqN : ∀ t ∈ softTriesP topsC, y ∉ flattenNeed t.2.2 := by
                  intro t ht hm'
                  obtain ⟨t0, ht0, _, _, hs⟩ := hmemL t ht
                  obtain ⟨q, hq, hm2⟩ := (hstat t0 ht0).1 _ (hs _ hm')
                  exact hy2 q hq hm2
                show HoonMap.get b2 y = HoonMap.get mo3 y
                rw [(runOps_wrote _ _ _ _ _ _ _ _ e2).1 y (fun hd => by have := hkonD y hd; omega),
                  fW y (by omega) (fun j hj e => by have := (hwS j hj).2; omega),
                  hm'a y (by omega), hEfr y hreqN, (runOps_wrote _ _ _ _ _ _ _ _ hb2).1 y hy3, hlow y hy1,
                  topMoves_get_out H.tops _ y (fun t ht hh => by
                    obtain ⟨⟨q, hq, hsub'⟩, _⟩ := hT t ht
                    exact hy2 q (List.mem_reverse.1 hq) (hsub' y (headReg_mem hh))),
                  fillOwn_get_notin H.own a3 y (fun x hx' e2' => by
                    obtain ⟨q, hq, hm2⟩ := hardCuts_own_req hok he hR hc O scry st1 tr1 a3 V
                      (fun q hq => (hr q hq).2) hH x hx'
                    exact hy2 q hq (by rw [← e2']; exact hm2)),
                  (runOps_wrote _ _ _ _ _ _ _ _ hbo).1 y hy3,
                  fillTries_get_out C.tries _ y (fun c hc' hm' => by
                    obtain ⟨q, hq, hm2⟩ := softCuts_tries_regs _ _ _ _ _ C eC c hc' y hm'
                    exact hy2 q (List.mem_reverse.1 hq) hm2),
                  fillOwn_get_notin C.own a3 y (fun x hx' e2' => by
                    obtain ⟨q, hq, hm2⟩ := ownC x hx'
                    exact hy2 q (List.mem_reverse.1 hq) (by rw [← e2']; exact hm2))]

/-! ## 5. The law for a tail call -/

set_option maxHeartbeats 6400000 in
/-- **`+soft-emit` for a tail call on the free path.**  `s` is a `StOK` state with the call `e` open at the
block `o`; `sP0` is the state after `+soft-cons` and the blocks `pes` and `fail0`, `sP` the state after the
walks in front of `fail0`, which give the block `fail` (`k1_static`), `+soft-free` says yes on `sP`, the fold of `+mono-try-call` gives `first` and `gL`, and `g'` is `gL` with the head and `last`
rewritten.  The hooks are those of `flag1_run`.  Hypotheses that are not in the invariant: `ReqOK`, `hsrc` (row
`eTrySrc`), `hLP` ((LAST-PRED)), `hSB` ((SRC-BOND)), `hNP` ((NED-NOPROXY), row `eProxyNed`), `hSubj` ((SUBJ) on
the free path, rows `eFree*`).  A result of the open code from a jump not at the block of the bond or at `last`
is a result of the closed code on stores that agree below `re-gen`, with the same state and the same outcome up
to the content of mean frames. -/
theorem free1_run {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) (hk : e.kin = 1)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bH bO : Blob} {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 gL g' : Gen TM} {first fail : Nat}
    {sP0 sP : GenSf TM}
    (hbH : HoonMap.get s.g.blocks e.head = some bH) (hpH : bH.par = []) (hfH : bH.fin = Termin.hop (jmp0 o))
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbL : HoonMap.get s.g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩)
    (hre2 : g1.re ≤ g2.re)
    (hwS : ∀ j ∈ wal, unproxy s.g.cond j.1 < g2.re ∧ g1.re ≤ j.2.2.2)
    (hsP : sP0 = emitS (emitS (rew (noSoft s) g2.re) ⟨[], [], jumpOpR e.b e.rin (some rub) []⟩)
      ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩)
    (hW : WalksConc wal (s.g.bo + 1) sP0 sP fail)
    (hfree : softFreeF sP.g.blocks e.last ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
      (softFuel sP.g.blocks) [o] [] = some true)
    (hfold : (softTriesP topsC).foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) e.plain sP.g =
      some (first, gL))
    (hg' : gL.drop = false → g' = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks e.head (Blob.mk [] (bH.body ++ (opsC ++ softMoves topsC)) bH.fin)) e.last (Blob.mk [] [] (Termin.hop (jmp0 first))) })
    (O : Oracle σ) (scry : Noun)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hSubj : SubjFreeOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub)) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  have sh := hok.dom.shape o e he
  obtain ⟨bO', hbO', hpO, hfO⟩ := sh.bond
  rw [hbO] at hbO'
  cases hbO'
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have r1 : rank o < rank e.head := hrank e.head bH hbH o (by rw [hfH]; simp [finTargets, jmp0])
  have r2 : rank e.last < rank o := hrank o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0])
  have r3 : rank e.plain < rank e.last := hrank e.last _ hbL e.plain (by simp [finTargets, jmp0])
  have hho : e.head ≠ o := fun h => by rw [h] at r1; exact Nat.lt_irrefl _ r1
  have hlo : e.last ≠ o := fun h => by rw [h] at r2; exact Nat.lt_irrefl _ r2
  have hhl : e.head ≠ e.last := fun h => by rw [h] at r1; omega
  have hpo : e.plain ≠ o := fun h => by rw [h] at r3; omega
  have hpl : e.plain ≠ e.last := fun h => by rw [h] at r3; exact Nat.lt_irrefl _ r3
  have lH : e.head < s.g.bo := (hok.lab _ _ hbH).1
  have lO : o < s.g.bo := (hok.lab _ _ hbO).1
  have lL : e.last < s.g.bo := (hok.lab _ _ hbL).1
  have lP : e.plain < s.g.bo := (hok.lab _ _ hbL).2 e.plain (by simp [finTargets, jmp0])
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have hreq := hok.soft.req o e he
  -- the state behind the two blocks and the walks
  obtain ⟨XW, frW, DW, RW⟩ := hW
  have hokP : StOK sP := XW.ok
  have p0Re : sP0.g.re = g2.re := by rw [hsP]; rfl
  have p0Bo : sP0.g.bo = s.g.bo + 2 := by rw [hsP]; rfl
  have p0Cond : sP0.g.cond = s.g.cond := by rw [hsP]; rfl
  have pRe : g2.re ≤ sP.g.re := by rw [← p0Re]; exact XW.re_le
  have pBo : s.g.bo + 2 ≤ sP.g.bo := by rw [← p0Bo]; exact XW.bo_le
  have pCond : sP.g.cond = s.g.cond := XW.cond.trans p0Cond
  have pSoft : ∀ x, HoonMap.get sP.soft x = none := by
    rw [XW.soft, hsP]; exact fun x => HoonMap.get_empty x
  have pBlk : ∀ x, x < s.g.bo + 2 → HoonMap.get sP.g.blocks x =
      if x = s.g.bo + 1 then some ⟨[], kon, Termin.hop (jmp0 s.g.bo)⟩
      else if x = s.g.bo then some ⟨[], [], jumpOpR e.b e.rin (some rub) []⟩ else HoonMap.get s.g.blocks x := by
    intro x hx
    rw [frW x (by rw [p0Bo]; exact hx), hsP]
    simp only [emitS, rew, noSoft, HoonMap.get_put]
  have hfb : fail < sP.g.bo := by rw [p0Bo] at DW; omega
  -- the fold
  have hext : GExt sP.g gL := freeFold_ext _ _ _ _ _ _ hfold hokP.nodrop
  have eg' := hg' hext.drop
  have hloop : liftS ((softTriesP topsC).foldlM (fun nx t => monoTryCall t.2.2 nx t.2.1 fail) e.plain)
      sP = some (first, ⟨gL, sP.soft, sP.sofp⟩) := by
    unfold liftS
    rw [hfold]
    rfl
  -- the blocks of the closed code
  have gCond : g'.cond = s.g.cond := by rw [eg']; exact hext.cond.trans pCond
  have gBlk : ∀ x, HoonMap.get g'.blocks x =
      if x = e.last then some ⟨[], [], Termin.hop (jmp0 first)⟩
      else if x = e.head then some ⟨[], bH.body ++ (opsC ++ softMoves topsC), bH.fin⟩
      else HoonMap.get gL.blocks x := by
    intro x
    rw [eg']
    simp only [HoonMap.get_put]
  have gU : ∀ x, HoonMap.get (unpM g') x = (HoonMap.get g'.blocks x).map (renBlob (unproxy s.g.cond)) := by
    intro x; rw [get_unpM, gCond]
  have gLold : ∀ x, x < s.g.bo + 2 → HoonMap.get gL.blocks x = HoonMap.get sP.g.blocks x := by
    intro x hx
    exact hext.blocks x (by show x < sP.g.bo; omega)
  have uH : HoonMap.get (unpM s.g) e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 o)⟩ := by
    rw [get_unpM, hbH]
    show some (renBlob _ bH) = _
    unfold renBlob; rw [hpH, hfH]; rfl
  have uO : HoonMap.get (unpM s.g) o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [get_unpM, hbO]
    show some (renBlob _ bO) = _
    unfold renBlob; rw [hpO, hfO]; rfl
  have uL : HoonMap.get (unpM s.g) e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩ := by
    rw [get_unpM, hbL]; rfl
  have kSame : ∀ x, x ≠ e.head → x ≠ e.last → x < s.g.bo →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := by
    intro x h1 h2 h3
    rw [gU, gBlk, if_neg h2, if_neg h1, gLold x (by omega), pBlk x (by omega), if_neg (by omega),
      if_neg (by omega), get_unpM]
  have kH : HoonMap.get (unpM g') e.head =
      some ⟨[], bH.body.map (renPole (unproxy s.g.cond)) ++
        (opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 o)⟩ := by
    rw [gU, gBlk, if_neg hhl, if_pos rfl, hfH]
    simp only [Option.map_some, renBlob, List.map_append, List.map_nil]
    rfl
  have kO : HoonMap.get (unpM g') o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [kSame o (fun h => hho h.symm) (fun h => hlo h.symm) lO]; exact uO
  have kL : HoonMap.get (unpM g') e.last = some ⟨[], [], Termin.hop (jmp0 first)⟩ := by
    rw [gU, gBlk, if_pos rfl]; rfl
  have kF : HoonMap.get (unpM g') (s.g.bo + 1) =
      some ⟨[], kon.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 s.g.bo)⟩ := by
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), gLold _ (by omega), pBlk _ (by omega), if_pos rfl]
    rfl
  have kP : HoonMap.get (unpM g') s.g.bo =
      some ⟨[], [], jumpOpR e.b e.rin (some (unproxy s.g.cond rub)) []⟩ := by
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), gLold _ (by omega), pBlk _ (by omega),
      if_neg (by omega), if_pos rfl]
    cases e.rin <;> rfl
  have hbl : ∀ y, sP.g.bo ≤ y → y < gL.bo →
      HoonMap.get (unpM g') y = HoonMap.get (unpM (⟨gL, sP.soft, sP.sofp⟩ : GenSf TM).g) y ∧ X'.Inert y ∧
        rq.filter (·.o == y) = [] := by
    intro y hy _
    have hy' : s.g.bo + 2 ≤ y := by omega
    refine ⟨?_, hXn y (by omega)⟩
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), get_unpM]
    show _ = (HoonMap.get gL.blocks y).map (renBlob (unproxy gL.cond))
    rw [hext.cond.trans pCond]
  -- the walks in the closed code
  have hWR : WalksRun O scry (unpM g') X' rq (unproxy s.g.cond) g2.re sP.g.re wal fail (s.g.bo + 1) := by
    rw [← p0Cond, ← p0Re]
    refine RW O scry (unpM g') X' rq (fun y hy hy2 => ⟨?_, hXn y (by omega)⟩)
    rw [p0Bo] at hy
    rw [gU, gBlk, if_neg (by omega), if_neg (by omega), get_unpM, pCond]
    exact congrArg _ (hext.blocks y hy2)
  -- `+soft-free`: the body of the block of the bond names no register of a try
  have hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten :=
    softFreeF_body hfree (fun h => hlo h.symm)
      (by rw [pBlk _ (by omega), if_neg (by omega), if_neg (by omega)]; exact hbO)
  have hSeg : ∀ (st1 : σ) (tr1 : Trace) (a3 a3' : Regs) (x : BOut σ), Agree s.g.re a3 a3' →
      restX O scry X o ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ st1 a3 tr1 =
        some x →
      ∃ x2 y, Flow O scry (unpM s.g) X rq x x2 ∧
        (tailK O scry ((opsC ++ softMoves topsC).map (renPole (unproxy s.g.cond)))
          (jmp0 o) (Sum.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O (unpM g') X' rq scry)) =
          runCont (runSoft O (unpM g') X' rq scry) y ∧
        BRelP (fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2)
          (PAgree s.g.re (fun j => j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re))
          x2 y := by
    intro st1 tr1 a3 a3' x hag hx
    rcases free_bond hok he hR hc hsrc hbO hre2 pRe hokP pCond pSoft
        (by omega) hfb hfold hFB O scry X X' rq hp hrqo hXo hXo' hXl' hrql
        (hXn (s.g.bo + 1) (by omega)).1 (hXn (s.g.bo + 1) (by omega)).2 kO kL kF hWR hwS hre1 hre2 hbl hSB hNP
        hSubj st1 tr1 a3 a3' x hag hx with
      ⟨r, ex, hK⟩ | ⟨st2, a, m', tr2, ex, hK, hA⟩ | ⟨st2, mo3, b2, tr2, S, hsub, ⟨w, hw, hF⟩, hK, hrb, _⟩
    · subst ex
      exact ⟨_, .inl r, Flow.done _, hK, ⟨rfl, rfl⟩⟩
    · subst ex
      exact ⟨.inr (st2, a, tr2, jmp0 e.plain), .inr (st2, m', tr2, jmp0 e.plain),
        flow_hop uL hXl hrql st2 a tr2, hK, ⟨rfl, rfl, rfl, hA, hpo, hpl, fun r hr => by cases hr⟩⟩
    · rw [softJump_subj, hsub] at hw
      simp only [Option.bind_some, if_pos hk] at hw
      cases hcall : O.call st2 e.b true [S] tr2 scry with
      | none => rw [hcall] at hw; cases hw
      | some r0 =>
        rw [hcall] at hw
        simp only [Option.map_some] at hw
        cases hw
        have ex : x = .inl r0 := (Option.some.inj hF).symm
        subst ex
        refine ⟨.inl r0, .inl r0, Flow.done _, ?_, ⟨rfl, rfl⟩⟩
        rw [hK]
        show runSoft O (unpM g') X' rq scry st2 b2 tr2 ⟨[], s.g.bo⟩ = some r0
        rw [← hcall]
        exact runSoft_jumpS kP (hXn _ (Nat.le_refl _)).1 (hXn _ (Nat.le_refl _)).2 st2 tr2 hrb
  -- the simulation
  intro st m tr j r hrun m' hC hag
  exact runSoft_sim_le (bl := unpM s.g) (bl' := unpM g') (X := X) (X' := X') (rq := rq) (rq' := rq) (O := O)
    (scry := scry) (fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2)
    (PAgree s.g.re (fun j => j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re))
    (fun st m tr j q r hP hrun => by
      obtain ⟨st', m', tr', j'⟩ := q
      obtain ⟨e1, e2, e3, hag, hC⟩ := hP
      simp only at e1 e2 e3 hag hC
      subst e1; subst e2; subst e3
      by_cases hjh : j.there = e.head
      · exact head_step _ (fun r => ⟨rfl, rfl⟩) _ e.head o e.last o _ _ _ uH kH uO (unpM_regs hok uH) hXh
          hXh' hrqo hSeg hjh hC.2.2 st m m' tr hag r hrun
      · have hex : ∃ b, HoonMap.get (unpM s.g) j.there = some b := by
          cases hb : HoonMap.get (unpM s.g) j.there with
          | none => rw [runSoft_eq, hb] at hrun; cases hrun
          | some b => exact ⟨b, rfl⟩
        obtain ⟨b, hb⟩ := hex
        · have hlt : j.there < s.g.bo := by
            have hb' := hb
            rw [get_unpM] at hb'
            cases hg : HoonMap.get s.g.blocks j.there with
            | none => rw [hg] at hb'; cases hb'
            | some b0 => exact (hok.lab _ _ hg).1
          exact same_step _ (fun r => ⟨rfl, rfl⟩) _ (fun y => y ≠ o ∧ y ≠ e.last) hb
            ((kSame j.there hjh hC.2.1 hlt).trans hb) (unpM_regs hok hb) (hX j.there hC.1) hC.2.2
            (fun j' hj' => by
              rcases hj' with hj' | ⟨⟨h1, h2⟩, h3⟩
              · refine ⟨fun eq => hjh ((hok.dom.predU j.there b hb j' hj' e (by rw [eq]; exact he)).1).symm,
                  fun eq => hC.1 (hLP j.there b hb j' hj' eq),
                  fun r hr => (unpM_regs hok hb).fin r (jmpRegs_finRegs hj' r hr)⟩
              · exact ⟨h1, h2, by rw [h3]; intro r hr; cases hr⟩)
            st m m' tr hag r hrun)
    st m tr j r hrun (st, m', tr, j) ⟨rfl, rfl, rfl, hag, hC⟩

/-! ## 6. A tail call with tries, from the text of `+soft-emit` -/

/-- **`+soft-free` does not say no** of a block `[~ body %hop ~ las]` whose body names no register of `dfn`. -/
theorem softFreeF_yes {blocks : TM Blob} {las o : Nat} {dfn : List Nat} {body : List Pole}
    (hb : HoonMap.get blocks o = some ⟨[], body, Termin.hop (jmp0 las)⟩) (hol : o ≠ las)
    (hfy : ∀ p ∈ body, ∀ x ∈ Opt.poleRegs p, x ∉ dfn) :
    ∀ n, softFreeF blocks las dfn n [o] [] ≠ some false := by
  have hany : (body.any fun op => (Opt.poleRegs op).any (· ∈ dfn)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp, x, hx, hd⟩ := h
    exact hfy p hp x hx hd
  intro n
  cases n with
  | zero => simp [softFreeF]
  | succ n =>
    rw [softFreeF, if_neg (by simp [hol])]
    simp only [hb, hany]
    cases n with
    | zero => simp [softFreeF, finNext, jmp0]
    | succ n =>
      cases n with
      | zero => simp [softFreeF, finNext, jmp0]
      | succ n => simp [softFreeF, finNext, jmp0]

set_option maxHeartbeats 1600000 in
/-- **`+soft-emit` for a tail call with tries**, from the text, on the free path.  `hFY` ((FREE-YES), row
`eFreeYes` of harness H41: no op of the body of the block of the bond names a register of the need of a try)
makes `+soft-free` say yes; the rest is `free1_run`, with (SUBJ) on the free path for the ops that `+soft-cons`
makes. -/
theorem soft_emit_free1 {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 1)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ []) (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hFY : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
    (O : Oracle σ) (scry : Noun)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hSubj : ∀ wal kon rub g2,
      softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
        some ((wal, kon, rub), g2) →
      SubjFreeOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
        (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub)) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  obtain ⟨bH, wal, kon, rub, g2, fail, sP, hbH, hpH, hfH, hbL, hcons, hg2, hre2, hrub, hokP0, hW, hmatch⟩ :=
    k1_static hok he hR hE hk hax hc hnt hsrc
  obtain ⟨bO', hbO', hpO, hfO⟩ := (hok.dom.shape o e he).bond
  rw [hbO] at hbO'
  cases hbO'
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have r2 : rank e.last < rank o := hrank o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0])
  have hol : o ≠ e.last := fun h => by rw [← h] at r2; exact Nat.lt_irrefl _ r2
  have lO : o < s.g.bo := (hok.lab _ _ hbO).1
  have ebO : bO = ⟨[], bO.body, Termin.hop (jmp0 e.last)⟩ := by
    cases bO with
    | mk p b f =>
      simp only at hpO hfO
      rw [hpO, hfO]
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  have hbOP : HoonMap.get sP.g.blocks o = some ⟨[], bO.body, Termin.hop (jmp0 e.last)⟩ := by
    rw [hW.2.1 o (by show o < s.g.bo + 1 + 1; omega)]
    simp only [emitS, rew, noSoft, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), hbO]
    exact congrArg some ebO
  have hFY' : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten := by
    intro p hp' x hx hd
    obtain ⟨t, ht, hy⟩ := mem_dfn.1 hd
    exact hFY p hp' x hx t ht hy
  cases hfr : softFreeF sP.g.blocks e.last ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten
      (softFuel sP.g.blocks) [o] [] with
  | none => rw [hfr] at hmatch; exact hmatch.elim
  | some b =>
    cases b with
    | false => exact (softFreeF_yes hbOP hol hFY' _ hfr).elim
    | true =>
      rw [hfr] at hmatch
      obtain ⟨first, gL, hfold, hg'⟩ := softFree_static hmatch
      exact free1_run hok he hR hk hc hsrc hbH hpH hfH hbO hbL hre2 (cons_walks_regs hok hre1 hsrc hcons).2 rfl
        hW hfr hfold hg' O scry X X' rq hp hrqo hXo hX hXh hXh' hXo' hXl hXl' hrql hXn hLP hSB hNP
        (hSubj wal kon rub g2 hcons)

end Formalization.SkaModel.RunSpec
