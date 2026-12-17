import lemmas.RunS.RunSimSet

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
4. `free1_run`: the law, by `runSoft_sim_le` with `head_step` at the head of the call.  Beside the premises of
   `flag1_run` it takes (NED-NOPROXY) (`hNP`, row `eProxyNed` of harness H42): `+soft-free` tests the registers
   as written, the run reads them through `cond.gen`.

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

end Formalization.SkaModel.RunSpec
