import lemmas.RunS.RunSoftWalkN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (SUBJ) as a lemma, part 1: the two subjects of a soft call whose try has failed

Track RN1, item B (Fable 5.2, twenty-sixth run, 2026-12-17).

After a failed try the open code (`softJump`) gives the callee `subjectOf tomF mo ned 1 k`: the registers of the
callee's need read from the open store `mo`, with the failed atoms (`tomF`) at their nodes.  The closed code runs
the ops of `+soft-cons`, which leave `subjectOf tomV m0 ned 1 k` (`ConsConc`): the registers of the need read
from the closed store `m0`, with the noun of EVERY part handed on (`tomV`) whole at its node.  This file proves
that the two are the same on the callee's need (`sameOn`), from two facts of the state and three of the stores.
(Since the round of 2026-12-20, track RL2: the ops of `+soft-cons` run behind the walks of the parts handed on,
and sections 7 to 10 conclude that the two subjects are the SAME NOUN, `KonOK`, by `subj_walkV` of
`RunSoftWalkN.lean` under the strict cover `coverAtS`; sections 1 to 6 are in `RunSoftCover.lean`.)

* (COVER), `coverAt`: on the way of `+soft-cons` over the callee's need, at the node of a part handed on the
  need there is covered by the need of the part (`covers`: the same register where the callee reads one, a cell
  where the callee has one), and a register read elsewhere is in the need of no try.  Executed: harness H46,
  row `eCover`.
* the two stores hold the same in the registers that are in the need of no try (`hD`);
* in the open store a register of the cut of a part handed on holds its part (`hown`);
* the failed tries are those of the cuts of the parts handed on, each under the node of its part, and the
  nodes of two parts are apart (`hF1`, `hF2`; row `eTopsApart` of H46).

1. `covers`, `coverAt`, `pairParts`: the static relation.
2. `cut_head`, `cut_cell`, `cut_atom`, `try_root`: what `softCut` gives at the node itself.
3. `subj_top`: under the node of a part handed on, the open subject is the noun of the part on the need.
4. `subj_walk`: the walk from the node 1.
5. Lists, pure ops, the cuts of the tops (`topsCut_mem`, `cut_parts`, `tops_own_out`).
6. `fail_agree`: the brief's first statement (rows `eAgreeFailC`, `eAgreeFailK` of H46).
7. `subj_fail`: the common part of the two forms of (SUBJ).
8. `subj_free_ok`, `subj_ok`: `SubjFreeOK` and `SubjOK` as lemmas, from `StOK`, `ReqOK`, `hsrc`, (SRC-BOND),
   (NED-NOPROXY), (FREE-YES) and four premises that are OURS and executed (0 false): (BOND-PURE) (row `eSubjPure`
   of H38), (REQ-NODEF), (COVER), (TOPS-APART) (rows `eReqNoDef`, `eCover`, `eTopsApart` of H46).
9. `cuts_src`: `hsrc` (row `eTrySrc`) is a fact of the text of `+soft-cut` (`softCutM_src`, `softCutsM_src`).
10. `soft_emit_free1S`, `soft_emit_free0S`, `soft_emit_meanS`: the three laws of `+soft-emit` with tries,
   without `hSubj` and `hsrc`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 7. The common part of the two forms of (SUBJ) -/

/-- `softSubj` with no request at a soft label of the call: the cuts of the meaning of the recorded requests. -/
theorem softSubj_recs {s : GenSf TM} {rq : List Req} {o : Nat} {e : SoftCall} {m : Regs} (og : Nat → Nat)
    (V : Nat → Noun) (hp : rq.filter (atBond s o) = [])
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧ read (unproxy s.g.cond q.1) m = some (V (og q.1))) :
    softSubj s rq o e m =
      (softCuts e.sur e.b.less og V e.req.reverse).bind fun c =>
        if (c.tries.filter tryFails).map (fun t => (t.1, t.2.1)) = [] then some Option.none else
        (subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) m e.ned 1 (softKno e)).map some := by
  unfold softSubj takenAt
  generalize e.req.reverse = reqs at hr ⊢
  rw [takeRec_recs _ m og V reqs hr, hp]
  simp [cutAll_recs]

set_option maxHeartbeats 3200000 in
/-- **The two subjects behind the body of the block of the bond, where a part does not fit.**  `C` is the cut
per cell of the recorded requests on the store `a`; the body `bodyU` ran on the open store and left `mo3`; `m0`
is a store of the closed code that holds what `mo3` holds in the registers below `re-gen` that are in the need
of no try, and in which the source of every static top holds the noun of its part.  Then `softSubj` answers a
subject `S`, and the ops of `+soft-cons` behind the walks of `m0` leave in `rub` that same noun (`KonOK`; (COVER)
is asked strict, `coverAtS`). -/
theorem subj_fail {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bodyU : List Pole}
    (hSB : ∀ q ∈ e.req, unproxy s.g.cond q.1 ∉ bodyU.filterMap Opt.aliasDst)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, r ∉ bodyU.filterMap Opt.aliasDst)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 : Gen TM}
    (hk : softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
      some ((wal, kon, rub), g2))
    (O : Oracle σ) (scry : Noun) (rq : List Req) (hp : rq.filter (atBond s o) = [])
    (V : Nat → Noun) (H : HCut) (a : Regs)
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
      read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1)))
    (hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some H)
    (hall : (H.tops.all fun c => fits c.2.2 c.2.1) = false)
    {C : Cut} (eC : softCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some C)
    {mo3 m0 : Regs} {t : Tone} {st st2 : σ} {tr tr2 : Trace}
    (hbo : runOps O scry st (fillTries C.tries (fillOwn C.own a)) tr bodyU = some (t, mo3, tr2, st2))
    (hAg : ∀ y, y < s.g.re → (∀ t ∈ softTriesP topsC, y ∉ flattenNeed t.2.2) →
      HoonMap.get m0 y = HoonMap.get mo3 y)
    (htops0 : All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) m0 = some c.2.1)
      topsC H.tops) :
    ∀ w, softSubj s rq o e mo3 = some w → ∃ S, w = some S ∧
      KonOK O scry (unproxy s.g.cond) g1.re wal (kon.map (renPole (unproxy s.g.cond)))
        (unproxy s.g.cond rub) st2 tr2 m0 S := by
  have sh := hok.dom.shape o e he
  have hreq := hok.soft.req o e he
  obtain ⟨hg1, hre1⟩ := cuts_gen hok he hR hc
  -- the two cuts
  have hHS := softCuts_hard e.sur e.b.less (hok.sure_some he) (condOrg s.g.cond) V e.req.reverse
  rw [hH, eC] at hHS
  obtain ⟨T, hT, t1, p1⟩ : ∃ T, topsCut e.sur e.b.less H.tops = some T ∧ C.tries = T.tries ∧
      C.own.Perm (H.own ++ T.own) := by
    cases hHS with
    | ok _ T _ hT t1 p1 => exact ⟨T, hT, t1, p1⟩
  have hlow := hardCuts_low sh.nolax (condOrg s.g.cond) V _ H hH
  have hn0 : ∀ c ∈ H.tops, c.1 ≠ 0 := fun c hc => (hlow c hc).1
  have h1c : ∀ c ∈ H.tops, 1 ≤ c.1 := fun c hc => by have := hn0 c hc; omega
  obtain ⟨ndC, ownC⟩ := softCuts_own_nodup _ _ _ _ _ C eC hR.nodup
  obtain ⟨tm1, tm2⟩ := topsCut_mem _ _ H.tops T hT
  have hTnd := (hardCuts_tops_nodup _ _ _ _ _ H hH).nodup hR.nodup
  -- two tops of which one is under the other are one
  have hU : ∀ c ∈ H.tops, ∀ c' ∈ H.tops, under c.1 c'.1 → c = c' := by
    intro c hc c' hc' hu
    obtain ⟨t, ht, r1, r2, r3⟩ := htops0.mem_right c hc
    obtain ⟨t', ht', r1', r2', r3'⟩ := htops0.mem_right c' hc'
    have e := hAp t ht t' ht' (by rw [r1, r1']; exact hu)
    subst e
    obtain ⟨c1, c2, c3⟩ := c
    obtain ⟨c1', c2', c3'⟩ := c'
    simp only at r1 r2 r3 r1' r2' r3'
    rw [r3] at r3'
    cases r3'
    rw [← r1, ← r1', ← r2, ← r2']
  -- a try of the whole under the node of a top is a try of the cut of that top
  have hTry : ∀ t' ∈ C.tries, ∀ c ∈ H.tops, ∀ X, topCut e.sur e.b.less c = some X → under c.1 t'.1 →
      t' ∈ X.tries := by
    intro t' ht' c hc X hX hu
    rw [t1] at ht'
    obtain ⟨c', hc', X', hX', htX⟩ := tm2 t' ht'
    have hXs' : softCut e.sur e.b.less c'.2.2 c'.2.1 c'.1 1 = some X' := hX'
    have hu' := ((softCut_nodes e.sur e.b.less _ _ _ _ X' hXs').1 t' htX).2
    have e : c = c' := by
      rcases under_comp (h1c c hc) (h1c c' hc') t'.1 hu hu' with h | h
      · exact hU c hc c' hc' h
      · exact (hU c' hc' c hc h).symm
    subst e
    rw [hX] at hX'
    cases hX'
    exact htX
  have hFail : ∀ t' ∈ C.tries, tryFails t' = true := by
    intro t' ht'
    rw [t1] at ht'
    obtain ⟨c', hc', X', hX', htX⟩ := tm2 t' ht'
    have hXs' : softCut e.sur e.b.less c'.2.2 c'.2.1 c'.1 1 = some X' := hX'
    exact softCut_tries_fail hXs' t' htX
  -- the sources behind the body
  have hr3 : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
      read (unproxy s.g.cond q.1) mo3 = some (V (condOrg s.g.cond q.1)) := by
    intro q hq
    refine ⟨(hr q hq).1, ?_⟩
    have hq' := List.mem_reverse.1 hq
    have w := (runOps_wrote _ _ _ _ _ _ _ _ hbo).1 _ (hSB q hq')
    rw [read_congr w, read_congr (fillTries_get_out C.tries _ _ (fun c hc' hm' => by
      obtain ⟨q2, hq2, hm2⟩ := softCuts_tries_regs _ _ _ _ _ C eC c hc' _ hm'
      exact hR.src q hq' q2 (List.mem_reverse.1 hq2) hm2)),
      read_congr (fillOwn_get_notin C.own a _ (fun x hx' e2 => by
        obtain ⟨q2, hq2, hm2⟩ := ownC x hx'
        exact hR.src q hq' q2 (List.mem_reverse.1 hq2) (by rw [← e2]; exact hm2)))]
    exact (hr q hq).2
  intro w hw
  rw [softSubj_recs (condOrg s.g.cond) V hp hr3, eC] at hw
  simp only [Option.bind_some] at hw
  generalize htF : (C.tries.filter tryFails).map (fun t => (t.1, t.2.1)) = tomF at hw
  have memF : ∀ t' ∈ C.tries, (t'.1, t'.2.1) ∈ tomF := fun t' ht' => by
    rw [← htF]; exact List.mem_map.2 ⟨t', List.mem_filter.2 ⟨ht', hFail t' ht'⟩, rfl⟩
  have ofF : ∀ a' u', (a', u') ∈ tomF → ∃ t' ∈ C.tries, t'.1 = a' ∧ t'.2.1 = u' := fun a' u' hm => by
    rw [← htF] at hm
    obtain ⟨t', ht', e⟩ := List.mem_map.1 hm
    exact ⟨t', (List.mem_filter.1 ht').1, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hne : tomF ≠ [] := by
    obtain ⟨C', eC', tC, _⟩ := softCuts_fitS hok he hH
    rw [eC] at eC'
    cases eC'
    intro h0
    cases hCt : C.tries with
    | nil =>
      have hfit := List.all_eq_true.2 (tC.1 hCt)
      rw [hall] at hfit
      cases hfit
    | cons t' _ =>
      have := memF t' (by rw [hCt]; exact List.mem_cons_self ..)
      rw [h0] at this; cases this
  rw [if_neg hne] at hw
  obtain ⟨S, hS, eS⟩ := Option.map_eq_some_iff.1 hw
  refine ⟨S, eS.symm, ?_⟩
  -- the lists of the walk
  obtain ⟨tomV, htV⟩ : ∃ l : List (Nat × Noun), l = (H.tops.map fun c => (c.1, c.2.1)).reverse := ⟨_, rfl⟩
  have memV : ∀ c ∈ H.tops, (c.1, c.2.1) ∈ tomV := fun c hc => by
    rw [htV]; exact List.mem_reverse.2 (List.mem_map.2 ⟨c, hc, rfl⟩)
  have ofV : ∀ a' v, (a', v) ∈ tomV → ∃ c ∈ H.tops, c.1 = a' ∧ c.2.1 = v := fun a' v hm => by
    rw [htV] at hm
    obtain ⟨c, hc, e⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
    exact ⟨c, hc, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have lookV : ∀ c ∈ H.tops, tomV.lookup c.1 = some c.2.1 := fun c hc =>
    lookup_fun (memV c hc) (fun b' hb' => by
      obtain ⟨c', hc', e1, e2⟩ := ofV _ _ hb'
      have := hU c' hc' c hc (by rw [e1]; exact under_refl _)
      rw [← e2, this])
  have hownT : ∀ c ∈ H.tops, ∀ X, topCut e.sur e.b.less c = some X → ∀ o' ∈ X.own,
      read o'.1 mo3 = some o'.2 := by
    intro c hc X hX o' ho'
    have hXs : softCut e.sur e.b.less c.2.2 c.2.1 c.1 1 = some X := hX
    obtain ⟨X0, hX0, a1, _⟩ := tm1 c hc
    rw [hX] at hX0
    cases hX0
    have hoC : o' ∈ C.own := p1.mem_iff.2 (List.mem_append_right _ (a1 o' ho'))
    obtain ⟨q, hq, hmq⟩ := ownC o' hoC
    have w1 := (runOps_wrote _ _ _ _ _ _ _ _ hbo).1 o'.1 (hND q (List.mem_reverse.1 hq) _ hmq)
    have w2 := fillTries_get_out C.tries (fillOwn C.own a) o'.1 (fun t' ht' hm' => by
      rw [t1] at ht'
      obtain ⟨c', hc', X', hX', htX⟩ := tm2 t' ht'
      have hXs' : softCut e.sur e.b.less c'.2.2 c'.2.1 c'.1 1 = some X' := hX'
      have r1 := (softCut_regs e.sur e.b.less _ _ _ _ X hXs).1 o' ho'
      have r2 := (softCut_regs e.sur e.b.less _ _ _ _ X' hXs').2 t' htX _ hm'
      have e := flatMap_nodup_uniq (fun t : Nat × Noun × Need => flattenNeed t.2.2) H.tops hTnd c hc c' hc'
        o'.1 r1 r2
      subst e
      rw [hXs] at hXs'
      cases hXs'
      exact softCut_own_tries e.sur e.b.less _ _ _ _ X hXs
        (flatMap_nodup_mem (fun t : Nat × Noun × Need => flattenNeed t.2.2) H.tops hTnd c hc) o' ho' t' htX hm')
    have w3 := fillOwn_get_mem C.own a o' hoC ndC
    have hg : HoonMap.get mo3 o'.1 = some (some o'.2) := by rw [w1, w2, w3]
    unfold read
    rw [hg]
  have topsNmem : ∀ c ∈ H.tops, ((topsC.map fun t => (t.1, t.2.2)).reverse).lookup c.1 = some c.2.2 := by
    intro c hc
    obtain ⟨t0, ht0, r1, r2, _⟩ := htops0.mem_right c hc
    refine lookup_fun (List.mem_reverse.2 (List.mem_map.2 ⟨t0, ht0, by rw [r1, r2]⟩)) (fun b' hb' => ?_)
    obtain ⟨t0', ht0', e⟩ := List.mem_map.1 (List.mem_reverse.1 hb')
    have e1 : t0'.1 = c.1 := congrArg Prod.fst e
    have e2 : t0'.2.2 = b' := congrArg Prod.snd e
    have := hAp t0 ht0 t0' ht0' (by rw [r1, e1]; exact under_refl _)
    rw [← e2, ← this, r2]
  have hV : ∀ a' v, tomV.lookup a' = some v → a' ≠ 0 ∧
      ∃ tn, ((topsC.map fun t => (t.1, t.2.2)).reverse).lookup a' = some tn ∧
        ∀ n k S, coversS n tn = true → subjectOf tomF mo3 n a' k = some S → walkN n k v = some S := by
    intro a' v hl
    obtain ⟨c, hc, e1, e2⟩ := ofV a' v (lookup_mem _ _ _ hl)
    subst e1
    subst e2
    refine ⟨hn0 c hc, c.2.2, topsNmem c hc, fun n k S hcov hS => ?_⟩
    obtain ⟨X, hX, _, a2⟩ := tm1 c hc
    have hXs : softCut e.sur e.b.less c.2.2 c.2.1 c.1 1 = some X := hX
    refine subj_topV e.sur e.b.less tomF mo3 n c.2.2 c.2.1 c.1 k X S (hn0 c hc) hcov hXs (hownT c hc X hX) ?_ ?_ hS
    · intro t' ht'
      have htC : t' ∈ C.tries := by rw [t1]; exact a2 t' ht'
      refine lookup_fun (memF t' htC) (fun b' hb' => ?_)
      obtain ⟨t'', ht'', e1, e2⟩ := ofF _ _ hb'
      have hin := hTry t'' ht'' c hc X hX (by
        rw [e1]; exact ((softCut_nodes e.sur e.b.less _ _ _ _ X hXs).1 t' ht').2)
      have := nodup_map_inj (fun x : Nat × Noun × Need => x.1) X.tries
        (softCut_nodes e.sur e.b.less _ _ _ _ X hXs).2 t'' hin t' ht' e1
      rw [← e2, this]
    · intro a'' u' hu hl'
      obtain ⟨t'', ht'', e1, e2⟩ := ofF _ _ (lookup_mem _ _ _ hl')
      exact ⟨t'', hTry t'' ht'' c hc X hX (by rw [e1]; exact hu), e1, e2⟩
  have hVn : ∀ a', tomV.lookup a' = none → ((topsC.map fun t => (t.1, t.2.2)).reverse).lookup a' = none := by
    intro a' hl
    cases hq : ((topsC.map fun t => (t.1, t.2.2)).reverse).lookup a' with
    | none => rfl
    | some tn =>
      obtain ⟨t0, ht0, e⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem _ _ _ hq))
      have e1 : t0.1 = a' := congrArg Prod.fst e
      obtain ⟨c, hc, r1, _, _⟩ := htops0.mem_left t0 ht0
      have := lookV c hc
      rw [← r1, e1, hl] at this
      cases this
  have hF : ∀ a' u', tomF.lookup a' = some u' → ∃ nd, tomV.lookup nd ≠ none ∧ under nd a' := by
    intro a' u' hl
    obtain ⟨t', ht', e1, _⟩ := ofF _ _ (lookup_mem _ _ _ hl)
    have ht'' := ht'
    rw [t1] at ht''
    obtain ⟨c, hc, X, hX, htX⟩ := tm2 t' ht''
    have hXs : softCut e.sur e.b.less c.2.2 c.2.1 c.1 1 = some X := hX
    refine ⟨c.1, by rw [lookV c hc]; exact fun h => (by cases h), ?_⟩
    rw [← e1]
    exact ((softCut_nodes e.sur e.b.less _ _ _ _ X hXs).1 t' htX).2
  have hD : ∀ r, r < s.g.re → r ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten →
      read r m0 = read r mo3 :=
    fun r hr hd => read_congr (hAg r hr (fun t' ht' hm => hd (mem_dfn.2 ⟨t', ht', hm⟩)))
  have hSW := subj_walkV tomV tomF _ _ m0 mo3 s.g.re hD hV hVn hF e.ned 1 (softKno e) S (Nat.le_refl 1)
    (fun nd hnd hu => by
      have h1 := under_le hu
      cases hq : tomV.lookup nd with
      | none => exact absurd hq hnd
      | some v => have := (hV nd v hq).1; omega)
    hCov (hok.soft.regs o e he).1 hS
  -- the ops of `+soft-cons`
  obtain ⟨_, _, hwS, _, CC⟩ := soft_cons (unproxy s.g.cond) s.g.re (fun y hy => unproxy_ge hok hy) _ e.ned 1
    (softKno e) g1 g2 wal kon rub hk
  refine ⟨fun j hj _ => ?_, fun mW hlowW hwalk => ?_⟩
  · obtain ⟨_, _, _, a', hl⟩ := hwS j hj
    obtain ⟨t0, ht0, e0⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem _ _ _ hl))
    obtain ⟨q0, r0, n0⟩ := t0
    have e2 : r0 = j.1 := congrArg Prod.snd e0
    obtain ⟨c, hc, _, _, r3⟩ := htops0.mem_left _ ht0
    exact ⟨c.2.1, by rw [← e2]; exact r3⟩
  obtain ⟨_, m2, hrun, _, hrd⟩ := CC O scry st2 tr2 m0 mW [] tomV g1.re S hre1 (Nat.le_refl _)
    (fun r hr => ⟨Nat.lt_of_lt_of_le ((hok.soft.regs o e he).1 r hr) hre1, unproxy_fix (sh.nprox r hr)⟩)
    (fun a' r hl => by
      obtain ⟨t0, ht0, e⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem _ _ _ hl))
      obtain ⟨q0, r0, n0⟩ := t0
      have e1 : q0 = a' := congrArg Prod.fst e
      have e2 : r0 = r := congrArg Prod.snd e
      subst e1
      subst e2
      obtain ⟨c, hc, r1, _, r3⟩ := htops0.mem_left _ ht0
      refine ⟨?_, c.2.1, by rw [show q0 = c.1 from r1]; exact lookV c hc, r3⟩
      by_cases hlt : r0 < s.g.re
      · exact Nat.lt_of_lt_of_le (unproxy_lt hok hlt) hre1
      · rw [unproxy_ge hok (by omega)]; exact hsrc _ ht0)
    (fun a' hl => by
      cases hq : tomV.lookup a' with
      | none => rfl
      | some v =>
        obtain ⟨c, hc, e1, _⟩ := ofV _ _ (lookup_mem _ _ _ hq)
        obtain ⟨t0, ht0, r1, _, _⟩ := htops0.mem_right c hc
        obtain ⟨q0, r0, n0⟩ := t0
        exact absurd hl (lookup_ne_none _ a' r0 (List.mem_reverse.2 (List.mem_map.2 ⟨(q0, r0, n0), ht0, by
          show (q0, r0) = (a', r0)
          rw [show q0 = c.1 from r1, e1]⟩))))
    hlowW
    (fun j hj v hv => by
      obtain ⟨w', h1, h2⟩ := hwalk j hj v (fun _ => hv)
      rw [h1, h2])
    hSW
  rw [List.append_nil] at hrun
  have hnil : runOps O scry st2 m2 tr2 [] = some (Tone.zero (A 0), m2, tr2, st2) := by simp only [runOps]
  exact ⟨m2, hrun.trans hnil, hrd⟩

/-! ## 8. (SUBJ) as a lemma, in its two forms -/

set_option maxHeartbeats 3200000 in
/-- **The body of the block of the bond on the two stores, and the subjects behind it.**  `mK` is a store of
the closed code on entry to the block of the bond that holds, in every register below `re-gen` that is in the
need of no try, what the moves of the parts handed on over `fillOwn` hold, and every part handed on in its
source.  Then the body, which is pure ((BOND-PURE)) and names no register of a try ((FREE-YES)), does not crash
on the open store, runs the same on `mK` and leaves `mc3`; and for every store `m0` that differs from `mc3` in
registers of the needs of the tries only, the ops of `+soft-cons` behind the walks of `m0` build the subject
that `softSubj` answers (`KonOK`). -/
theorem subj_body {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
    (hPure : ∀ p ∈ bO.body, pureOp p = true)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 : Gen TM}
    (hk : softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
      some ((wal, kon, rub), g2))
    (O : Oracle σ) (scry : Noun) (rq : List Req) (hp : rq.filter (atBond s o) = [])
    (V : Nat → Noun) (H : HCut) (st : σ) (tr : Trace) (a mo mK : Regs)
    (hr : ∀ q ∈ e.req.reverse, noLax q.2.1 = true ∧
      read (unproxy s.g.cond q.1) a = some (V (condOrg s.g.cond q.1)))
    (hH : hardCuts e.sur e.b.less (condOrg s.g.cond) V e.req.reverse = some H)
    (hall : (H.tops.all fun c => fits c.2.2 c.2.1) = false)
    (esf : softFill s rq o e a = some (some mo))
    (hlowK : ∀ y, y < s.g.re →
      (∀ c ∈ H.tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) →
      HoonMap.get mK y = HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a)) y)
    (htops : All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mK = some c.2.1)
      topsC H.tops)
    (t : Tone) (mo3 : Regs) (tr2 : Trace) (st2 : σ)
    (hbo : runOps O scry st mo tr (bO.body.map (renPole (unproxy s.g.cond))) = some (t, mo3, tr2, st2)) :
    t = Tone.zero (A 0) ∧ ∃ mc3,
      runOps O scry st mK tr (bO.body.map (renPole (unproxy s.g.cond))) =
        some (Tone.zero (A 0), mc3, tr2, st2) ∧
      All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mc3 = some c.2.1)
        topsC H.tops ∧
      (∀ t ∈ softTriesP topsC, ∀ t' ∈ softTriesP topsC, unproxy s.g.cond t.2.1 ∉ flattenNeed t'.2.2) ∧
      ∀ m0, (∀ y, (∀ t ∈ softTriesP topsC, y ∉ flattenNeed t.2.2) → HoonMap.get m0 y = HoonMap.get mc3 y) →
        ∀ w, softSubj s rq o e mo3 = some w → ∃ S, w = some S ∧
          KonOK O scry (unproxy s.g.cond) g1.re wal (kon.map (renPole (unproxy s.g.cond)))
            (unproxy s.g.cond rub) st2 tr2 m0 S := by
  have sh := hok.dom.shape o e he
  obtain ⟨bO', hbO', hpO, hfO⟩ := sh.bond
  rw [hbO] at hbO'
  cases hbO'
  have uO : HoonMap.get (unpM s.g) o =
      some ⟨[], bO.body.map (renPole (unproxy s.g.cond)), Termin.hop (jmp0 e.last)⟩ := by
    rw [get_unpM, hbO]
    show some (renBlob _ bO) = _
    unfold renBlob; rw [hpO, hfO]; rfl
  have hRO := unpM_regs hok uO
  have hmemL : ∀ t ∈ softTriesP topsC, ∃ t0 ∈ topsC, t.1 = t0.1 ∧ t.2.1 = t0.2.1 ∧
      ∀ x ∈ flattenNeed t.2.2, x ∈ flattenNeed t0.2.2 := fun t ht => softTriesP_mem ht
  have seg := free_seg hok he hR hc hsrc O scry st tr a a (fun _ _ => rfl) V (fun q hq => (hr q hq).2)
  rw [hH] at seg
  obtain ⟨_, _, _, _, hstat⟩ := seg
  obtain ⟨C, eC, _, _⟩ := softCuts_fitS hok he hH
  have esf' : softFill s rq o e a = some (some (fillTries C.tries (fillOwn C.own a))) := by
    rw [softFill_recs (condOrg s.g.cond) V hp hr, eC]; rfl
  rw [esf'] at esf
  have emo : fillTries C.tries (fillOwn C.own a) = mo := Option.some.inj (Option.some.inj esf)
  subst emo
  -- the two cuts
  have hHS := softCuts_hard e.sur e.b.less (hok.sure_some he) (condOrg s.g.cond) V e.req.reverse
  rw [hH, eC] at hHS
  obtain ⟨T, hT, t1, p1⟩ : ∃ T, topsCut e.sur e.b.less H.tops = some T ∧ C.tries = T.tries ∧
      C.own.Perm (H.own ++ T.own) := by
    cases hHS with
    | ok _ T _ hT t1 p1 => exact ⟨T, hT, t1, p1⟩
  have hlow := hardCuts_low sh.nolax (condOrg s.g.cond) V _ H hH
  obtain ⟨ndC, _⟩ := softCuts_own_nodup _ _ _ _ _ C eC hR.nodup
  have hparts : ∀ y, (∀ t ∈ softTriesP topsC, y ∉ flattenNeed t.2.2) →
      ∀ c ∈ H.tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2) := by
    intro y hy c hc p hpp hm
    obtain ⟨t0, ht0, _, r2, _⟩ := htops.mem_right c hc
    exact hy _ (triesP_of_parts ht0 (by rw [r2]; exact hpp)) hm
  have hbody : ∀ p ∈ bO.body.map (renPole (unproxy s.g.cond)), ∀ x ∈ Opt.poleRegs p,
      x < s.g.re ∧ ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2 := by
    intro p hp' x hx' 
    refine ⟨hRO.body p hp' x hx', fun t ht hy => ?_⟩
    obtain ⟨p0, hp0, ep⟩ := List.mem_map.1 hp'
    rw [← ep, poleRegs_renPole] at hx'
    obtain ⟨x0, hx0, ex0⟩ := List.mem_map.1 hx'
    have hraw := hFB p0 hp0 x0 hx0
    rw [← ex0] at hy
    obtain ⟨t0', ht0, _, _, hs⟩ := hmemL t ht
    obtain ⟨q, hq, hm'⟩ := (hstat t0' ht0).1 _ (hs _ hy)
    cases hcx : HoonMap.get s.g.cond x0 with
    | none =>
      have eu : unproxy s.g.cond x0 = x0 := by unfold unproxy; rw [hcx]
      rw [eu] at hy; exact hraw (mem_dfn.2 ⟨t, ht, hy⟩)
    | some c =>
      have eu : unproxy s.g.cond x0 = c.1 := by unfold unproxy; rw [hcx]
      rw [eu] at hm'; exact hNP x0 c hcx q hq hm'
  have hAD : AgreeD (fun x => x < s.g.re ∧ ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
      (fillTries C.tries (fillOwn C.own a)) mK := by
    intro y hy
    rw [hlowK y hy.1 (hparts y hy.2)]
    exact (fail_agree e.sur e.b.less hT t1 p1 ndC (fun c hc => (hlow c hc).1) a y (hparts y hy.2)).symm
  have hpure' : ∀ p ∈ bO.body.map (renPole (unproxy s.g.cond)), pureOp p = true := by
    intro p hp'
    obtain ⟨p0, hp0, ep⟩ := List.mem_map.1 hp'
    rw [← ep, pureOp_ren]
    exact hPure p0 hp0
  have et := runOps_pure O scry _ hpure' _ _ _ _ _ _ _ hbo
  subst et
  refine ⟨rfl, ?_⟩
  rcases (runOps_agreeD O scry _ hbody st _ mK tr hAD).cases with
    ⟨e1, _⟩ | ⟨t', b, mc3, tr2', st2', e1, e2, hA2, _, _⟩
  · rw [hbo] at e1; cases e1
  rw [hbo] at e1
  cases e1
  have hsrcG : ∀ t ∈ topsC, read (unproxy s.g.cond t.2.1) mc3 = read (unproxy s.g.cond t.2.1) mK := by
    intro t ht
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
  have htops3 : All2 (fun t c => t.1 = c.1 ∧ t.2.2 = c.2.2 ∧ read (unproxy s.g.cond t.2.1) mc3 = some c.2.1)
      topsC H.tops :=
    htops.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, by rw [hsrcG t ht]; exact hr1.2.2⟩)
  refine ⟨mc3, e2, htops3, hfree0, fun m0 hm0 => ?_⟩
  refine subj_fail hok he hR hc hsrc hSB hND hCov hAp hk O scry rq hp V H a hr hH hall eC hbo
    (fun y hy hyt => by rw [hm0 y hyt]; exact hA2 y ⟨hy, hyt⟩)
    (htops3.imp_mem (fun t ht c hr1 => ⟨hr1.1, hr1.2.1, by
      rw [read_congr (hm0 _ (fun t' ht' hm' => by
        obtain ⟨t0b, ht0b, _, _, hsb⟩ := hmemL t' ht'
        obtain ⟨q', hq', hm2⟩ := (hstat t0b ht0b).1 _ (hsb _ hm')
        exact (hstat t ht).2.1 q' hq' hm2))]
      exact hr1.2.2⟩))

/-- **(SUBJ) on the flag path is a lemma** of (BOND-PURE), (FREE-YES), (SRC-BOND), (REQ-NODEF), (NED-NOPROXY),
(COVER) and (TOPS-APART). -/
theorem subj_ok {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
    (hPure : ∀ p ∈ bO.body, pureOp p = true)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 : Gen TM}
    (hk : softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
      some ((wal, kon, rub), g2))
    (O : Oracle σ) (scry : Noun) (rq : List Req) (hp : rq.filter (atBond s o) = []) :
    SubjOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub) := by
  intro V H st tr a mo mc hr hH hall esf hlow htops t mo3 tr2 st2 hbo
  obtain ⟨et, mc3, e2, _, _, F⟩ := subj_body hok he hR hc hsrc hbO hFB hPure hSB hND hNP hCov hAp hk O scry rq hp
    V H st tr a mo mc hr hH hall esf
    (fun y hy hyp => by rw [hlow y hy]; exact closedFill_out H.tops _ y hyp) htops t mo3 tr2 st2 hbo
  refine ⟨A 0, et, fun w hw => ?_⟩
  obtain ⟨S, eS, hK⟩ := F mc3 (fun _ _ => rfl) w hw
  exact ⟨S, eS, A 0, mc3, e2, hK⟩

/-- **(SUBJ) on the free path is a lemma** of the same premises. -/
theorem subj_free_ok {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hsrc : ∀ t ∈ topsC, t.2.1 < g1.re)
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hFB : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
      x ∉ ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten)
    (hPure : ∀ p ∈ bO.body, pureOp p = true)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g2 : Gen TM}
    (hk : softConsM ((topsC.map fun (q, r, _) => (q, r)).reverse) e.ned 1 (softKno e) g1 =
      some ((wal, kon, rub), g2))
    (O : Oracle σ) (scry : Noun) (rq : List Req) (hp : rq.filter (atBond s o) = []) :
    SubjFreeOK O scry s rq o e topsC g1.re wal (bO.body.map (renPole (unproxy s.g.cond)))
      (kon.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond rub) := by
  intro V H st tr a mo mK hr hH hall esf hlow htops t mo3 tr2 st2 hbo
  obtain ⟨et, mc3, e2, htops3, hfree0, F⟩ := subj_body hok he hR hc hsrc hbO hFB hPure hSB hND hNP hCov hAp hk
    O scry rq hp V H st tr a mo mK hr hH hall esf (fun y hy _ => hlow y hy) htops t mo3 tr2 st2 hbo
  refine ⟨A 0, et, fun w hw => ?_⟩
  obtain ⟨mE, hsem, hEfr, _⟩ := freeSem_tries (unproxy s.g.cond) mc3 (tries_all2 htops3) hfree0
  rw [fits_tops, hall] at hsem
  obtain ⟨S, eS, hK⟩ := F mE hEfr w hw
  exact ⟨S, eS, A 0, mc3, mE, e2, hsem, hK⟩

/-! ## 9. `hsrc` is a fact of the text of `+soft-cut`

The source of every part that the cuts hand on is a register below `re-gen` behind the cuts: it is the source
of a request, or a register that `+re` gave during the cuts (row `eTrySrc` of the harness).  A static induction
over `softCutM`; no premise beyond `SoftInv.req`. -/

/-- The static fact of one cut: with the source and the registers of the table `got` below `re-gen`, `re-gen`
does not fall, the table stays below it, and so does the source of every part handed on. -/
def SrcSpec (f : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM) : Prop :=
  ∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk),
    f src x node pre got chk g = some ((ops, tops, got', chk'), g') →
    src < g.re → (∀ e ∈ got, e.2 < g.re) →
    g.re ≤ g'.re ∧ (∀ e ∈ got', e.2 < g'.re) ∧ ∀ t ∈ tops, t.2.1 < g'.re

theorem got_ite {c : Bool} {a : (Nat × Nat) × Nat} {l : SoftGot} {N : Nat} (ha : a.2 < N)
    (hl : ∀ e ∈ l, e.2 < N) : ∀ e ∈ (if c then a :: l else l), e.2 < N := by
  intro e he
  cases c with
  | false => exact hl e (by simpa using he)
  | true =>
    rcases (by simpa using he : e = a ∨ e ∈ l) with h | h
    · rw [h]; exact ha
    · exact hl e h

theorem cutGo_src (org : Nat) {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM}
    (hh : SrcSpec fh) (ht : SrcSpec ft) (pfx : List Pole) (useH useT : Bool)
    (src x : Nat) (ph pt : Nat × Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGo org pfx useH useT fh ft src x ph pt got chk g = some ((ops, tops, got', chk'), g'))
    (hgot : ∀ e ∈ got, e.2 < g.re) :
    g.re ≤ g'.re ∧ (∀ e ∈ got', e.2 < g'.re) ∧ ∀ t ∈ tops, t.2.1 < g'.re := by
  unfold cutGo at hk
  obtain ⟨rh, g1, e1, hk⟩ := bindC_some hk
  obtain ⟨rt, g2, e2, hk⟩ := bindC_some hk
  obtain ⟨⟨oa, ta, got3, chk2⟩, g3, eh, hk⟩ := bindC_some hk
  obtain ⟨⟨ob, tb, gotZ, chkZ⟩, gZ, et, hk⟩ := bindC_some hk
  have hk' := Option.some.inj hk
  cases hk'
  have c1 := gotReg_cases _ g g1 rh e1
  have c2 := gotReg_cases _ g1 g2 rt e2
  have G1 : g.re ≤ g1.re ∧ rh < g1.re := by
    rcases c1 with ⟨e, e'⟩ | ⟨_, e', e⟩
    · subst e'; exact ⟨Nat.le_refl _, hgot _ (lookup_mem _ _ _ e)⟩
    · subst e; subst e'; exact ⟨Nat.le_succ _, Nat.lt_succ_self _⟩
  have G2 : g1.re ≤ g2.re ∧ rt < g2.re := by
    rcases c2 with ⟨e, e'⟩ | ⟨_, e', e⟩
    · subst e'
      refine ⟨Nat.le_refl _, ?_⟩
      have := hgot _ (lookup_mem _ _ _ e)
      omega
    · subst e; subst e'; exact ⟨Nat.le_succ _, Nat.lt_succ_self _⟩
  have hgot2 : ∀ e ∈ got, e.2 < g2.re := fun e he => by have := hgot e he; omega
  obtain ⟨r3, hg3, ht3⟩ := hh rh _ ph.1 ph.2 _ _ g2 g3 oa ta got3 chk2 eh (by omega)
    (got_ite (by show rt < g2.re; exact G2.2) (got_ite (by show rh < g2.re; omega) hgot2))
  obtain ⟨r4, hg4, ht4⟩ := ht rt _ pt.1 pt.2 got3 chk2 g3 g' ob tb got' chk' et (by omega) hg3
  refine ⟨by omega, hg4, fun t htm => ?_⟩
  rcases List.mem_append.1 htm with h | h
  · have := ht3 t h; omega
  · exact ht4 t h

theorem cutGoH_src (sur : NeedOrd) (k : Sock) (org : Nat) (pfx : List Pole) {h t : Need}
    (hh : SrcSpec (fun s x n p g c => softCutM sur k org s h x n p g c))
    (ht : SrcSpec (fun s x n p g c => softCutM sur k org s t x n p g c))
    (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGoH sur k org pfx h t src x node pre got chk g = some ((ops, tops, got', chk'), g'))
    (hgot : ∀ e ∈ got, e.2 < g.re) :
    g.re ≤ g'.re ∧ (∀ e ∈ got', e.2 < g'.re) ∧ ∀ t ∈ tops, t.2.1 < g'.re := by
  unfold cutGoH at hk
  cases hp : softHalves node pre with
  | none => rw [hp] at hk; simp [crashM] at hk
  | some pp =>
    obtain ⟨ph, pt⟩ := pp
    rw [hp] at hk
    exact cutGo_src org hh ht pfx _ _ src x ph pt got chk g g' ops tops got' chk' hk hgot

/-- **The sources of the parts that one cut hands on are below `re-gen` behind it.** -/
theorem softCutM_src (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need),
    SrcSpec (fun src x node pre got chk => softCutM sur k org src ned x node pre got chk)
  | Need.none => by
    intro src x node pre got chk g g' ops tops got' chk' hk _ hgot
    have hk' := Option.some.inj hk
    cases hk'
    exact ⟨Nat.le_refl _, hgot, fun t ht => by cases ht⟩
  | Need.lax _ _ _ _ => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    simp [softCutM, crashM] at hk
  | Need.this r => by
    intro src x node pre got chk g g' ops tops got' chk' hk hs hgot
    replace hk : softCutM (Map := TM) sur k org src (Need.this r) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM] at hk
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨Nat.le_refl _, hgot, fun t ht => ?_⟩
      rw [List.mem_singleton.1 ht]; exact hs
    · rw [if_neg htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      exact ⟨Nat.le_refl _, hgot, fun t ht => by cases ht⟩
  | Need.pair h t => by
    have IHh := softCutM_src sur k org h
    have IHt := softCutM_src sur k org t
    intro src x node pre got chk g g' ops tops got' chk' hk hs hgot
    replace hk : softCutM (Map := TM) sur k org src (Need.pair h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_pair] at hk
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hsu : sureAt node sur k with
      | none => rw [hsu] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hsu] at hk
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨Nat.le_refl _, hgot, fun t ht => ?_⟩
          rw [List.mem_singleton.1 ht]; exact hs
        | true =>
          rw [hsu] at hk
          exact cutGoH_src sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hgot
    · rw [if_neg htop] at hk
      exact cutGoH_src sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hgot
  | Need.both r h t => by
    have IHh := softCutM_src sur k org h
    have IHt := softCutM_src sur k org t
    intro src x node pre got chk g g' ops tops got' chk' hk hs hgot
    replace hk : softCutM (Map := TM) sur k org src (Need.both r h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_both] at hk
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hsu : sureAt node sur k with
      | none => rw [hsu] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hsu] at hk
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨Nat.le_refl _, hgot, fun t ht => ?_⟩
          rw [List.mem_singleton.1 ht]; exact hs
        | true =>
          rw [hsu] at hk
          exact cutGoH_src sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hgot
    · rw [if_neg htop] at hk
      exact cutGoH_src sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hgot

/-- The loop over the requests: the sources of the parts handed on are below `re-gen` behind the cuts. -/
theorem softCutsM_src (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g g' : Gen TM) (ops : List Pole)
      (tops : List (Nat × Nat × Need)),
    softCutsM axs sur k reqs got chk acc g = some ((ops, tops), g') →
    (∀ q ∈ reqs, q.1 < g.re) → (∀ e ∈ got, e.2 < g.re) → (∀ t ∈ acc.2, t.2.1 < g.re) →
    ∀ t ∈ tops, t.2.1 < g'.re
  | [], got, chk, acc, g, g', ops, tops, hk, _, _, hacc => by
    have hk' : (some (acc, g) : Option ((List Pole × List (Nat × Nat × Need)) × Gen TM)) =
        some ((ops, tops), g') := hk
    cases hk'
    exact hacc
  | (src, ned, node, pre) :: rest, got, chk, acc, g, g', ops, tops, hk, hq, hgot, hacc => by
    obtain ⟨o, t, got1, chk1, g1, e1, e2⟩ := softCutsM_cons hk
    obtain ⟨r1, hg1, ht1⟩ := softCutM_src sur k _ ned src 1 node pre got chk g g1 o t got1 chk1 e1
      (hq _ (List.mem_cons_self ..)) hgot
    refine softCutsM_src axs sur k rest got1 chk1 _ g1 g' ops tops e2
      (fun q hq' => by have := hq q (List.mem_cons_of_mem _ hq'); omega) hg1 (fun t' ht' => ?_)
    rcases List.mem_append.1 ht' with h | h
    · have := hacc t' h; omega
    · exact ht1 t' h

/-- **`hsrc` (row `eTrySrc`) is a lemma**: the source of every part that the cuts of an open call hand on is
below `re-gen` behind the cuts. -/
theorem cuts_src {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1)) :
    ∀ t ∈ topsC, t.2.1 < g1.re :=
  softCutsM_src axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g g1 opsC topsC hc
    (fun q hq => (hok.soft.req o e he q (List.mem_reverse.1 hq)).1) (fun _ h => by cases h)
    (fun _ h => by cases h)

/-! ## 10. The three laws of `+soft-emit` with tries, (SUBJ) and `hsrc` discharged -/

/-- **`+soft-emit` for a tail call with tries (kind 1), on the free path, with (SUBJ) a lemma** (`subj_free_ok`):
`soft_emit_free1` without `hSubj` and `hsrc`, under
(BOND-PURE) `hPure`, (REQ-NODEF) `hND`, (COVER) `hCov` and (TOPS-APART) `hAp` (rows `eSubjPure`, `eReqNoDef`,
`eCover`, `eTopsApart` of harness H46). -/
theorem soft_emit_free1S {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 1)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ [])
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hFY : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
    (hPure : ∀ p ∈ bO.body, pureOp p = true)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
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
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 :=
  soft_emit_free1 hok he hR hE hk hax hc hnt (cuts_src hok he hc) hbO hFY O scry X X' rq hp hrqo hXo hX hXh hXh' hXo' hXl hXl'
    hrql hXn hLP hSB hNP
    (fun wal kon rub g2 hk' => subj_free_ok hok he hR hc (cuts_src hok he hc) hbO
      (fun p hp' x hx hd => by obtain ⟨t, ht, hy⟩ := mem_dfn.1 hd; exact hFY p hp' x hx t ht hy)
      hPure hSB hND hNP hCov hAp hk' O scry rq hp)

/-- **`+soft-emit` for a call of kind 0 with tries, on the free path, with (SUBJ) a lemma** (`subj_free_ok`):
`soft_emit_free0` without `hSubj` and `hsrc`, under
(BOND-PURE) `hPure`, (REQ-NODEF) `hND`, (COVER) `hCov` and (TOPS-APART) `hAp` (rows `eSubjPure`, `eReqNoDef`,
`eCover`, `eTopsApart` of harness H46). -/
theorem soft_emit_free0S {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 0)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ [])
    {bO : Blob} (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbP : HoonMap.get s.g.blocks e.plain =
      some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩)
    (hFY : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
    (hPN : HoonMap.get s.g.cond e.pro = none)
    (hPure : ∀ p ∈ bO.body, pureOp p = true)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
    (O : Oracle σ) (scry : Noun)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (hX : ∀ x, x ≠ o → HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXp : X.Inert e.plain) (hXp' : X'.Inert e.plain) (hrqp : rq.filter (·.o == e.plain) = [])
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (Aft : Nat → Prop) (hAo : Aft e.out)
    (hAn : ∀ x, Aft x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain)
    (hAj : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, Aft j.there)
    (hLive : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        ∀ r ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r)
    (hXD : ∀ x, Aft x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
      (fun j' => Aft j'.there ∧ j'.args = []) X X' x) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) → Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 :=
  soft_emit_free0 hok he hR hE hk hax hc hnt (cuts_src hok he hc) hbO hbP hFY hPN O scry X X' rq hp hrqo hXo hX hXh hXh' hXo'
    hXl hXl' hrql hXp hXp' hrqp hXn hLP hSB hNP
    (fun wal kon rub g2 hk' => subj_free_ok hok he hR hc (cuts_src hok he hc) hbO
      (fun p hp' x hx hd => by obtain ⟨t, ht, hy⟩ := mem_dfn.1 hd; exact hFY p hp' x hx t ht hy)
      hPure hSB hND hNP hCov hAp hk' O scry rq hp)
    Aft hAo hAn hAj hLive hXD

/-- **`+soft-emit` for a deferred `%mean` (kind 2) with tries, on the flag path, with (SUBJ) a lemma** (`subj_ok`):
`soft_emit_mean` without `hSubj` and `hsrc`, under
(BOND-PURE) `hPure`, (REQ-NODEF) `hND`, (COVER) `hCov` and (TOPS-APART) `hAp` (rows `eSubjPure`, `eReqNoDef`,
`eCover`, `eTopsApart` of harness H46). -/
theorem soft_emit_meanS {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hR : ReqOK s e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) (hk : e.kin = 2)
    {axs : List (Nat × Nat)} {opsC : List Pole} {topsC : List (Nat × Nat × Need)} {g1 : Gen TM}
    (hax : softAxes e.ned 1 [] = some axs)
    (hc : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1))
    (hnt : softTriesP topsC ≠ [])
    {bO pla : Blob} {epil : Nat} {body : Noun}
    (hbO : HoonMap.get s.g.blocks o = some bO)
    (hbP : HoonMap.get s.g.blocks e.plain = some pla) (hfP : pla.fin = Termin.hop (jmp0 e.out))
    (haux : e.aux = some (epil, body))
    (hEn : epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o)
    (hFY : ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2)
    (hNP : ∀ k c, HoonMap.get s.g.cond k = some c → ∀ q ∈ e.req, c.1 ∉ flattenNeed q.2.1)
    (hPure : ∀ p ∈ bO.body, pureOp p = true)
    (hND : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1,
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hCov : coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true)
    (hAp : ∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')
    (O : Oracle σ) (scry : Noun) (hB : OracleTrace O)
    (X X' : Hook σ) (rq : List Req)
    (hp : rq.filter (atBond s o) = []) (hrqo : rq.filter (·.o == o) = [])
    (hXo : Hook.Same X (softX O scry s rq) o)
    (Bef Aft : Nat → Prop)
    (hBn : ∀ x, Bef x → x ≠ e.plain ∧ x ≠ epil)
    (hBj : ∀ x b, Bef x → x ≠ e.head → HoonMap.get (unpM s.g) x = some b →
      ∀ j' ∈ Opt.getJmps b.fin, Bef j'.there)
    (hX : ∀ x, Bef x → x ≠ o →
      HookOK s.g.re (fun _ => True) (fun y => y ≠ o ∧ y ≠ e.last ∧ Bef y) (fun _ => []) X X' x)
    (hXh : X.Inert e.head) (hXh' : X'.Inert e.head) (hXo' : X'.Inert o)
    (hXl : X.Inert e.last) (hXl' : X'.Inert e.last) (hrql : rq.filter (·.o == e.last) = [])
    (hXp : X.Inert e.plain) (hXp' : X'.Inert e.plain) (hrqp : rq.filter (·.o == e.plain) = [])
    (hXe : X.Inert epil) (hXe' : X'.Inert epil)
    (hXn : ∀ y, s.g.bo ≤ y → X'.Inert y ∧ rq.filter (·.o == y) = [])
    (hLP : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (hSB : ∀ q ∈ e.req,
      unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hAo : Aft e.out)
    (hAn : ∀ x, Aft x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain)
    (hAj : ∀ x b, Aft x → HoonMap.get (unpM s.g) x = some b → ∀ j' ∈ Opt.getJmps b.fin, Aft j'.there)
    (hLive : ∀ x b, Aft x → x ≠ epil → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ y ∈ Opt.poleRegs p, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y) ∧
      ∀ y ∈ Opt.finRegs b.fin, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hLiveE : ∀ epi, HoonMap.get s.g.blocks epil = some epi →
      ∀ y ∈ Opt.finRegs (renFin (unproxy s.g.cond) epi.fin),
        FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hLiveP : ∀ epi, HoonMap.get s.g.blocks epil = some epi →
      ∀ p ∈ epi.body.dropLast, ∀ y ∈ Opt.poleRegs (renPole (unproxy s.g.cond) p),
        FailD s e (bO.body.map (renPole (unproxy s.g.cond))) y)
    (hXD : ∀ x, Aft x → Hook.RespD (FailD s e (bO.body.map (renPole (unproxy s.g.cond))))
      (fun j' => Aft j'.there ∧ j'.args = []) X X' x)
    (hXB : ∀ x, Aft x → X'.Blur x)
    (hXK : ∀ x, Aft x → ∀ y, s.g.re ≤ y → X'.Keep y x)
    (hrqN : ∀ q ∈ rq, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O (unpM s.g) X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ j.there ≠ e.last ∧ Bef j.there ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re) →
        Agree s.g.re m m' →
        ∃ r', runSoft O (unpM g') X' rq scry st m' tr j = some r' ∧
          blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 :=
  soft_emit_mean hok he hR hE hk hax hc hnt (cuts_src hok he hc) hbO hbP hfP haux hEn O scry hB X X' rq hp hrqo hXo Bef Aft hBn
    hBj hX hXh hXh' hXo' hXl hXl' hrql hXp hXp' hrqp hXe hXe' hXn hLP hSB
    (fun wal kon rub g2 hk' => subj_ok hok he hR hc (cuts_src hok he hc) hbO
      (fun p hp' x hx hd => by obtain ⟨t, ht, hy⟩ := mem_dfn.1 hd; exact hFY p hp' x hx t ht hy)
      hPure hSB hND hNP hCov hAp hk' O scry rq hp)
    hAo hAn hAj hLive hLiveE hLiveP hXD hXB hXK hrqN

end Formalization.SkaModel.RunSpec
