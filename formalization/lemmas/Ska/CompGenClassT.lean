import lemmas.Ska.CompGenClassS
import lemmas.Ska.CompGenClassL

/-!
# The cons and `[7 p q]` at entry-free goals (`NextGC0`), no premise

README Gaps 12.39, item 12 (g).  The texts of `closedS_cons_of` and
`closedS_n7` with the fronts vacuous: the halves of a cons at an entry-free
goal have no entry (`ConsGAt.labH`, `labT`), so the parts' `FrontsSG` and
no-re-pointing hold vacuously; `q` of `[7 p q]` runs at the goal itself, `p`
at `q`'s result in `NextG7`.  The formula is read through `MinkCC` and
`MinkC7` only (C14).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`GenFrag6` is annotated** at every subject predicate, for any code. -/
theorem ck6_annot {lib : Lib} {code : Bell → Option Nomm} {f : Noun} {nm : Nomm} (h : GenFrag6 f nm) :
    ∀ P, Annot lib code P f nm := by
  induction h with
  | n0 _ => exact fun _ => Annot.n0
  | n1 k => exact fun _ => Annot.n1
  | n3 _ ih => exact fun P => Annot.n3 (ih P)
  | n4 _ ih => exact fun P => Annot.n4 (ih P)
  | n5 _ _ ihp ihq => exact fun P => Annot.n5 (ihp P) (ihq P)
  | cons hp _ ihp ihq =>
    intro P
    cases hp <;> exact Annot.cons (ihp P) (ihq P)
  | @n7 fb fc p q _ _ ihp ihq => exact fun P => Annot.n7 (ihp P) (ihq (Img lib P fb))
  | n6 hc _ _ iha ihb => exact fun P => Annot.n6 (ck2_annot hc P) (iha P) (ihb P)

/-- **`+mink` on a `GenFrag6` formula is its nomm's pure value.** -/
theorem genFrag6_minkEq {f : Noun} {nm : Nomm} (h : GenFrag6 f nm) (lib : Lib) (P : Noun → Prop) :
    MinkEq lib P f nm := fun s hs gul tm r =>
  mink_pure (codeOK_none lib) (genFrag6_pure h) (ck6_annot h P) hs gul tm r

theorem genFrag6_cell {f : Noun} {nm : Nomm} (h : GenFrag6 f nm) : ∃ a b, f = C a b := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- **A computation run under `%next` in the class at entry-free goals** (B9):
`NextGC0`'s clauses for any run, so that `NextGC0` of a nomm is `RunGC0` of
its `runLC` at every `sup` (`nextGC0_run`); a part of a cons may also be
its second part followed by `+past` of the first (`runPast`). -/
abbrev RunGC0 (lib : Lib) (N : Needs) (P : Noun → Prop) (f : Noun)
    (run : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S},
    PremG (Map := Map) L th g0 → entries L = [] → run (CGoalL.next L th) region g0 = some (nex, g1) →
    ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowR g0 g1 ∧ ResG (Map := Map) L g0 g1 nex.laz ∧
      TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1

theorem nextGC0_run {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : NextGC0 (S := S) (Map := Map) lib N env P f nm) (sup : Option Nomm) :
    RunGC0 (S := S) (Map := Map) lib N P f (runLC env sup nm) :=
  fun G hL hr => H G hL hr

/-- `+split`, `+into` or given halves of an entry-free goal set only tags. -/
theorem consHow_tagC {spl : ConsWay} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 gS : Gen Map}
    {hed tel : Lazy S} (h : ConsHow false spl L th region g0 hed tel gS) (hL : entries L = []) :
    TagCS region g0 gS := by
  cases spl with
  | split =>
    exact (splitL_tagC (R := region) (show ConsSplitAt L th g0 hed tel gS from h).hs
      (fun e he => absurd he (by simp [hL]))).1
  | given => obtain ⟨rfl, -⟩ := h; exact TagCS.refl _ _
  | edit a =>
    obtain ⟨u, hu, tu, -, -, -, hi⟩ := h
    exact TagCS.of_k (kt_into _ _) (kc_into _ _) (kd_into _ _) hi

/-- **A cons taken apart at an entry-free goal, its parts in the class**:
the halves split (the cons), given (the pair of `[5 p q]`) or made by
`+into` (`%10`), the parts' runs in `RunGC0` at the halves, the copy
(`resG_copy`, `frameG_consG`, `consSemPre_of`, `semCoreG_consG`).  B9: the
parts' runs are any computations (`ConsGAt`'s `runp`, `runq`: a part may be
parked by `+past`), and a part may call: its `+mink` is asked to be its
pure value only where the other part's need can fail (`Mp`, `Mq`).  B12:
with the first part's half parked behind the second (`pk`), the first part
runs at its goal `[bunt ~ [g0.bo+1 hs]]` (`Hps`: `NextGCS`'s clause with
`NextGC0`'s tags; since B14 `RunG7` at flat goals, which that goal is), and the
parking block is the step from the second part's
jump to the split's block (`consFill_park`). -/
theorem runOKGen_consG0 (lib : Lib) (N : Needs) {pk : Bool} {spl : ConsWay} {P : Noun → Prop} {f fp fq : Noun}
    {p q : Nomm} (M : MinkCC lib P spl.K f fp fq) {runp runq : CGoalL S → List Nat → CM Map (NextL S)}
    (Hp : RunGC0 (S := S) (Map := Map) lib N P fp runp)
    (Hps : pk = true → RunG7 (S := S) (Map := Map) (fun L => Flat L) lib N P fp runp)
    (Hq : RunGC0 (S := S) (Map := Map) lib N P fq runq)
    {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp}
    {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S}
    (CA : ConsGAt pk spl L th runp runq region g0 g1 nex hed tel gS g2 g3 nq np) (G : PremG (Map := Map) L th g0)
    (hL : entries L = []) (Mp : MinkEq lib (fun s => P s ∧ ¬ FitsS nq.laz.sure s) fp p)
    (Mq : MinkEq lib (fun s => P s ∧ ∃ x, ¬ FitsS hed.sure x) fq q) :
    ∃ Q : Wit, RunOKGen lib N P f L th Q false g0 g1 nex ∧ GrowR g0 g1 ∧
      ResG (Map := Map) L g0 g1 nex.laz ∧ TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1 := by
  have eT : entries tel = [] := by
    cases e : entries tel with
    | nil => rfl
    | cons x xs =>
      have := CA.labT x (by rw [e]; exact List.mem_cons_self ..)
      rw [hL] at this; cases this
  -- the split, and the parking block (tagged with the region)
  have S1 : TagCS region g0 gS ∧ (pk = true → TagOK region gS (g0.bo + 1)) := by
    cases pk with
    | false => exact ⟨consHow_tagC CA.how hL, fun h => absurd h Bool.false_ne_true⟩
    | true =>
      have dS := CA.dS
      obtain ⟨-, hg, hs, gP, h, -, rfl⟩ := CA.how.park
      have e1 : g0.bo + 1 = gP.bo := (consHow_bo h hg).symm
      simp only [tagged_drop, emitted_drop] at dS
      obtain ⟨T2, T2o⟩ := lazyBound_tagCS (jmp0 g0.bo) region dS
      rw [e1]
      exact ⟨(consHow_tagC h hL).trans T2, fun _ => T2o⟩
  have Pq := premG_tel CA G
  obtain ⟨Qq, Rq, Gq, Resq, Tq, Eq⟩ := Hq Pq eT CA.rq
  have Nq : ∀ a ∈ (entries tel).map Prod.fst, ¬ RepointG gS g2 a := by rw [eT]; simp
  have Pp := premG_hed CA G Rq.toFrameG Gq
  have HP : ∃ Qp : Wit, RunOKGen lib N P fp hed nq.th Qp false g2 g3 np ∧ GrowR g2 g3 ∧
      (∀ a ∈ (entries hed).map Prod.fst, ¬ RepointG g2 g3 a) ∧ ResG (Map := Map) hed g2 g3 np.laz ∧
      TagCS region g2 g3 ∧ ∀ e ∈ entries np.laz, TagOK region g3 e.1 := by
    cases pk with
    | false =>
      have eH : entries hed = [] := by
        cases e : entries hed with
        | nil => rfl
        | cons x xs =>
          have := (CA.labH x (by rw [e]; exact List.mem_cons_self ..)).resolve_right Bool.false_ne_true
          rw [hL] at this; cases this
      obtain ⟨Qp, Rp, Gp, Resp, Tp, Ep⟩ := Hp Pp eH CA.rp
      exact ⟨Qp, Rp, Gp, by rw [eH]; simp, Resp, Tp, Ep⟩
    | true =>
      obtain ⟨-, -, hs, rfl, -⟩ := CA.parkS G
      refine Hps rfl Pp (flat_mk fun e he => ?_) (fun e he => ?_) CA.rp
      · rw [List.mem_singleton.mp he]; simp [ofSure, sure_mk]
      · rw [entries_park, List.mem_singleton] at he; subst he
        exact (S1.2 rfl).cs Tq
  obtain ⟨Qp, Rp, Gp, Np, Resp, Tp, Ep⟩ := HP
  obtain ⟨Sc, Ec⟩ := copyL_tagC CA.cp Ep (fun e hm => (Eq e hm).cs Tp)
  have d3 : g3.drop = false := Rp.drop.trans (Rq.drop.trans CA.dS)
  have CO := CA.copyOK d3 Resp.lu Resq.lu
  have HA := halvesApart_split CA G
  obtain ⟨RG, LD⟩ := resG_copy Rq.toFrameG Rp.toFrameG Pq Pp Resq Resp HA (CA.halfH G) (CA.halfT G) CA.reS d3
    CA.cp CA.hc CO
  have CP : CopyPreAt (Map := Map) (g3.emitted ⟨[], [], Termin.hop np.th⟩) ((g3.bo, np.laz) :: entries np.laz)
      ((g3.bo, nq.laz) :: entries nq.laz) :=
    cc_copyPreAt_re (emitted_re _ _).symm (copyPreG Rq.toFrameG Rp.toFrameG Pq Pp Resq Resp HA)
  obtain ⟨Fr, GU, NR⟩ := frameG_consG CA G Rq.toFrameG Gq Nq Rp.toFrameG Gp Np Resp.lu Resq.lu
    (CopyOKL.runAt CO) CP LD
  have X := consSemPre_of lib CA G Rq.toFrameG Gq Nq Resq Rp.toFrameG Gp Np Resp
  -- the step from `q`'s jump to the split's block: nothing, or the parking block
  have F : ConsFill (Map := Map) lib Qp hed (parkedHalf pk hed) (consJq pk spl th g0.bo) (consJq false spl th g0.bo)
      L g0 g2 g1 nex := by
    cases pk with
    | false => exact consFill_refl _ _ _ _ _ _ _ _ _
    | true =>
      obtain ⟨-, hg, -⟩ := CA.how.park
      obtain ⟨-, eT', hs, rfl, -, -, -, bS, hb⟩ := CA.parkS G
      have ejo : consJq false spl th g0.bo = jmp0 g0.bo := by
        cases spl with
        | given => exact absurd rfl hg
        | split => rfl
        | edit a => rfl
      have bq := Rq.bo
      have bp := Rp.bo
      have hb2 : HoonMap.get g2.blocks (g0.bo + 1) = some ⟨[], [], Termin.hop (consJq false spl th g0.bo)⟩ := by
        rw [Rq.keep (g0.bo + 1) (by omega) (by rw [eT']; simp), hb, ejo]
      have hq : g0.bo + 1 ∉ (entries nq.laz).map Prod.fst := fun h => by
        obtain ⟨e, he, e1⟩ := List.mem_map.mp h
        rcases (Rq.labs e he).1 with h | h
        · rw [eT'] at h; simp at h
        · omega
      exact consFill_park (by rw [ejo]; rfl)
        (X : ConsSemPre (Map := Map) lib spl.K L th (consJq false spl th g0.bo)
          (Lazy.mk Sure.bunt [] [(g0.bo + 1, ofSure hs)]) hs tel g0 gS g2 g3 g1 nq np nex)
        Rp.front (Np _ (by rw [entries_park]; simp)) hb2 (by omega) (by omega) hq (CA.halfH G).goalReg
  obtain ⟨sem, semB, nec⟩ := semCoreG_consG M Mp Mq Rq Rp (CA.halfH G).goalReg (CA.halfT G).goalReg X F
  refine ⟨consWit spl.K Qp Qq, { toFrameG := Fr, nec := nec, front := ?_, sem := sem, semB := semB }, GU, RG,
    S1.1.trans (Tq.trans (Tp.trans Sc)), Ec⟩
  intro a ha
  rw [hL] at ha; simp at ha

/-- **The cons at entry-free goals, no premise.** -/
theorem closed0_cons (lib : Lib) (N : Needs) (env : CallEnv) : Closed0Cons S Map lib N env := by
  intro P f fp fq p q M hpp hqp Mp Mq Hp Hq sup region g0 g1 L th nex G hL h
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk, -⟩ := consGAt_of_run env sup (Or.inl hqp) G h
  obtain rfl := hpk hqp
  rw [runPast_pure env sup hpp] at CA
  exact runOKGen_consG0 lib N (spl := ConsWay.split) M (nextGC0_run Hp sup) (fun h => absurd h Bool.false_ne_true) (nextGC0_run Hq sup) CA G hL
    (Mp.sub fun _ h => h.1) (Mq.sub fun _ h => h.1)

/-- **A pair with given halves at its sure goal, no premise** (`GivenHalves`:
the pair of `[5 p q]` at `[this a this a+1]`, and the cons under `%pick` at
the goal that asks nothing): the cons with given halves (`consGAt_given`,
`runOKGen_consG0`): `q` under `%next tu th`, `+past` (nothing, `p` is
pure), `p` under `%next hu nq.th`, `+copy`. -/
theorem pairG0 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fp fq : Noun} {p q : Nomm}
    (M : MinkCC lib P consK f fp fq) (hpp : p.pure = true) (Mp : MinkEq lib P fp p) (Mq : MinkEq lib P fq q)
    (Hp : NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q)
    {sup : Option Nomm} {region : List Nat} {g0 g2 g5 g6 g1 : Gen Map} {u hu tu : Sure S}
    (gh : GivenHalves u hu tu) {th : Jmp}
    {nexF nexF' nexS nex : NextL S} (G : PremG (Map := Map) (ofSure u) th g0)
    (k4 : runLC env sup q (CGoalL.next (ofSure tu) th) region g0 = some (nexF, g2))
    (k5 : pastL env.cod nexF p region g2 = some (nexF', g5))
    (k6 : runLC env sup p (CGoalL.next (ofSure hu) nexF'.th) region g5 = some (nexS, g6))
    (k7 : copyL nexS nexF'.laz g6 = some (nex, g1)) :
    ∃ Q : Wit, RunOKGen lib N P f (ofSure u) th Q false g0 g1 nex ∧ GrowR g0 g1 ∧
      ResG (Map := Map) (ofSure u) g0 g1 nex.laz ∧ TagCS region g0 g1 ∧
      ∀ e ∈ entries nex.laz, TagOK region g1 e.1 := by
  rw [pastL_pure _ _ hpp, pure_apply] at k5
  simp only [Option.some.injEq, Prod.mk.injEq] at k5
  obtain ⟨rfl, rfl⟩ := k5
  exact runOKGen_consG0 lib N (spl := ConsWay.given) M (nextGC0_run Hp sup) (fun h => absurd h Bool.false_ne_true) (nextGC0_run Hq sup)
    (consGAt_given gh G.drop k4 k6 k7) G (entries_ofSure _) (Mp.sub fun _ h => h.1) (Mq.sub fun _ h => h.1)

/-- **`[10 [a v] q]` under `%next` of a sure goal, taken apart**: `+into`,
`+past` of the edited noun's half behind the new part `v` (`nh`: unchanged,
or parked behind a new block when `v` is hinted; B10), `v` then `+past`
behind the edited noun `q` (`runPast`; B9: `q` may call), `q` at `nh`,
`+copy`. -/
theorem runLC_ten_apart (env : CallEnv) (sup : Option Nomm) {a : Nat} {v q : Nomm}
    {u : Sure S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (h : runLC env sup (Nomm.n10 a v q) (CGoalL.next (ofSure u) th) region g0 = some (nex, g1)) :
    ∃ (hu tu : Sure S) (gS gH g2 g3 : Gen Map) (nh nq np : NextL S),
      into ⟨u, th⟩ a g0 = some ((tu, hu, g0.bo), gS) ∧
      pastL env.cod ⟨ofSure hu, jmp0 g0.bo⟩ v region gS = some (nh, gH) ∧
      runPast env sup q v (CGoalL.next (ofSure tu) nh.th) region gH = some (nq, g2) ∧
      runLC env sup q (CGoalL.next nh.laz nq.th) region g2 = some (np, g3) ∧
      copyL np nq.laz g3 = some (nex, g1) := by
  have e : (runLC env sup (Nomm.n10 a v q) (CGoalL.next (ofSure u) th) region : CM Map (NextL S)) = (do
        let (don, rec, o) ← intoL ⟨ofSure u, th⟩ a
        let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
        let nexDon ← runLC env sup v (CGoalL.next don nexR.th) region
        let nexDon ← pastL env.cod nexDon q region
        let nexRec ← runLC env sup q (CGoalL.next nexR.laz nexDon.th) region
        copyL nexRec nexDon.laz) := rfl
  rw [e] at h
  obtain ⟨⟨don', rec', o⟩, gS, hs, h⟩ := bind_some h
  rw [intoL_mk, map_apply] at hs
  obtain ⟨⟨⟨tu, hu, o'⟩, gS'⟩, hi, e2⟩ := Option.map_eq_some_iff.mp hs
  simp only [Prod.mk.injEq] at e2
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e2
  obtain rfl : o' = g0.bo := (into_okK hi).2.1
  simp only at h
  obtain ⟨nexR, gb, hph, h⟩ := bind_some h
  obtain ⟨nq, g2, h3, h⟩ := bind_some h
  obtain ⟨nq', g2', hp2, h⟩ := bind_some h
  obtain ⟨np, g3, h4, hcp⟩ := bind_some h
  exact ⟨hu, tu, gS', gb, g2', g3, nexR, nq', np, hi, hph,
    by simp only [runPast, bind_apply, h3, Option.bind_some]; exact hp2, h4, hcp⟩

/-- **`[10 [a v] q]` at a sure goal, its parts' runs read off** (B13; the
`%10` twin of `consGAt_of_run`): `+into`, then `+past` of the edited noun's
half behind the new part `v`.  When `v` is pure (or hinted, and the half asks
nothing) the half is kept (`consGAt_edit`, `pk = false`); when `v` is hinted
the half may be parked behind a new block (`consGAt_park`, `pk = true`). -/
theorem consGAt_of_ten (env : CallEnv) (sup : Option Nomm) {a : Nat} {v q : Nomm}
    {u : Sure S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hv : v.pure = true ∨ hinted env.cod v = some true) (G : PremG (Map := Map) (ofSure u) th g0)
    (h : runLC env sup (Nomm.n10 a v q) (CGoalL.next (ofSure u) th) region g0 = some (nex, g1)) :
    ∃ (pk : Bool) (hed tel : Lazy S) (gS g2 g3 : Gen Map) (nq np : NextL S),
      ConsGAt pk (ConsWay.edit a) (ofSure u) th (runLC env sup q) (runPast env sup q v) region g0 g1 nex hed tel
        gS g2 g3 nq np ∧
      (v.pure = true → pk = false) ∧ (hinted env.cod v = some true → pk = false → ∀ x, FitsS hed.sure x) := by
  obtain ⟨hu, tu, gS, gH, g2, g3, nh, nq, np, hi, hph, h3, h4, hcp⟩ := runLC_ten_apart env sup h
  rcases hv with hvp | hh
  · obtain ⟨e1, e2⟩ := pastL_pure_eq env.cod hvp hph
    subst nh; subst gH
    exact ⟨false, _, _, gS, g2, g3, nq, np, consGAt_edit G hi h3 h4 hcp, fun _ => rfl,
      fun hh => by simp [hinted_pure env.cod v hvp] at hh⟩
  · rcases pastL_hinted hh hph with ⟨e1, e2, hn, hsm, -⟩ | ⟨rfl, rfl⟩
    · subst nh; subst gH
      exact ⟨false, _, _, gS, g2, g3, nq, np, consGAt_edit G hi h3 h4 hcp,
        fun hvp => by simp [hinted_pure env.cod v hvp] at hh, fun _ _ x => ⟨by rw [hn]; trivial, looks_small hsm x⟩⟩
    · obtain ⟨bS, E, hcond, GU, -, -, -⟩ := cb_into hi G
      rw [bS] at h3 h4
      exact ⟨true, _, _, _, g2, g3, nq, np, consGAt_park ConsWay.noConfusion G (entries_ofSure u)
        ⟨u, hu, tu, rfl, rfl, rfl, hi⟩ (E.2.2.1.trans G.drop) E.1 hcond GU bS (Raw.labUniq_ofSure _)
        (fun e he => by rw [entries_ofSure] at he; cases he) h3 h4 hcp,
        fun hvp => by simp [hinted_pure env.cod v hvp] at hh, fun _ h => absurd h (by decide)⟩

/-- **`[10 [a v] q]` at entry-free goals, no premise** (C15): the parts in
`NextGC0`, the formula an edit of theirs for `+mink` (`MinkCC` at
`editK a`).  It is the binary product whose halves `+into` makes
(`consGAt_edit`): the new part `v` runs as the second part of a cons does,
the edited noun `q` as the first, and the product is the edit
(`runOKGen_consG0`). -/
theorem closed0_n10 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fv fq : Noun} {a : Nat}
    {v q : Nomm} (ha : a ≠ 0) (M : MinkCC lib P (editK a) f fq fv) (hvp : v.pure = true) (hqp : q.pure = true)
    (Mv : MinkEq lib P fv v) (Mq : MinkEq lib P fq q)
    (Hv : NextGC0 (S := S) (Map := Map) lib N env P fv v) (Hq : NextGC0 (S := S) (Map := Map) lib N env P fq q) :
    NextGC0 (S := S) (Map := Map) lib N env P f (Nomm.n10 a v q) := by
  intro sup region g0 g1 L th nex G hL h
  obtain ⟨u, rfl⟩ : ∃ u, L = ofSure u := ⟨_, eq_ofSure_of_entries hL⟩
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk, -⟩ := consGAt_of_ten env sup (Or.inl hvp) G h
  obtain rfl := hpk hvp
  rw [runPast_pure env sup hqp] at CA
  exact runOKGen_consG0 lib N (spl := ConsWay.edit a) M (nextGC0_run Hq sup) (fun h => absurd h Bool.false_ne_true) (nextGC0_run Hv sup)
    CA G hL (Mq.sub fun _ h => h.1) (Mv.sub fun _ h => h.1)

/-- **`[7 p q]` in `NextG7`** (track B14; `closed0_n7` is its instance at the entry-free goals): `q`
in `NextG7` at the goals `E`, `p` in `NextG7` at `q`'s results there (`E'`, `hE`), composed by
`runOKGen_sevenGF`; no goal entry is re-pointed (`ca_not_repoint`). -/
theorem nextG7_n7 (lib : Lib) (N : Needs) (env : CallEnv) {P : Noun → Prop} {f fb fc : Noun} {p q : Nomm}
    {E E' : Lazy S → Prop} (M : MinkC7 lib P f fb fc) (Hp : NextG7 (S := S) (Map := Map) E' lib N env P fb p)
    (hE : ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp} {nex : NextL S},
      E L → runLC env sup q (CGoalL.next L th) region g0 = some (nex, g1) → E' nex.laz)
    (Hq : NextG7 (S := S) (Map := Map) E lib N env (Img lib P fb) fc q) :
    NextG7 (S := S) (Map := Map) E lib N env P f (Nomm.n7 p q) := by
  intro sup region g0 g2 L th nex H hEL hT h
  rw [runLC_n7] at h
  obtain ⟨nx, g1, h1, h2⟩ := bind_some h
  obtain ⟨Qq, Rq, guq, -, Resq, Tq, Eq⟩ := Hq H hEL hT h1
  simp only [NextL.goal] at h2
  have hta : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · have e' : nx.th = th := e
      rw [e']; exact H.ta
  have Hp' : PremG (Map := Map) nx.laz nx.th g1 :=
    { goal := Rq.toFrameG.goalOut H.goal, nc := Rq.ncond, ec := Rq.econd, lu := Resq.lu, cl := Resq.cl,
      ecl := Resq.ecl, sa := Resq.sa, ta := hta, bo := Nat.le_trans H.bo Rq.bo, drop := Rq.drop.trans H.drop,
      up := guq.up H.up, clr := H.clr.growR guq, cb := Rq.cfr.below H.cb }
  obtain ⟨Qp, Rp, gup, nrp, Resp, Tp⟩ := Hp Hp' (hE hEL h1) Eq h2
  have hre1 := Rq.re
  have hre2 := Rp.re
  have hbo1 := Rq.bo
  refine ⟨sevenWit Qp Qq, runOKGen_sevenGF M Rq Rp gup nrp H.goal.sregs (fun e he => (H.goal.lab e he).2.1),
    guq.trans gup, ca_not_repoint H.goal H.up (guq.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, ?_⟩,
    Tq.trans Tp.1, Tp.2⟩
  intro e he r hr
  rcases Resp.eat e he r hr with ⟨e0, he0, hl0, hm0⟩ | hs | hf
  · rcases Resq.eat e0 he0 r hm0 with ⟨e1, he1, hl1, hm1⟩ | hs1 | hf1
    · exact Or.inl ⟨e1, he1, hl1.trans hl0, hm1⟩
    · exact Or.inr (Or.inl hs1)
    · exact Or.inr (Or.inr ⟨hf1.1, by omega⟩)
  · rcases Rq.regs r hs with hs1 | hf1
    · exact Or.inr (Or.inl hs1)
    · exact Or.inr (Or.inr ⟨hf1.1, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, hf.2⟩)

/-- **`[7 p q]` at entry-free goals**: `q` in `NextGC0`, `p` in `NextG7`
at `q`'s result (`nextG7_n7` at the entry-free goals). -/
theorem closed0_n7 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N7 S Map lib N env := by
  intro P f fb fc p q E M Hp hE Hq
  exact NextG7.to0 (nextG7_n7 (E := fun L => entries L = []) lib N env M Hp
    (fun {sup region g0 g1 L th nex} hL hr => hE (sup := sup) (goal := CGoal.next L.sure th) (region := region)
      (g0 := g0) (g1 := g1) (nex := nex) (by simp only [CGoal.toL]; rw [← eq_ofSure_of_entries hL]; exact hr))
    (NextGC0.to7 Hq))

#check @nextG7_n7
#check @closed0_n7

end Comp
end SkaModel
end Formalization
