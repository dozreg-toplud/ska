import lemmas.Ska.CompGenClassS
import lemmas.Ska.CompGenClassL
import lemmas.Ska.RawStEnt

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
    exact (splitL_tagC (R := region) (show ConsSplitAt ConsWay.split L th g0 hed tel gS from h).hs
      (fun e he => absurd he (by simp [hL]))).1
  | given => obtain ⟨rfl, -⟩ := h; exact TagCS.refl _ _
  | edit a =>
    obtain ⟨u, rfl⟩ : ∃ u, L = ofSure u := ⟨_, eq_ofSure_of_entries hL⟩
    obtain ⟨hu, tu, -, -, hi⟩ := wayRun_sure (show ConsSplitAt (ConsWay.edit a) (ofSure u) th g0 hed tel gS from h).hs
    exact TagCS.of_k (kt_into _ _) (kc_into _ _) (up_into _ _) hi

/-- **A parked half's goal `[bunt ~ [o hs]]` is flat and flag-free** (its sure part `bunt`). -/
theorem flatFree_park (u : Sure S) (o : Nat) :
    Flat (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) ∧ FlagFree (mk Sure.bunt [] [(o, ofSure u)] : Lazy S) :=
  ⟨flat_mk fun e he => by rw [List.mem_singleton.mp he]; simp [ofSure, sure_mk], Or.inl rfl⟩

/-- **A cons taken apart at an entry-free goal, its parts in the class**:
the halves split (the cons), given (the pair of `[5 p q]`) or made by
`+into` (`%10`), the parts' runs in `RunGC0` at the halves, the copy
(`resG_copy`, `frameG_consG`, `consSemPre_of`, `semCoreG_consG`).  B9: the
parts' runs are any computations (`ConsGAt`'s `runp`, `runq`: a part may be
parked by `+past`), and a part may call: its `+mink` is asked to be its
pure value only where the other part's need can fail (`Mp`, `Mq`).  B12:
with the first part's half parked behind the second (`pk`), the first part
runs at its goal `[bunt ~ [g0.bo+1 hs]]` (`Hps`: `NextGCS`'s clause with
`NextGC0`'s tags; since B14 `RunG7` at flat goals, which that goal is; B23 flat and
flag-free, its sure part `bunt`; B27 `RunG7` at that one goal, so that the head's first step there
may be read per run: `parkHalf` at flat flag-free goals, `Glue.parkHalfSix` where it `+kerf`s; B28
`RunG7` with the parked label re-pointable, `fun _ => True`: the head's labels are new to the whole,
so its `GrowFrom` is asked from `g0`, and `+fork` may re-point the parked block), and the
parking block is the step from the second part's
jump to the split's block (`consFill_park`, its front or its `FrontRG`). -/
theorem runOKGen_consG0 (lib : Lib) (N : Needs) {pk : Bool} {spl : ConsWay} {P : Noun → Prop} {f fp fq : Noun}
    {p q : Nomm} (M : MinkCC lib P spl.K f fp fq) {runp runq : CGoalL S → List Nat → CM Map (NextL S)}
    {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp}
    {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S}
    (Hp : RunGC0 (S := S) (Map := Map) lib N P fp runp)
    (Hps : pk = true → RunG7 (S := S) (Map := Map) (fun _ => True) (· = hed) lib N P fp runp)
    (Hq : RunGC0 (S := S) (Map := Map) lib N P fq runq)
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
  -- the head's labels are new to the whole (the parked label, or none)
  have hedG : ∀ a ∈ (entries hed).map Prod.fst, g0.bo ≤ a := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    rcases CA.labS G e he with h | h
    · rw [hL] at h; simp at h
    · omega
  have HP : ∃ Qp : Wit, RunOKGen lib N P fp hed nq.th Qp false g2 g3 np ∧
      GrowFrom (fun _ => True) ((entries hed).map Prod.fst) g2 g3 ∧ ResG (Map := Map) hed g2 g3 np.laz ∧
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
      exact ⟨Qp, Rp, Gp.toFrom, Resp, Tp, Ep⟩
    | true =>
      obtain ⟨-, -, hs, rfl, -⟩ := CA.parkS G
      obtain ⟨Qp, Rp, Gp, -, Resp, Tp, Ep⟩ := Hps rfl Pp rfl (fun e he => by
        rw [entries_park, List.mem_singleton] at he; subst he
        exact (S1.2 rfl).cs Tq) CA.rp
      exact ⟨Qp, Rp, Gp, Resp, Tp, Ep⟩
  obtain ⟨Qp, Rp, Gp, Resp, Tp, Ep⟩ := HP
  obtain ⟨Sc, Ec⟩ := copyL_tagC CA.cp Ep (fun e hm => (Eq e hm).cs Tp)
  have d3 : g3.drop = false := Rp.drop.trans (Rq.drop.trans CA.dS)
  have CO := CA.copyOK d3 Resp.lu Resq.lu
  have HA := halvesApart_split CA G
  obtain ⟨RG, LD⟩ := resG_copy Rq.toFrameG Rp.toFrameG Pq Pp Resq Resp HA (CA.halfH G) (CA.halfT G) CA.reS d3
    CA.cp CA.hc CO
  have CP : CopyPreAt (Map := Map) (g3.emitted ⟨[], [], Termin.hop np.th⟩) ((g3.bo, np.laz) :: entries np.laz)
      ((g3.bo, nq.laz) :: entries nq.laz) :=
    cc_copyPreAt_re (emitted_re _ _).symm (copyPreG Rq.toFrameG Rp.toFrameG Pq Pp Resq Resp HA)
  obtain ⟨Fr, GU, NR⟩ := frameG_consG CA G Rq.toFrameG Gq Nq Rp.toFrameG
    (Gp g0 (CA.growS.toR.trans Gq) fun a ha _ => hedG a ha) (fun a ha _ => hedG a ha) Resp.lu Resq.lu
    (CopyOKL.runAt CO) CP LD
  have X := consSemPre_of lib CA G Rq.toFrameG Gq Nq Resq Rp.toFrameG Resp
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
        Rp.front hb2 (by omega) (by omega) hq (CA.halfH G).goalReg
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
    {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (h : runLC env sup (Nomm.n10 a v q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (hed tel : Lazy S) (o : Nat) (gS gH g2 g3 : Gen Map) (nh nq np : NextL S),
      intoL ⟨L, th⟩ a g0 = some ((tel, hed, o), gS) ∧
      pastL env.cod ⟨hed, jmp0 o⟩ v region gS = some (nh, gH) ∧
      runPast env sup q v (CGoalL.next tel nh.th) region gH = some (nq, g2) ∧
      runLC env sup q (CGoalL.next nh.laz nq.th) region g2 = some (np, g3) ∧
      copyL np nq.laz g3 = some (nex, g1) := by
  have e : (runLC env sup (Nomm.n10 a v q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (don, rec, o) ← intoL ⟨L, th⟩ a
        let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
        let nexDon ← runLC env sup v (CGoalL.next don nexR.th) region
        let nexDon ← pastL env.cod nexDon q region
        let nexRec ← runLC env sup q (CGoalL.next nexR.laz nexDon.th) region
        copyL nexRec nexDon.laz) := rfl
  rw [e] at h
  obtain ⟨⟨don', rec', o⟩, gS, hs, h⟩ := bind_some h
  simp only at h
  obtain ⟨nexR, gb, hph, h⟩ := bind_some h
  obtain ⟨nq, g2, h3, h⟩ := bind_some h
  obtain ⟨nq', g2', hp2, h⟩ := bind_some h
  obtain ⟨np, g3, h4, hcp⟩ := bind_some h
  exact ⟨rec', don', o, gS, gb, g2', g3, nexR, nq', np, hs, hph,
    by simp only [runPast, bind_apply, h3, Option.bind_some]; exact hp2, h4, hcp⟩

/-- **`[10 [a v] q]`, its parts' runs read off** (B13; the `%10` twin of
`consGAt_of_run`; track B22: at any goal, both through `consGAt_of_way`):
`+into`, then `+past` of the edited noun's half behind the new part `v`.
When `v` is pure (or hinted, and the half asks nothing) the half is kept
(`pk = false`); when `v` is hinted at an entry-free goal the half may be
parked behind a new block (`consGAt_park`, `pk = true`). -/
theorem consGAt_of_ten (env : CallEnv) (sup : Option Nomm) {a : Nat} {v q : Nomm}
    {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hv : v.pure = true ∨ (hinted env.cod v = some true ∧ entries L = [])) (G : PremG (Map := Map) L th g0)
    (h : runLC env sup (Nomm.n10 a v q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (pk : Bool) (hed tel : Lazy S) (gS g2 g3 : Gen Map) (nq np : NextL S),
      ConsGAt pk (ConsWay.edit a) L th (runLC env sup q) (runPast env sup q v) region g0 g1 nex hed tel
        gS g2 g3 nq np ∧
      (v.pure = true → pk = false) ∧ (hinted env.cod v = some true → pk = false → ∀ x, FitsS hed.sure x) := by
  obtain ⟨hed, tel, o, gS, gH, g2, g3, nh, nq, np, hs, hph, h3, h4, hcp⟩ := runLC_ten_apart env sup h
  obtain ⟨rfl, -, -⟩ := intoL_okD hs G.drop (fun e he => by
    obtain ⟨_, hlt, B, th', hb'⟩ := G.goal.lab e he
    exact ⟨hlt, B, _, hb'⟩)
  obtain ⟨pk, hed', gS', CA, h1, h2⟩ :=
    consGAt_of_way (w := ConsWay.edit a) ConsWay.noConfusion env.cod hv G hs hph h3 h4 hcp
  exact ⟨pk, hed', tel, gS', g2, g3, nq, np, CA, h1, h2⟩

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
  replace guq := guq.toR fun _ _ h => h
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
  replace gup := gup.toR fun _ _ h => h
  have hre1 := Rq.re
  have hre2 := Rp.re
  have hbo1 := Rq.bo
  refine ⟨sevenWit Qp Qq, runOKGen_sevenGF M Rq Rp gup nrp H.goal.sregs (fun e he => (H.goal.lab e he).2.1),
    (guq.trans gup).toFrom, ca_not_repoint H.goal H.up (guq.trans gup), ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, ?_⟩,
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

/-! ## `[10 [a v] q]` at every goal (track B22) -/

mutual
/-- **A walk keeps `tags`, `cond` and `drop`** when its step does. -/
theorem walkLoop_keep3 (sp : Sure S → Nat → CM Map (Sure S × Sure S))
    (hS : ∀ s o (g g' : Gen Map) x, sp s o g = some (x, g') → Keep3 g g') :
    ∀ (l : Lazy S) (o : Nat) (g g' : Gen Map) (x : Lazy S × Lazy S), walkLoop sp l o g = some (x, g') → Keep3 g g'
  | mk s f b, o, g, g', x, h => by
    rw [walkLoop] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    have k1 := hS _ _ _ _ _ h1
    by_cases hfb : (f.isEmpty && b.isEmpty) = true
    · simp only [hfb, ↓reduceIte, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact k1
    · have hfb' : (f.isEmpty && b.isEmpty) = false := by simpa using hfb
      simp only [hfb', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, g2, h2, h⟩ := bind_some h
      obtain ⟨_, g3, h3, h⟩ := bind_some h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (k1.trans (walkLoopForks_keep3 sp hS f g1 g2 _ h2)).trans (walkLoopBonds_keep3 sp hS b g2 g3 _ h3)

theorem walkLoopForks_keep3 (sp : Sure S → Nat → CM Map (Sure S × Sure S))
    (hS : ∀ s o (g g' : Gen Map) x, sp s o g = some (x, g') → Keep3 g g') :
    ∀ (fk : List (ForkE S)) (g g' : Gen Map) (x : List (ForkE S) × List (ForkE S)),
      walkLoopForks sp fk g = some (x, g') → Keep3 g g'
  | [], g, g', x, h => by
    simp only [walkLoopForks, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, h => by
    unfold walkLoopForks at h
    obtain ⟨_, g1, h1, h⟩ := bind_some h
    obtain ⟨_, g2, h2, h⟩ := bind_some h
    obtain ⟨_, g3, h3, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ((walkLoop_keep3 sp hS y oy g g1 _ h1).trans (walkLoop_keep3 sp hS n on g1 g2 _ h2)).trans
      (walkLoopForks_keep3 sp hS rest g2 g3 _ h3)

theorem walkLoopBonds_keep3 (sp : Sure S → Nat → CM Map (Sure S × Sure S))
    (hS : ∀ s o (g g' : Gen Map) x, sp s o g = some (x, g') → Keep3 g g') :
    ∀ (bd : List (Nat × Lazy S)) (g g' : Gen Map) (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
      walkLoopBonds sp bd g = some (x, g') → Keep3 g g'
  | [], g, g', x, h => by
    simp only [walkLoopBonds, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | (o, l) :: rest, g, g', x, h => by
    unfold walkLoopBonds at h
    obtain ⟨_, g1, h1, h⟩ := bind_some h
    obtain ⟨_, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact (walkLoop_keep3 sp hS l o g g1 _ h1).trans (walkLoopBonds_keep3 sp hS rest g1 g2 _ h2)
end

/-- **`+into`** keeps `tags`, `cond`, `drop`, and its halves' entries are at
labels of the input's entries (the twin of `splitL_tagC`). -/
theorem intoL_tagC {R : List Nat} {nex : NextL S} {axe : Nat} {g g' : Gen Map} {don rec : Lazy S} {o : Nat}
    (h : intoL nex axe g = some ((don, rec, o), g')) (he : ∀ e ∈ entries nex.laz, TagOK R g e.1) :
    TagCS R g g' ∧ (∀ e ∈ entries don, TagOK R g' e.1) ∧ (∀ e ∈ entries rec, TagOK R g' e.1) := by
  unfold intoL at h
  obtain ⟨o', g1, h1, h⟩ := bind_some h
  obtain ⟨⟨d', r'⟩, g2, h2, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  have s1 : TagCS R g g1 := TagCS.of_k (KT.emit' _) (KC.emit' _) (UpM.emit' _) h1
  have k := walkLoop_keep3 (intoSure axe) (fun s o g g' x h => ⟨(kt_intoSure _ _ _).keep _ _ _ h,
    (kc_intoSure _ _ _).keep _ _ _ h, ((up_intoSure _ _ _).up _ _ _ h).drop⟩) nex.laz o' g1 g2 _
    (by rw [← intoLoopL_walk]; exact h2)
  have s2 : TagCS R g1 g2 := TagCS.of_eqs k.1 k.2.1 k.2.2
  obtain ⟨Hd, Hr⟩ := Raw.intoLoopL_lab (Q := fun x => TagOK R g1 x) axe nex.laz o' g1 g2 _ h2
    (fun e hm => (he e hm).cs s1)
  exact ⟨s1.trans s2, fun e hm => (Hd e hm).cs s2, fun e hm => (Hr e hm).cs s2⟩

/-- **The tag clause of `[10 [a v] q]`** from its parts' (the `%10` twin of
`tagCA_callTreeA`'s cons): `+into`, `+past`, `v`, `+past`, `q`, `+copy`. -/
theorem tagCA_ten (env : CallEnv) {a : Nat} {v q : Nomm} (Tv : TagCA (S := S) (Map := Map) env v)
    (Tq : TagCA (S := S) (Map := Map) env q) : TagCA (S := S) (Map := Map) env (Nomm.n10 a v q) := by
  intro sup L th region g0 g1 nex d0 he hr
  obtain ⟨hed, tel, o, gS, gH, g2, g3, nh, nq, np, hs, hph, h3, h4, hcp⟩ := runLC_ten_apart env sup hr
  obtain ⟨S1, Ht, Hh⟩ := intoL_tagC hs he
  have d2 : gS.drop = false := S1.drop.trans d0
  obtain ⟨S2, Eh⟩ := pastL_tagC d2 hph Hh
  unfold runPast at h3
  obtain ⟨nq0, g2a, h3a, hp2⟩ := bind_some h3
  have d3 : gH.drop = false := S2.drop.trans d2
  obtain ⟨S3, Eq⟩ := Tv d3 (fun e hm => (Ht e hm).cs S2) h3a
  have d4 : g2a.drop = false := S3.drop.trans d3
  obtain ⟨S4, Eq'⟩ := pastL_tagC d4 hp2 Eq
  have d5 : g2.drop = false := S4.drop.trans d4
  obtain ⟨S5, Ep⟩ := Tq d5 (fun e hm => ((Eh e hm).cs S3).cs S4) h4
  obtain ⟨S6, Ec⟩ := copyL_tagC hcp Ep (fun e hm => (Eq' e hm).cs S5)
  exact ⟨S1.trans (S2.trans (S3.trans (S4.trans (S5.trans S6)))), Ec⟩

/-- **`[10 [a v] q]` is in `NextGCS`** when both parts are, at every goal
(track B22; the `%10` twin of `closedS_cons_of`): `consGAt_of_ten` at any
goal, then `nextGCS_consGAt` at `+into`. -/
theorem closedS_ten_of (lib : Lib) (N : Needs) (env : CallEnv) (HX : ConsSemPreOf S Map lib)
    (HF : FrontsSGConsOf S Map) {P : Noun → Prop} {f fv fq : Noun} {a : Nat} {v q : Nomm}
    (hvp : v.pure = true) (hqp : q.pure = true) (M : MinkCC lib P (editK a) f fq fv)
    (Mv : MinkEq lib P fv v) (Mq : MinkEq lib P fq q)
    (Hv : NextGCS (S := S) (Map := Map) lib N env P fv v)
    (Hq : NextGCS (S := S) (Map := Map) lib N env P fq q) :
    NextGCS (S := S) (Map := Map) lib N env P f (Nomm.n10 a v q) := by
  intro sup region g0 g1 L th nex G h
  obtain ⟨pk, hed, tel, gS, g2, g3, nq, np, CA, hpk, -⟩ := consGAt_of_ten env sup (Or.inl hvp) G h
  obtain rfl := hpk hvp
  rw [runPast_pure env sup hqp] at CA
  exact nextGCS_consGAt lib N env HX HF (spl := ConsWay.edit a) M Mq Mv Hq Hv CA G

#check @walkLoop_keep3
#check @intoL_tagC
#check @tagCA_ten
#check @closedS_ten_of
#check @consGAt_of_ten

end Comp
end SkaModel
end Formalization
