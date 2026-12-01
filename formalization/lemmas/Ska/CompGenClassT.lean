import lemmas.Ska.CompGenClassS
import lemmas.Ska.CompGenClassL

/-!
# The cons and `[7 p q]` at entry-free goals (`NextGC0`), no premise

README Gaps 12.39, item 12 (g).  The texts of `closedS_cons_of` and
`closedS_n7` with the fronts vacuous: the halves of a cons at an entry-free
goal have no entry (`ConsGAt.labH`, `labT`), so the parts' `FrontsSG` and
no-re-pointing hold vacuously; `q` of `[7 p q]` runs at the goal itself, `p`
at `q`'s result in `NextGCS`.  `+mink` on a `Frag0` formula is its nomm's
pure value (`frag0_minkEq`, through `Annot.n6`).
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

/-- **`Frag0` is annotated** at every subject predicate, for any code. -/
theorem Frag0.annot {lib : Lib} {code : Bell → Option Nomm} {f : Noun} {nm : Nomm} (h : Frag0 f nm) :
    ∀ P, Annot lib code P f nm := by
  induction h with
  | leaf _ _ _ ha => exact fun P => ha lib code P
  | cons hp _ ihp ihq =>
    intro P
    obtain ⟨a1, a2, rfl⟩ := hp.cell
    exact Annot.cons (ihp P) (ihq P)
  | @n7 fb fc p q _ _ _ ihp ihq => exact fun P => Annot.n7 (ihp P) (ihq (Img lib P fb))
  | n6 _ _ _ ihc iha ihb => exact fun P => Annot.n6 (ihc P) (iha P) (ihb P)
  | n4 _ ih => exact fun P => Annot.n4 (ih P)
  | n3 _ ih => exact fun P => Annot.n3 (ih P)
  | n5 _ _ ihp ihq => exact fun P => Annot.n5 (ihp P) (ihq P)

/-- **`[10 [a v] q]` of two nomms of the class without `%6`** (`a ≠ 0`, as
the annotation asks): a leaf. -/
theorem Frag0.n10 {a : Nat} {fv fq : Noun} {v q : Nomm} (ha : a ≠ 0) (hv : Frag0 fv v) (hq : Frag0 fq q)
    (h6v : noSix v = true) (h6q : noSix q = true) :
    Frag0 (Nock.n3 (A 10) (Nock.n2 (A a) fv) fq) (Nomm.n10 a v q) :=
  Frag0.leaf (by simp [Nomm.pure, hv.pure, hq.pure]) (by simp [noSix, h6v, h6q]) ⟨_, _, rfl⟩
    fun _ _ P => Annot.n10 ha (hv.annot P) (hq.annot P)

/-- **`+mink` on a `Frag0` formula is its nomm's pure value.** -/
theorem frag0_minkEq {f : Noun} {nm : Nomm} (h : Frag0 f nm) (lib : Lib) (P : Noun → Prop) :
    MinkEq lib P f nm := fun s hs gul tm r =>
  mink_pure (codeOK_none lib) h.pure (h.annot P) hs gul tm r

/-- **A cons taken apart at an entry-free goal, its parts in `NextGC0`**:
the halves split (`true`: the cons) or given (`false`: the pair of `[5 p
q]`), the parts' `NextGC0` at the halves, the copy (`resG_copy`,
`frameG_consG`, `consSemPre_of`, `semCoreG_consG`). -/
theorem runOKGen_consG0 (lib : Lib) (N : Needs) (env : CallEnv) {spl : Bool} {fp fq : Noun} {p q : Nomm}
    (hp : Frag0 fp p) (hq : Frag0 fq q)
    (Hp : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fq q)
    (P : Noun → Prop) {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {L : Lazy S} {th : Jmp}
    {nex : NextL S} {hed tel : Lazy S} {gS g2 g3 : Gen Map} {nq np : NextL S}
    (CA : ConsGAt spl L th p q env sup region g0 g1 nex hed tel gS g2 g3 nq np) (G : PremG (Map := Map) L th g0)
    (hL : entries L = []) :
    ∃ Q : Wit, RunOKGen lib N P (C fp fq) L th Q false g0 g1 nex ∧ GrowU g0 g1 ∧
      ResG (Map := Map) L g0 g1 nex.laz ∧ TagCS region g0 g1 ∧ ∀ e ∈ entries nex.laz, TagOK region g1 e.1 := by
  have eT : entries tel = [] := by
    cases e : entries tel with
    | nil => rfl
    | cons x xs =>
      have := CA.labT x (by rw [e]; exact List.mem_cons_self ..)
      rw [hL] at this; cases this
  have eH : entries hed = [] := by
    cases e : entries hed with
    | nil => rfl
    | cons x xs =>
      have := CA.labH x (by rw [e]; exact List.mem_cons_self ..)
      rw [hL] at this; cases this
  have S1 : TagCS region g0 gS := by
    cases spl with
    | true => exact (splitL_tagC (R := region) CA.split.hs (fun e he => absurd he (by simp [hL]))).1
    | false => obtain ⟨rfl, -⟩ := CA.given; exact TagCS.refl _ _
  have Pq := premG_tel CA G
  obtain ⟨Qq, Rq, Gq, Resq, Tq, Eq⟩ := Hq P Pq eT CA.rq
  have Nq : ∀ a ∈ (entries tel).map Prod.fst, ¬ RepointG gS g2 a := by rw [eT]; simp
  have Pp := premG_hed CA G Rq.toFrameG Gq
  obtain ⟨Qp, Rp, Gp, Resp, Tp, Ep⟩ := Hp P Pp eH CA.rp
  obtain ⟨Sc, Ec⟩ := copyL_tagC CA.cp Ep (fun e hm => (Eq e hm).cs Tp)
  have Np : ∀ a ∈ (entries hed).map Prod.fst, ¬ RepointG g2 g3 a := by rw [eH]; simp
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
  obtain ⟨sem, semB, nec⟩ := semCoreG_consG hp.cell (frag0_minkEq hp lib P)
    (frag0_minkEq hq lib P) Rq Rp X
  refine ⟨consWit Qp Qq, { toFrameG := Fr, nec := nec, front := ?_, sem := sem, semB := semB }, GU, RG,
    S1.trans (Tq.trans (Tp.trans Sc)), Ec⟩
  intro a ha
  rw [hL] at ha; simp at ha

/-- **The cons at entry-free goals, no premise.** -/
theorem closed0_cons (lib : Lib) (N : Needs) (env : CallEnv) : Closed0Cons S Map lib N env := by
  intro fp fq p q hp hq Hp Hq P sup region g0 g1 L th nex G hL h
  obtain ⟨hed, tel, gS, g2, g3, nq, np, CA⟩ :=
    consGAt_of_run env sup hp.pure hq.pure G h
  exact runOKGen_consG0 lib N env hp hq Hp Hq P CA G hL

/-- **A pair with given halves at its sure goal, no premise** (`GivenHalves`:
the pair of `[5 p q]` at `[this a this a+1]`, and the cons under `%pick` at
the goal that asks nothing): the cons with given halves (`consGAt_given`,
`runOKGen_consG0`): `q` under `%next tu th`, `+past` (nothing, `p` is
pure), `p` under `%next hu nq.th`, `+copy`. -/
theorem pairG0 (lib : Lib) (N : Needs) (env : CallEnv) {fp fq : Noun} {p q : Nomm}
    (hp : Frag0 fp p) (hq : Frag0 fq q)
    (Hp : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fp p) (Hq : ∀ P, NextGC0 (S := S) (Map := Map) lib N env P fq q)
    (P : Noun → Prop) {sup : Option Nomm} {region : List Nat} {g0 g2 g5 g6 g1 : Gen Map} {u hu tu : Sure S}
    (gh : GivenHalves u hu tu) {th : Jmp}
    {nexF nexF' nexS nex : NextL S} (G : PremG (Map := Map) (ofSure u) th g0)
    (k4 : runLC env sup q (CGoalL.next (ofSure tu) th) region g0 = some (nexF, g2))
    (k5 : pastL env.cod nexF p region g2 = some (nexF', g5))
    (k6 : runLC env sup p (CGoalL.next (ofSure hu) nexF'.th) region g5 = some (nexS, g6))
    (k7 : copyL nexS nexF'.laz g6 = some (nex, g1)) :
    ∃ Q : Wit, RunOKGen lib N P (C fp fq) (ofSure u) th Q false g0 g1 nex ∧ GrowU g0 g1 ∧
      ResG (Map := Map) (ofSure u) g0 g1 nex.laz ∧ TagCS region g0 g1 ∧
      ∀ e ∈ entries nex.laz, TagOK region g1 e.1 := by
  rw [pastL_pure _ _ hp.pure, pure_apply] at k5
  simp only [Option.some.injEq, Prod.mk.injEq] at k5
  obtain ⟨rfl, rfl⟩ := k5
  exact runOKGen_consG0 lib N env hp hq Hp Hq P (consGAt_given gh G.drop k4 k6 k7) G (entries_ofSure _)

/-- **`[7 p q]` at entry-free goals**: `q` in `NextGC0`, `p` in `NextG7`
at `q`'s result. -/
theorem closed0_n7 (lib : Lib) (N : Needs) (env : CallEnv) : Closed0N7 S Map lib N env := by
  intro fb fc p q E Hp hE Hq P sup region g0 g2 L th nex H hL h
  rw [runLC_n7] at h
  obtain ⟨nx, g1, h1, h2⟩ := bind_some h
  obtain ⟨Qq, Rq, guq, Resq, Tq, Eq⟩ := Hq (Img lib P fb) H hL h1
  simp only [NextL.goal] at h2
  have e1 : E nx.laz := hE (goal := CGoal.next L.sure th) (by
    have e := eq_ofSure_of_entries hL
    simp only [CGoal.toL]; rw [← e]; exact h1)
  have hta : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · have e' : nx.th = th := e
      rw [e']; exact H.ta
  have Hp' : PremG (Map := Map) nx.laz nx.th g1 :=
    { goal := Rq.toFrameG.goalOut H.goal, nc := Rq.ncond, ec := Rq.econd, lu := Resq.lu, cl := Resq.cl,
      ecl := Resq.ecl, sa := Resq.sa, ta := hta, bo := Nat.le_trans H.bo Rq.bo, drop := Rq.drop.trans H.drop,
      up := guq.up H.up, clr := H.clr.growU guq, cb := Rq.cfr.below H.cb }
  obtain ⟨Qp, Rp, gup, nrp, Resp, Tp⟩ := Hp P Hp' e1 Eq h2
  have hre1 := Rq.re
  have hre2 := Rp.re
  have hbo1 := Rq.bo
  refine ⟨sevenWit Qp Qq, runOKGen_sevenGF Rq Rp gup nrp H.goal.sregs (fun e he => (H.goal.lab e he).2.1),
    guq.trans gup, ⟨Resp.lu, Resp.cl, Resp.ecl, Resp.sa, ?_⟩, Tq.trans Tp.1, Tp.2⟩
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

end Comp
end SkaModel
end Formalization
