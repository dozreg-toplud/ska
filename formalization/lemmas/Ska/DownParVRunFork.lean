import lemmas.Ska.DownParVRun
import lemmas.Ska.CollapseArms

/-!
# The `+fork` field of `DI`: its `DPV` part (track C9)

`kuStepsGS_of`'s `hfork` at `DI`: from `DI` at `(nex.goal, R, γ) :: Gs`, after `+fork`, `DPV` at the two
kids with no rider on top of the tree-less goal `%next bunt nex.th` that carries the riders `R`.  This is
C8's `downParV_forkStack` read on the stack elements: the riders and the stack below go into its `Vs`.
The other components of `DI` after `+fork` (`RG`, `AB`, `ArgLt`, the kids' registers below `re` and their
labels below `bo`, `JFit` of the kids' jumps) are not written here (see the report of track C9).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The riders of a `%next` goal are read at its target whatever its tree. -/
theorem elEs_next_riders {Γ : Type} {a b : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ γ' : Γ} {z r : Nat}
    (hw : TW (elEs ((CGoalL.next b th, R, γ') : GEl S Γ)) z r) :
    TW (gTree (CGoalL.next b th)) z r ∨ TW (elEs ((CGoalL.next a th, R, γ) : GEl S Γ)) z r := by
  refine (TW.split (fun x hx => ?_) hw).imp id fun h => h
  simp only [elEs, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · refine Or.inr (List.mem_append_right _ ?_)
    have e : riderEs (CGoalL.next a th) = riderEs (CGoalL.next b th) := rfl
    show x ∈ R.flatMap (riderEs (CGoalL.next a th))
    rw [e]; exact hx

/-- **The `DPV` part of the `+fork` field at `DI`** (`downParV_forkStack` on the stack elements). -/
theorem di_fork_dpv {Γ : Type} (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    {s : GenSf Map} {x : NextL S × NextL S} {s' : GenSf Map} (hL : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s) :
    DownParV s'.g.blocks (fun z => softV s'.soft z ++
      elsV ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) z) := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  let Vs : Nat → List Nat := fun z => softV s.soft z ++ elsV ((CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) z
  have hin : ∀ z r, r ∈ Vs z ∨ r ∈ stackV [CGoalL.next nex.laz nex.th] z →
      r ∈ softV s.soft z ∨ r ∈ elsV ((nex.goal, R, γ) :: Gs) z := by
    intro z r hr
    rcases hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl hr
      · obtain ⟨e1, he1, hw⟩ := mem_elsV.mp hr
        rcases List.mem_cons.mp he1 with rfl | he1
        · rcases elEs_next_riders (a := nex.laz) (γ := γ) hw with hw | hw
          · exact absurd hw tw_bunt_nil
          · exact Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw⟩)
        · exact Or.inr (mem_elsV.mpr ⟨e1, List.mem_cons_of_mem _ he1, hw⟩)
    · obtain ⟨G, hG, hw⟩ := mem_stackV.mp hr
      rw [List.mem_singleton] at hG; subst hG
      exact Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., TW.mono (fun y hy => List.mem_append_left _ hy) hw⟩)
  have hVR : ∀ z q, q ∈ Vs z ∨ q ∈ stackV [CGoalL.next nex.laz nex.th] z → q < s.g.re :=
    fun z q hq => D.vlt z q (hin z q hq)
  have hVB : ∀ z, s.g.bo ≤ z → Vs z = [] ∧ stackV [CGoalL.next nex.laz nex.th] z = [] := fun z hz =>
    ⟨List.eq_nil_iff_forall_not_mem.mpr fun q hq => (hin z q (Or.inl hq)).elim (D.vbo z q hz).1 (D.vbo z q hz).2,
     List.eq_nil_iff_forall_not_mem.mpr fun q hq => (hin z q (Or.inr hq)).elim (D.vbo z q hz).1 (D.vbo z q hz).2⟩
  have hd : DownParV s.g.blocks (fun z => Vs z ++ stackV [CGoalL.next nex.laz nex.th] z) :=
    D.dpv.mono fun z r hr => List.mem_append.mpr (hin z r (List.mem_append.mp hr))
  have hE : ∀ y, y ∈ Labs (entries nex.laz) → y < s.g.bo := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hL.2 p hp
  refine (downParV_forkStack (Vs := Vs) (Gs := []) nex rc D.rg (ab_iff.mp D.ab).2 D.arg hd hVR hVB
    (D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl) hE e').mono fun z r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_left _ hr)
  · obtain ⟨e1, he1, hw⟩ := mem_elsV.mp hr
    simp only [List.mem_cons] at he1
    rcases he1 with rfl | rfl | he1
    · refine List.mem_append_right _ (mem_stackV.mpr ⟨_, List.mem_cons_self .., ?_⟩)
      exact TW.mono (fun y hy => by simp only [elEs, List.flatMap_nil, List.append_nil] at hy; exact hy) hw
    · refine List.mem_append_right _ (mem_stackV.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩)
      exact TW.mono (fun y hy => by simp only [elEs, List.flatMap_nil, List.append_nil] at hy; exact hy) hw
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_elsV.mpr ⟨e1, List.mem_cons.mpr he1, hw⟩))

/-- The virtual parameters of the stack after `+fork`: the old stack's, or the two result trees'. -/
theorem elsV_fork {Γ : Type} {nex : NextL S} {x : NextL S × NextL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {z q : Nat} (hq : q ∈ elsV ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) z) :
    q ∈ elsV ((nex.goal, R, γ) :: Gs) z ∨ TW (treeEs x.1.laz x.1.th.there ++ treeEs x.2.laz x.2.th.there) z q := by
  obtain ⟨e1, he1, hw⟩ := mem_elsV.mp hq
  simp only [List.mem_cons] at he1
  rcases he1 with rfl | rfl | rfl | he1
  · exact Or.inr (TW.mono (fun y hy => List.mem_append_left _ (by
      simpa [elEs, NextL.goal, gTree] using hy)) hw)
  · exact Or.inr (TW.mono (fun y hy => List.mem_append_right _ (by
      simpa [elEs, NextL.goal, gTree] using hy)) hw)
  · rcases elEs_next_riders (a := nex.laz) (γ := γ) hw with hw | hw
    · exact absurd hw tw_bunt_nil
    · exact Or.inl (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw⟩)
  · exact Or.inl (mem_elsV.mpr ⟨e1, List.mem_cons_of_mem _ he1, hw⟩)

/-- **The `+fork` field at `DI`** (`kuStepsGS_of`'s `hfork`): `DPV` by `di_fork_dpv`; `RG` and the kids'
labels by `rg_forkL`; `AB` by `trip_ab_forkL`; `ArgLt` after the step and the kids' registers below the
new `re` by `fs_forkL` (a jump passes a register from the old `re` on only if it is a kid's, `FS.kj`,
which is below the new `re`, `KW.rng`); the kids' jumps fit (`FJ.b0`, `FJ.b1`: their blocks take no
parameter), the old ones by the frame (`JFit.fr`). -/
theorem di_fork {Γ : Type} (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s)
    (gx : GXl s.g.re (sarR nex.laz)) :
    DI ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) s' := by
  have dpv := di_fork_dpv nex rc R γ Gs hL e D
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  have hE : ∀ y, y ∈ Labs (entries nex.laz) → y < s.g.bo := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hL.2 p hp
  obtain ⟨hrg, hfr, h1, h2, -, ⟨gm, gmbo, -, barg, J⟩, -, hlab⟩ := rg_forkL nex rc D.rg hj hE e'
  have top : ∀ z q, TW (treeEs nex.laz nex.th.there) z q →
      q ∈ softV s.soft z ++ elsV ((nex.goal, R, γ) :: Gs) z := fun z q hw =>
    List.mem_append_right _ (mem_elsV.mpr ⟨_, List.mem_cons_self .., TW.mono (fun y hy => List.mem_append_left _ hy) hw⟩)
  obtain ⟨F, K, RP⟩ := fs_forkL (W := fun _ _ => False) (R := s.g.re) (B := s.g.bo)
    (fun z q hq => D.vlt z q (List.mem_append.mp hq))
    (fun z hz => List.eq_nil_iff_forall_not_mem.mpr fun q hq =>
      (List.mem_append.mp hq).elim (D.vbo z q hz).1 (D.vbo z q hz).2) D.rg.rk.1 nex rc D.rg
    ⟨D.dpv, (ab_iff.mp D.ab).2, Nat.le_refl _, fun y b j r hb hj hr hR => absurd (D.arg y b j r hb hj hr) (by omega)⟩
    (fun _ _ f => f.elim) (Nat.le_refl _) hj hE
    (fun q hq => D.vlt _ q (List.mem_append.mp (top _ q ⟨_, List.mem_cons_self .., rfl, hq⟩)))
    (fun e he q hq => top e.1 q ⟨e, List.mem_cons_of_mem _ he, rfl, hq⟩) e'
  have hbo : s.g.bo + 1 < g'.bo := by have := J.lo; have := J.hi; omega
  have hkl : ∀ z q, TW (treeEs x.1.laz x.1.th.there ++ treeEs x.2.laz x.2.th.there) z q → z < g'.bo := by
    rintro z q ⟨y, hy, rfl, -⟩
    simp only [treeEs, List.mem_append, List.mem_cons] at hy
    rcases hy with (rfl | hy) | (rfl | hy)
    · rw [h1]; show s.g.bo < g'.bo; omega
    · exact (hlab _ (Or.inl (List.mem_map_of_mem hy))).2
    · rw [h2]; show s.g.bo + 1 < g'.bo; omega
    · exact (hlab _ (Or.inr (List.mem_map_of_mem hy))).2
  have hfit0 : ∀ o, 1 ≤ o → o < g'.bo → (∃ args, EndAt g'.blocks o [] (Termin.hop ⟨args, barg⟩)) →
      JFit g' (jmp0 o) := by
    rintro o h1o hob ⟨args, b, hb, hp, -⟩
    exact ⟨h1o, hob, fun b' hb' => by
      change HoonMap.get g'.blocks o = some b' at hb'
      rw [hb] at hb'; cases hb'; simp [jmp0, hp], fun _ => rfl⟩
  have hB1 := D.rg.rk.1
  exact {
    dpv := dpv
    rg := hrg
    ab := ((trip_ab_forkL nex rc).run s.g x g' D.ab ⟨gx, hL⟩ e').1
    arg := fun y b j r hb hj hr => by
      by_cases hlt : r < s.g.re
      · exact Nat.lt_of_lt_of_le hlt F.re
      · exact (F.kj y b j r hb hj hr (Nat.not_lt.mp hlt)).elim False.elim fun hw => (K.rng y r hw).2
    vlt := fun z q hq => by
      rcases hq with hq | hq
      · exact Nat.lt_of_lt_of_le (D.vlt z q (Or.inl hq)) F.re
      · rcases elsV_fork hq with hq | hw
        · exact Nat.lt_of_lt_of_le (D.vlt z q (Or.inr hq)) F.re
        · exact (K.rng z q hw).2
    vbo := fun z q hz => by
      have hz0 : s.g.bo ≤ z := Nat.le_trans hfr.bo hz
      refine ⟨(D.vbo z q hz0).1, fun hq => ?_⟩
      rcases elsV_fork hq with hq | hw
      · exact (D.vbo z q hz0).2 hq
      · have := hkl z q hw; have hz' : g'.bo ≤ z := hz; omega
    fit := fun e he laz th hg => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · simp only [NextL.goal] at hg; injection hg with hg1 hg2; subst hg2
        rw [h1]; exact hfit0 _ hB1 (by omega) J.b0
      · simp only [NextL.goal] at hg; injection hg with hg1 hg2; subst hg2
        rw [h2]; exact hfit0 _ (by omega) hbo J.b1
      · injection hg with hg1 hg2; subst hg2; exact hj.fr hfr
      · exact (D.fit e (List.mem_cons_of_mem _ he) laz th hg).fr hfr
    key := D.key.pres RP
    el := fun e he => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · exact elOK_next _ _ _ _ _
      · exact elOK_next _ _ _ _ _
      · exact elOK_next _ _ _ _ _
      · exact (D.el e (List.mem_cons_of_mem _ he)).fit fun _ h => h.fr hfr }

/-- The virtual parameters of the stack after `+fork-sure` (track C9f): the old stack's, or the two kids'
sure needs at their labels. -/
theorem elsV_forkSure {Γ : Type} {laz : Lazy S} {th : Jmp} {o0 o1 : Nat} {p : Sure S × Sure S} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {z q : Nat}
    (hq : q ∈ elsV ((CGoalL.next (ofSure p.1) (jmp0 o0), [], γ) :: (CGoalL.next (ofSure p.2) (jmp0 o1), [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z) :
    q ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) z ∨ TW [(o0, ofSure p.1), (o1, ofSure p.2)] z q := by
  obtain ⟨e1, he1, hw⟩ := mem_elsV.mp hq
  simp only [List.mem_cons] at he1
  rcases he1 with rfl | rfl | rfl | he1
  · exact Or.inr (TW.mono (fun y hy => by
      simp only [elEs, gTree, treeEs, entries_ofSure, List.flatMap_nil, List.append_nil, List.mem_singleton] at hy
      subst hy; exact List.mem_cons_self ..) hw)
  · exact Or.inr (TW.mono (fun y hy => by
      simp only [elEs, gTree, treeEs, entries_ofSure, List.flatMap_nil, List.append_nil, List.mem_singleton] at hy
      subst hy; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) hw)
  · rcases elEs_next_riders (a := laz) (γ := γ) hw with hw | hw
    · exact absurd hw tw_bunt_nil
    · exact Or.inl (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw⟩)
  · exact Or.inl (mem_elsV.mpr ⟨e1, List.mem_cons_of_mem _ he1, hw⟩)

/-- **The `+fork-sure` field at `DI`** (track C9f, `kuStepsGS_of`'s `hforkSure`, over the two `oo` and
`+fork-sure` as one step, `forkSureO`): before the two `oo`, `DI` gives `FPre` (the two labels `bo` and
`bo + 1` fresh, `RG.none`, nothing jumps into them, `jin_fresh`; the goal's target fits, `jmp0` since the
goal's jump passes nothing); then `RG` by `rg_forkSure`, `DPV` by `downParV_forkSureW` (the new stack's
virtual parameters are old or the kids' needs, `elsV_forkSure`), `ArgLt` and the kids' registers below the
new `re` by `fs_forkSure`, `AB` by `bt_forkSure` (the sure need distinct and below `re`), the kids' jumps
fit (`FJ.b0`, `FJ.b1`), the key clause by `rpres_of` (`+fork-sure` changes only the fresh labels and the
join). -/
theorem di_forkSure {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hth : NoA th)
    (s : GenSf Map) (x : (Nat × Nat) × (Sure S × Sure S)) (s' : GenSf Map)
    (e : forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s')) (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (gx : GXl s.g.re (flattenNeed laz.sure.ned)) :
    DI ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s' := by
  unfold forkSureO at e
  obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨p, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  have re1 : g1.re = s.g.re := by simp only [oo, Option.some.injEq, Prod.mk.injEq] at e1'; rw [← e1'.2]
  have re2 : g2.re = s.g.re := by simp only [oo, Option.some.injEq, Prod.mk.injEq] at e2'; rw [← e2'.2, re1]
  have h := D.rg
  obtain ⟨R1, F1, rfl, bo1, bl1, -⟩ := rg_oo (T := fun _ => True) h e1'
  obtain ⟨R2, F2, rfl, bo2, bl2, -⟩ := rg_oo (T := fun _ => True) R1 e2'
  rw [bo1] at e3' ⊢
  have jth : JFit s.g th := D.fit _ (List.mem_cons_self ..) laz th rfl
  have j0 : JFit s.g (jmp0 th.there) := by
    obtain ⟨a, b, c, d⟩ := jth
    exact ⟨a, b, fun b' hb' => by have := c b' hb'; rw [hth] at this; exact this, fun _ => rfl⟩
  have tl := jth.2.1
  have b1 := h.rk.1
  have bl21 : g2.blocks = s.g.blocks := by rw [bl2, bl1]
  have P : FPre th.there s.g.bo (s.g.bo + 1) g2 :=
    { l0 := b1, b0 := by omega, n0 := by rw [bl21]; exact h.none (Nat.le_refl _),
      i0 := by rw [bl21]; exact jin_fresh h (Nat.le_refl _) _,
      l1 := by omega, b1 := by omega, n1 := by rw [bl21]; exact h.none (Nat.le_succ _),
      i1 := by rw [bl21]; exact jin_fresh h (Nat.le_succ _) _,
      ne := by omega, jo := (j0.fr F1).fr F2, ne0 := by omega, ne1 := by omega }
  obtain ⟨R3, F3, J3, bo3, -, eq3⟩ := rg_forkSure R2 P e3'
  have hVR : ∀ z q, q ∈ softV s.soft z ++ elsV ((CGoalL.next laz th, R, γ) :: Gs) z → q < g2.re :=
    fun z q hq => by rw [re2]; exact D.vlt z q (List.mem_append.mp hq)
  have hroot : ∀ q ∈ flattenNeed laz.sure.ned, q < g2.re := fun q hq => by rw [re2]; exact gx.2 q hq
  have PL2 : ParLt g2 := fun k b hb q hq => by rw [re2]; rw [bl21] at hb; exact (ab_iff.mp D.ab).2 k b hb q hq
  have AL2 : ArgLt g2.blocks g2.re := fun y b j r hb hj hr => by rw [re2]; rw [bl21] at hb; exact D.arg y b j r hb hj hr
  have dpv2 : DownParV g2.blocks (fun z => softV s.soft z ++ elsV ((CGoalL.next laz th, R, γ) :: Gs) z) := by
    rw [bl21]; exact D.dpv
  obtain ⟨F, K⟩ := fs_forkSure (W := fun _ _ => False) (B := s.g.bo) hVR R2
    ⟨dpv2, PL2, Nat.le_refl _, fun y b j r hb hj hr hR => absurd (AL2 y b j r hb hj hr) (by omega)⟩ P
    (Nat.le_refl _) (Nat.le_succ _) hroot e3'
  have reF : s.g.re ≤ g3.re := by rw [← re2]; exact F.re
  have hkz : ∀ z q, TW [(s.g.bo, ofSure p.1), (s.g.bo + 1, ofSure p.2)] z q → z = s.g.bo ∨ z = s.g.bo + 1 := by
    rintro z q ⟨y, hy, rfl, -⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfit0 : ∀ o, 1 ≤ o → o < g3.bo → (∃ args, EndAt g3.blocks o [] (Termin.hop ⟨args, g2.bo⟩)) →
      JFit g3 (jmp0 o) := by
    rintro o h1o hob ⟨args, b, hb, hp, -⟩
    exact ⟨h1o, hob, fun b' hb' => by
      change HoonMap.get g3.blocks o = some b' at hb'
      rw [hb] at hb'; cases hb'; simp [jmp0, hp], fun _ => rfl⟩
  have A2 : AllB (PBR g2.re) g2 := fun k b hb => by rw [re2]; rw [bl21] at hb; exact D.ab k b hb
  exact {
    dpv := downParV_forkSureW R2 dpv2 PL2 AL2 hVR P hroot e3' fun z r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl (List.mem_append_left _ hr)
      · exact (elsV_forkSure hr).imp_left (List.mem_append_right _)
    rg := R3
    ab := ab_of_le ((bt_forkSure (pbr_nil g2.re) (fun _ => ⟨gx.1, hroot⟩)).run g2 p g3 A2 trivial e3').1 F.re
    arg := fun y b j r hb hj hr => by
      by_cases hlt : r < g2.re
      · exact Nat.lt_of_lt_of_le hlt F.re
      · exact (F.kj y b j r hb hj hr (Nat.not_lt.mp hlt)).elim False.elim fun hw => (K.rng y r hw).2
    vlt := fun z q hq => by
      rcases hq with hq | hq
      · exact Nat.lt_of_lt_of_le (D.vlt z q (Or.inl hq)) reF
      · rcases elsV_forkSure hq with hq | hw
        · exact Nat.lt_of_lt_of_le (D.vlt z q (Or.inr hq)) reF
        · exact (K.rng z q hw).2
    vbo := fun z q hz => by
      have hz' : g3.bo ≤ z := hz
      have hz0 : s.g.bo ≤ z := by omega
      refine ⟨(D.vbo z q hz0).1, fun hq => ?_⟩
      rcases elsV_forkSure hq with hq | hw
      · exact (D.vbo z q hz0).2 hq
      · rcases hkz z q hw with rfl | rfl <;> omega
    fit := fun e he laz' th' hg => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · injection hg with hg1 hg2; subst hg2; exact hfit0 _ b1 (by omega) J3.b0
      · injection hg with hg1 hg2; subst hg2; exact hfit0 _ (by omega) (by omega) J3.b1
      · injection hg with hg1 hg2; subst hg2; exact ((jth.fr F1).fr F2).fr F3
      · exact (((D.fit e (List.mem_cons_of_mem _ he) laz' th' hg).fr F1).fr F2).fr F3
    key := D.key.pres (rpres_of fun y b hb => by
      have hy := h.lab y b hb
      refine ⟨b, ?_, rfl⟩
      rw [eq3 y (by omega) (by omega) (by omega), bl21]; exact hb)
    el := fun e he => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · exact elOK_next _ _ _ _ _
      · exact elOK_next _ _ _ _ _
      · exact elOK_next _ _ _ _ _
      · exact (D.el e (List.mem_cons_of_mem _ he)).fit fun _ h => ((h.fr F1).fr F2).fr F3 }

#check @elsV_forkSure
#check @di_forkSure
#print axioms di_forkSure
#check @elsV_fork
#check @di_fork
#print axioms di_fork
#check @elEs_next_riders
#check @di_fork_dpv
#print axioms di_fork_dpv

end Raw
end SkaModel
end Formalization
