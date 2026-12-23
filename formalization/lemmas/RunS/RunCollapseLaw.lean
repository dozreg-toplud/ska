import lemmas.RunS.RunCollapse
import lemmas.RunS.RunFrontVColl
import lemmas.RunS.RunNamesCollapse
import lemmas.RunS.RunSplit
import lemmas.RunS.RunEpiPath

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (COLLAPSE) for every need: the law of `+collapse-lazy-atom` (track RN1, 2026-12-17, Fable 5.2)

`+collapse-lazy-atom` (Hoon line 6012) for a goal `[%next laz th]` whose need is not none-equivalent hands back a
register `r` and a block `o`.  SPEC-CASES 8.1, 8.13, 8.14.  `RunCollapse.lean` has the gates, the walk, the law of
the walk and the law of the call for the heads `[%this r]` and `%none` with no look into the noun.  Here:

1. `laxRegs`, `sureRequireLook_dst`: an op of `+sure-require-look` defines a register of a `%lax` part of the need
   it looks into, and that register is not in the need returned.
2. `HeadOK`: what the head of the arm (Hoon lines 6018 to 6046) leaves: ops in front of the target, and maybe one
   new block `bom`.
3. `PostN.ofHeadWalk`: the state half of the law, `PostN` toward `[%this r]` at `o`, from the head and the walk.
4. The run half where both sides crash (a look below the top; a sure part `%pair` or `%both`).
5. The run half for the sure part `%lax`.
6. `collapse_lawS`: the law for every need.

The run half is row `collapseR` of harness H28; the state half is the rows `c*` of harness H29. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The ops of `+sure-require-look` define registers of `%lax` parts only -/

/-- The registers of the `%lax` parts of a need. -/
def laxRegs : Need → List Nat
  | Need.none => []
  | Need.this _ => []
  | Need.pair p q => laxRegs p ++ laxRegs q
  | Need.both _ h t => laxRegs h ++ laxRegs t
  | Need.lax g r h t => g :: r :: (flattenNeed h ++ flattenNeed t)

theorem laxRegs_sub : ∀ (n : Need) (x : Nat), x ∈ laxRegs n → x ∈ flattenNeed n
  | Need.none, x, h => by cases h
  | Need.this _, x, h => by cases h
  | Need.pair p q, x, h => by
    simp only [laxRegs, List.mem_append] at h
    simp only [flattenNeed, List.mem_append]
    exact h.imp (laxRegs_sub p x) (laxRegs_sub q x)
  | Need.both r hh t, x, h => by
    simp only [laxRegs, List.mem_append] at h
    simp only [flattenNeed, List.mem_cons, List.mem_append]
    exact Or.inr (h.imp (laxRegs_sub hh x) (laxRegs_sub t x))
  | Need.lax g r hh t, x, h => h

theorem laxRegs_wrapN (o : Option Nat) (a b : Need) :
    laxRegs (wrapN o (Need.pair a b)) = laxRegs a ++ laxRegs b := by
  cases o <;> rfl

theorem laxRegs_split3 (n : Need) (hn : n.isLax = false) :
    laxRegs n = laxRegs (split3 n).2.1 ++ laxRegs (split3 n).2.2 := by
  cases n <;> simp [split3, laxRegs, Need.isLax] at hn ⊢

/-- **The ops of one looked-at axis define registers of `%lax` parts of the need**, and the need returned has
no `%lax` part that the need did not have. -/
theorem lookPath_dst : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    (∃ K, lop' = K ++ lop ∧ ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ laxRegs n) ∧
      ∀ x ∈ laxRegs n', x ∈ laxRegs n
  | axe, hax, n, lop, g, g', n', lop', h => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      have nilK : ∃ K : List Pole, lop = K ++ lop ∧ ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ laxRegs n :=
        ⟨[], rfl, fun p hp => by cases hp⟩
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨nilK, fun x hx => by cases hx⟩
      | this r => cases h; exact ⟨nilK, fun x hx => hx⟩
      | pair p q => cases h; exact ⟨nilK, fun x hx => hx⟩
      | both r p q => cases h; exact ⟨nilK, fun x hx => hx⟩
      | lax g0 r p q => cases h; exact ⟨nilK, fun x hx => hx⟩
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        obtain ⟨⟨K1, hK1, hd1⟩, hx1⟩ := lookPath_dst axe hax (Need.this g.re) _ _ g' n' lop' h'
        refine ⟨⟨K1 ++ laxWholeOps g.re g0 r hh t, by rw [hK1, List.append_assoc], fun p hp d hd => ?_⟩,
          fun x hx => absurd (hx1 x hx) (by simp [laxRegs])⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact absurd (hd1 p hp d hd) (by simp [laxRegs])
        · simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
          · simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp [laxRegs]
          · simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp [laxRegs]
          · simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd
            simp only [laxRegs, List.mem_cons]; exact Or.inr (Or.inr hy)
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop g g1 x lop1 hx).1
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          obtain ⟨⟨K1, hK1, hd1⟩, hx1⟩ := lookPath_dst (mas axe) hm _ lop g g1 x lop1 hx
          rw [hcons, laxRegs_wrapN, laxRegs_split3 n hnl]
          refine ⟨⟨K1, hK1, fun p hp d hd => List.mem_append_left _ (hd1 p hp d hd)⟩, fun y hy => ?_⟩
          rcases List.mem_append.1 hy with hy | hy
          · exact List.mem_append_left _ (hx1 y hy)
          · exact List.mem_append_right _ hy
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop g g1 x lop1 hx).1
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          obtain ⟨⟨K1, hK1, hd1⟩, hx1⟩ := lookPath_dst (mas axe) hm _ lop g g1 x lop1 hx
          rw [hcons, laxRegs_wrapN, laxRegs_split3 n hnl]
          refine ⟨⟨K1, hK1, fun p hp d hd => List.mem_append_right _ (hd1 p hp d hd)⟩, fun y hy => ?_⟩
          rcases List.mem_append.1 hy with hy | hy
          · exact List.mem_append_left _ hy
          · exact List.mem_append_right _ (hx1 y hy)
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

/-- The same for the fold over the looked-at axes. -/
theorem lookFold_dst : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') →
    (∃ K, lop' = K ++ lop ∧ ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ laxRegs n) ∧
      ∀ x ∈ laxRegs n', x ∈ laxRegs n
  | [], n, lop, g, g', n', lop', h => by cases h; exact ⟨⟨[], rfl, fun p hp => by cases hp⟩, fun x hx => hx⟩
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : (∃ K, lop1 = K ++ lop ∧ ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ laxRegs n) ∧
        ∀ x ∈ laxRegs n1, x ∈ laxRegs n := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨⟨[], rfl, fun p hp => by cases hp⟩, fun x hx => hx⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          exact lookPath_dst a (by omega) n lop g g1 n1 lop1 hs
    obtain ⟨⟨K1, e1, d1⟩, x1⟩ := step
    obtain ⟨⟨K2, e2, d2⟩, x2⟩ := lookFold_dst l n1 lop1 g1 g' n' lop' h
    refine ⟨⟨K2 ++ K1, by rw [e2, e1, List.append_assoc], fun p hp d hd => ?_⟩, fun x hx => x1 x (x2 x hx)⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact x1 d (d2 p hp d hd)
    · exact d1 p hp d hd

/-- **An op of `+sure-require-look` defines a register of the sure need that the need returned does not
name** (a register of a `%lax` part that a look went into). -/
theorem sureRequireLook_dst (sur : Sure LS) (g g' : Gen TM) (ned' : Need) (lop : List Pole)
    (h : sureRequireLook sur g = some ((ned', lop), g')) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    ∀ p ∈ lop, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed sur.ned ∧ d ∉ flattenNeed ned' := by
  rw [sureRequireLook_eq] at h
  obtain ⟨⟨K0, hK0, hd0⟩, _⟩ := lookFold_dst _ _ _ g g' ned' lop h
  obtain ⟨hg, hre, K, X, F, hlop, hKX, hperm, hF, hFr, hKr, hS⟩ := lookFold_sem _ _ _ g g' ned' lop h hnd hlt
  rw [List.append_nil] at hlop hK0
  subst hlop
  subst hK0
  intro p hp d hd
  have hin : d ∈ flattenNeed sur.ned := laxRegs_sub _ _ (hd0 p hp d hd)
  have hndF : (flattenNeed sur.ned ++ F).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, hF, fun x hx y hy e => ?_⟩
    have := hlt x hx
    have := (hFr y hy).1
    omega
  refine ⟨hin, fun hn' => ?_⟩
  rcases hKr p hp d (aliasDst_mem hd) with hx | hx
  · exact (List.nodup_append.1 (hperm.nodup_iff.2 hndF)).2.2 d hn' d hx rfl
  · have := (hFr d hx).1
    have := hlt d hin
    omega

/-! ## 2. What the head of `+collapse-lazy-atom` leaves -/

/-- **The state `s3` after the head of `+collapse-lazy-atom`** (Hoon lines 6018 to 6046), against the state `s`
before the call: the ops `Kh` in front of the target `th` (those of `+sure-require-look`, and of `+lax-whole`
for a sure part `%lax`), more registers, and maybe a new block; no soft call, soft label, proxy or tag changes. -/
structure HeadOK (s s3 : GenSf TM) (th : Nat) (Kh : List Pole) : Prop where
  ok : StOK s3
  soft : s3.soft = s.soft
  sofp : s3.sofp = s.sofp
  cond : s3.g.cond = s.g.cond
  tags : s3.g.tags = s.g.tags
  bo_le : s.g.bo ≤ s3.g.bo
  re_le : s.g.re ≤ s3.g.re
  old : ∀ x, x < s.g.bo → HoonMap.get (unpM s3.g) x =
    (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, (if x = th then Kh else []) ++ b.body, b.fin⟩
  jumps : Jmps s s3 NoT
  /-- (EPI-DOM), since 2026-12-21 (run 34): the frame of the edges; a new block jumps nowhere -/
  edges : EJ s.g.bo s s3 NoT
  /-- since 2026-12-20: no jump is made at all (for (TH-NOJMP)) -/
  jall : ∀ t, NoJmp s t → NoJmp s3 t
  nodef : ∀ x, NoDef s x → (∀ p ∈ Kh, Opt.aliasDst p ≠ some x) → NoDef s3 x
  /-- the pass of (HOME) (run 38): the families across the head, when the ops in front of the target name
  registers in no family; no family grows -/
  fam : FamHome s → (∀ p ∈ Kh, ∀ x ∈ Opt.poleRegs p, NoFam s x) → FamHome s3 ∧ FamFr s s3 ∧ FamKeep s s3
  /-- the pass of (NAMES) (run 38): a register that the ops in front of the target do not name, quiet at an old
  block, is quiet there behind the head -/
  quiet : ∀ ep x, (∀ p ∈ Kh, x ∉ Opt.poleRegs p) → ep < s.g.bo → Quiet s ep x → Quiet s3 ep x
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s → BlkShape s3
  /-- (K), since 2026-12-23 (run 46): the ops in front of the target are guarded among themselves -/
  celKeep : CelKeep s s3
  parKeep : ParKeep s s3
  /-- since 2026-12-23 (run 46): a new block of the head (the `bom`) is guarded -/
  celNew : ∀ o, s.g.bo ≤ o → CelLab s3 o

/-- Ops in front of the target, on registers that are no proxies. -/
theorem HeadOK.prep {s : GenSf TM} (hok : StOK s) {th : Nat} {Kh : List Pole} {gp : Gen TM}
    (hp : Prep (fun x => if x = th then Kh else []) s.g gp)
    (hK : ∀ p ∈ Kh, ∀ x ∈ Opt.poleRegs p, x < gp.re ∧ HoonMap.get s.g.cond x = none)
    (hpl : Kh = [] ∨ Own s th) (hnb : HoonMap.get s.soft th = none) (hKc : OpsCel Kh) (hcl : CelLab s th)
    (hKn : (opDsts Kh).Nodup) (hKf : DefFresh s (opDsts Kh)) :
    HeadOK s ⟨gp, s.soft, s.sofp⟩ th Kh := by
  have hK1 : ∀ o, ∀ p ∈ (fun x => if x = th then Kh else []) o, ∀ x ∈ Opt.poleRegs p,
      x < gp.re ∧ HoonMap.get s.g.cond x = none := by
    intro o p hp' x hx
    have hp'' : p ∈ (if o = th then Kh else []) := hp'
    by_cases ho : o = th
    · rw [if_pos ho] at hp''; exact hK p hp'' x hx
    · rw [if_neg ho] at hp''; cases hp''
  have hU := unpM_prep hp (fun o p hp' x hx => (hK1 o p hp' x hx).2)
  have hbo : gp.bo = s.g.bo := by rw [hp.rest]
  refine ⟨StOK_prep hok hp (fun o p hp' x hx => (hK1 o p hp' x hx).1) (NoPl.at1Or hnb (hpl.imp id (fun h o' c hc => ⟨((h o' c hc).2.1).symm, ((h o' c hc).1).symm⟩))), rfl, rfl, by rw [hp.rest], by rw [hp.rest],
    Nat.le_of_eq hbo.symm, hp.re_le, fun x _ => hU x, Jmps.prepU rfl _ hU, EJ.prepU hok.elt _ rfl _ hU,
    fun t h => h.prepU rfl _ hU,
    fun x hx hd => ?_, fun hH hNF => ?_, fun ep x hKx _ hq => ?_, fun hS => hS.prep hp (fun o _ => by
      show OpsCel (if o = th then Kh else []) ∧ NoPx s.g.cond (opDsts (if o = th then Kh else []))
      by_cases ho : o = th
      · rw [if_pos ho]
        exact ⟨hKc, fun d hd => by
          obtain ⟨p, hp', hpd⟩ := List.mem_filterMap.1 hd
          exact (hK p hp' d (aliasDst_mem hpd)).2⟩
      · rw [if_neg ho]; exact ⟨opsCel_nil, noPx_nil _⟩)
      (fun o => by
        show (if o = th then Kh else []) = [] ∨ CelLab s o
        by_cases ho : o = th
        · subst ho; exact Or.inr hcl
        · rw [if_neg ho]; exact Or.inl rfl)
      (hS.once.ofPrep1 hp rfl th (fun o ho => if_neg ho)
        (by show (opDsts (if th = th then Kh else [])).Nodup; rw [if_pos rfl]; exact hKn)
        (by show DefFresh s (opDsts (if th = th then Kh else [])); rw [if_pos rfl]; exact hKf)),
    CelKeep.prep (s' := ⟨gp, s.soft, s.sofp⟩) (K := fun x => if x = th then Kh else [])
      (fun o => by rw [hp.blocks]) (fun o _ => by
        show OpsCel (if o = th then Kh else [])
        by_cases ho : o = th
        · rw [if_pos ho]; exact hKc
        · rw [if_neg ho]; exact opsCel_nil),
    ParKeep.prep (s' := ⟨gp, s.soft, s.sofp⟩) (K := fun x => if x = th then Kh else [])
      (fun o => by rw [hp.blocks]),
    fun o ho b hb => by
      have hb' : HoonMap.get gp.blocks o = some b := hb
      rw [hp.blocks] at hb'
      cases h0 : HoonMap.get s.g.blocks o with
      | none => rw [h0] at hb'; cases hb'
      | some b0 => exact absurd (hok.lab o b0 h0).1 (by omega)⟩
  rotate_left 2
  · exact hq.prep (sb := ⟨gp, s.soft, s.sofp⟩) hok rfl (by show gp.cond = s.g.cond; rw [hp.rest])
      (K := fun x => if x = th then Kh else []) hU
      (fun y p hp' hm => by
        have hp'' : p ∈ (if y = th then Kh else []) := hp'
        by_cases hy : y = th
        · rw [if_pos hy] at hp''; exact hKx p hp'' hm
        · rw [if_neg hy] at hp''; cases hp'')
  · refine hx.prepU rfl _ hU (fun o p hp' d hd' e => ?_)
    have hp'' : p ∈ (if o = th then Kh else []) := hp'
    by_cases ho : o = th
    · rw [if_pos ho] at hp''
      exact hd p hp'' (by rw [hd', e])
    · rw [if_neg ho] at hp''; cases hp''
  · obtain ⟨a, b⟩ := hH.prep (sb := ⟨gp, s.soft, s.sofp⟩) hok rfl (by show gp.cond = s.g.cond; rw [hp.rest])
      (K := fun x => if x = th then Kh else []) hU
      (fun y p hp' x hx => by
        have hp'' : p ∈ (if y = th then Kh else []) := hp'
        by_cases hy : y = th
        · rw [if_pos hy] at hp''; exact hNF p hp'' x hx
        · rw [if_neg hy] at hp''; cases hp'')
      (fun o c hc => by
        show (if o = th then Kh else []) = []
        rw [if_neg (fun e => by rw [e, hnb] at hc; cases hc)])
    refine ⟨a, b, FamKeep.same rfl (fun o c hc => ?_)⟩
    have hne : ¬ o = th := fun e => by rw [e, hnb] at hc; cases hc
    have e : HoonMap.get (unpM gp) o = (HoonMap.get (unpM s.g) o).map fun b =>
        ⟨b.par, (if o = th then Kh else []) ++ b.body, b.fin⟩ := hU o
    show HoonMap.get (unpM gp) o = _
    rw [e, if_neg hne]
    cases HoonMap.get (unpM s.g) o <;> rfl

/-- One more block `bom`. -/
theorem HeadOK.emitBom {s s3 : GenSf TM} {th : Nat} {Kh : List Pole} (H : HeadOK s s3 th Kh) :
    HeadOK s (emitS s3 ⟨[], [], Termin.bom Option.none⟩) th Kh := by
  refine ⟨StOK_emit H.ok _ (fun t ht => by simp [finTargets] at ht) (fun x hx => by simp [Opt.blockDefs] at hx)
    (fun x hx => by simp [Opt.finRegs] at hx) (fun t ht => by simp [finTargets] at ht), H.soft, H.sofp, H.cond,
    H.tags, Nat.le_succ_of_le H.bo_le, H.re_le, fun x hx => ?_,
    fun t ht hn h => (H.jumps t ht hn h).emit _ (by simp [finTargets]),
    H.edges.trans (EJ.emit H.ok (T := NoT) _ (fun t ht => by simp [finTargets] at ht)) H.bo_le
      (fun _ hf => hf.elim),
    fun t h => (H.jall t h).emit _ (by simp [finTargets]),
    fun x hx hd => (H.nodef x hx hd).emit _ (fun d hd' => by simp [Opt.blockDefs] at hd'),
    fun hH hNF => by
      obtain ⟨a, b, c⟩ := H.fam hH hNF
      obtain ⟨a2, b2, c2⟩ := a.emitRe H.ok H.ok rfl (fun _ => rfl) rfl (Nat.le_refl _)
        ⟨[], [], Termin.bom Option.none⟩ (fun x hx => by simp [Opt.finRegs] at hx)
      exact ⟨a2, b.trans b2 H.re_le, c.trans c2⟩,
    fun ep x hKx hep hq => (H.quiet ep x hKx hep hq).emit H.ok (Nat.lt_of_lt_of_le hep H.bo_le) _
      (fun hm => by simp [renBlob, renFin, Opt.finRegs] at hm),
    fun hS => (H.shape hS).emitEnd H.ok.toLab _ _ rfl,
    H.celKeep.trans (CelKeep.emitS _ _) H.bo_le,
    H.parKeep.trans (ParKeep.emitS _ _) H.bo_le,
    fun o ho => (H.celNew o ho).emitS (fun _ => opsCel_nil)⟩
  rw [get_unpM_emitS, if_neg (by have := H.bo_le; omega)]
  exact H.old x hx

/-! ## 3. The state half: `PostN` from the head and the walk -/

set_option maxHeartbeats 1600000 in
/-- **What a call of `+collapse-lazy-atom` hands back, as `PostN`**: from the state `s3` after the head and the
walk over `[[%this r] lok]` and the entries at the block `o`, toward the need `[%this r]` at `o`. -/
theorem PostN.ofHeadWalk {s s3 s' : GenSf TM} {laz : Lazy LS} {th : Nat} {Kh : List Pole} (region : List Nat)
    {r o N : Nat} {P : Regs → Prop} {K : Nat → List Pole} {R : Nat → List Rec}
    (hok : StOK s) (hG : GoalN s laz (jmp0 th)) (H : HeadOK s s3 th Kh)
    (hKl : noLax laz.sure.ned = true → Kh = [])
    (hKd : ∀ p ∈ Kh, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed laz.sure.ned ∧ d ≠ r)
    (ho : s.g.bo ≤ o ∨ o = th) (hob : ∃ b, HoonMap.get (unpM s3.g) o = some b ∧ b.par = [])
    (hos : HoonMap.get s3.soft o = none)
    (hr3 : r < s3.g.re) (hrn : s.g.re ≤ r ∨ r ∈ flattenNeed laz.sure.ned)
    (hwk : WkS N P (fun x => x ≠ o) s3 s'
      (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole) K R)
    (hNr : ∀ x, ∀ p ∈ K x, Opt.aliasDst p ≠ some r) (hRr : ∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1)
    (hc : HoonMap.get s'.g.cond r = none)
    (hK0 : o = th → (∀ e ∈ laz.ents, e.o ≠ o) → K o = [])
    (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q)
    (hF : FamP s s' laz (ofSure ⟨Need.this r, HoonSet.empty⟩))
    (hNm : Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o))
    (hnE : ∀ e ∈ laz.ents, NormT e.sure.ned)
    (hV : Total.VwTodo → Total.VwG s s3 laz.ents th (flattenNeed laz.sure.ned) laz.ents o [r])
    (hW : Total.VwG s3 s' laz.ents o [r] [] o [r]) :
    PostN s s' laz (jmp0 th) region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ := by
  have hno : HoonMap.get s3.sofp o = none := H.ok.not_label (by obtain ⟨b, hb, _⟩ := hob; rw [hb]; rfl)
  have hunp := hwk.unpM H.ok
  have hLo : ∀ x, x ≠ o → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
      (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole).filter (·.o == x) = [] := by
    intro x hx hq
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
    exact filter_o_nil hq
  have hthlt : th < s.g.bo :=
    unpM_lt hok (by obtain ⟨b, hb, _⟩ := hG.th_blk; exact Option.isSome_iff_exists.2 ⟨b, hb⟩)
  have hoc : CelLab s3 o :=
    ho.elim (fun h => H.celNew o h) (fun h => by rw [h]; exact H.celKeep th hthlt hG.cel.thC)
  have hLc : ∀ q ∈ about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole, CelLab s3 q.o := by
    intro q hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hoc
    · exact H.celKeep _ ((hG.ent q hq).lt hok) (hG.cel.entC q hq)
  have hKnil : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → K x = [] := by
    intro x hx hq
    by_cases hxo : x = o
    · subst hxo
      have hth : x = th := ho.resolve_left (by omega)
      exact hK0 hth (fun e he => hq ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map_of_mem he))
    · exact hwk.nil x (hLo x hxo hq)
  have hsoft' : ∀ x, HoonMap.get s'.soft x =
      (HoonMap.get s.soft x).map fun e => { e with req := R x ++ e.req } := by
    intro x; rw [hwk.soft x, H.soft]
  have hregsL : regsOf (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole) =
      lazyRegs (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) := regsOf_about _ _ _ _
  have hLin : ∀ x ∈ lazyRegs (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS), x = r ∨ x ∈ lazyRegs laz := by
    intro x hx
    rcases mem_lazyRegs.1 hx with h | ⟨q, hq, h⟩
    · exact Or.inl (by simpa [flattenNeed] using h)
    · exact Or.inr (mem_lazyRegs.2 (Or.inr ⟨q, hq, h⟩))
  have hrin : s.g.re ≤ r ∨ r ∈ lazyRegs laz := hrn.imp id (fun h => mem_lazyRegs.2 (Or.inl h))
  have hre3 : s3.g.re ≤ s'.g.re := hwk.re_le
  have hbo3 : s'.g.bo = s3.g.bo := hwk.bo
  have hs : NoDef s r := hrn.elim (fun h => NoDef.of_ge hok h) (fun h => hG.once r (mem_lazyRegs.2 (Or.inl h)))
  have h3 : NoDef s3 r := H.nodef r hs (fun p hp e => (hKd p hp r e).2 rfl)
  have hD1 : Defs s s3 (fun x => x ∈ lazyRegs laz) := fun x _ hn hd =>
    H.nodef x hd (fun p hp e => hn (mem_lazyRegs.2 (Or.inl (hKd p hp x e).1)))
  have hD2 := hwk.defs H.ok
  rw [hregsL] at hD2
  have hRO := hwk.reqOld
  rw [hregsL] at hRO
  -- (REC-W), fortieth run: the registers of the requests of the walk are distinct, of the state, written by nothing
  have hapart : ∀ x ∈ flattenNeed laz.sure.ned, x ∉ regsOf (entries (A 0) laz whole) := by
    have h0 : (regsOf (about (A 0) o laz whole)).Nodup := by rw [regsOf_about]; exact hG.nodup
    have e0 : regsOf (about (A 0) o laz whole) = flattenNeed laz.sure.ned ++ regsOf (entries (A 0) laz whole) := by
      rw [about_eq]; simp [regsOf]
    rw [e0] at h0
    exact fun x hx hm => (List.nodup_append.1 h0).2.2 x hx x hm rfl
  have hentN : (regsOf (entries (A 0) laz whole)).Nodup := by
    have h0 : (regsOf (about (A 0) o laz whole)).Nodup := by rw [regsOf_about]; exact hG.nodup
    have e0 : regsOf (about (A 0) o laz whole) = flattenNeed laz.sure.ned ++ regsOf (entries (A 0) laz whole) := by
      rw [about_eq]; simp [regsOf]
    rw [e0] at h0
    exact (List.nodup_append.1 h0).2.1
  have hentL : ∀ x ∈ regsOf (entries (A 0) laz whole), x ∈ lazyRegs laz := fun x hx => by
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hx
    exact mem_lazyRegs.2 (Or.inr ⟨q, hq, hr⟩)
  have eL : regsOf (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole) =
      r :: regsOf (entries (A 0) laz whole) := by
    rw [about_eq]
    show regsOf (_ :: entries (A 0) laz whole) = _
    simp [regsOf, flattenNeed]
  have hLnd : (regsOf (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole)).Nodup := by
    rw [eL]
    refine List.nodup_cons.2 ⟨fun hm => ?_, hentN⟩
    rcases hrn with h | h
    · have := hG.regs r (hentL r hm); omega
    · exact hapart r h hm
  have hLlt : ∀ x ∈ regsOf (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole),
      x < s3.g.re := fun x hx => by
    rw [eL] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hr3
    · have := hG.regs x (hentL x hx); have := H.re_le; omega
  have hLN : ∀ x ∈ regsOf (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole),
      NoDef s3 x := fun x hx => by
    rw [eL] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h3
    · exact H.nodef x (hG.once x (hentL x hx)) (fun p hp e => hapart x (hKd p hp x e).1 hx)
  exact
    { fam := hF
      names := hNm
      shape := fun hS => (H.shape hS).wkS H.ok hwk rfl rfl rfl hLc
        (DefFresh.of_noDef fun x hx => ⟨hLN x hx, by
          rw [H.cond]
          rw [eL] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hrn.elim (cond_none_of_ge hok) (fun h => hG.ncond _ (mem_lazyRegs.2 (Or.inl h)))
          · exact hG.ncond x (hentL x hx)⟩)
      celKeep := H.celKeep.trans (hwk.celKeep rfl) H.bo_le
      parKeep := H.parKeep.trans (hwk.parKeep rfl) H.bo_le
      entReg := EntReg.ofSure _ _ _
      celG := CelG.ofSure _ (hwk.celKeep rfl _
        (unpM_lt H.ok (by obtain ⟨b, hb, _⟩ := hob; exact Option.isSome_iff_exists.2 ⟨b, hb⟩)) hoc)
      ok := hwk.ok H.ok ⟨fun o' c hc => ⟨(by
        have hc' : HoonMap.get s.soft o' = some c := by rw [← H.soft]; exact hc
        have hE : ∀ q ∈ entries (A 0) laz whole, q.o ≠ c.plain := fun q hq => (hG.own.ent q hq o' c hc').2.1
        by_cases hco : c.plain = o
        · have hth : o = th := ho.resolve_left (by have := hok.plain_lt hc'; omega)
          rw [hco]
          exact hK0 hth (fun e he heo =>
            hE ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) (heo.trans hco.symm))
        · exact hwk.nil _ (hLo _ hco hE)), (by
        have hc' : HoonMap.get s.soft o' = some c := by rw [← H.soft]; exact hc
        have hE : ∀ q ∈ entries (A 0) laz whole, q.o ≠ c.last := fun q hq => (hG.own.ent q hq o' c hc').1
        by_cases hco : c.last = o
        · have hth : o = th := ho.resolve_left (by have := hok.last_lt hc'; omega)
          rw [hco]
          exact hK0 hth (fun e he heo =>
            hE ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) (heo.trans hco.symm))
        · exact hwk.nil _ (hLo _ hco hE))⟩, noPl2_of_nil hwk.nil (about_nb hos
          (fun q hq => by rw [H.soft]; exact EntAt.soft_none hok (hG.ent q hq)) _ _)⟩
      th_nojmp := fun h => hwk.noJmp (H.jall _ h)
      own := hG.ownP hok ((OwnAll.sameF H.soft (fun x c hc => by
          have hx := hok.key_lt hc
          have hne : x ≠ th := fun e => by
            have h1 : HoonMap.get s.soft th = none := hG.th_soft
            rw [← e, hc] at h1; cases h1
          rw [H.old x hx, if_neg hne]
          cases HoonMap.get (unpM s.g) x <;> rfl) H.sofp).trans (hwk.ownAll (fun q hq p hp => by
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · obtain ⟨b, hb, _⟩ := hob
          have hp' : HoonMap.get s3.sofp o = some p := hp
          rw [H.ok.not_label (by rw [hb]; rfl)] at hp'; cases hp'
        · intro c hc
          exact hsh q hq p (by rw [← H.sofp]; exact hp) c (by rw [← H.soft]; exact hc)) H.ok.dom.nodes H.ok
        (fun q hq => by
          rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hos
          · rw [H.soft]; exact (hG.ent q hq).soft_none hok) hLnd hLlt hLN
        (normT_aboutE ((normT_iff _).2 ⟨trivial, trivial⟩) hnE))) ho (fun _ _ => rfl) (fun q hq => by cases hq)
      bo_le := by rw [hbo3]; exact H.bo_le
      re_le := Nat.le_trans H.re_le hre3
      frame := fun x hx hl hne _ => by
        have hK : (if x = th then Kh else []) = ([] : List Pole) := by
          by_cases hxt : x = th
          · rw [if_pos hxt]; exact hKl (hl hxt)
          · rw [if_neg hxt]
        rw [hunp x, hKnil x hx hne, H.old x hx, hK]
        cases HoonMap.get (unpM s.g) x <;> rfl
      soft_keys := fun x _ hx => by rw [hsoft' x, hx]; rfl
      soft_old := fun x _ hx => by
        have hR : R x = [] := hwk.rnil x (by
          intro q hq p hp
          rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · have hp' : HoonMap.get s3.sofp o = some p := hp
            rw [hno] at hp'; cases hp'
          · rw [H.sofp] at hp
            exact hx q hq p hp)
        rw [hsoft' x, hR]
        cases HoonMap.get s.soft x <;> rfl
      sofp_old := fun l _ hl => by
        rw [hwk.sofp l, about_eq, List.map_cons]
        by_cases hlo : l = o
        · rw [if_pos (by rw [hlo]; exact List.mem_cons_self), ← H.sofp, hlo, hno]
        · rw [if_neg (by
            intro hm
            rcases List.mem_cons.1 hm with h1 | h1
            · exact hlo h1
            · obtain ⟨q, hq, e⟩ := List.mem_map.1 h1
              exact hl q hq e), H.sofp]
      cond_old := fun k hk => by rw [hwk.cond_old k (Nat.lt_of_lt_of_le hk H.re_le), H.cond]
      keep := fun x b hb => by
        have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
        refine ⟨⟨b.par, (K x).map (renPole (unproxy s'.g.cond)) ++ ((if x = th then Kh else []) ++ b.body),
          b.fin⟩, ?_, rfl⟩
        rw [hunp x, H.old x hx, hb]; rfl
      vw := fun _ hT _ _ => Total.VwG.toN (laz := laz) (th := jmp0 th)
        (nex := ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩)
        ((hV hT).then hW H.bo_le H.re_le (fun q hq => Or.inr ⟨q, hq, rfl⟩)
          (fun l _ hl => by rw [← H.sofp]; exact hl)
          (fun x hx => by
            rcases Total.mem_sideRegs.1 hx with h | h
            · rw [List.mem_singleton.1 h]
              exact hrn.imp id (fun h' => Total.mem_sideRegs.2 (Or.inl h'))
            · exact Or.inr (Total.mem_sideRegs.2 (Or.inr h))))
      front := fun x b hx hb _ => by
        refine ⟨(K x).map (renPole (unproxy s'.g.cond)) ++ (if x = th then Kh else []), ?_⟩
        rw [hunp x, H.old x hx, hb, List.append_assoc]; rfl
      th_args := rfl
      th_new := ho
      th_blk := by
        obtain ⟨b, hb, hp⟩ := hob
        exact ⟨⟨b.par, (K o).map (renPole (unproxy s'.g.cond)) ++ b.body, b.fin⟩,
          by show HoonMap.get (unpM s'.g) o = _; rw [hunp o, hb]; rfl, hp⟩
      ent := fun q hq => by cases hq
      th_soft := by show HoonMap.get s'.soft o = none; rw [hwk.soft o, hos]; rfl
      regs := fun x hx => by rw [mem_regs_thisS hx]; exact ⟨hrin, Nat.lt_of_lt_of_le hr3 hre3⟩
      nodup := by rw [lazyRegs_ofSure]; simp [flattenNeed]
      ncond := fun x hx => by rw [mem_regs_thisS hx]; exact hc
      cond := fun k e hk => by
        rcases hwk.cond_new k e hk with h' | ⟨a, _, _, q, hq, hQ⟩
        · exact Or.inl (by rw [← H.cond]; exact h')
        · rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · rcases hQ with ⟨hQ, _⟩ | ⟨p, hp, _⟩
            · exact (hQ rfl).elim
            · have hp' : HoonMap.get s3.sofp o = some p := hp
              rw [hno] at hp'; cases hp'
          · refine Or.inr ⟨Nat.le_trans H.re_le a, Or.inr ⟨q, hq, ?_⟩⟩
            rw [← H.tags, ← H.sofp]
            exact hQ.imp (fun h => h.2) id
      tags := fun x _ => by rw [hwk.tags, H.tags]
      ent_tag := fun q hq => by cases hq
      blk := fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq
      lax := laxOK_iff.2 ⟨rfl, fun e he => by cases he⟩
      norm := ⟨trivial, fun q hq => by cases hq⟩
      normB := ⟨trivial, fun e he => by cases he⟩
      keys := keysOK_ofSure _
      lab_new := fun q hq => by cases hq
      req_old := (hRO.base H.bo_le H.re_le H.soft).mono (fun x hx => by
        rcases hLin x hx with e | h
        · rw [e]; exact hrin
        · exact Or.inr h)
      th_lax := fun _ _ => rfl
      defs := hD1.trans hD2 H.re_le (fun x hx h => by
        rcases hLin x h with e | h
        · subst e; exact hrin.resolve_left (by omega)
        · exact h)
      once := fun x hx => by
        rw [mem_regs_thisS hx]
        refine ⟨fun x b' hb' hx' => ?_, fun x c hc' hk => ?_, fun x c hc' q hq => ?_⟩
        · rw [hunp x] at hb'
          cases hg : HoonMap.get (unpM s3.g) x with
          | none => rw [hg] at hb'; cases hb'
          | some b =>
            rw [hg] at hb'
            simp only [Option.map_some, Option.some.injEq] at hb'
            rw [← hb'] at hx'
            rcases mem_defs_prep (b := b) (K := (K x).map (renPole (unproxy s'.g.cond))) hx' with h1 | ⟨p, hp, e⟩
            · exact h3.blk x b hg h1
            · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
              have e' : Opt.aliasDst (renPole (unproxy s'.g.cond) p0) =
                  (Opt.aliasDst p0).map (unproxy s'.g.cond) := by cases p0 <;> rfl
              rw [e'] at e
              cases hd : Opt.aliasDst p0 with
              | none => rw [hd] at e; cases e
              | some d =>
                rw [hd] at e
                have hdc := (hwk.dfs x p0 hp0 d hd).1
                have hu : unproxy s'.g.cond d = d := by unfold unproxy; rw [hdc]
                simp only [Option.map_some, Option.some.injEq] at e
                rw [hu] at e
                exact hNr x p0 hp0 (by rw [hd, e])
        · rw [hsoft' x] at hc'
          cases hs3 : HoonMap.get s.soft x with
          | none => rw [hs3] at hc'; cases hc'
          | some e =>
            rw [hs3] at hc'
            simp only [Option.map_some, Option.some.injEq] at hc'
            rw [← hc']
            exact h3.pro x e (by rw [H.soft]; exact hs3) (by rw [← hc'] at hk; exact hk)
        · rw [hsoft' x] at hc'
          cases hs3 : HoonMap.get s.soft x with
          | none => rw [hs3] at hc'; cases hc'
          | some e =>
            rw [hs3] at hc'
            simp only [Option.map_some, Option.some.injEq] at hc'
            rw [← hc'] at hq
            rcases List.mem_append.1 hq with hq | hq
            · exact hRr x q hq
            · exact h3.req x e (by rw [H.soft]; exact hs3) q hq
      jumps := (H.jumps.wide (fun _ _ h => h.elim)).trans (T' := NoT) (fun t _ _ hj => hwk.noJmp hj) H.bo_le
        (fun _ _ h => h.elim)
      edges := fun _ => (H.edges.wide (fun _ _ h => h.elim)).trans (hwk.ej H.ok NoT) H.bo_le
        (fun _ h => h.elim)
      born := fun hs => BornP.keys hs (fun x h => by rw [hsoft' x, h]; rfl) _
      chain := fun hs => ChainN.ofKeys hs (fun x h => by rw [hsoft' x, h]; rfl) }

/-! ## 4. Where both sides crash -/

/-- **A block `bom` without parameters, no block of a bond, with ops in front**: when its requests cannot be
honoured, or the ops crash, or the ops end, the run from it is a crash with the trace of the entry. -/
theorem RunS_front_bom {s : GenSf TM} (w : World σ) (t : Nat) (K : List Pole) (miss : Option Nat) (rq : List Req)
    (hb : HoonMap.get (unpM s.g) t = some ⟨[], K ++ [], Termin.bom miss⟩) (hso : HoonMap.get s.soft t = none)
    (hK : ∀ m2, fills w.store ((rq ++ w.frames).filter (·.o == t)) = some m2 →
      ∃ tn m3, runOps w.O gul w.st m2 w.trace K = some (tn, m3, w.trace, w.st) ∧
        (tn = Tone.two w.trace ∨ tn = Tone.zero (A 0))) :
    RunS (gul := gul) w s ⟨[], t⟩ rq = some (Tone.two w.trace) := by
  rw [RunS_block w t _ rq hb hso, blockStep_nopar w.O gul _ rfl]
  unfold blockRest
  unfold fills at hK
  cases hf : ((rq ++ w.frames).filter (·.o == t)).foldlM fillReq w.store with
  | none => rfl
  | some m2 =>
    obtain ⟨tn, m3, hk, htn⟩ := hK m2 hf
    simp only [runOps_append, hk, Option.bind_some]
    rcases htn with rfl | rfl
    · rfl
    · simp [runOps, finStep, runCont]

/-- After the request "`r` holds `v`" and requests that do not name `r`, the register `r` holds `v`. -/
theorem fills_this_holds (m : Regs) (o r : Nat) (v : Noun) (f : Form) (rest : List Req) (m2 : Regs)
    (hrest : ∀ q ∈ rest, r ∉ flattenNeed q.sur.ned)
    (h : fills m (⟨o, ⟨Need.this r, HoonSet.empty⟩, v, f⟩ :: rest) = some m2) : read r m2 = some v := by
  rw [fills_cons, fillReq_this] at h
  have hg := fills_get rest _ m2 h r hrest
  rw [read_congr hg]
  exact read_put m r v

/-- A request whose sure part is `%pair` or `%both`, or has a look below the top, cannot be honoured about an
atom. -/
theorem fillReq_atom_none (m : Regs) (o : Nat) (sur : Sure LS) (n : Nat) (f : Form)
    (h : (∃ a ∈ HoonSet.toList sur.lok, a ≠ 1) ∨ (∃ p q, sur.ned = Need.pair p q) ∨ ∃ r p q, sur.ned = Need.both r p q) :
    fillReq m ⟨o, sur, A n, f⟩ = none := by
  show (if (HoonSet.toList sur.lok).all (fun a => (slot? a (A n)).isSome) then fillNeed f sur.ned (A n) m else none) = _
  by_cases hall : (HoonSet.toList sur.lok).all (fun a => (slot? a (A n)).isSome) = true
  · rw [if_pos hall]
    rcases h with ⟨a, ha, ha1⟩ | ⟨p, q, e⟩ | ⟨r, p, q, e⟩
    · have h1 := List.all_eq_true.1 hall a ha
      exfalso
      cases a with
      | zero => rw [show slot? 0 (A n) = none from rfl] at h1; cases h1
      | succ a =>
        cases a with
        | zero => exact ha1 rfl
        | succ a => rw [slot?_cap (by omega)] at h1; simp [A] at h1
    · rw [e]; rfl
    · rw [e]; rfl
  · rw [if_neg hall]

/-! ## 5. The sure part `%lax`: the ops of `+lax-whole` in front of the target -/

set_option maxHeartbeats 1600000 in
/-- **The head of `+collapse-lazy-atom` for a sure part `[%lax g r h t]` with no look into the noun** (Hoon line
6029): with the ops of `+lax-whole` but the move in front of the target, the run from the target with the
request that `r` holds the atom in place of the request of the `%lax` part is the run of the state before. -/
theorem collapse_lax_front {s : GenSf TM} (hok : StOK s) {th g0 r : Nat} {hh t : Need} {lok : LS}
    {ents : List (LazyEnt LS)} {g3 : Gen TM}
    (hG : GoalN s ⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ (jmp0 th))
    (hp : Prep (fun x => if x = th then (laxWholeOps r g0 r hh t).tail else []) s.g g3)
    (hones : ∀ a ∈ HoonSet.toList lok, a = 1)
    (w : World σ) (n : Nat) (rs : List Rider)
    (hW : WOld w s ((⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) :: rs.map (·.1)))
    (hN : NeedsOK s (rs.map (·.1)))
    (hRA : RidersApart (((⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS), A 0, whole) :: rs)) :
    RunS (gul := gul) w ⟨g3, s.soft, s.sofp⟩ (jmp0 th)
        (about (A n) th (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) =
      RunS (gul := gul) w s (jmp0 th) (about (A n) th (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) th = some bt := hbt
  have hno : HoonMap.get s.sofp th = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft th = none := hG.th_soft
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  have hsub : ∀ x ∈ flattenNeed (Need.lax g0 r hh t), x ∈ lazyRegs (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) :=
    fun x hx => mem_lazyRegs.2 (Or.inl hx)
  have hnd : (flattenNeed (Need.lax g0 r hh t)).Nodup := by
    have h := hG.nodup
    unfold lazyRegs at h
    rw [about_eq, List.flatMap_cons] at h
    exact (List.nodup_append.1 h).1
  have hgr : g0 ≠ r := by
    intro e
    simp [flattenNeed, e] at hnd
  have htail : (laxWholeOps r g0 r hh t).tail =
      Pole.imm (A 0) g0 :: (flattenNeed hh ++ flattenNeed t).map fun x => Pole.imm (A 0) x := rfl
  have hKreg : ∀ p ∈ (laxWholeOps r g0 r hh t).tail, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed (Need.lax g0 r hh t) := by
    intro p hp' x hx
    rcases regs_laxWhole r g0 r hh t p (List.mem_of_mem_tail hp') x hx with rfl | h
    · simp [flattenNeed]
    · exact h
  have hK1 : ∀ o, ∀ p ∈ (fun x => if x = th then (laxWholeOps r g0 r hh t).tail else []) o, ∀ x ∈ Opt.poleRegs p,
      HoonMap.get s.g.cond x = none := by
    intro o p hp' x hx
    have hp'' : p ∈ (if o = th then (laxWholeOps r g0 r hh t).tail else []) := hp'
    by_cases ho : o = th
    · rw [if_pos ho] at hp''; exact hG.ncond x (hsub x (hKreg p hp'' x hx))
    · rw [if_neg ho] at hp''; cases hp''
  have hU := unpM_prep hp hK1
  have hfit : (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [hones a ha]
    rfl
  have hqlax : ∀ m : Regs, fillReq m ⟨th, ⟨Need.lax g0 r hh t, lok⟩, A n, whole⟩ =
      some (fillWhole (fun _ => A 0) g0 r hh t (A n) m) := by
    intro m
    show (if (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) then
      fillNeed whole (Need.lax g0 r hh t) (A n) m else none) = _
    rw [if_pos hfit]
    rfl
  have hqthis : ∀ m : Regs, fillReq m ⟨th, ⟨Need.this r, lok⟩, A n, whole⟩ =
      some (HoonMap.put m r (some (A n))) := by
    intro m
    show (if (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) then
      fillNeed whole (Need.this r) (A n) m else none) = _
    rw [if_pos hfit, fillNeed_this]
  have hlop : ∀ m1 : Regs, lopS (laxWholeOps r g0 r hh t).tail (HoonMap.put m1 r (some (A n))) =
      some (fillWhole (fun _ => A 0) g0 r hh t (A n) m1) := by
    intro m1
    rw [htail]
    simp only [lopS]
    rw [lopS_imms, put_comm m1 r g0 _ _ (Ne.symm hgr)]
    rfl
  -- the registers of the other requests
  have outE : ∀ q ∈ entries (A n) (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) whole,
      ∀ x ∈ flattenNeed q.sur.ned, x ∉ flattenNeed (Need.lax g0 r hh t) := by
    intro q hq x hx hx'
    obtain ⟨q', hq', _, hsur⟩ := entries_o hq
    have h := hG.nodup
    unfold lazyRegs at h
    rw [about_eq, List.flatMap_cons] at h
    exact (List.nodup_append.1 h).2.2 x hx' x (List.mem_flatMap.2 ⟨q', hq', by rw [hsur]; exact hx⟩) rfl
  have outR : ∀ q ∈ riders th rs, ∀ x ∈ flattenNeed q.sur.ned, x ∉ flattenNeed (Need.lax g0 r hh t) := by
    intro q hq x hx hx'
    obtain ⟨r1, hr1, hin⟩ := riders_regs hq
    exact hRl r1 hr1 x (hsub x hx') (hin x hx)
  have outF : ∀ q ∈ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x ∉ flattenNeed (Need.lax g0 r hh t) :=
    fun q hq x hx hx' => ((hW.frames q hq).2 x hx).2 _ List.mem_cons_self (hsub x hx')
  have hent : entries (A n) (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole =
      entries (A n) (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) whole := rfl
  refine RunS_prep (s' := ⟨g3, s.soft, s.sofp⟩) hok (Stable.true _) _ hU rfl rfl
    (fun k _ => by show HoonMap.get g3.cond k = _; rw [hp.rest]) (fun x e he => ?_) th hG.th_blk hso w _ _ ?_ ?_ ?_ ?_
  · show (if x = th then _ else []) = ([] : List Pole)
    rw [if_neg (fun e' => by rw [e', hso] at he; cases he)]
  · refine labsU_of_labs ?_
    rw [labs_append, labs_append, labs_append, labs_append, labs_about hno, labs_about hno, hent]
  · intro q hq x hx
    have hq' : q ∈ (about (A n) th (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) ++ w.frames :=
      (List.mem_filter.1 hq).1
    rcases List.mem_append.1 hq' with hq' | hq'
    · rcases List.mem_append.1 hq' with hq' | hq'
      · refine hG.regs x ?_
        rw [← regsOf_about (A n) th _ whole]
        exact List.mem_flatMap.2 ⟨q, hq', hx⟩
      · obtain ⟨r1, hr1, hin⟩ := riders_regs hq'
        exact (hN r1.1 (List.mem_map.2 ⟨r1, hr1, rfl⟩)).1 x (hin x hx)
    · exact ((hW.frames q hq').2 x hx).1
  · intro x hx st tr a a' hA _
    show EntryRel w.O gul s.g.re (fun _ => True) (if x = th then _ else []) st tr _ a' _
    rw [if_neg hx]
    have e : ((about (A n) th (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) ++ w.frames).filter
        (·.o == x) = ((about (A n) th (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) ++
          w.frames).filter (·.o == x) := by
      rw [about_eq, about_eq, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        filter_cons_ne (Ne.symm hx), filter_cons_ne (Ne.symm hx), hent]
    rw [e]
    exact entryRel_same _ _ _ _ rfl hA
  · show EntryRel w.O gul s.g.re (fun _ => True) (if th = th then _ else []) w.st w.trace _ w.store _
    rw [if_pos rfl]
    obtain ⟨Rest, hRest⟩ : ∃ Rest : List Req, Rest = ((entries (A n) (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS)
        whole ++ riders th rs) ++ w.frames).filter (·.o == th) := ⟨_, rfl⟩
    have e1 : ((about (A n) th (⟨⟨Need.lax g0 r hh t, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) ++
        w.frames).filter (·.o == th) = [(⟨th, ⟨Need.lax g0 r hh t, lok⟩, A n, whole⟩ : Req)] ++ Rest := by
      rw [about_eq, List.cons_append, List.cons_append,
        filter_cons_eq (⟨th, ⟨Need.lax g0 r hh t, lok⟩, A n, whole⟩ : Req), hRest]
      rfl
    have e2 : ((about (A n) th (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) ++
        w.frames).filter (·.o == th) = [(⟨th, ⟨Need.this r, lok⟩, A n, whole⟩ : Req)] ++ Rest := by
      rw [about_eq, List.cons_append, List.cons_append,
        filter_cons_eq (⟨th, ⟨Need.this r, lok⟩, A n, whole⟩ : Req), hRest, hent]
      rfl
    have hRout : ∀ q ∈ Rest, ∀ x ∈ flattenNeed q.sur.ned, x ∉ flattenNeed (Need.lax g0 r hh t) := by
      intro q hq
      rw [hRest] at hq
      have hq' := (List.mem_filter.1 hq).1
      rcases List.mem_append.1 hq' with hq' | hq'
      · rcases List.mem_append.1 hq' with hq' | hq'
        · exact outE q hq'
        · exact outR q hq'
      · exact outF q hq'
    rw [e1, e2]
    have s1 : ∀ m, fills m ([(⟨th, ⟨Need.lax g0 r hh t, lok⟩, A n, whole⟩ : Req)] ++ Rest) =
        (fills m Rest).bind fun m1 => some (fillWhole (fun _ => A 0) g0 r hh t (A n) m1) := by
      intro m
      rw [fills_swap _ _ m (fun q hq e he x hx hx' => by
        rw [List.mem_singleton.1 hq] at hx
        exact hRout e he x hx' hx), fills_append]
      congr 1
      funext m1
      rw [fills_cons, hqlax]; rfl
    have s2 : ∀ m, fills m ([(⟨th, ⟨Need.this r, lok⟩, A n, whole⟩ : Req)] ++ Rest) =
        (fills m Rest).bind fun m1 => some (HoonMap.put m1 r (some (A n))) := by
      intro m
      rw [fills_swap _ _ m (fun q hq e he x hx hx' => by
        rw [List.mem_singleton.1 hq] at hx
        have hx2 : x = r := by simpa [flattenNeed] using hx
        exact hRout e he x hx' (by rw [hx2]; simp [flattenNeed])), fills_append]
      congr 1
      funext m1
      rw [fills_cons, hqthis]; rfl
    rw [s1]
    refine entryRel_intro _ _ _ _ _ _ _ _ (fun hn => ?_) (fun m2 hm2 => ?_)
    · rw [s2]
      cases hf : fills w.store Rest with
      | none => rfl
      | some m1 => rw [hf] at hn; cases hn
    · rw [s2]
      cases hf : fills w.store Rest with
      | none => rw [hf] at hm2; cases hm2
      | some m1 =>
        rw [hf] at hm2
        simp only [Option.bind_some, Option.some.injEq] at hm2
        refine ⟨_, _, rfl, runOps_lopS _ _ _ _ _ _ _ (hlop m1), ?_⟩
        rw [← hm2]
        exact Agree.refl _ _

/-! ## 6. The law for every need -/

/-- One more register. -/
theorem HeadOK.re {s s3 : GenSf TM} {th : Nat} {Kh : List Pole} (H : HeadOK s s3 th Kh) : HeadOK s (reS s3) th Kh :=
  ⟨StOK_re H.ok, H.soft, H.sofp, H.cond, H.tags, H.bo_le, Nat.le_succ_of_le H.re_le, H.old,
    fun t ht hn h => (H.jumps t ht hn h).same rfl rfl, H.edges.tail rfl rfl,
    fun t h => (H.jall t h).same rfl rfl, fun x hx hd => (H.nodef x hx hd).same rfl rfl rfl,
    fun hH hNF => by
      obtain ⟨a, b, c⟩ := H.fam hH hNF
      exact ⟨FamHome.reSet.1 a, b.reR, fun o c' x hc hf => c o c' x hc hf⟩,
    fun ep x hKx hep hq => Quiet.reSet.1 (H.quiet ep x hKx hep hq), fun hS => (H.shape hS).same rfl,
    fun o ho h => (H.celKeep o ho h).same rfl, fun o ho h => (H.parKeep o ho h).same rfl,
    fun o ho => (H.celNew o ho).same rfl⟩

/-- A request that can be honoured about an atom looks at the whole noun only. -/
theorem looks_one_of_fill {m : Regs} {o : Nat} {sur : Sure LS} {n : Nat} {f : Form}
    (h : (fillReq m ⟨o, sur, A n, f⟩).isSome = true) : ∀ a ∈ HoonSet.toList sur.lok, a = 1 := by
  intro a ha
  have h' : (if (HoonSet.toList sur.lok).all (fun a => (slot? a (A n)).isSome) then fillNeed f sur.ned (A n) m
      else none).isSome = true := h
  by_cases hall : (HoonSet.toList sur.lok).all (fun a => (slot? a (A n)).isSome) = true
  · have h1 := List.all_eq_true.1 hall a ha
    cases a with
    | zero => rw [show slot? 0 (A n) = none from rfl] at h1; cases h1
    | succ a =>
      cases a with
      | zero => rfl
      | succ a => rw [slot?_cap (by omega)] at h1; simp [A] at h1
  · rw [if_neg hall] at h'; cases h'

set_option maxHeartbeats 1600000 in
/-- **The state half of (COLLAPSE), and the walk at every atom**, from the state `s3` after the head. -/
theorem collapse_post {s s3 s' : GenSf TM} {ned0 : Need} {lok : LS} {ents : List (LazyEnt LS)} {th : Nat}
    {Kh : List Pole} (region : List Nat) {r o : Nat}
    (hok : StOK s) (hG : GoalN s ⟨⟨ned0, lok⟩, ents⟩ (jmp0 th)) (hkeys : KeysOK (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS))
    (hnE : ∀ e ∈ ents, NormT e.sure.ned)
    (H : HeadOK s s3 th Kh) (hKl : noLax ned0 = true → Kh = [])
    (hKd : ∀ p ∈ Kh, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned0 ∧ d ≠ r)
    (ho : s.g.bo ≤ o ∨ o = th) (hob : ∃ b, HoonMap.get (unpM s3.g) o = some b ∧ b.par = [])
    (hos : HoonMap.get s3.soft o = none) (hr3 : r < s3.g.re) (hrn : s.g.re ≤ r ∨ r ∈ flattenNeed ned0)
    (hw : walkLazyS (collapseGateS r o) o ⟨⟨Need.this r, lok⟩, ents⟩ s3 = some ((), s'))
    (hfill : o = th → ∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩).isSome = true)
    (hsh : ∀ q ∈ entries (A 0) (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) whole, ShQ s q)
    (hKF : ∀ p ∈ Kh, ∀ x ∈ Opt.poleRegs p, s.g.re ≤ x ∨ x ∈ flattenNeed ned0)
    (hV : Total.VwTodo → Total.VwG s s3 ents th (flattenNeed ned0) ents o [r]) :
    PostN s s' ⟨⟨ned0, lok⟩, ents⟩ (jmp0 th) region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ ∧
      HoonMap.get s3.sofp o = none ∧
      ∀ n : Nat, ∃ K R, WkS s3.g.re (fun a => read r a = some (A n)) (fun x => x ≠ o) s3 s'
        (about (A n) o (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole) K R := by
  have hno : HoonMap.get s3.sofp o = none := H.ok.not_label (by obtain ⟨b, hb, _⟩ := hob; rw [hb]; rfl)
  have eL : lazyRegs (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) =
      flattenNeed ned0 ++ lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := rfl
  have eW : lazyRegs (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) =
      r :: lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := rfl
  have hndL := hG.nodup
  rw [eL] at hndL
  have hEin : ∀ x ∈ lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS), x ∈ lazyRegs (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) :=
    fun x hx => by rw [eL]; exact List.mem_append_right _ hx
  have hrE : r ∉ lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := by
    intro hx
    rcases hrn with h | h
    · have := hG.regs r (hEin r hx); omega
    · exact (List.nodup_append.1 hndL).2.2 r h r hx rfl
  have hc3 : HoonMap.get s3.g.cond r = none := by
    rw [H.cond]
    rcases hrn with h | h
    · exact cond_none_of_ge hok h
    · exact hG.ncond r (by rw [eL]; exact List.mem_append_left _ h)
  have hWP : ∀ n : Nat, WalkPre s3.g.re s3.g (about (A n) o (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole) := by
    intro n
    refine ⟨H.ok.nodrop, Nat.le_refl _, ?_, ?_, fun x e h => (H.ok.cond x e h).1, ?_⟩
    · rw [regsOf_about, eW]
      exact List.nodup_cons.2 ⟨hrE, (List.nodup_append.1 hndL).2.1⟩
    · intro x hx
      rw [regsOf_about, eW] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hr3
      · exact Nat.lt_of_lt_of_le (hG.regs x (hEin x hx)) H.re_le
    · intro x hx
      rw [regsOf_about, eW] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc3
      · rw [H.cond]; exact hG.ncond x (hEin x hx)
  have walk := fun n : Nat => collapse_walk s3.g.re r o n lok ents s3 s' hw ⟨hr3, hc3⟩ (hWP n) hkeys hno
  -- the pass of (HOME): the head, then the walk
  have hF : FamP s s' ⟨⟨ned0, lok⟩, ents⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) := by
    rintro ⟨hH, hGF, hPF⟩
    have hsure : ∀ x, (s.g.re ≤ x ∨ x ∈ flattenNeed ned0) → NoFam s x := fun x hx =>
      hx.elim (NoFam.of_ge hok) (fun h => hGF x (Or.inl h))
    obtain ⟨hH3, f3, k3⟩ := H.fam hH (fun p hp x hx => hsure x (hKF p hp x hx))
    have hent : ∀ e ∈ ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈
        entries (A 0) (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) whole := fun e he => List.mem_map.2 ⟨e, he, rfl⟩
    have pre : KernFamPre s3 ents :=
      ⟨fun e he x c hc => hG.own.ent _ (hent e he) x c (by rw [← H.soft]; exact hc),
        fun e he => by rw [H.soft]; exact EntAt.soft_none hok (hG.ent _ (hent e he)),
        fun e he hp => by
          have hp0 : HoonMap.get s.sofp e.o = none := by rw [← H.sofp]; exact hp
          have hb : e.o < s.g.bo := by
            rcases hG.ent _ (hent e he) with ⟨hb, _⟩ | hl
            · exact unpM_lt hok hb
            · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
              rw [hp0] at hl'; cases hl'
          exact ⟨Nat.lt_of_lt_of_le hb H.bo_le, fun y hy => k3.noFam (hGF y (Or.inr ⟨e, he, hp0, hy⟩))⟩,
        fun e he sp hp y hy => by
          have hp0 : HoonMap.get s.sofp e.o = some sp := by rw [← H.sofp]; exact hp
          obtain ⟨c, hc, hf⟩ := hPF e he sp hp0 y hy
          exact f3.grow sp.o c y hc hf⟩
    have hOo : Own s3 o ∨ ∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩).isSome = true :=
      ho.elim (fun h => Or.inl (fun x c hc => Own.of_ge hok h x c (by rw [← H.soft]; exact hc)))
        (fun h => Or.inr (hfill h))
    obtain ⟨hf, f, hrF⟩ := collapse_walk_fam hw H.ok hH3 ⟨hr3, hc3⟩ (k3.noFam (hsure r hrn)) (hWP 0) hkeys
      (hob.imp fun b hb => hb.1) hos hOo pre
    refine ⟨⟨hf, fun x hx => ?_, fun e he => by cases he⟩, f3.trans f H.re_le⟩
    rcases hx with hx | ⟨e, he, _⟩
    · have hx' : x ∈ [r] := hx
      rw [List.mem_singleton.1 hx']; exact hrF
    · cases he
  -- the pass of (NAMES): the head (`HeadOK.quiet`), then the walk (`collapse_walk_quiet`)
  have hNm : Names s s' (fun x => x ∈ lazyRegs (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS))
      (fun o => ∃ q ∈ entries (A 0) (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) whole, q.o = o) := by
    intro x ep hx hr hep hE0 hq
    have hent : ∀ e ∈ ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈
        entries (A 0) (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) whole := fun e he => List.mem_map.2 ⟨e, he, rfl⟩
    have hx0 : x ∉ flattenNeed ned0 := fun hm => hr (by rw [eL]; exact List.mem_append_left _ hm)
    have q3 : Quiet s3 ep x := H.quiet ep x (fun p hp hm => by
      rcases hKF p hp x hm with h | h
      · omega
      · exact hx0 h) hep hq
    have pre : KernPre0 s3 ents :=
      ⟨fun e he x c hc => hG.own.ent _ (hent e he) x c (by rw [← H.soft]; exact hc),
        fun e he => by rw [H.soft]; exact EntAt.soft_none hok (hG.ent _ (hent e he)),
        fun e he hp => by
          have hp0 : HoonMap.get s.sofp e.o = none := by rw [← H.sofp]; exact hp
          have hb : e.o < s.g.bo := by
            rcases hG.ent _ (hent e he) with ⟨hb, _⟩ | hl
            · exact unpM_lt hok hb
            · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
              rw [hp0] at hl'; cases hl'
          exact Nat.lt_of_lt_of_le hb H.bo_le⟩
    have hOo : Own s3 o ∨ ∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩).isSome = true :=
      ho.elim (fun h => Or.inl (fun x c hc => Own.of_ge hok h x c (by rw [← H.soft]; exact hc)))
        (fun h => Or.inr (hfill h))
    exact collapse_walk_quiet hw H.ok ⟨hr3, hc3⟩ (hWP 0) hkeys (hob.imp fun b hb => hb.1) hos hOo pre
      (Nat.lt_of_lt_of_le hx H.re_le) (fun e => by
        rcases hrn with h | h
        · omega
        · exact hx0 (e ▸ h))
      (fun e he hm => hr (mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, hent e he, hm⟩)))
      (Nat.lt_of_lt_of_le hep H.bo_le) (fun e he h => hE0 ⟨⟨e.o, e.sure, A 0, whole⟩, hent e he, h⟩) q3
  obtain ⟨⟨K, R, hwk, hNr, hRr, hK0⟩, _, hc'⟩ := walk 0
  have hs : NoDef s r := hrn.elim (NoDef.of_ge hok)
    (fun h => hG.once r (by rw [eL]; exact List.mem_append_left _ h))
  have h3 : NoDef s3 r := H.nodef r hs (fun p hp e => (hKd p hp r e).2 rfl)
  have hW : Total.VwG s3 s' ents o [r] [] o [r] :=
    Total.collapseWalk_vw H.ok hw ⟨hr3, hc3⟩ (hWP 0) hkeys hno hwk hNr hRr h3
      (fun e he hm => hrE (mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hm⟩)))
  refine ⟨PostN.ofHeadWalk region hok hG H hKl hKd ho hob hos hr3 hrn hwk hNr hRr hc'
    (fun e hne => hK0 (hfill e) hne) hsh hF hNm hnE hV hW, hno, fun n => ?_⟩
  obtain ⟨⟨K, R, hwk, _⟩, _⟩ := walk n
  exact ⟨K, R, hwk⟩

set_option maxHeartbeats 1600000 in
/-- **(COLLAPSE) where the sure part cannot be met by an atom** (a look below the top, or a sure part `%pair` or
`%both`; Hoon lines 6040 to 6046): the block handed back is a new block `bom`, and both sides crash with the trace
of the entry: the code at the block (`+crash-need` on the register, or the `bom`), the reference at the request. -/
theorem collapse_crash {s s3 s' : GenSf TM} {ned0 : Need} {lok : LS} {ents : List (LazyEnt LS)} {th : Nat}
    {Kh : List Pole} (region : List Nat) {r : Nat}
    (hok : StOK s) (hG : GoalN s ⟨⟨ned0, lok⟩, ents⟩ (jmp0 th)) (hkeys : KeysOK (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS))
    (hnE : ∀ e ∈ ents, NormT e.sure.ned)
    (H : HeadOK s s3 th Kh) (hKl : noLax ned0 = true → Kh = [])
    (hKd : ∀ p ∈ Kh, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned0 ∧ d ≠ r)
    (hr3 : r < s3.g.re) (hrn : s.g.re ≤ r ∨ r ∈ flattenNeed ned0)
    (hw : walkLazyS (collapseGateS r s3.g.bo) s3.g.bo ⟨⟨Need.this r, lok⟩, ents⟩
      (emitS s3 ⟨[], [], Termin.bom Option.none⟩) = some ((), s'))
    (hnone : ∀ (n : Nat) (m : Regs), fillReq m ⟨th, ⟨ned0, lok⟩, A n, whole⟩ = none)
    (hsh : ∀ q ∈ entries (A 0) (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) whole, ShQ s q)
    (hKF : ∀ p ∈ Kh, ∀ x ∈ Opt.poleRegs p, s.g.re ≤ x ∨ x ∈ flattenNeed ned0)
    (hV : Total.VwTodo → Total.VwG s (emitS s3 ⟨[], [], Termin.bom Option.none⟩) ents th (flattenNeed ned0)
      ents s3.g.bo [r]) :
    PostN s s' ⟨⟨ned0, lok⟩, ents⟩ (jmp0 th) region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 s3.g.bo⟩ ∧
    RecK s s' ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (f : Form) (rs : List Rider),
      WOld w s ((⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
      RidersApart (((⟨⟨ned0, lok⟩, ents⟩ : Lazy LS), A 0, whole) :: rs) →
      RunS (gul := gul) w s' (jmp0 s3.g.bo) (riders s3.g.bo ((ofSure ⟨Need.this r, HoonSet.empty⟩, A n, f) :: rs)) =
        RunS (gul := gul) w s (jmp0 th) (riders th (((⟨⟨ned0, lok⟩, ents⟩ : Lazy LS), A n, whole) :: rs)) := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) th = some bt := hbt
  have hth : th < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have HE := H.emitBom
  have hb3 : HoonMap.get (unpM (emitS s3 ⟨[], [], Termin.bom Option.none⟩).g) s3.g.bo =
      some ⟨[], [], Termin.bom Option.none⟩ := by rw [get_unpM_emitS]; exact if_pos rfl
  have hos3 : HoonMap.get (emitS s3 ⟨[], [], Termin.bom Option.none⟩).soft s3.g.bo = none :=
    H.ok.soft_none (Nat.le_refl _)
  obtain ⟨P, hno, walk⟩ := collapse_post region hok hG hkeys hnE HE hKl hKd (Or.inl H.bo_le) ⟨_, hb3, rfl⟩ hos3 hr3 hrn hw
    (fun e => absurd e (by have := H.bo_le; omega)) hsh hKF hV
  refine ⟨P, by obtain ⟨K, R, wk⟩ := walk 0; exact (RecK.of_eq HE.soft).trans wk.recK, ?_⟩
  intro σ w n f rs hW hN hRA
  obtain ⟨K, R, hwk⟩ := walk n
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  have hR : RunS (gul := gul) w s (jmp0 th) (riders th (((⟨⟨ned0, lok⟩, ents⟩ : Lazy LS), A n, whole) :: rs)) =
      some (Tone.two w.trace) := by
    refine RunS_entry_crash w th bt _ hbt hpar hG.th_soft ?_
    rw [riders_cons, about_eq, List.cons_append, List.cons_append,
      filter_cons_eq (⟨th, ⟨ned0, lok⟩, A n, whole⟩ : Req), fills_cons, hnone]
    rfl
  have hL : RunS (gul := gul) w s' (jmp0 s3.g.bo) (riders s3.g.bo ((ofSure ⟨Need.this r, HoonSet.empty⟩, A n, f) :: rs)) =
      some (Tone.two w.trace) := by
    refine RunS_front_bom w s3.g.bo ((K s3.g.bo).map (renPole (unproxy s'.g.cond))) Option.none _
      (by rw [hwk.unpM HE.ok, hb3]; rfl) P.th_soft ?_
    intro m2 hm2
    have hP : read r m2 = some (A n) := by
      rw [riders_cons] at hm2
      have e : about (A n) s3.g.bo (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) f =
          [⟨s3.g.bo, ⟨Need.this r, HoonSet.empty⟩, A n, f⟩] := rfl
      rw [e, List.cons_append, List.nil_append, List.cons_append,
        filter_cons_eq (⟨s3.g.bo, ⟨Need.this r, HoonSet.empty⟩, A n, f⟩ : Req)] at hm2
      refine fills_this_holds _ _ _ _ _ _ _ ?_ hm2
      intro q hq hx
      have hq' := (List.mem_filter.1 hq).1
      rcases List.mem_append.1 hq' with hq' | hq'
      · obtain ⟨r1, hr1, hin⟩ := riders_regs hq'
        have h1 := (hN r1.1 (List.mem_map.2 ⟨r1, hr1, rfl⟩)).1 r (hin r hx)
        rcases hrn with h | h
        · omega
        · exact hRl r1 hr1 r (mem_lazyRegs.2 (Or.inl h)) (hin r hx)
      · have h1 := (hW.frames q hq').2 r hx
        rcases hrn with h | h
        · have := h1.1; omega
        · exact h1.2 _ List.mem_cons_self (mem_lazyRegs.2 (Or.inl h))
    have sem := hwk.sem s3.g.bo hno w.O gul w.st w.trace m2 m2 (Agree.refl _ _) hP
    split at sem
    · obtain ⟨m3, hk⟩ := sem
      exact ⟨_, m3, hk, Or.inl rfl⟩
    · obtain ⟨m3, hk, _⟩ := sem
      exact ⟨_, m3, hk, Or.inr rfl⟩
  rw [hL, hR]

set_option maxHeartbeats 6400000 in
/-- **(COLLAPSE): the law of `+collapse-lazy-atom`** (Hoon line 6012; SPEC-CASES 8.1) **for every need.**  For a
goal `[%next laz th]` of the class (`GoalN`, with (ONCE)) whose need is not none-equivalent the arm hands back a
register `r` and a block `o`.  The state half: what a call toward the goal hands back (`PostN`), with the need
`[%this r]` at `o`.  The run half: for every ATOM `n`, the run of the new code from `o` with the request that `r`
holds `n` is the run of the old code from `th` with the requests of the need about `n`; the riders are honoured
at `o` on the one side and at `th` on the other.  Executed: row `collapseR` of harness H28 (the run half) and the
rows `c*` of harness H29 (the state half). -/
theorem collapse_lawS (s : GenSf TM) (laz : Lazy LS) (th r o : Nat) (s' : GenSf TM) (region : List Nat)
    (h : collapseLazyAtomLS ⟨laz, jmp0 th⟩ s = some (some (r, o), s')) (hok : StOK s)
    (hG : GoalN s laz (jmp0 th)) (hkeys : KeysOK laz) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q)
    (hnE : ∀ e ∈ laz.ents, NormT e.sure.ned) :
    PostN s s' laz (jmp0 th) region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ ∧ RecK s s' ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (f : Form) (rs : List Rider),
      WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, A n, f) :: rs)) =
        RunS (gul := gul) w s (jmp0 th) (riders th ((laz, A n, whole) :: rs)) := by
  obtain ⟨⟨ned0, lok⟩, ents⟩ := laz
  have h0 := h
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) th = some bt := hbt
  have hth : th < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft th = none := hG.th_soft
  have eL : lazyRegs (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) =
      flattenNeed ned0 ++ lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := rfl
  have hndL := hG.nodup
  rw [eL] at hndL
  have hnd0 : (flattenNeed ned0).Nodup := (List.nodup_append.1 hndL).1
  have hin0 : ∀ x ∈ flattenNeed ned0, x ∈ lazyRegs (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) :=
    fun x hx => by rw [eL]; exact List.mem_append_left _ hx
  have hlt0 : ∀ x ∈ flattenNeed ned0, x < s.g.re := fun x hx => hG.regs x (hin0 x hx)
  unfold collapseLazyAtomLS at h
  rw [if_neg (fun h => h rfl)] at h
  by_cases hne : noneEquivalentL (⟨⟨ned0, lok⟩, ents⟩ : Lazy LS) = true
  · rw [if_pos hne] at h
    have h' : some ((none : Option (Nat × Nat)), s) = some (some (r, o), s') := h
    cases h'
  rw [if_neg hne] at h
  obtain ⟨⟨nedSure, lop⟩, s1, e1, h1⟩ := bind_some h
  clear h
  obtain ⟨g1, e1', hs1⟩ := liftS_some e1
  subst hs1
  obtain ⟨u, s2, e2, h2⟩ := bind_some h1
  clear h1
  obtain ⟨g2, e2', hs2⟩ := liftS_some e2
  subst hs2
  obtain ⟨⟨r', o'⟩, s3, e3, h3⟩ := bind_some h2
  clear h2
  obtain ⟨sx, s4, eg, h4⟩ := bind_some h3
  clear h3
  have eg' : some (s3, s3) = some (sx, s4) := eg
  cases eg'
  have e1s : sureRequireLook (⟨ned0, lok⟩ : Sure LS) s.g = some ((nedSure, lop), g1) := e1'
  obtain ⟨hg1, hre1, hnd', hreg', hlopreg, hfit, _⟩ :=
    sureRequireLook_sem ⟨ned0, lok⟩ s.g g1 nedSure lop e1s hnd0 hlt0
  have hdst := sureRequireLook_dst ⟨ned0, lok⟩ s.g g1 nedSure lop e1s hnd0 hlt0
  -- the pass of (HOME): the ops of the looks name registers of the sure part and new registers
  have hFam : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, s.g.re ≤ x ∨ x ∈ flattenNeed ned0 := fun p hp x hx =>
    (hlopreg p hp x hx).elim Or.inr (fun h => Or.inl h.1)
  have hlopLax : noLax ned0 = true → lop = [] := by
    intro hl
    have e := e1s
    rw [sureRequireLook_eq] at e
    exact (lookFold_keep _ _ _ _ _ _ _ e hl).1
  have hd1 : g1.drop = false := by rw [hg1]; exact hok.nodrop
  have P1 : Prep (fun _ => []) s.g g1 := by rw [hg1]; exact Prep.re s.g _ hre1
  have e2s : addOps th lop g1 = some ((), g2) := e2'
  have P2 := prep_addOps g1 g2 th lop hd1 e2s
  have P12 : Prep (fun x => if x = th then lop else []) s.g g2 := by
    have hP := P1.trans P2
    exact ⟨fun o => by rw [hP.blocks o]; simp only [List.append_nil], hP.rest, hP.re_le⟩
  have hre2 : g1.re ≤ g2.re := P2.re_le
  have H2 : HeadOK s ⟨g2, s.soft, s.sofp⟩ th lop := HeadOK.prep hok P12 (fun p hp x hx => by
    rcases hlopreg p hp x hx with h | h
    · exact ⟨by have := hlt0 x h; have := P12.re_le; omega, hG.ncond x (hin0 x h)⟩
    · exact ⟨by omega, cond_none_of_ge hok h.1⟩)
    (by
      cases hl : noLax ned0 with
      | true => exact Or.inl (hlopLax hl)
      | false => exact Or.inr (hG.own.th hl)) hG.th_soft (OpsCel.of_noSplit (sureRequireLook_noSplit e1s))
    hG.cel.thC (sureRequireLook_once e1s hnd0 hlt0).1
    (DefFresh.of_either hok fun x hx => ((sureRequireLook_once e1s hnd0 hlt0).2 x hx).1.elim
      (fun h => Or.inr ⟨hG.once x (hin0 x h), hG.ncond x (hin0 x h)⟩) (fun h => Or.inl h.1))
  have hd2 : g2.drop = false := H2.ok.nodrop
  have hKdOf : ∀ r, (r ∈ flattenNeed nedSure ∨ s.g.re ≤ r) → ∀ p ∈ lop, ∀ d, Opt.aliasDst p = some d →
      d ∈ flattenNeed ned0 ∧ d ≠ r := by
    intro r hr p hp d hd
    obtain ⟨h1, h2⟩ := hdst p hp d hd
    refine ⟨h1, fun e => ?_⟩
    subst e
    rcases hr with h | h
    · exact h2 h
    · have := hlt0 d h1; omega
  have hrnOf : ∀ x ∈ flattenNeed nedSure, (s.g.re ≤ x ∨ x ∈ flattenNeed ned0) ∧ x < g2.re := by
    intro x hx
    rcases hreg' x hx with h | h
    · exact ⟨Or.inr h, by have := hlt0 x h; have := P12.re_le; omega⟩
    · exact ⟨Or.inl h.1, by omega⟩
  have hobOf : ∀ {s3 : GenSf TM} {Kh : List Pole}, HeadOK s s3 th Kh →
      ∃ b, HoonMap.get (unpM s3.g) th = some b ∧ b.par = [] := fun H => by
    rw [H.old th hth, hbt]; exact ⟨_, rfl, hpar⟩
  have fin : ∀ (Kh : List Pole), HeadOK s s3 th Kh →
      walkLazyS (collapseGateS r' o') o' ⟨⟨Need.this r', lok⟩, ents⟩ s3 = some ((), s') ∧ r' = r ∧ o' = o := by
    intro Kh H
    rw [if_neg (by show ¬ s3.g.drop = true; rw [H.ok.nodrop]; simp)] at h4
    obtain ⟨u2, s5, hw, hp⟩ := bind_some h4
    have hp' : some (some (r', o'), s5) = some (some (r, o), s') := hp
    cases hp'
    exact ⟨hw, rfl, rfl⟩
  have hnoneOf : (∀ (n : Nat) (m : Regs), (fillNeed whole nedSure (A n) m).isSome = false) →
      ∀ (n : Nat) (m : Regs), fillReq m ⟨th, ⟨ned0, lok⟩, A n, whole⟩ = none := by
    intro hf n m
    have e := hfit th whole whole (A n) m m
    rw [hf n m] at e
    cases hq : fillReq m ⟨th, ⟨ned0, lok⟩, A n, whole⟩ with
    | none => rfl
    | some x => rw [hq] at e; cases e
  have honesOf : (fillNeed whole nedSure (A 0) HoonMap.empty).isSome = true →
      ∀ a ∈ HoonSet.toList lok, a = 1 := by
    intro hf
    exact looks_one_of_fill (m := HoonMap.empty) (o := th) (sur := ⟨ned0, lok⟩) (n := 0) (f := whole)
      (by rw [← hfit th whole whole (A 0) HoonMap.empty HoonMap.empty]; exact hf)
  have hplain : (∀ a ∈ HoonSet.toList lok, a = 1) →
      some ((ned0, ([] : List Pole)), s.g) = some ((nedSure, lop), g1) := by
    intro hones
    have e := e1s
    rw [sureRequireLook_eq, lookFold_ones _ _ (fun a ha => hones a ((mem_looks a _).1 ha))] at e
    exact e
  cases nedSure with
  | this r0 =>
    have hones := honesOf rfl
    cases hplain hones
    obtain ⟨g3, e3', hs3⟩ := liftS_some e3
    subst hs3
    have e3'' : some ((r0, th), g2) = some ((r', o'), g3) := e3'
    cases e3''
    obtain ⟨hw, rfl, rfl⟩ := fin _ H2
    have CP := collapse_post region hok hG hkeys hnE H2 hlopLax (fun p hp => by cases hp) (Or.inr rfl) (hobOf H2) hso
      (hrnOf _ (by simp [flattenNeed])).2 (Or.inr (by simp [flattenNeed])) hw
      (fun _ m => by rw [fillReq_this_ones m _ _ _ _ hones]; rfl) hsh hFam
      (fun _ => by
        have hg2 := addOps_nil _ _ _ hok.nodrop e2s
        subst hg2
        exact Total.VwG.idV _ _ _ _)
    refine ⟨CP.1, by obtain ⟨K, R, wk⟩ := CP.2.2 0; exact (RecK.of_eq H2.soft).trans wk.recK, ?_⟩
    exact (collapse_law_this (gul := gul) _ _ _ _ _ _ _ _ h0 hok hG hkeys hones).2.2.2
  | none =>
    have hones := honesOf rfl
    cases hplain hones
    obtain ⟨g3, e3', hs3⟩ := liftS_some e3
    subst hs3
    have e3'' : some ((g2.re, th), ({ g2 with re := g2.re + 1 } : Gen TM)) = some ((r', o'), g3) := e3'
    cases e3''
    obtain ⟨hw, rfl, rfl⟩ := fin _ H2.re
    have CP := collapse_post region hok hG hkeys hnE H2.re hlopLax (fun p hp => by cases hp) (Or.inr rfl) (hobOf H2.re) hso
      (Nat.lt_succ_self _) (Or.inl P12.re_le) hw
      (fun _ m => by rw [fillReq_this_ones m _ _ _ _ hones]; rfl) hsh hFam
      (fun _ => by
        have hg2 := addOps_nil _ _ _ hok.nodrop e2s
        subst hg2
        exact Total.VwG.fresh (s := s) (s' := reS s) (g := []) (Y := [s.g.re]) rfl rfl rfl rfl
          (fun ents y b j hb hj r hr hm => by
            have h1 := Total.viewE_args_lt hok hb hj hr
            have h2 : r = s.g.re := List.mem_singleton.1 hm
            omega)
          (fun F o c hc q hq _ hm => by
            have h1 := unproxy_lt hok (hok.soft.req o c hc q hq).1
            have h2 : unproxy s.g.cond q.1 = s.g.re := List.mem_singleton.1 hm
            omega))
    refine ⟨CP.1, by obtain ⟨K, R, wk⟩ := CP.2.2 0; exact (RecK.of_eq H2.re.soft).trans wk.recK, ?_⟩
    exact (collapse_law_none (gul := gul) _ _ _ _ _ _ _ h0 hok hG hkeys hones).2.2.2
  | lax g0 r0 hh t =>
    have hones := honesOf rfl
    cases hplain hones
    have hg2 := addOps_nil _ _ _ hok.nodrop e2s
    subst hg2
    obtain ⟨g3x, e3', hs3⟩ := liftS_some e3
    subst hs3
    obtain ⟨u1, g3, h1', hh1⟩ := bindC_some e3'
    have e3'' : some ((r0, th), g3) = some ((r', o'), g3x) := hh1
    have hro : r0 = r' ∧ th = o' ∧ g3 = g3x := by cases e3''; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hr1, ho1, hg3⟩ := hro
    subst hr1; subst ho1; subst hg3
    have P3 := prep_addOps s.g g3 th _ hok.nodrop h1'
    have hKreg : ∀ p ∈ (laxWholeOps r0 g0 r0 hh t).tail, ∀ x ∈ Opt.poleRegs p,
        x ∈ flattenNeed (Need.lax g0 r0 hh t) := by
      intro p hp' x hx
      rcases regs_laxWhole r0 g0 r0 hh t p (List.mem_of_mem_tail hp') x hx with rfl | h
      · simp [flattenNeed]
      · exact h
    have eKd : opDsts (laxWholeOps r0 g0 r0 hh t).tail = g0 :: (flattenNeed hh ++ flattenNeed t) :=
      congrArg (fun l => g0 :: l) (opDsts_imms (fun _ => A 0) (flattenNeed hh ++ flattenNeed t))
    have hKin : ∀ x ∈ opDsts (laxWholeOps r0 g0 r0 hh t).tail, x ∈ flattenNeed (Need.lax g0 r0 hh t) :=
      fun x hx => by
        rw [eKd] at hx
        simp only [flattenNeed, List.mem_cons] at hx ⊢
        exact hx.elim Or.inl (fun h' => Or.inr (Or.inr h'))
    have H3 : HeadOK s ⟨g3, s.soft, s.sofp⟩ th (laxWholeOps r0 g0 r0 hh t).tail :=
      HeadOK.prep hok P3 (fun p hp x hx => ⟨by have := hlt0 x (hKreg p hp x hx); have := P3.re_le; omega,
        hG.ncond x (hin0 x (hKreg p hp x hx))⟩) (Or.inr (hG.own.th (by simp [noLax]))) hG.th_soft
        (OpsCel.of_noSplit (fun p hp => laxWholeOps_noSplit _ _ _ _ _ p (List.mem_of_mem_tail hp))) hG.cel.thC
        (by
          rw [eKd]
          have h2 : (g0 :: r0 :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd0
          simp only [List.nodup_cons, List.mem_cons, not_or] at h2 ⊢
          exact ⟨h2.1.2, h2.2.2⟩)
        (DefFresh.of_noDef fun x hx => ⟨hG.once x (hin0 x (hKin x hx)), hG.ncond x (hin0 x (hKin x hx))⟩)
    have hKd : ∀ p ∈ (laxWholeOps r0 g0 r0 hh t).tail, ∀ d, Opt.aliasDst p = some d →
        d ∈ flattenNeed (Need.lax g0 r0 hh t) ∧ d ≠ r0 := by
      intro p hp d hd
      have hp' : p ∈ Pole.imm (A 0) g0 :: (flattenNeed hh ++ flattenNeed t).map fun x => Pole.imm (A 0) x := hp
      have hnd2 : (g0 :: r0 :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd0
      rcases List.mem_cons.1 hp' with rfl | hp'
      · simp only [Opt.aliasDst, Option.some.injEq] at hd
        subst hd
        refine ⟨by simp [flattenNeed], fun e => ?_⟩
        rw [e] at hnd2
        simp at hnd2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp'
        simp only [Opt.aliasDst, Option.some.injEq] at hd
        subst hd
        refine ⟨by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hy), fun e => ?_⟩
        have h2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd2).2).1
        rw [e] at hy
        exact h2 hy
    obtain ⟨hw, rfl, rfl⟩ := fin _ H3
    have hr0 : r0 ∈ flattenNeed (Need.lax g0 r0 hh t) := by simp [flattenNeed]
    have CP := collapse_post region hok hG hkeys hnE H3 (fun hl => by simp [noLax] at hl) hKd (Or.inr rfl) (hobOf H3) hso
      (Nat.lt_of_lt_of_le (hlt0 _ hr0) P3.re_le) (Or.inr hr0) hw
      (fun _ m => by rw [fillReq_this_ones m _ _ _ _ hones]; rfl) hsh
      (fun p hp x hx => Or.inr (hKreg p hp x hx))
      (fun _ => Total.VwG.frontSureK hok P3 (Total.laxTail_opsV s.g.re g0 r0 hh t)
        (fun x hx => hG.ncond x (hin0 x hx)))
    refine ⟨CP.1, by obtain ⟨K, R, wk⟩ := CP.2.2 0; exact (RecK.of_eq H3.soft).trans wk.recK, ?_⟩
    intro σ w n f rs hW hN hRA hLA
    obtain ⟨hRl, hRt⟩ := List.pairwise_cons.1 hRA
    have eW : lazyRegs (⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS) =
        r0 :: lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := rfl
    have hsubW : ∀ x ∈ lazyRegs (⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS),
        x ∈ lazyRegs (⟨⟨Need.lax g0 r0 hh t, lok⟩, ents⟩ : Lazy LS) := by
      intro x hx
      rw [eW] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hin0 _ hr0
      · rw [eL]; exact List.mem_append_right _ hx
    have hrE : r0 ∉ lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) :=
      fun hx => (List.nodup_append.1 hndL).2.2 r0 hr0 r0 hx rfl
    have hG3 : GoalN ⟨g3, s.soft, s.sofp⟩ ⟨⟨Need.this r0, lok⟩, ents⟩ (jmp0 th) := by
      refine ⟨rfl, hobOf H3, hso, fun q hq => ?_, fun x hx => Nat.lt_of_lt_of_le (hG.regs x (hsubW x hx)) P3.re_le,
        ?_, fun x hx => by rw [H3.cond]; exact hG.ncond x (hsubW x hx), fun x hx => ?_,
        ⟨fun h => Bool.noConfusion (show true = false from h), fun q hq => hG.own.ent q hq⟩,
        ⟨H3.celKeep _ (unpM_lt hok (by
            obtain ⟨b, hb, _⟩ := hG.th_blk; exact Option.isSome_iff_exists.2 ⟨b, hb⟩)) hG.cel.thC,
          fun q hq => H3.celKeep _ ((hG.ent q hq).lt hok) (hG.cel.entC q hq),
          fun q hq => H3.parKeep _ ((hG.ent q hq).lt hok) (hG.cel.entP q hq)⟩⟩
      · refine (hG.ent q hq).imp (fun h => ⟨?_, h.2⟩) id
        have h1 := h.1
        rw [H3.old _ (unpM_lt hok h.1)]
        cases hx : HoonMap.get (unpM s.g) q.o with
        | none => rw [hx] at h1; cases h1
        | some b => rfl
      · rw [eW]; exact List.nodup_cons.2 ⟨hrE, (List.nodup_append.1 hndL).2.1⟩
      · refine H3.nodef x (hG.once x (hsubW x hx)) (fun p hp e => ?_)
        obtain ⟨d1, d2⟩ := hKd p hp x e
        rw [eW] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact d2 rfl
        · exact (List.nodup_append.1 hndL).2.2 x d1 x hx rfl
    have hW3 : WOld w ⟨g3, s.soft, s.sofp⟩ ((⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS) :: rs.map (·.1)) := by
      refine ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) P3.re_le, fun q hq =>
        ⟨Nat.lt_of_lt_of_le (hW.frames q hq).1 H3.bo_le, fun x hx =>
          ⟨Nat.lt_of_lt_of_le ((hW.frames q hq).2 x hx).1 P3.re_le, fun l hl => ?_⟩⟩, by wold_good⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · exact fun hm => ((hW.frames q hq).2 x hx).2 _ List.mem_cons_self (hsubW x hm)
      · exact ((hW.frames q hq).2 x hx).2 l (List.mem_cons_of_mem _ hl)
    have hN3 : NeedsOK ⟨g3, s.soft, s.sofp⟩ (rs.map (·.1)) :=
      fun l hl => ⟨fun x hx => Nat.lt_of_lt_of_le ((hN l hl).1 x hx) P3.re_le,
        fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) H3.bo_le⟩
    have hRA3 : RidersApart (((⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS), A 0, whole) :: rs) :=
      List.pairwise_cons.2 ⟨fun b hb x hx => hRl b hb x (hsubW x hx), hRt⟩
    have hlaw := collapse_walk_law (gul := gul) ⟨g3, s.soft, s.sofp⟩ th r0 lok ents _ rfl s' hw H3.ok hG3 hkeys
      (fun m => by rw [fillReq_this_ones m _ _ _ _ hones]; rfl)
    rw [riders_cons, riders_cons]
    refine (hlaw.2 w n f rs hW3 hN3 hRA3 hLA).trans ?_
    exact collapse_lax_front (gul := gul) hok hG P3 hones w n rs hW hN hRA
  | pair p q =>
    obtain ⟨r1, t1, h1, hh1⟩ := liftS_bind_some e3
    cases (re_eq _).symm.trans h1
    obtain ⟨o1, t2, h2', hh2⟩ := liftS_bind_some hh1
    cases (emit_eq (reS ⟨g2, s.soft, s.sofp⟩) _ hd2).symm.trans h2'
    have e3' : some ((g2.re, g2.bo), emitS (reS ⟨g2, s.soft, s.sofp⟩) ⟨[], [], Termin.bom Option.none⟩) =
        some ((r', o'), s3) := hh2
    cases e3'
    obtain ⟨hw, rfl, rfl⟩ := fin _ H2.re.emitBom
    have C := collapse_crash (gul := gul) (s3 := reS ⟨g2, s.soft, s.sofp⟩) region hok hG hkeys hnE H2.re hlopLax
      (hKdOf _ (Or.inr P12.re_le)) (Nat.lt_succ_self _) (Or.inl P12.re_le) hw (hnoneOf (fun _ _ => rfl)) hsh hFam
      (fun _ =>
        (Total.VwG.frontSureK (E := ents) hok P12 (Total.sureRequireLook_opsV e1s hnd0 hlt0)
          (fun x hx => hG.ncond x (hin0 x hx))).then
        (Total.VwG.emitBom (s1 := ⟨g2, s.soft, s.sofp⟩) (s0 := reS ⟨g2, s.soft, s.sofp⟩) (sr := [g2.re])
          rfl rfl rfl rfl rfl H2.re.ok
          (by have h : s.g.bo ≤ g2.bo := H2.bo_le; show g2.bo ≠ 0; omega)
          (fun e he => Nat.lt_of_lt_of_le
            ((hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt hok) H2.bo_le))
        H2.bo_le H2.re_le (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun l _ hl => hl)
        (fun x hx => by
          rcases Total.mem_sideRegs.1 hx with h | h
          · exact (hrnOf x h).1.imp id (fun h' => Total.mem_sideRegs.2 (Or.inl h'))
          · exact Or.inr (Total.mem_sideRegs.2 (Or.inr h))))
    exact ⟨C.1, C.2.1, fun w n f rs hW hN hRA _ => C.2.2 w n f rs hW hN hRA⟩
  | both r0 p q =>
    obtain ⟨o1, t2, h2', hh2⟩ := liftS_bind_some e3
    cases (emit_eq (⟨g2, s.soft, s.sofp⟩ : GenSf TM) _ hd2).symm.trans h2'
    have e3' : some ((r0, g2.bo), emitS (⟨g2, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.bom Option.none⟩) =
        some ((r', o'), s3) := hh2
    have hro : r0 = r' ∧ g2.bo = o' ∧ emitS (⟨g2, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.bom Option.none⟩ = s3 := by
      cases e3'; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hr1, ho1, hs3⟩ := hro
    subst hr1; subst ho1; subst hs3
    obtain ⟨hw, rfl, rfl⟩ := fin _ H2.emitBom
    have hr0 : r0 ∈ flattenNeed (Need.both r0 p q) := by simp [flattenNeed]
    have C := collapse_crash (gul := gul) (s3 := ⟨g2, s.soft, s.sofp⟩) region hok hG hkeys hnE H2 hlopLax
      (hKdOf _ (Or.inl hr0)) (hrnOf _ hr0).2 (hrnOf _ hr0).1 hw (hnoneOf (fun _ _ => rfl)) hsh hFam
      (fun _ =>
        (Total.VwG.frontSureK (E := ents) hok P12 (Total.sureRequireLook_opsV e1s hnd0 hlt0)
          (fun x hx => hG.ncond x (hin0 x hx))).then
        (Total.VwG.emitBom (s1 := ⟨g2, s.soft, s.sofp⟩) (s0 := ⟨g2, s.soft, s.sofp⟩) (sr := [r0])
          rfl rfl rfl rfl rfl H2.ok
          (by have h : s.g.bo ≤ g2.bo := H2.bo_le; show g2.bo ≠ 0; omega)
          (fun e he => Nat.lt_of_lt_of_le
            ((hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt hok) H2.bo_le))
        H2.bo_le H2.re_le (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun l _ hl => hl)
        (fun x hx => by
          rcases Total.mem_sideRegs.1 hx with h | h
          · exact (hrnOf x h).1.imp id (fun h' => Total.mem_sideRegs.2 (Or.inl h'))
          · exact Or.inr (Total.mem_sideRegs.2 (Or.inr h))))
    exact ⟨C.1, C.2.1, fun w n f rs hW hN hRA _ => C.2.2 w n f rs hW hN hRA⟩

end Formalization.SkaModel.RunSpec
