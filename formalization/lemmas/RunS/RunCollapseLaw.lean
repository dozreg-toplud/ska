import lemmas.RunS.RunCollapse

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
  nodef : ∀ x, NoDef s x → (∀ p ∈ Kh, Opt.aliasDst p ≠ some x) → NoDef s3 x

/-- Ops in front of the target, on registers that are no proxies. -/
theorem HeadOK.prep {s : GenSf TM} (hok : StOK s) {th : Nat} {Kh : List Pole} {gp : Gen TM}
    (hp : Prep (fun x => if x = th then Kh else []) s.g gp)
    (hK : ∀ p ∈ Kh, ∀ x ∈ Opt.poleRegs p, x < gp.re ∧ HoonMap.get s.g.cond x = none) :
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
  refine ⟨StOK_prep hok hp (fun o p hp' x hx => (hK1 o p hp' x hx).1), rfl, rfl, by rw [hp.rest], by rw [hp.rest],
    Nat.le_of_eq hbo.symm, hp.re_le, fun x _ => hU x, Jmps.prepU rfl _ hU, fun x hx hd => ?_⟩
  refine hx.prepU rfl _ hU (fun o p hp' d hd' e => ?_)
  have hp'' : p ∈ (if o = th then Kh else []) := hp'
  by_cases ho : o = th
  · rw [if_pos ho] at hp''
    exact hd p hp'' (by rw [hd', e])
  · rw [if_neg ho] at hp''; cases hp''

/-- One more block `bom`. -/
theorem HeadOK.emitBom {s s3 : GenSf TM} {th : Nat} {Kh : List Pole} (H : HeadOK s s3 th Kh) :
    HeadOK s (emitS s3 ⟨[], [], Termin.bom Option.none⟩) th Kh := by
  refine ⟨StOK_emit H.ok _ (fun t ht => by simp [finTargets] at ht) (fun x hx => by simp [Opt.blockDefs] at hx)
    (fun x hx => by simp [Opt.finRegs] at hx) (fun t ht => by simp [finTargets] at ht), H.soft, H.sofp, H.cond,
    H.tags, Nat.le_succ_of_le H.bo_le, H.re_le, fun x hx => ?_,
    fun t ht hn h => (H.jumps t ht hn h).emit _ (by simp [finTargets]),
    fun x hx hd => (H.nodef x hx hd).emit _ (fun d hd' => by simp [Opt.blockDefs] at hd')⟩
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
    (hK0 : o = th → (∀ e ∈ laz.ents, e.o ≠ o) → K o = []) :
    PostN s s' laz (jmp0 th) region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ := by
  have hno : HoonMap.get s3.sofp o = none := H.ok.not_label (by obtain ⟨b, hb, _⟩ := hob; rw [hb]; rfl)
  have hunp := hwk.unpM H.ok
  have hLo : ∀ x, x ≠ o → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
      (about (A 0) o (⟨⟨Need.this r, laz.sure.lok⟩, laz.ents⟩ : Lazy LS) whole).filter (·.o == x) = [] := by
    intro x hx hq
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
    exact filter_o_nil hq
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
  exact
    { ok := hwk.ok H.ok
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
        (fun _ _ h => h.elim) }

end Formalization.SkaModel.RunSpec
