import lemmas.RunS.RunMeetLax
import lemmas.RunS.RunSixNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The walk of `+lerf` (track RN1, 2026-12-15)

`+lerf` (Hoon line 4896) walks the entries of a lazy need.  At the block of an entry its gate (line 4909) takes the
need of the entry with its looks (`+sure-require-look`), puts the ops of the looks in front of the block and then
`+meet`s the need from the one need `l` of the noun.  So the block gets a new content that leads to its old
content, and the request of the entry is honoured by code.

* `lookPath_lax`, `lookFold_lax`, `sureRequireLook_lax`: `+sure-require-look` puts no pair into a `%lax` part.
* `step_reN`: a state with a greater counter of registers, as a `Step`.
* `GPre`, `GSem`, `lerfGate_law`: **the gate at one entry**.  For every noun `v` and store `ml` in which `l`
  holds `v` there is a form `fe` such that, in every code that holds the new blocks, on stores that agree below
  `N` and with the registers of `l` as in `ml`: where the request of the entry in the form `fe` fails the new
  content crashes with the trace, and where it gives a store the new content leads to the old content on a store
  that agrees with it below `N`.
* `WPre`, `lerfWalk_law`: **the walk over the entries**, which are at different blocks: a `Step` that changes
  the blocks of the entries only, and a form for each block.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `+sure-require-look` and (LAXIN) -/

/-- One looked-at axis puts no pair into a `%lax` part. -/
theorem lookPath_lax : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → laxIn false n = true →
    laxIn false n' = true
  | axe, hax, n, lop, g, g', n', lop', h => by
    intro hl
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl
      | this r => cases h; exact hl
      | pair p q => cases h; exact hl
      | both r p q => cases h; exact hl
      | lax g0 r p q => cases h; exact hl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hlx : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hlx
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        exact lookPath_lax axe hax (Need.this g.re) _ _ g' n' lop' h' rfl
      · have hnl : n.isLax = false := by simpa using hlx
        rw [lookPath_step n hnl axe h1] at h
        have hparts : laxIn false (split3 n).2.1 = true ∧ laxIn false (split3 n).2.2 = true := by
          cases n <;> simp_all [split3, laxIn, Need.isLax]
        have hw : ∀ (o : Option Nat) (x t : Need), laxIn false x = true → laxIn false t = true →
            laxIn false (wrapN o (Need.pair x t)) = true := by
          intro o x t hx ht; cases o <;> simp [wrapN, laxIn, hx, ht]
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨hne, _⟩ := lookPath_fits (mas axe) hm _ lop g g1 x lop1 hx
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons]
          exact hw _ _ _ (lookPath_lax (mas axe) hm _ lop g g1 x lop1 hx hparts.1) hparts.2
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨hne, _⟩ := lookPath_fits (mas axe) hm _ lop g g1 x lop1 hx
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons]
          exact hw _ _ _ hparts.1 (lookPath_lax (mas axe) hm _ lop g g1 x lop1 hx hparts.2)
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem lookFold_lax : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → laxIn false n = true → laxIn false n' = true
  | [], n, lop, g, g', n', lop', h => by cases h; exact id
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    intro hl
    refine lookFold_lax l n1 lop1 g1 g' n' lop' h ?_
    unfold lookStep at hs
    by_cases ha1 : a = 1
    · subst ha1
      simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      exact hl
    · by_cases ha0 : a = 0
      · simp [ha0] at hs
      · simp only [ha1, ha0, if_false] at hs
        exact lookPath_lax a (by omega) n lop g g1 n1 lop1 hs hl

/-- **`+sure-require-look` keeps (LAXIN)**: the need with its looks has no pair inside a `%lax` part. -/
theorem sureRequireLook_lax (sur : Sure LS) (g g' : Gen TM) (ned' : Need) (lop : List Pole)
    (h : sureRequireLook sur g = some ((ned', lop), g')) (hl : laxIn false sur.ned = true) :
    laxIn false ned' = true := by
  rw [sureRequireLook_eq] at h
  exact lookFold_lax _ _ _ g g' ned' lop h hl

/-! ## 2. The gate at one entry -/

/-- A state with a greater counter of registers. -/
theorem step_reN (g : Gen TM) (hd : g.drop = false) (n : Nat) (hn : g.re ≤ n) (T : Nat → Prop)
    (Tg : List Nat → Prop) : Step g { g with re := n } T Tg :=
  ⟨hd, hn, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ _ _ => rfl,
    fun _ b h => ⟨b, h, rfl⟩, fun s e hs _ => by
      subst e; exact StOK_prep hs (Prep.re s.g n hn) (fun _ p hp => by cases hp) (NoPl.nil _), fun _ _ h => h,
    fun s e hg hs => by subst e; exact EJ.same (hg.elt hs) _ rfl rfl,
    fun _ s s' e e' es _ hS => hS.same (by rw [e', e]) (es := es),
    fun _ s s' e e' => CelKeep.same (by rw [e', e]),
    fun _ s s' e e' => ParKeep.same (by rw [e', e]),
    fun hg s s' _ e' _ => celN_same (g' := { g with re := n }) hg rfl s s' e'⟩

/-- What the gate of `+lerf` may assume at the block `x` of an entry with the sure part `sur`: a well formed
state that holds `x`; the registers of `l` at or above `N` and in the state; those of the entry below `N`, none
twice, none a proxy; and no pair inside a `%lax` part of the entry's need. -/
structure GPre (N : Nat) (l : Need) (g : Gen TM) (x : Nat) (sur : Sure LS) : Prop where
  ok : GOK g
  ho : x < g.bo
  hN : N ≤ g.re
  lreg : ∀ y ∈ flattenNeed l, N ≤ y ∧ y < g.re
  sreg : ∀ y ∈ flattenNeed sur.ned, y < N ∧ HoonMap.get g.cond y = none
  nodup : (flattenNeed sur.ned).Nodup
  lax : laxIn false sur.ned = true
  /-- (since 2026-12-23, track W: `MPre.lnc`) the registers of `l` are no proxies -/
  lnc : ∀ y ∈ flattenNeed l, HoonMap.get g.cond y = none
  /-- (run 47, for the field `once` of `BlkShape`) no block defines a register of the entry's need -/
  snd : ∀ y ∈ flattenNeed sur.ned, NoDB g y

/-- **What the gate means at the block `x`**, for the noun `v` held by `l` in `ml`, with the form `fe` of the
entry's request. -/
def GSem (N : Nat) (l : Need) (v : Noun) (ml : Regs) (g g' : Gen TM) (x : Nat) (sur : Sure LS) (fe : Form) : Prop :=
  ∀ b, HoonMap.get (unpM g) x = some b → ∃ b', HoonMap.get (unpM g') x = some b' ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (Xh : Hook σ) (rq : List Req), Ext g g' bl Xh rq →
      ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' → Pin l ml a' →
        match fillReq a ⟨x, sur, v, fe⟩ with
        | none => Crash O scry bl Xh rq b' st tr a'
        | some a3 => ∃ a3', Path O scry bl Xh rq st tr b' a' b a3' ∧ Agree N a3 a3' ∧ Pin l ml a3'

/-- **The law of the gate of `+lerf`** at a block that is no soft label. -/
theorem lerfGate_law {N : Nat} {l : Need} {g g' : Gen TM} {x : Nat} {sur : Sure LS}
    (h : lerfGate l x sur g = some ((), g')) (pre : GPre N l g x sur) :
    Step g g' (· = x) (fun tag => HoonMap.get g.tags x = some tag) ∧
    (∀ v ml, Holds l v ml → ∃ fe, GSem N l v ml g g' x sur fe) ∧
    DefsG g g' (fun y => y ∈ flattenNeed sur.ned) ∧
    UseG g g' x (fun y => y ∈ flattenNeed l ∨ y ∈ flattenNeed sur.ned) := by
  unfold lerfGate at h
  obtain ⟨⟨t, lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hd := pre.ok.nodrop
  have hN := pre.hN
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, hfit, X, hX, hsem⟩ := sureRequireLook_sem sur g g1 t lop h1 pre.nodup
    (fun y hy => Nat.lt_of_lt_of_le (pre.sreg y hy).1 pre.hN)
  have s1 : Step g g1 (· = x) (fun tag => HoonMap.get g.tags x = some tag) := by
    rw [hg1]; exact step_reN g hd _ hre1 _ _
  have ok1 : GOK g1 := s1.ok pre.ok
  have hU1 : unpM g1 = unpM g := by rw [hg1]; rfl
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have ht1 : g1.tags = g.tags := by rw [hg1]
  have hb1 : g1.bo = g.bo := by rw [hg1]
  have hreg1 : ∀ y, y ∈ flattenNeed sur.ned ∨ (g.re ≤ y ∧ y < g1.re) →
      y < g1.re ∧ HoonMap.get g1.cond y = none ∧ y ∉ flattenNeed l := by
    intro y hy
    rcases hy with hy | hy
    · have := pre.sreg y hy
      exact ⟨by omega, by rw [hc1]; exact this.2, fun hl => by have := (pre.lreg y hl).1; omega⟩
    · exact ⟨hy.2, by rw [hc1]; exact pre.ok.cond_none hy.1, fun hl => by have := (pre.lreg y hl).2; omega⟩
  have hfits : ∀ (v : Noun) (f : Form) (a : Regs), (fillReq a ⟨x, sur, v, f⟩).isSome = fits t v := fun v f a => by
    rw [← hfit x f f v a a, fillNeed_isSome]
  by_cases hne : t = Need.none
  · rw [if_pos hne] at h
    obtain ⟨_, hgg⟩ := pureC_some h
    subst hgg
    subst hne
    have hl := sureRequireLook_none sur g g1 lop h1
    subst hl
    have U0 := UseG.refl pre.ok x (fun y => y ∈ flattenNeed l ∨ y ∈ flattenNeed sur.ned)
    refine ⟨s1, fun v ml hh => ⟨whole, ?_⟩, fun y _ _ hy => by rw [hg1]; exact hy,
      ⟨fun y b' hy hb' z hz => U0.new y b' hy (by rw [← hU1]; exact hb') z hz,
        fun k e hk => Or.inl (by rw [← hc1]; exact hk),
        fun y b' hy hb' z hz => U0.par y b' hy (by rw [← hU1]; exact hb') z hz⟩⟩
    intro b hb
    refine ⟨b, by rw [hU1]; exact hb, ?_⟩
    intro σ O scry bl Xh rq _ st tr a a' hA hp
    have hs := hsem N hN x whole v a a' hA
    rw [hX rfl, turnF_nil, fillNeed_none] at hs
    cases e : fillReq a ⟨x, sur, v, whole⟩ with
    | none => rw [e] at hs; exact hs.elim
    | some a3 =>
      rw [e] at hs
      exact ⟨a', Path.refl O scry bl Xh rq st tr b a', hs, hp⟩
  · rw [if_neg hne] at h
    obtain ⟨u, g2, ha, hm⟩ := bindC_some h
    have hLo := sureRequireLook_once h1 pre.nodup (fun y hy => Nat.lt_of_lt_of_le (pre.sreg y hy).1 pre.hN)
    obtain ⟨s2, hc2, hre2, hbo2, hu2⟩ := step_addOps (Tg := fun tag => HoonMap.get g.tags x = some tag) ha ok1
      (fun p hp y hy => (hreg1 y (hlreg p hp y hy)).1)
      (OpsCel.of_noSplit (sureRequireLook_noSplit h1))
      (fun d hd => by
        obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
        exact (hreg1 d (hlreg p hp d (aliasDst_mem hpd))).2.1)
      hLo.1
      (fun r hr o b hb => by
        rw [hg1] at hb
        rcases (hLo.2 r hr).1 with h' | h'
        · exact (pre.snd r h').fresh (pre.sreg r h').2 o b hb
        · exact pre.ok.fresh_ge h'.1 o b hb)
    have ok2 : GOK g2 := s2.ok ok1
    have UA : UseG g g2 x (fun y => y ∈ flattenNeed l ∨ y ∈ flattenNeed sur.ned) :=
      useG_leaf (g2 := g1) pre.ok ok2 (by rw [hc1]; exact hg1) ha (fun b hb => hu2 b (by rw [hU1]; exact hb)) hc2
        (fun k e hk => Or.inl (by rw [← hc1]; exact hk))
        (fun p hp y hy => by
          rw [unproxy_fix (hreg1 y (hlreg p hp y hy)).2.1]
          exact (hlreg p hp y hy).elim (fun h' => Or.inr (Or.inr h')) (fun h' => Or.inl h'.1))
    have hlfix : lop.map (renPole (unproxy g1.cond)) = lop := by
      refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
      exact renPole_id _ p fun y hy => unproxy_fix (hreg1 y (hlreg p hp y hy)).2.1
    rw [hlfix] at hu2
    have ht2 : HoonMap.get g2.tags x = HoonMap.get g.tags x := by
      rw [s2.tags x (by rw [hb1]; exact pre.ho), ht1]
    have mpre : MPre x g2 l t :=
      ⟨ok2, by rw [hbo2, hb1]; exact pre.ho,
        fun y hy => by rw [hre2]; have := (pre.lreg y hy).2; omega,
        fun y hy => by rw [hre2, hc2]; exact ⟨(hreg1 y (hreg' y hy)).1, (hreg1 y (hreg' y hy)).2.1⟩,
        hnd', fun y hy hy' => (hreg1 y (hreg' y hy')).2.2 hy,
        sureRequireLook_lax sur g g1 t lop h1 pre.lax,
        fun y hy => by rw [hc2, hc1]; exact pre.lnc y hy,
        fun y hy => by
          have h0 : NoDB g y := (hreg' y hy).elim (pre.snd y) (fun h' => pre.ok.noDB_ge h'.1)
          have h1' : NoDB g1 y := by rw [hg1]; exact h0
          refine noDB_addOps ha ok1.nodrop h1' (fun p hp d hd e => ?_)
          have hdm : d ∈ opDsts lop := List.mem_filterMap.2 ⟨p, hp, hd⟩
          rw [unproxy_fix (hreg1 d (hlreg p hp d (aliasDst_mem hd))).2.1] at e
          exact (hLo.2 d hdm).2 (e ▸ hy)⟩
    obtain ⟨s3, S3, D3, U3⟩ := meet_law x l t g2 g' hm mpre
    have DF : DefsG g g' (fun y => y ∈ flattenNeed sur.ned) := fun y hy hn hN =>
      D3 y (by rw [hre2]; omega) (fun ht => (hreg' y ht).elim hn (fun h' => by omega))
        (defsG_addOps ha ok1.nodrop g.re (fun y => y ∈ flattenNeed sur.ned) (fun p hp d hd => by
          have hd' := hlreg p hp d (aliasDst_mem hd)
          rw [unproxy_fix (hreg1 d hd').2.1]
          exact hd'.elim Or.inr (fun h' => Or.inl h'.1)) y hy hn (by rw [hg1]; exact hN))
    have s3' : Step g2 g' (· = x) (fun tag => HoonMap.get g.tags x = some tag) :=
      s3.mono (fun _ _ h => h) (fun tg h => by rw [← ht2]; exact h)
    refine ⟨(s1.trans s2 (fun _ _ h => h)).trans s3' (fun _ _ h => h), fun v ml hh => ?_, DF,
      UseG.trans pre.ok UA (s1.trans s2 (fun _ _ h => h)).toU U3 s3.toU (Or.inl rfl) (fun y hy => by
        rcases hy with h' | h'
        · exact Or.inr (Or.inl h')
        · exact (hreg' y h').elim (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inl h2.1))⟩
    obtain ⟨tv, sem⟩ := S3 v ml hh
    refine ⟨turnF (formTv tv) X, ?_⟩
    intro b hb
    have hb1' : HoonMap.get (unpM g1) x = some b := by rw [hU1]; exact hb
    obtain ⟨b', hb', R⟩ := sem _ (hu2 b hb1')
    refine ⟨b', hb', ?_⟩
    intro σ O scry bl Xh rq hE st tr a a' hA hp
    have hE2 : Ext g2 g' bl Xh rq := fun y hy hy' => hE y (by rw [← hb1, ← hbo2]; exact hy) hy'
    have R' := R O scry bl Xh rq hE2 st tr a' hp
    have hfs := hfits v (turnF (formTv tv) X) a
    cases e : fillReq a ⟨x, sur, v, turnF (formTv tv) X⟩ with
    | none =>
      rw [e] at hfs
      exact R'.2 (fun hf => by rw [hf] at hfs; cases hfs)
    | some a3 =>
      rw [e] at hfs
      obtain ⟨m3, P3, hgood⟩ := R'.1 hfs.symm
      obtain ⟨a1, e1, hv1, hf1⟩ := good_fill hgood.1 hnd' hgood.2.1 a'
      have hA13 : Agree g2.re a1 m3 := fun y hy => by
        by_cases hyt : y ∈ flattenNeed t
        · rw [hgood.2.1 y hyt, hv1 y hyt]
        · rw [hgood.2.2 y hy hyt, hf1 y hyt]
      have hs := hsem N hN x (formTv tv) v a a' hA
      rw [e, e1] at hs
      obtain ⟨a4, e4, hA4⟩ := FRel.some_left hs
      have e4' : lopS lop a1 = some a4 := e4
      have hl := lopS_agree lop a1 m3 hA13 (fun p hp y hy => by rw [hre2]; exact (hreg1 y (hlreg p hp y hy)).1)
      rw [e4'] at hl
      obtain ⟨m4, em4, hA44⟩ := FRel.some_left hl
      have hrun := runOps_lopS O scry st tr lop m3 m4 em4
      obtain ⟨par, body, fin⟩ := b
      refine ⟨m4, P3.trans (Path.ops bl Xh rq par body fin hrun), ?_, ?_⟩
      · exact Agree.trans hA4 (hA44.le (by rw [hre2]; omega))
      · intro y hy
        have hyl := pre.lreg y hy
        rw [lopS_get lop m3 m4 em4 y (fun p hp hin => (hreg1 y (hlreg p hp y hin)).2.2 hy),
          hgood.2.2 y (by rw [hre2]; omega) (fun hin => (hreg1 y (hreg' y hin)).2.2 hy)]
        exact hp y hy

/-! ## 3. The walk over the entries -/

/-- What the walk of `+lerf` may assume of the entries: they are at different blocks of the state, and the gate
may run at each (`GPre`). -/
structure WPre (N : Nat) (l : Need) (g : Gen TM) (ents : List (LazyEnt LS)) : Prop where
  ok : GOK g
  hN : N ≤ g.re
  lreg : ∀ y ∈ flattenNeed l, N ≤ y ∧ y < g.re
  keys : (ents.map (fun e => e.o)).Nodup
  ho : ∀ e ∈ ents, e.o < g.bo
  sreg : ∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, y < N ∧ HoonMap.get g.cond y = none
  nodup : ∀ e ∈ ents, (flattenNeed e.sure.ned).Nodup
  lax : ∀ e ∈ ents, laxIn false e.sure.ned = true
  /-- (since 2026-12-23, track W: `MPre.lnc`) the registers of `l` are no proxies -/
  lnc : ∀ y ∈ flattenNeed l, HoonMap.get g.cond y = none
  /-- (run 47, for the field `once` of `BlkShape`) no block defines a register of the need of an entry -/
  snd : ∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, NoDB g y
  /-- (run 47) no register is in the needs of two entries -/
  apart : ents.Pairwise (fun a b => ∀ y ∈ flattenNeed a.sure.ned, y ∉ flattenNeed b.sure.ned)

/-- The gate may run at the first entry. -/
theorem WPre.head {N : Nat} {l : Need} {g : Gen TM} {e : LazyEnt LS} {rest : List (LazyEnt LS)}
    (pre : WPre N l g (e :: rest)) : GPre N l g e.o e.sure :=
  ⟨pre.ok, pre.ho e (by simp), pre.hN, pre.lreg, pre.sreg e (by simp), pre.nodup e (by simp),
    pre.lax e (by simp), pre.lnc, pre.snd e (by simp)⟩

/-- After the gate at the first entry the walk may go on: the gate defines registers of the first entry's need
and new ones only (`DefsG`), and the needs of the entries share no register. -/
theorem WPre.tail {N : Nat} {l : Need} {g g1 : Gen TM} {e : LazyEnt LS} {rest : List (LazyEnt LS)}
    (pre : WPre N l g (e :: rest)) (hg : lerfGate l e.o e.sure g = some ((), g1)) : WPre N l g1 rest := by
  obtain ⟨_, hkr⟩ := List.nodup_cons.1 pre.keys
  obtain ⟨hap, hpr⟩ := List.pairwise_cons.1 pre.apart
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨s1, _, D1, _⟩ := lerfGate_law hg pre.head
  exact ⟨s1.ok pre.ok, Nat.le_trans pre.hN s1.re_le,
    fun y hy => ⟨(pre.lreg y hy).1, Nat.lt_of_lt_of_le (pre.lreg y hy).2 s1.re_le⟩, hkr,
    fun e' he' => Nat.lt_of_lt_of_le (pre.ho e' (by simp [he'])) s1.bo_le,
    fun e' he' y hy => by
      have := pre.sreg e' (by simp [he']) y hy
      refine ⟨this.1, ?_⟩
      rw [s1.cond_old y (Nat.lt_of_lt_of_le this.1 pre.hN)]; exact this.2,
    fun e' he' => pre.nodup e' (by simp [he']), fun e' he' => pre.lax e' (by simp [he']),
    fun y hy => by rw [s1.cond_old y (pre.lreg y hy).2]; exact pre.lnc y hy,
    fun e' he' y hy => D1 y (Nat.lt_of_lt_of_le (pre.sreg e' (by simp [he']) y hy).1 pre.hN)
      (fun hin => hap e' he' y hin hy) (pre.snd e' (by simp [he']) y hy), hpr⟩

/-- **The law of the walk of `+lerf` over the entries.**  The state takes a `Step` that changes the blocks of
the entries only.  For every noun `v` and store `ml` in which `l` holds `v` there is a form for each block such
that the gate's law holds at every entry, in every code that holds the blocks that the walk made. -/
theorem lerfWalk_law {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (g g' : Gen TM),
    walkEnts (lerfGate l) ents g = some ((), g') → WPre N l g ents →
    Step g g' (fun x => ∃ e ∈ ents, e.o = x) (fun tag => ∃ e ∈ ents, HoonMap.get g.tags e.o = some tag) ∧
    (∀ v ml, Holds l v ml → ∃ F : Nat → Form, ∀ e ∈ ents, GSem N l v ml g g' e.o e.sure (F e.o)) ∧
    DefsG g g' (fun y => ∃ e ∈ ents, y ∈ flattenNeed e.sure.ned)
  | [], g, g', h, pre => by
    obtain ⟨_, hgg⟩ := pureC_some h
    subst hgg
    exact ⟨Step.refl g pre.ok.nodrop _ _, fun v ml _ => ⟨fun _ => whole, fun e he => by cases he⟩,
      DefsG.refl _ _⟩
  | e :: rest, g, g', h, pre => by
    obtain ⟨u, g1, hg, hw⟩ := bindC_some h
    obtain ⟨hko, hkr⟩ := List.nodup_cons.1 pre.keys
    have gpre : GPre N l g e.o e.sure := pre.head
    obtain ⟨s1, S1, D1, _⟩ := lerfGate_law hg gpre
    have ok1 : GOK g1 := s1.ok pre.ok
    have wpre : WPre N l g1 rest := pre.tail hg
    obtain ⟨s2, S2, D2⟩ := lerfWalk_law rest g1 g' hw wpre
    have hne : ∀ e' ∈ rest, e'.o ≠ e.o := fun e' he' heq =>
      hko (List.mem_map.2 ⟨e', he', heq⟩)
    have s1' : Step g g1 (fun x => ∃ e' ∈ e :: rest, e'.o = x)
        (fun tag => ∃ e' ∈ e :: rest, HoonMap.get g.tags e'.o = some tag) :=
      s1.mono (fun y _ hy => ⟨e, by simp, hy.symm⟩) (fun tg htg => ⟨e, by simp, htg⟩)
    have s2' : Step g1 g' (fun x => ∃ e' ∈ rest, e'.o = x)
        (fun tag => ∃ e' ∈ e :: rest, HoonMap.get g.tags e'.o = some tag) :=
      s2.mono (fun _ _ hy => hy) (fun tg htg => by
        obtain ⟨e', he', ht⟩ := htg
        refine ⟨e', by simp [he'], ?_⟩
        rw [← s1.tags e'.o (pre.ho e' (by simp [he']))]; exact ht)
    refine ⟨s1'.trans s2' (fun y _ hy => by
      obtain ⟨e', he', rfl⟩ := hy
      exact ⟨e', by simp [he'], rfl⟩), fun v ml hh => ?_,
      (D1.wide (fun y _ hy => ⟨e, by simp, hy⟩)).trans D2 s1.re_le
        (fun y _ ⟨e', he', hy⟩ => ⟨e', by simp [he'], hy⟩)⟩
    obtain ⟨fe, G1⟩ := S1 v ml hh
    obtain ⟨F, G2⟩ := S2 v ml hh
    refine ⟨fun y => if y = e.o then fe else F y, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · -- the first entry: its block stays as its gate left it
      dsimp only
      rw [if_pos rfl]
      intro b hb
      obtain ⟨b', hb', R⟩ := G1 b hb
      have hsame : HoonMap.get (unpM g') e'.o = HoonMap.get (unpM g1) e'.o :=
        s2.frameU ok1 e'.o (Nat.lt_of_lt_of_le (pre.ho e' (by simp)) s1.bo_le)
          (fun ⟨e2, he2, heq⟩ => hne e2 he2 heq)
      refine ⟨b', by rw [hsame]; exact hb', ?_⟩
      intro σ O scry bl Xh rq hE st tr a a' hA hp
      refine R O scry bl Xh rq (fun y hy hy' => ?_) st tr a a' hA hp
      have := hE y hy (Nat.lt_of_lt_of_le hy' s2.bo_le)
      refine ⟨this.1.trans (s2.frameU ok1 y hy' (fun ⟨e2, he2, heq⟩ => ?_)), this.2⟩
      have := pre.ho e2 (by simp [he2])
      omega
    · -- a later entry: its block is as before the first gate
      dsimp only
      rw [if_neg (hne e' he')]
      intro b hb
      have hsame : HoonMap.get (unpM g1) e'.o = HoonMap.get (unpM g) e'.o :=
        s1.frameU pre.ok e'.o (pre.ho e' (by simp [he'])) (hne e' he')
      obtain ⟨b', hb', R⟩ := G2 e' he' b (by rw [hsame]; exact hb)
      refine ⟨b', hb', ?_⟩
      intro σ O scry bl Xh rq hE st tr a a' hA hp
      exact R O scry bl Xh rq (fun y hy hy' => hE y (Nat.le_trans s1.bo_le hy) hy') st tr a a' hA hp

end Formalization.SkaModel.RunSpec
