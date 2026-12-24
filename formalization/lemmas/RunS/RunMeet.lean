import lemmas.RunS.RunMoves
import lemmas.RunS.RunUse

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+meet`: the statement and the cases without a flag (track RN1, 2026-12-15)

`+meet` (Hoon line 4975) works in one lazy block `o`.  The registers of a need `l` of a noun hold its parts when
the run enters `o` (they were filled where the noun was made), and `+meet` puts code in front of `o` that fills
the registers of the need `t` of the block from them.

* `Pin l ml m`: the registers of `l` hold in the store `m` what they hold in `ml`.
* `Good N t v tv m m3`: the need `t` holds the noun `v` in `m3`, its registers hold the values `tv`, and the
  other registers below `N` are as in `m`.
* `MPre`: what `+meet` may assume.  `MeetLaw run o l t`: **the law of one arm**: a `Step` of the state that
  changes the block `o` only, and for every noun `v` and every store `ml` in which `l` holds `v`, values `tv`
  such that the new content of `o` leads to the old one with `Good`, on every store with `Pin l ml`, and crashes
  with the trace where `v` does not fit `t`.  The values depend on `ml` alone, which is what lets one form be
  named for the request of the block before the run reaches it (`formTv`, `good_fill`).
* The cases: `meetLaw_none`, `meetLaw_moves` (`+meet-moves`), `meetLaw_kern` (a noun whole in one register),
  `meet_halves` (two arms on the halves of a pair), `meetLaw_pair_pair`, `meetLaw_pair_both`,
  `meetLaw_pair_lax`, `wholeLaw_this`, `wholeLaw_pair`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The statement -/

/-- The registers of `l` hold in `m` what they hold in `ml`. -/
def Pin (l : Need) (ml m : Regs) : Prop := ∀ x ∈ flattenNeed l, HoonMap.get m x = HoonMap.get ml x

/-- The need `t` holds the noun `v` in `m3`, its registers hold the values `tv`, and the other registers below
`N` are as in `m`. -/
def Good (N : Nat) (t : Need) (v : Noun) (tv : Nat → Option (Option Noun)) (m m3 : Regs) : Prop :=
  Holds t v m3 ∧ (∀ x ∈ flattenNeed t, HoonMap.get m3 x = tv x) ∧
  ∀ x, x < N → x ∉ flattenNeed t → HoonMap.get m3 x = HoonMap.get m x

/-- What an arm of `+meet` at the block `o` may assume: a well formed state that holds `o`, the registers of the
two needs in it, those of `t` no proxies and none twice, the two needs apart, and no pair inside a `%lax` part
of `t`. -/
structure MPre (o : Nat) (g : Gen TM) (l t : Need) : Prop where
  ok : GOK g
  ho : o < g.bo
  lreg : ∀ x ∈ flattenNeed l, x < g.re
  treg : ∀ x ∈ flattenNeed t, x < g.re ∧ HoonMap.get g.cond x = none
  nodup : (flattenNeed t).Nodup
  apart : ∀ x ∈ flattenNeed l, x ∉ flattenNeed t
  lax : laxIn false t = true
  /-- (since 2026-12-23, track W, for the clause `pbase` of `BlkCel`) the registers of `l` are no proxies: a
  proxy of `+meet` reads one of them -/
  lnc : ∀ x ∈ flattenNeed l, HoonMap.get g.cond x = none
  /-- (since 2026-12-23, track RN1, run forty-seven, for the field `once` of `BlkShape`) no block defines a
  register of `t`: the ops of `+meet` define them -/
  tnd : ∀ x ∈ flattenNeed t, NoDB g x

/-- **The law of one arm of `+meet`** at the block `o`, from the need `l` to the need `t`. -/
def MeetLaw (run : CM TM Unit) (o : Nat) (l t : Need) : Prop :=
  ∀ g g', run g = some ((), g') → MPre o g l t →
    Step g g' (· = o) (fun tag => HoonMap.get g.tags o = some tag) ∧
    (∀ v ml, Holds l v ml → ∃ tv : Nat → Option (Option Noun),
      Sem g g' o (Pin l ml) (fits t v = true) (Good g.re t v tv)) ∧
    DefsG g g' (fun x => x ∈ flattenNeed t) ∧
    UseG g g' o (fun x => x ∈ flattenNeed l ∨ x ∈ flattenNeed t)

/-- The form that values of registers show. -/
def formTv (tv : Nat → Option (Option Noun)) : Form :=
  ⟨fun g => decide (tv g = some (some (A 0))),
   fun x => match tv x with
     | some (some u) => u
     | _ => A 0⟩

/-- **A need that a store holds with the values `tv` is the need filled in the form of `tv`**, on any store: the
registers of the need get the values, and nothing else changes. -/
theorem good_fill {t : Need} {v : Noun} {tv : Nat → Option (Option Noun)} {m3 : Regs} (hh : Holds t v m3)
    (hnd : (flattenNeed t).Nodup) (hv : ∀ x ∈ flattenNeed t, HoonMap.get m3 x = tv x) (a : Regs) :
    ∃ a1, fillNeed (formTv tv) t v a = some a1 ∧ (∀ x ∈ flattenNeed t, HoonMap.get a1 x = tv x) ∧
      ∀ x, x ∉ flattenNeed t → HoonMap.get a1 x = HoonMap.get a x := by
  have hc : ∀ m : Regs, fillNeed (formTv tv) t v m = fillNeed (formOf m3) t v m := fun m =>
    fillNeed_congr _ _ t v m (fun x hx => by
      show decide (tv x = some (some (A 0))) = decide (HoonMap.get m3 x = some (some (A 0))) ∧
        (match tv x with | some (some u) => u | _ => A 0) = (match HoonMap.get m3 x with | some (some u) => u | _ => A 0)
      rw [hv x hx]; exact ⟨rfl, rfl⟩)
  have hs := fillNeed_isSome (formTv tv) t v a
  rw [Holds.fits t v m3 hh] at hs
  have hs3 := fillNeed_isSome (formOf m3) t v m3
  rw [Holds.fits t v m3 hh] at hs3
  cases e : fillNeed (formTv tv) t v a with
  | none => rw [e] at hs; cases hs
  | some a1 =>
    cases e3 : fillNeed (formOf m3) t v m3 with
    | none => rw [e3] at hs3; cases hs3
    | some m1 =>
      refine ⟨a1, rfl, fun x hx => ?_, fun x hx => fillNeed_get _ t v a a1 e x hx⟩
      rw [fillNeed_rel (formOf m3) t v a m3 a1 m1 (by rw [← hc]; exact e) e3 x (Or.inl hx),
        holds_form t v m3 m3 m1 hh hnd e3 x hx]
      exact hv x hx

/-! ## 2. Steps that change the counter and the proxies only, and ops after them -/

theorem GOK.cond_lt {g : Gen TM} (h : GOK g) {k : Nat} {e : Nat × List Nat} (hk : HoonMap.get g.cond k = some e) :
    k < g.re ∧ e.1 < g.re := by
  obtain ⟨s, rfl, hs⟩ := h
  exact hs.cond k e hk

/-- A state that differs in `re-gen` and in new proxies only. -/
theorem step_cond {g g2 : Gen TM} {Tg : List Nat → Prop} (hok : GOK g)
    (hrest : g2 = { g with re := g2.re, cond := g2.cond }) (hre : g.re ≤ g2.re)
    (hco : ∀ k, k < g.re → HoonMap.get g2.cond k = HoonMap.get g.cond k)
    (hcn : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      (g.re ≤ k ∧ k < g2.re ∧ e.1 < g2.re ∧ Tg e.2)) (T : Nat → Prop)
    (hcb : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      HoonMap.get g2.cond e.1 = none) : Step g g2 T Tg := by
  have hb : g2.blocks = g.blocks := by rw [hrest]
  have hbo : g2.bo = g.bo := by rw [hrest]
  have hd : g2.drop = g.drop := by rw [hrest]
  have ht : g2.tags = g.tags := by rw [hrest]
  refine ⟨by rw [hd]; exact hok.nodrop, hre, by rw [hbo]; exact Nat.le_refl _, fun _ _ => by rw [ht], hco, hcn,
    fun _ _ _ => by rw [hb], fun x b h => ⟨b, by rw [hb]; exact h, rfl⟩, ?_, fun _ _ h => by rw [hb]; exact h,
    fun s e hg hs => by subst e; exact EJ.same (hg.elt hs) _ hb rfl, fun _ s s' e e' es _ hS => by
      subst e
      exact hS.sameB (by rw [e', hb]) (hS.cel.wk (K := fun _ => [])
        (fun o => by rw [e', hb]; cases HoonMap.get s.g.blocks o <;> rfl) (fun _ _ => opsCel_nil)
        (fun _ p hp => by cases hp) hok.bare.defs hok.bare.cond (fun k hk => by rw [e']; exact hco k hk)
        (fun k e hk => by rw [e'] at hk ⊢; exact hcb k e hk))
        (fun hs => (hS.monoC (es hs)).step
          (fun o b r hbo hr hn => by
            rw [e', hco r (hok.bare.uses o b hbo r (List.mem_append_left _ hr))]; exact hn)
          (fun o b hg' => Or.inl (by rw [e', hb] at hg'; exact hg'))),
    fun _ s s' e e' => CelKeep.same (by rw [e', hb, e]),
    fun _ s s' e e' => ParKeep.same (by rw [e', hb, e]),
    fun hg s s' _ e' _ => celN_same hg hb s s' e'⟩
  intro s hsg hs _
  have hb' : g2.blocks = s.g.blocks := by rw [hb, hsg]
  obtain ⟨rank, hr, hrS⟩ := hs.acyc
  refine ⟨by show g2.drop = false; rw [hd, ← hsg]; exact hs.nodrop, ?_, ⟨rank, fun o b h => hr o b (by rw [← hb']; exact h),
    hrS⟩, ?_, ?_, ?_, hs.sofp,
    (fun o t h => by
      have h' : HoonMap.get s.g.tags o = some t := by rw [hsg, ← ht]; exact h
      show o < g2.bo
      rw [hbo, ← hsg]; exact hs.tagl o t h'),
    hs.dom.same (by show s.g.bo ≤ g2.bo; rw [hbo, hsg]; exact Nat.le_refl _) hb' (by show g2.tags = s.g.tags; rw [ht, ← hsg]) rfl rfl
      hs.soft.regs (fun x hx hn => by
        show HoonMap.get g2.cond x = none
        rw [hco x (by rw [← hsg]; exact hx), ← hsg]; exact hn),
    hs.soft.mono rfl rfl (by show s.g.bo ≤ g2.bo; rw [hbo, hsg]; exact Nat.le_refl _)
      (by show s.g.re ≤ g2.re; rw [hsg]; exact hre) (fun o h => by show (HoonMap.get g2.blocks o).isSome = true; rw [hb']; exact h)
      (fun l _ h => by show HoonMap.get g2.blocks l = none; rw [hb']; exact h),
    ⟨by show 0 < g2.bo; rw [hbo, ← hsg]; exact hs.zero.1,
      by show HoonMap.get g2.blocks 0 = none; rw [hb']; exact hs.zero.2⟩⟩
  · intro o b h
    have h' : HoonMap.get s.g.blocks o = some b := by rw [← hb']; exact h
    show o < g2.bo ∧ ∀ t ∈ finTargets b.fin, t < g2.bo
    rw [hbo, ← hsg]
    exact hs.lab o b h'
  · intro o b h x hx
    have h' : HoonMap.get s.g.blocks o = some b := by rw [← hb']; exact h
    have := hs.defs o b h' x hx
    show x < g2.re
    rw [hsg] at this; omega
  · intro k e hk
    show k < g2.re ∧ e.1 < g2.re
    rcases hcn k e hk with h' | ⟨_, b, c, _⟩
    · rw [← hsg] at h'
      have := hs.cond k e h'
      rw [hsg] at this; omega
    · exact ⟨b, c⟩
  · intro o b h x hx
    have h' : HoonMap.get s.g.blocks o = some b := by rw [← hb']; exact h
    have := hs.uses o b h' x hx
    show x < g2.re
    rw [hsg] at this; omega

/-- **New proxies and registers, then ops in front of the block `o`.** -/
theorem leaf_ops {o : Nat} {g g2 g' : Gen TM} {K : List Pole} {Tg : List Nat → Prop} (hok : GOK g) (ho : o < g.bo)
    (hrest : g2 = { g with re := g2.re, cond := g2.cond }) (hre : g.re ≤ g2.re)
    (hco : ∀ k, k < g.re → HoonMap.get g2.cond k = HoonMap.get g.cond k)
    (hcn : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      (g.re ≤ k ∧ k < g2.re ∧ e.1 < g2.re ∧ Tg e.2))
    (ha : addOps o K g2 = some ((), g')) (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g2.re)
    (hcb : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      HoonMap.get g2.cond e.1 = none)
    (hKc : OpsCel K) (hKp : NoPx g2.cond (opDsts K))
    (hKn : (opDsts K).Nodup) (hKf : ∀ r ∈ opDsts K, ∀ x b, HoonMap.get g.blocks x = some b → r ∉ Opt.blockDefs b) :
    Step g g' (· = o) Tg ∧ g'.cond = g2.cond ∧ g'.re = g2.re ∧
    ∀ b, HoonMap.get (unpM g) o = some b →
      HoonMap.get (unpM g') o = some ⟨b.par, K.map (renPole (unproxy g2.cond)) ++ b.body, b.fin⟩ := by
  have s1 : Step g g2 (fun _ => False) Tg := step_cond hok hrest hre hco hcn _ hcb
  have eb : g2.blocks = g.blocks := by rw [hrest]
  obtain ⟨s2, hc, hr, _, hu⟩ := step_addOps ha (s1.ok hok) hK Tg hKc hKp hKn
    (fun r hr x b hb => hKf r hr x b (by rw [← eb]; exact hb))
  refine ⟨(s1.mono (fun _ _ h => h.elim) (fun _ h => h)).trans s2 (fun x _ h => h), hc, hr, fun b hb' => ?_⟩
  exact hu b (by rw [s1.frameU hok o ho (fun h => h)]; exact hb')

/-- `leaf_ops` without the clause (BLK-SHAPE) (`StepU`, run 47). -/
theorem leaf_opsU {o : Nat} {g g2 g' : Gen TM} {K : List Pole} {Tg : List Nat → Prop} (hok : GOK g) (ho : o < g.bo)
    (hrest : g2 = { g with re := g2.re, cond := g2.cond }) (hre : g.re ≤ g2.re)
    (hco : ∀ k, k < g.re → HoonMap.get g2.cond k = HoonMap.get g.cond k)
    (hcn : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      (g.re ≤ k ∧ k < g2.re ∧ e.1 < g2.re ∧ Tg e.2))
    (ha : addOps o K g2 = some ((), g')) (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g2.re)
    (hcb : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      HoonMap.get g2.cond e.1 = none) :
    StepU g g' (· = o) Tg ∧ g'.cond = g2.cond ∧ g'.re = g2.re ∧
    ∀ b, HoonMap.get (unpM g) o = some b →
      HoonMap.get (unpM g') o = some ⟨b.par, K.map (renPole (unproxy g2.cond)) ++ b.body, b.fin⟩ := by
  have s1 : Step g g2 (fun _ => False) Tg := step_cond hok hrest hre hco hcn _ hcb
  obtain ⟨s2, hc, hr, _, hu⟩ := stepU_addOps ha (s1.ok hok) hK Tg
  refine ⟨(s1.mono (fun _ _ h => h.elim) (fun _ h => h)).toU.trans s2 (fun x _ h => h), hc, hr, fun b hb' => ?_⟩
  exact hu b (by rw [s1.frameU hok o ho (fun h => h)]; exact hb')

/-- (DEFS) of a leaf: new proxies, then ops in front of the block that define registers which stand for new
registers or registers of `R`. -/
theorem leaf_dfs {o : Nat} {g g2 g' : Gen TM} {K : List Pole} (hok : GOK g)
    (hrest : g2 = { g with re := g2.re, cond := g2.cond }) (hre : g.re ≤ g2.re)
    (hco : ∀ k, k < g.re → HoonMap.get g2.cond k = HoonMap.get g.cond k)
    (ha : addOps o K g2 = some ((), g')) (R : Nat → Prop)
    (hK : ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → g.re ≤ unproxy g2.cond d ∨ R (unproxy g2.cond d)) :
    DefsG g g' R :=
  fun x hx hn h => defsG_addOps ha (by rw [hrest]; exact hok.nodrop) g.re R hK x hx hn
    (defsG_cond hok hrest hco R x hx hn h)

theorem LopIn.dst {S D : List Nat} {p : Pole} (h : LopIn S D p) {d : Nat} (hd : Opt.aliasDst p = some d) :
    d ∈ D := by
  cases p <;> first
    | (simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; first | exact h.2 | exact h)
    | exact h.elim
    | (simp [Opt.aliasDst] at hd)

theorem Step.treg {g g1 : Gen TM} {T : Nat → Prop} {Tg : List Nat → Prop} (s : Step g g1 T Tg) {x : Nat}
    (h : x < g.re ∧ HoonMap.get g.cond x = none) : x < g1.re ∧ HoonMap.get g1.cond x = none :=
  ⟨Nat.lt_of_lt_of_le h.1 s.re_le, by rw [s.cond_old x h.1]; exact h.2⟩

/-- The tags of a step at `o`, said of the state before. -/
theorem Step.retag {g0 g g' : Gen TM} {o : Nat} {T T0 : Nat → Prop} {Tg0 : List Nat → Prop}
    (s0 : Step g0 g T0 Tg0) (ho : o < g0.bo) (s : Step g g' T (fun tag => HoonMap.get g.tags o = some tag)) :
    Step g g' T (fun tag => HoonMap.get g0.tags o = some tag) :=
  s.mono (fun _ _ h => h) (fun t h => by rw [← s0.tags o ho]; exact h)

/-- **Two steps at one block of the state**, the second after the first. -/
theorem Sem.seq {g g1 g2 : Gen TM} {o : Nat} {Tg Tg' : List Nat → Prop} {Pin1 Pin2 : Regs → Prop}
    {fit1 fit2 : Prop} {Res1 Res2 : Regs → Regs → Prop} (hok : GOK g) (ho : o < g.bo)
    (s1 : Step g g1 (· = o) Tg) (s2 : Step g1 g2 (· = o) Tg') (h1 : Sem g g1 o Pin1 fit1 Res1)
    (h2 : Sem g1 g2 o Pin2 fit2 Res2) (hpin : ∀ m m1, Pin2 m → Res2 m m1 → Pin1 m1) :
    Sem g g2 o Pin2 (fit1 ∧ fit2) (fun m m3 => ∃ m1, Res2 m m1 ∧ Res1 m1 m3) :=
  Sem.trans h1 h2 s1.bo_le s2.bo_le
    (fun x hx hx1 => s2.frameU (s1.ok hok) x hx1 (fun (e : x = o) => by omega)) hpin

/-! ## 3. The cases that put ops in front of the block -/

/-- Nothing is needed. -/
theorem meetLaw_none (o : Nat) (l : Need) : MeetLaw (pure ()) o l Need.none := by
  intro g g' h pre
  obtain ⟨_, rfl⟩ := pureC_some h
  refine ⟨Step.refl g pre.ok.nodrop _ _, fun v ml _ => ⟨fun _ => none, ?_⟩, DefsG.refl _ _,
    UseG.refl pre.ok _ _⟩
  refine (Sem.skip (Pin l ml) rfl).mono (fun _ h => h) ⟨fun _ => trivial, fun _ => fits_none v⟩ ?_
  intro m m3 _ e
  subst e
  exact ⟨Holds.none v m3, fun x hx => (by cases hx), fun _ _ _ => rfl⟩

/-- No op is a `%hed` or a `%tal`, and each defines a register of `D`. -/
def MovesCel (D : List Nat) (K : List Pole) : Prop :=
  (∀ p ∈ K, splitOf p = none) ∧ ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ D

theorem MovesCel.nil (D : List Nat) : MovesCel D [] := ⟨fun p hp => (by cases hp), fun p hp => (by cases hp)⟩

theorem MovesCel.app {D D1 D2 : List Nat} {a b : List Pole} (ha : MovesCel D1 a) (hb : MovesCel D2 b)
    (h1 : ∀ x ∈ D1, x ∈ D) (h2 : ∀ x ∈ D2, x ∈ D) : MovesCel D (a ++ b) :=
  ⟨fun p hp => (List.mem_append.1 hp).elim (ha.1 p) (hb.1 p),
    fun p hp d hd => (List.mem_append.1 hp).elim (fun h => h1 d (ha.2 p h d hd)) (fun h => h2 d (hb.2 p h d hd))⟩

theorem MovesCel.cons {D : List Nat} {p : Pole} {K : List Pole} (hs : splitOf p = none)
    (hd : ∀ d, Opt.aliasDst p = some d → d ∈ D) (hK : MovesCel D K) : MovesCel D (p :: K) :=
  ⟨fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hs
      · exact hK.1 q hq,
    fun q hq d hqd => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hd d hqd
      · exact hK.2 q hq d hqd⟩

theorem laxWholeOps_movesCel (s g r : Nat) (h t : Need) :
    MovesCel (g :: r :: (flattenNeed h ++ flattenNeed t)) (laxWholeOps s g r h t) :=
  ⟨laxWholeOps_noSplit s g r h t, fun p hp d hd => by
    simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨y, hy, rfl⟩ <;> simp only [Opt.aliasDst, Option.some.injEq] at hd <;> subst hd
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)⟩

/-- **The ops of `+meet-moves`** hold no split and define registers of `t` (track W, 2026-12-23). -/
theorem meetMoves_cel (o : Nat) : ∀ (l t : Need) (g g' : Gen TM) (K : List Pole),
    meetMoves o l t g = some (K, g') → MovesCel (flattenNeed t) K := by
  intro l
  induction l with
  | none =>
    intro t g g' K h
    cases t <;> simp only [meetMoves] at h <;>
      first
      | (obtain ⟨rfl, rfl⟩ := pureC_some h; exact MovesCel.nil _)
      | cases h
      | exact (noneC_some h).elim
  | both x a b _ _ =>
    intro t g g' K h
    cases t <;> simp only [meetMoves] at h <;>
      first
      | (obtain ⟨rfl, rfl⟩ := pureC_some h; exact MovesCel.nil _)
      | cases h
      | exact (noneC_some h).elim
  | this rl =>
    intro t g g' K h
    cases t with
    | none => simp only [meetMoves] at h; obtain ⟨rfl, rfl⟩ := pureC_some h; exact MovesCel.nil _
    | this rt =>
      simp only [meetMoves] at h
      obtain ⟨s, g1, _, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact MovesCel.cons rfl (fun d hd => by
        simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp [flattenNeed]) (MovesCel.nil _)
    | lax gg r th tt =>
      simp only [meetMoves] at h
      obtain ⟨s, g1, _, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact laxWholeOps_movesCel s gg r th tt
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
  | pair lp lq ihp ihq =>
    intro t g g' K h
    cases t with
    | none => simp only [meetMoves] at h; obtain ⟨rfl, rfl⟩ := pureC_some h; exact MovesCel.nil _
    | pair tp tq =>
      simp only [meetMoves] at h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact (ihp tp g g1 a h1).app (ihq tq g1 g2 b h2) (fun x hx => by simp [flattenNeed, hx])
        (fun x hx => by simp [flattenNeed, hx])
    | lax gg r th tt =>
      simp only [meetMoves] at h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      refine MovesCel.app (D1 := [gg, r]) (D2 := flattenNeed th ++ flattenNeed tt) ?_
        ((ihp th g g1 a h1).app (ihq tt g1 g2 b h2) (fun x hx => List.mem_append_left _ hx)
          (fun x hx => List.mem_append_right _ hx)) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          simp only [flattenNeed, List.mem_cons]
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl))
        (fun x hx => by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx))
      exact MovesCel.cons rfl (fun d hd => by
        simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp) (MovesCel.cons rfl (fun d hd => by
        simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp) (MovesCel.nil _))
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
  | lax gl rl lh lt ihh iht =>
    intro t g g' K h
    cases t with
    | none => simp only [meetMoves] at h; obtain ⟨rfl, rfl⟩ := pureC_some h; exact MovesCel.nil _
    | lax gg r th tt =>
      simp only [meetMoves] at h
      obtain ⟨g0', ga, _, h⟩ := bindC_some h
      obtain ⟨s, gb, _, h⟩ := bindC_some h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact MovesCel.cons rfl (fun d hd => by
        simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp [flattenNeed]) (MovesCel.cons rfl
          (fun d hd => by simp only [Opt.aliasDst, Option.some.injEq] at hd; subst hd; simp [flattenNeed])
          ((ihh th gb g1 a h1).app (iht tt g1 g2 b h2)
            (fun x hx => by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr (List.mem_append_left _ hx)))
            (fun x hx => by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr (List.mem_append_right _ hx)))))
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim

/-- The destinations of the ops of `+meet-moves` are registers of `t`. -/
theorem meetMoves_dst {o : Nat} {l t : Need} {g g' : Gen TM} {K : List Pole}
    (h : meetMoves o l t g = some (K, g')) : ∀ d ∈ opDsts K, d ∈ flattenNeed t := fun d hd => by
  obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
  exact (meetMoves_cel o l t g g' K h).2 p hp d hpd

/-- The destinations of two lists of ops that define registers of two lists apart. -/
theorem nodup_opDsts_app {a b : List Pole} {D1 D2 : List Nat} (ha : (opDsts a).Nodup) (hb : (opDsts b).Nodup)
    (h1 : ∀ d ∈ opDsts a, d ∈ D1) (h2 : ∀ d ∈ opDsts b, d ∈ D2) (hn : (D1 ++ D2).Nodup) :
    (opDsts (a ++ b)).Nodup := by
  rw [opDsts_append]
  obtain ⟨_, _, hap⟩ := List.nodup_append.1 hn
  exact List.nodup_append.2 ⟨ha, hb, fun x hx y hy e => hap x (h1 x hx) y (h2 y hy) e⟩

theorem mem_opDsts_app {a b : List Pole} {D1 D2 : List Nat} (h1 : ∀ d ∈ opDsts a, d ∈ D1)
    (h2 : ∀ d ∈ opDsts b, d ∈ D2) : ∀ d ∈ opDsts (a ++ b), d ∈ D1 ++ D2 := fun d hd => by
  rw [opDsts_append] at hd
  exact (List.mem_append.1 hd).elim (fun h => List.mem_append_left _ (h1 d h))
    (fun h => List.mem_append_right _ (h2 d h))

/-- Two registers in front of a list inside a list that holds neither. -/
theorem nodup_two_sub {x y : Nat} {L D : List Nat} (hL : L.Nodup) (hs : ∀ d ∈ L, d ∈ D)
    (hn : (x :: y :: D).Nodup) : (x :: y :: L).Nodup := by
  obtain ⟨hx, hyD⟩ := List.nodup_cons.1 hn
  obtain ⟨hy, _⟩ := List.nodup_cons.1 hyD
  refine List.nodup_cons.2 ⟨fun hm => hx ?_, List.nodup_cons.2 ⟨fun hm => hy (hs _ hm), hL⟩⟩
  rcases List.mem_cons.1 hm with e | hm
  · rw [e]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hs _ hm)

/-- **The ops of `+meet-moves` define no register twice** (run 47, for the field `once` of `BlkShape`), when
`t` names no register twice. -/
theorem meetMoves_once (o : Nat) : ∀ (l t : Need) (g g' : Gen TM) (K : List Pole),
    meetMoves o l t g = some (K, g') → (flattenNeed t).Nodup → (opDsts K).Nodup := by
  intro l
  induction l with
  | none =>
    intro t g g' K h hn
    cases t <;> simp only [meetMoves] at h <;>
      first
      | (obtain ⟨rfl, rfl⟩ := pureC_some h; exact List.nodup_nil)
      | cases h
      | exact (noneC_some h).elim
  | both x a b _ _ =>
    intro t g g' K h hn
    cases t <;> simp only [meetMoves] at h <;>
      first
      | (obtain ⟨rfl, rfl⟩ := pureC_some h; exact List.nodup_nil)
      | cases h
      | exact (noneC_some h).elim
  | this rl =>
    intro t g g' K h hn
    cases t with
    | none => simp only [meetMoves] at h; obtain ⟨rfl, rfl⟩ := pureC_some h; exact List.nodup_nil
    | this rt =>
      simp only [meetMoves] at h
      obtain ⟨s, g1, _, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact nodup_one rt
    | lax gg r th tt =>
      simp only [meetMoves] at h
      obtain ⟨s, g1, _, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      rw [opDsts_laxWhole]
      exact nodup_laxDst hn
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
  | pair lp lq ihp ihq =>
    intro t g g' K h hn
    cases t with
    | none => simp only [meetMoves] at h; obtain ⟨rfl, rfl⟩ := pureC_some h; exact List.nodup_nil
    | pair tp tq =>
      simp only [meetMoves] at h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      have hn' : (flattenNeed tp ++ flattenNeed tq).Nodup := by simpa only [flattenNeed] using hn
      obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn'
      exact nodup_opDsts_app (ihp tp g g1 a h1 n1) (ihq tq g1 g2 b h2 n2) (meetMoves_dst h1) (meetMoves_dst h2) hn'
    | lax gg r th tt =>
      simp only [meetMoves] at h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      have hn' : (gg :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := by simpa only [flattenNeed] using hn
      have hn2 := (List.nodup_cons.1 (List.nodup_cons.1 hn').2).2
      obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn2
      show (gg :: r :: opDsts (a ++ b)).Nodup
      exact nodup_two_sub
        (nodup_opDsts_app (ihp th g g1 a h1 n1) (ihq tt g1 g2 b h2 n2) (meetMoves_dst h1) (meetMoves_dst h2) hn2)
        (mem_opDsts_app (meetMoves_dst h1) (meetMoves_dst h2)) hn'
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
  | lax gl rl lh lt ihh iht =>
    intro t g g' K h hn
    cases t with
    | none => simp only [meetMoves] at h; obtain ⟨rfl, rfl⟩ := pureC_some h; exact List.nodup_nil
    | lax gg r th tt =>
      simp only [meetMoves] at h
      obtain ⟨g0', ga, _, h⟩ := bindC_some h
      obtain ⟨s, gb, _, h⟩ := bindC_some h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      have hn' : (gg :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := by simpa only [flattenNeed] using hn
      have hn2 := (List.nodup_cons.1 (List.nodup_cons.1 hn').2).2
      obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn2
      show (gg :: r :: opDsts (a ++ b)).Nodup
      exact nodup_two_sub
        (nodup_opDsts_app (ihh th gb g1 a h1 n1) (iht tt g1 g2 b h2 n2) (meetMoves_dst h1) (meetMoves_dst h2) hn2)
        (mem_opDsts_app (meetMoves_dst h1) (meetMoves_dst h2)) hn'
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim

/-- **`+meet-moves` and its ops** (Hoon lines 4980 to 4982): a need that moves and immediates meet. -/
theorem meetLaw_moves (o : Nat) (l t : Need) :
    MeetLaw (do let ops ← meetMoves o l t; addOps o ops) o l t := by
  intro g g' h pre
  obtain ⟨K, g1, hm, ha⟩ := bindC_some h
  have M := meetMoves_sem o l t g g1 K hm pre.ok.nodrop (fun k e hk => (pre.ok.cond_lt hk).1) pre.lreg
    (fun x hx => (pre.treg x hx).1) pre.nodup pre.apart
  obtain ⟨st, hcM, _, hu⟩ := leaf_ops (Tg := fun tag => HoonMap.get g.tags o = some tag) pre.ok pre.ho M.rest
    M.re_le M.cond_old
    (fun k e hk => (M.cond_new k e hk).elim Or.inl (fun ⟨a, b, c, d⟩ =>
      Or.inr ⟨a, b, Nat.lt_of_lt_of_le (pre.lreg _ c) M.re_le, d⟩)) ha M.kregs
    (fun k e hk => (M.cond_new k e hk).elim Or.inl (fun ⟨_, _, c, _⟩ =>
      Or.inr (by rw [M.cond_old _ (pre.lreg _ c)]; exact pre.lnc _ c)))
    (OpsCel.of_noSplit (meetMoves_cel o l t g g1 K hm).1)
    (fun d hd => by
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      have hdt := (meetMoves_cel o l t g g1 K hm).2 p hp d hpd
      rw [M.cond_old d (pre.treg d hdt).1]; exact (pre.treg d hdt).2)
    (meetMoves_once o l t g g1 K hm pre.nodup)
    (fun r hr => (pre.tnd r (meetMoves_dst hm r hr)).fresh (pre.treg r (meetMoves_dst hm r hr)).2)
  have DF : DefsG g g' (fun x => x ∈ flattenNeed t) :=
    leaf_dfs pre.ok M.rest M.re_le M.cond_old ha _ (fun p hp d hd => Or.inr (by
      have D := M.sem (unproxy g1.cond)
        (fun x hx => unproxy_fix (by rw [M.cond_old x (pre.treg x hx).1]; exact (pre.treg x hx).2))
        (fun k e _ he => by show unproxy g1.cond k = e.1; unfold unproxy; rw [he])
      exact (D.1 _ (List.mem_map_of_mem hp)).dst (by
        have e : Opt.aliasDst (renPole (unproxy g1.cond) p) = (Opt.aliasDst p).map (unproxy g1.cond) := by
          cases p <;> rfl
        rw [e, hd]; rfl)))
  have UF : UseG g g' o (fun x => x ∈ flattenNeed l ∨ x ∈ flattenNeed t) :=
    useG_leaf pre.ok (st.ok pre.ok) M.rest ha hu hcM
      (fun k e hk => (M.cond_new k e hk).elim Or.inl (fun ⟨a, _, c, _⟩ => Or.inr ⟨a, Or.inr (Or.inl c)⟩))
      (fun p hp x hx => Or.inr (by
        have D := M.sem (unproxy g1.cond)
          (fun x hx => unproxy_fix (by rw [M.cond_old x (pre.treg x hx).1]; exact (pre.treg x hx).2))
          (fun k e _ he => by show unproxy g1.cond k = e.1; unfold unproxy; rw [he])
        exact (D.1 _ (List.mem_map_of_mem hp)).regs _ (by
          rw [poleRegs_renPole]; exact List.mem_map_of_mem hx)))
  refine ⟨st, fun v ml hh => ?_, DF, UF⟩
  have D := M.sem (unproxy g1.cond)
    (fun x hx => unproxy_fix (by rw [M.cond_old x (pre.treg x hx).1]; exact (pre.treg x hx).2))
    (fun k e _ he => by show unproxy g1.cond k = e.1; unfold unproxy; rw [he])
  obtain ⟨ml3, el3, hl3⟩ := D.2.2 v ml hh
  refine ⟨fun x => HoonMap.get ml3 x, Sem.ops hu ?_⟩
  intro σ O scry st' tr m hp
  have hm' : Holds l v m := Holds.congr l v ml m hp hh
  obtain ⟨m3, e3, h3⟩ := D.2.2 v m hm'
  refine ⟨fun _ => ⟨m3, A 0, runOps_lopS O scry st' tr _ m m3 e3, h3, ?_, ?_⟩,
    fun hn => absurd (Holds.fits t v m3 h3) hn⟩
  · intro x hx
    obtain ⟨b, eb, hb⟩ := lopS_srcs _ (fun y => y ∈ flattenNeed l) m ml m3 (fun y hy => hy) (fun y hy => hp y hy)
      D.1 e3
    rw [el3] at eb
    cases eb
    exact hb x (Or.inr (D.2.1 x hx))
  · intro x _ hx
    exact (lopS_frame (Holds.defd l v m hm') D.1 e3).2.2 x hx

/-- **A noun whole in one register** (Hoon lines 4988 to 4991): a proxy of the register and `+kern-need`. -/
theorem meetLaw_kern (o r : Nat) (t : Need) :
    MeetLaw (do let src ← proxy r o; let ops ← kernNeed src t; addOps o ops) o (Need.this r) t := by
  intro g g' h pre
  have hd := pre.ok.nodrop
  obtain ⟨src, g1, hp, h⟩ := bindC_some h
  obtain ⟨ops, g2, hk, ha⟩ := bindC_some h
  obtain ⟨tag, htag, rfl, rfl⟩ := proxy_inv hp hd
  have hr : r < g.re := pre.lreg r (by simp [flattenNeed])
  have hfixt : ∀ x ∈ flattenNeed t, unproxy (HoonMap.put g.cond g.re (r, tag)) x = x := fun x hx => by
    rw [unproxy_put_ne _ _ _ _ _ (by have := (pre.treg x hx).1; omega)]
    exact unproxy_fix (pre.treg x hx).2
  have KD := kernLoop_dfs t g.re [] _ g2 ops hk
  have KR := kernLoop_regs t g.re [] _ g2 ops hk
  obtain ⟨K, hops, hg2, hre2, hregK, hsemK⟩ := kernLoop_sem (unproxy (HoonMap.put g.cond g.re (r, tag))) t
    pre.nodup hfixt g.re [] _ g2 ops hk (Nat.lt_succ_self _) (fun x hx => Nat.lt_succ_of_lt (pre.treg x hx).1)
  rw [List.append_nil] at hops
  subst hops
  have hc2 : g2.cond = HoonMap.put g.cond g.re (r, tag) := by rw [hg2]
  have hre2' : g.re + 1 ≤ g2.re := hre2
  have hK := hsemK (fun x hx _ => by
    have hx' : g.re + 1 ≤ x := hx
    rw [unproxy_put_ne _ _ _ _ _ (by omega)]
    exact unproxy_fix (pre.ok.cond_none (by omega)))
  rw [unproxy_put_self] at hK
  obtain ⟨st, hcK, _, hu⟩ := leaf_ops (Tg := fun tag => HoonMap.get g.tags o = some tag) (g2 := g2) pre.ok pre.ho
    (by rw [hg2]) (by omega)
    (fun k hk' => by rw [hc2, HoonMap.get_put, if_neg (by omega)])
    (fun k e hk' => by
      rw [hc2, HoonMap.get_put] at hk'
      by_cases hkk : k = g.re
      · rw [if_pos hkk] at hk'
        cases hk'
        exact Or.inr ⟨by omega, by omega, by show r < g2.re; omega, htag⟩
      · rw [if_neg hkk] at hk'
        exact Or.inl hk') ha hregK
    (fun k e hk' => by
      rw [hc2, HoonMap.get_put] at hk'
      by_cases hkk : k = g.re
      · rw [if_pos hkk] at hk'
        cases hk'
        refine Or.inr ?_
        show HoonMap.get g2.cond r = none
        rw [hc2, HoonMap.get_put, if_neg (by omega)]
        exact pre.lnc r (by simp [flattenNeed])
      · rw [if_neg hkk] at hk'
        exact Or.inl hk')
    (kernNeed_cel hk pre.nodup (fun x hx => Nat.lt_succ_of_lt (pre.treg x hx).1)).1
    (fun d hd => by
      rw [hc2, HoonMap.get_put]
      rcases (kernNeed_cel hk pre.nodup (fun x hx => Nat.lt_succ_of_lt (pre.treg x hx).1)).2 d hd with h' | h'
      · rw [if_neg (by have := (pre.treg d h').1; omega)]; exact (pre.treg d h').2
      · have h1 : g.re + 1 ≤ d := h'.1
        rw [if_neg (by omega)]; exact pre.ok.cond_none (by omega))
    (kernNeed_once hk pre.nodup (fun x hx => Nat.lt_succ_of_lt (pre.treg x hx).1)).1
    (fun d hd => by
      rcases (kernNeed_once hk pre.nodup (fun x hx => Nat.lt_succ_of_lt (pre.treg x hx).1)).2.2 d hd with h' | h'
      · exact (pre.tnd d h').fresh (pre.treg d h').2
      · have h1 : g.re + 1 ≤ d := h'.1
        exact pre.ok.fresh_ge (by omega))
  have UF : UseG g g' o (fun x => x ∈ flattenNeed (Need.this r) ∨ x ∈ flattenNeed t) :=
    useG_leaf (g2 := g2) pre.ok (st.ok pre.ok) (by rw [hg2]) ha hu hcK
      (fun k e hk' => by
        rw [hc2, HoonMap.get_put] at hk'
        by_cases hkk : k = g.re
        · rw [if_pos hkk] at hk'
          cases hk'
          exact Or.inr ⟨by omega, Or.inr (Or.inl (by simp [flattenNeed]))⟩
        · rw [if_neg hkk] at hk'
          exact Or.inl hk')
      (fun p hp x hx => by
        rw [hc2]
        rcases KR.2.2 p hp with h0 | h0
        · cases h0
        · rcases h0 x hx with h1 | h1 | h1
          · rw [h1, unproxy_put_self]; exact Or.inr (Or.inl (by simp [flattenNeed]))
          · rw [hfixt x h1]; exact Or.inr (Or.inr h1)
          · have h1' : g.re + 1 ≤ x := h1.1
            rw [unproxy_put_ne _ _ _ _ _ (by omega), unproxy_fix (pre.ok.cond_none (by omega))]
            exact Or.inl (by omega))
  rw [hc2] at hu
  have DF : DefsG g g' (fun x => x ∈ flattenNeed t) :=
    leaf_dfs (g2 := g2) pre.ok (by rw [hg2]) (by omega)
      (fun k hk' => by rw [hc2, HoonMap.get_put, if_neg (by omega)]) ha _ (fun p hp d hd => by
        rw [hc2]
        rcases KD.2 p hp with h0 | h0
        · cases h0
        · rcases h0 d hd with h1 | h1
          · rw [hfixt d h1]; exact Or.inr h1
          · have h1' : g.re + 1 ≤ d := h1.1
            rw [unproxy_put_ne _ _ _ _ _ (by omega), unproxy_fix (pre.ok.cond_none (by omega))]
            exact Or.inl (by omega))
  refine ⟨st, fun v ml hh => ?_, DF, UF⟩
  have hv : HoonMap.get ml r = some (some v) := Holds.this_iff.1 hh
  refine ⟨fun x => HoonMap.get ((fillNeed whole t v ml).getD ml) x, Sem.ops hu ?_⟩
  intro σ O scry st' tr m hpin
  have hread : read r m = some v := read_of_get (by rw [hpin r (by simp [flattenNeed])]; exact hv)
  have hk' := hK σ O scry st' tr m v hread
  have hs := fillNeed_isSome whole t v m
  constructor
  · intro hf
    rw [hf] at hs
    cases e : fillNeed whole t v m with
    | none => rw [e] at hs; cases hs
    | some m2 =>
      rw [e] at hk'
      obtain ⟨m3, h3, hA⟩ := hk'
      have hsl := fillNeed_isSome whole t v ml
      rw [hf] at hsl
      cases el : fillNeed whole t v ml with
      | none => rw [el] at hsl; cases hsl
      | some m2l =>
        have hA' : ∀ x, x < g.re → HoonMap.get m3 x = HoonMap.get m2 x := fun x hx => hA x (Nat.lt_succ_of_lt hx)
        refine ⟨m3, A 0, h3, ?_, ?_, ?_⟩
        · exact Holds.congr t v m2 m3 (fun x hx => hA' x (pre.treg x hx).1) (holds_fill whole t v m m2 e pre.nodup)
        · intro x hx
          rw [hA' x (pre.treg x hx).1]
          exact fillNeed_rel whole t v m ml m2 m2l e el x (Or.inl hx)
        · intro x hx hn
          rw [hA' x hx]
          exact fillNeed_get whole t v m m2 e x hn
  · intro hf
    have hnone : fillNeed whole t v m = none := by
      cases e : fillNeed whole t v m with
      | none => rfl
      | some _ => rw [e] at hs; exact (hf hs.symm).elim
    rw [hnone] at hk'
    exact hk'

/-! ## 4. Two arms on the halves of a pair -/

/-- **Two arms, one on each half of a pair**, the second after the first: the code of the second runs first,
and each leaves what the other needs. -/
theorem meet_halves {o : Nat} {p q tp tq : Need} {r1 r2 : CM TM Unit} (ihp : MeetLaw r1 o p tp)
    (ihq : MeetLaw r2 o q tq) (g g1 g2 : Gen TM) (h1 : r1 g = some ((), g1)) (h2 : r2 g1 = some ((), g2))
    (hok : GOK g) (ho : o < g.bo) (hl : ∀ x ∈ flattenNeed p ++ flattenNeed q, x < g.re)
    (ht : ∀ x ∈ flattenNeed tp ++ flattenNeed tq, x < g.re ∧ HoonMap.get g.cond x = none)
    (hnd : (flattenNeed tp ++ flattenNeed tq).Nodup)
    (hap : ∀ x ∈ flattenNeed p ++ flattenNeed q, x ∉ flattenNeed tp ++ flattenNeed tq)
    (hlp : laxIn false tp = true) (hlq : laxIn false tq = true)
    (hlc : ∀ x ∈ flattenNeed p ++ flattenNeed q, HoonMap.get g.cond x = none)
    (htn : ∀ x ∈ flattenNeed tp ++ flattenNeed tq, NoDB g x) :
    Step g g2 (· = o) (fun tag => HoonMap.get g.tags o = some tag) ∧
    (∀ va vb ml, Holds p va ml → Holds q vb ml → ∃ tv : Nat → Option (Option Noun),
      Sem g g2 o (Pin (Need.pair p q) ml) (fits tp va = true ∧ fits tq vb = true)
        (fun m m3 => Holds tp va m3 ∧ Holds tq vb m3 ∧
          (∀ x ∈ flattenNeed tp ++ flattenNeed tq, HoonMap.get m3 x = tv x) ∧
          ∀ x, x < g.re → x ∉ flattenNeed tp ++ flattenNeed tq → HoonMap.get m3 x = HoonMap.get m x)) ∧
    DefsG g g2 (fun x => x ∈ flattenNeed tp ++ flattenNeed tq) ∧
    UseG g g2 o (fun x => x ∈ flattenNeed p ++ flattenNeed q ∨ x ∈ flattenNeed tp ++ flattenNeed tq) := by
  have hdj := (List.nodup_append.1 hnd).2.2
  obtain ⟨s1, S1, D1, U1⟩ := ihp g g1 h1 ⟨hok, ho, fun x hx => hl x (List.mem_append_left _ hx),
    fun x hx => ht x (List.mem_append_left _ hx), (List.nodup_append.1 hnd).1,
    fun x hx hx' => hap x (List.mem_append_left _ hx) (List.mem_append_left _ hx'), hlp,
    fun x hx => hlc x (List.mem_append_left _ hx), fun x hx => htn x (List.mem_append_left _ hx)⟩
  obtain ⟨s2, S2, D2, U2⟩ := ihq g1 g2 h2 ⟨s1.ok hok, Nat.lt_of_lt_of_le ho s1.bo_le,
    fun x hx => Nat.lt_of_lt_of_le (hl x (List.mem_append_right _ hx)) s1.re_le,
    fun x hx => s1.treg (ht x (List.mem_append_right _ hx)), (List.nodup_append.1 hnd).2.1,
    fun x hx hx' => hap x (List.mem_append_right _ hx) (List.mem_append_right _ hx'), hlq,
    fun x hx => (s1.treg ⟨hl x (List.mem_append_right _ hx), hlc x (List.mem_append_right _ hx)⟩).2,
    fun x hx => D1 x (ht x (List.mem_append_right _ hx)).1 (fun h => hdj x h x hx rfl)
      (htn x (List.mem_append_right _ hx))⟩
  have s2' := s1.retag (g0 := g) (T0 := (· = o)) ho s2
  refine ⟨s1.trans s2' (fun x _ h => h), fun va vb ml Hp Hq => ?_,
    (D1.wide (fun x _ h => List.mem_append_left _ h)).trans D2 s1.re_le
      (fun x _ h => List.mem_append_right _ h),
    UseG.trans hok
      (U1.wide (fun x hx => Or.inr (hx.imp (List.mem_append_left _) (List.mem_append_left _)))) s1.toU U2 s2.toU
      (Or.inl rfl) (fun x hx => Or.inr (hx.imp (List.mem_append_right _) (List.mem_append_right _)))⟩
  obtain ⟨tv1, sem1⟩ := S1 va ml Hp
  obtain ⟨tv2, sem2⟩ := S2 vb ml Hq
  refine ⟨fun x => if x ∈ flattenNeed tp then tv1 x else tv2 x, ?_⟩
  have sem2' : Sem g1 g2 o (Pin (Need.pair p q) ml) (fits tq vb = true) (Good g1.re tq vb tv2) :=
    sem2.mono (fun m h x hx => h x (List.mem_append_right _ hx)) Iff.rfl (fun _ _ _ h => h)
  have hseq := Sem.seq hok ho s1 s2 sem1 sem2' (fun m m1 hp hr x hx => by
    have hx' : x ∈ flattenNeed p ++ flattenNeed q := List.mem_append_left _ hx
    rw [hr.2.2 x (Nat.lt_of_lt_of_le (hl x hx') s1.re_le)
      (fun h => hap x hx' (List.mem_append_right _ h))]
    exact hp x hx')
  refine hseq.mono (fun _ h => h) Iff.rfl ?_
  rintro m m3 _ ⟨m1, ⟨hq1, hq2, hq3⟩, hp1, hp2, hp3⟩
  have keep : ∀ x ∈ flattenNeed tq, HoonMap.get m3 x = HoonMap.get m1 x := fun x hx =>
    hp3 x (ht x (List.mem_append_right _ hx)).1 (fun h => hdj x h x hx rfl)
  refine ⟨hp1, Holds.congr tq vb m1 m3 keep hq1, ?_, ?_⟩
  · intro x hx
    by_cases hxp : x ∈ flattenNeed tp
    · simp only [hxp, if_true]; exact hp2 x hxp
    · simp only [hxp, if_false]
      have hxq : x ∈ flattenNeed tq := (List.mem_append.1 hx).resolve_left hxp
      rw [keep x hxq]; exact hq2 x hxq
  · intro x hx hn
    rw [hp3 x hx (fun h => hn (List.mem_append_left _ h)),
      hq3 x (Nat.lt_of_lt_of_le hx s1.re_le) (fun h => hn (List.mem_append_right _ h))]

/-- **A pair against a pair** (Hoon lines 4996 to 4998). -/
theorem meetLaw_pair_pair {o : Nat} {p q tp tq : Need} {r1 r2 : CM TM Unit} (ihp : MeetLaw r1 o p tp)
    (ihq : MeetLaw r2 o q tq) : MeetLaw (do r1; r2) o (Need.pair p q) (Need.pair tp tq) := by
  intro g g' h pre
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  obtain ⟨st, S, DF, UF⟩ := meet_halves ihp ihq g g1 g' h1 h2 pre.ok pre.ho pre.lreg pre.treg pre.nodup pre.apart
    (laxIn_pair pre.lax).1 (laxIn_pair pre.lax).2 pre.lnc pre.tnd
  refine ⟨st, fun v ml hh => ?_, DF, UF⟩
  obtain ⟨va, vb, rfl, Hp, Hq⟩ := Holds.pair_inv hh
  obtain ⟨tv, sem⟩ := S va vb ml Hp Hq
  refine ⟨tv, sem.mono (fun _ h => h) (by simp [fits]) ?_⟩
  rintro m m3 _ ⟨a, b, c, d⟩
  exact ⟨⟨a, b⟩, c, d⟩

/-- **A pair against a `%lax` part** (Hoon lines 5004 to 5007): the flag gets 1, and the halves are met. -/
theorem meetLaw_pair_lax {o gt r : Nat} {p q th tt : Need} {r1 r2 : CM TM Unit} (ihp : MeetLaw r1 o p th)
    (ihq : MeetLaw r2 o q tt) :
    MeetLaw (do addOps o (laxPartsOps gt r); r1; r2) o (Need.pair p q) (Need.lax gt r th tt) := by
  intro g g' h pre
  obtain ⟨_, gA, hA, h⟩ := bindC_some h
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hnd' : (gt :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := pre.nodup
  have hg := (List.nodup_cons.1 hnd').1
  have hr := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1
  have hnd2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
  have hin : ∀ x ∈ flattenNeed th ++ flattenNeed tt, x ∈ flattenNeed (Need.lax gt r th tt) := fun x hx => by
    simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
  have hgt := pre.treg gt (by simp [flattenNeed])
  have hrt := pre.treg r (by simp [flattenNeed])
  obtain ⟨sA, hcA, hreA, _, huA⟩ := step_addOps hA pre.ok (fun p hp x hx => by
    simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [Opt.poleRegs, List.mem_singleton] at hx <;> subst hx
    · exact hgt.1
    · exact hrt.1) (fun tag => HoonMap.get g.tags o = some tag)
    (OpsCel.of_noSplit (fun p hp => by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl))
    (fun d hd => by
      simp only [opDsts, laxPartsOps, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hgt.2
      · exact hrt.2)
    (by
      show [gt, r].Nodup
      exact List.nodup_cons.2 ⟨fun hm => hg (by rw [List.mem_singleton.1 hm]; exact List.mem_cons_self),
        nodup_one r⟩)
    (fun d hd => by
      simp only [opDsts, laxPartsOps, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact (pre.tnd _ (by simp [flattenNeed])).fresh hgt.2
      · exact (pre.tnd _ (by simp [flattenNeed])).fresh hrt.2)
  have UA : UseG g gA o (fun x => x ∈ flattenNeed (Need.pair p q) ∨ x ∈ flattenNeed (Need.lax gt r th tt)) :=
    useG_leaf (g2 := g) pre.ok (sA.ok pre.ok) rfl hA huA hcA (fun _ _ h => Or.inl h) (fun p hp x hx => Or.inr (by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Opt.poleRegs, List.mem_singleton] at hx <;> subst hx
      · rw [unproxy_fix hgt.2]; exact Or.inr (by simp [flattenNeed])
      · rw [unproxy_fix hrt.2]; exact Or.inr (by simp [flattenNeed])))
  have eK : (laxPartsOps gt r).map (renPole (unproxy g.cond)) = [Pole.imm (A 1) gt, Pole.imm (A 0) r] := by
    simp only [laxPartsOps, List.map_cons, List.map_nil, renPole, unproxy_fix hgt.2, unproxy_fix hrt.2]
  rw [eK] at huA
  have semA : Sem g gA o (fun _ => True) True
      (fun m m3 => m3 = HoonMap.put (HoonMap.put m gt (some (A 1))) r (some (A 0))) :=
    Sem.ops huA (fun O scry st tr m _ =>
      ⟨fun _ => ⟨_, A 0, runOps_lopS O scry st tr _ m _ rfl, rfl⟩, fun hn => (hn trivial).elim⟩)
  have laxh := laxIn_lax pre.lax
  have DA : DefsG g gA (fun x => x ∈ flattenNeed (Need.lax gt r th tt)) :=
    defsG_addOps hA pre.ok.nodrop g.re _ (fun p hp d hd => Or.inr (by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Opt.aliasDst, Option.some.injEq] at hd <;> subst hd
      · rw [unproxy_fix hgt.2]; simp [flattenNeed]
      · rw [unproxy_fix hrt.2]; simp [flattenNeed]))
  obtain ⟨sH, S, DH, UH⟩ := meet_halves ihp ihq gA g1 g' h1 h2 (sA.ok pre.ok) (Nat.lt_of_lt_of_le pre.ho sA.bo_le)
    (fun x hx => Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le) (fun x hx => sA.treg (pre.treg x (hin x hx))) hnd2
    (fun x hx hx' => pre.apart x hx (hin x hx')) (laxIn_mono th laxh.1) (laxIn_mono tt laxh.2)
    (fun x hx => (sA.treg ⟨pre.lreg x hx, pre.lnc x hx⟩).2)
    (fun x hx => noDB_addOps hA pre.ok.nodrop (pre.tnd x (hin x hx)) (fun p hp d hd => by
      simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Opt.aliasDst, Option.some.injEq] at hd <;> subst hd
      · rw [unproxy_fix hgt.2]; exact fun e => hg (by rw [e]; exact List.mem_cons_of_mem _ hx)
      · rw [unproxy_fix hrt.2]; exact fun e => hr (by rw [e]; exact hx)))
  have sH' := sA.retag (g0 := g) (T0 := (· = o)) pre.ho sH
  refine ⟨sA.trans sH' (fun x _ h => h), fun v ml hh => ?_, DA.trans DH sA.re_le (fun x _ h => hin x h),
    UseG.trans pre.ok UA sA.toU UH sH.toU (Or.inl rfl) (fun x hx => Or.inr (hx.imp id (hin x)))⟩
  obtain ⟨va, vb, rfl, Hp, Hq⟩ := Holds.pair_inv hh
  obtain ⟨tvH, semH⟩ := S va vb ml Hp Hq
  refine ⟨fun x => if x = r then some (some (A 0)) else if x = gt then some (some (A 1)) else tvH x, ?_⟩
  have hseq := Sem.seq pre.ok pre.ho sA sH semA semH (fun _ _ _ _ => trivial)
  refine hseq.mono (fun _ h => h)
    ⟨fun _ => ⟨trivial, fits_inner th va laxh.1, fits_inner tt vb laxh.2⟩, fun _ => fits_lax _ _ _ _ _⟩ ?_
  rintro m m3 _ ⟨m1, ⟨k1, k2, k3, k4⟩, rfl⟩
  have hgn : gt ∉ flattenNeed th ++ flattenNeed tt := fun hx => hg (by simp [hx])
  have hgr : gt ≠ r := fun e => hg (by simp [e])
  have eg : HoonMap.get (HoonMap.put (HoonMap.put m1 gt (some (A 1))) r (some (A 0))) gt = some (some (A 1)) := by
    rw [HoonMap.get_put, if_neg hgr, HoonMap.get_put, if_pos rfl]
  have er : HoonMap.get (HoonMap.put (HoonMap.put m1 gt (some (A 1))) r (some (A 0))) r = some (some (A 0)) := by
    rw [HoonMap.get_put, if_pos rfl]
  have k1' : Holds th va (HoonMap.put (HoonMap.put m1 gt (some (A 1))) r (some (A 0))) :=
    (k1.put (fun hx => hgn (List.mem_append_left _ hx)) _).put (fun hx => hr (List.mem_append_left _ hx)) _
  have k2' : Holds tt vb (HoonMap.put (HoonMap.put m1 gt (some (A 1))) r (some (A 0))) :=
    (k2.put (fun hx => hgn (List.mem_append_right _ hx)) _).put (fun hx => hr (List.mem_append_right _ hx)) _
  have hother : ∀ x, x ≠ gt → x ≠ r →
      HoonMap.get (HoonMap.put (HoonMap.put m1 gt (some (A 1))) r (some (A 0))) x = HoonMap.get m1 x := fun x a b => by
    rw [HoonMap.get_put, if_neg b, HoonMap.get_put, if_neg a]
  refine ⟨Holds.lax_iff.2 ⟨?_, Or.inr ⟨eg, va, vb, rfl, k1', k2'⟩⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, eg⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, er⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact Holds.defd th va _ k1' x hx
        · exact Holds.defd tt vb _ k2' x hx
  · intro x hx
    have hx' : x ∈ gt :: r :: (flattenNeed th ++ flattenNeed tt) := hx
    by_cases hxr : x = r
    · subst hxr; simp only [if_true]; exact er
    · by_cases hxg : x = gt
      · subst hxg; simp only [hxr, if_false, if_true]; exact eg
      · simp only [hxr, hxg, if_false]
        rw [hother x hxg hxr]
        have hx'' : x ∈ flattenNeed th ++ flattenNeed tt := by
          simp only [List.mem_cons] at hx'
          rcases hx' with h | h | h
          · exact (hxg h).elim
          · exact (hxr h).elim
          · exact h
        exact k3 x hx''
  · intro x hx hn
    have hxg : x ≠ gt := fun e => hn (by rw [e]; simp [flattenNeed])
    have hxr : x ≠ r := fun e => hn (by rw [e]; simp [flattenNeed])
    rw [hother x hxg hxr]
    exact k4 x (by rw [hreA]; exact hx) (fun h => hn (hin x h))

/-- **A pair against a `%both`** (Hoon lines 4999 to 5003): the noun whole into the register, then the halves. -/
theorem meetLaw_pair_both {o rt : Nat} {p q th tt : Need} {rw' r1 r2 : CM TM Unit}
    (ihw : MeetLaw rw' o (Need.pair p q) (Need.this rt)) (ihp : MeetLaw r1 o p th) (ihq : MeetLaw r2 o q tt) :
    MeetLaw (do rw'; r1; r2) o (Need.pair p q) (Need.both rt th tt) := by
  intro g g' h pre
  obtain ⟨_, gA, hA, h⟩ := bindC_some h
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hnd' : (rt :: (flattenNeed th ++ flattenNeed tt)).Nodup := pre.nodup
  have hrn := (List.nodup_cons.1 hnd').1
  have hnd2 := (List.nodup_cons.1 hnd').2
  have hin : ∀ x ∈ flattenNeed th ++ flattenNeed tt, x ∈ flattenNeed (Need.both rt th tt) := fun x hx => by
    simp only [flattenNeed, List.mem_cons]; exact Or.inr hx
  have hrt := pre.treg rt (by simp [flattenNeed])
  obtain ⟨sA, SA, DA, UA⟩ := ihw g gA hA ⟨pre.ok, pre.ho, pre.lreg,
    fun x hx => by simp only [flattenNeed, List.mem_singleton] at hx; subst hx; exact hrt,
    by simp [flattenNeed], fun x hx hx' => by
      simp only [flattenNeed, List.mem_singleton] at hx'
      exact pre.apart x hx (by rw [hx']; simp [flattenNeed]), rfl, pre.lnc,
    fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx; subst hx; exact pre.tnd _ (by simp [flattenNeed])⟩
  have lb := laxIn_both pre.lax
  obtain ⟨sH, S, DH, UH⟩ := meet_halves ihp ihq gA g1 g' h1 h2 (sA.ok pre.ok) (Nat.lt_of_lt_of_le pre.ho sA.bo_le)
    (fun x hx => Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le) (fun x hx => sA.treg (pre.treg x (hin x hx))) hnd2
    (fun x hx hx' => pre.apart x hx (hin x hx')) lb.1 lb.2
    (fun x hx => (sA.treg ⟨pre.lreg x hx, pre.lnc x hx⟩).2)
    (fun x hx => DA x (pre.treg x (hin x hx)).1 (fun h => by
      simp only [flattenNeed, List.mem_singleton] at h
      exact hrn (by rw [← h]; exact hx)) (pre.tnd x (hin x hx)))
  have sH' := sA.retag (g0 := g) (T0 := (· = o)) pre.ho sH
  refine ⟨sA.trans sH' (fun x _ h => h), fun v ml hh => ?_,
    (DA.wide (fun x _ h => by
      simp only [flattenNeed, List.mem_singleton] at h
      simp only [flattenNeed, List.mem_cons]; exact Or.inl h)).trans DH sA.re_le (fun x _ h => hin x h),
    UseG.trans pre.ok (UA.wide (fun x hx => Or.inr (hx.imp id (fun h => by
      simp only [flattenNeed, List.mem_singleton] at h
      simp only [flattenNeed, List.mem_cons]; exact Or.inl h)))) sA.toU UH sH.toU (Or.inl rfl)
      (fun x hx => Or.inr (hx.imp id (hin x)))⟩
  obtain ⟨va, vb, rfl, Hp, Hq⟩ := Holds.pair_inv hh
  obtain ⟨tvA, semA⟩ := SA (Noun.cell va vb) ml hh
  obtain ⟨tvH, semH⟩ := S va vb ml Hp Hq
  refine ⟨fun x => if x = rt then tvA x else tvH x, ?_⟩
  have hseq := Sem.seq pre.ok pre.ho sA sH semA semH (fun m m1 hp hr x hx => by
    rw [hr.2.2.2 x (Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le) (fun h => pre.apart x hx (hin x h))]
    exact hp x hx)
  refine hseq.mono (fun _ h => h)
    ⟨fun hf => ⟨fits_this rt _, by simpa [fits] using hf⟩, fun hf => by simpa [fits] using hf.2⟩ ?_
  rintro m m3 _ ⟨m1, ⟨k1, k2, k3, k4⟩, w1, w2, w3⟩
  have keep : ∀ x ∈ flattenNeed th ++ flattenNeed tt, HoonMap.get m3 x = HoonMap.get m1 x := fun x hx =>
    w3 x (pre.treg x (hin x hx)).1 (fun h => by
      simp only [flattenNeed, List.mem_singleton] at h
      exact hrn (by rw [← h]; exact hx))
  refine ⟨⟨Holds.this_iff.1 w1, Holds.congr th va m1 m3 (fun x hx => keep x (List.mem_append_left _ hx)) k1,
    Holds.congr tt vb m1 m3 (fun x hx => keep x (List.mem_append_right _ hx)) k2⟩, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ rt :: (flattenNeed th ++ flattenNeed tt) := hx
    by_cases hxr : x = rt
    · subst hxr; simp only [if_true]; exact w2 x (by simp [flattenNeed])
    · simp only [hxr, if_false]
      have hx'' : x ∈ flattenNeed th ++ flattenNeed tt := (List.mem_cons.1 hx').resolve_left hxr
      rw [keep x hx'']; exact k3 x hx''
  · intro x hx hn
    rw [w3 x hx (fun h => by
      simp only [flattenNeed, List.mem_singleton] at h
      exact hn (by rw [h]; simp [flattenNeed]))]
    exact k4 x (Nat.lt_of_lt_of_le hx sA.re_le) (fun h => hn (hin x h))

/-! ## 5. `+whole-into` -/

theorem runOps_con (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (h t d : Nat) (m : Regs) (a b : Noun)
    (hh : read h m = some a) (ht : read t m = some b) :
    runOps O scry st m tr [Pole.con h t d] =
      some (Tone.zero (A 0), HoonMap.put m d (some (Noun.cell a b)), tr, st) := by
  simp [runOps, execPole, localPole, store, hh, ht]

/-- **A noun whole in one register, wanted whole** (Hoon lines 5055 to 5057): the ops of `+meet-moves`. -/
theorem wholeLaw_this (o r d : Nat) :
    MeetLaw (do let s ← proxy r o; addOps o [Pole.mov s d]) o (Need.this r) (Need.this d) := by
  have e : (do let s ← proxy r o; addOps o [Pole.mov s d] : CM TM Unit) =
      (do let ops ← meetMoves o (Need.this r) (Need.this d); addOps o ops) := by
    simp only [meetMoves, bind_assoc, pure_bind]
  rw [e]
  exact meetLaw_moves o (Need.this r) (Need.this d)

/-- **A noun in parts, wanted whole** (Hoon lines 5058 to 5064): two new registers for the halves and a cons. -/
theorem wholeLaw_pair {o d : Nat} {p q : Need} {rp rq : Nat → CM TM Unit}
    (ihp : ∀ x, MeetLaw (rp x) o p (Need.this x)) (ihq : ∀ x, MeetLaw (rq x) o q (Need.this x)) :
    MeetLaw (do let h ← re; let t ← re; addOps o [Pole.con h t d]; rp h; rq t) o (Need.pair p q)
      (Need.this d) := by
  intro g g' h pre
  obtain ⟨hh, ga, e1, h⟩ := bindC_some h
  have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (hh, ga) := e1
  cases e1'
  obtain ⟨tt, gb, e2, h⟩ := bindC_some h
  have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (tt, gb) := e2
  cases e2'
  obtain ⟨_, gA, hA, h⟩ := bindC_some h
  obtain ⟨_, g1, h1, h2⟩ := bindC_some h
  have hdt := pre.treg d (by simp [flattenNeed])
  have nh : HoonMap.get g.cond g.re = none := pre.ok.cond_none (Nat.le_refl _)
  have nt : HoonMap.get g.cond (g.re + 1) = none := pre.ok.cond_none (Nat.le_succ _)
  obtain ⟨sA, hcA, hreA, huA⟩ := leaf_ops (Tg := fun tag => HoonMap.get g.tags o = some tag)
    (g2 := { g with re := g.re + 1 + 1 }) pre.ok pre.ho rfl (by show g.re ≤ g.re + 1 + 1; omega) (fun _ _ => rfl)
    (fun _ _ h => Or.inl h) hA (fun p hp x hx => by
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      show x < g.re + 1 + 1
      have := hdt.1
      rcases hx with rfl | rfl | rfl <;> omega)
    (fun _ _ h => Or.inl h) (OpsCel.of_noSplit (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; rfl))
    (fun x hx => by
      simp only [opDsts, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_singleton] at hx
      subst hx; exact hdt.2)
    (by show [d].Nodup; exact nodup_one d)
    (fun x hx => by
      simp only [opDsts, List.filterMap_cons, Opt.aliasDst, List.filterMap_nil, List.mem_singleton] at hx
      subst hx; exact (pre.tnd _ (by simp [flattenNeed])).fresh hdt.2)
  have UA : UseG g gA o (fun x => x ∈ flattenNeed (Need.pair p q) ∨ x ∈ flattenNeed (Need.this d)) :=
    useG_leaf (g2 := { g with re := g.re + 1 + 1 }) pre.ok (sA.ok pre.ok) rfl hA huA hcA
      (fun _ _ h => Or.inl h) (fun p hp x hx => by
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        show g.re ≤ unproxy g.cond x ∨ _
        rcases hx with rfl | rfl | rfl
        · rw [unproxy_fix nh]; exact Or.inl (Nat.le_refl _)
        · rw [unproxy_fix nt]; exact Or.inl (Nat.le_succ _)
        · rw [unproxy_fix hdt.2]; exact Or.inr (Or.inr (by simp [flattenNeed])))
  have eK : [Pole.con g.re (g.re + 1) d].map (renPole (unproxy g.cond)) = [Pole.con g.re (g.re + 1) d] := by
    simp only [List.map_cons, List.map_nil, renPole, unproxy_fix nh, unproxy_fix nt, unproxy_fix hdt.2]
  have huA' : ∀ b, HoonMap.get (unpM g) o = some b →
      HoonMap.get (unpM gA) o = some ⟨b.par, [Pole.con g.re (g.re + 1) d] ++ b.body, b.fin⟩ := fun b hb => by
    rw [← eK]; exact huA b hb
  have hreA' : gA.re = g.re + 1 + 1 := hreA
  have hcA' : gA.cond = g.cond := hcA
  have DA : DefsG g gA (fun x => x ∈ flattenNeed (Need.this d)) :=
    leaf_dfs (g2 := { g with re := g.re + 1 + 1 }) pre.ok rfl (by show g.re ≤ g.re + 1 + 1; omega)
      (fun _ _ => rfl) hA _ (fun p hp x hx => Or.inr (by
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Opt.aliasDst, Option.some.injEq] at hx
        subst hx
        show unproxy g.cond d ∈ _
        rw [unproxy_fix hdt.2]; simp [flattenNeed]))
  obtain ⟨sH, S, DH, UH⟩ := meet_halves (ihp g.re) (ihq (g.re + 1)) gA g1 g' h1 h2 (sA.ok pre.ok)
    (Nat.lt_of_lt_of_le pre.ho sA.bo_le) (fun x hx => Nat.lt_of_lt_of_le (pre.lreg x hx) sA.re_le)
    (fun x hx => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hreA', hcA']
      rcases hx with rfl | rfl
      · exact ⟨by omega, nh⟩
      · exact ⟨by omega, nt⟩)
    (by simp [flattenNeed])
    (fun x hx hx' => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx'
      have := pre.lreg x hx
      omega) rfl rfl (fun x hx => (sA.treg ⟨pre.lreg x hx, pre.lnc x hx⟩).2)
    (fun x hx => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hx' : g.re ≤ x := by rcases hx with rfl | rfl <;> omega
      refine noDB_addOps hA pre.ok.nodrop (pre.ok.noDB_ge hx') (fun p hp d' hd' => ?_)
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [Opt.aliasDst, Option.some.injEq] at hd'
      subst hd'
      show unproxy g.cond _ ≠ x
      rw [unproxy_fix hdt.2]
      have := hdt.1
      omega)
  have sH' := sA.retag (g0 := g) (T0 := (· = o)) pre.ho sH
  refine ⟨sA.trans sH' (fun x _ h => h), fun v ml hh' => ?_, DA.trans DH sA.re_le (fun x hx h => by
    simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega),
    UseG.trans pre.ok UA sA.toU UH sH.toU (Or.inl rfl) (fun x hx => by
      rcases hx with h | h
      · exact Or.inr (Or.inl h)
      · simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at h
        exact Or.inl (by omega))⟩
  obtain ⟨va, vb, rfl, Hp, Hq⟩ := Holds.pair_inv hh'
  obtain ⟨tvH, semH⟩ := S va vb ml Hp Hq
  refine ⟨fun _ => some (some (Noun.cell va vb)), ?_⟩
  have semA : Sem g gA o
      (fun m => HoonMap.get m g.re = some (some va) ∧ HoonMap.get m (g.re + 1) = some (some vb)) True
      (fun m m3 => m3 = HoonMap.put m d (some (Noun.cell va vb))) :=
    Sem.ops huA' (fun O scry st tr m hm =>
      ⟨fun _ => ⟨_, A 0, runOps_con O scry st tr _ _ d m va vb (read_of_get hm.1) (read_of_get hm.2), rfl⟩,
        fun hn => (hn trivial).elim⟩)
  have hseq := Sem.seq pre.ok pre.ho sA sH semA semH (fun m m1 _ hr =>
    ⟨Holds.this_iff.1 hr.1, Holds.this_iff.1 hr.2.1⟩)
  refine hseq.mono (fun _ h => h)
    ⟨fun _ => ⟨trivial, fits_this _ _, fits_this _ _⟩, fun _ => fits_this _ _⟩ ?_
  rintro m m3 _ ⟨m1, ⟨_, _, _, k4⟩, rfl⟩
  refine ⟨Holds.this_iff.2 (by rw [HoonMap.get_put, if_pos rfl]), fun x hx => ?_, fun x hx hn => ?_⟩
  · simp only [flattenNeed, List.mem_singleton] at hx
    subst hx
    rw [HoonMap.get_put, if_pos rfl]
  · have hxd : x ≠ d := fun e => hn (by rw [e]; simp [flattenNeed])
    rw [HoonMap.get_put, if_neg hxd]
    exact k4 x (by rw [hreA']; omega) (fun h => by
      simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      omega)

end Formalization.SkaModel.RunSpec
