import lemmas.Fin.FinQRetPure
import lemmas.Fin.FinPureFuel
import lemmas.Fin.FinDetDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # A nomm that `+eval-finalized` classes pure runs STATICALLY (track FIN, run seventeen, 2026-12-22)

`efGo_pure` (`FinEnvPure.lean`) says of a nomm that the trap `nomm-loop` of `+eval-finalized` answers `pure`:
whenever its run ends, it returns.  The trap answers `pure` only where the nomm has no branch (`%6`), no `%4`, no
`%12`, no indirect call and no static hint, where every fetch and every edit finds its axis in every subject
that fits (`+have`), and where every callee is flagged pure already.  So much more is true, and it is ONE
syntactic fact:

  **the reference gives the nomm a product from ONE fuel `N` on and nothing below it, the same `N` on every
  subject that fits the sock, at every trace and at every scry gate; the product does not depend on the trace or
  on the gate** (`efGo_static`, `StaticAt`).

Both halves that the other tracks need follow from it with no further induction:

* (PURE-T) (the total half, `lemmas/Bwd/BwdPure.lean`): the run ends (`PureBellN.ev`);
* (PURE-U) (the uniform half, `FinDetTree.lean`): a product at a fuel on one subject that fits is a product at the
  same fuel on every other one (`PureBellN.toPureU`, `pureU_of_static`);
* (PURE) itself (`PureBellN.toPure`).

The second part walks the pokes: `InvPS` = `InvP` and `FlagStatic` of the flags of the state, kept by every poke
(`invPS_reachI_armsI`), so (PURE-U) at the table of the driver read off a state of the pokes takes no premise
(`pureU_tabX`).

Executed first (row P17 of the report, section 78.2): on the flagged bells of three tables, every subject of the
pool, three traces: a product at the static fuel and nothing one below, 0 false. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.PokeF

/-! ## 1. A static answer -/

/-- At the fuel `n`, an answer that is the product `v` from the fuel `N` on and nothing below it. -/
def StatP (o : Option Tone) (N n : Nat) (v : Noun) : Prop :=
  (N ≤ n → o = some (Tone.zero v)) ∧ (n < N → o = none)

theorem stat_const (v : Noun) (n : Nat) : StatP (some (Tone.zero v)) 0 n v :=
  ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero n)⟩

theorem stat_bind {o : Option Tone} {kk : Noun → Option Tone} {N1 N2 n : Nat} {a r : Noun}
    (hF : StatP o N1 n a) (hK : StatP (kk a) N2 n r) : StatP (tbind o kk) (max N1 N2) n r := by
  constructor
  · intro h
    rw [hF.1 (by omega)]
    exact hK.1 (by omega)
  · intro h
    by_cases h1 : n < N1
    · rw [hF.2 h1]; rfl
    · rw [hF.1 (by omega)]
      exact hK.2 (by omega)

/-- **The nomm runs statically on `x`, with the product `v`**: at every scry gate and every trace the reference
answers the product `v` from the fuel `N` on and nothing below it. -/
def StatV (code : Bell → Option Nomm) (nm : Nomm) (N : Nat) (x v : Noun) : Prop :=
  ∀ (gul : Noun) (t : Trace) (n : Nat), StatP (nommF libT gul code n t x nm) N n v

/-- **The nomm runs statically on `x` at the fuel `N`.** -/
def StaticAt (code : Bell → Option Nomm) (nm : Nomm) (N : Nat) (x : Noun) : Prop :=
  ∃ v, StatV code nm N x v

theorem statV_step {code : Bell → Option Nomm} {nm : Nomm} {N : Nat} {x v : Noun}
    (h : ∀ (gul : Noun) (t : Trace) (k : Nat),
      StatP (nommStep libT gul code (nommF libT gul code k) (minkF libT gul k) t x nm) N k v) :
    StatV code nm (N + 1) x v := by
  intro gul t n
  cases n with
  | zero => exact ⟨fun h' => absurd h' (by omega), fun _ => rfl⟩
  | succ k => exact ⟨fun h' => (h gul t k).1 (by omega), fun h' => (h gul t k).2 (by omega)⟩

/-- The product of a static run, at the static fuel. -/
theorem StatV.at {code : Bell → Option Nomm} {nm : Nomm} {N : Nat} {x v : Noun} (h : StatV code nm N x v)
    (gul : Noun) (t : Trace) : nommF libT gul code N t x nm = some (Tone.zero v) :=
  (h gul t N).1 (Nat.le_refl N)

/-- An answer of a static run is its product, and its fuel is at least the static one. -/
theorem StatV.of_some {code : Bell → Option Nomm} {nm : Nomm} {N : Nat} {x v : Noun} (h : StatV code nm N x v)
    {gul : Noun} {t : Trace} {n : Nat} {r : Tone} (hr : nommF libT gul code n t x nm = some r) :
    N ≤ n ∧ r = Tone.zero v := by
  by_cases hn : n < N
  · rw [(h gul t n).2 hn] at hr; cases hr
  · have hle : N ≤ n := by omega
    rw [(h gul t n).1 hle] at hr
    cases hr
    exact ⟨hle, rfl⟩

/-- **A bell runs statically**: one fuel of the reference for every subject that fits it, and `+mink` on its
formula returns at the same fuels on every subject that fits it ((FUEL-SAME); the second half is not a
consequence of the first: the fuel of the reference by nomm says nothing of the parts the nomm drops.  Run
twenty-one, the ruling of 2026-12-23 on (PURE-UM)). -/
def PureBellN (code : Bell → Option Nomm) (b : Bell) : Prop :=
  ∀ nb, code b = some nb → (∃ N, ∀ x, SkaModel.Fits b.less x → StaticAt code nb N x) ∧
    FuelSame libT (SkaModel.Fits b.less) b.fol

/-- Every `&` of the flags `pure` of a flag table is a bell that runs statically. -/
def FlagStatic (code : Bell → Option Nomm) (ft : FlagTab) : Prop :=
  ∀ b tot, ft b = some (true, tot) → PureBellN code b

/-- (PURE) of a bell that runs statically. -/
theorem PureBellN.toPure {code : Bell → Option Nomm} {b : Bell} (h : PureBellN code b) : PureBell (gul := gul) code b := by
  intro nb hnb x hx m t r hr
  obtain ⟨⟨N, hN⟩, -⟩ := h nb hnb
  obtain ⟨v, hv⟩ := hN x hx
  exact ⟨v, (hv.of_some hr).2⟩

theorem FlagStatic.toSound {code : Bell → Option Nomm} {ft : FlagTab} (h : FlagStatic code ft) :
    FlagSound (gul := gul) code ft :=
  fun b tot hb => (h b tot hb).toPure

/-- **(PURE-T) of a bell that runs statically**: its run ends in a product, at every gate and every trace. -/
theorem PureBellN.ev {code : Bell → Option Nomm} {b : Bell} (h : PureBellN code b) {nb : Nomm}
    (hnb : code b = some nb) {x : Noun} (hx : SkaModel.Fits b.less x) (gul : Noun) (t : Trace) :
    ∃ v, SkaModel.Ev (fun m => nommF libT gul code m t x nb) (Tone.zero v) := by
  obtain ⟨⟨N, hN⟩, -⟩ := h nb hnb
  obtain ⟨v, hv⟩ := hN x hx
  exact ⟨v, N, fun m hm => (hv gul t m).1 hm⟩

/-- **(PURE-U) of a bell that runs statically**: a product at a fuel on one subject that fits is a product at the
same fuel on every other one, at any two traces and any two gates. -/
theorem PureBellN.uniform {code : Bell → Option Nomm} {b : Bell} (h : PureBellN code b) {nb : Nomm}
    (hnb : code b = some nb) {s s' : Noun} (hs : SkaModel.Fits b.less s) (hs' : SkaModel.Fits b.less s')
    {gul gul' : Noun} {t : Trace} (t' : Trace) {n : Nat} {r : Tone}
    (hr : nommF libT gul code n t s nb = some r) :
    ∃ v v', r = Tone.zero v ∧ nommF libT gul' code n t' s' nb = some (Tone.zero v') := by
  obtain ⟨⟨N, hN⟩, -⟩ := h nb hnb
  obtain ⟨v, hv⟩ := hN s hs
  obtain ⟨v', hv'⟩ := hN s' hs'
  obtain ⟨hle, rfl⟩ := hv.of_some hr
  exact ⟨v, v', rfl, (hv' gul' t' n).1 hle⟩

/-! ## 2. The trap `nomm-loop` of `+eval-finalized` -/

/-- The product of a static run fits the sock that the trap gives. -/
theorem fits_of_stat {code : Bell → Option Nomm} {nm : Nomm} {N : Nat} {x v : Noun} {s : Sock}
    (hp : ∀ m t r, nommF libT gul code m t x nm = some r → ∃ w, r = Tone.zero w ∧ SkaModel.Fits s w)
    (hs : StatV code nm N x v) : SkaModel.Fits s v := by
  obtain ⟨w, e, hw⟩ := hp N [] _ (hs.at gul [])
  cases e
  exact hw

/-- **The trap `nomm-loop` answers `pure` only on a nomm that runs statically**: where it answers `&` on a normal
sock, there is ONE fuel from which the reference gives a product on every subject that fits the sock, at every
trace and every scry gate, and below which it gives nothing; the product is the same at every trace and gate. -/
theorem efGo_static {code : Bell → Option Nomm} (hc : CodeOK libT code) {ft : FlagTab}
    (hft : FlagStatic code ft) :
    ∀ (nm : Nomm) (sub s : Sock) (tot : Bool), efGo ft sub nm = some (s, true, tot) → sockNorm sub = true →
      ∃ N, ∀ x, SkaModel.Fits sub x → Ann code nm x → StaticAt code nm N x := by
  have hS : FlagSound code ft := hft.toSound
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    obtain ⟨Np, gp⟩ := ihp sub sp tp hp hn
    obtain ⟨Nq, gq⟩ := ihq sub sq tq hq hn
    refine ⟨max Np (max Nq 0) + 1, fun x hx ha => ?_⟩
    obtain ⟨hap, haq⟩ := ha.cons
    obtain ⟨a, sa⟩ := gp x hx hap
    obtain ⟨b, sb⟩ := gq x hx haq
    refine ⟨C a b, statV_step fun gul t k => ?_⟩
    simp only [nommStep]
    refine stat_bind (sa gul t k) ?_
    refine stat_bind (sb gul t k) ?_
    exact stat_const _ _
  | n0 ax =>
    intro sub s tot h hn
    simp only [efGo] at h
    by_cases h0 : ax = 0
    · rw [if_pos h0] at h; simp at h
    · rw [if_neg h0] at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨s', hp, g, hh, rfl, rfl, -⟩ := h
      have hh' : haveAx sub ax = true := by
        unfold haveO at hh
        rw [if_neg h0] at hh
        simpa using hh
      refine ⟨0 + 1, fun x hx _ => ?_⟩
      obtain ⟨v, hv⟩ := haveAx_slot ax sub x (by omega) hh' hn hx
      refine ⟨v, statV_step fun gul t k => ?_⟩
      simp only [nommStep, hv]
      exact stat_const _ _
  | n1 k =>
    intro sub s tot h hn
    refine ⟨0 + 1, fun x _ _ => ⟨k, statV_step fun gul t n => ?_⟩⟩
    simp only [nommStep]
    exact stat_const _ _
  | n2 p q info ihp ihq =>
    intro sub s tot h hn
    cases info with
    | none =>
      exfalso
      simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨pu, h1, to, -, -, e, -⟩ := h
      subst e
      have := (andS_true (andS_true h1).2).2
      cases this
    | some i =>
      obtain ⟨bl, key⟩ := i
      have hpure := (efGo_pure (gul := A 0) hc hS (Nomm.n2 p q (some (bl, key))) sub s tot h hn)
      simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
      subst e
      obtain ⟨hA, hB⟩ := andS_true h1
      obtain ⟨hB, hI⟩ := andS_true hB
      obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
      obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
      obtain ⟨⟨ib, it⟩, hfb, hib⟩ := Option.map_eq_some_iff.1 hI
      have e1 : pp = true := hpp
      have e2 : pq = true := hpq
      have e3 : ib = true := hib
      subst e1 e2 e3
      obtain ⟨Np, gp⟩ := ihp sub sp tp hp hn
      obtain ⟨Nq, gq⟩ := ihq sub sq tq hq hn
      cases hcb : code bl with
      | none =>
        refine ⟨0, fun x hx ha => ?_⟩
        obtain ⟨-, -, nb, hnb, -⟩ := ha.direct (gul := A 0) hc
        rw [hcb] at hnb
        cases hnb
      | some nb =>
        obtain ⟨⟨Nb, gb⟩, -⟩ := hft bl it hfb nb hcb
        refine ⟨max Np (max Nq Nb) + 1, fun x hx ha => ?_⟩
        obtain ⟨hap, haq, nb', hnb', hfit⟩ := ha.direct hc
        obtain ⟨a, sa⟩ := gp x hx hap
        obtain ⟨g, sg⟩ := gq x hx haq
        obtain ⟨v, sv⟩ := gb a (hfit Np [] a (sa.at (A 0) []))
        refine ⟨v, statV_step fun gul t k => ?_⟩
        simp only [nommStep]
        refine stat_bind (sa gul t k) ?_
        refine stat_bind (sg gul t k) ?_
        rw [hcb]
        exact sv gul t k
  | n3 p ih =>
    intro sub s tot h hn
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, rfl, hpp, -⟩ := h
    have e1 : pp = true := hpp
    subst e1
    obtain ⟨Np, gp⟩ := ih sub sp tp hp hn
    refine ⟨max Np 0 + 1, fun x hx ha => ?_⟩
    obtain ⟨a, sa⟩ := gp x hx ha.three
    refine ⟨wut a, statV_step fun gul t k => ?_⟩
    simp only [nommStep]
    refine stat_bind (sa gul t k) ?_
    exact stat_const _ _
  | n4 p _ =>
    intro sub s tot h _
    simp [efGo] at h
  | n5 p q ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
    subst e
    obtain ⟨hA, hB⟩ := andS_true h1
    obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
    obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
    have e1 : pp = true := hpp
    have e2 : pq = true := hpq
    subst e1 e2
    obtain ⟨Np, gp⟩ := ihp sub sp tp hp hn
    obtain ⟨Nq, gq⟩ := ihq sub sq tq hq hn
    refine ⟨max Np (max Nq 0) + 1, fun x hx ha => ?_⟩
    obtain ⟨hap, haq⟩ := ha.five
    obtain ⟨a, sa⟩ := gp x hx hap
    obtain ⟨b, sb⟩ := gq x hx haq
    refine ⟨eqCode a b, statV_step fun gul t k => ?_⟩
    simp only [nommStep]
    refine stat_bind (sa gul t k) ?_
    refine stat_bind (sb gul t k) ?_
    exact stat_const _ _
  | n6 p q r _ _ _ =>
    intro sub s tot h _
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, hf, _⟩ := h
    cases hf
  | n7 p q ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    obtain ⟨np, fp⟩ := efGo_pure (gul := A 0) hc hS p sub sp tp hp hn
    obtain ⟨Np, gp⟩ := ihp sub sp tp hp hn
    obtain ⟨Nq, gq⟩ := ihq sp sq tq hq np
    refine ⟨max Np Nq + 1, fun x hx ha => ?_⟩
    obtain ⟨hap, haq⟩ := ha.seven hc
    obtain ⟨a, sa⟩ := gp x hx hap
    have fa : SkaModel.Fits sp a := fits_of_stat (gul := A 0) (fp x hx hap) sa
    obtain ⟨v, sv⟩ := gq a fa (haq Np [] a (sa.at (A 0) []))
    refine ⟨v, statV_step fun gul t k => ?_⟩
    simp only [nommStep]
    refine stat_bind (sa gul t k) ?_
    exact sv gul t k
  | n10 ax v q ihv ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sd, pd, td⟩, hd, ⟨sr, pr, tr⟩, hrq, got, hgot, s', hdarn, rfl, ⟨⟨e1, e2⟩, e3⟩, -⟩ := h
    have e1' : pr = true := e1
    have e2' : pd = true := e2
    subst e1' e2' e3
    have ha0 : ax ≠ 0 := by
      intro e
      rw [e] at hgot
      simp [haveO] at hgot
    have hh : haveAx sr ax = true := by
      unfold haveO at hgot
      rw [if_neg ha0] at hgot
      simpa using hgot
    obtain ⟨nr, fr⟩ := efGo_pure (gul := A 0) hc hS q sub sr tr hrq hn
    obtain ⟨Nd, gd⟩ := ihv sub sd td hd hn
    obtain ⟨Nr, gr⟩ := ihq sub sr tr hrq hn
    refine ⟨max Nr (max Nd 0) + 1, fun x hx ha => ?_⟩
    obtain ⟨hav, haq⟩ := ha.ten
    obtain ⟨tt, st⟩ := gr x hx haq
    obtain ⟨xx, sx⟩ := gd x hx hav
    have ft' : SkaModel.Fits sr tt := fits_of_stat (gul := A 0) (fr x hx haq) st
    obtain ⟨e, he⟩ := haveAx_edit ax sr tt xx (by omega) hh nr ft'
    refine ⟨e, statV_step fun gul t k => ?_⟩
    simp only [nommStep]
    rw [if_neg ha0]
    refine stat_bind (st gul t k) ?_
    refine stat_bind (sx gul t k) ?_
    simp only [he]
    exact stat_const _ _
  | n11s tag q body _ =>
    intro sub s tot h _
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hf, _⟩ := h
    cases hf
  | n11d tag hh q body ihh ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨st, pt, tt⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨⟨-, e1⟩, e2⟩, -⟩ := h
    have e1' : pt = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    obtain ⟨Nh, gh⟩ := ihh sub st tt ht hn
    obtain ⟨Nq, gq⟩ := ihq sub sf tf hf hn
    refine ⟨max Nh (max Nq 0) + 1, fun x hx ha => ?_⟩
    obtain ⟨hah, haq⟩ := ha.hintD
    obtain ⟨c, sc⟩ := gh x hx hah
    obtain ⟨v, sv⟩ := gq x hx haq
    refine ⟨v, statV_step fun gul t k => ?_⟩
    simp only [nommStep]
    refine stat_bind (sc gul t k) ?_
    refine stat_bind (sv gul _ k) ?_
    exact stat_const _ _
  | n12 p q _ _ =>
    intro sub s tot h _
    simp [efGo] at h
  | mean p b q body k ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨st, pt, tt⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pt = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    obtain ⟨Nh, gh⟩ := ihp sub st tt ht hn
    obtain ⟨Nq, gq⟩ := ihq sub sf tf hf hn
    refine ⟨max Nh (max Nq 0) + 1, fun x hx ha => ?_⟩
    obtain ⟨hah, haq⟩ := ha.mean
    obtain ⟨c, sc⟩ := gh x hx hah
    obtain ⟨v, sv⟩ := gq x hx haq
    refine ⟨v, statV_step fun gul t n => ?_⟩
    simp only [nommStep]
    refine stat_bind (sc gul t n) ?_
    refine stat_bind (sv gul _ n) ?_
    exact stat_const _ _

/-! ## 2a. The fuel of `+mink` on a nomm the trap answers `pure` on -/

/-- **The trap answers `pure` only on a nomm of the pure shape** (`Bake.PurN`, `FinPureFuel.lean`), whose callees
are flagged pure. -/
theorem efGo_purN {ft : FlagTab} : ∀ (nm : Nomm) (sub s : Sock) (tot : Bool),
    efGo ft sub nm = some (s, true, tot) → Bake.PurN (fun b => ∃ it, ft b = some (true, it)) nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    exact Bake.PurN.cons (ihp sub sp tp hp) (ihq sub sq tq hq)
  | n0 ax => intro _ _ _ _; exact Bake.PurN.n0 ax
  | n1 k => intro _ _ _ _; exact Bake.PurN.n1 k
  | n2 p q info ihp ihq =>
    intro sub s tot h
    cases info with
    | none =>
      exfalso
      simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨pu, h1, to, -, -, e, -⟩ := h
      subst e
      have := (andS_true (andS_true h1).2).2
      cases this
    | some i =>
      obtain ⟨bl, key⟩ := i
      simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
      subst e
      obtain ⟨hA, hB⟩ := andS_true h1
      obtain ⟨hB, hI⟩ := andS_true hB
      obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
      obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
      obtain ⟨⟨ib, it⟩, hfb, hib⟩ := Option.map_eq_some_iff.1 hI
      have e1 : pp = true := hpp
      have e2 : pq = true := hpq
      have e3 : ib = true := hib
      subst e1 e2 e3
      exact Bake.PurN.call (ihp sub sp tp hp) (ihq sub sq tq hq) ⟨it, hfb⟩
  | n3 p ih =>
    intro sub s tot h
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, rfl, hpp, -⟩ := h
    have e1 : pp = true := hpp
    subst e1
    exact Bake.PurN.n3 (ih sub sp tp hp)
  | n4 p _ =>
    intro sub s tot h
    simp [efGo] at h
  | n5 p q ihp ihq =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
    subst e
    obtain ⟨hA, hB⟩ := andS_true h1
    obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
    obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
    have e1 : pp = true := hpp
    have e2 : pq = true := hpq
    subst e1 e2
    exact Bake.PurN.n5 (ihp sub sp tp hp) (ihq sub sq tq hq)
  | n6 p q r _ _ _ =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, hf, _⟩ := h
    cases hf
  | n7 p q ihp ihq =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    exact Bake.PurN.n7 (ihp sub sp tp hp) (ihq sp sq tq hq)
  | n10 ax v q ihv ihq =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sd, pd, td⟩, hd, ⟨sr, pr, tr⟩, hrq, got, hgot, s', hdarn, rfl, ⟨⟨e1, e2⟩, e3⟩, -⟩ := h
    have e1' : pr = true := e1
    have e2' : pd = true := e2
    subst e1' e2' e3
    exact Bake.PurN.n10 (ihv sub sd td hd) (ihq sub sr tr hrq)
  | n11s tag q body _ =>
    intro sub s tot h
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hf, _⟩ := h
    cases hf
  | n11d tag hh q body ihh ihq =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨st, pt, tt⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨⟨-, e1⟩, e2⟩, -⟩ := h
    have e1' : pt = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    exact Bake.PurN.n11d (ihh sub st tt ht) (ihq sub sf tf hf)
  | n12 p q _ _ =>
    intro sub s tot h
    simp [efGo] at h
  | mean p b q body k ihp ihq =>
    intro sub s tot h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨st, pt, tt⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pt = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    exact Bake.PurN.mean (ihp sub st tt ht) (ihq sub sf tf hf)

/-- A bell whose nomm runs statically on every subject that fits it: `+mink` on its formula returns a product
on each, the same at every gate (`nomm_agree`). -/
theorem retG_of_static {code : Bell → Option Nomm} (hc : CodeOK libT code) {b : Bell} {nb : Nomm}
    (hnb : code b = some nb) {N : Nat} (h : ∀ x, SkaModel.Fits b.less x → StaticAt code nb N x) :
    Bake.RetG libT (SkaModel.Fits b.less) b.fol := by
  intro x hx
  obtain ⟨v, hv⟩ := h x hx
  exact ⟨v, fun gul => (nomm_agree libT gul code hc (hc b nb hnb) hx [] (Tone.zero v)).2 ⟨N, hv.at gul []⟩⟩

/-! ## 3. `+eval-finalized` and the SCC loop -/

/-- **`+eval-finalized` answers `pure` only on a bell that runs statically**, on a flag table of such bells. -/
theorem evalFin_static {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) {ft : FlagTab} (hft : FlagStatic code ft)
    {b : Bell} {tot : Bool} (h : evalFin code ft b = some (true, tot)) : PureBellN code b := by
  intro nb hnb
  simp only [evalFin, hnb, Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨⟨s, pu, to⟩, he, e⟩ := h
  have e' : pu = true ∧ to = tot := by simpa using e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨N, f⟩ := efGo_static hc hft nb b.less s to he (hn b nb hnb)
  have hst : ∀ x, SkaModel.Fits b.less x → StaticAt code nb N x :=
    fun x hx => f x hx ⟨SkaModel.Fits b.less, b.fol, hc b nb hnb, hx⟩
  refine ⟨⟨N, hst⟩, ?_⟩
  have hok : ∀ c nc, (∃ it, ft c = some (true, it)) → code c = some nc →
      Bake.RetG libT (SkaModel.Fits c.less) c.fol ∧ FuelSame libT (SkaModel.Fits c.less) c.fol := by
    intro c nc hfc hnc
    obtain ⟨it, hfc⟩ := hfc
    obtain ⟨⟨Nc, hNc⟩, hfs⟩ := hft c it hfc nc hnc
    exact ⟨retG_of_static hc hnc hNc, hfs⟩
  exact (Bake.annot_pure_fuel hok (hc b nb hnb) (efGo_purN nb b.less s to he) (retG_of_static hc hnb hst).rets).2

theorem sccFold_static {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ (l : List Bell) (f ft' : FlagTab), FlagStatic code f → l.foldl (sccF code) (some f) = some ft' →
      FlagStatic code ft'
  | [], f, ft', hf, h => by
    cases h
    exact hf
  | b :: l, f, ft', hf, h => by
    rw [List.foldl_cons] at h
    cases he : evalFin code f b with
    | none =>
      have e : sccF code (some f) b = none := by simp [sccF, he]
      rw [e, sccF_none] at h
      cases h
    | some pt =>
      have e : sccF code (some f) b = some (fun c => if c = b then some pt else f c) := by simp [sccF, he]
      rw [e] at h
      refine sccFold_static hc hn l _ ft' ?_ h
      intro c tot hct
      have hct : (if c = b then some pt else f c) = some (true, tot) := hct
      by_cases hcb : c = b
      · subst hcb
        rw [if_pos rfl] at hct
        cases hct
        exact evalFin_static hc hn hf he
      · rw [if_neg hcb] at hct
        exact hf c tot hct

/-- **One SCC of the loop keeps the flag table static.** -/
theorem sccStep_static {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) {ft ft' : FlagTab} {scc : List Bell}
    (hf : FlagStatic code ft) (h : sccStep code ft scc = some ft') : FlagStatic code ft' := by
  refine sccFold_static hc hn scc (fun c => if c ∈ scc then some (false, false) else ft c) ft' ?_ h
  intro c tot hct
  have hct : (if c ∈ scc then some (false, false) else ft c) = some (true, tot) := hct
  by_cases hm : c ∈ scc
  · rw [if_pos hm] at hct
    cases hct
  · rw [if_neg hm] at hct
    exact hf c tot hct

/-- **The SCC loop of `+ska-poke` keeps the flag table static.** -/
theorem sccLoop_static {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ (l : List (List Bell)) (ft ft' : FlagTab), FlagStatic code ft → sccLoop code ft l = some ft' →
      FlagStatic code ft'
  | [], ft, ft', hf, h => by
    cases h
    exact hf
  | s :: l, ft, ft', hf, h => by
    simp only [sccLoop, Option.bind_eq_some_iff] at h
    obtain ⟨ft1, h1, h2⟩ := h
    exact sccLoop_static hc hn l ft1 ft' (sccStep_static hc hn hf h1) h2

theorem flagStatic_empty (code : Bell → Option Nomm) : FlagStatic code (fun _ => none) :=
  fun _ _ h => by cases h

/-- **(PURE-U) of a code table whose flagged bells run statically.** -/
theorem pureU_of_static {code : Bell → Option Nomm} {PureB : Bell → Prop}
    (h : ∀ b, PureB b → PureBellN code b) : PureU (gul := gul) code PureB := by
  intro b nb hb hnb s s' t t' n r hs hs' hr
  exact (h b hb).uniform hnb hs hs' t' hr

end Drv
end Formalization.SkaModel.RunSpec

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## 4. The pokes -/

/-- **A bell that runs statically stays so on a code table that extends a closed one** (`nommF_grow`, at every
gate). -/
theorem pureBellN_grow {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    (hcl : ∀ b nb, code b = some nb → CodeIn code nb) {b : Bell} {nb : Nomm} (hnb : code b = some nb)
    (hs : PureBellN code b) : PureBellN code' b := by
  intro nb' hnb'
  have e : nb' = nb := by rw [hext b nb hnb] at hnb'; exact (Option.some.inj hnb').symm
  subst e
  obtain ⟨⟨N, hN⟩, hfs⟩ := hs nb' hnb
  refine ⟨⟨N, fun x hx => ?_⟩, hfs⟩
  obtain ⟨v, hv⟩ := hN x hx
  refine ⟨v, fun gul t n => ?_⟩
  rw [nommF_grow libT gul hext hcl n nb' (hcl b nb' hnb) t x]
  exact hv gul t n

/-- **A flag table of bells that run statically stays so on a code table that extends a closed one.** -/
theorem flagStatic_grow {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    (hcl : ∀ b nb, code b = some nb → CodeIn code nb) {ft : FlagTab} (hd : FlagDom code ft)
    (hs : FlagStatic code ft) : FlagStatic code' ft := by
  intro b tot hb
  obtain ⟨nb, hnb⟩ := hd b tot hb
  exact pureBellN_grow hext hcl hnb (hs b tot hb)

/-- **A bell that has code and runs statically**: the semantic reading of the flag `pure`.  Unlike the flag it
goes up when the code table grows (`PureS.grow`), so the ghost table of the pokes can carry it. -/
def PureS (code : Bell → Option Nomm) (b : Bell) : Prop :=
  (∃ nb, code b = some nb) ∧ PureBellN code b

theorem PureS.grow {code code' : Bell → Option Nomm} (hext : ∀ b nb, code b = some nb → code' b = some nb)
    (hcl : ∀ b nb, code b = some nb → CodeIn code nb) {b : Bell} (h : PureS code b) : PureS code' b :=
  let ⟨⟨nb, hnb⟩, hs⟩ := h
  ⟨⟨nb, hext b nb hnb⟩, pureBellN_grow hext hcl hnb hs⟩

/-- **(PURE-U) at the semantic reading of the flag**: no premise at all. -/
theorem pureU_pureS (code : Bell → Option Nomm) : PureU (gul := gul) code (PureS code) :=
  pureU_of_static (gul := gul) fun _ h => h.2

/-- **The invariant of the pokes with the flags static**: `InvP`, and every `&` of the flags of the state is a
bell that runs statically. -/
structure InvPS (L : LongB M) (j : JX M R) (gul : Noun := A 0) : Prop where
  invP : InvP (gul := gul) L j
  static : FlagStatic (realOf L.code) (fun c => Treap.get j.flags c)

theorem InvPS.of_flags {L : LongB M} {j j' : JX M R} (hP : InvPS (gul := gul) L j) (h : j'.flags = j.flags) : InvPS (gul := gul) L j' :=
  ⟨hP.invP.of_flags h, by rw [h]; exact hP.static⟩

/-- **`InvPS` holds of the empty code state with no flags.** -/
theorem invPS_empty (reg : R) (cole : M Bell Noun) :
    InvPS (gul := gul) (⟨Treap.empty, Treap.empty, Treap.empty⟩ : LongB M) (⟨reg, cole, Treap.empty⟩ : JX M R) :=
  ⟨invP_empty reg cole, fun b tot h => by simp [Treap.get_empty] at h⟩

/-- **The scan arm of `%full` keeps `InvPS`.** -/
theorem invPS_scanArmX {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (hP : InvPS (gul := gul) L j) (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    InvPS (gul := gul) r.2.1 r.2.2.1 := by
  have hP' := invP_scanArmX (gul := gul) hP.invP h
  refine ⟨hP', ?_⟩
  have hK' := invK_scanArmX hP.invP.invK h
  obtain ⟨hB', hcov', hin', hfl', -, hold, -, -⟩ :=
    scanArmX_keeps hP.invP.invK.invB hP.invP.cover hP.invP.callsIn hP.invP.flags h
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  dsimp only at h2 hK' hB' hcov' hin' hfl' hold ⊢
  have hext : ∀ b nb, realOf L.code b = some nb → realOf L'.code b = some nb := by
    intro b nb hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb
    show (Treap.get L'.code b).map (·.nomm) = some e.nomm
    rw [hold b e he]
    rfl
  have hloop : sccLoop (realOf L'.code) (fun c => Treap.get j.flags c) (sccs.map rapKeys) =
      some (fun c => Treap.get fl c) := by
    rw [← get_sccLoopT, h2]
    rfl
  have hn : ∀ b nb, realOf L'.code b = some nb → sockNorm b.less = true :=
    fun b nb hb => sockNorm_of_normSock (hB'.bellNorm b nb hb)
  exact sccLoop_static hK'.codeOKS.toCodeOK hn _ _ _
    (flagStatic_grow hext (codeIn_real hP.invP.cover hP.invP.callsIn) hP.invP.dom hP.static) hloop

/-- **A `%full` poke keeps `InvPS`.** -/
theorem invPS_full {A : Arms M TM (JX M R) H (CRX M)} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hP : InvPS (gul := gul) st.long st.jets)
    (hp : pokeSF A opt st (Ovum.full s f) = some (out, st')) : InvPS (gul := gul) st'.long st'.jets := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  rw [hA] at hk
  have hP' := invPS_scanArmX (gul := gul) hP hk
  split at hp
  · cases hp; exact hP'
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    rw [step_long hp1, step_jets hp1]; exact hP'

/-- **A `%dire` poke keeps `InvPS`**: the compile step writes neither `long` nor `jets`. -/
theorem invPS_dire {A : Arms M TM (JX M R) H (CRX M)} (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {b : Bell} {m : Bool} {out : Prod TM}
    {st' : CSt M TM (JX M R) H (CRX M)} (hP : InvPS (gul := gul) st.long st.jets)
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvPS (gul := gul) st'.long st'.jets := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  rw [step_long hp1, step_jets hp1]; exact hP

/-- **A `%fast` poke keeps `InvPS`.** -/
theorem invPS_fast {A : Arms M TM (JX M Total.Regs) H (CRX M)} (hF : A.fastPoke = fastPokeN)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Total.Regs) H (CRX M)} {reset : Bool}
    {p : Noun} {out : Prod TM} {st' : CSt M TM (JX M Total.Regs) H (CRX M)} (hP : InvPS (gul := gul) st.long st.jets)
    (hp : pokeSF A opt st (Ovum.fast reset p) = some (out, st')) : InvPS (gul := gul) st'.long st'.jets := by
  simp only [pokeSF, hF] at hp
  obtain ⟨q, hq, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact hP.of_flags (fastPokeN_flags hq)

/-- **`InvPS` holds of every state of the model-level reach** from a state where it holds. -/
theorem invPS_reachI {A : Arms M TM (JX M Total.Regs) H (CRX M)} {env : Env Total.Regs}
    {jet : H → JX M Total.Regs → (Bell → Option Datum) → Total.Regs → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M Total.Regs → Nat} {bf : BEnv M → Nat} {X : RegsX Total.Regs}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (hF : A.fastPoke = fastPokeN)
    (opt : Straight TM → Option (Straight TM)) (lib0 : Lib) {st₀ st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h₀ : InvPS (gul := gul) st₀.long st₀.jets) (h : ReachI lib0 (pokeSF A opt) st₀ st) : InvPS (gul := gul) st.long st.jets :=
  reachI_keeps (Inv := fun st => InvPS (gul := gul) st.long st.jets) lib0
    ⟨fun _ _ _ _ _ hI hp => invPS_dire (gul := gul) opt hI hp, fun _ _ _ _ _ hI hp => invPS_full (gul := gul) hA opt hI hp⟩
    (fun _ _ _ _ _ hI hp => invPS_fast (gul := gul) hF opt hI hp) h₀ h

/-- **`InvPS` at every state the totality track's instance reaches from the empty state**: no hypothesis.  So
every bell that the state flags `pure` runs statically. -/
theorem invPS_reachI_armsI (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (lib0 : Lib) (hot : H)
    {st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h : ReachI lib0 (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) st) : InvPS (gul := gul) st.long st.jets :=
  invPS_reachI (gul := gul) (A := armsI A0 env fold frozen) (env := env) (jet := jetX XN) (fold := fold) (frozen := frozen)
    (fuel := anaFuel env (regX XN)) (bf := bakeFuel) (X := XN) rfl rfl opt lib0 (invPS_empty _ _) h

/-- A bell that the table of the driver read off a state of the pokes flags `&` runs statically. -/
theorem pureBellN_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) {b : Bell}
    (hb : FlagB (tabX fS L j sccs scc inl) b) : PureBellN (tabX fS L j sccs scc inl).code b := by
  have hfb : ((fun c => Treap.get j.flags c) b).map (·.1) = some true := hb
  obtain ⟨⟨pu, tot⟩, hft, e⟩ := Option.map_eq_some_iff.1 hfb
  have e' : pu = true := e
  subst e'
  exact hP.static b tot hft

/-- A bell that the table of the driver read off a state of the pokes flags `&` is pure in the semantic reading. -/
theorem pureS_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) {b : Bell}
    (hb : FlagB (tabX fS L j sccs scc inl) b) : PureS (tabX fS L j sccs scc inl).code b := by
  refine ⟨?_, pureBellN_tabX hP fS sccs scc inl hb⟩
  have hfb : ((fun c => Treap.get j.flags c) b).map (·.1) = some true := hb
  obtain ⟨⟨pu, tot⟩, hft, e⟩ := Option.map_eq_some_iff.1 hfb
  have e' : pu = true := e
  subst e'
  exact hP.invP.dom b tot hft

/-- **(PURE-U) of the table of the driver read off a state of the pokes**: no premise of the flags. -/
theorem pureU_tabX {L : LongB M} {j : JX M R} (hP : InvPS (gul := gul) L j) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    PureU (gul := gul) (tabX fS L j sccs scc inl).code (FlagB (tabX fS L j sccs scc inl)) :=
  pureU_of_static (gul := gul) fun _ hb => pureBellN_tabX (gul := gul) hP fS sccs scc inl hb

end QRet
end SkaModel
end Formalization

open Formalization.SkaModel.RunSpec.Drv in
#print axioms efGo_static
open Formalization.SkaModel.RunSpec.Drv in
#print axioms sccLoop_static
open Formalization.SkaModel.RunSpec.Drv in
#print axioms pureU_of_static
open Formalization.SkaModel.QRet in
#print axioms invPS_reachI_armsI
open Formalization.SkaModel.QRet in
#print axioms pureU_tabX
open Formalization.SkaModel.QRet in
#print axioms PureS.grow
open Formalization.SkaModel.QRet in
#print axioms pureS_tabX
