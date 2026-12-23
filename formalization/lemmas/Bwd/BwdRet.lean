import lemmas.Bwd.BwdDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part four: where the reference returns (track BWD, run one, 2026-12-22)

A nomm is a finite tree and every form of it but a call ends.  So the reference (`nommF`) fails to return only
inside a call: a direct call (the callee's nomm, from the table) or an indirect one (`+mink`).  This file says so
in two lemmas, the base of the walk of (BWD) over the nomm.

* `nommO lib gul ask mk`: **the reference with its calls asked of an oracle**.  The text of `nommStep`
  (`Run/Model/Ska/NommSem.lean`), by structural recursion on the nomm, NO FUEL: a direct call of the bell `b` on
  the subject `s'` is `ask trace s' b`, an indirect call is `mk trace s' f'`.
* `nommO_noCall`, `nommF_noCall`: **a nomm with no call returns**, on every subject and trace, at every scry gate
  and library: a product or a crash.  `noCall` is "no `%2` and no `%12` in the nomm": a `%12` is a direct Nock
  call of the scry gate, which need not return at a gate other than `0` (both safe classes of the Hoon,
  `+safe-nomm` and `+safe-fol-fol`, exclude `%12` already).
* `nommF_iff_calls`: **the reference returns iff the calls it makes return**: `nommF` returns `r` with some fuel
  iff `nommO` returns `r` when each call is answered by the reference of the callee with some fuel (`askF`,
  `minkF`).  The two halves are `nommO_of_nommF` (with the fuel `n + 1` the calls return with the fuel `n`) and
  `nommO_ev` (for every oracle whose answers the reference of the callee returns).
* `nommO_mono`: `nommO` grows with its oracle. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

/-- **The reference with its calls asked of an oracle**: `nommStep` by structural recursion, a direct call asked
of `ask`, an indirect call of `mk`. -/
def nommO (lib : Lib) (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk : Trace → Noun → Noun → Option Tone) : Trace → Noun → Nomm → Option Tone
  | trace, s, Nomm.cons p q =>
      tbind (nommO lib gul ask mk trace s p) fun a => tbind (nommO lib gul ask mk trace s q) fun b =>
        some (Tone.zero (C a b))
  | trace, s, Nomm.n0 axis =>
      match slot? axis s with
      | none => some (Tone.two trace)
      | some p => some (Tone.zero p)
  | _, _, Nomm.n1 k => some (Tone.zero k)
  | trace, s, Nomm.n2 p q none =>
      tbind (nommO lib gul ask mk trace s p) fun s' => tbind (nommO lib gul ask mk trace s q) fun f' =>
        mk trace s' f'
  | trace, s, Nomm.n2 p q (some (b, _)) =>
      tbind (nommO lib gul ask mk trace s p) fun s' => tbind (nommO lib gul ask mk trace s q) fun _ =>
        ask trace s' b
  | trace, s, Nomm.n3 p => tbind (nommO lib gul ask mk trace s p) fun x => some (Tone.zero (wut x))
  | trace, s, Nomm.n4 p => tbind (nommO lib gul ask mk trace s p) fun x =>
      match x with
      | Noun.cell _ _ => some (Tone.two trace)
      | Noun.atom a => some (Tone.zero (A (a + 1)))
  | trace, s, Nomm.n5 p q =>
      tbind (nommO lib gul ask mk trace s p) fun x => tbind (nommO lib gul ask mk trace s q) fun y =>
        some (Tone.zero (eqCode x y))
  | trace, s, Nomm.n6 p q r => tbind (nommO lib gul ask mk trace s p) fun t =>
      match t with
      | Noun.atom 0 => nommO lib gul ask mk trace s q
      | Noun.atom 1 => nommO lib gul ask mk trace s r
      | _ => some (Tone.two trace)
  | trace, s, Nomm.n7 p q => tbind (nommO lib gul ask mk trace s p) fun s' => nommO lib gul ask mk trace s' q
  | trace, s, Nomm.n10 a v q =>
      if a = 0 then some (Tone.two trace) else
      tbind (nommO lib gul ask mk trace s q) fun t => tbind (nommO lib gul ask mk trace s v) fun x =>
        match edit? a x t with
        | none => some (Tone.two trace)
        | some r => some (Tone.zero r)
  | trace, s, Nomm.n11s _ q _ => tbind (nommO lib gul ask mk trace s q) fun p => some (Tone.zero p)
  | trace, s, Nomm.n11d tag h q _ => tbind (nommO lib gul ask mk trace s h) fun c =>
      tbind (nommO lib gul ask mk (if stopTag tag then (tag, c) :: trace else trace) s q) fun p =>
        some (Tone.zero p)
  | trace, s, Nomm.n12 p q =>
      tbind (nommO lib gul ask mk trace s p) fun r => tbind (nommO lib gul ask mk trace s q) fun path =>
        if gul = A 0 then some (Tone.two trace) else
        (lib.slam gul (C r path)).bind fun res => (scryDecode res).bind fun d =>
          match d with
          | ScryRes.block => some (Tone.one path)
          | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r path) :: trace))
          | ScryRes.val v => some (Tone.zero v)
  | trace, s, Nomm.mean p _ q _ _ => tbind (nommO lib gul ask mk trace s p) fun trap =>
      tbind (nommO lib gul ask mk ((Tag.mean, trap) :: trace) s q) fun x => some (Tone.zero x)

/-- **`nommO` grows with its oracle.** -/
theorem nommO_mono (lib : Lib) (gul : Noun) {ask ask' : Trace → Noun → Bell → Option Tone}
    {mk mk' : Trace → Noun → Noun → Option Tone} (ha : ∀ t s b, OptLe (ask t s b) (ask' t s b))
    (hm : ∀ t s f, OptLe (mk t s f) (mk' t s f)) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun), OptLe (nommO lib gul ask mk t s nm) (nommO lib gul ask' mk' t s nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n0 _ => intro t s; simp only [nommO]; exact OptLe.refl _
  | n1 _ => intro t s; simp only [nommO]; exact OptLe.refl _
  | n2 p q info ihp ihq =>
    intro t s
    cases info with
    | none =>
      simp only [nommO]
      exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => hm _ _ _
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO]
      exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => ha _ _ _
  | n3 p ih => intro t s; simp only [nommO]; exact OptLe.tbind (ih _ _) fun _ => OptLe.refl _
  | n4 p ih => intro t s; simp only [nommO]; exact OptLe.tbind (ih _ _) fun _ => OptLe.refl _
  | n5 p q ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n6 p q r ihp ihq ihr =>
    intro t s; simp only [nommO]
    refine OptLe.tbind (ihp _ _) fun v => ?_
    cases v with
    | cell a b => exact OptLe.refl _
    | atom n =>
      cases n with
      | zero => exact ihq _ _
      | succ n =>
        cases n with
        | zero => exact ihr _ _
        | succ n => exact OptLe.refl _
  | n7 p q ihp ihq => intro t s; simp only [nommO]; exact OptLe.tbind (ihp _ _) fun _ => ihq _ _
  | n10 a v q ihv ihq =>
    intro t s; simp only [nommO]
    split
    · exact OptLe.refl _
    · exact OptLe.tbind (ihq _ _) fun _ => OptLe.tbind (ihv _ _) fun _ => OptLe.refl _
  | n11s _ q _ ih => intro t s; simp only [nommO]; exact OptLe.tbind (ih _ _) fun _ => OptLe.refl _
  | n11d _ h q _ ihh ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihh _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n12 p q ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | mean p _ q _ _ ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _

/-! ## 1. A nomm with no call returns -/

/-- No call in the nomm: no `%2`, direct or indirect, and no `%12` (a call of the scry gate). -/
def noCall : Nomm → Bool
  | Nomm.cons p q => noCall p && noCall q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 _ _ _ => false
  | Nomm.n3 p => noCall p
  | Nomm.n4 p => noCall p
  | Nomm.n5 p q => noCall p && noCall q
  | Nomm.n6 p q r => noCall p && noCall q && noCall r
  | Nomm.n7 p q => noCall p && noCall q
  | Nomm.n10 _ v q => noCall v && noCall q
  | Nomm.n11s _ q _ => noCall q
  | Nomm.n11d _ h q _ => noCall h && noCall q
  | Nomm.n12 _ _ => false
  | Nomm.mean p _ q _ _ => noCall p && noCall q

theorem tbind_returns {o : Option Tone} {k : Noun → Option Tone} (ho : ∃ r, o = some r)
    (hk : ∀ a, ∃ r, k a = some r) : ∃ r, tbind o k = some r := by
  obtain ⟨w, rfl⟩ := ho
  cases w with
  | zero a => exact hk a
  | one b => exact ⟨_, rfl⟩
  | two t => exact ⟨_, rfl⟩

/-- **A nomm with no call returns**, whatever the oracle, the scry gate and the library: neither the oracle nor
the scry gate is asked. -/
theorem nommO_noCall (lib : Lib) (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk : Trace → Noun → Noun → Option Tone) :
    ∀ (nm : Nomm), noCall nm = true → ∀ (t : Trace) (s : Noun), ∃ r, nommO lib gul ask mk t s nm = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    exact tbind_returns (ihp h.1 t s) fun _ => tbind_returns (ihq h.2 t s) fun _ => ⟨_, rfl⟩
  | n0 ax =>
    intro _ t s
    simp only [nommO]
    cases slot? ax s <;> exact ⟨_, rfl⟩
  | n1 k => intro _ t s; exact ⟨_, rfl⟩
  | n2 p q info _ _ => intro h; simp [noCall] at h
  | n3 p ih =>
    intro h t s
    simp only [noCall] at h
    simp only [nommO]
    exact tbind_returns (ih h t s) fun _ => ⟨_, rfl⟩
  | n4 p ih =>
    intro h t s
    simp only [noCall] at h
    simp only [nommO]
    exact tbind_returns (ih h t s) fun x => by cases x <;> exact ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    exact tbind_returns (ihp h.1 t s) fun _ => tbind_returns (ihq h.2 t s) fun _ => ⟨_, rfl⟩
  | n6 p q r ihp ihq ihr =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    refine tbind_returns (ihp h.1.1 t s) fun v => ?_
    cases v with
    | cell a b => exact ⟨_, rfl⟩
    | atom n =>
      cases n with
      | zero => exact ihq h.1.2 t s
      | succ n =>
        cases n with
        | zero => exact ihr h.2 t s
        | succ n => exact ⟨_, rfl⟩
  | n7 p q ihp ihq =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    exact tbind_returns (ihp h.1 t s) fun s' => ihq h.2 t s'
  | n10 a v q ihv ihq =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    split
    · exact ⟨_, rfl⟩
    · exact tbind_returns (ihq h.2 t s) fun tt => tbind_returns (ihv h.1 t s) fun x => by
        cases edit? a x tt <;> exact ⟨_, rfl⟩
  | n11s tag q body ih =>
    intro h t s
    simp only [noCall] at h
    simp only [nommO]
    exact tbind_returns (ih h t s) fun _ => ⟨_, rfl⟩
  | n11d tag hh q body ihh ihq =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    exact tbind_returns (ihh h.1 t s) fun _ => tbind_returns (ihq h.2 _ s) fun _ => ⟨_, rfl⟩
  | n12 p q _ _ => intro h; simp [noCall] at h
  | mean p b q body k ihp ihq =>
    intro h t s
    simp only [noCall, Bool.and_eq_true] at h
    simp only [nommO]
    exact tbind_returns (ihp h.1 t s) fun _ => tbind_returns (ihq h.2 _ s) fun _ => ⟨_, rfl⟩

/-! ## 2. The reference returns iff the calls it makes return -/

theorem Ev.of_eq {x : Option Tone} {r : Tone} (h : x = some r) : Ev (fun _ => x) r := ⟨0, fun _ _ => h⟩

/-- **What `nommO` returns, the reference returns**, when every answer of the oracle is a return of the reference
of the callee (eventually in the fuel). -/
theorem nommO_ev (code : Bell → Option Nomm) (gul : Noun) {ask : Trace → Noun → Bell → Option Tone}
    {mk : Trace → Noun → Noun → Option Tone}
    (ha : ∀ t s b r, ask t s b = some r → Ev (fun m => (code b).bind fun nb => nommF libT gul code m t s nb) r)
    (hm : ∀ t s f r, mk t s f = some r → Ev (fun m => minkF libT gul m t s f) r) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun) (r : Tone), nommO libT gul ask mk t s nm = some r →
      Ev (fun m => nommF libT gul code m t s nm) r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ihp t s w hw)
      (fun a r' _ hk => ev_tbind (fun w hw => ihq t s w hw) (fun b r'' _ hb => Ev.of_eq hb) hk) h
  | n0 ax =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact Ev.of_eq h
  | n1 k =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact Ev.of_eq h
  | n2 p q info ihp ihq =>
    intro t s r h
    cases info with
    | none =>
      simp only [nommO] at h
      refine Ev.succ ?_
      show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
      simp only [nommStep]
      exact ev_tbind (fun w hw => ihp t s w hw)
        (fun a r' _ hk => ev_tbind (fun w hw => ihq t s w hw) (fun f' r'' _ hf => hm t a f' r'' hf) hk) h
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO] at h
      refine Ev.succ ?_
      show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
      simp only [nommStep]
      exact ev_tbind (fun w hw => ihp t s w hw)
        (fun a r' _ hk => ev_tbind (fun w hw => ihq t s w hw) (fun _ r'' _ hf => ha t a b r'' hf) hk) h
  | n3 p ih =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ih t s w hw) (fun a r' _ hk => Ev.of_eq hk) h
  | n4 p ih =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ih t s w hw) (fun a r' _ hk => Ev.of_eq hk) h
  | n5 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ihp t s w hw)
      (fun a r' _ hk => ev_tbind (fun w hw => ihq t s w hw) (fun b r'' _ hb => Ev.of_eq hb) hk) h
  | n6 p q r0 ihp ihq ihr =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    refine ev_tbind (fun w hw => ihp t s w hw) (fun v r' _ hk => ?_) h
    cases v with
    | cell a b => exact Ev.of_eq hk
    | atom n =>
      cases n with
      | zero => exact ihq t s r' hk
      | succ n =>
        cases n with
        | zero => exact ihr t s r' hk
        | succ n => exact Ev.of_eq hk
  | n7 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ihp t s w hw) (fun a r' _ hk => ihq t a r' hk) h
  | n10 a v q ihv ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    by_cases h0 : a = 0
    · simp only [if_pos h0] at h ⊢
      exact Ev.of_eq h
    · simp only [if_neg h0] at h ⊢
      exact ev_tbind (fun w hw => ihq t s w hw)
        (fun tt r' _ hk => ev_tbind (fun w hw => ihv t s w hw) (fun x r'' _ hx => Ev.of_eq hx) hk) h
  | n11s tag q body ih =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ih t s w hw) (fun a r' _ hk => Ev.of_eq hk) h
  | n11d tag hh q body ihh ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ihh t s w hw)
      (fun c r' _ hk => ev_tbind (fun w hw => ihq _ s w hw) (fun b r'' _ hb => Ev.of_eq hb) hk) h
  | n12 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ihp t s w hw)
      (fun a r' _ hk => ev_tbind (fun w hw => ihq t s w hw) (fun b r'' _ hb => Ev.of_eq hb) hk) h
  | mean p b q body k ihp ihq =>
    intro t s r h
    simp only [nommO] at h
    refine Ev.succ ?_
    show Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t s _) r
    simp only [nommStep]
    exact ev_tbind (fun w hw => ihp t s w hw)
      (fun c r' _ hk => ev_tbind (fun w hw => ihq _ s w hw) (fun b r'' _ hb => Ev.of_eq hb) hk) h

/-- **A nomm with no call returns in the reference**, on every subject and trace, at the scry gate `0`. -/
theorem nommF_noCall {gul : Noun} (code : Bell → Option Nomm) {nm : Nomm} (h : noCall nm = true) (t : Trace)
    (s : Noun) : ∃ m r, nommF libT gul code m t s nm = some r := by
  obtain ⟨r, hr⟩ := nommO_noCall libT gul (fun _ _ _ => none) (fun _ _ _ => none) nm h t s
  obtain ⟨m, hm⟩ := (nommO_ev code gul (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) nm t s r hr).exists
  exact ⟨m, r, hm⟩

/-- A direct call answered by the reference of the callee with the fuel `n`. -/
def askF (code : Bell → Option Nomm) (gul : Noun) (n : Nat) : Trace → Noun → Bell → Option Tone :=
  fun t s b => (code b).bind fun nb => nommF libT gul code n t s nb

/-- One level of the reference is below `nommO`, where the recursion and the calls are. -/
theorem nommStep_le_nommO (code : Bell → Option Nomm) (gul : Noun)
    {go : Trace → Noun → Nomm → Option Tone} {mk mk' : Trace → Noun → Noun → Option Tone}
    {ask : Trace → Noun → Bell → Option Tone}
    (hg : ∀ t s n, OptLe (go t s n) (nommO libT gul ask mk' t s n))
    (ha : ∀ t s b, OptLe ((code b).bind fun nb => go t s nb) (ask t s b))
    (hm : ∀ t s f, OptLe (mk t s f) (mk' t s f)) (t : Trace) (s : Noun) (nm : Nomm) :
    OptLe (nommStep libT gul code go mk t s nm) (nommO libT gul ask mk' t s nm) := by
  cases nm with
  | cons p q =>
    simp only [nommO, nommStep]
    exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n0 _ => simp only [nommO, nommStep]; exact OptLe.refl _
  | n1 _ => simp only [nommO, nommStep]; exact OptLe.refl _
  | n2 p q info =>
    cases info with
    | none =>
      simp only [nommO, nommStep]
      exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => hm _ _ _
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO, nommStep]
      exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => ha _ _ _
  | n3 p => simp only [nommO, nommStep]; exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n4 p => simp only [nommO, nommStep]; exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n5 p q =>
    simp only [nommO, nommStep]
    exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n6 p q r =>
    simp only [nommO, nommStep]
    refine OptLe.tbind (hg _ _ _) fun v => ?_
    cases v with
    | cell a b => exact OptLe.refl _
    | atom n =>
      cases n with
      | zero => exact hg _ _ _
      | succ n =>
        cases n with
        | zero => exact hg _ _ _
        | succ n => exact OptLe.refl _
  | n7 p q => simp only [nommO, nommStep]; exact OptLe.tbind (hg _ _ _) fun _ => hg _ _ _
  | n10 a v q =>
    simp only [nommO, nommStep]
    split
    · exact OptLe.refl _
    · exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11s _ q _ => simp only [nommO, nommStep]; exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11d _ h q _ =>
    simp only [nommO, nommStep]
    exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n12 p q =>
    simp only [nommO, nommStep]
    exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | mean p _ q _ _ =>
    simp only [nommO, nommStep]
    exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _

/-- **With the fuel `n + 1`, the calls that the reference makes return with the fuel `n`**: what `nommF` returns
with `n + 1`, `nommO` returns when each call is answered by the reference with `n`. -/
theorem nommO_of_nommF (code : Bell → Option Nomm) (gul : Noun) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommF libT gul code (n + 1) t s nm)
        (nommO libT gul (askF code gul n) (minkF libT gul n) t s nm) := by
  intro n
  induction n with
  | zero =>
    intro t s nm
    rw [nommF_succ]
    exact nommStep_le_nommO code gul (fun _ _ _ _ h => by simp [nommF] at h)
      (fun t s b r h => by cases hb : code b <;> simp [hb, nommF] at h) (fun _ _ _ => OptLe.refl _) t s nm
  | succ n ih =>
    intro t s nm
    rw [nommF_succ]
    refine nommStep_le_nommO code gul (fun t s nm r h => ?_) (fun _ _ _ => OptLe.refl _)
      (fun _ _ _ => OptLe.refl _) t s nm
    exact nommO_mono libT gul
      (fun t s b => OptLe.bind (OptLe.refl _) fun nb => nommF_succ_le libT gul code n t s nb)
      (fun t s f => minkF_succ libT gul n t s f) nm t s r (ih t s nm r h)

/-- **The reference returns iff the calls it makes return.**  `nommF` returns `r` with some fuel iff the
structural evaluator returns `r` with each of its calls answered by the reference of the callee with some
fuel. -/
theorem nommF_iff_calls (code : Bell → Option Nomm) (gul : Noun) (t : Trace) (s : Noun) (nm : Nomm) (r : Tone) :
    (∃ m, nommF libT gul code m t s nm = some r) ↔
      (∃ m, nommO libT gul (askF code gul m) (minkF libT gul m) t s nm = some r) := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => cases hm
    | succ n => exact ⟨n, nommO_of_nommF code gul n t s nm r hm⟩
  · rintro ⟨m, hm⟩
    refine (nommO_ev code gul (fun t s b r h => ?_) (fun t s f r h => Ev.minkF h) nm t s r hm).exists
    have h' : ((code b).bind fun nb => nommF libT gul code m t s nb) = some r := h
    cases hb : code b with
    | none => rw [hb] at h'; cases h'
    | some nb =>
      rw [hb] at h'
      obtain ⟨m0, h0⟩ := Ev.nommF (lib := libT) h'
      exact ⟨m0, fun k hk => h0 k hk⟩

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms nommF_noCall
open Formalization.SkaModel.RunSpec in
#print axioms nommF_iff_calls
