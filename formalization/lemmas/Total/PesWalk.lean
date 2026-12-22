import lemmas.Total.PesReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The registers of the walk of `+coerce-soft`, of `+soft-cons` and of the tries (track TOT, run twenty-two)

* `coerceSoftW_regs`: the walk of `+coerce-soft` (`coerceSoftW`) moves `re-gen` only, and the registers of the
  entry need together with the registers of the needs of the requests are the registers of the code's need and
  new registers, each once (`WReg`: counted register by register); the source of a request is a new register of
  the entry need, and its need is no `%none`.
* `softCons_reg`: `+soft-cons` with no noun of the caller (`softConsM []`) moves `re-gen` only; its ops define
  new registers, each once, and read registers of the need or what the ops before define (`KonOK`).
* `pesFold_seg`: the tries of all the requests are a `Seg` (`PesReg.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## The walk of `+coerce-soft` -/

/-- The registers of the needs of the requests. -/
def reqFlat (req : List (Nat × Need)) : List Nat := req.flatMap fun rm => flattenNeed rm.2

theorem reqFlat_append (a b : List (Nat × Need)) : reqFlat (a ++ b) = reqFlat a ++ reqFlat b := by
  simp [reqFlat, List.flatMap_append]

/-- **The registers behind the walk**, counted: below `re-gen` of the start they are those of the code's need
`Lned`; from it up each is there at most once, below `re-gen` of the end. -/
structure WReg (g g' : Comp.Gen TM) (Lnd : List Nat) (req1 : List (Nat × Need)) (Lned : List Nat) : Prop where
  low : ∀ a, a < g.re → Lnd.count a + (reqFlat req1).count a = Lned.count a
  high : ∀ a, g.re ≤ a → Lnd.count a + (reqFlat req1).count a ≤ 1 ∧ ((a ∈ Lnd ∨ a ∈ reqFlat req1) → a < g'.re)
  src : ∀ rm ∈ req1, rm.1 ∈ Lnd ∧ g.re ≤ rm.1 ∧ rm.2 ≠ Need.none
  sub : ∀ a ∈ reqFlat req1, a ∈ Lned

theorem count_single_ne {a r : Nat} (h : a ≠ r) : [r].count a = 0 :=
  List.count_eq_zero_of_not_mem (fun hm => h (List.mem_singleton.mp hm))

theorem count_single_self (r : Nat) : [r].count r = 1 := by simp

theorem wreg_nil (g : Comp.Gen TM) : WReg g g [] [] [] :=
  ⟨fun a _ => rfl, fun a _ => ⟨Nat.zero_le _, fun h => h.elim (fun h => absurd h List.not_mem_nil)
    (fun h => absurd h List.not_mem_nil)⟩, fun rm h => absurd h List.not_mem_nil,
    fun a h => absurd h List.not_mem_nil⟩

/-- A register of the code's need that stays in the entry need. -/
theorem wreg_old {g g' : Comp.Gen TM} {L M : List Nat} {q : List (Nat × Need)} (h : WReg g g' L q M) {r : Nat}
    (hr : r < g.re) : WReg g g' (r :: L) q (r :: M) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun rm hrm => ?_, fun a ha => List.mem_cons_of_mem _ (h.sub a ha)⟩
  · have e := h.low a ha
    rw [count_cons1 a r L, count_cons1 a r M]
    omega
  · obtain ⟨e1, e2⟩ := h.high a ha
    have e0 : [r].count a = 0 := count_single_ne (by omega)
    refine ⟨by rw [count_cons1 a r L]; omega, fun hm => ?_⟩
    rcases hm with hm | hm
    · rcases List.mem_cons.mp hm with hm | hm
      · omega
      · exact e2 (Or.inl hm)
    · exact e2 (Or.inr hm)
  · obtain ⟨p1, p2, p3⟩ := h.src rm hrm
    exact ⟨List.mem_cons_of_mem _ p1, p2, p3⟩

/-- A new register in front of the entry need. -/
theorem wreg_new {g g1 g' : Comp.Gen TM} {L M : List Nat} {q : List (Nat × Need)} (h : WReg g1 g' L q M)
    (e1 : g1.re = g.re + 1) (hle : g1.re ≤ g'.re) (hM : ∀ a ∈ M, a < g.re) : WReg g g' (g.re :: L) q M := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun rm hrm => ?_, h.sub⟩
  · have e := h.low a (by omega)
    have e0 : [g.re].count a = 0 := count_single_ne (by omega)
    rw [count_cons1 a g.re L]
    omega
  · by_cases c : a = g.re
    · subst c
      have e := h.low g.re (by omega)
      have e0 : M.count g.re = 0 := List.count_eq_zero_of_not_mem (fun hm => by have := hM _ hm; omega)
      have e3 := count_single_self g.re
      exact ⟨by rw [count_cons1 g.re g.re L]; omega, fun _ => by omega⟩
    · obtain ⟨p1, p2⟩ := h.high a (by omega)
      have e0 : [g.re].count a = 0 := count_single_ne c
      refine ⟨by rw [count_cons1 a g.re L]; omega, fun hm => ?_⟩
      rcases hm with hm | hm
      · rcases List.mem_cons.mp hm with hm | hm
        · exact absurd hm c
        · exact p2 (Or.inl hm)
      · exact p2 (Or.inr hm)
  · obtain ⟨p1, p2, p3⟩ := h.src rm hrm
    exact ⟨List.mem_cons_of_mem _ p1, by omega, p3⟩

/-- The two halves of a cell, one walk after the other. -/
theorem wreg_two {g g1 g2 : Comp.Gen TM} {L1 L2 M1 M2 : List Nat} {q1 q2 : List (Nat × Need)}
    (h1 : WReg g g1 L1 q1 M1) (h2 : WReg g1 g2 L2 q2 M2) (hle1 : g.re ≤ g1.re) (hle2 : g1.re ≤ g2.re)
    (hM : ∀ a ∈ M2, a < g.re) : WReg g g2 (L1 ++ L2) (q2 ++ q1) (M1 ++ M2) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun rm hrm => ?_, fun a ha => ?_⟩
  rotate_left 3
  · rw [reqFlat_append] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_right _ (h2.sub a ha)
    · exact List.mem_append_left _ (h1.sub a ha)
  · have e1 := h1.low a ha
    have e2 := h2.low a (by omega)
    rw [reqFlat_append, List.count_append, List.count_append, List.count_append]
    omega
  · rw [reqFlat_append, List.count_append, List.count_append]
    by_cases c : a < g1.re
    · have e2 := h2.low a c
      have e0 : M2.count a = 0 := List.count_eq_zero_of_not_mem (fun hm => by have := hM _ hm; omega)
      obtain ⟨p1, p2⟩ := h1.high a ha
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨p1, p2⟩ := h1.high a ha
      obtain ⟨p3, p4⟩ := h2.high a (by omega)
      have n1 : L1.count a = 0 := List.count_eq_zero_of_not_mem (fun hm => by have := p2 (Or.inl hm); omega)
      have n2 : (reqFlat q1).count a = 0 :=
        List.count_eq_zero_of_not_mem (fun hm => by have := p2 (Or.inr hm); omega)
      refine ⟨by omega, fun hm => ?_⟩
      rcases hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · have := p2 (Or.inl hm); omega
        · exact p4 (Or.inl hm)
      · rcases List.mem_append.mp hm with hm | hm
        · exact p4 (Or.inr hm)
        · have := p2 (Or.inr hm); omega
  · rcases List.mem_append.mp hrm with hrm | hrm
    · obtain ⟨p1, p2, p3⟩ := h2.src rm hrm
      exact ⟨List.mem_append_right _ p1, by omega, p3⟩
    · obtain ⟨p1, p2, p3⟩ := h1.src rm hrm
      exact ⟨List.mem_append_left _ p1, p2, p3⟩

/-- A request: a new register in the entry need, the part of the code's need in the request. -/
theorem wreg_one (g : Comp.Gen TM) (n : Need) (hlt : ∀ a ∈ flattenNeed n, a < g.re) (hne : n ≠ Need.none) :
    WReg g { g with re := g.re + 1 } [g.re] [(g.re, n)] (flattenNeed n) := by
  have erf : reqFlat [(g.re, n)] = flattenNeed n := by simp [reqFlat]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun rm hrm => ?_, fun a ha => by rw [erf] at ha; exact ha⟩
  · rw [erf, count_single_ne (by omega)]
    omega
  · rw [erf]
    have e0 : (flattenNeed n).count a = 0 :=
      List.count_eq_zero_of_not_mem (fun hm => by have := hlt a hm; omega)
    have e1 : [g.re].count a ≤ 1 := List.count_le_length
    refine ⟨by omega, fun hm => ?_⟩
    rcases hm with hm | hm
    · rw [List.mem_singleton.mp hm]
      exact Nat.lt_succ_self _
    · have := hlt a hm
      show a < g.re + 1
      omega
  · rw [List.mem_singleton.mp hrm]
    exact ⟨List.mem_cons_self, Nat.le_refl _, hne⟩

/-- What the walk leaves, with the entry need and the requests it produced. -/
def WRes (g : Comp.Gen TM) (ned : Need) (req : List (Nat × Need)) (nd : Need) (req' : List (Nat × Need))
    (g' : Comp.Gen TM) : Prop :=
  ReUp g g' ∧ g'.cond = g.cond ∧ ∃ req1, req' = req1 ++ req ∧ WReg g g' (flattenNeed nd) req1 (flattenNeed ned)

/-- The walk of the two halves (the local `go` of `coerceSoftW`). -/
theorem goW {p q : NeedOrd} {h t : Need} {req : List (Nat × Need)} {g g' : Comp.Gen TM} {mk : Need → Need → Need}
    {nd : Need} {req' : List (Nat × Need)}
    (ihp : ∀ (ned : Need) (req : List (Nat × Need)) (g : Comp.Gen TM) (nd : Need) (req' : List (Nat × Need))
      (g' : Comp.Gen TM), (coerceSoftW p ned req : CM TM (Need × List (Nat × Need))) g = some ((nd, req'), g') →
      (∀ a ∈ flattenNeed ned, a < g.re) → WRes g ned req nd req' g')
    (ihq : ∀ (ned : Need) (req : List (Nat × Need)) (g : Comp.Gen TM) (nd : Need) (req' : List (Nat × Need))
      (g' : Comp.Gen TM), (coerceSoftW q ned req : CM TM (Need × List (Nat × Need))) g = some ((nd, req'), g') →
      (∀ a ∈ flattenNeed ned, a < g.re) → WRes g ned req nd req' g')
    (hrun : (do
      let (hed, req1) ← coerceSoftW p h req
      let (tel, req2) ← coerceSoftW q t req1
      if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, req2) :
        CM TM (Need × List (Nat × Need))) g = some ((nd, req'), g'))
    (hh : ∀ a ∈ flattenNeed h, a < g.re) (ht : ∀ a ∈ flattenNeed t, a < g.re) :
    ReUp g g' ∧ g'.cond = g.cond ∧ ∃ req1 hed tel, nd = mk hed tel ∧ req' = req1 ++ req ∧
      WReg g g' (flattenNeed hed ++ flattenNeed tel) req1 (flattenNeed h ++ flattenNeed t) := by
  obtain ⟨⟨hed, r1⟩, g1, e1, hrun⟩ := bindO_some hrun
  obtain ⟨⟨tel, r2⟩, g2, e2, hrun⟩ := bindO_some hrun
  obtain ⟨u1, c1, q1, rfl, w1⟩ := ihp h req g hed r1 g1 e1 hh
  obtain ⟨u2, c2, q2, rfl, w2⟩ := ihq t (q1 ++ req) g1 tel r2 g2 e2 (fun a ha => Nat.lt_of_lt_of_le (ht a ha) u1.re)
  by_cases c : hed = Need.none ∧ tel = Need.none
  · have hrun' : (if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, q2 ++ (q1 ++ req)) :
        CM TM (Need × List (Nat × Need))) g2 = some ((nd, req'), g') := hrun
    rw [if_pos c] at hrun'
    cases hrun'
  · have hrun' : (if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, q2 ++ (q1 ++ req)) :
        CM TM (Need × List (Nat × Need))) g2 = some ((nd, req'), g') := hrun
    rw [if_neg c] at hrun'
    have e3 : some ((mk hed tel, q2 ++ (q1 ++ req)), g2) = some ((nd, req'), g') := hrun'
    cases e3
    exact ⟨u1.trans u2, c2.trans c1, q2 ++ q1, hed, tel, rfl, (List.append_assoc _ _ _).symm,
      wreg_two w1 w2 u1.re u2.re ht⟩

theorem reUp_re (g : Comp.Gen TM) : ReUp g { g with re := g.re + 1 } := ⟨rfl, rfl, rfl, Nat.le_succ _⟩

/-- **The registers of the walk of `+coerce-soft`.** -/
theorem coerceSoftW_regs : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Comp.Gen TM) (nd : Need)
    (req' : List (Nat × Need)) (g' : Comp.Gen TM),
    (coerceSoftW np ned req : CM TM (Need × List (Nat × Need))) g = some ((nd, req'), g') →
    (∀ a ∈ flattenNeed ned, a < g.re) → WRes g ned req nd req' g' := by
  intro np
  induction np with
  | none =>
    intro ned req g nd req' g' hrun hlt
    by_cases c : ned = Need.none
    · subst c
      have e1 : some ((Need.none, req), g) = some ((nd, req'), g') := by
        have e0 : (coerceSoftW NeedOrd.none Need.none req : CM TM (Need × List (Nat × Need))) g =
            some ((Need.none, req), g) := by simp [coerceSoftW, pure, StateT.pure]
        rw [← e0]; exact hrun
      cases e1
      exact ⟨ReUp.refl g, rfl, [], rfl, wreg_nil g⟩
    · have e0 : (coerceSoftW NeedOrd.none ned req : CM TM (Need × List (Nat × Need))) g = none := by
        simp [coerceSoftW, c, crashM]
      rw [e0] at hrun
      cases hrun
  | lax p q _ _ =>
    intro ned req g nd req' g' hrun
    have e1 : (none : Option ((Need × List (Nat × Need)) × Comp.Gen TM)) = some ((nd, req'), g') := hrun
    cases e1
  | this =>
    intro ned req g nd req' g' hrun hlt
    cases ned with
    | this r =>
      have e1 : some ((Need.this r, req), g) = some ((nd, req'), g') := hrun
      cases e1
      exact ⟨ReUp.refl g, rfl, [], rfl, wreg_old (wreg_nil g) (hlt r List.mem_cons_self)⟩
    | none =>
      have e1 : some ((Need.this g.re, req), ({ g with re := g.re + 1 } : Comp.Gen TM)) = some ((nd, req'), g') := hrun
      cases e1
      exact ⟨reUp_re g, rfl, [], rfl, wreg_new (wreg_nil _) rfl (Nat.le_refl _) (fun a ha => absurd ha List.not_mem_nil)⟩
    | pair h t =>
      have e1 : some ((Need.this g.re, (g.re, Need.pair h t) :: req), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
          some ((nd, req'), g') := hrun
      cases e1
      refine ⟨reUp_re g, rfl, [(g.re, Need.pair h t)], rfl, ?_⟩
      exact wreg_one g (Need.pair h t) hlt (fun e => by cases e)
    | both r h t =>
      have e1 : some ((Need.this g.re, (g.re, Need.both r h t) :: req), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
          some ((nd, req'), g') := hrun
      cases e1
      refine ⟨reUp_re g, rfl, [(g.re, Need.both r h t)], rfl, ?_⟩
      exact wreg_one g (Need.both r h t) hlt (fun e => by cases e)
    | lax gg r h t =>
      have e1 : some ((Need.this g.re, (g.re, Need.lax gg r h t) :: req), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
          some ((nd, req'), g') := hrun
      cases e1
      refine ⟨reUp_re g, rfl, [(g.re, Need.lax gg r h t)], rfl, ?_⟩
      exact wreg_one g (Need.lax gg r h t) hlt (fun e => by cases e)
  | pair p q ihp ihq =>
    intro ned req g nd req' g' hrun hlt
    cases ned with
    | none =>
      obtain ⟨u, c, q1, hed, tel, rfl, rfl, w⟩ := goW (mk := Need.pair) ihp ihq hrun
        (fun a ha => absurd ha List.not_mem_nil) (fun a ha => absurd ha List.not_mem_nil)
      exact ⟨u, c, q1, rfl, w⟩
    | pair h t =>
      obtain ⟨u, c, q1, hed, tel, rfl, rfl, w⟩ := goW (mk := Need.pair) ihp ihq hrun
        (fun a ha => hlt a (List.mem_append_left _ ha)) (fun a ha => hlt a (List.mem_append_right _ ha))
      exact ⟨u, c, q1, rfl, w⟩
    | this r =>
      have e1 : (none : Option ((Need × List (Nat × Need)) × Comp.Gen TM)) = some ((nd, req'), g') := hrun
      cases e1
    | both r h t =>
      have e1 : (none : Option ((Need × List (Nat × Need)) × Comp.Gen TM)) = some ((nd, req'), g') := hrun
      cases e1
    | lax gg r h t =>
      have e1 : (none : Option ((Need × List (Nat × Need)) × Comp.Gen TM)) = some ((nd, req'), g') := hrun
      cases e1
  | both p q ihp ihq =>
    intro ned req g nd req' g' hrun hlt
    cases ned with
    | none =>
      obtain ⟨r, g1, e1, hrun⟩ := bindO_some hrun
      have e1' : some (g.re, ({ g with re := g.re + 1 } : Comp.Gen TM)) = some (r, g1) := e1
      cases e1'
      obtain ⟨u, c, q1, hed, tel, rfl, rfl, w⟩ := goW (mk := Need.both g.re) ihp ihq hrun
        (fun a ha => absurd ha List.not_mem_nil) (fun a ha => absurd ha List.not_mem_nil)
      exact ⟨(reUp_re g).trans u, c, q1, rfl,
        wreg_new w rfl u.re (fun a ha => absurd ha List.not_mem_nil)⟩
    | this r =>
      obtain ⟨u, c, q1, hed, tel, rfl, rfl, w⟩ := goW (mk := Need.both r) ihp ihq hrun
        (fun a ha => absurd ha List.not_mem_nil) (fun a ha => absurd ha List.not_mem_nil)
      exact ⟨u, c, q1, rfl, wreg_old w (hlt r List.mem_cons_self)⟩
    | pair h t =>
      obtain ⟨r, g1, e1, hrun⟩ := bindO_some hrun
      have e1' : some (g.re, ({ g with re := g.re + 1 } : Comp.Gen TM)) = some (r, g1) := e1
      cases e1'
      obtain ⟨u, c, q1, hed, tel, rfl, rfl, w⟩ := goW (mk := Need.both g.re) ihp ihq hrun
        (fun a ha => Nat.lt_succ_of_lt (hlt a (List.mem_append_left _ ha)))
        (fun a ha => Nat.lt_succ_of_lt (hlt a (List.mem_append_right _ ha)))
      exact ⟨(reUp_re g).trans u, c, q1, rfl, wreg_new w rfl u.re hlt⟩
    | both r h t =>
      obtain ⟨u, c, q1, hed, tel, rfl, rfl, w⟩ := goW (mk := Need.both r) ihp ihq hrun
        (fun a ha => hlt a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
        (fun a ha => hlt a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))
      exact ⟨u, c, q1, rfl, wreg_old w (hlt r List.mem_cons_self)⟩
    | lax gg r h t =>
      have e1 : (none : Option ((Need × List (Nat × Need)) × Comp.Gen TM)) = some ((nd, req'), g') := hrun
      cases e1

/-! ## `+soft-cons` with no noun of the caller -/

/-- The ops of a list read registers of `S` or what the ops before define. -/
def KonOK : (Nat → Prop) → List Pole → Prop
  | _, [] => True
  | S, op :: rest => (∀ r ∈ aliasReads op, S r) ∧ KonOK (fun x => S x ∨ aliasDst op = some x) rest

theorem KonOK.mono : ∀ {l : List Pole} {S S' : Nat → Prop}, (∀ x, S x → S' x) → KonOK S l → KonOK S' l
  | [], _, _, _, _ => trivial
  | op :: rest, S, S', hs, h =>
    ⟨fun r hr => hs r (h.1 r hr), KonOK.mono (fun x hx => hx.imp (hs x) id) h.2⟩

theorem KonOK.append : ∀ {l1 l2 : List Pole} {S : Nat → Prop}, KonOK S l1 →
    KonOK (fun x => S x ∨ x ∈ l1.filterMap aliasDst) l2 → KonOK S (l1 ++ l2)
  | [], l2, S, _, h2 => KonOK.mono (fun x hx => hx.elim id (fun h => absurd h List.not_mem_nil)) h2
  | op :: l1, l2, S, h1, h2 =>
    ⟨h1.1, KonOK.append h1.2 (KonOK.mono (fun x hx => by
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · obtain ⟨a, ha, hd⟩ := List.mem_filterMap.mp hx
        rcases List.mem_cons.mp ha with e1 | ha
        · subst e1; exact Or.inl (Or.inr hd)
        · exact Or.inr (List.mem_filterMap.mpr ⟨a, ha, hd⟩)) h2)⟩

theorem KonOK.read : ∀ {l : List Pole} {S : Nat → Prop} {i : Nat} {op : Pole} {r : Nat}, KonOK S l →
    l[i]? = some op → r ∈ aliasReads op → S r ∨ r ∈ (l.take i).filterMap aliasDst
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: l, S, 0, op, r, hk, h, hr => by
    have e : a = op := by simpa using h
    subst e
    exact Or.inl (hk.1 r hr)
  | a :: l, S, i + 1, op, r, hk, h, hr => by
    have h' : l[i]? = some op := by simpa using h
    rcases KonOK.read hk.2 h' hr with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_filterMap.mpr ⟨a, by simp, h1⟩)
    · obtain ⟨b, hb, hd⟩ := List.mem_filterMap.mp h1
      exact Or.inr (List.mem_filterMap.mpr ⟨b, by simp [hb], hd⟩)

theorem mem_erase_triple {a b d x : Nat} (h1 : a ≠ d) (h2 : b ≠ d) (hm : x ∈ [a, b, d].erase d) :
    x = a ∨ x = b := by
  have e : [a, b, d].erase d = [a, b] := by simp [List.erase_cons, h1, h2]
  rw [e] at hm
  simpa using hm

/-- **`+soft-cons` with no noun of the caller**: only `re-gen` moves; the ops define new registers, each once,
and read registers of the need or what the ops before define; the result is a register of the need or a new
one. -/
theorem softCons_reg : ∀ (ned : Need) (axe : Nat) (k : Sock) (g : Comp.Gen TM) (wal : List SoftWalk) (kon : List Pole)
    (rub : Nat) (g' : Comp.Gen TM),
    (softConsM [] ned axe k : CM TM (List SoftWalk × List Pole × Nat)) g = some ((wal, kon, rub), g') →
    (∀ a ∈ flattenNeed ned, a < g.re) →
    ReUp g g' ∧ g'.cond = g.cond ∧ ∃ D : List Nat, kon.map aliasDst = D.map some ∧ D.Nodup ∧
      (∀ d ∈ D, g.re ≤ d ∧ d < g'.re) ∧ KonOK (· ∈ flattenNeed ned) kon ∧ (rub ∈ flattenNeed ned ∨ rub ∈ D) := by
  intro ned
  induction ned with
  | this r =>
    intro axe k g wal kon rub g' hrun hlt
    have e1 : some ((([] : List SoftWalk), ([] : List Pole), r), g) = some ((wal, kon, rub), g') := by
      have e0 : (softConsM [] (Need.this r) axe k : CM TM (List SoftWalk × List Pole × Nat)) g =
          some (([], [], r), g) := by simp [softConsM, List.lookup, pure, StateT.pure]
      rw [← e0]; exact hrun
    cases e1
    exact ⟨ReUp.refl g, rfl, [], rfl, List.nodup_nil, fun d hd => absurd hd List.not_mem_nil, trivial,
      Or.inl List.mem_cons_self⟩
  | both r h t _ _ =>
    intro axe k g wal kon rub g' hrun hlt
    have e1 : some ((([] : List SoftWalk), ([] : List Pole), r), g) = some ((wal, kon, rub), g') := by
      have e0 : (softConsM [] (Need.both r h t) axe k : CM TM (List SoftWalk × List Pole × Nat)) g =
          some (([], [], r), g) := by simp [softConsM, List.lookup, pure, StateT.pure]
      rw [← e0]; exact hrun
    cases e1
    exact ⟨ReUp.refl g, rfl, [], rfl, List.nodup_nil, fun d hd => absurd hd List.not_mem_nil, trivial,
      Or.inl List.mem_cons_self⟩
  | lax gg r h t _ _ =>
    intro axe k g wal kon rub g' hrun
    have e0 : (softConsM [] (Need.lax gg r h t) axe k : CM TM (List SoftWalk × List Pole × Nat)) g = none := by
      simp [softConsM, List.lookup, crashM]
    rw [e0] at hrun
    cases hrun
  | none =>
    intro axe k g wal kon rub g' hrun hlt
    cases k with
    | void =>
      have e0 : (softConsM [] Need.none axe Sock.void : CM TM (List SoftWalk × List Pole × Nat)) g = none := by
        simp [softConsM, List.lookup, crashM, re, bind, StateT.bind]
      rw [e0] at hrun
      cases hrun
    | mk c d =>
      have e0 : (softConsM [] Need.none axe (Sock.mk c d) : CM TM (List SoftWalk × List Pole × Nat)) g =
          some (([], [Pole.imm d g.re], g.re), ({ g with re := g.re + 1 } : Comp.Gen TM)) := by
        simp [softConsM, List.lookup, re, bind, StateT.bind, pure, StateT.pure]
      rw [e0] at hrun
      cases hrun
      refine ⟨reUp_re g, rfl, [g.re], rfl, (by simp), fun x hx => ?_, ⟨fun r hr => ?_, trivial⟩,
        Or.inr List.mem_cons_self⟩
      · rw [List.mem_singleton.mp hx]
        exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · rw [reads_imm] at hr
        exact absurd hr List.not_mem_nil
  | pair h t ihh iht =>
    intro axe k g wal kon rub g' hrun hlt
    have e0 : (softConsM [] (Need.pair h t) axe k : CM TM (List SoftWalk × List Pole × Nat)) g =
        (do
          let (wh, oh, rh) ← softConsM [] h (Hoon.pegF axe 2) (So.hed k)
          let (wt, ot, rt) ← softConsM [] t (Hoon.pegF axe 3) (So.tel k)
          let r ← re
          pure (wh ++ wt, oh ++ ot ++ [Pole.con rh rt r], r) : CM TM (List SoftWalk × List Pole × Nat)) g := by
      simp [softConsM, List.lookup]
    rw [e0] at hrun
    obtain ⟨⟨wh, oh, rh⟩, g1, e1, hrun⟩ := bindO_some hrun
    obtain ⟨⟨wt, ot, rt⟩, g2, e2, hrun⟩ := bindO_some hrun
    obtain ⟨r, g3, e3, hrun⟩ := bindO_some hrun
    have e3' : some (g2.re, ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) = some (r, g3) := e3
    cases e3'
    have e4 : some ((wh ++ wt, oh ++ ot ++ [Pole.con rh rt g2.re], g2.re), ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) =
        some ((wal, kon, rub), g') := hrun
    cases e4
    obtain ⟨u1, c1, D1, m1, n1, b1, k1, r1⟩ := ihh _ _ g wh oh rh g1 e1 (fun a ha => hlt a (List.mem_append_left _ ha))
    obtain ⟨u2, c2, D2, m2, n2, b2, k2, r2⟩ := iht _ _ g1 wt ot rt g2 e2
      (fun a ha => Nat.lt_of_lt_of_le (hlt a (List.mem_append_right _ ha)) u1.re)
    have hrh : rh < g2.re := by
      rcases r1 with r1 | r1
      · have := hlt rh (List.mem_append_left _ r1); have := u1.re; have := u2.re; omega
      · have := (b1 rh r1).2; have := u2.re; omega
    have hrt : rt < g2.re := by
      rcases r2 with r2 | r2
      · have := hlt rt (List.mem_append_right _ r2); have := u1.re; have := u2.re; omega
      · exact (b2 rt r2).2
    have f1 : oh.filterMap aliasDst = D1 := filterMap_of_map m1
    have f2 : ot.filterMap aliasDst = D2 := filterMap_of_map m2
    refine ⟨(u1.trans u2).trans (reUp_re g2), c2.trans c1, D1 ++ D2 ++ [g2.re], ?_, ?_, ?_, ?_,
      Or.inr (List.mem_append_right _ List.mem_cons_self)⟩
    · rw [List.map_append, List.map_append, List.map_append, List.map_append, m1, m2]
      rfl
    · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n1, n2, fun a ha b hb e => ?_⟩,
        (by simp), fun a ha b hb e => ?_⟩
      · have := (b1 a ha).2; have := (b2 b hb).1; omega
      · have hb' := List.mem_singleton.mp hb
        rcases List.mem_append.mp ha with ha | ha
        · have := (b1 a ha).2; have := u2.re; omega
        · have := (b2 a ha).2; omega
    · intro d hd
      have := u1.re
      have := u2.re
      show g.re ≤ d ∧ d < g2.re + 1
      rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_append.mp hd with hd | hd
        · have := b1 d hd; omega
        · have := b2 d hd; omega
      · have := List.mem_singleton.mp hd; omega
    · refine KonOK.append (KonOK.append (KonOK.mono (fun x hx => List.mem_append_left _ hx) k1)
        (KonOK.mono (fun x hx => Or.inl (List.mem_append_right _ hx)) k2)) ⟨fun x hx => ?_, trivial⟩
      have hx' : x ∈ [rh, rt, g2.re].erase g2.re := hx
      show x ∈ flattenNeed (Need.pair h t) ∨ x ∈ (oh ++ ot).filterMap aliasDst
      rw [List.filterMap_append, f1, f2]
      rcases mem_erase_triple (by omega) (by omega) hx' with e5 | e5
      · rw [e5]
        rcases r1 with r1 | r1
        · exact Or.inl (List.mem_append_left _ r1)
        · exact Or.inr (List.mem_append_left _ r1)
      · rw [e5]
        rcases r2 with r2 | r2
        · exact Or.inl (List.mem_append_right _ r2)
        · exact Or.inr (List.mem_append_right _ r2)

/-! ## The tries of all the requests -/

/-- **The blocks of the tries of the requests**: a `Seg` that reads the sources of the requests only and
defines the registers of their needs and new ones. -/
theorem pesFold_seg {L0 e K : Nat} {f : Nat → Nat × Need → CM TM Nat}
    (hf : ∀ nxt rm, f nxt rm = monoTryLoop L0 rm.2 rm.1 nxt) :
    ∀ (req : List (Nat × Need)) (nxt : Nat) (g : Comp.Gen TM) (first : Nat) (g' : Comp.Gen TM),
    (req.foldlM f nxt) g = some (first, g') →
    g.drop = false → Lab g → L0 < g.bo → nxt = prevL L0 e g.bo →
    (reqFlat req).Nodup → (∀ x ∈ reqFlat req, x < K) → K ≤ g.re → (∀ rm ∈ req, rm.1 < g.re) →
    Seg L0 e g g' (fun a => ∃ rm ∈ req, a = rm.1) (fun a => a ∈ reqFlat req ∨ (g.re ≤ a ∧ a < g'.re)) ∧
      first = prevL L0 e g'.bo ∧
      (∀ a ∈ reqFlat req, ∃ x b, g.bo ≤ x ∧ HoonMap.get g'.blocks x = some b ∧ a ∈ blockDefs b) ∧
      ((∃ rm ∈ req, rm.2 ≠ Need.none) → g.bo < g'.bo) := by
  intro req
  induction req with
  | nil =>
    intro nxt g first g' hrun hd hl hL ho hn hK hre hr
    have e1 : some (nxt, g) = some (first, g') := hrun
    cases e1
    exact ⟨Seg.refl hl _ _, ho, fun a ha => absurd ha List.not_mem_nil,
      fun ⟨rm, hrm, _⟩ => absurd hrm List.not_mem_nil⟩
  | cons rm rest ih =>
    intro nxt g first g' hrun hd hl hL ho hn hK hre hr
    rw [List.foldlM_cons] at hrun
    obtain ⟨o1, g1, e1, hrun⟩ := bindO_some hrun
    rw [hf] at e1
    have hn' : (flattenNeed rm.2 ++ reqFlat rest).Nodup := hn
    obtain ⟨n1, n2, hdis⟩ := List.nodup_append.mp hn'
    have hK1 : ∀ x ∈ flattenNeed rm.2, x < K := fun x hx => hK x (List.mem_append_left _ hx)
    have hK2 : ∀ x ∈ reqFlat rest, x < K := fun x hx => hK x (List.mem_append_right _ hx)
    obtain ⟨A, ho1, c1, lt1⟩ := monoTryLoop_seg (e := e) (K := K) rm.2 rm.1 nxt g o1 g1 e1 hd hl hL ho n1 hK1 hre
      (hr rm List.mem_cons_self)
    obtain ⟨B, hfirst, c2, lt2⟩ := ih o1 g1 first g' hrun (A.drop.trans hd) A.lab (Nat.lt_of_lt_of_le hL A.bo) ho1
      n2 hK2 (Nat.le_trans hre A.re)
      (fun x hx => Nat.lt_of_lt_of_le (hr x (List.mem_cons_of_mem _ hx)) A.re)
    refine ⟨A.append B (fun a ha => Or.inl ⟨rm, List.mem_cons_self, ha⟩)
        (fun a ⟨x, hx, ha⟩ => ⟨x, List.mem_cons_of_mem _ hx, ha⟩) (fun a ha => ?_) (fun a ha => ?_)
        (fun a h1 h2 => ?_), hfirst, fun a ha => ?_, fun ⟨x, hx, hne⟩ => ?_⟩
    · rcases ha with ha | ha
      · exact Or.inl (List.mem_append_left _ ha)
      · exact Or.inr ⟨ha.1, Nat.lt_of_lt_of_le ha.2 B.re⟩
    · rcases ha with ha | ha
      · exact Or.inl (List.mem_append_right _ ha)
      · exact Or.inr ⟨Nat.le_trans A.re ha.1, ha.2⟩
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact hdis a h1 a h2 rfl
        · have := hK1 a h1; have := A.re; omega
      · rcases h2 with h2 | h2
        · have := hK2 a h2; omega
        · omega
    · have ha' : a ∈ flattenNeed rm.2 ++ reqFlat rest := ha
      rcases List.mem_append.mp ha' with ha' | ha'
      · obtain ⟨x, b, hx, hb, hab⟩ := c1 a ha'
        exact ⟨x, b, hx, by rw [B.keep x (A.lab x b hb)]; exact hb, hab⟩
      · obtain ⟨x, b, hx, hb, hab⟩ := c2 a ha'
        exact ⟨x, b, Nat.le_trans A.bo hx, hb, hab⟩
    · rcases List.mem_cons.mp hx with e2 | hx
      · subst e2
        exact Nat.lt_of_lt_of_le (lt1 hne) B.bo
      · exact Nat.lt_of_le_of_lt A.bo (lt2 ⟨x, hx, hne⟩)

end Formalization.SkaModel.Total
