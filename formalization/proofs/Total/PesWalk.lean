import proofs.Total.PesReg
import proofs.Sound.Compile.FinSoftW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The registers of the walk of `+coerce-soft`, of `+soft-cons` and of the tries

* `wholeNeed_reg`: the conses of `+whole-need` define new registers, each once.
* `coerceSoftW_regs`: the walk of `+coerce-soft` (`coerceSoftW`) moves `re-gen` only, and the registers of the
  entry need together with the registers of the needs of the requests and with those that the conses of the walk
  define are the registers of the code's need and new registers, each once (`WReg`: counted register by register);
  the conses read registers of the entry need or what the conses before define; the source of a request is a new register of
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
open Formalization.SkaModel.Opt (ReadAt)

/-! ## Lists of ops, by registers -/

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

/-- **`+whole-need`**: only `re-gen` moves; the ops define new registers, each once, and read registers of the need
or what the ops before define; the register of the whole noun is a register of the need or a new one. -/
theorem wholeNeed_reg : ∀ (ned : Need) (g : Comp.Gen TM) (bot : Need) (ops : List Pole) (g' : Comp.Gen TM),
    (wholeNeed ned : CM TM (Need × List Pole)) g = some ((bot, ops), g') → (∀ a ∈ flattenNeed ned, a < g.re) →
    ReUp g g' ∧ g'.cond = g.cond ∧ (ops.filterMap aliasDst).Nodup ∧
      (∀ d ∈ ops.filterMap aliasDst, g.re ≤ d ∧ d < g'.re) ∧ KonOK (· ∈ flattenNeed ned) ops ∧
      ∀ r, needTop bot = some r → r ∈ flattenNeed ned ∨ r ∈ ops.filterMap aliasDst := by
  intro ned
  induction ned with
  | none => intro g bot ops g' h; cases h
  | lax a b c d => intro g bot ops g' h; cases h
  | this r =>
    intro g bot ops g' h _
    have e : some ((Need.this r, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    refine ⟨ReUp.refl g, rfl, List.nodup_nil, fun d hd => absurd hd List.not_mem_nil, trivial, fun x hx => ?_⟩
    have hx : some r = some x := hx
    cases hx
    exact Or.inl List.mem_cons_self
  | both r a b _ _ =>
    intro g bot ops g' h _
    have e : some ((Need.both r a b, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    refine ⟨ReUp.refl g, rfl, List.nodup_nil, fun d hd => absurd hd List.not_mem_nil, trivial, fun x hx => ?_⟩
    have hx : some r = some x := hx
    cases hx
    exact Or.inl List.mem_cons_self
  | pair p q ihp ihq =>
    intro g bot ops g' h hlt
    rw [wholeNeed] at h
    obtain ⟨⟨bh, oh⟩, g1, e1, h⟩ := bindO_some h
    obtain ⟨⟨bt, ot⟩, g2, e2, h⟩ := bindO_some h
    obtain ⟨w, g3, e3, h⟩ := bindO_some h
    have e3' : some (g2.re, ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) = some (w, g3) := e3
    cases e3'
    obtain ⟨u1, c1, n1, b1, k1, t1⟩ := ihp g bh oh g1 e1 (fun a ha => hlt a (List.mem_append_left _ ha))
    obtain ⟨u2, c2, n2, b2, k2, t2⟩ := ihq g1 bt ot g2 e2
      (fun a ha => Nat.lt_of_lt_of_le (hlt a (List.mem_append_right _ ha)) u1.re)
    have v1 := u1.re
    have v2 := u2.re
    cases hh : needTop bh with
    | none => simp only [hh] at h; cases h
    | some rh =>
    cases ht : needTop bt with
    | none => simp only [hh, ht] at h; cases h
    | some rt =>
    simp only [hh, ht] at h
    have e4 : some ((Need.both g2.re bh bt, oh ++ ot ++ [Pole.con rh rt g2.re]),
        ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) = some ((bot, ops), g') := h
    cases e4
    have r1 := t1 rh hh
    have r2 := t2 rt ht
    have hrh : rh < g2.re := by
      rcases r1 with r1 | r1
      · have := hlt rh (List.mem_append_left _ r1); omega
      · have := (b1 rh r1).2; omega
    have hrt : rt < g2.re := by
      rcases r2 with r2 | r2
      · have := hlt rt (List.mem_append_right _ r2); omega
      · exact (b2 rt r2).2
    have ed : (oh ++ ot ++ [Pole.con rh rt g2.re]).filterMap aliasDst =
        oh.filterMap aliasDst ++ ot.filterMap aliasDst ++ [g2.re] := by
      rw [List.filterMap_append, List.filterMap_append]
      rfl
    refine ⟨(u1.trans u2).trans ⟨rfl, rfl, rfl, Nat.le_succ _⟩, c2.trans c1, ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [ed]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n1, n2, fun a ha b hb e => ?_⟩,
        (by simp), fun a ha b hb e => ?_⟩
      · have := (b1 a ha).2; have := (b2 b hb).1; omega
      · have hb' := List.mem_singleton.mp hb
        rcases List.mem_append.mp ha with ha | ha
        · have := (b1 a ha).2; omega
        · have := (b2 a ha).2; omega
    · intro d hd
      rw [ed] at hd
      show g.re ≤ d ∧ d < g2.re + 1
      rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_append.mp hd with hd | hd
        · have := b1 d hd; omega
        · have := b2 d hd; omega
      · have := List.mem_singleton.mp hd; omega
    · refine KonOK.append (KonOK.append (KonOK.mono (fun x hx => List.mem_append_left _ hx) k1)
        (KonOK.mono (fun x hx => Or.inl (List.mem_append_right _ hx)) k2)) ⟨fun x hx => ?_, trivial⟩
      have hx' : x ∈ [rh, rt, g2.re].erase g2.re := hx
      show x ∈ flattenNeed (Need.pair p q) ∨ x ∈ (oh ++ ot).filterMap aliasDst
      rw [List.filterMap_append]
      rcases mem_erase_triple (by omega) (by omega) hx' with e5 | e5
      · rw [e5]
        rcases r1 with r1 | r1
        · exact Or.inl (List.mem_append_left _ r1)
        · exact Or.inr (List.mem_append_left _ r1)
      · rw [e5]
        rcases r2 with r2 | r2
        · exact Or.inl (List.mem_append_right _ r2)
        · exact Or.inr (List.mem_append_right _ r2)
    · have hx : some g2.re = some x := hx
      cases hx
      right
      rw [ed]
      exact List.mem_append_right _ List.mem_cons_self

/-! ## The walk of `+coerce-soft` -/

/-- The registers of the needs of the requests. -/
def reqFlat (req : List (Nat × Need)) : List Nat := req.flatMap fun rm => flattenNeed rm.2

theorem reqFlat_append (a b : List (Nat × Need)) : reqFlat (a ++ b) = reqFlat a ++ reqFlat b := by
  simp [reqFlat, List.flatMap_append]

/-- **The registers behind the walk**, counted (`D` are the registers that the conses of the walk define): below
`re-gen` of the start they are those of the code's need `Lned`; from it up each is there at most once, below `re-gen` of the end. -/
structure WReg (g g' : Comp.Gen TM) (Lnd : List Nat) (req1 : List (Nat × Need)) (D : List Nat) (Lned : List Nat) :
    Prop where
  low : ∀ a, a < g.re → Lnd.count a + (reqFlat req1).count a + D.count a = Lned.count a
  high : ∀ a, g.re ≤ a → Lnd.count a + (reqFlat req1).count a + D.count a ≤ 1 ∧
    ((a ∈ Lnd ∨ a ∈ reqFlat req1 ∨ a ∈ D) → a < g'.re)
  src : ∀ rm ∈ req1, rm.1 ∈ Lnd ∧ g.re ≤ rm.1 ∧ rm.2 ≠ Need.none
  sub : ∀ a ∈ reqFlat req1, a ∈ Lned

theorem count_single_ne {a r : Nat} (h : a ≠ r) : [r].count a = 0 :=
  List.count_eq_zero_of_not_mem (fun hm => h (List.mem_singleton.mp hm))

theorem count_single_self (r : Nat) : [r].count r = 1 := by simp

theorem wreg_nil (g : Comp.Gen TM) : WReg g g [] [] [] [] :=
  ⟨fun a _ => rfl, fun a _ => ⟨Nat.zero_le _, fun h => h.elim (fun h => absurd h List.not_mem_nil)
    (fun h => h.elim (fun h => absurd h List.not_mem_nil) (fun h => absurd h List.not_mem_nil))⟩,
    fun rm h => absurd h List.not_mem_nil, fun a h => absurd h List.not_mem_nil⟩

/-- A register of the code's need that stays in the entry need. -/
theorem wreg_old {g g' : Comp.Gen TM} {L D M : List Nat} {q : List (Nat × Need)} (h : WReg g g' L q D M) {r : Nat}
    (hr : r < g.re) : WReg g g' (r :: L) q D (r :: M) := by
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
theorem wreg_new {g g1 g' : Comp.Gen TM} {L D M : List Nat} {q : List (Nat × Need)} (h : WReg g1 g' L q D M)
    (e1 : g1.re = g.re + 1) (hle : g1.re ≤ g'.re) (hM : ∀ a ∈ M, a < g.re) : WReg g g' (g.re :: L) q D M := by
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

/-- A register of the code's need that the conses define: it is not in the entry need, and the conses define new
registers `D2` on the way to it. -/
theorem wreg_cons {g g1 g' : Comp.Gen TM} {L D D2 M : List Nat} {q : List (Nat × Need)} (h : WReg g g1 L q D M)
    (hle : g.re ≤ g1.re) (hle' : g1.re ≤ g'.re) (hn : D2.Nodup) (hD : ∀ d ∈ D2, g1.re ≤ d ∧ d < g'.re) {r : Nat}
    (hr : r < g.re) : WReg g g' L q (D ++ D2 ++ [r]) (r :: M) := by
  have nl : ∀ {l : List Nat} {a : Nat}, (∀ x ∈ l, x ≠ a) → l.count a = 0 := fun h =>
    List.count_eq_zero_of_not_mem (fun hm => h _ hm rfl)
  refine ⟨fun a ha => ?_, fun a ha => ?_, h.src, fun a ha => List.mem_cons_of_mem _ (h.sub a ha)⟩
  · have e := h.low a ha
    have e2 : D2.count a = 0 := nl fun x hx e => by have := (hD x hx).1; omega
    rw [List.count_append, List.count_append, count_cons1 a r M]
    omega
  · obtain ⟨p1, p2⟩ := h.high a ha
    have e0 : [r].count a = 0 := count_single_ne (by omega)
    rw [List.count_append, List.count_append]
    by_cases c : a < g1.re
    · have e2 : D2.count a = 0 := nl fun x hx e => by have := (hD x hx).1; omega
      exact ⟨by omega, fun _ => by omega⟩
    · have m0 : ¬ (a ∈ L ∨ a ∈ reqFlat q ∨ a ∈ D) := fun hm => c (p2 hm)
      have n1 : L.count a = 0 := List.count_eq_zero_of_not_mem (fun hm => m0 (Or.inl hm))
      have n2 : (reqFlat q).count a = 0 := List.count_eq_zero_of_not_mem (fun hm => m0 (Or.inr (Or.inl hm)))
      have n3 : D.count a = 0 := List.count_eq_zero_of_not_mem (fun hm => m0 (Or.inr (Or.inr hm)))
      have n4 := List.nodup_iff_count.1 hn a
      refine ⟨by omega, fun hm => ?_⟩
      rcases hm with hm | hm | hm
      · exact absurd (Or.inl hm) m0
      · exact absurd (Or.inr (Or.inl hm)) m0
      · rcases List.mem_append.1 hm with hm | hm
        · rcases List.mem_append.1 hm with hm | hm
          · exact absurd (Or.inr (Or.inr hm)) m0
          · exact (hD a hm).2
        · have := List.mem_singleton.1 hm; omega

/-- The two halves of a cell, one walk after the other. -/
theorem wreg_two {g g1 g2 : Comp.Gen TM} {L1 L2 D1 D2 M1 M2 : List Nat} {q1 q2 : List (Nat × Need)}
    (h1 : WReg g g1 L1 q1 D1 M1) (h2 : WReg g1 g2 L2 q2 D2 M2) (hle1 : g.re ≤ g1.re) (hle2 : g1.re ≤ g2.re)
    (hM : ∀ a ∈ M2, a < g.re) : WReg g g2 (L1 ++ L2) (q2 ++ q1) (D1 ++ D2) (M1 ++ M2) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun rm hrm => ?_, fun a ha => ?_⟩
  rotate_left 3
  · rw [reqFlat_append] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_right _ (h2.sub a ha)
    · exact List.mem_append_left _ (h1.sub a ha)
  · have e1 := h1.low a ha
    have e2 := h2.low a (by omega)
    rw [reqFlat_append, List.count_append, List.count_append, List.count_append, List.count_append]
    omega
  · rw [reqFlat_append, List.count_append, List.count_append, List.count_append]
    by_cases c : a < g1.re
    · have e2 := h2.low a c
      have e0 : M2.count a = 0 := List.count_eq_zero_of_not_mem (fun hm => by have := hM _ hm; omega)
      obtain ⟨p1, p2⟩ := h1.high a ha
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨p1, p2⟩ := h1.high a ha
      obtain ⟨p3, p4⟩ := h2.high a (by omega)
      have n1 : L1.count a = 0 := List.count_eq_zero_of_not_mem (fun hm => by have := p2 (Or.inl hm); omega)
      have n2 : (reqFlat q1).count a = 0 :=
        List.count_eq_zero_of_not_mem (fun hm => by have := p2 (Or.inr (Or.inl hm)); omega)
      have n3 : D1.count a = 0 :=
        List.count_eq_zero_of_not_mem (fun hm => by have := p2 (Or.inr (Or.inr hm)); omega)
      refine ⟨by omega, fun hm => ?_⟩
      rcases hm with hm | hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · have := p2 (Or.inl hm); omega
        · exact p4 (Or.inl hm)
      · rcases List.mem_append.mp hm with hm | hm
        · exact p4 (Or.inr (Or.inl hm))
        · have := p2 (Or.inr (Or.inl hm)); omega
      · rcases List.mem_append.mp hm with hm | hm
        · have := p2 (Or.inr (Or.inr hm)); omega
        · exact p4 (Or.inr (Or.inr hm))
  · rcases List.mem_append.mp hrm with hrm | hrm
    · obtain ⟨p1, p2, p3⟩ := h2.src rm hrm
      exact ⟨List.mem_append_right _ p1, by omega, p3⟩
    · obtain ⟨p1, p2, p3⟩ := h1.src rm hrm
      exact ⟨List.mem_append_left _ p1, p2, p3⟩

/-- A request: a new register in the entry need, the part of the code's need in the request. -/
theorem wreg_one (g : Comp.Gen TM) (n : Need) (hlt : ∀ a ∈ flattenNeed n, a < g.re) (hne : n ≠ Need.none) :
    WReg g { g with re := g.re + 1 } [g.re] [(g.re, n)] [] (flattenNeed n) := by
  have erf : reqFlat [(g.re, n)] = flattenNeed n := by simp [reqFlat]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun rm hrm => ?_, fun a ha => by rw [erf] at ha; exact ha⟩
  · rw [erf, count_single_ne (by omega), List.count_nil]
    omega
  · rw [erf]
    have e0 : (flattenNeed n).count a = 0 :=
      List.count_eq_zero_of_not_mem (fun hm => by have := hlt a hm; omega)
    have e1 : [g.re].count a ≤ 1 := List.count_le_length
    refine ⟨by rw [List.count_nil]; omega, fun hm => ?_⟩
    rcases hm with hm | hm | hm
    · rw [List.mem_singleton.mp hm]
      exact Nat.lt_succ_self _
    · have := hlt a hm
      show a < g.re + 1
      omega
    · exact absurd hm List.not_mem_nil
  · rw [List.mem_singleton.mp hrm]
    exact ⟨List.mem_cons_self, Nat.le_refl _, hne⟩

/-- What the walk leaves: the entry need, the requests it produced and the conses it produced, which read registers
of the entry need or what the conses before define. -/
def WRes (g : Comp.Gen TM) (ned : Need) (req : List (Nat × Need)) (kon : List Pole) (nd : Need)
    (req' : List (Nat × Need)) (kon' : List Pole) (g' : Comp.Gen TM) : Prop :=
  ReUp g g' ∧ g'.cond = g.cond ∧ ∃ req1 k1, req' = req1 ++ req ∧ kon' = kon ++ k1 ∧
    KonOK (· ∈ flattenNeed nd) k1 ∧ WReg g g' (flattenNeed nd) req1 (k1.filterMap aliasDst) (flattenNeed ned)

/-- The walk of one half, at any requests and conses. -/
def WHalf (p : NeedOrd) (h : Need) : Prop :=
  ∀ (req : List (Nat × Need)) (kon : List Pole) (g : Comp.Gen TM) (nd : Need) (req' : List (Nat × Need))
    (kon' : List Pole) (g' : Comp.Gen TM),
    (coerceSoftW p h req kon : CM TM (Need × List (Nat × Need) × List Pole)) g = some ((nd, req', kon'), g') →
    (∀ a ∈ flattenNeed h, a < g.re) → WRes g h req kon nd req' kon' g'

/-- The walk of the two halves (the local `go` of `coerceSoftW`), `F` what is made of them. -/
theorem goW {p q : NeedOrd} {h t : Need} {req : List (Nat × Need)} {kon : List Pole} {g g' : Comp.Gen TM}
    {α : Type} {F : Need → Need → List (Nat × Need) → List Pole → CM TM α} {out : α}
    (hrun : (do
      let (hed, req1, kon1) ← coerceSoftW p h req kon
      let (tel, req2, kon2) ← coerceSoftW q t req1 kon1
      F hed tel req2 kon2 : CM TM α) g = some (out, g'))
    (ihp : WHalf p h) (ihq : WHalf q t)
    (hh : ∀ a ∈ flattenNeed h, a < g.re) (ht : ∀ a ∈ flattenNeed t, a < g.re) :
    ∃ g2 hed tel req1 k1, ReUp g g2 ∧ g2.cond = g.cond ∧ KonOK (· ∈ flattenNeed hed ++ flattenNeed tel) k1 ∧
      WReg g g2 (flattenNeed hed ++ flattenNeed tel) req1 (k1.filterMap aliasDst) (flattenNeed h ++ flattenNeed t) ∧
      F hed tel (req1 ++ req) (kon ++ k1) g2 = some (out, g') := by
  obtain ⟨⟨hed, r1, k1⟩, g1, e1, hrun⟩ := bindO_some hrun
  obtain ⟨⟨tel, r2, k2⟩, g2, e2, hrun⟩ := bindO_some hrun
  obtain ⟨u1, c1, q1, n1, rfl, rfl, o1, w1⟩ := ihp req kon g hed r1 k1 g1 e1 hh
  obtain ⟨u2, c2, q2, n2, rfl, rfl, o2, w2⟩ := ihq (q1 ++ req) (kon ++ n1) g1 tel r2 k2 g2 e2
    (fun a ha => Nat.lt_of_lt_of_le (ht a ha) u1.re)
  refine ⟨g2, hed, tel, q2 ++ q1, n1 ++ n2, u1.trans u2, c2.trans c1,
    KonOK.append (KonOK.mono (fun x hx => List.mem_append_left _ hx) o1)
      (KonOK.mono (fun x hx => Or.inl (List.mem_append_right _ hx)) o2), ?_, ?_⟩
  · rw [List.filterMap_append]
    exact wreg_two w1 w2 u1.re u2.re ht
  · rw [List.append_assoc, ← List.append_assoc kon]
    exact hrun

theorem reUp_re (g : Comp.Gen TM) : ReUp g { g with re := g.re + 1 } := ⟨rfl, rfl, rfl, Nat.le_succ _⟩

/-- The end of the walk at a cell of the shape against a whole register `r` of the code: `+whole-need` of the entry
need, and the move of the consed noun into `r`. -/
theorem wres_cons {g g2 g' : Comp.Gen TM} {hed tel nd : Need} {req1 req req' : List (Nat × Need)}
    {k1 kon kon' : List Pole} {r : Nat} {M : List Nat} {ned : Need} (u : ReUp g g2) (c : g2.cond = g.cond)
    (o : KonOK (· ∈ flattenNeed hed ++ flattenNeed tel) k1)
    (W : WReg g g2 (flattenNeed hed ++ flattenNeed tel) req1 (k1.filterMap aliasDst) M)
    (h : tailCons r hed tel (req1 ++ req) (kon ++ k1) g2 = some ((nd, req', kon'), g')) (hr : r < g.re)
    (hned : flattenNeed ned = r :: M) (hM : ∀ a ∈ M, a < g.re) : WRes g ned req kon nd req' kon' g' := by
  obtain ⟨w, bh, bt, ops, hw, rfl, rfl, rfl⟩ := tailCons_inv h
  have hlt : ∀ a ∈ flattenNeed (Need.pair hed tel), a < g2.re := fun a ha => by
    by_cases ca : a < g.re
    · exact Nat.lt_of_lt_of_le ca u.re
    · exact (W.high a (Nat.le_of_not_lt ca)).2 (Or.inl ha)
  obtain ⟨u2, c2, n2, b2, k2, t2⟩ := wholeNeed_reg _ g2 _ ops g' hw hlt
  have htop := t2 w rfl
  have hwr : ∀ x ∈ aliasReads (Pole.mov w r), x = w := fun x hx => by
    have hx : x ∈ [w, r].erase r := hx
    by_cases e : w = r
    · subst e; simpa using hx
    · have e' : [w, r].erase r = [w] := by simp [List.erase_cons, e]
      rw [e'] at hx
      exact List.mem_singleton.1 hx
  refine ⟨u.trans u2, c2.trans c, req1, k1 ++ ops ++ [Pole.mov w r], rfl, by simp only [List.append_assoc],
    KonOK.append (KonOK.append o (KonOK.mono (fun x hx => Or.inl hx) k2)) ⟨fun x hx => ?_, trivial⟩, ?_⟩
  · rw [hwr x hx, List.filterMap_append]
    exact htop.imp id (fun h => List.mem_append_right _ h)
  · rw [hned, List.filterMap_append, List.filterMap_append]
    exact wreg_cons W u.re u2.re n2 b2 hr

/-- **The registers of the walk of `+coerce-soft`.** -/
theorem coerceSoftW_regs : ∀ (np : NeedOrd) (ned : Need), WHalf np ned := by
  have n0 : ∀ {g : Comp.Gen TM}, ∀ a ∈ flattenNeed Need.none, a < g.re := fun a ha => absurd ha List.not_mem_nil
  intro np
  induction np with
  | none =>
    intro ned req kon g nd req' kon' g' hrun hlt
    by_cases c : ned = Need.none
    · subst c
      have e1 : some ((Need.none, req, kon), g) = some ((nd, req', kon'), g') := hrun
      cases e1
      exact ⟨ReUp.refl g, rfl, [], [], rfl, (List.append_nil _).symm, trivial, wreg_nil g⟩
    · simp [coerceSoftW, c, crashM] at hrun
  | lax p q _ _ =>
    intro ned req kon g nd req' kon' g' hrun
    cases hrun
  | this =>
    intro ned req kon g nd req' kon' g' hrun hlt
    have one : ∀ n : Need, n = ned → n ≠ Need.none →
        some ((Need.this g.re, (g.re, n) :: req, kon), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
          some ((nd, req', kon'), g') → WRes g ned req kon nd req' kon' g' := by
      intro n en hn e1
      cases en
      cases e1
      exact ⟨reUp_re g, rfl, [(g.re, ned)], [], rfl, (List.append_nil _).symm, trivial, wreg_one g ned hlt hn⟩
    cases ned with
    | this r =>
      have e1 : some ((Need.this r, req, kon), g) = some ((nd, req', kon'), g') := hrun
      cases e1
      exact ⟨ReUp.refl g, rfl, [], [], rfl, (List.append_nil _).symm, trivial,
        wreg_old (wreg_nil g) (hlt r List.mem_cons_self)⟩
    | none =>
      have e1 : some ((Need.this g.re, req, kon), ({ g with re := g.re + 1 } : Comp.Gen TM)) =
        some ((nd, req', kon'), g') := hrun
      cases e1
      exact ⟨reUp_re g, rfl, [], [], rfl, (List.append_nil _).symm, trivial,
        wreg_new (wreg_nil _) rfl (Nat.le_refl _) (fun a ha => absurd ha List.not_mem_nil)⟩
    | pair h t => exact one _ rfl (fun e => by cases e) hrun
    | both r h t => exact one _ rfl (fun e => by cases e) hrun
    | lax gg r h t => exact one _ rfl (fun e => by cases e) hrun
  | pair p q ihp ihq =>
    intro ned req kon g nd req' kon' g' hrun hlt
    cases ned with
    | none =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailPlain Need.pair) hrun (ihp _) (ihq _) n0 n0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv h
      exact ⟨u, c, q1, k1, rfl, rfl, o, w⟩
    | pair h t =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailPlain Need.pair) hrun (ihp _) (ihq _)
        (fun a ha => hlt a (List.mem_append_left _ ha)) (fun a ha => hlt a (List.mem_append_right _ ha))
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv h
      exact ⟨u, c, q1, k1, rfl, rfl, o, w⟩
    | this r =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailCons r) hrun (ihp _) (ihq _) n0 n0
      exact wres_cons u c o w h (hlt r List.mem_cons_self) rfl (fun a ha => absurd ha List.not_mem_nil)
    | both r h t =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailCons r) hrun (ihp _) (ihq _)
        (fun a ha => hlt a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
        (fun a ha => hlt a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))
      exact wres_cons u c o w h (hlt r List.mem_cons_self) rfl (fun a ha => hlt a (List.mem_cons_of_mem _ ha))
    | lax gg r h t => cases hrun
  | both p q ihp ihq =>
    intro ned req kon g nd req' kon' g' hrun hlt
    have up : ∀ {S S' : List Nat} {l : List Pole}, (∀ x ∈ S, x ∈ S') → KonOK (· ∈ S) l → KonOK (· ∈ S') l :=
      fun hs h => KonOK.mono hs h
    cases ned with
    | none =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailPlain (Need.both g.re))
        (g := { g with re := g.re + 1 }) hrun (ihp _) (ihq _) n0 n0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv h
      exact ⟨(reUp_re g).trans u, c, q1, k1, rfl, rfl, up (fun x hx => List.mem_cons_of_mem _ hx) o,
        wreg_new w rfl u.re (fun a ha => absurd ha List.not_mem_nil)⟩
    | this r =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailPlain (Need.both r)) hrun (ihp _) (ihq _) n0 n0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv h
      exact ⟨u, c, q1, k1, rfl, rfl, up (fun x hx => List.mem_cons_of_mem _ hx) o,
        wreg_old w (hlt r List.mem_cons_self)⟩
    | pair h t =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailPlain (Need.both g.re))
        (g := { g with re := g.re + 1 }) hrun (ihp _) (ihq _)
        (fun a ha => Nat.lt_succ_of_lt (hlt a (List.mem_append_left _ ha)))
        (fun a ha => Nat.lt_succ_of_lt (hlt a (List.mem_append_right _ ha)))
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv h
      exact ⟨(reUp_re g).trans u, c, q1, k1, rfl, rfl, up (fun x hx => List.mem_cons_of_mem _ hx) o,
        wreg_new w rfl u.re hlt⟩
    | both r h t =>
      obtain ⟨g2, hed, tel, q1, k1, u, c, o, w, h⟩ := goW (F := tailPlain (Need.both r)) hrun (ihp _) (ihq _)
        (fun a ha => hlt a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
        (fun a ha => hlt a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv h
      exact ⟨u, c, q1, k1, rfl, rfl, up (fun x hx => List.mem_cons_of_mem _ hx) o,
        wreg_old w (hlt r List.mem_cons_self)⟩
    | lax gg r h t => cases hrun

/-! ## `+soft-cons` with no noun of the caller -/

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
