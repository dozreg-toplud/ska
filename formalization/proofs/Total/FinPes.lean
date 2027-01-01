import proofs.Total.ColDone

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `finish` at a pessimized shape returns: `+coerce-soft`

`finPes_some_ret`: the end of `finish` at a pessimized shape `np` (`+coerce-soft`, then
`+to-straight` of its product) returns, from

* `StraightPre g o` of the graph handed to it (the same clause that `finish ~` needs);
* `PesW np ned`: the pessimized shape against the code's need, the walk of `+coerce-soft` read as a relation
  (its crash sites: `%lax-in-a-shape`, `?>  ?=(%none -.ned.nex)`, `?@  -.ned.nex  !!`,
  `?<  &(?=(%none -.hed) ?=(%none -.tel))`); `proofs/Total/PesShape.lean` proves it of what
  `+msg-need-ord-kept` returns;
* the need has no `%lax`, and its registers are below `re-gen` (`+mono-try-call` asserts `?<  =(r r.ned)`: the
  registers it takes apart are fresh ones);
* every block of the graph is below `bo-gen` (so that the blocks of `+mono-try-call` are new ones);
* the bell's sock is not `%void` (`+soft-cons` reads it where the need is `%none`).

The blocks that `+coerce-soft` emits have no parameter, jump without arguments, and go to blocks that were there
before them; so the graph keeps `StraightPre`, at the block that was emitted last (`straightPre_ext`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

/-! ## The walk of `+coerce-soft` as a relation -/

/-- **(PES-W)**: the walk of `+coerce-soft` at the pessimized shape and the code's need meets none of its crash
sites.  Where the shape is a plain cell and the code has a register for the noun (`%this`, `%both`), the noun
is consed of the parts of the entry need by `+whole-need`, which returns when the cell can be consed
(`FullO`, `proofs/Total/WholeOrd.lean`: no `%whole-need-none`, and `?>  ?=(%both -.bot)` holds of what
`+whole-need` hands back for a cell). -/
def PesW : NeedOrd → Need → Prop
  | NeedOrd.none, ned => ned = Need.none
  | NeedOrd.lax _ _, _ => False
  | NeedOrd.this, _ => True
  | NeedOrd.pair p q, ned => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧
      (match ned with
       | Need.none => PesW p Need.none ∧ PesW q Need.none
       | Need.pair h t => PesW p h ∧ PesW q t
       | Need.this _ => (PesW p Need.none ∧ PesW q Need.none) ∧ FullO (NeedOrd.pair p q) = true
       | Need.both _ h t => (PesW p h ∧ PesW q t) ∧ FullO (NeedOrd.pair p q) = true
       | Need.lax _ _ _ _ => False)
  | NeedOrd.both p q, ned => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧
      (match ned with
       | Need.none => PesW p Need.none ∧ PesW q Need.none
       | Need.this _ => PesW p Need.none ∧ PesW q Need.none
       | Need.pair h t => PesW p h ∧ PesW q t
       | Need.both _ h t => PesW p h ∧ PesW q t
       | Need.lax _ _ _ _ => False)

/-- From `g` to `g'` only `re-gen` moved, and up. -/
structure ReUp (g g' : Gen TM) : Prop where
  blocks : g'.blocks = g.blocks
  bo : g'.bo = g.bo
  drop : g'.drop = g.drop
  re : g.re ≤ g'.re

theorem ReUp.refl (g : Gen TM) : ReUp g g := ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem ReUp.trans {g g' g'' : Gen TM} (h : ReUp g g') (h' : ReUp g' g'') : ReUp g g'' :=
  ⟨h'.blocks.trans h.blocks, h'.bo.trans h.bo, h'.drop.trans h.drop, Nat.le_trans h.re h'.re⟩

theorem re_reup (g : Gen TM) : Ret (re : CM TM Nat) g (fun r g' => r = g.re ∧ ReUp g g' ∧ g'.re = g.re + 1) :=
  ⟨g.re, _, rfl, rfl, ⟨rfl, rfl, rfl, Nat.le_succ _⟩, rfl⟩

/-- A need that is a cell or a `%both`. -/
def Cel : Need → Prop
  | Need.pair _ _ => True
  | Need.both _ _ _ => True
  | _ => False

/-- An entry of `req` of `+coerce-soft`: a fresh register, and a part of the code's need that is a cell. -/
def ReqOK (K : Nat) (rm : Nat × Need) : Prop :=
  K ≤ rm.1 ∧ noLax rm.2 = true ∧ Cel rm.2 ∧ ∀ x ∈ flattenNeed rm.2, x < K

/-- What the walk leaves: only `re-gen` moved; the entry need has no `%lax` and the pessimized shape; the new
entries of `req` are as `ReqOK` has them. -/
def WPost (K : Nat) (np : NeedOrd) (req : List (Nat × Need)) (g : Gen TM)
    (out : Need × List (Nat × Need) × List Pole) (g' : Gen TM) : Prop :=
  ReUp g g' ∧ noLax out.1 = true ∧ needToOrd out.1 = np ∧
    ∃ req1, out.2.1 = req1 ++ req ∧ ∀ rm ∈ req1, ReqOK K rm

theorem OnlyRe.reUp {g g' : Gen TM} (h : OnlyRe g g') : ReUp g g' := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, hn⟩

/-- The two halves of a cell of the walk, and what is made of them. -/
theorem pesGo_ret {K : Nat} {p q : NeedOrd} {req : List (Nat × Need)} {g : Gen TM} {α : Type}
    {Q : α → Gen TM → Prop}
    {m1 : CM TM (Need × List (Nat × Need) × List Pole)}
    {m2 : List (Nat × Need) → List Pole → CM TM (Need × List (Nat × Need) × List Pole)}
    {F : Need → Need → List (Nat × Need) → List Pole → CM TM α}
    (h1 : Ret m1 g (WPost K p req g))
    (h2 : ∀ r1 k1 g1, ReUp g g1 → Ret (m2 r1 k1) g1 (WPost K q r1 g1))
    (hF : ∀ hed tel r2 k2 g2, ReUp g g2 → noLax hed = true → noLax tel = true → needToOrd hed = p →
      needToOrd tel = q → (∃ q', r2 = q' ++ req ∧ ∀ rm ∈ q', ReqOK K rm) → Ret (F hed tel r2 k2) g2 Q) :
    Ret (do
      let (hed, req1, kon1) ← m1
      let (tel, req2, kon2) ← m2 req1 kon1
      F hed tel req2 kon2 : CM TM α) g Q := by
  refine Ret.bind h1 fun out g1 hp => ?_
  obtain ⟨hed, r1, k1⟩ := out
  obtain ⟨u1, nl1, nn1, q1, e1, ok1⟩ := hp
  refine Ret.bind (h2 r1 k1 g1 u1) fun out2 g2 hp2 => ?_
  obtain ⟨tel, r2, k2⟩ := out2
  obtain ⟨u2, nl2, nn2, q2, e2, ok2⟩ := hp2
  refine hF hed tel r2 k2 g2 (u1.trans u2) nl1 nl2 nn1 nn2 ⟨q2 ++ q1, ?_, ?_⟩
  · have e1' : r1 = q1 ++ req := e1
    have e2' : r2 = q2 ++ r1 := e2
    rw [e2', e1', List.append_assoc]
  · intro rm hrm
    rcases List.mem_append.mp hrm with h | h
    · exact ok2 rm h
    · exact ok1 rm h

theorem noLax_pair {h t : Need} (hn : noLax (Need.pair h t) = true) : noLax h = true ∧ noLax t = true := by
  simpa [noLax] using hn

theorem noLax_both {r : Nat} {h t : Need} (hn : noLax (Need.both r h t) = true) :
    noLax h = true ∧ noLax t = true := by
  simpa [noLax] using hn

/-- **The walk of `+coerce-soft` returns** under (PES-W) on a need with no `%lax`: only `re-gen` moves, the entry
need has no `%lax` and the pessimized shape, and every entry of `req` is a fresh register with a part of the need
that is a cell.  At a cell of the shape against a register of the code, `+whole-need` returns on the cell of the
entry need (its shape is the cell of the pessimized shape, which can be consed) and hands back a `%both`. -/
theorem coerceSoftW_ret (K : Nat) : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (kon : List Pole)
    (g : Gen TM), PesW np ned → noLax ned = true → (∀ x ∈ flattenNeed ned, x < K) → K ≤ g.re →
    Ret (coerceSoftW np ned req kon : CM TM (Need × List (Nat × Need) × List Pole)) g (WPost K np req g) := by
  intro np
  induction np with
  | none =>
    intro ned req kon g hW hn hr hK
    simp only [PesW] at hW
    subst hW
    simp only [coerceSoftW, ite_true]
    exact Ret.pure ⟨ReUp.refl g, rfl, rfl, [], rfl, fun _ h => by cases h⟩
  | lax a b _ _ =>
    intro ned req kon g hW
    simp only [PesW] at hW
  | this =>
    intro ned req kon g hW hn hr hK
    cases ned with
    | this r =>
      simp only [coerceSoftW]
      exact Ret.pure ⟨ReUp.refl g, rfl, rfl, [], rfl, fun _ h => by cases h⟩
    | none =>
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      exact Ret.pure ⟨hp.2.1, rfl, rfl, [], rfl, fun _ h => by cases h⟩
    | lax gg r h t => simp [noLax] at hn
    | pair h t =>
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      refine Ret.pure ⟨hp.2.1, rfl, rfl, [(r, Need.pair h t)], rfl, fun rm hrm => ?_⟩
      rw [List.mem_singleton] at hrm
      subst hrm
      exact ⟨by rw [hp.1]; exact hK, hn, trivial, hr⟩
    | both r0 h t =>
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      refine Ret.pure ⟨hp.2.1, rfl, rfl, [(r, Need.both r0 h t)], rfl, fun rm hrm => ?_⟩
      rw [List.mem_singleton] at hrm
      subst hrm
      exact ⟨by rw [hp.1]; exact hK, hn, trivial, hr⟩
  | pair p q ihp ihq =>
    intro ned req kon g hW hn hr hK
    have nlp : ∀ a b, noLax a = true → noLax b = true → noLax (Need.pair a b) = true := fun a b ha hb => by
      simp [noLax, ha, hb]
    -- the end of the walk at a cell: with a register `w` of the code the cell is consed
    have fin : ∀ (w : Option Nat), (w.isSome = true → FullO (NeedOrd.pair p q) = true) →
        ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) → ∀ hed tel r2 k2 g2, ReUp g g2 → noLax hed = true →
        noLax tel = true → needToOrd hed = p → needToOrd tel = q →
        (∃ q', r2 = q' ++ req ∧ ∀ rm ∈ q', ReqOK K rm) →
        Ret (if hed = Need.none ∧ tel = Need.none then crashM else
          match w with
          | Option.none => pure (Need.pair hed tel, r2, k2)
          | some w => do
            let (bot, ops) ← wholeNeed (Need.pair hed tel)
            match bot with
            | Need.both r _ _ => pure (Need.pair hed tel, r2, k2 ++ ops ++ [Pole.mov r w])
            | _ => crashM : CM TM (Need × List (Nat × Need) × List Pole)) g2
          (WPost K (NeedOrd.pair p q) req g) := by
      intro w hw hpq hed tel r2 k2 g2 u nl1 nl2 e1 e2 hq
      by_cases c : hed = Need.none ∧ tel = Need.none
      · exact absurd ⟨by rw [← e1, c.1]; rfl, by rw [← e2, c.2]; rfl⟩ hpq
      · rw [ite_eq_right c]
        have hord : needToOrd (Need.pair hed tel) = NeedOrd.pair p q := by simp only [needToOrd, e1, e2]
        cases w with
        | none => exact Ret.pure ⟨u, nlp _ _ nl1 nl2, hord, hq⟩
        | some w =>
          refine Ret.bind (wholeNeed_ret (Need.pair hed tel) g2 (nlp _ _ nl1 nl2)
            (by rw [hord]; exact hw rfl)) fun x g3 o3 => ?_
          obtain ⟨bot, ops⟩ := x
          have o3' : WholeOut g2 g3 (Need.pair hed tel) bot := o3
          obtain ⟨r, a, b, rfl⟩ := o3'.cel ⟨hed, tel, rfl⟩
          exact Ret.pure ⟨u.trans o3'.only.reUp, nlp _ _ nl1 nl2, hord, hq⟩
    cases ned with
    | none =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      exact pesGo_ret (ihp Need.none req kon g hW.2.1 rfl hr hK)
        (fun r1 k1 g1 u => ihq Need.none r1 k1 g1 hW.2.2 rfl hr (Nat.le_trans hK u.re))
        (fin Option.none (fun e => by cases e) hW.1)
    | pair h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_pair hn
      exact pesGo_ret (ihp h req kon g hW.2.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) hK)
        (fun r1 k1 g1 u => ihq t r1 k1 g1 hW.2.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK u.re)) (fin Option.none (fun e => by cases e) hW.1)
    | this r =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      exact pesGo_ret (ihp Need.none req kon g hW.2.1.1 rfl (fun x hx => by cases hx) hK)
        (fun r1 k1 g1 u => ihq Need.none r1 k1 g1 hW.2.1.2 rfl (fun x hx => by cases hx)
          (Nat.le_trans hK u.re)) (fin (some r) (fun _ => hW.2.2) hW.1)
    | both r h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_both hn
      exact pesGo_ret (ihp h req kon g hW.2.1.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) hK)
        (fun r1 k1 g1 u => ihq t r1 k1 g1 hW.2.1.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK u.re)) (fin (some r) (fun _ => hW.2.2) hW.1)
    | lax gg r h t => simp only [PesW] at hW; exact hW.2.elim
  | both p q ihp ihq =>
    intro ned req kon g hW hn hr hK
    have nlb : ∀ r a b, noLax a = true → noLax b = true → noLax (Need.both r a b) = true := fun r a b ha hb => by
      simp [noLax, ha, hb]
    have fin : ∀ (r : Nat) (g0 : Gen TM), ReUp g g0 → ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) →
        ∀ hed tel r2 k2 g2, ReUp g0 g2 → noLax hed = true →
        noLax tel = true → needToOrd hed = p → needToOrd tel = q →
        (∃ q', r2 = q' ++ req ∧ ∀ rm ∈ q', ReqOK K rm) →
        Ret (if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, r2, k2) :
          CM TM (Need × List (Nat × Need) × List Pole)) g2 (WPost K (NeedOrd.both p q) req g) := by
      intro r g0 u0 hpq hed tel r2 k2 g2 u nl1 nl2 e1 e2 hq
      by_cases c : hed = Need.none ∧ tel = Need.none
      · exact absurd ⟨by rw [← e1, c.1]; rfl, by rw [← e2, c.2]; rfl⟩ hpq
      · rw [ite_eq_right c]
        exact Ret.pure ⟨u0.trans u, nlb _ _ _ nl1 nl2, by simp only [needToOrd, e1, e2], hq⟩
    cases ned with
    | none =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      exact pesGo_ret (ihp Need.none req kon g' hW.2.1 rfl hr (Nat.le_trans hK hp.2.1.re))
        (fun r1 k1 g1 u => ihq Need.none r1 k1 g1 hW.2.2 rfl hr (Nat.le_trans hK (Nat.le_trans hp.2.1.re u.re)))
        (fin r g' hp.2.1 hW.1)
    | this r =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      exact pesGo_ret (ihp Need.none req kon g hW.2.1 rfl (fun x hx => by cases hx) hK)
        (fun r1 k1 g1 u => ihq Need.none r1 k1 g1 hW.2.2 rfl (fun x hx => by cases hx)
          (Nat.le_trans hK u.re)) (fin r g (ReUp.refl g) hW.1)
    | pair h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_pair hn
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      exact pesGo_ret
        (ihp h req kon g' hW.2.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) (Nat.le_trans hK hp.2.1.re))
        (fun r1 k1 g1 u => ihq t r1 k1 g1 hW.2.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK (Nat.le_trans hp.2.1.re u.re))) (fin r g' hp.2.1 hW.1)
    | both r h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_both hn
      exact pesGo_ret (ihp h req kon g hW.2.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) hK)
        (fun r1 k1 g1 u => ihq t r1 k1 g1 hW.2.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK u.re)) (fin r g (ReUp.refl g) hW.1)
    | lax gg r h t => simp only [PesW] at hW; exact hW.2.elim

/-! ## `+soft-cons` -/

theorem hed_ne_void {k : Sock} (h : k ≠ Sock.void) : So.hed k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem tel_ne_void {k : Sock} (h : k ≠ Sock.void) : So.tel k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.tel, Sock.dunno]

/-- **`+soft-cons` with no `tom` returns** on a need with no `%lax` at a sock that is not `%void`; only `re-gen`
moves. -/
theorem softConsM_ret : ∀ (ned : Need) (axe : Nat) (k : Sock) (g : Gen TM), noLax ned = true → k ≠ Sock.void →
    Ret (softConsM [] ned axe k : CM TM (List SoftWalk × List Pole × Nat)) g (fun _ g' => ReUp g g') := by
  intro ned
  induction ned with
  | none =>
    intro axe k g hn hk
    cases k with
    | void => exact absurd rfl hk
    | mk c d =>
      simp only [softConsM, List.lookup]
      exact Ret.bind (re_reup g) fun r g' hp => Ret.pure hp.2.1
  | this r => intro axe k g hn hk; simp only [softConsM, List.lookup]; exact Ret.pure (ReUp.refl g)
  | both r h t _ _ => intro axe k g hn hk; simp only [softConsM, List.lookup]; exact Ret.pure (ReUp.refl g)
  | lax gg r h t _ _ => intro axe k g hn; simp [noLax] at hn
  | pair h t ihh iht =>
    intro axe k g hn hk
    have hn' := noLax_pair hn
    simp only [softConsM, List.lookup]
    refine Ret.bind (ihh _ _ g hn'.1 (hed_ne_void hk)) fun o1 g1 u1 => ?_
    obtain ⟨wh, oh, rh⟩ := o1
    refine Ret.bind (iht _ _ g1 hn'.2 (tel_ne_void hk)) fun o2 g2 u2 => ?_
    obtain ⟨wt, ot, rt⟩ := o2
    exact Ret.bind (re_reup g2) fun r g3 hp => Ret.pure ((u1.trans u2).trans hp.2.1)

/-! ## The blocks of `+mono-try-call` -/

/-- `t` is the label of a block. -/
abbrev BK (g : Gen TM) (t : Nat) : Prop := (HoonMap.get g.blocks t).isSome = true

/-- A block that `+coerce-soft` emits: no parameter, targets that are blocks, no `%bom` label, no `%lti`, and
jumps without arguments. -/
structure EmOK (g : Gen TM) (b : Blob) : Prop where
  par : b.par = []
  tgt : ∀ t ∈ finTargets b.fin, BK g t
  bom : bomLabel b.fin = none
  nolti : ∀ n r z o', b.fin ≠ Termin.lti n r z o'
  args : ∀ bj ∈ chaseJmps b.fin, bj.2.args = [] ∧ bj.2.there ∈ finTargets b.fin

/-- The graph `g` is `g0` with new blocks from `bo-gen` of `g0` up, each as `EmOK` has it, with targets below
its own label. -/
structure PExt (g0 g : Gen TM) : Prop where
  drop : g.drop = false
  bo : g0.bo ≤ g.bo
  lab : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo
  old : ∀ x, x < g0.bo → HoonMap.get g.blocks x = HoonMap.get g0.blocks x
  new : ∀ x b, g0.bo ≤ x → HoonMap.get g.blocks x = some b →
    b.par = [] ∧ (∀ t ∈ finTargets b.fin, t < x ∧ BK g t) ∧ bomLabel b.fin = none ∧
    (∀ n r z o', b.fin ≠ Termin.lti n r z o') ∧
    ∀ bj ∈ chaseJmps b.fin, bj.2.args = [] ∧ bj.2.there ∈ finTargets b.fin

theorem PExt.base {g : Gen TM} (hd : g.drop = false) (hl : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo) :
    PExt g g :=
  ⟨hd, Nat.le_refl _, hl, fun _ _ => rfl, fun x b hx hb => absurd (hl x b hb) (Nat.not_lt.mpr hx)⟩

theorem PExt.reup {g0 g g' : Gen TM} (h : PExt g0 g) (u : ReUp g g') : PExt g0 g' := by
  obtain ⟨hd, hbo, hl, ho, hn⟩ := h
  refine ⟨u.drop.trans hd, by rw [u.bo]; exact hbo, fun x b hb => ?_, fun x hx => ?_, fun x b hx hb => ?_⟩
  · rw [u.bo]; rw [u.blocks] at hb; exact hl x b hb
  · rw [u.blocks]; exact ho x hx
  · rw [u.blocks] at hb
    have := hn x b hx hb
    unfold BK
    rw [u.blocks]
    exact this

/-- What a block-emitting step of `+coerce-soft` leaves. -/
structure PStep (g0 g g' : Gen TM) : Prop where
  ext : PExt g0 g'
  sub : ∀ t, BK g t → BK g' t
  re : g.re ≤ g'.re

theorem PStep.refl {g0 g : Gen TM} (h : PExt g0 g) : PStep g0 g g := ⟨h, fun _ h => h, Nat.le_refl _⟩

theorem PStep.trans {g0 g g' g'' : Gen TM} (h : PStep g0 g g') (h' : PStep g0 g' g'') : PStep g0 g g'' :=
  ⟨h'.ext, fun t ht => h'.sub t (h.sub t ht), Nat.le_trans h.re h'.re⟩

theorem PStep.reup {g0 g g' : Gen TM} (h : PExt g0 g) (u : ReUp g g') : PStep g0 g g' :=
  ⟨h.reup u, fun t ht => by unfold BK; rw [u.blocks]; exact ht, u.re⟩

/-- `+emit` of a block as `EmOK` has it. -/
theorem emit_pstep {g0 g : Gen TM} (h : PExt g0 g) {b : Blob} (hb : EmOK g b) :
    Ret (emit b : CM TM Nat) g (fun o g' => o = g.bo ∧ PStep g0 g g' ∧ g'.bo = g.bo + 1 ∧ BK g' o) := by
  have hd : ¬ g.drop = true := by rw [h.drop]; exact Bool.false_ne_true
  have hget : ∀ k, HoonMap.get (HoonMap.put g.blocks g.bo b) k = if k = g.bo then some b else HoonMap.get g.blocks k :=
    fun k => HoonMap.get_put _ _ _ _
  have hsub : ∀ t, BK g t → (HoonMap.get (HoonMap.put g.blocks g.bo b) t).isSome = true := fun t ht => by
    rw [hget]; split
    · rfl
    · exact ht
  refine ⟨g.bo, { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b },
    by simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure], rfl, ⟨⟨h.drop, ?_, ?_, ?_, ?_⟩, hsub, ?_⟩,
    rfl, ?_⟩
  · exact Nat.le_succ_of_le h.bo
  · intro x b' hx
    show x < g.bo + 1
    have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b' := hx
    rw [hget] at hx'
    by_cases c : x = g.bo
    · omega
    · rw [ite_eq_right c] at hx'
      exact Nat.lt_succ_of_lt (h.lab x b' hx')
  · intro x hx
    show HoonMap.get (HoonMap.put g.blocks g.bo b) x = _
    rw [hget, ite_eq_right (by have := h.bo; omega)]
    exact h.old x hx
  · intro x b' hx hb'
    have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b' := hb'
    rw [hget] at hx'
    by_cases c : x = g.bo
    · rw [ite_eq_left c] at hx'
      cases hx'
      refine ⟨hb.par, fun t ht => ⟨?_, hsub t (hb.tgt t ht)⟩, hb.bom, hb.nolti, hb.args⟩
      obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp (hb.tgt t ht)
      rw [c]
      exact h.lab t bt hbt
    · rw [ite_eq_right c] at hx'
      obtain ⟨p1, p2, p3, p4, p5⟩ := h.new x b' hx hx'
      exact ⟨p1, fun t ht => ⟨(p2 t ht).1, hsub t (p2 t ht).2⟩, p3, p4, p5⟩
  · exact Nat.le_refl _
  · show (HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo).isSome = true
    rw [hget, ite_eq_left rfl]; rfl

/-- **`+conv` returns** on as many registers as the shape has, and moves `re-gen` only. -/
theorem conv_reup : ∀ (ret : Rets) (r : Nat) (v : List Nat) (g : Gen TM), v.length = ret.size →
    Ret (conv r ret v : CM TM (List Pole)) g (fun _ g' => ReUp g g')
  | Rets.one, r, v, g, hl => by
    cases v with
    | nil => simp [Rets.size] at hl
    | cons x xs => exact Ret.pure (ReUp.refl g)
  | Rets.pair p q, r, v, g, hl => by
    have hl' : v.length = p.size + q.size := hl
    rw [Comp.conv]
    refine Ret.bind (re_reup g) fun h g1 h1 => ?_
    refine Ret.bind (re_reup g1) fun t g2 h2 => ?_
    refine Ret.bind (conv_reup p h (v.take p.size) g2 (by rw [List.length_take]; omega)) fun op g3 u3 => ?_
    refine Ret.bind (conv_reup q t (v.drop p.size) g3 (by rw [List.length_drop]; omega)) fun oq g4 u4 => ?_
    exact Ret.pure (((h1.2.1.trans h2.2.1).trans u3).trans u4)

/-- **`+soft-back`**, the block of the fallback that returns the product of its call: as `emit_pstep`.  With a
product in parts it takes registers first (`+rets-regs`, `+conv`), which moves `re-gen` only, and its end is a
`%dox`. -/
theorem softBack_pstep {g0 g : Gen TM} (h : PExt g0 g) (mine : Rets) (kon : List Pole) (b : Bell)
    (rin : Option Ring) (rub : Nat) :
    Ret (softBack mine kon b rin rub : CM TM Nat) g
      (fun o g' => o = g.bo ∧ PStep g0 g g' ∧ g'.bo = g.bo + 1 ∧ BK g' o) := by
  cases mine with
  | one =>
    refine emit_pstep h ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro t ht; cases rin <;> simp [finTargets] at ht
    · cases rin <;> rfl
    · intro n r z o' e; cases rin <;> cases e
    · intro bj hbj; cases rin <;> simp [chaseJmps] at hbj
  | pair p q =>
    rw [softBack]
    refine Ret.bind (re_reup g) fun w g1 h1 => ?_
    have hR : Ret (retsRegs (Rets.pair p q) : CM TM (List Nat)) g1
        (fun v g2 => v.length = (Rets.pair p q).size ∧ ReUp g1 g2) :=
      ⟨_, _, regsN_eq _ g1, List.length_range', ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩⟩
    refine Ret.bind hR fun v g2 h2 => ?_
    refine Ret.bind (lest_ret h2.1 g2) fun _ g3 h3 => ?_
    rw [h3]
    refine Ret.bind (conv_reup (Rets.pair p q) w v g2 h2.1) fun ops g4 u4 => ?_
    have u : ReUp g g4 := (h1.2.1.trans h2.2).trans u4
    have s := PStep.reup h u
    refine (emit_pstep s.ext (b := ⟨[], _, Termin.dox v (Rets.pair p q)⟩) ⟨rfl, ?_, rfl, ?_, ?_⟩).mono
      fun o g' hp => ?_
    · intro t ht; simp [finTargets] at ht
    · intro n r z o' e; cases e
    · intro bj hbj; simp [chaseJmps] at hbj
    · exact ⟨by rw [hp.1, u.bo], s.trans hp.2.1, by rw [hp.2.2.1, u.bo], hp.2.2.2⟩

/-- **The loop of `+mono-try-call` returns** on a need with no `%lax` whose registers are below `K`, with `r` and
`re-gen` from `K` up; its blocks are as `PExt` has them, and the block it returns is the last one emitted when
the need is not `%none`. -/
theorem monoTryLoop_pes {g0 : Gen TM} {K fail : Nat} : ∀ (ned : Need) (r o : Nat) (g : Gen TM),
    PExt g0 g → BK g fail → BK g o → noLax ned = true → (∀ x ∈ flattenNeed ned, x < K) → K ≤ r → K ≤ g.re →
    Ret (monoTryLoop fail ned r o : CM TM Nat) g (fun o' g' => PStep g0 g g' ∧ BK g' o' ∧
      (ned ≠ Need.none → o' + 1 = g'.bo ∧ g0.bo ≤ o')) := by
  intro ned
  induction ned with
  | none =>
    intro r o g hP hf ho hn hr hK hre
    simp only [monoTryLoop]
    exact Ret.pure ⟨PStep.refl hP, ho, fun h => absurd rfl h⟩
  | lax gg rr h t _ _ => intro r o g hP hf ho hn; simp [noLax] at hn
  | this rn =>
    intro r o g hP hf ho hn hr hK hre
    have hne : ¬ r = rn := by
      have := hr rn (by simp [flattenNeed])
      omega
    simp only [monoTryLoop, ite_eq_right hne]
    refine Ret.mono (emit_pstep hP ⟨rfl, ?_, rfl, fun _ _ _ _ e => (by cases e), ?_⟩) fun o' g' hp => ?_
    · intro t ht; simp [finTargets, jmp0] at ht; subst ht; exact ho
    · intro bj hbj; simp [chaseJmps, jmp0] at hbj; subst hbj; simp [finTargets, jmp0]
    · obtain ⟨e, st, ebo, bk⟩ := hp
      exact ⟨st, bk, fun _ => ⟨by rw [e, ebo], by rw [e]; exact hP.bo⟩⟩
  | pair h t ihh iht =>
    intro r o g hP hf ho hn hr hK hre
    have hn' := noLax_pair hn
    simp only [monoTryLoop]
    refine Ret.bind (re_reup g) fun rt g1 hp1 => ?_
    have s1 := PStep.reup hP hp1.2.1
    refine Ret.bind (re_reup g1) fun rh g2 hp2 => ?_
    have s2 := s1.trans (PStep.reup s1.ext hp2.2.1)
    refine Ret.bind (iht rt o g2 s2.ext (s2.sub _ hf) (s2.sub _ ho) hn'.2
      (fun x hx => hr x (by simp [flattenNeed, hx])) (by rw [hp1.1]; exact hre)
      (Nat.le_trans hre s2.re)) fun ot g3 hp3 => ?_
    have s3 := s2.trans hp3.1
    refine Ret.bind (ihh rh ot g3 s3.ext (s3.sub _ hf) hp3.2.1 hn'.1
      (fun x hx => hr x (by simp [flattenNeed, hx])) (by rw [hp2.1]; exact Nat.le_trans hre s1.re)
      (Nat.le_trans hre s3.re)) fun oh g4 hp4 => ?_
    have s4 := s3.trans hp4.1
    refine Ret.bind (emit_pstep s4.ext (b := ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop (jmp0 oh)⟩)
      ⟨rfl, ?_, rfl, fun _ _ _ _ e => (by cases e), ?_⟩) fun os g5 hp5 => ?_
    · intro x hx; simp [finTargets, jmp0] at hx; subst hx; exact hp4.2.1
    · intro bj hbj; simp [chaseJmps, jmp0] at hbj; subst hbj; simp [finTargets, jmp0]
    have s5 := s4.trans hp5.2.1
    refine Ret.mono (emit_pstep s5.ext (b := ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩)
      ⟨rfl, ?_, rfl, fun _ _ _ _ e => (by cases e), ?_⟩) fun o' g6 hp6 => ?_
    · intro x hx; simp [finTargets, jmp0] at hx
      rcases hx with hx | hx
      · subst hx; exact hp5.2.2.2
      · subst hx; exact s5.sub _ hf
    · intro bj hbj; simp [chaseJmps, jmp0] at hbj
      rcases hbj with hbj | hbj <;> (subst hbj; simp [finTargets, jmp0])
    · obtain ⟨e, st, ebo, bk⟩ := hp6
      exact ⟨s5.trans st, bk, fun _ => ⟨by rw [e, ebo], by rw [e]; exact s5.ext.bo⟩⟩
  | both rn h t ihh iht =>
    intro r o g hP hf ho hn hr hK hre
    have hn' := noLax_both hn
    have hne : ¬ r = rn := by
      have := hr rn (by simp [flattenNeed])
      omega
    simp only [monoTryLoop]
    refine Ret.bind (re_reup g) fun rt g1 hp1 => ?_
    have s1 := PStep.reup hP hp1.2.1
    refine Ret.bind (re_reup g1) fun rh g2 hp2 => ?_
    have s2 := s1.trans (PStep.reup s1.ext hp2.2.1)
    refine Ret.bind (iht rt o g2 s2.ext (s2.sub _ hf) (s2.sub _ ho) hn'.2
      (fun x hx => hr x (by simp [flattenNeed, hx])) (by rw [hp1.1]; exact hre)
      (Nat.le_trans hre s2.re)) fun ot g3 hp3 => ?_
    have s3 := s2.trans hp3.1
    refine Ret.bind (ihh rh ot g3 s3.ext (s3.sub _ hf) hp3.2.1 hn'.1
      (fun x hx => hr x (by simp [flattenNeed, hx])) (by rw [hp2.1]; exact Nat.le_trans hre s1.re)
      (Nat.le_trans hre s3.re)) fun oh g4 hp4 => ?_
    have s4 := s3.trans hp4.1
    rw [ite_eq_right hne]
    refine Ret.bind (emit_pstep s4.ext
      (b := ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop (jmp0 oh)⟩)
      ⟨rfl, ?_, rfl, fun _ _ _ _ e => (by cases e), ?_⟩) fun os g5 hp5 => ?_
    · intro x hx; simp [finTargets, jmp0] at hx; subst hx; exact hp4.2.1
    · intro bj hbj; simp [chaseJmps, jmp0] at hbj; subst hbj; simp [finTargets, jmp0]
    have s5 := s4.trans hp5.2.1
    refine Ret.mono (emit_pstep s5.ext (b := ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩)
      ⟨rfl, ?_, rfl, fun _ _ _ _ e => (by cases e), ?_⟩) fun o' g6 hp6 => ?_
    · intro x hx; simp [finTargets, jmp0] at hx
      rcases hx with hx | hx
      · subst hx; exact hp5.2.2.2
      · subst hx; exact s5.sub _ hf
    · intro bj hbj; simp [chaseJmps, jmp0] at hbj
      rcases hbj with hbj | hbj <;> (subst hbj; simp [finTargets, jmp0])
    · obtain ⟨e, st, ebo, bk⟩ := hp6
      exact ⟨s5.trans st, bk, fun _ => ⟨by rw [e, ebo], by rw [e]; exact s5.ext.bo⟩⟩

/-- The fold of `+mono-try-call` over `req`. -/
theorem pesFold_ret {g0 : Gen TM} {K fail : Nat} {f : Nat → Nat × Need → CM TM Nat}
    (hf : ∀ nxt rm, f nxt rm = monoTryLoop fail rm.2 rm.1 nxt) :
    ∀ (req : List (Nat × Need)) (nxt : Nat) (g : Gen TM), PExt g0 g → BK g fail → BK g nxt → K ≤ g.re →
    (∀ rm ∈ req, ReqOK K rm) →
    Ret (req.foldlM f nxt) g (fun o' g' => PExt g0 g' ∧ BK g' o' ∧
      ((req ≠ [] ∨ (nxt + 1 = g.bo ∧ g0.bo ≤ nxt)) → o' + 1 = g'.bo ∧ g0.bo ≤ o')) := by
  intro req
  induction req with
  | nil =>
    intro nxt g hP hfl hn hK hok
    rw [List.foldlM_nil]
    exact Ret.pure ⟨hP, hn, fun h => h.elim (fun c => absurd rfl c) id⟩
  | cons rm rest ih =>
    intro nxt g hP hfl hn hK hok
    rw [List.foldlM_cons, hf]
    obtain ⟨k1, nl, cel, regs⟩ := hok rm List.mem_cons_self
    refine Ret.bind (monoTryLoop_pes rm.2 rm.1 nxt g hP hfl hn nl regs k1 hK) fun o1 g1 hp => ?_
    obtain ⟨st, bk, last⟩ := hp
    have hne : rm.2 ≠ Need.none := fun e => by rw [e] at cel; exact cel
    refine Ret.mono (ih o1 g1 st.ext (st.sub _ hfl) bk (Nat.le_trans hK st.re)
      (fun x hx => hok x (List.mem_cons_of_mem _ hx))) fun o' g' hp' => ?_
    exact ⟨hp'.1, hp'.2.1, fun _ => hp'.2.2 (Or.inr (last hne))⟩

/-! ## `StraightPre` of the extended graph -/

/-- A bound of the ranks below a label. -/
def ubRank (rank : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ubRank rank n + rank n + 1

theorem ubRank_lt (rank : Nat → Nat) : ∀ n k, k < n → rank k < ubRank rank n
  | 0, k, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, h => by
    rw [ubRank]
    by_cases c : k = n
    · rw [c]; omega
    · have := ubRank_lt rank n k (by omega)
      omega

theorem chase_there {fin : Termin} {bj : Bool × Jmp} (h : bj ∈ chaseJmps fin) :
    bj.2.there ∈ finTargets fin ∨ bomLabel fin = some bj.2.there := by
  cases fin with
  | bom o =>
    cases o with
    | none => simp [chaseJmps] at h
    | some x => simp [chaseJmps] at h; subst h; exact Or.inr rfl
  | hop t => simp [chaseJmps] at h; subst h; exact Or.inl (by simp [finTargets])
  | clq s z o => simp [chaseJmps] at h; rcases h with h | h <;> (subst h; exact Or.inl (by simp [finTargets]))
  | eqq l r z o => simp [chaseJmps] at h; rcases h with h | h <;> (subst h; exact Or.inl (by simp [finTargets]))
  | brn s z o => simp [chaseJmps] at h; rcases h with h | h <;> (subst h; exact Or.inl (by simp [finTargets]))
  | brz s z o => simp [chaseJmps] at h; rcases h with h | h <;> (subst h; exact Or.inl (by simp [finTargets]))
  | lti n s z o => simp [chaseJmps] at h; rcases h with h | h <;> (subst h; exact Or.inl (by simp [finTargets]))
  | jmp a v => simp [chaseJmps] at h
  | jmf a v n => simp [chaseJmps] at h
  | jsp a s => simp [chaseJmps] at h
  | jsf a s n => simp [chaseJmps] at h
  | don s => simp [chaseJmps] at h
  | dox v n => simp [chaseJmps] at h

/-- **`StraightPre` of a graph extended as `PExt` has it**, at the block emitted last. -/
theorem straightPre_ext {g0 g : Gen TM} {o first : Nat} (h : StraightPre g0 o)
    (hl : ∀ x b, HoonMap.get g0.blocks x = some b → x < g0.bo) (hP : PExt g0 g)
    (h1 : first + 1 = g.bo) (h2 : g0.bo ≤ first) (hb : BK g first) : StraightPre g first := by
  -- a chased jump of an old block goes to an old block
  have oldT : ∀ x b, x < g0.bo → HoonMap.get g.blocks x = some b → HoonMap.get g0.blocks x = some b :=
    fun x b hx hb => by rw [← hP.old x hx]; exact hb
  have blkLt : ∀ t, BK g0 t → t < g0.bo := fun t ht => by
    obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp ht
    exact hl t bt hbt
  have oldJ : ∀ x b, HoonMap.get g0.blocks x = some b → ∀ bj ∈ chaseJmps b.fin, bj.2.there < g0.bo :=
    fun x b hb bj hbj => by
      rcases chase_there hbj with c | c
      · exact blkLt _ (h.chase.tgt x b hb _ c)
      · exact blkLt _ (h.chase.bom x b _ hb c)
  obtain ⟨rank, hr⟩ := h.chase.acyc
  refine ⟨⟨fun x b hxb t ht => ?_, fun x b y hxb hy => ?_,
    ⟨fun k => if k < g0.bo then rank k else ubRank rank g0.bo + k, fun x b hxb t ht => ?_⟩⟩,
    fun k b hkb bj hbj b' hb' hby => ?_, fun k b hkb n r z o' => ?_, fun k b hkb bj hbj => ?_, ?_, hb⟩
  · by_cases c : x < g0.bo
    · have ht0 := h.chase.tgt x b (oldT x b c hxb) t ht
      show (HoonMap.get g.blocks t).isSome = true
      rw [hP.old t (blkLt t ht0)]; exact ht0
    · exact ((hP.new x b (Nat.le_of_not_lt c) hxb).2.1 t ht).2
  · by_cases c : x < g0.bo
    · have hy0 := h.chase.bom x b y (oldT x b c hxb) hy
      rw [hP.old y (blkLt y hy0)]; exact hy0
    · have := (hP.new x b (Nat.le_of_not_lt c) hxb).2.2.1
      rw [this] at hy; cases hy
  · show (if t < g0.bo then rank t else ubRank rank g0.bo + t) < (if x < g0.bo then rank x else ubRank rank g0.bo + x)
    by_cases c : x < g0.bo
    · have ht0 := blkLt t (h.chase.tgt x b (oldT x b c hxb) t ht)
      rw [ite_eq_left c, ite_eq_left ht0]
      exact hr x b (oldT x b c hxb) t ht
    · have htx := ((hP.new x b (Nat.le_of_not_lt c) hxb).2.1 t ht).1
      rw [ite_eq_right c]
      by_cases c' : t < g0.bo
      · rw [ite_eq_left c']
        have := ubRank_lt rank g0.bo t c'
        omega
      · rw [ite_eq_right c']; omega
  · by_cases c : k < g0.bo
    · have hb0 := oldT k b c hkb
      have hth := oldJ k b hb0 bj hbj
      exact h.arity k b hb0 bj hbj b' (oldT _ b' hth hb') hby
    · exact ((hP.new k b (Nat.le_of_not_lt c) hkb).2.2.2.2 bj hbj).1
  · by_cases c : k < g0.bo
    · exact h.nolti k b (oldT k b c hkb) n r z o'
    · exact (hP.new k b (Nat.le_of_not_lt c) hkb).2.2.2.1 n r z o'
  · by_cases c : k < g0.bo
    · have := oldJ k b (oldT k b c hkb) bj hbj
      omega
    · obtain ⟨_, p2, _, _, p5⟩ := hP.new k b (Nat.le_of_not_lt c) hkb
      have := (p2 _ (p5 bj hbj).2).1
      have := hP.lab k b hkb
      omega
  · have ho := blkLt o h.blk
    rw [hP.old 0 (by omega)]
    exact h.zero

theorem StraightPre.of_blocks {g g' : Gen TM} {o : Nat} (h : StraightPre g o) (e : g'.blocks = g.blocks) :
    StraightPre g' o := by
  obtain ⟨⟨t, bm, ac⟩, ar, nl, en, z, bk⟩ := h
  rw [← e] at t bm ac ar nl en z bk
  exact ⟨⟨t, bm, ac⟩, ar, nl, en, z, bk⟩

/-! ## `+coerce-soft` and the end of `finish` -/

/-- The block of the conses of `+coerce-soft` (`body`): with no cons, or dropping, the block `o` itself; else a
new block with the conses that hops to `o`, which is the entry of the graph then. -/
theorem pesBody_ret {g1 : Gen TM} {o : Nat} (sp1 : StraightPre g1 o)
    (hl1 : ∀ x b, HoonMap.get g1.blocks x = some b → x < g1.bo) (kon : List Pole) :
    Ret (if kon = [] ∨ g1.drop = true then pure o else emit ⟨[], kon, Termin.hop (jmp0 o)⟩ : CM TM Nat) g1
      (fun body g2 => g1.re ≤ g2.re ∧ StraightPre g2 body ∧ (g1.drop = false → PExt g1 g2 ∧ BK g2 body)) := by
  by_cases ck : kon = [] ∨ g1.drop = true
  · rw [ite_eq_left ck]
    exact Ret.pure ⟨Nat.le_refl _, sp1, fun hd => ⟨PExt.base hd hl1, sp1.blk⟩⟩
  · rw [ite_eq_right ck]
    have hd : g1.drop = false := by
      cases hdd : g1.drop with
      | false => rfl
      | true => exact absurd (Or.inr hdd) ck
    have hP := PExt.base hd hl1
    refine Ret.mono (emit_pstep hP (b := ⟨[], kon, Termin.hop (jmp0 o)⟩)
      ⟨rfl, ?_, rfl, fun _ _ _ _ e => (by cases e), ?_⟩) fun body g2 hp => ?_
    · intro t ht; simp [finTargets, jmp0] at ht; subst ht; exact sp1.blk
    · intro bj hbj; simp [chaseJmps, jmp0] at hbj; subst hbj; simp [finTargets, jmp0]
    · obtain ⟨e, st, ebo, bk⟩ := hp
      exact ⟨st.re, straightPre_ext sp1 hl1 st.ext (by rw [e, ebo]) (by rw [e]; exact Nat.le_refl _) bk,
        fun _ => ⟨st.ext, bk⟩⟩

/-- **`+coerce-soft` returns**, and its product has `StraightPre` at the first block and an entry need with no
`%lax`. -/
theorem coerceSoftM_pes {g : Gen TM} {o : Nat} (h : StraightPre g o)
    (hl : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo) {np : NeedOrd} {ned : Need} (hW : PesW np ned)
    (hn : noLax ned = true) (hr : ∀ x ∈ flattenNeed ned, x < g.re) (b : Bell) (hb : b.less ≠ Sock.void)
    (rin : Option Ring) :
    Ret (coerceSoftM mine b rin np ned o : CM TM (Need × Nat)) g
      (fun out g' => StraightPre g' out.2 ∧ noLax out.1 = true) := by
  unfold coerceSoftM
  refine Ret.bind (coerceSoftW_ret g.re np ned [] [] g hW hn hr (Nat.le_refl _)) fun out g1 hp => ?_
  obtain ⟨nd, req, kon⟩ := out
  obtain ⟨u1, nl, -, req1, e1, ok⟩ := hp
  have sp1 : StraightPre g1 o := h.of_blocks u1.blocks
  have hl1 : ∀ x b, HoonMap.get g1.blocks x = some b → x < g1.bo := fun x b' hx => by
    rw [u1.bo]; rw [u1.blocks] at hx; exact hl x b' hx
  refine Ret.bind (m := (get : CM TM (Gen TM))) (P := fun a s' => a = g1 ∧ s' = g1) ⟨g1, g1, rfl, rfl, rfl⟩
    fun a s' hp => ?_
  obtain ⟨ha, hs⟩ := hp
  rw [ha, hs]
  refine Ret.bind (pesBody_ret sp1 hl1 kon) fun body g2 hb2 => ?_
  obtain ⟨hre2, sp2, hx2⟩ := hb2
  by_cases c : req = [] ∨ g1.drop = true
  · show Ret (if req = [] ∨ g1.drop = true then pure (nd, body) else _) g2 _
    rw [ite_eq_left c]
    exact Ret.pure ⟨sp2, nl⟩
  · show Ret (if req = [] ∨ g1.drop = true then pure (nd, body) else _) g2 _
    rw [ite_eq_right c]
    have hd : g1.drop = false := by
      cases hdd : g1.drop with
      | false => rfl
      | true => exact absurd (Or.inr hdd) c
    obtain ⟨hP, bk2⟩ := hx2 hd
    have e1' : req = req1 := by
      have : req = req1 ++ [] := e1
      rw [this, List.append_nil]
    refine Ret.bind (softConsM_ret nd 1 b.less g2 nl hb) fun kr g3 u3 => ?_
    obtain ⟨wal, kon', rub⟩ := kr
    have s3 := PStep.reup hP u3
    refine Ret.bind (softBack_pstep s3.ext mine kon' b rin rub) fun fail g4 hp4 => ?_
    have s4 := s3.trans hp4.2.1
    have ob : BK g4 body := s4.sub _ bk2
    refine Ret.bind (pesFold_ret (g0 := g1) (K := g.re) (fail := fail)
      (f := fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r fail)
      (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req body g4 s4.ext hp4.2.2.2 ob
      (Nat.le_trans u1.re (Nat.le_trans hre2 s4.re)) (by rw [e1']; exact ok)) fun first g5 hp5 => ?_
    refine Ret.pure ⟨?_, nl⟩
    obtain ⟨p1, p2⟩ := hp5.2.2 (Or.inl fun e => c (Or.inl e))
    exact straightPre_ext sp1 hl1 hp5.1 p1 p2 hp5.2.1

/-- **The end of `finish` at a pessimized shape returns.** -/
theorem finPes_some_ret {Pr : RW.Par} (hm : mine = Pr.s) {g : Gen TM} {o : Nat} (h : StraightPre g o)
    (hbk : RW.BlocksOK Pr g.blocks)
    (hl : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo) {np : NeedOrd} {ned : Need} (hW : PesW np ned)
    (hn : noLax ned = true) (hr : ∀ x ∈ flattenNeed ned, x < g.re) (ring : Bell → Option Ring) (b : Bell)
    (hb : b.less ≠ Sock.void) : (finPes ring mine (some (b, np)) ned o g).isSome = true := by
  obtain ⟨out, g', e, sp, nl⟩ := coerceSoftM_pes h hl hW hn hr b hb (ring b)
  have hd : DoxLest g'.blocks := doxLest_of ((RW.ok_coerceSoftM hm).keep g _ g' e hbk).1
  obtain ⟨nd, first⟩ := out
  unfold finPes
  simp only [e, Option.bind_some]
  exact toStraightF_ret sp hd nl

end Formalization.SkaModel.Total
