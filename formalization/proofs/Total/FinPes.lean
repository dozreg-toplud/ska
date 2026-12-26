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

/-! ## The walk of `+coerce-soft` as a relation -/

/-- **(PES-W)**: the walk of `+coerce-soft` at the pessimized shape and the code's need meets none of its crash
sites. -/
def PesW : NeedOrd → Need → Prop
  | NeedOrd.none, ned => ned = Need.none
  | NeedOrd.lax _ _, _ => False
  | NeedOrd.this, _ => True
  | NeedOrd.pair p q, ned => ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) ∧
      (match ned with
       | Need.none => PesW p Need.none ∧ PesW q Need.none
       | Need.pair h t => PesW p h ∧ PesW q t
       | _ => False)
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

/-- What the walk leaves. -/
def WPost (K : Nat) (np : NeedOrd) (req : List (Nat × Need)) (g : Gen TM) (out : Need × List (Nat × Need))
    (g' : Gen TM) : Prop :=
  ReUp g g' ∧ noLax out.1 = true ∧ (out.1 = Need.none → np = NeedOrd.none) ∧
    ∃ req1, out.2 = req1 ++ req ∧ ∀ rm ∈ req1, ReqOK K rm

/-- The two halves of a cell of the walk. -/
theorem pesGo_ret {K : Nat} {p q np : NeedOrd} {req : List (Nat × Need)} {g : Gen TM} (mk : Need → Need → Need)
    (hmk : ∀ a b, noLax a = true → noLax b = true → noLax (mk a b) = true) (hmk' : ∀ a b, mk a b ≠ Need.none)
    {m1 : CM TM (Need × List (Nat × Need))} {m2 : List (Nat × Need) → CM TM (Need × List (Nat × Need))}
    (h1 : Ret m1 g (WPost K p req g))
    (h2 : ∀ r1 g1, ReUp g g1 → Ret (m2 r1) g1 (WPost K q r1 g1)) (hpq : ¬ (p = NeedOrd.none ∧ q = NeedOrd.none)) :
    Ret (do
      let (hed, req1) ← m1
      let (tel, req2) ← m2 req1
      if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, req2) :
        CM TM (Need × List (Nat × Need))) g (WPost K np req g) := by
  refine Ret.bind h1 fun out g1 hp => ?_
  obtain ⟨hed, r1⟩ := out
  obtain ⟨u1, nl1, nn1, q1, e1, ok1⟩ := hp
  refine Ret.bind (h2 r1 g1 u1) fun out2 g2 hp2 => ?_
  obtain ⟨tel, r2⟩ := out2
  obtain ⟨u2, nl2, nn2, q2, e2, ok2⟩ := hp2
  by_cases c : hed = Need.none ∧ tel = Need.none
  · exact absurd ⟨nn1 c.1, nn2 c.2⟩ hpq
  · show Ret (if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, r2)) g2 _
    rw [ite_eq_right c]
    refine Ret.pure ⟨u1.trans u2, hmk _ _ nl1 nl2, fun e => absurd e (hmk' _ _), q2 ++ q1, ?_, ?_⟩
    · have e1' : r1 = q1 ++ req := e1
      have e2' : r2 = q2 ++ r1 := e2
      show r2 = q2 ++ q1 ++ req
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
need has no `%lax`, and every entry of `req` is a fresh register with a part of the need that is a cell. -/
theorem coerceSoftW_ret (K : Nat) : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen TM),
    PesW np ned → noLax ned = true → (∀ x ∈ flattenNeed ned, x < K) → K ≤ g.re →
    Ret (coerceSoftW np ned req : CM TM (Need × List (Nat × Need))) g (WPost K np req g) := by
  intro np
  induction np with
  | none =>
    intro ned req g hW hn hr hK
    simp only [PesW] at hW
    subst hW
    simp only [coerceSoftW, ite_true]
    exact Ret.pure ⟨ReUp.refl g, rfl, fun _ => rfl, [], rfl, fun _ h => by cases h⟩
  | lax a b _ _ =>
    intro ned req g hW
    simp only [PesW] at hW
  | this =>
    intro ned req g hW hn hr hK
    cases ned with
    | this r =>
      simp only [coerceSoftW]
      exact Ret.pure ⟨ReUp.refl g, rfl, fun e => (by cases e), [], rfl, fun _ h => by cases h⟩
    | none =>
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      exact Ret.pure ⟨hp.2.1, rfl, fun e => (by cases e), [], rfl, fun _ h => by cases h⟩
    | lax gg r h t => simp [noLax] at hn
    | pair h t =>
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      refine Ret.pure ⟨hp.2.1, rfl, fun e => (by cases e), [(r, Need.pair h t)], rfl, fun rm hrm => ?_⟩
      rw [List.mem_singleton] at hrm
      subst hrm
      exact ⟨by rw [hp.1]; exact hK, hn, trivial, hr⟩
    | both r0 h t =>
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      refine Ret.pure ⟨hp.2.1, rfl, fun e => (by cases e), [(r, Need.both r0 h t)], rfl, fun rm hrm => ?_⟩
      rw [List.mem_singleton] at hrm
      subst hrm
      exact ⟨by rw [hp.1]; exact hK, hn, trivial, hr⟩
  | pair p q ihp ihq =>
    intro ned req g hW hn hr hK
    have nlp : ∀ a b, noLax a = true → noLax b = true → noLax (Need.pair a b) = true := fun a b ha hb => by
      simp [noLax, ha, hb]
    cases ned with
    | none =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      exact pesGo_ret Need.pair nlp (fun a b e => by cases e)
        (ihp Need.none req g hW.2.1 rfl hr hK)
        (fun r1 g1 u => ihq Need.none r1 g1 hW.2.2 rfl hr (Nat.le_trans hK u.re)) hW.1
    | pair h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_pair hn
      exact pesGo_ret Need.pair nlp (fun a b e => by cases e)
        (ihp h req g hW.2.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) hK)
        (fun r1 g1 u => ihq t r1 g1 hW.2.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK u.re)) hW.1
    | this r => simp only [PesW] at hW; exact hW.2.elim
    | both r h t => simp only [PesW] at hW; exact hW.2.elim
    | lax gg r h t => simp only [PesW] at hW; exact hW.2.elim
  | both p q ihp ihq =>
    intro ned req g hW hn hr hK
    have nlb : ∀ r a b, noLax a = true → noLax b = true → noLax (Need.both r a b) = true := fun r a b ha hb => by
      simp [noLax, ha, hb]
    cases ned with
    | none =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      have key := pesGo_ret (np := NeedOrd.both p q) (Need.both r) (nlb r) (fun a b e => by cases e)
        (ihp Need.none req g' hW.2.1 rfl hr (Nat.le_trans hK hp.2.1.re))
        (fun r1 g1 u => ihq Need.none r1 g1 hW.2.2 rfl hr (Nat.le_trans hK (Nat.le_trans hp.2.1.re u.re))) hW.1
      exact Ret.mono key fun out g2 ⟨u, rest⟩ => ⟨hp.2.1.trans u, rest⟩
    | this r =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      exact pesGo_ret (Need.both r) (nlb r) (fun a b e => by cases e)
        (ihp Need.none req g hW.2.1 rfl (fun x hx => by cases hx) hK)
        (fun r1 g1 u => ihq Need.none r1 g1 hW.2.2 rfl (fun x hx => by cases hx)
          (Nat.le_trans hK u.re)) hW.1
    | pair h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_pair hn
      refine Ret.bind (re_reup g) fun r g' hp => ?_
      have key := pesGo_ret (np := NeedOrd.both p q) (Need.both r) (nlb r) (fun a b e => by cases e)
        (ihp h req g' hW.2.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) (Nat.le_trans hK hp.2.1.re))
        (fun r1 g1 u => ihq t r1 g1 hW.2.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK (Nat.le_trans hp.2.1.re u.re))) hW.1
      exact Ret.mono key fun out g2 ⟨u, rest⟩ => ⟨hp.2.1.trans u, rest⟩
    | both r h t =>
      simp only [PesW] at hW
      simp only [coerceSoftW]
      have hn' := noLax_both hn
      exact pesGo_ret (Need.both r) (nlb r) (fun a b e => by cases e)
        (ihp h req g hW.2.1 hn'.1 (fun x hx => hr x (by simp [flattenNeed, hx])) hK)
        (fun r1 g1 u => ihq t r1 g1 hW.2.2 hn'.2 (fun x hx => hr x (by simp [flattenNeed, hx]))
          (Nat.le_trans hK u.re)) hW.1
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

/-- **`+coerce-soft` returns**, and its product has `StraightPre` at the first block and an entry need with no
`%lax`. -/
theorem coerceSoftM_pes {g : Gen TM} {o : Nat} (h : StraightPre g o)
    (hl : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo) {np : NeedOrd} {ned : Need} (hW : PesW np ned)
    (hn : noLax ned = true) (hr : ∀ x ∈ flattenNeed ned, x < g.re) (b : Bell) (hb : b.less ≠ Sock.void)
    (rin : Option Ring) :
    Ret (coerceSoftM b rin np ned o : CM TM (Need × Nat)) g
      (fun out g' => StraightPre g' out.2 ∧ noLax out.1 = true) := by
  unfold coerceSoftM
  refine Ret.bind (coerceSoftW_ret g.re np ned [] g hW hn hr (Nat.le_refl _)) fun out g1 hp => ?_
  obtain ⟨nd, req⟩ := out
  obtain ⟨u1, nl, -, req1, e1, ok⟩ := hp
  have sp1 : StraightPre g1 o := h.of_blocks u1.blocks
  refine Ret.bind (m := (get : CM TM (Gen TM))) (P := fun a s' => a = g1 ∧ s' = g1) ⟨g1, g1, rfl, rfl, rfl⟩
    fun a s' hp => ?_
  obtain ⟨ha, hs⟩ := hp
  rw [ha, hs]
  by_cases c : req = [] ∨ g1.drop = true
  · show Ret (if req = [] ∨ g1.drop = true then pure (nd, o) else _) g1 _
    rw [ite_eq_left c]
    exact Ret.pure ⟨sp1, nl⟩
  · show Ret (if req = [] ∨ g1.drop = true then pure (nd, o) else _) g1 _
    rw [ite_eq_right c]
    have hd : g1.drop = false := by
      cases hdd : g1.drop with
      | false => rfl
      | true => exact absurd (Or.inr hdd) c
    have hl1 : ∀ x b, HoonMap.get g1.blocks x = some b → x < g1.bo := fun x b' hx => by
      rw [u1.bo]; rw [u1.blocks] at hx; exact hl x b' hx
    have hP : PExt g1 g1 := PExt.base hd hl1
    have e1' : req = req1 := by
      have : req = req1 ++ [] := e1
      rw [this, List.append_nil]
    refine Ret.bind (softConsM_ret nd 1 b.less g1 nl hb) fun kr g2 u2 => ?_
    obtain ⟨wal, kon, rub⟩ := kr
    have s2 := PStep.reup hP u2
    refine Ret.bind (emit_pstep s2.ext (b := ⟨[], kon, jumpOpR b rin (some rub) []⟩)
      ⟨rfl, ?_, ?_, ?_, ?_⟩) fun fail g3 hp3 => ?_
    · intro t ht; cases rin <;> simp [jumpOpR, finTargets] at ht
    · cases rin <;> rfl
    · intro n r z o' e; cases rin <;> cases e
    · intro bj hbj; cases rin <;> simp [jumpOpR, chaseJmps] at hbj
    have s3 := s2.trans hp3.2.1
    have ob : BK g3 o := s3.sub _ sp1.blk
    refine Ret.bind (pesFold_ret (g0 := g1) (K := g.re) (fail := fail)
      (f := fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r fail)
      (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req o g3 s3.ext hp3.2.2.2 ob
      (Nat.le_trans u1.re s3.re) (by rw [e1']; exact ok)) fun first g4 hp4 => ?_
    refine Ret.pure ⟨?_, nl⟩
    obtain ⟨p1, p2⟩ := hp4.2.2 (Or.inl fun e => c (Or.inl e))
    exact straightPre_ext sp1 hl1 hp4.1 p1 p2 hp4.2.1

/-- **The end of `finish` at a pessimized shape returns.** -/
theorem finPes_some_ret {g : Gen TM} {o : Nat} (h : StraightPre g o)
    (hl : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo) {np : NeedOrd} {ned : Need} (hW : PesW np ned)
    (hn : noLax ned = true) (hr : ∀ x ∈ flattenNeed ned, x < g.re) (ring : Bell → Option Ring) (b : Bell)
    (hb : b.less ≠ Sock.void) : (finPes ring (some (b, np)) ned o g).isSome = true := by
  obtain ⟨out, g', e, sp, nl⟩ := coerceSoftM_pes h hl hW hn hr b hb (ring b)
  obtain ⟨nd, first⟩ := out
  unfold finPes
  simp only [e, Option.bind_some]
  exact toStraightF_ret sp nl

end Formalization.SkaModel.Total
