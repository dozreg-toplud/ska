import lemmas.Fin.FinTries
import lemmas.RunS.RunSoftRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The normal form of a need through `+coerce-sure` (track FIN, run twenty-two, 2026-12-23)

`RetPre.norm` (`lemmas/RunS/RunSoftRet.lean`) asks `NormT` of the need of every recorded request: no `%pair` and
no `%both` of two `%none`s.  The walk of `+coerce-lazy` records, at a soft label, parts of the TARGET of
`sure-loop`, and the target is the sure need of the entry after `+lax-open` and `+sure-require-look`.  Here: the
two passes keep `NormT`.

* `normT_consNeed`: `+cons-need` of two normal needs is normal.
* `laxOpenPath_norm`, `laxOpen_norm`: `+lax-open` keeps `NormT` (it rebuilds with `+cons-need` or leaves the
  target).
* `lookPath_norm`: the loop of `+sure-require-look` at one axis, on a need with no `%lax`, keeps `NormT`, and
  the need it returns is not `%none` (so the `%both` it wraps on the way has a half that is not `%none`).
* `lookFold_norm`, `sureRequireLook_norm`: the fold.

Then the walk of the MODEL (`sureLoopS`, `coerceLazyS`, `coerceLazyLS`): at a soft label every request that
`sure-loop` records has the target, a part of it, or `fromPath` of a part that is not `%none`, as its need
(`loop_norm`); so the walk keeps "every recorded request has a normal need" (`ReqNorm`) when the sure needs of
the entries at soft labels are normal and hold no `%lax` (`walk_norm`).  It reads neither the checked walk nor
its invariant `RI` (`lemmas/Fin/FinTries.lean`), only `coerceLazyS_parts`.  STATIC: no run of code is read.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- `+cons-need` of two normal needs is normal. -/
theorem normT_consNeed {a b : Need} (ha : NormT a) (hb : NormT b) : NormT (consNeed a b) := by
  unfold consNeed
  split
  · trivial
  · rename_i hne
    exact ⟨hne, ha, hb⟩

/-- `+cons-need` with a first half that is not `%none` is the cell. -/
theorem consNeed_left {a b : Need} (ha : a ≠ Need.none) : consNeed a b = Need.pair a b := by
  unfold consNeed
  rw [if_neg (fun h => ha h.1)]

/-- `+cons-need` with a second half that is not `%none` is the cell. -/
theorem consNeed_right {a b : Need} (hb : b ≠ Need.none) : consNeed a b = Need.pair a b := by
  unfold consNeed
  rw [if_neg (fun h => hb h.2)]

/-- The halves of a normal need, as the loop of `+sure-require-look` takes it apart, are normal. -/
theorem normT_split3 (n : Need) (h : NormT n) : NormT (split3 n).2.1 ∧ NormT (split3 n).2.2 := by
  cases n with
  | none => exact ⟨trivial, trivial⟩
  | this r => exact ⟨trivial, trivial⟩
  | pair p q => exact ⟨h.2.1, h.2.2⟩
  | both r p q => exact ⟨h.2.1, h.2.2⟩
  | lax g r p q => exact ⟨trivial, trivial⟩

/-- The wrap at the end of the loop of `+sure-require-look`, on a cell with a half that is not `%none`. -/
theorem normT_wrapN_pair (o : Option Nat) {a b : Need} (hne : ¬(a = Need.none ∧ b = Need.none)) (ha : NormT a)
    (hb : NormT b) : NormT (wrapN o (Need.pair a b)) ∧ wrapN o (Need.pair a b) ≠ Need.none := by
  cases o with
  | none => exact ⟨⟨hne, ha, hb⟩, fun h => nomatch h⟩
  | some r => exact ⟨⟨hne, ha, hb⟩, fun h => nomatch h⟩

/-- One look of `+lax-open` keeps the normal form of the target. -/
theorem laxOpenPath_norm (ned tgt : Need) (axe : Nat) (lop : List Pole) (hn : NormT tgt) :
    NormT (laxOpenPath ned tgt axe lop).1 := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact hn
  | case2 p q g r h t axe lop _ _ kl ih => exact normT_consNeed (ih hn.1) hn.2
  | case3 p q g r h t axe lop _ _ kl ih => exact normT_consNeed hn.1 (ih hn.2)
  | case4 => exact hn
  | case5 p q tp tq axe lop _ _ kl ih => exact normT_consNeed (ih hn.2.1) hn.2.2
  | case6 p q tp tq axe lop _ _ kl ih => exact normT_consNeed hn.2.1 (ih hn.2.2)
  | case7 => exact hn

theorem laxOpenFold_norm (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole), NormT acc.1 →
    NormT (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1
  | [], _, h => h
  | a :: l, acc, h => by
    rw [List.foldl_cons]
    exact laxOpenFold_norm ned l _ (laxOpenPath_norm ned acc.1 a acc.2 h)

/-- **`+lax-open` keeps the normal form of the need of the entry.** -/
theorem laxOpen_norm (ned tgt : Need) (lok : List Nat) (hn : NormT tgt) : NormT (laxOpen ned tgt lok).1 :=
  laxOpenFold_norm ned lok (tgt, []) hn

/-- The loop of `+sure-require-look` at one axis, on a normal need with no `%lax`: the need returned is normal;
it is `%none` only where the need was (never below the axis 1: the leaf gets a register). -/
theorem lookPath_norm : ∀ (axe : Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → noLax n = true → NormT n →
    NormT n' ∧ n' ≠ Need.none
  | axe, n, lop, g, g', n', lop', h, hn, hnt => by
    by_cases h1 : axe ≤ 1
    · rw [lookPath.eq_def] at h
      simp only [h1, dite_true] at h
      cases n with
      | none =>
        obtain ⟨r, g1, e1, h⟩ := bindC_some h
        have h' : some ((Need.this r, lop), g1) = some ((n', lop'), g') := h
        cases h'
        exact ⟨trivial, fun h => nomatch h⟩
      | this r =>
        have h' : some ((Need.this r, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨trivial, fun h => nomatch h⟩
      | pair p q =>
        have h' : some ((Need.pair p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨hnt, fun h => nomatch h⟩
      | both r p q =>
        have h' : some ((Need.both r p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨hnt, fun h => nomatch h⟩
      | lax gg r p q => simp [noLax] at hn
    · rw [lookPath_step n (noLax_isLax n hn) axe h1 lop] at h
      obtain ⟨hs1, hs2⟩ := nolax_split3 n hn
      obtain ⟨ht1, ht2⟩ := normT_split3 n hnt
      by_cases hc : cap axe = 2
      · rw [if_pos hc] at h
        obtain ⟨xl, g1, e1, h⟩ := bindC_some h
        obtain ⟨x, lop1⟩ := xl
        have h' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
        cases h'
        obtain ⟨hx, hx0⟩ := lookPath_norm (mas axe) _ lop g g' x _ e1 hs1 ht1
        rw [consNeed_left hx0]
        exact normT_wrapN_pair _ (fun h => hx0 h.1) hx ht2
      · rw [if_neg hc] at h
        obtain ⟨xl, g1, e1, h⟩ := bindC_some h
        obtain ⟨x, lop1⟩ := xl
        have h' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
        cases h'
        obtain ⟨hx, hx0⟩ := lookPath_norm (mas axe) _ lop g g' x _ e1 hs2 ht2
        rw [consNeed_right hx0]
        exact normT_wrapN_pair _ (fun h => hx0 h.2) ht1 hx
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem lookFold_norm : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') → noLax n = true → NormT n → NormT n'
  | [], n, lop, g, g', n', lop', h, hn, hnt => by
    have h' : some ((n, lop), g) = some ((n', lop'), g') := h
    cases h'
    exact hnt
  | a :: l, n, lop, g, g', n', lop', h, hn, hnt => by
    simp only [lookFold] at h
    obtain ⟨⟨m, lop1⟩, g1, e1, h2⟩ := bindC_some h
    unfold lookStep at e1
    by_cases ha : a = 1
    · rw [if_pos ha] at e1
      have e1' : some ((n, lop), g) = some ((m, lop1), g1) := e1
      cases e1'
      exact lookFold_norm l _ _ _ g' n' lop' h2 hn hnt
    · rw [if_neg ha] at e1
      by_cases h0 : a = 0
      · rw [if_pos h0] at e1; cases e1
      · rw [if_neg h0] at e1
        obtain ⟨hm, -⟩ := lookPath_nolax a n lop g g1 m _ e1 hn
        exact lookFold_norm l _ _ _ g' n' lop' h2 hm (lookPath_norm a n lop g g1 m _ e1 hn hnt).1

/-- **`+sure-require-look` keeps the normal form** of a need with no `%lax`. -/
theorem sureRequireLook_norm {sur : Sure LS} {g g' : Gen TM} {n' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((n', lop), g')) (hn : noLax sur.ned = true) (hnt : NormT sur.ned) :
    NormT n' := by
  rw [sureRequireLook_eq] at h
  exact lookFold_norm _ _ _ g g' n' lop h hn hnt

/-! ## The walk of the model records normal needs -/

/-- `+from-sure` of a normal need that is not `%none` is normal, and not `%none`. -/
theorem fromPath_norm (t : Need) (ht : NormT t) (h0 : t ≠ Need.none) :
    ∀ a, NormT (fromPath t a) ∧ fromPath t a ≠ Need.none
  | a => by
    rw [fromPath]
    by_cases h1 : a ≤ 1
    · rw [dif_pos h1]; exact ⟨ht, h0⟩
    · rw [dif_neg h1]
      have ih := fromPath_norm t ht h0 (mas a)
      by_cases hc : cap a = 2
      · rw [if_pos hc]; exact ⟨⟨fun h => ih.2 h.1, ih.1, trivial⟩, fun h => nomatch h⟩
      · rw [if_neg hc]; exact ⟨⟨fun h => ih.2 h.2, trivial, ih.1⟩, fun h => nomatch h⟩
termination_by a => a
decreasing_by exact mas_lt a (by omega)

/-- **(REQ-NORM)** of a state: every recorded request of every open call has a normal need. -/
def ReqNorm (s : GenSf TM) : Prop := ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, NormT q.2.1

/-- What a step of the walk keeps here: (REQ-NORM), and the soft labels. -/
def NStp (s s' : GenSf TM) : Prop := (ReqNorm s → ReqNorm s') ∧ s'.sofp = s.sofp

theorem NStp.refl (s : GenSf TM) : NStp s s := ⟨fun h => h, rfl⟩

theorem NStp.trans {s s1 s2 : GenSf TM} (h1 : NStp s s1) (h2 : NStp s1 s2) : NStp s s2 :=
  ⟨fun h => h2.1 (h1.1 h), h2.2.trans h1.2⟩

/-- A step of `gen` alone. -/
theorem nstp_lift {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : liftS m s = some (a, s')) :
    NStp s s' :=
  ⟨fun hR o c hc => hR o c (by rw [← (liftS_soft h).1]; exact hc), liftS_sofp h⟩

/-- `+soft-ask` of a normal need. -/
theorem nstp_ask {l src x : Nat} {nd : Need} {s s' : GenSf TM} (h : softAsk l src nd x s = some ((), s'))
    (hnt : NormT nd) : NStp s s' := by
  cases hd : s.g.drop with
  | true =>
    unfold softAsk at h
    rw [if_pos hd] at h
    cases h
    exact NStp.refl s
  | false =>
    obtain ⟨p, node, pre, c, hp, hrel, hc, e'⟩ := softAsk_some h hd
    have e2 : s' = asked s p.o c (src, nd, node, pre) := e'
    subst e2
    refine ⟨fun hR o2 e2 h2 q hq => ?_, rfl⟩
    rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨hne, h2'⟩
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact hnt
      · exact hR p.o c hc q hq'
    · exact hR o2 e2 h2' q hq

/-- `sure-loop` at a `%none` part of the input need, at a soft label. -/
theorem nstp_none {o : Nat} {p : SoftPart} {up : Option (Nat × Nat × Nat)} {tgt : Need} {s s' : GenSf TM}
    (h : sureNoneS o (some p) up tgt s = some ((), s')) (hnt : NormT tgt) : NStp s s' := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [if_pos ht] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  · rw [if_neg ht] at h
    cases up with
    | none => exact (crashS_ne h).elim
    | some u =>
      obtain ⟨r, a, pos⟩ := u
      exact nstp_ask h (fromPath_norm tgt hnt ht a).1

/-- **`sure-loop` at a soft label records normal needs**, the target being normal: each ask is of the target
itself (`%this`, the two whole asks), or of `fromPath` of a target that is not `%none` (`.up`). -/
theorem loop_norm (o blk : Nat) (p : SoftPart) : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat)
    (tgt : Need) (s s' : GenSf TM), sureLoopS o blk (some p) up x nd tgt s = some ((), s') → NormT tgt → NStp s s'
  | Need.none, up, x, tgt, s, s', h, hnt => by
    simp only [sureLoopS] at h
    exact nstp_none h hnt
  | Need.lax _ _ _ _, up, x, tgt, s, s', h, hnt => by
    simp only [sureLoopS] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, s, s', h, hnt => by
    simp only [sureLoopS] at h
    exact nstp_ask h hnt
  | Need.pair pp q, up, x, tgt, s, s', h, hnt => by
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact NStp.refl _
    | this d => simp only [sureLoopS] at h; exact nstp_none h hnt
    | both d th tt => simp only [sureLoopS] at h; exact nstp_none h hnt
    | pair tp tq =>
      simp only [sureLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      exact (loop_norm o blk p pp _ _ tp s s1 h1 hnt.2.1).trans (loop_norm o blk p q _ _ tq s1 s' h2 hnt.2.2)
    | lax g r th tt =>
      simp only [sureLoopS] at h
      obtain ⟨u0, s0, h0, h⟩ := bindS_some h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      exact ((nstp_lift h0).trans (loop_norm o blk p pp _ _ th s0 s1 h1 hnt.1)).trans
        (loop_norm o blk p q _ _ tt s1 s' h2 hnt.2)
  | Need.both r hh t, up, x, tgt, s, s', h, hnt => by
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact NStp.refl _
    | this d =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [if_pos hrd] at h; exact (crashS_ne h).elim
      · rw [if_neg hrd] at h; exact nstp_lift h
    | lax g d th tt => simp only [sureLoopS] at h; exact nstp_lift h
    | pair tp tq =>
      simp only [sureLoopS] at h
      by_cases haw : askWhole (some p) hh t tp tq = true
      · rw [if_pos haw] at h
        exact nstp_ask h hnt
      · rw [if_neg haw] at h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        exact (loop_norm o blk p hh _ _ tp s s1 h1 hnt.2.1).trans (loop_norm o blk p t _ _ tq s1 s' h2 hnt.2.2)
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [if_pos hrd] at h; exact (crashS_ne h).elim
      · rw [if_neg hrd] at h
        by_cases haw : askWhole (some p) hh t th tt = true
        · rw [if_pos haw] at h
          exact nstp_ask h hnt
        · rw [if_neg haw] at h
          obtain ⟨u0, s0, h0, h⟩ := bindS_some h
          obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
          exact ((nstp_lift h0).trans (loop_norm o blk p hh _ _ th s0 s1 h1 hnt.2.1)).trans
            (loop_norm o blk p t _ _ tt s1 s' h2 hnt.2.2)

/-- **One entry**: `+coerce-sure` of the model keeps (REQ-NORM) and the soft labels, when the sure need of an
entry at a soft label is normal and holds no `%lax`.  At a block that is no soft label nothing is recorded. -/
theorem entry_norm {nedIn : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    (h : coerceLazyS nedIn o sur less s = some ((), s'))
    (hE : ∀ p, HoonMap.get s.sofp o = some p → noLax sur.ned = true ∧ NormT sur.ned) : NStp s s' := by
  cases hp : HoonMap.get s.sofp o with
  | none =>
    obtain ⟨g', _, rfl⟩ := coerceLazyS_block hp h
    exact ⟨fun hR => hR, rfl⟩
  | some p =>
    obtain ⟨lok, opn, pre, tgt, lop, g1, s2, hsane, hlok, hop, hsrl, hsoftc, hadd, hloop⟩ := coerceLazyS_parts h
    simp only [hp] at hadd hloop
    obtain ⟨hnl, hnt⟩ := hE p hp
    have hnlo : noLax opn = true := by
      have := (laxOpen_noLax nedIn sur.ned (looks lok) hnl).1
      rw [hop] at this; exact this
    have hnto : NormT opn := by
      have := laxOpen_norm nedIn sur.ned (looks lok) hnt
      rw [hop] at this; exact this
    have hntT : NormT tgt := sureRequireLook_norm (sur := ⟨opn, lok⟩) hsrl hnlo hnto
    have S0 : NStp s ⟨g1, s.soft, s.sofp⟩ := ⟨fun hR => hR, rfl⟩
    exact (S0.trans (nstp_lift hadd)).trans (loop_norm o p.o p nedIn Option.none 1 tgt s2 s' hloop hntT)

/-- The fold over the entries. -/
theorem ents_norm {nedIn : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (fun o su => coerceLazyS nedIn o su less) L s = some ((), s') →
    (∀ e ∈ L, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true ∧ NormT e.sure.ned) → NStp s s'
  | [], s, s', h, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  | e :: rest, s, s', h, hE => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    have A := entry_norm h1 (hE e (List.mem_cons_self ..))
    exact A.trans (ents_norm rest s1 s' h2
      (fun e' he' p hp => hE e' (List.mem_cons_of_mem _ he') p (by rw [← A.2]; exact hp)))

/-- **THE WALK OF `+coerce-lazy` KEEPS (REQ-NORM)**: where the walk of the model returns, every recorded request
of every open call has a normal need, when that held in front and the sure need of the `next` and of every
entry, where it is at a soft label, is normal and holds no `%lax`. -/
theorem walk_norm {nedIn : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (h : coerceLazyLS nedIn less o laz s = some ((), s'))
    (ho : ∀ p, HoonMap.get s.sofp o = some p → noLax laz.sure.ned = true ∧ NormT laz.sure.ned)
    (hE : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true ∧ NormT e.sure.ned)
    (hR : ReqNorm s) : ReqNorm s' := by
  unfold coerceLazyLS at h
  obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
  have A := entry_norm h1 ho
  exact (A.trans (ents_norm laz.ents s1 s' h2 (fun e he p hp => hE e he p (by rw [← A.2]; exact hp)))).1 hR

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.laxOpen_norm
#print axioms Formalization.SkaModel.RunSpec.lookPath_norm
#print axioms Formalization.SkaModel.RunSpec.sureRequireLook_norm
#print axioms Formalization.SkaModel.RunSpec.loop_norm
#print axioms Formalization.SkaModel.RunSpec.walk_norm
