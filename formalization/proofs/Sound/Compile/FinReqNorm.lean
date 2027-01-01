import proofs.Sound.Compile.FinTries
import proofs.Sound.Run.RunSoftRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The normal form of a need through `+coerce-sure`

`RetPre.norm` (`proofs/Sound/Run/RunSoftRet.lean`) asks `NormT` of the need of every recorded request: no `%pair` and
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
its invariant `RI` (`proofs/Sound/Compile/FinTries.lean`), only `coerceLazyS_parts`.  STATIC: no run of code is read.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/- The pure lemmas (`normT_consNeed` .. `sureRequireLook_norm`, `fromPath_norm`) are section 2 of
`proofs/Sound/Run/RunNormLook.lean`, and `ReqNorm` is in `proofs/Sound/Run/RunHop.lean` (the walk of `+run` reads them
too). -/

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
    rw [ite_eq_left hd] at h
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
  · rw [ite_eq_left ht] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  · rw [ite_eq_right ht] at h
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
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h; exact nstp_lift h
    | lax g d th tt => simp only [sureLoopS] at h; exact nstp_lift h
    | pair tp tq =>
      simp only [sureLoopS] at h
      by_cases haw : askWhole (some p) hh t tp tq = true
      · rw [ite_eq_left haw] at h
        exact nstp_ask h hnt
      · rw [ite_eq_right haw] at h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        exact (loop_norm o blk p hh _ _ tp s s1 h1 hnt.2.1).trans (loop_norm o blk p t _ _ tq s1 s' h2 hnt.2.2)
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        by_cases haw : askWhole (some p) hh t th tt = true
        · rw [ite_eq_left haw] at h
          exact nstp_ask h hnt
        · rw [ite_eq_right haw] at h
          obtain ⟨u0, s0, h0, h⟩ := bindS_some h
          obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
          exact ((nstp_lift h0).trans (loop_norm o blk p hh _ _ th s0 s1 h1 hnt.2.1)).trans
            (loop_norm o blk p t _ _ tt s1 s' h2 hnt.2.2)

/-- The end of `+coerce-sure` (the conses handed back, or put in front of the head block of a call) records
nothing. -/
theorem kon_norm {sof : Option SoftPart} {top bot : Need} {kon : List Pole} {s s' : GenSf TM}
    {r : Need × List Pole} (h : coerceKon sof top bot kon s = some (r, s')) : NStp s s' := by
  unfold coerceKon at h
  obtain ⟨s0, s1, h0, h⟩ := bindS_some h
  have e0 : some (s, s) = some (s0, s1) := h0
  cases e0
  by_cases hc : (kon.isEmpty || s.g.drop) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  · rw [ite_eq_right hc] at h
    cases sof with
    | none =>
      obtain ⟨_, rfl⟩ := pureS_some h
      exact NStp.refl _
    | some p =>
      obtain ⟨hd, s2, h1, h⟩ := bindS_some h
      have h1' : (HoonMap.get s.soft p.o).map (fun c => (c.head, s)) = some (hd, s2) := h1
      cases hg : HoonMap.get s.soft p.o with
      | none => rw [hg] at h1'; cases h1'
      | some c =>
        rw [hg] at h1'
        cases h1'
        obtain ⟨u, s3, h2, h⟩ := bindS_some h
        obtain ⟨_, rfl⟩ := pureS_some h
        exact nstp_lift h2

/-- The conses in front of a block record nothing. -/
theorem konAdd_norm {o : Nat} {kon : List Pole} {s s' : GenSf TM} (h : konAdd o kon s = some ((), s')) :
    NStp s s' := by
  unfold konAdd at h
  by_cases hc : kon.isEmpty = true
  · rw [ite_eq_left hc] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  · rw [ite_eq_right hc] at h
    exact nstp_lift h

/-- **One entry**: `+coerce-sure` of the model keeps (REQ-NORM) and the soft labels, when the sure need of an
entry at a soft label is normal and holds no `%lax`.  At a block that is no soft label nothing is recorded. -/
theorem entry_norm {nedIn : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {r : Need × List Pole} (h : coerceLazyS nedIn o sur less s = some (r, s'))
    (hE : ∀ p, HoonMap.get s.sofp o = some p → noLax sur.ned = true ∧ NormT sur.ned) : NStp s s' := by
  cases hp : HoonMap.get s.sofp o with
  | none =>
    obtain ⟨g', _, rfl⟩ := coerceLazyS_block hp h
    exact ⟨fun hR => hR, rfl⟩
  | some p =>
    obtain ⟨lok, opn, pre, tgt, lop, g1, s2, bot, kon, g3, s4, hsane, hlok, hop, hsrl, hsoftc, hadd, hwp, hloop,
      hkon⟩ := coerceLazyS_parts h
    simp only [hp] at hadd hloop hkon
    obtain ⟨hnl, hnt⟩ := hE p hp
    have hnlo : noLax opn = true := by
      have := (laxOpen_noLax nedIn sur.ned (looks lok) hnl).1
      rw [hop] at this; exact this
    have hnto : NormT opn := by
      have := laxOpen_norm nedIn sur.ned (looks lok) hnt
      rw [hop] at this; exact this
    have hntT : NormT tgt := sureRequireLook_norm (sur := ⟨opn, lok⟩) hsrl hnlo hnto
    have S0 : NStp s ⟨g1, s.soft, s.sofp⟩ := ⟨fun hR => hR, rfl⟩
    have S2 : NStp s2 ⟨g3, s2.soft, s2.sofp⟩ := ⟨fun hR => hR, rfl⟩
    exact (((S0.trans (nstp_lift hadd)).trans S2).trans
      (loop_norm o p.o p bot Option.none 1 tgt _ s4 hloop hntT)).trans (kon_norm hkon)

/-- One entry and its conses. -/
theorem ent_norm {nedIn : Need} {less : Cape} {o : Nat} {sur : Sure LS} {s s' : GenSf TM}
    (h : coerceEntS nedIn less o sur s = some ((), s'))
    (hE : ∀ p, HoonMap.get s.sofp o = some p → noLax sur.ned = true ∧ NormT sur.ned) : NStp s s' := by
  unfold coerceEntS at h
  obtain ⟨r, s1, h1, h2⟩ := bindS_some h
  obtain ⟨n1, kon⟩ := r
  exact (entry_norm h1 hE).trans (konAdd_norm h2)

/-- The fold over the entries. -/
theorem ents_norm {nedIn : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (coerceEntS nedIn less) L s = some ((), s') →
    (∀ e ∈ L, ∀ p, HoonMap.get s.sofp e.o = some p → noLax e.sure.ned = true ∧ NormT e.sure.ned) → NStp s s'
  | [], s, s', h, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact NStp.refl _
  | e :: rest, s, s', h, hE => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    have A := ent_norm h1 (hE e (List.mem_cons_self ..))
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
  obtain ⟨r, s1, h1, h⟩ := bindS_some h
  obtain ⟨ned1, kon⟩ := r
  try dsimp only at h
  obtain ⟨u2, s2, h2, h3⟩ := bindS_some h
  have A := entry_norm h1 ho
  have B := ents_norm laz.ents s1 s2 h2 (fun e he p hp => hE e he p (by rw [← A.2]; exact hp))
  exact ((A.trans B).trans (konAdd_norm h3)).1 hR

end Formalization.SkaModel.RunSpec
