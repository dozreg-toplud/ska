import lemmas.Total.TermSoft

/-! # The clause `entry` through `+coerce-lazy` (track TOT, run thirteen)

`tailStraight_of3` (`TermSoft.lean`) leaves of `TailHyp.straight` the clause `entry` at the state in front of
`+soft-done`: the entry block of the function is no target there.  This file moves it in front of `+coerce-lazy`:
`+coerce-lazy` makes no block and changes no terminator (it puts ops into blocks with `+add-ops` and requests into
`soft.gen` with `+soft-ask`), so a label that is no target in front of it is none behind it.

`FinS` is the predicate "the step makes no block and keeps every terminator", closed under `pure`, bind, crash;
it is proved of the text of `+coerce-lazy` (`coerceLazyLS`) with no hypothesis.

Result: **`tailStraight_of1`**: `StraightPre` behind `+soft-done` from the statics, the three returns and ONE
clause: the entry block is no target at the state that `memberRes` hands back (behind the run of the body,
`+collapse-shape` and `+bake-need`).  That clause is not proved: it is a clause of the run (`RunPost`). -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- No block is new and every block keeps its terminator. -/
def SameFin (bl bl' : TM Blob) : Prop :=
  ∀ k, (HoonMap.get bl' k).map (·.fin) = (HoonMap.get bl k).map (·.fin)

theorem SameFin.refl (bl : TM Blob) : SameFin bl bl := fun _ => rfl

theorem SameFin.trans {a b c : TM Blob} (h : SameFin a b) (h' : SameFin b c) : SameFin a c :=
  fun k => (h' k).trans (h k)

/-- A target behind a step that keeps the terminators was a target. -/
theorem SameFin.tgt {bl bl' : TM Blob} (h : SameFin bl bl') {t : Nat} (ht : Tgt bl' t) : Tgt bl t := by
  obtain ⟨k, b', hb', hj⟩ := ht
  have hk := h k
  rw [hb'] at hk
  cases hb : HoonMap.get bl k with
  | none => rw [hb] at hk; cases hk
  | some b =>
    rw [hb] at hk
    have e : b'.fin = b.fin := Option.some.inj hk
    exact ⟨k, b, hb, by rw [← e]; exact hj⟩

/-! ## Steps of `CM` -/

/-- A step of `CM` makes no block and keeps every terminator. -/
def FinC {α : Type} (m : CM TM α) : Prop := ∀ g a g', m g = some (a, g') → SameFin g.blocks g'.blocks

theorem FinC.of_nob {α : Type} {m : CM TM α} (hm : NoB m) : FinC m := fun g a g' h k => by
  rw [(hm g a g' h).1]

theorem FinC.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : FinC m) (hf : ∀ a, FinC (f a)) :
    FinC (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    exact (hm g p.1 p.2 hmg).trans (hf p.1 p.2 b g' h')

theorem FinC.addOps (o : Nat) (ops : List Pole) : FinC (addOps o ops : CM TM Unit) := fun g a g' h => by
  unfold Comp.addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h; cases h; exact SameFin.refl _
  · rw [if_neg hd] at h
    cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      cases h
      intro k
      show (HoonMap.get (HoonMap.put g.blocks o { b with body := ops ++ b.body }) k).map (·.fin) = _
      rw [HoonMap.get_put]
      by_cases e : k = o
      · rw [if_pos e, e, hb]; rfl
      · rw [if_neg e]

theorem NoB.kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM TM (List Pole)} (hh : ∀ x a, NoB (kh x a))
    (ht : ∀ x a, NoB (kt x a)) (ops : List Pole) : NoB (kernBoth r d kh kt ops) := by
  unfold Comp.kernBoth
  refine NoB.bind NoB.re (fun rt => ?_)
  refine NoB.bind (ht _ _) (fun ops1 => ?_)
  refine NoB.bind NoB.re (fun rh => ?_)
  refine NoB.bind (hh _ _) (fun ops2 => ?_)
  show NoB (if r = d then crashM else Pure.pure _)
  by_cases e : r = d
  · rw [if_pos e]; exact NoB.crash
  · rw [if_neg e]; exact NoB.pure _

theorem NoB.kernLoop : ∀ (ned : Need) (r : Nat) (ops : List Pole), NoB (kernLoop r ned ops : CM TM (List Pole)) := by
  intro ned
  induction ned with
  | none => intro r ops; unfold Comp.kernLoop; exact NoB.pure _
  | this d =>
    intro r ops; unfold Comp.kernLoop
    split
    · exact NoB.crash
    · exact NoB.pure _
  | pair p q ihp ihq =>
    intro r ops; unfold Comp.kernLoop
    exact NoB.bind NoB.re (fun rn => NoB.kernBoth _ _ (fun x a => ihp x a) (fun x a => ihq x a) _)
  | both d h t ihh iht =>
    intro r ops; unfold Comp.kernLoop
    exact NoB.kernBoth _ _ (fun x a => ihh x a) (fun x a => iht x a) _
  | lax g d h t _ _ =>
    intro r ops; unfold Comp.kernLoop
    split
    · exact NoB.crash
    · exact NoB.pure _

theorem NoB.lookPath : ∀ (axe : Nat) (ned : Need) (lop : List Pole),
    NoB (lookPath ned axe lop : CM TM (Need × List Pole)) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    have nolax : ∀ (ned : Need), ned.isLax = false → ∀ (lop : List Pole), ¬ axe ≤ 1 →
        NoB (Comp.lookPath ned axe lop : CM TM (Need × List Pole)) := by
      intro ned hn lop h1
      rw [lookPath_step ned hn axe h1 lop]
      have hm : mas axe < axe := mas_lt axe (by omega)
      split
      · exact NoB.bind (ih (mas axe) hm _ lop) fun x => NoB.pure _
      · exact NoB.bind (ih (mas axe) hm _ lop) fun x => NoB.pure _
    intro ned lop
    by_cases h1 : axe ≤ 1
    · rw [Comp.lookPath.eq_def]; simp only [h1, dite_true]
      cases ned with
      | none => exact NoB.bind NoB.re fun r => NoB.pure _
      | this r => exact NoB.pure _
      | pair p q => exact NoB.pure _
      | both r h t => exact NoB.pure _
      | lax gg r h t => exact NoB.pure _
    · cases ned with
      | lax gg r h t =>
        rw [Comp.lookPath.eq_def]; simp only [h1, dite_false]
        exact NoB.bind NoB.re fun w => nolax (Need.this w) rfl _ h1
      | none => exact nolax _ rfl lop h1
      | this r => exact nolax _ rfl lop h1
      | pair p q => exact nolax _ rfl lop h1
      | both r h t => exact nolax _ rfl lop h1

theorem NoB.lookFold : ∀ (l : List Nat) (n : Need × List Pole), NoB (lookFold l n) := by
  intro l
  induction l with
  | nil => intro n; exact NoB.pure n
  | cons a l ih =>
    intro n
    refine NoB.bind (m := RunSpec.lookStep n a) ?_ fun n1 => ih n1
    unfold RunSpec.lookStep
    split
    · exact NoB.pure n
    · split
      · exact fun g a g' h => by cases h
      · exact NoB.lookPath a n.1 n.2

theorem NoB.sureRequireLook (sur : Sure LS) : NoB (sureRequireLook sur : CM TM (Need × List Pole)) := by
  rw [sureRequireLook_eq]; exact NoB.lookFold _ _

/-! ## Steps of `CMS` -/

/-- A step of `CMS` makes no block and keeps every terminator. -/
def FinS {α : Type} (m : CMS TM α) : Prop := ∀ s a s', m s = some (a, s') → SameFin s.g.blocks s'.g.blocks

theorem FinS.pure {α : Type} (a : α) : FinS (Pure.pure a : CMS TM α) := fun s a' s' h => by
  have h' : some (a, s) = some (a', s') := h
  cases h'; exact SameFin.refl _

theorem FinS.bind {α β : Type} {m : CMS TM α} {f : α → CMS TM β} (hm : FinS m) (hf : ∀ a, FinS (f a)) :
    FinS (m >>= f) := fun s b s' h => by
  have h' : (m s).bind (fun p => f p.1 p.2) = some (b, s') := h
  cases hms : m s with
  | none => rw [hms] at h'; cases h'
  | some p =>
    rw [hms] at h'
    exact (hm s p.1 p.2 hms).trans (hf p.1 p.2 b s' h')

theorem FinS.crash {α : Type} : FinS (crashS : CMS TM α) := fun s a s' h => by cases h

theorem FinS.liftS {α : Type} {m : CM TM α} (hm : FinC m) : FinS (Comp.liftS m : CMS TM α) := fun s a s' h => by
  have h' : (m s.g).map (fun p => (p.1, ({ s with g := p.2 } : GenSf TM))) = some (a, s') := h
  cases hmg : m s.g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    cases h'
    exact hm s.g p.1 p.2 hmg

/-- A step that leaves the state `g` of the blocks as it is. -/
theorem FinS.of_same {α : Type} {m : CMS TM α} (h : ∀ s a s', m s = some (a, s') → s'.g = s.g) : FinS m :=
  fun s a s' e k => by rw [h s a s' e]

theorem FinS.sofpGet (l : Nat) : FinS (sofpGet l : CMS TM (Option SoftPart)) :=
  FinS.of_same fun s a s' h => by
    have h' : some (HoonMap.get s.sofp l, s) = some (a, s') := h
    cases h'; rfl

theorem FinS.softSane (l : Nat) (sur : Sure LS) : FinS (softSane l sur : CMS TM Bool) :=
  FinS.of_same fun s a s' h => by
    have h' : ((HoonMap.get s.sofp l).bind fun p => (softLook p sur.lok).map fun b => (b, s)) = some (a, s') := h
    cases h1 : HoonMap.get s.sofp l with
    | none => rw [h1] at h'; cases h'
    | some p =>
      rw [h1] at h'
      have h2 : (softLook p sur.lok).map (fun b => (b, s)) = some (a, s') := h'
      cases h3 : softLook p sur.lok with
      | none => rw [h3] at h2; cases h2
      | some b => rw [h3] at h2; cases h2; rfl

theorem FinS.softAsk (l src : Nat) (ned : Need) (x : Nat) : FinS (softAsk l src ned x : CMS TM Unit) :=
  FinS.of_same fun s a s' h => by
    unfold Comp.softAsk at h
    by_cases hd : s.g.drop = true
    · rw [if_pos hd] at h; cases h; rfl
    · rw [if_neg hd] at h
      cases h1 : HoonMap.get s.sofp l with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h
        simp only [Option.bind_some] at h
        cases h2 : softRel p.node p.pre x with
        | none => rw [h2] at h; cases h
        | some np =>
          rw [h2] at h
          simp only [Option.bind_some] at h
          cases h3 : HoonMap.get s.soft p.o with
          | none => rw [h3] at h; cases h
          | some c => rw [h3] at h; cases h; rfl

/-- `+kern-need` and the `+add-ops` of its ops. -/
theorem FinS.kernAdd (o r : Nat) (ned : Need) :
    FinS (Comp.liftS (do let ops ← kernNeed r ned; Comp.addOps o ops) : CMS TM Unit) :=
  FinS.liftS (FinC.bind (FinC.of_nob (NoB.kernLoop ned r [])) fun ops => FinC.addOps o ops)

theorem FinS.addOps (o : Nat) (ops : List Pole) : FinS (Comp.liftS (Comp.addOps o ops) : CMS TM Unit) :=
  FinS.liftS (FinC.addOps o ops)

macro "fins_step" : tactic => `(tactic| first
  | exact FinS.pure _ | exact FinS.crash | exact FinS.sofpGet _ | exact FinS.softSane _ _
  | exact FinS.softAsk _ _ _ _ | exact FinS.kernAdd _ _ _ | exact FinS.addOps _ _ | assumption
  | refine FinS.bind ?_ (fun _ => ?_) | split)

theorem FinS.sureNoneS (o : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    FinS (sureNoneS o sof up tgt : CMS TM Unit) := by
  unfold Comp.sureNoneS
  repeat fins_step

theorem FinS.sureLoopS (o blk : Nat) (sof : Option SoftPart) : ∀ (ned : Need) (up : Option (Nat × Nat × Nat))
    (x : Nat) (tgt : Need), FinS (sureLoopS o blk sof up x ned tgt : CMS TM Unit) := by
  intro ned
  induction ned with
  | none => intro up x tgt; unfold Comp.sureLoopS; exact FinS.sureNoneS o sof up tgt
  | this r => intro up x tgt; unfold Comp.sureLoopS; repeat fins_step
  | lax g r h t _ _ => intro up x tgt; unfold Comp.sureLoopS; exact FinS.crash
  | pair p q ihp ihq =>
    intro up x tgt; unfold Comp.sureLoopS
    repeat (first | exact ihp _ _ _ | exact ihq _ _ _ | exact FinS.sureNoneS _ _ _ _ | fins_step)
  | both r h t ihh iht =>
    intro up x tgt; unfold Comp.sureLoopS
    repeat (first | exact ihh _ _ _ | exact iht _ _ _ | exact FinS.sureNoneS _ _ _ _ | fins_step)

theorem FinS.coerceLazyS (ned : Need) (o : Nat) (sur : Sure LS) (less : Cape) :
    FinS (coerceLazyS ned o sur less : CMS TM Unit) := by
  have hlok : FinS (Comp.liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS) :
      CMS TM LS) :=
    FinS.liftS (FinC.of_nob fun g a g' h => by
      have h' : (coerceLok sur.lok less ned).map (fun l => (l, g)) = some (a, g') := h
      cases hc : coerceLok sur.lok less ned with
      | none => rw [hc] at h'; cases h'
      | some l => rw [hc] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩)
  have hreq : ∀ su : Sure LS, FinS (Comp.liftS (sureRequireLook su) : CMS TM (Need × List Pole)) := fun su =>
    FinS.liftS (FinC.of_nob (NoB.sureRequireLook su))
  unfold Comp.coerceLazyS
  repeat (first | exact hlok | exact hreq _ | exact FinS.sureLoopS _ _ _ _ _ _ _ | fins_step | dsimp only)

theorem FinS.walkEntsS {f : Nat → Sure LS → CMS TM Unit} (hf : ∀ o s, FinS (f o s)) :
    ∀ l : List (LazyEnt LS), FinS (walkEntsS f l : CMS TM Unit)
  | [] => FinS.pure ()
  | e :: rest => FinS.bind (hf e.o e.sure) fun _ => FinS.walkEntsS hf rest

/-- **`+coerce-lazy` makes no block and keeps every terminator.** -/
theorem FinS.coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) :
    FinS (coerceLazyLS ned less o laz : CMS TM Unit) :=
  FinS.bind (FinS.coerceLazyS ned o laz.sure less) fun _ =>
    FinS.walkEntsS (fun o s => FinS.coerceLazyS ned o s less) laz.ents

/-- **The clause `entry` through `+coerce-lazy` and `+soft-done`**: `StraightPre` behind `+soft-done` from the
statics, the three returns, and the clause `entry` at the state `st` that `memberRes` hands back (behind the run
of the body, `+collapse-shape` and `+bake-need`): the entry block is no target there. -/
theorem tailStraight_of1 {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone softEmit TreapMap.tap s3 = some g3)
    (hent : ¬ Tgt st.g.blocks r.o) : StraightPre g3 r.o :=
  tailStraight_of3 he hh hc hx hm h3 hs fun h =>
    hent ((FinS.coerceLazyLS r.nedFinal cape r.o r.laz st () s3 h3).tgt h)

/-- **(ENTRY-RUN)**, a NAMED HYPOTHESIS, not a theorem (OURS): the block that the run of the body toward `%done`
hands back is no target at the state behind the run: no terminator jumps to it and no `%bom` names it.  It is a
clause of the run (of `RunPost`): rows `totEntOld`, `totEntHead`, `totEntFrame` of run W3 at every sub-run
(the block handed back is new or a target of the goal; if it is new or was no target it is none behind the run; an
old label that is no target of the goal and was no target is none behind the run), and `tailEntryS3` at every
member. -/
def EntryRun (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex s1, runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    ¬ Tgt s1.g.blocks nex.th.there

/-- **`TailHyp.straight` from (ENTRY-RUN)**: `StraightPre` behind `+soft-done` from the statics, the three
returns and the one clause of the run. -/
theorem tailStraight_ofRun {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hE : EntryRun env (sndOf code) nm)
    {cape : Cape} {dat : Noun} {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone softEmit TreapMap.tap s3 = some g3) : StraightPre g3 r.o := by
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
    memberRes_ret he hh hc hx cape dat
  refine tailStraight_of1 he hh hc hx hm h3 hs ?_
  rw [hres] at hm
  cases hm
  obtain ⟨n, -, rfl⟩ := ho
  exact hE nex s1 hrun

/-- **`TailHyp` is its clause `soft` and (ENTRY-RUN)**: the return of `+soft-done` (the other track's) and the one
clause of the run. -/
theorem tailHyp_of {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hE : EntryRun env (sndOf code) nm)
    (cape : Cape) (dat : Noun)
    (hsoft : ∀ (r : MemRes LS) st s3, memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st) →
      coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone softEmit TreapMap.tap s3 = some g3) :
    TailHyp env (sndOf code) nm cape dat :=
  ⟨hsoft, fun _ _ _ _ hm h3 hs => tailStraight_ofRun he hh hc hx hE hm h3 hs⟩

end Formalization.SkaModel.Total
