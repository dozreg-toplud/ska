import proofs.Total.TermSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The clause `entry` through `+coerce-lazy`

`tailStraight_of3` (`TermSoft.lean`) leaves of `TailHyp.straight` the clause `entry` at the state in front of
`+soft-done`: the entry block of the function is no target there.  This file moves it in front of `+coerce-lazy`:
`+coerce-lazy` makes no block and changes no terminator (it puts ops into blocks with `+add-ops` and requests into
`soft.gen` with `+soft-ask`), so a label that is no target in front of it is none behind it.

`FinS` is the predicate "the step makes no block and keeps every terminator", closed under `pure`, bind, crash;
it is proved of the text of `+coerce-lazy` (`coerceLazyLS`) with no hypothesis.

Result: **`tailStraight_of1`**: `StraightPre` behind `+soft-done` from the statics, the three returns and ONE
clause: the entry block is no target at the state that `memberRes` hands back (behind the run of the body,
`+collapse-shape` and `+bake-need`).  That clause is a clause of the run: it is the hypothesis `EntryRun` here and
a theorem in `EntRun.lean` (`entryRun`). -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

/-! ## Steps of `CM` -/

theorem FinC.of_nob {α : Type} {m : CM TM α} (hm : NoB m) : FinC m := fun g a g' h k => by
  rw [(hm g a g' h).1]

theorem NoB.kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM TM (List Pole)} (hh : ∀ x a, NoB (kh x a))
    (ht : ∀ x a, NoB (kt x a)) (ops : List Pole) : NoB (kernBoth r d kh kt ops) := by
  unfold Comp.kernBoth
  refine NoB.bind NoB.re (fun rt => ?_)
  refine NoB.bind (ht _ _) (fun ops1 => ?_)
  refine NoB.bind NoB.re (fun rh => ?_)
  refine NoB.bind (hh _ _) (fun ops2 => ?_)
  show NoB (if r = d then crashM else Pure.pure _)
  by_cases e : r = d
  · rw [ite_eq_left e]; exact NoB.crash
  · rw [ite_eq_right e]; exact NoB.pure _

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
    · rw [ite_eq_left hd] at h; cases h; rfl
    · rw [ite_eq_right hd] at h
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

theorem NoB.wholeNeed : ∀ (ned : Need), NoB (wholeNeed ned : CM TM (Need × List Pole))
  | Need.none => by rw [Comp.wholeNeed]; exact NoB.crash
  | Need.lax _ _ _ _ => by rw [Comp.wholeNeed]; exact NoB.crash
  | Need.this r => by rw [Comp.wholeNeed]; exact NoB.pure _
  | Need.both r h t => by rw [Comp.wholeNeed]; exact NoB.pure _
  | Need.pair p q => by
    rw [Comp.wholeNeed]
    refine NoB.bind (NoB.wholeNeed p) fun x => ?_
    obtain ⟨h, a⟩ := x
    refine NoB.bind (NoB.wholeNeed q) fun y => ?_
    obtain ⟨t, b⟩ := y
    refine NoB.bind NoB.re fun w => ?_
    split
    · exact NoB.pure _
    · exact NoB.crash

theorem NoB.wholePre : ∀ (ned tar : Need) (kon : List Pole), NoB (wholePre ned tar kon : CM TM (Need × List Pole))
  | Need.none, tar, kon => by simp only [Comp.wholePre]; exact NoB.pure _
  | Need.this _, tar, kon => by simp only [Comp.wholePre]; exact NoB.pure _
  | Need.both _ _ _, tar, kon => by simp only [Comp.wholePre]; exact NoB.pure _
  | Need.lax _ _ _ _, tar, kon => by simp only [Comp.wholePre]; exact NoB.pure _
  | Need.pair p q, tar, kon => by
    cases tar with
    | none => simp only [Comp.wholePre]; exact NoB.pure _
    | this d =>
      simp only [Comp.wholePre]
      refine NoB.bind (NoB.wholeNeed _) fun x => ?_
      obtain ⟨bot, ops⟩ := x
      exact NoB.pure _
    | both d th tt =>
      simp only [Comp.wholePre]
      refine NoB.bind (NoB.wholeNeed _) fun x => ?_
      obtain ⟨bot, ops⟩ := x
      exact NoB.pure _
    | lax g d th tt =>
      simp only [Comp.wholePre]
      refine NoB.bind (NoB.wholePre p th kon) fun x => ?_
      obtain ⟨h, kon1⟩ := x
      refine NoB.bind (NoB.wholePre q tt kon1) fun y => ?_
      obtain ⟨t, kon2⟩ := y
      exact NoB.pure _
    | pair tp tq =>
      simp only [Comp.wholePre]
      refine NoB.bind (NoB.wholePre p tp kon) fun x => ?_
      obtain ⟨h, kon1⟩ := x
      refine NoB.bind (NoB.wholePre q tq kon1) fun y => ?_
      obtain ⟨t, kon2⟩ := y
      exact NoB.pure _

theorem FinS.softHead (o : Nat) : FinS (softHead o : CMS TM Nat) :=
  FinS.of_same fun s a s' h => by
    have h' : (HoonMap.get s.soft o).map (fun c => (c.head, s)) = some (a, s') := h
    cases h1 : HoonMap.get s.soft o with
    | none => rw [h1] at h'; cases h'
    | some c => rw [h1] at h'; cases h'; rfl

theorem FinS.get : FinS (get : CMS TM (GenSf TM)) :=
  FinS.of_same fun s a s' h => by
    have h' : some (s, s) = some (a, s') := h
    cases h'; rfl

/-- The end of `+coerce-sure`: the conses go into a block with `+add-ops`, or are handed back. -/
theorem FinS.coerceKon (sof : Option SoftPart) (top bot : Need) (kon : List Pole) :
    FinS (coerceKon sof top bot kon : CMS TM (Need × List Pole)) := by
  unfold Comp.coerceKon
  refine FinS.bind FinS.get fun s => ?_
  split
  · exact FinS.pure _
  · cases sof with
    | none => exact FinS.pure _
    | some p => exact FinS.bind (FinS.softHead p.o) fun h => FinS.bind (FinS.addOps h kon) fun _ => FinS.pure _

theorem FinS.konAdd (o : Nat) (kon : List Pole) : FinS (konAdd o kon : CMS TM Unit) := by
  unfold Comp.konAdd
  split
  · exact FinS.pure _
  · exact FinS.addOps o kon

theorem FinS.coerceLazyS (ned : Need) (o : Nat) (sur : Sure LS) (less : Cape) :
    FinS (coerceLazyS ned o sur less : CMS TM (Need × List Pole)) := by
  have hlok : FinS (Comp.liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS) :
      CMS TM LS) :=
    FinS.liftS (FinC.of_nob fun g a g' h => by
      have h' : (coerceLok sur.lok less ned).map (fun l => (l, g)) = some (a, g') := h
      cases hc : coerceLok sur.lok less ned with
      | none => rw [hc] at h'; cases h'
      | some l => rw [hc] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩)
  have hreq : ∀ su : Sure LS, FinS (Comp.liftS (sureRequireLook su) : CMS TM (Need × List Pole)) := fun su =>
    FinS.liftS (FinC.of_nob (NoB.sureRequireLook su))
  have hpre : ∀ tgt : Need, FinS (Comp.liftS (wholePre ned tgt []) : CMS TM (Need × List Pole)) := fun tgt =>
    FinS.liftS (FinC.of_nob (NoB.wholePre ned tgt []))
  unfold Comp.coerceLazyS
  repeat (first | exact hlok | exact hreq _ | exact hpre _ | exact FinS.sureLoopS _ _ _ _ _ _ _
                | exact FinS.coerceKon _ _ _ _ | fins_step | dsimp only)

/-- The gate of the walk over the entries: `+coerce-sure`, and its conses to the front of the entry's block. -/
theorem FinS.coerceEntS (ned : Need) (less : Cape) (o : Nat) (sur : Sure LS) :
    FinS (coerceEntS ned less o sur : CMS TM Unit) := by
  unfold Comp.coerceEntS
  refine FinS.bind (FinS.coerceLazyS ned o sur less) fun x => ?_
  obtain ⟨n, kon⟩ := x
  exact FinS.konAdd o kon

theorem FinS.walkEntsS {f : Nat → Sure LS → CMS TM Unit} (hf : ∀ o s, FinS (f o s)) :
    ∀ l : List (LazyEnt LS), FinS (walkEntsS f l : CMS TM Unit)
  | [] => FinS.pure ()
  | e :: rest => FinS.bind (hf e.o e.sure) fun _ => FinS.walkEntsS hf rest

/-- **`+coerce-lazy` makes no block and keeps every terminator.** -/
theorem FinS.coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) :
    FinS (coerceLazyLS ned less o laz : CMS TM Unit) := by
  unfold Comp.coerceLazyLS
  refine FinS.bind (FinS.coerceLazyS ned o laz.sure less) fun x => ?_
  obtain ⟨ned1, kon⟩ := x
  exact FinS.bind (FinS.walkEntsS (fun o s => FinS.coerceEntS ned1 less o s) laz.ents) fun _ => FinS.konAdd o kon

/-- **The clause `entry` through `+coerce-lazy` and `+soft-done`**: `StraightPre` behind `+soft-done` from the
statics, the three returns, and the clause `entry` at the state `st` that `memberRes` hands back (behind the run
of the body, `+collapse-shape` and `+bake-need`): the entry block is no target there. -/
theorem tailStraight_of1 {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone (softEmit mine) TreapMap.tap s3 = some g3)
    (hent : ¬ Tgt st.g.blocks r.o) : StraightPre g3 r.o :=
  tailStraight_of3 he hh hc hx hm h3 hs fun h =>
    hent ((FinS.coerceLazyLS r.nedFinal cape r.o r.laz st () s3 h3).tgt h)

/-- **(ENTRY-RUN)**, a hypothesis in this file and a THEOREM in `EntRun.lean` (`entryRun`, under the statics of
`runBody_ret`; `tailHyp_soft` is `tailHyp_of` without it): the block that the run of the body toward `%done`
hands back is no target at the state behind the run: no terminator jumps to it and no `%bom` names it.  It is a
clause of the run (of `RunPost`), at every sub-run
(the block handed back is new or a target of the goal; if it is new or was no target it is none behind the run; an
old label that is no target of the goal and was no target is none behind the run). -/
def EntryRun (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex s1, runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    ¬ Tgt s1.g.blocks nex.th.there

/-- **`TailHyp.straight` from (ENTRY-RUN)**: `StraightPre` behind `+soft-done` from the statics, the three
returns and the one clause of the run. -/
theorem tailStraight_ofRun {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hE : EntryRun env (sndOf code) nm)
    {cape : Cape} {dat : Noun} {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone (softEmit mine) TreapMap.tap s3 = some g3) : StraightPre g3 r.o := by
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
    memberRes_ret he hh hc hx cape dat hel fre
  refine tailStraight_of1 he hh hc hx hm h3 hs ?_
  rw [hres] at hm
  cases hm
  obtain ⟨n, -, rfl⟩ := ho
  exact hE nex s1 hrun

/-- **`TailHyp` is its clause `soft` and (ENTRY-RUN)**: the return of `+soft-done` (`softRet_of`, `SoftRetFold.lean`) and the one
clause of the run. -/
theorem tailHyp_of {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hE : EntryRun env (sndOf code) nm)
    (cape : Cape) (dat : Noun)
    (hsoft : ∀ (r : MemRes LS) st s3, memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st) →
      coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone (softEmit env.mine) TreapMap.tap s3 = some g3) :
    TailHyp env (sndOf code) nm cape dat hel fre :=
  ⟨hsoft, fun _ _ _ _ hm h3 hs => tailStraight_ofRun he hh hc hx hE hm h3 hs⟩

end Formalization.SkaModel.Total
