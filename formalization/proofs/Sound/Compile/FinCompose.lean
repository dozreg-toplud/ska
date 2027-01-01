import proofs.Sound.Compile.Fin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (FIN) from (RUN) at `%done` and the laws of the pieces

1. `MemberSteps`: the states of `memberDone` one by one (the run, `+collapse-shape`, `+bake-need`, `+coerce-lazy`,
   `+soft-done`, the load of the baked registers, the end of `finish`), and `memberDone_steps`: a compile that
   returns has them.
2. `stOK_gen0`, `okS_enter`: the state `gen0` is well formed, in the world of a function entered from outside. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

variable {mine : Formalization.SkaModel.Rets}

/-! ## 1. The states of the compile -/

/-- The states of `memberDone` for the bell `b` and the nomm `nm`, the straight `str` made at `pes`. -/
structure MemberSteps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (pes : Option NeedOrd)
    (str : Straight TM) where
  cape : Cape
  dat : Noun
  hel : Cape
  fre : Cape
  nex : NextL LS
  s1 : GenSf TM
  nedF : Need
  g2 : Gen TM
  bak : Need × List (Nat × Noun)
  s3 : GenSf TM
  g3 : Gen TM
  g4 : Gen TM
  less : b.less = Sock.mk cape dat
  run : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)
  col : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2)
  bake : bakeNeed nedF b.less = some bak
  coerce : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3)
  done : softDone (softEmit env.mine) TreapMap.tap s3 = some g3
  imm : addOps nex.th.there (bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4)
  fin : finPes env.ring env.mine (pes.map fun np => (b, np)) bak.1 nex.th.there g4 = some str

theorem collapseShapeS_eq {nex : NextL LS} {cape : Cape} {g g2 : Gen TM} {nedF : Need} {laz : Lazy LS} {o : Nat}
    (h : collapseShapeS nex ⟨cape, hel⟩ fre g = some ((nedF, laz, o), g2)) : laz = nex.laz ∧ o = nex.th.there := by
  unfold collapseShapeS at h
  split at h
  · cases h
  · cases hs : shapeColH nex.laz ⟨cape, hel⟩ fre with
    | none => rw [hs] at h; cases h
    | some ord =>
      rw [hs] at h
      cases ha : needOrdAllocRegs ord g with
      | none => simp [ha] at h
      | some x =>
        simp [ha] at h
        exact ⟨h.1.2.1.symm, h.1.2.2.symm⟩

theorem memberRes_steps {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm (Sock.mk cape dat) hel fre = some (r, st)) :
    ∃ nex s1 g2, runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) ∧
      collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((r.nedFinal, nex.laz, nex.th.there), g2) ∧
      bakeNeed r.nedFinal (Sock.mk cape dat) = some r.bak ∧ r.laz = nex.laz ∧ r.o = nex.th.there ∧
      st = { s1 with g := g2 } := by
  simp only [memberRes] at h
  cases hr : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) with
  | none => rw [hr] at h; cases h
  | some x =>
    obtain ⟨nex, s1⟩ := x
    rw [hr] at h
    simp only [Option.bind_some] at h
    cases hc : collapseShapeS nex ⟨cape, hel⟩ fre s1.g with
    | none => rw [hc] at h; cases h
    | some y =>
      obtain ⟨⟨nedF, laz, o⟩, g2⟩ := y
      rw [hc] at h
      simp only [Option.bind_some] at h
      obtain ⟨hl, ho⟩ := collapseShapeS_eq hc
      subst hl; subst ho
      cases hb : bakeNeed nedF (Sock.mk cape dat) with
      | none => rw [hb] at h; cases h
      | some bak =>
        rw [hb] at h
        simp only [Option.bind_some] at h
        cases hsu : sureOfS (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape with
        | none => rw [hsu] at h; cases h
        | some sur =>
          rw [hsu] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1; subst h2
          exact ⟨nex, s1, g2, rfl, hc, hb, rfl, rfl, rfl⟩

theorem finishS_steps {ring : Bell → Option Ring} {b : Bell} {cape : Cape} {r : MemRes LS} {pes : Option NeedOrd}
    {st : GenSf TM} {str : Straight TM} (h : finishS ring mine TreapMap.tap b cape r pes st = some str) :
    ∃ s3 g3 g4, coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) ∧
      softDone (softEmit mine) TreapMap.tap s3 = some g3 ∧
      addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4) ∧
      finPes ring mine (pes.map fun np => (b, np)) r.bak.1 r.o g4 = some str := by
  unfold finishS at h
  cases hc : coerceLazyLS r.nedFinal cape r.o r.laz st with
  | none => rw [hc] at h; cases h
  | some x =>
    obtain ⟨u, s3⟩ := x
    rw [hc] at h
    simp only [Option.bind_some] at h
    cases hd : softDone (softEmit mine) TreapMap.tap s3 with
    | none => rw [hd] at h; cases h
    | some g3 =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases ha : addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 with
      | none =>
        have ha' : addOps r.o (List.map (fun (x : Nat × Noun) => match x with | (reg, v) => Pole.imm v reg) r.bak.2) g3 =
            Option.none := ha
        rw [ha'] at h; cases h
      | some y =>
        obtain ⟨u', g4⟩ := y
        have ha' : addOps r.o (List.map (fun (x : Nat × Noun) => match x with | (reg, v) => Pole.imm v reg) r.bak.2) g3 =
            some (u', g4) := ha
        rw [ha'] at h
        exact ⟨s3, g3, g4, rfl, hd, ha, h⟩

/-- **A compile that returns has its states**: at `pes` `~` when the shape is not pessimized. -/
theorem memberDone_steps {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) :
    ∃ pes, Nonempty (MemberSteps env snd b nm pes out.str) := by
  unfold memberDone at h
  split at h
  · cases h
  · rename_i cape dat hless
    rw [hless] at h
    cases hm : memberRes env snd nm (Sock.mk cape dat) hel fre with
    | none => rw [hm] at h; cases h
    | some x =>
      obtain ⟨r, st⟩ := x
      rw [hm] at h
      simp only [Option.bind_some] at h
      obtain ⟨nex, s1, g2, hrun, hcol, hbak, hlaz, ho, hst⟩ := memberRes_steps hm
      have key : ∀ pes str, finishS env.ring env.mine TreapMap.tap b cape r pes st = some str →
          Nonempty (MemberSteps env snd b nm pes str) := by
        intro pes str hf
        obtain ⟨s3, g3, g4, hco, hsd, himm, hfin⟩ := finishS_steps hf
        rw [hlaz, ho, hst] at hco
        rw [ho] at himm hfin
        exact ⟨⟨cape, dat, hel, fre, nex, s1, r.nedFinal, g2, r.bak, s3, g3, g4, hless, hrun, hcol, hless ▸ hbak, hco, hsd,
          himm, hfin⟩⟩
      split at h
      · cases hf : finishS env.ring env.mine TreapMap.tap b cape r Option.none st with
        | none => rw [hf] at h; cases h
        | some str =>
          rw [hf] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨Option.none, key _ _ hf⟩
      · rename_i p
        cases hk : (msgOrdKept r.needNew p ⟨cape, hel⟩).bind fun k => heldOut k fre with
        | none => rw [hk] at h; cases h
        | some np =>
          rw [hk] at h
          simp only [Option.bind_some] at h
          cases hf : finishS env.ring env.mine TreapMap.tap b cape r (if np = r.needNew then Option.none else some np) st with
          | none => rw [hf] at h; cases h
          | some str =>
            rw [hf] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨_, key _ _ hf⟩

/-! ## 2.  The adapter of the top -/

/-- A noun that splits by the shape of a need has the parts that the need names. -/
theorem fill_of_split (f : Form) : ∀ (ned : Need) (v : Noun) (vals : List Noun) (m0 : Regs),
    split (needToOrd ned) v = some vals → ∃ m, fillNeed f ned v m0 = some m
  | Need.none, _, _, m0, _ => ⟨m0, rfl⟩
  | Need.this _, _, _, _, _ => ⟨_, rfl⟩
  | Need.pair _ _, Noun.atom _, _, _, h => by simp [needToOrd, split] at h
  | Need.pair p q, Noun.cell a b, _, m0, h => by
    simp only [needToOrd, split] at h
    cases ha : split (needToOrd p) a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases hb : split (needToOrd q) b with
      | none => rw [ha, hb] at h; cases h
      | some vb =>
        obtain ⟨m1, h1⟩ := fill_of_split f p a va m0 ha
        obtain ⟨m2, h2⟩ := fill_of_split f q b vb m1 hb
        exact ⟨m2, by simp [fillNeed, h1, h2]⟩
  | Need.both _ _ _, Noun.atom _, _, _, h => by simp [needToOrd, split] at h
  | Need.both r p q, Noun.cell a b, _, m0, h => by
    simp only [needToOrd, split] at h
    cases ha : split (needToOrd p) a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases hb : split (needToOrd q) b with
      | none => rw [ha, hb] at h; cases h
      | some vb =>
        obtain ⟨m1, h1⟩ := fill_of_split f p a va (HoonMap.put m0 r (some (Noun.cell a b))) ha
        obtain ⟨m2, h2⟩ := fill_of_split f q b vb m1 hb
        exact ⟨m2, by simp [fillNeed, h1, h2]⟩
  | Need.lax _ _ _ _, v, _, _, h => by cases v <;> simp [needToOrd, split] at h

/-- The state that a compile starts from keeps the invariant of the states. -/
theorem stOK_gen0 : StOK (GenSf.ofGen (gen0 : Gen TM)) := by
  refine ⟨rfl, ?_, ⟨fun _ => 0, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (constructor <;> (first
        | (intros; simp_all [GenSf.ofGen, gen0, HoonMap.get_empty]; done)
        | (unfold NodesOK; intros; simp_all [GenSf.ofGen, gen0, HoonMap.get_empty]; done)
        | (unfold SoftShape; intros; simp_all [GenSf.ofGen, gen0, HoonMap.get_empty]; done)))
    | (intros; simp_all [GenSf.ofGen, gen0, HoonMap.get_empty])

/-- The world of a function entered from outside is old for the state that a compile starts from. -/
theorem okS_enter (O : Oracle σ) (st : σ) (trace : Trace) :
    (World.enter O st trace).okS (GenSf.ofGen (gen0 : Gen TM)) [] = true := by
  rfl

/-- With no request and no other frame, `Run` of a state that `+soft-done` closes is the block code of the closed
state (`Run` and `+soft-done` at the same shape `mine` of the function). -/
theorem run_closed (O : Oracle σ) (st : σ) (m : Regs) (trace : Trace) (s : GenSf TM) (g : Gen TM) (t : Jmp)
    (h : softDone (softEmit mine) TreapMap.tap s = some g) :
    Run (gul := gul) (mine := mine) ⟨O, st, m, [], trace⟩ s t [] =
      (runFrom O (unpM g) [] gul st m trace t).map (·.1) := by
  simp [Run, softRecord, h]

end Formalization.SkaModel.RunSpec
