import lemmas.Fin.Fin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (FIN) from (RUN) at `%done` and the laws of the pieces (track FIN, 2026-12-17)

1. `MemberSteps`: the states of `memberDone` one by one (the run, `+collapse-shape`, `+bake-need`, `+coerce-lazy`,
   `+soft-done`, the load of the baked registers, the end of `finish`), and `memberDone_steps`: a compile that
   returns has them.
2. `run_done_enter`: THE ADAPTER of `cls_lawRUNP_closed_done` (the one place where the hypothesis list of RN1's top
   is spelled): the top at the state `gen0`, for the world of a function entered from outside.
3. `fin_tail`, `fin_of_steps`, `fin_of_steps_pes`: (FIN) from the adapter and the laws `CoerceLaw`, `BakeLaw`,
   `StraightLaw`, and `SoftLaw` at a pessimized shape, each AT THE STATES OF THE COMPILE.

`SoftEmit` is a hypothesis exactly where `cls_lawRUNP_closed_done` has it: at the state after `+run`, at the jump
handed back, under the requests of the need.  `Closes` there is NOT a hypothesis: `CoerceLaw` gives it. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The states of the compile -/

/-- The states of `memberDone` for the bell `b` and the nomm `nm`, the straight `str` made at `pes`. -/
structure MemberSteps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (pes : Option NeedOrd)
    (str : Straight TM) where
  cape : Cape
  dat : Noun
  nex : NextL LS
  s1 : GenSf TM
  nedF : Need
  g2 : Gen TM
  bak : Need × List (Nat × Noun)
  s3 : GenSf TM
  g3 : Gen TM
  g4 : Gen TM
  less : b.less = Sock.mk cape dat
  run : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)
  col : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2)
  bake : bakeNeed nedF b.less = some bak
  coerce : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3)
  done : softDone softEmit TreapMap.tap s3 = some g3
  imm : addOps nex.th.there (bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4)
  fin : finPes env.ring (pes.map fun np => (b, np)) bak.1 nex.th.there g4 = some str

theorem collapseShapeS_eq {nex : NextL LS} {cape : Cape} {g g2 : Gen TM} {nedF : Need} {laz : Lazy LS} {o : Nat}
    (h : collapseShapeS nex cape g = some ((nedF, laz, o), g2)) : laz = nex.laz ∧ o = nex.th.there := by
  unfold collapseShapeS at h
  split at h
  · cases h
  · cases hs : shapeColT nex.laz cape with
    | none => rw [hs] at h; cases h
    | some ord =>
      rw [hs] at h
      cases ha : needOrdAllocRegs ord g with
      | none => simp [ha] at h
      | some x =>
        simp [ha] at h
        exact ⟨h.1.2.1.symm, h.1.2.2.symm⟩

theorem memberRes_steps {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm (Sock.mk cape dat) = some (r, st)) :
    ∃ nex s1 g2, runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) ∧
      collapseShapeS nex cape s1.g = some ((r.nedFinal, nex.laz, nex.th.there), g2) ∧
      bakeNeed r.nedFinal (Sock.mk cape dat) = some r.bak ∧ r.laz = nex.laz ∧ r.o = nex.th.there ∧
      st = { s1 with g := g2 } := by
  simp only [memberRes] at h
  cases hr : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) with
  | none => rw [hr] at h; cases h
  | some x =>
    obtain ⟨nex, s1⟩ := x
    rw [hr] at h
    simp only [Option.bind_some] at h
    cases hc : collapseShapeS nex cape s1.g with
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

theorem finishS_steps {ring : Bell → Option Noun} {b : Bell} {cape : Cape} {r : MemRes LS} {pes : Option NeedOrd}
    {st : GenSf TM} {str : Straight TM} (h : finishS ring TreapMap.tap b cape r pes st = some str) :
    ∃ s3 g3 g4, coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) ∧
      softDone softEmit TreapMap.tap s3 = some g3 ∧
      addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4) ∧
      finPes ring (pes.map fun np => (b, np)) r.bak.1 r.o g4 = some str := by
  unfold finishS at h
  cases hc : coerceLazyLS r.nedFinal cape r.o r.laz st with
  | none => rw [hc] at h; cases h
  | some x =>
    obtain ⟨u, s3⟩ := x
    rw [hc] at h
    simp only [Option.bind_some] at h
    cases hd : softDone softEmit TreapMap.tap s3 with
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
    (h : memberDone env snd b nm keep was prev topB = some out) :
    ∃ pes, Nonempty (MemberSteps env snd b nm pes out.str) := by
  unfold memberDone at h
  split at h
  · cases h
  · rename_i cape dat hless
    rw [hless] at h
    cases hm : memberRes env snd nm (Sock.mk cape dat) with
    | none => rw [hm] at h; cases h
    | some x =>
      obtain ⟨r, st⟩ := x
      rw [hm] at h
      simp only [Option.bind_some] at h
      obtain ⟨nex, s1, g2, hrun, hcol, hbak, hlaz, ho, hst⟩ := memberRes_steps hm
      have key : ∀ pes str, finishS env.ring TreapMap.tap b cape r pes st = some str →
          Nonempty (MemberSteps env snd b nm pes str) := by
        intro pes str hf
        obtain ⟨s3, g3, g4, hco, hsd, himm, hfin⟩ := finishS_steps hf
        rw [hlaz, ho, hst] at hco
        rw [ho] at himm hfin
        exact ⟨⟨cape, dat, nex, s1, r.nedFinal, g2, r.bak, s3, g3, g4, hless, hrun, hcol, hless ▸ hbak, hco, hsd,
          himm, hfin⟩⟩
      split at h
      · cases hf : finishS env.ring TreapMap.tap b cape r Option.none st with
        | none => rw [hf] at h; cases h
        | some str =>
          rw [hf] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨Option.none, key _ _ hf⟩
      · rename_i p
        cases hk : msgOrdKept r.needNew p cape with
        | none => rw [hk] at h; cases h
        | some np =>
          rw [hk] at h
          simp only [Option.bind_some] at h
          cases hf : finishS env.ring TreapMap.tap b cape r (if np = r.needNew then Option.none else some np) st with
          | none => rw [hf] at h; cases h
          | some str =>
            rw [hf] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨_, key _ _ hf⟩

/-! ## 2. The adapter of RN1's top -/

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
state. -/
theorem run_closed (O : Oracle σ) (st : σ) (m : Regs) (trace : Trace) (s : GenSf TM) (g : Gen TM) (t : Jmp)
    (h : softDone softEmit TreapMap.tap s = some g) :
    Run (gul := gul) ⟨O, st, m, [], trace⟩ s t [] = (runFrom O (unpM g) [] gul st m trace t).map (·.1) := by
  simp [Run, softRecord, h]

/-- **THE ADAPTER of `cls_lawRUNP_closed_done`**: RN1's top for the closed code of a function body, at the state
that a compile starts from and for the world of a function entered from outside.  Every use of RN1's top in
`lemmas/Fin` goes through this lemma. -/
theorem run_done_enter (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (nex : NextL LS) (s1 : GenSf TM)
    (h : runModel false env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat) (f : Form)
    (hO : OracleAt (gul := gul) O code env.need fuel 0) (hF : Fits (gul := gul) code nm subj)
    (hs : (nommF libT gul code fuel trace subj nm).isSome = true)
    (hC1 : Closes (World.enter O st trace) s1 (about subj nex.th.there nex.laz f) = true)
    (hE1 : SoftEmit (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) :
    blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) =
      blur (nommF libT gul code fuel trace subj nm) :=
  cls_lawRUNP_closed_done (gul := gul) env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex h stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (World.enter O st trace) subj fuel f (okS_enter O st trace) hO hF hs hC1 hE1

/-! ## 3. The composition -/

/-- The hypothesis (SOFT-EMIT) of (FIN): law 5.7 at the state after `+run`, the jump handed back and the requests
of the need, as `cls_lawRUNP_closed_done` takes it. -/
def SoftEmitAt (env : CallEnv) (s1 : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (f : Form),
    SoftEmit (gul := gul) w s1 nex.th (about subj nex.th.there nex.laz f)

/-- **From the block code after the load of the baked registers to Nock**: (BAKE), (COERCE) and RN1's top. -/
theorem fin_tail (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat) (mB : Regs)
    (hO : OracleAt (gul := gul) O code env.need fuel 0) (hF : Fits (gul := gul) code nm subj)
    (hB : SkaModel.Fits b.less subj)
    (hs : (nommF libT gul code fuel trace subj nm).isSome = true)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB) :
    blur ((runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) =
      blur (nommF libT gul code fuel trace subj nm) := by
  obtain ⟨mF, hmF, hbk⟩ := hBa O st trace gul subj mB hB hmB
  obtain ⟨hC1, hco⟩ := hCo (by rw [S.done]; rfl) O st trace subj mF whole hB hmF
  rw [hbk, ← run_closed O st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done, hco]
  exact run_done_enter (gul := gul) env snd code nm hc hen hsr hcl S.nex S.s1 S.run O st trace subj fuel whole hO hF hs hC1
    (hE _ subj whole)

/-- **(FIN) at a shape that is not pessimized**, from RN1's top and the laws of the pieces at the states of the
compile. -/
theorem fin_of_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex) :
    FinAt (gul := gul) env.need code b nm str := by
  intro σ O st trace subj vals fuel hO hF hB hs hsp
  obtain ⟨hneed, hrunS⟩ := hSt
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB]
  exact fin_tail (gul := gul) env snd code b nm hc hen hsr hcl S hCo hBa hE O st trace subj fuel mB
    (hO.weaken (Nat.le_refl _) (by omega)) hF hB hs hmB

/-- **(FIN) at a pessimized shape**, from the same and (SOFT).  The fall calls the bell itself by subject, so the
oracle must know the bell: its nomm is `nm` (`hcb`) and its need is the need of the straight (`hnb`).  These two
are the only hypotheses beyond those of `cls_lawRUNP_closed_done`. -/
theorem fin_of_steps_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    FinAt (gul := gul) env.need code b nm str := by
  intro σ O st trace subj vals fuel hO hF hB hs hsp
  have hfin := S.fin
  simp only [Option.map_some, finPes] at hfin
  cases hcs : coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 with
  | none => rw [hcs] at hfin; cases hfin
  | some x =>
    obtain ⟨⟨nd, first⟩, g'⟩ := x
    rw [hcs] at hfin
    simp only [Option.bind_some] at hfin
    obtain ⟨hSoft, hneed, hrunS⟩ := hSo nd first g' hcs hfin
    have hsp' := hsp
    rw [hneed] at hsp'
    obtain ⟨m', hm'⟩ := fill_of_split whole nd subj vals HoonMap.empty hsp'
    rw [hrunS O st trace gul subj vals m' hsp' hm']
    have hS := hSoft O st trace gul subj m' hB hm'
    cases hfb : fillNeed whole S.bak.1 subj HoonMap.empty with
    | some mB =>
      rw [hfb] at hS
      rw [hS]
      exact fin_tail (gul := gul) env snd code b nm hc hen hsr hcl S hCo hBa hE O st trace subj fuel mB
        (hO.weaken (Nat.le_refl _) (by omega)) hF hB hs hfb
    | none =>
      rw [hfb] at hS
      obtain ⟨x, hx, hrun⟩ := hS
      rw [hrun]
      cases hr : nommF libT gul code fuel trace subj nm with
      | none => rw [hr] at hs; cases hs
      | some r =>
        exact (hO.soft st b nm str.need subj x trace r fuel (by omega) hcb hnb hB (hneed ▸ hx) hr).1

end Formalization.SkaModel.RunSpec
