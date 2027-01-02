import proofs.Link.Analysis.RegisterFastShape
import proofs.Link.Analysis.EvEvalLink
import proofs.Sound.Analysis.AnaEnvMap
import proofs.Total.RegFastTyped
import proofs.Link.Molds.Raw
import proofs.Link.State.Inj

/-!
# The analysis half of `+ska-poke`, one way, at the top's environment

`ska_poke_ana_runs` (`SkaPoke.lean`) stands at an `Env R` whose `registerFast` IS the gate `+register-fast`
of the pill (`RegisterFastIs`).  The top stands at `heEnv softSpotN Regs.registerFast` on the typed registrations
`Total.Regs` (`modelEnv pillSoftSpot`, `proofs/Top/FromPokeModel.lean`), whose `+register-fast` is a model that
returns on fewer inputs.  This file brings it down to that environment.  The Nock side stands
on five nouns, `Regs5` (why: the head of `proofs/Sound/Analysis/AnaEnvMap.lean`); `Regs5` carries no model, only
what the gate of the pill returned:

1. `registerFastQ`: the pill's run of the gate on five nouns, decoded back into five nouns.  It needs "every
   return of the gate on a five-tuple is `[flag five-tuple]`": `registerFast_out` plus `rt_summ`, a kernel run of the
   abstract interpreter on the battery of `+register-template` (the gate returns its `reg` or edits it, and an edit
   under axis 31 of a noun keeps its four cells);
2. `registerFastIs_regs`: `RegisterFastIs Regs5.toNoun env` at every `env` whose `registerFast` is `registerFastQ`;
3. `RegisterFastLink`, the statement (P-RF): where the model `Regs.registerFast` returns, the gate returns the
   noun of its value.  It is a hypothesis in this file and the theorem `registerFastLink` of `SkaPokeLink.lean`;
4. `envMap_five`: under (P-RF) the environment of `registerFastQ` follows the top's environment along the five
   nouns of a typed `regs` (`Regs5.of`);
5. `evFive`, the evaluator of the top's environment on five nouns, and `evRun`, the runs of the gate `+eval:ev` that it
   knows: below the pill's (`evRun_below`), and exact for `evFive` (`evRun_runs`);
6. `ska_poke_ana_top`: under (P-RF), where `Ana.skaPoke` returns at the top's environment, the trap of
   `+ska-poke` returns whatever the baking part `spRest` returns on the subject `spAfter`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana Frame FrameCall

/-! ## The shape of a return of `+register-template` -/

/-- A noun with four cells down its tail, `[a b c d e]`. -/
def Five (y : Noun) : Prop := ∃ a b c d e : Noun, y = C a (C b (C c (C d e)))

theorem five_toNoun (r : Regs5) : Five r.toNoun := ⟨r.root, r.core, r.batt, r.arms, r.new, rfl⟩

theorem gam_cell {P : Nat → Noun → Prop} {S : Noun} {a b : Ab} {h t : Noun} (ha : a.Gam P S h) (hb : b.Gam P S t) :
    (Ab.cell a b).Gam P S (C h t) := ⟨h, t, rfl, ha, hb⟩

theorem gam_cell_inv {P : Nat → Noun → Prop} {S : Noun} {a b : Ab} {n : Noun} (h : (Ab.cell a b).Gam P S n) :
    ∃ x y, n = C x y ∧ a.Gam P S x ∧ b.Gam P S y := h

theorem gam_lit {P : Nat → Noun → Prop} {S : Noun} (m : Noun) : (Ab.lit m).Gam P S m := by
  simp only [Ab.Gam]

theorem gam_unk {P : Nat → Noun → Prop} {S : Noun} (m : Noun) : Ab.unk.Gam P S m := trivial

/-- The shape `[? ? ? ? ?]`. -/
def rtFive : Ab := .cell .unk (.cell .unk (.cell .unk (.cell .unk .unk)))

/-- The core of the gate `+register-template`: its battery, the sample `[pax tem clue reg]` with a cell `pax` and
a `reg` of shape `rtFive`, any context. -/
def rtPre : Ab :=
  .cell (.lit rfRtBat) (.cell (.cell (.cell .unk .unk) (.cell .unk (.cell .unk rtFive))) .unk)

/-- The run of the abstract interpreter on the battery of `+register-template`, no call followed: every shape it
returns is below `rtFive`. -/
theorem rt_main_ok :
    (absNockS (fun _ => none) (fun _ => false) [] 1000 rtPre rfRtBat).all (fun r => le r rtFive) = true := by
  kernel_rfl

/-- **Every return of the gate `+register-template` on a `reg` with four cells has four cells.** -/
theorem rt_five (p1 p2 tem clue ctx : Noun) {reg x : Noun} (hr : Five reg)
    (he : Eval (C rfRtBat (C (C (C p1 p2) (C tem (C clue reg))) ctx)) rfRtBat x) : Five x := by
  obtain ⟨a, b, c, d, e, rfl⟩ := hr
  have hK : KOK (A 0) (fun _ => none) := fun q n h => by cases h
  have hchk : SummsOK (fun _ _ => True) (A 0) (fun _ => none) (fun _ => false) [] 1000 := fun e he => by cases he
  obtain ⟨sh, hsh, gsh⟩ := absNockS_sound hK hchk he 1000 rtPre
    (gam_cell (gam_lit _) (gam_cell (gam_cell (gam_cell (gam_unk _) (gam_unk _))
      (gam_cell (gam_unk _) (gam_cell (gam_unk _)
        (gam_cell (gam_unk _) (gam_cell (gam_unk _) (gam_cell (gam_unk _) (gam_cell (gam_unk _) (gam_unk _))))))))
      (gam_unk _)))
  have hok := List.all_eq_true.1 rt_main_ok sh hsh
  have g : rtFive.Gam (fun _ _ => True) (A 0) x := le_sound hok gsh
  obtain ⟨a1, t1, rfl, -, g⟩ := gam_cell_inv g
  obtain ⟨a2, t2, rfl, -, g⟩ := gam_cell_inv g
  obtain ⟨a3, t3, rfl, -, g⟩ := gam_cell_inv g
  obtain ⟨a4, t4, rfl, -, -⟩ := gam_cell_inv g
  exact ⟨_, _, _, _, _, rfl⟩

/-- **The assumed entry of the old run holds at `P 0 := Five`**, on a base whose `reg` has four cells. -/
theorem rt_summ (S : Noun) (hS : ∃ reg, slotAtPath S rfReg = some reg ∧ Five reg) :
    SummHolds (fun _ y => Five y) S rfRtSumm := by
  intro s f x hs hf he
  obtain ⟨reg, hreg, h5⟩ := hS
  have hf' : f = rfRtBat := hf
  subst hf'
  obtain ⟨b, t, rfl, hb, ht⟩ := gam_cell_inv hs
  have hb' : b = rfRtBat := hb
  subst hb'
  obtain ⟨sam, ctx, rfl, hsam, -⟩ := gam_cell_inv ht
  obtain ⟨pax, rest, rfl, hpax, hrest⟩ := gam_cell_inv hsam
  obtain ⟨p1, p2, rfl, -, -⟩ := gam_cell_inv hpax
  obtain ⟨tem, rest2, rfl, -, hrest2⟩ := gam_cell_inv hrest
  obtain ⟨clue, rg, rfl, -, hrg⟩ := gam_cell_inv hrest2
  have hrg' : slotAtPath S rfReg = some rg := hrg
  rw [hreg] at hrg'
  cases hrg'
  exact ⟨.pr 0, List.mem_singleton_self _, rt_five p1 p2 tem clue ctx h5 he⟩

/-! ## The pill's run on `Regs` -/

/-- **Every return of the pill's `+register-fast` on the noun of a `Regs` is `[flag regs]`.** -/
theorem registerFast_five {h f : Sock} {r : Regs5} {x : Noun} (hx : regFastRun h f r.toNoun = some x) :
    ∃ p : Bool × Regs5, x = C (flag p.1) p.2.toNoun := by
  obtain ⟨b, e | ⟨y, e, a, b', c, d, e', rfl⟩⟩ := registerFast_out (P := fun _ y => Five y)
    (rt_summ _ ⟨r.toNoun, by simp [rfReg, slotAtPath], five_toNoun r⟩) hx
  · exact ⟨(b, r), e⟩
  · exact ⟨(b, ⟨a, b', c, d, e'⟩), e⟩

/-- `+register-fast` on `Regs`: the pill's run of the gate, decoded. -/
noncomputable def registerFastQ (h f : Sock) (r : Regs5) : Option (Bool × Regs5) := by
  classical
  exact if hx : ∃ p : Bool × Regs5, regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) then
    some (Classical.choose hx) else none

/-- **`RegisterFastIs` on `Regs`** for every environment whose `registerFast` is the pill's decoded run, with no
hypothesis left. -/
theorem registerFastIs_regs (env : Env Regs5) (he : env.registerFast = registerFastQ) :
    RegisterFastIs Regs5.toNoun env := by
  intro h f r
  rw [he]
  show regFastRun h f r.toNoun = _
  cases e : regFastRun h f r.toNoun with
  | none =>
    have hn : ¬ ∃ p : Bool × Regs5, regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) := by
      rintro ⟨p, hp⟩; rw [e] at hp; cases hp
    simp only [registerFastQ, dite_eq_right hn, Option.map_none]
  | some x =>
    obtain ⟨p, rfl⟩ := registerFast_five e
    have hp : ∃ p : Bool × Regs5, regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) := ⟨p, e⟩
    simp only [registerFastQ, dite_eq_left hp, Option.map_some]
    exact e.symm.trans (Classical.choose_spec hp)

/-! ## The link of `+register-fast` as a statement, and the comparison of the two environments -/

/-- **The link of `+register-fast`**: where the model `Total.Regs.registerFast` returns, the gate
`+register-fast` of the pill returns the noun of its value.  It is the theorem `registerFast_link` of
`proofs/Link/State/RegisterFastPays.lean`. -/
def _root_.Formalization.Link.RegisterFastLink : Prop :=
  ∀ (h f : Sock) (r : Total.Regs) (p : Bool × Total.Regs), Total.Regs.registerFast h f r = some p →
    nock (C register_fast.battery (C (C h.toNoun (C f.toNoun r.toNoun)) ana)) register_fast.battery
      = some (C (flag p.1) p.2.toNoun)

theorem regs_flag_inj {a b : Bool} (h : flag a = flag b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [flag] at h)

theorem regsNoun_inj {r r' : Regs5} (h : r.toNoun = r'.toNoun) : r = r' := by
  cases r; cases r'
  simp only [Regs5.toNoun, Noun.cell.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Under (P-RF) the pill's decoded run returns wherever the model does, the five nouns of its value. -/
theorem rfLe_of_pays (hp : Link.RegisterFastLink) (h f : Sock) (r : Total.Regs) (p : Bool × Total.Regs)
    (e : Total.Regs.registerFast h f r = some p) :
    registerFastQ h f (Regs5.of r) = some (p.1, Regs5.of p.2) := by
  have e' : regFastRun h f (Regs5.of r).toNoun = some (C (flag p.1) (Regs5.of p.2).toNoun) := hp h f r p e
  have hx : ∃ q : Bool × Regs5, regFastRun h f (Regs5.of r).toNoun = some (C (flag q.1) q.2.toNoun) :=
    ⟨(p.1, Regs5.of p.2), e'⟩
  have hs : regFastRun h f (Regs5.of r).toNoun
      = some (C (flag (Classical.choose hx).1) (Classical.choose hx).2.toNoun) := Classical.choose_spec hx
  have e2 := e'.symm.trans hs
  simp only [Option.some.injEq, Noun.cell.injEq] at e2
  have hq : Classical.choose hx = (p.1, Regs5.of p.2) :=
    Prod.ext (regs_flag_inj e2.1.symm) (regsNoun_inj (by simpa only [Regs5.toNoun, Noun.cell.injEq] using e2.2.symm))
  simp only [registerFastQ, dite_eq_left hx, hq]

/-! ## `+eval:ev` on five nouns -/

theorem listNoun_newNoun_inj : ∀ {a b : List (Total.Pax × Total.Tem × Noun)},
    listNoun Total.newNoun a = listNoun Total.newNoun b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listNoun] at h
  | _ :: _, [], h => by simp [listNoun] at h
  | (p, t, n) :: a, (p', t', n') :: b, h => by
    simp only [listNoun, Total.newNoun, Noun.cell.injEq] at h
    obtain ⟨⟨h1, h2, rfl⟩, h3⟩ := h
    rw [Total.Pax.toNoun_inj_iff.1 h1, Total.Tem.toNoun_inj_iff.1 h2, listNoun_newNoun_inj h3]

/-- Typed registrations are fixed by their five nouns. -/
theorem Regs5.of_inj {r r' : Total.Regs} (h : Regs5.of r = Regs5.of r') : r = r' := by
  have hj : ∀ {κ ν : Type} [TKey κ] [TKey ν] {a b : FinMap κ (FinMap ν Unit)}, a.jugNoun = b.jugNoun → a = b :=
    fun h => Link.State.toNoun_inj' (fun _ _ h => Link.State.setNoun_inj h) h
  cases r; cases r'
  simp only [Regs5.of, Regs5.mk.injEq] at h
  rw [hj h.1, hj h.2.1, hj h.2.2.1, hj h.2.2.2.1, listNoun_newNoun_inj h.2.2.2.2]

/-- The evaluator on five nouns: that of the typed registrations whose five nouns they are, and nothing where they are
of none. -/
noncomputable def evFive (ev : EvCall Total.Regs → Option EvEnd) (c : EvCall Regs5) : Option EvEnd := by
  classical
  exact if h : ∃ r, Regs5.of r = c.reg then ev { c with reg := Classical.choose h } else none

theorem evFive_of (ev : EvCall Total.Regs → Option EvEnd) (c : EvCall Total.Regs) :
    evFive ev { c with reg := Regs5.of c.reg } = ev c := by
  have h : ∃ r, Regs5.of r = Regs5.of c.reg := ⟨_, rfl⟩
  unfold evFive
  rw [dite_eq_left h]
  show ev { c with reg := Classical.choose h } = ev c
  rw [Regs5.of_inj (Classical.choose_spec h)]

theorem evFive_some {ev : EvCall Total.Regs → Option EvEnd} {c : EvCall Regs5} {e : EvEnd} (h : evFive ev c = some e) :
    ∃ r, Regs5.of r = c.reg ∧ ev { c with reg := r } = some e := by
  unfold evFive at h
  split at h
  · rename_i hx; exact ⟨_, Classical.choose_spec hx, h⟩
  · cases h

theorem evFive_sound (c : EvCall Regs5) (e : EvEnd) (hv : c.suk ≠ Sock.void)
    (h : evFive Total.evalM c = some e) : EvOK ⟨c.suk, c.src⟩ c.fol e := by
  obtain ⟨r, -, h⟩ := evFive_some h
  exact Total.evalM_sound _ e hv h

theorem evGate_inj {q q' : EvCall Regs5} (h : evGate Regs5.toNoun q = evGate Regs5.toNoun q') : q = q' := by
  cases q; cases q'
  simp only [evGate, Noun.cell.injEq, Noun.atom.injEq, true_and, and_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := h
  rw [h1, h2, regs_flag_inj h3, sock_toNoun_inj h4, regsNoun_inj h5, regs_flag_inj h6, h7, cape_toNoun_inj h8]

theorem evGate_five {c : EvCall Regs5} {r : Total.Regs} (h : Regs5.of r = c.reg) :
    evGate Regs5.toNoun c = evGate Total.Regs.toNoun { c with reg := r } := by
  cases c; cases h; rfl

/-- The runs of the gate `+eval:ev` that the evaluator `ev` knows. -/
noncomputable def evRun (ev : EvCall Total.Regs → Option EvEnd) (s : Noun) : Option Noun := by
  classical
  exact if h : ∃ q : EvCall Regs5, s = evGate Regs5.toNoun q then (evFive ev (Classical.choose h)).map EvEnd.toNoun
    else none

/-- Under `evRun` the gate computes the evaluator exactly. -/
theorem evRun_runs (ev : EvCall Total.Regs → Option EvEnd) : EvRuns (fun s _ => evRun ev s) Regs5.toNoun (evFive ev) := by
  intro q
  have h : ∃ q' : EvCall Regs5, evGate Regs5.toNoun q = evGate Regs5.toNoun q' := ⟨q, rfl⟩
  show evRun ev _ = _
  unfold evRun
  rw [dite_eq_left h, ← evGate_inj (Classical.choose_spec h)]

/-- What `evRun` returns, the pill returns. -/
theorem evRun_below {ev : EvCall Total.Regs → Option EvEnd} (hl : EvLink ev) (s : Noun) :
    Below? (evRun ev s) (nock s evEvalBat) := by
  intro x hx
  unfold evRun at hx
  split at hx
  · rename_i h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨r, hr, he⟩ := evFive_some he
    have hg := ev_eval_gate hl _ e he
    rw [Classical.choose_spec h, evGate_five hr]
    exact hg
  · cases hx

/-- **The environment of the pill's decoded run follows the top's environment along `Regs5.of`**, under (P-RF). -/
theorem envMap_five (hp : Link.RegisterFastLink) :
    EnvMap Regs5.of (heEnv Link.softSpotN Total.Regs.registerFast Total.evalM Total.evalM_sound)
      (heEnv Link.softSpotN registerFastQ (evFive Total.evalM) evFive_sound) where
  mug := rfl
  he := rfl
  softSpot := rfl
  threshold := rfl
  eva := rfl
  registerFast := fun h f r p e => rfLe_of_pays hp h f r p e
  ev := fun c => evFive_of _ c

/-! ## `+soft-spot`: `softSpotN` and `softSpotF` are the same function -/

theorem atomListN_eq : ∀ n : Noun, Link.atomListN n = atomList n
  | Noun.atom 0 => rfl
  | Noun.atom (_ + 1) => rfl
  | Noun.cell (Noun.cell _ _) _ => rfl
  | Noun.cell (Noun.atom _) t => by simp only [Link.atomListN, atomList, atomListN_eq t]

theorem pintShapeN_eq (n : Noun) : Link.pintShapeN n = pintShape n := by
  first
  | rfl
  | (rcases n with _ | ⟨(_ | ⟨(_ | ⟨_, _⟩), (_ | ⟨_, _⟩)⟩), (_ | ⟨(_ | ⟨_, _⟩), (_ | ⟨_, _⟩)⟩)⟩ <;> rfl)

theorem softSpotN_eq : Link.softSpotN = softSpotF := by
  funext n
  cases n with
  | atom _ => rfl
  | cell h t => simp only [Link.softSpotN, softSpotF, pintShapeN_eq, atomListN_eq]

/-! ## The analysis half at the top's environment -/

/-- **The analysis half of `+ska-poke`, one way, at the top's environment** `heEnv softSpotN Regs.registerFast`
(this is `modelEnv pillSoftSpot` by `rfl`), under (P-RF): where `Ana.skaPoke` returns `r` at fuel `n` on registrations
with an empty `new`, `+ska-callgraph` returns a graph `gr`, and the trap of `+ska-poke` (on the core of the gate
with the sample `[root-identity [lon hot]]`, `lon = [[root core batt arms jRest] [memo lonRest]]`) returns
whatever the baking part `spRest` returns on the subject `spAfter` built from `gr` and `r`. -/
theorem ska_poke_ana_top (hp : Link.RegisterFastLink) (root : Ident) (memo : Memo FinMap) (reg : Total.Regs)
    (jRest lonRest : Noun) (hnew : reg.new = []) (n : Nat) (r)
    (hr : Ana.skaPoke (heEnv Link.softSpotN Total.Regs.registerFast Total.evalM Total.evalM_sound) n root memo reg = some r) :
    ∃ gr, Ana.skaCallgraph (heEnv Link.softSpotN Total.Regs.registerFast Total.evalM Total.evalM_sound) n root memo reg = some gr ∧
      ∀ y, nock (spAfter Total.Regs.toNoun root reg.root.jugNoun reg.core.jugNoun reg.batt.jugNoun reg.arms.jugNoun
            jRest lonRest (C (A 0) (A 200000)) gr r) spRest = some y →
        nock (spT0 ana root reg.root.jugNoun reg.core.jugNoun reg.batt.jugNoun reg.arms.jugNoun jRest (memoNoun memo)
          lonRest (C (A 0) (A 200000))) spX = some y := by
  have hm := envMap_five hp
  have hr' := hr
  unfold Ana.skaPoke at hr'
  obtain ⟨gr, hgr, -⟩ := Option.bind_eq_some_iff.1 hr'
  refine ⟨gr, hgr, fun y hy => ?_⟩
  exact ska_poke_ana_runs (evRun Total.evalM) (evRun_below Link.evalM_link) Regs5.toNoun
    (heEnv Link.softSpotN registerFastQ (evFive Total.evalM) evFive_sound)
    rfl rfl rfl softSpotN_eq (registerFastIs_regs _ rfl) (evRun_runs Total.evalM) root memo (Regs5.of reg) reg.root.jugNoun
    reg.core.jugNoun reg.batt.jugNoun reg.arms.jugNoun jRest lonRest
    (by simp only [Regs5.toNoun, Regs5.of, hnew]; rfl)
    (skaCallgraph_map hm n root memo reg gr hgr) (skaPoke_map hm n root memo reg r hr) hy

end Compiler
end Formalization
