import lemmas.Compiler.RegisterFastShape
import lemmas.Ska.AnaEnvLe
import lemmas.Link.Mold.Raw

/-!
# The analysis half of `+ska-poke`, one way, at the top's environment (track ANA, 2026-12-24)

The old tree's `ska_poke_ana_iff` is an equivalence at an `Env R` whose `registerFast` IS the gate `+register-fast`
of the pill (`RegisterFastIs`).  The top stands at `heEnv softSpotN registerFastN` on `R := Total.Regs`
(`envTop softSpotP`, `lemmas/Top/GapTop.lean`), whose `registerFastN` is a model that returns on fewer inputs.
This file brings the equivalence down to that environment, one way:

1. `registerFastQ`: the pill's run of the gate on the noun of a `Regs`, decoded back into `Regs`.  It needs
   "every return of the gate on a five-tuple is `[flag five-tuple]`": `registerFast_out` of the old tree plus
   `rt_summ`, a kernel run of the abstract interpreter on the battery of `+register-template` (the gate returns
   its `reg` or edits it, and an edit under axis 31 of a noun keeps its four cells);
2. `registerFastIs_regs`: `RegisterFastIs Regs.toNoun env` at every `env` whose `registerFast` is `registerFastQ`;
3. `RegFastPays`, THE NAMED PREMISE (P-RF): where the model `registerFastN` returns, the gate returns its noun.
   Not proved here (the link of the arm `+register-fast` is track k25's);
4. `ska_poke_ana_top`: under (P-RF), where `Ana.skaPoke` returns at the top's environment, the trap of
   `+ska-poke` returns whatever the baking part `spRest` returns on the subject `spAfter`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana Frame FrameCall

/-! ## The shape of a return of `+register-template` -/

/-- A noun with four cells down its tail, `[a b c d e]`. -/
def Five (y : Noun) : Prop := ∃ a b c d e : Noun, y = C a (C b (C c (C d e)))

theorem five_toNoun (r : Total.Regs) : Five r.toNoun := ⟨r.root, r.core, r.batt, r.arms, r.new, rfl⟩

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
theorem registerFast_five {h f : Sock} {r : Total.Regs} {x : Noun} (hx : regFastRun h f r.toNoun = some x) :
    ∃ p : Bool × Total.Regs, x = C (flag p.1) p.2.toNoun := by
  obtain ⟨b, e | ⟨y, e, a, b', c, d, e', rfl⟩⟩ := registerFast_out (P := fun _ y => Five y)
    (rt_summ _ ⟨r.toNoun, by simp [rfReg, slotAtPath], five_toNoun r⟩) hx
  · exact ⟨(b, r), e⟩
  · exact ⟨(b, ⟨a, b', c, d, e'⟩), e⟩

/-- `+register-fast` on `Regs`: the pill's run of the gate, decoded. -/
noncomputable def registerFastQ (h f : Sock) (r : Total.Regs) : Option (Bool × Total.Regs) := by
  classical
  exact if hx : ∃ p : Bool × Total.Regs, regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) then
    some (Classical.choose hx) else none

/-- **`RegisterFastIs` on `Regs`** for every environment whose `registerFast` is the pill's decoded run, with no
hypothesis left. -/
theorem registerFastIs_regs (env : Env Total.Regs) (he : env.registerFast = registerFastQ) :
    RegisterFastIs Total.Regs.toNoun env := by
  intro h f r
  rw [he]
  show regFastRun h f r.toNoun = _
  cases e : regFastRun h f r.toNoun with
  | none =>
    have hn : ¬ ∃ p : Bool × Total.Regs, regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) := by
      rintro ⟨p, hp⟩; rw [e] at hp; cases hp
    simp only [registerFastQ, dif_neg hn, Option.map_none]
  | some x =>
    obtain ⟨p, rfl⟩ := registerFast_five e
    have hp : ∃ p : Bool × Total.Regs, regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) := ⟨p, e⟩
    simp only [registerFastQ, dif_pos hp, Option.map_some]
    exact e.symm.trans (Classical.choose_spec hp)

/-! ## The named premise (P-RF) and the comparison of the two environments -/

/-- **(P-RF), a premise, not proved here**: where the model `Total.registerFastN` returns, the gate
`+register-fast` of the pill returns the noun of its value.  The refutation attempt by hand-built values is
`S/ana/REFUTE-PRF.md` (by reading; none found).  Owner of the proof: the link of the arm (track k25). -/
def RegFastPays : Prop :=
  ∀ (h f : Sock) (r : Total.Regs) (p : Bool × Total.Regs), Total.registerFastN h f r = some p →
    nock (C register_fast.battery (C (C h.toNoun (C f.toNoun r.toNoun)) ana)) register_fast.battery
      = some (C (flag p.1) p.2.toNoun)

theorem regs_flag_inj {a b : Bool} (h : flag a = flag b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [flag] at h)

theorem regsNoun_inj {r r' : Total.Regs} (h : r.toNoun = r'.toNoun) : r = r' := by
  cases r; cases r'
  simp only [Total.Regs.toNoun, Noun.cell.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Under (P-RF) the pill's decoded run returns wherever the model does, the same value. -/
theorem rfLe_of_pays (hp : RegFastPays) : RfLe Total.registerFastN registerFastQ := by
  intro h f r p e
  have e' : regFastRun h f r.toNoun = some (C (flag p.1) p.2.toNoun) := hp h f r p e
  have hx : ∃ q : Bool × Total.Regs, regFastRun h f r.toNoun = some (C (flag q.1) q.2.toNoun) := ⟨p, e'⟩
  have hs : regFastRun h f r.toNoun
      = some (C (flag (Classical.choose hx).1) (Classical.choose hx).2.toNoun) := Classical.choose_spec hx
  have e2 := e'.symm.trans hs
  simp only [Option.some.injEq, Noun.cell.injEq] at e2
  have hq : Classical.choose hx = p := Prod.ext (regs_flag_inj e2.1.symm) (regsNoun_inj e2.2.symm)
  simp only [registerFastQ, dif_pos hx, hq]

/-! ## `+soft-spot`: the twin of the current line is the old tree's model -/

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

/-- **The analysis half of `+ska-poke`, one way, at the top's environment** `heEnv softSpotN registerFastN`
(this is `envTop softSpotP` by `rfl`), under (P-RF): where `Ana.skaPoke` returns `r` at fuel `n` on registrations
with an empty `new`, `+ska-callgraph` returns a graph `gr`, and the trap of `+ska-poke` (on the core of the gate
with the sample `[root-identity [lon hot]]`, `lon = [[root core batt arms jRest] [memo lonRest]]`) returns
whatever the baking part `spRest` returns on the subject `spAfter` built from `gr` and `r`. -/
theorem ska_poke_ana_top (hp : RegFastPays) (root : Ident) (memo : Memo FinMap) (reg : Total.Regs)
    (jRest lonRest hotN : Noun) (hnew : reg.new = A 0) (n : Nat) (r)
    (hr : Ana.skaPoke (heEnv Link.softSpotN Total.registerFastN) n root memo reg = some r) :
    ∃ gr, Ana.skaCallgraph (heEnv Link.softSpotN Total.registerFastN) n root memo reg = some gr ∧
      ∀ y, nock (spAfter Total.Regs.toNoun root reg.root reg.core reg.batt reg.arms jRest lonRest hotN gr r) spRest
          = some y →
        nock (spT0 ana root reg.root reg.core reg.batt reg.arms jRest (memoNoun memo) lonRest hotN) spX = some y := by
  have hle : RfLe (heEnv Link.softSpotN Total.registerFastN).registerFast registerFastQ := rfLe_of_pays hp
  have hr' := hr
  unfold Ana.skaPoke at hr'
  obtain ⟨gr, hgr, -⟩ := Option.bind_eq_some_iff.1 hr'
  refine ⟨gr, hgr, fun y hy => ?_⟩
  exact (ska_poke_ana_iff Total.Regs.toNoun ((heEnv Link.softSpotN Total.registerFastN).withRf registerFastQ)
    rfl rfl softSpotN_eq (registerFastIs_regs _ rfl) root memo reg reg.root reg.core reg.batt reg.arms
    jRest lonRest hotN (by simp only [Total.Regs.toNoun, hnew]) y).2
    ⟨n, gr, r, skaCallgraph_rfLe _ hle n root memo reg gr hgr, skaPoke_rfLe _ hle n root memo reg r hr, hy⟩

end Compiler
end Formalization

#print axioms Formalization.Compiler.rt_five
#print axioms Formalization.Compiler.registerFastIs_regs
#print axioms Formalization.Compiler.rfLe_of_pays
#print axioms Formalization.Compiler.ska_poke_ana_top
