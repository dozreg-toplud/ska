import lemmas.Ska.CondFam
import lemmas.Ska.RawInvCLKUJump
import lemmas.Ska.RunFamProd
import lemmas.Ska.DownParVRunSame

/-!
# Steps of `CondFam` proved as lemmas (track U14)

`CondStepOpen` (`Ska/CondFamRun.lean`) asks the fields of `KUStepsGS` at `CondFam g0 rid laz0`.  Track U13 showed it
FALSE as quantified at `collapse` (its atom register read before it is defined) and at `same` (a standalone `+proxy`
is in the neutral class); both are calculus changes (C11).  Here are the fields this track proves.  Track U14 stated
them at the product with `DI`; track U15 at `CondFam` alone, whose side clauses `rg` and `jf` (the jump part of `DI`:
`RG`, so `drop = false`, `LabLt` and the jump bound `JB`; every goal's jump fits) are read at EACH step and kept:

* **the reason after a step** (`CondWhy.step`): a step that keeps every old label's parameters and end (`SameAt`) from
  a state under `JB` keeps "no entry of `laz0` reaches `o`" at every old label (`noReach_step`, from `rFrom_below`)
  and makes no new label reached (so a reason at a label the step made, `NewWhy`, is one: `NewWhy.why`); a mark, a
  definition, a register of the stack's trees then go over one by one;
* **the neutral steps that write no `cond` entry** (`condFam_neutral`, aim 2): `NC` and `KC` (C11's class of `same`,
  U13 7.2 item 4): `cond` is kept, the old blocks keep their parameters (`FreshNJ`) and get ops only in front
  (`bodyKeep_ofSim`), so every old definition stays one at its label (`defAt_keep`);
* **`brn`** (`condFam_brn`, aim 1): the test's block at a goal with no tree (`gTree G = []`: `%pick`, the only goal
  the fork path emits it at): the mark `rc` becomes the root of the new top's tree at the new label, and the riders'
  roots move there.  As `KUStepsGS.brn` is quantified (every `G`) it is FALSE: at a `%next` goal the old top's tree is
  dropped, and with it the reason of an entry whose definition is only a register of that tree (section 7 of the
  report, C11's ask: `brn` at `%pick`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## Definitions at kept blocks -/

/-- A definition at a label whose block is unchanged. -/
theorem defSite_of_get {bl bl' : Map Blob} {r o : Nat} (hg : HoonMap.get bl' o = HoonMap.get bl o) :
    ∀ {i : Option Nat}, DefSite bl r (o, i) → DefSite bl' r (o, i)
  | none, h => by simp only [DefSite, hg] at h ⊢; exact h
  | some _, h => by simp only [DefSite, hg] at h ⊢; exact h

/-- **A definition at a block that keeps its parameters and gets ops only in front** stays one there (track U14;
its index moves). -/
theorem defAt_keep {bl bl' : Map Blob} {r o : Nat} {b b' : Blob} (hb : HoonMap.get bl o = some b)
    (hb' : HoonMap.get bl' o = some b') (hp : b'.par = b.par) (hbd : ∃ pre, b'.body = pre ++ b.body)
    (h : ∃ i, DefSite bl r (o, i)) : ∃ i, DefSite bl' r (o, i) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨b1, h1, hm⟩ := defSite_mem hi
  rw [hb] at h1
  cases h1
  obtain ⟨pre, hpre⟩ := hbd
  have hm' : r ∈ blockDefs b' := by
    rcases mem_blockDefs.mp hm with hm | hm
    · exact mem_blockDefs.mpr (Or.inl (by rw [hp]; exact hm))
    · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp hm
      exact mem_blockDefs.mpr (Or.inr (mem_defsOf.mpr ⟨op, by rw [hpre]; exact List.mem_append_right _ hop, hd⟩))
  obtain ⟨⟨o', i'⟩, hs1, hs⟩ := defSite_of_mem hb' hm'
  cases hs1
  exact ⟨i', hs⟩

/-! ## The reason after a step -/

section Why
variable {g0 : Comp.Gen Map} {laz0 : Lazy S}

/-- **A reason at a label the step made** (track U14): `df` defined at, or a register of the stack's trees at, a
label from the old `bo` on. -/
def NewWhy (g g' : Comp.Gen Map) (Gs : List (GEl S (List Nat))) (df : Nat) : Prop :=
  ∃ o, g.bo ≤ o ∧ (∃ b, HoonMap.get g'.blocks o = some b) ∧ ((∃ i, DefSite g'.blocks df (o, i)) ∨ df ∈ elsV Gs o)

/-- **No entry of the goal tree reaches a label after a step that keeps the old blocks' ends** (track U14): from a
state under the jump bound past the run's start, at a label from the old `bo` on, or one no entry reached before. -/
theorem noReach_step {g g' : Comp.Gen Map} {o : Nat} (hz : LabsLt laz0 g0.bo) (hb : g0.bo ≤ g.bo) (hj : JB g)
    (hs : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks)
    (ho : g.bo ≤ o ∨ ∀ e ∈ Labs (entries laz0), ¬ RFrom g.blocks e o) :
    ∀ e ∈ Labs (entries laz0), ¬ RFrom g'.blocks e o := fun e he hr => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hr', hlt⟩ := rFrom_below (hj.keep hs) hs hr (Nat.lt_of_lt_of_le (hz p hp) hb)
  rcases ho with ho | ho
  · omega
  · exact ho _ he hr'

/-- **A label the run made stays one after a step that keeps the old blocks' ends** (track CU9; the pick clause's
step), and a label the step made, with a block, is one. -/
theorem RunLab.step {g g' : Comp.Gen Map} {t : Nat} (hz : LabsLt laz0 g0.bo) (hb : g0.bo ≤ g.bo) (hl : LabLt g)
    (hj : JB g) (hs : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks)
    (h : RunLab g0 laz0 g.blocks t ∨ (g.bo ≤ t ∧ ∃ b, HoonMap.get g'.blocks t = some b)) :
    RunLab g0 laz0 g'.blocks t := by
  rcases h with ⟨h1, ⟨b0, hb0⟩, h3⟩ | ⟨h1, h2⟩
  · exact ⟨h1, (let ⟨b', hb', _⟩ := (hs t (hl t b0 hb0)).1 b0 hb0; ⟨b', hb'⟩), noReach_step hz hb hj hs (Or.inr h3)⟩
  · exact ⟨Nat.le_trans hb h1, h2, noReach_step hz hb hj hs (Or.inl h1)⟩

/-- `NewWhy` is a reason (track U14).  Track CU8: a register of the stack's trees is one the run made (`hre`). -/
theorem NewWhy.why {g : Comp.Gen Map} {s' : GenSf Map} {Gs : List (GEl S (List Nat))} {df : Nat}
    (h : NewWhy g s'.g Gs df) (hz : LabsLt laz0 g0.bo) (hb : g0.bo ≤ g.bo) (hj : JB g)
    (hs : ∀ k, k < g.bo → SameAt k g.blocks s'.g.blocks) (hre : (∃ o, df ∈ elsV Gs o) → g0.re ≤ df) :
    CondWhy g0 laz0 Gs s' df := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact Or.inl ⟨o, Nat.le_trans hb h1, h2, noReach_step hz hb hj hs (Or.inl h1), h3.imp id fun h => ⟨hre ⟨o, h⟩, h⟩⟩

/-- **An orphan after a step** (track CU2), from the step's count at the definitions and the req potential (`defD`,
`reqPot`; the calculus' `kurT` count at one register): the step's input registers `ri` are registers of the stack's
trees, a register of the new stack's trees is one of the step's results `ro` or of the old stack's trees.  One lemma
for every step: an orphan is below `re`, counts zero before, so it counts zero after. -/
theorem Orph.keep {s s' : GenSf Map} {ri ro : List Nat} {Gs Gs' : List (GEl S (List Nat))} {df : Nat}
    (h : Orph Gs s.g.blocks s.g.re (fun _ => reqPot s.soft) df) (hre : s.g.re ≤ s'.g.re)
    (hc : defD s'.g df + (reqPot s'.soft).count df + ro.count df ≤
      defD s.g df + (reqPot s.soft).count df + ri.count df + fr s.g.re s'.g.re df)
    (hri : ∀ y ∈ ri, ∃ z, y ∈ elsV Gs z) (hro : ∀ z, df ∈ elsV Gs' z → df ∈ ro ∨ ∃ z', df ∈ elsV Gs z') :
    Orph Gs' s'.g.blocks s'.g.re (fun _ => reqPot s'.soft) df := by
  obtain ⟨hlt, hnd, hx⟩ := h
  have h0 := defD_zero.mpr hnd
  have h1 : (reqPot s.soft).count df = 0 := List.count_eq_zero.mpr (hx 0).2
  have h2 : ri.count df = 0 := List.count_eq_zero.mpr fun hm => let ⟨z, hz⟩ := hri df hm; (hx z).1 hz
  have hf : fr s.g.re s'.g.re df = 0 := by unfold fr; rw [if_neg (by omega)]
  refine ⟨Nat.lt_of_lt_of_le hlt hre, defD_zero.mp (by omega), fun x => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · rcases hro x hm with h | ⟨z', h⟩
    · have := List.count_pos_iff.mpr h; omega
    · exact (hx z').1 h
  · have hm' : df ∈ reqPot s'.soft := hm
    have := List.count_pos_iff.mpr hm'; omega

/-- **An orphan after a step of `CM`** (track CU2): `Orph.keep` at a lifted step, whose soft map is the old one, from
the step's count at `defD`. -/
theorem Orph.keepG {s s' : GenSf Map} {ri ro : List Nat} {Gs Gs' : List (GEl S (List Nat))} {df : Nat}
    (h : Orph Gs s.g.blocks s.g.re (fun _ => reqPot s.soft) df) (hre : s.g.re ≤ s'.g.re) (hsf : s'.soft = s.soft)
    (hc : defD s'.g df + ro.count df ≤ defD s.g df + ri.count df + fr s.g.re s'.g.re df)
    (hri : ∀ y ∈ ri, ∃ z, y ∈ elsV Gs z) (hro : ∀ z, df ∈ elsV Gs' z → df ∈ ro ∨ ∃ z', df ∈ elsV Gs z') :
    Orph Gs' s'.g.blocks s'.g.re (fun _ => reqPot s'.soft) df :=
  h.keep hre (by rw [hsf]; omega) hri hro

/-- **The run's own neutral steps define no old register** (track CU2): each of the six steps of `SameStep` keeps
the blocks, or (`doneBlocks`) emits blocks that define fresh registers only (its count at `defD`). -/
theorem sameStep_noDef {α : Type} {m : CM Map α} (h : SameStep m) {g : Comp.Gen Map} {x : α} {g' : Comp.Gen Map}
    (e : m g = some (x, g')) {y : Nat} (hy : y < g.re) (hd : ¬ Defd g.blocks y) : ¬ Defd g'.blocks y := by
  have key : ∀ {ri : List Nat} {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat},
      kurT id (fun _ => True) (fun _ => True) ri m Q ro defD → ri.count y = 0 → ¬ Defd g'.blocks y := by
    intro ri Q ro k h0
    have hc := (k g x g' trivial e).2.2.1 y
    have hf : fr g.re g'.re y = 0 := by unfold fr; rw [if_neg (by omega)]
    have hz := defD_zero.mpr hd
    simp only [id_eq, List.count_nil] at hc
    exact defD_zero.mp (by omega)
  cases h with
  | ofRe => exact key (dAx_defD.re' []) rfl
  | ofIdM => cases e; exact hd
  | ofGetCond => cases e; exact hd
  | ofSetTag o region => exact key (dAx_defD.setTag o region) rfl
  | ofNeedOrd ord =>
    obtain ⟨⟨k, rfl⟩, -⟩ := needOrdAllocRegs_spec ord g g' x e
    exact hd
  | ofDoneBlocks => exact key dAx_defD.doneBlocks rfl

/-- **A reason after a step that keeps the old blocks' parameters and ends** (track U14), from a state under the jump
bound past the run's start: each definition at an old label stays one there (`hd`), each register of the stack's trees at an old label is defined there after, still
one, or has a reason at a new label (`hv`).  Track CU2: an orphan stays one, or has a reason at a new label (`ho`). -/
theorem CondWhy.step {s s' : GenSf Map} {Gs Gs' : List (GEl S (List Nat))} {df : Nat}
    (h : CondWhy g0 laz0 Gs s df) (hz : LabsLt laz0 g0.bo) (hb : g0.bo ≤ s.g.bo) (hl : LabLt s.g) (hj : JB s.g)
    (hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks s'.g.blocks)
    (hd : ∀ o, o < s.g.bo → (∃ i, DefSite s.g.blocks df (o, i)) → ∃ i, DefSite s'.g.blocks df (o, i))
    (hv : ∀ o, o < s.g.bo → (∃ b, HoonMap.get s'.g.blocks o = some b) → df ∈ elsV Gs o →
      (∃ i, DefSite s'.g.blocks df (o, i)) ∨ df ∈ elsV Gs' o ∨ NewWhy s.g s'.g Gs' df)
    (ho : g0.re ≤ df → Orph Gs s.g.blocks s.g.re (fun _ => reqPot s.soft) df →
      Orph Gs' s'.g.blocks s'.g.re (fun _ => reqPot s'.soft) df ∨ NewWhy s.g s'.g Gs' df) :
    CondWhy g0 laz0 Gs' s' df := by
  rcases h with ⟨o, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · have hn := noReach_step hz hb hj hs (Or.inr h3)
    obtain ⟨b0, hb0⟩ := h2
    have h2 : o < s.g.bo := hl o b0 hb0
    have h2' : ∃ b, HoonMap.get s'.g.blocks o = some b := let ⟨b', hb', _⟩ := (hs o h2).1 b0 hb0; ⟨b', hb'⟩
    rcases h4 with h4 | ⟨h4r, h4⟩
    · exact Or.inl ⟨o, h1, h2', hn, Or.inl (hd o h2 h4)⟩
    · rcases hv o h2 h2' h4 with x | x | x
      · exact Or.inl ⟨o, h1, h2', hn, Or.inl x⟩
      · exact Or.inl ⟨o, h1, h2', hn, Or.inr ⟨h4r, x⟩⟩
      · exact x.why hz hb hj hs fun _ => h4r
  · rcases ho h1 h2 with x | x
    · exact Or.inr ⟨h1, x⟩
    · exact x.why hz hb hj hs fun _ => h1

end Why

/-! ## The steps -/

section Steps
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **The pick clause after a step that keeps the old blocks' ends** (track CU9): a target of a `%pick` goal of the
new stack is one of the old stack's, or a label the step made that has a block. -/
theorem CondFam.pkS {Gs Gs' : List (GEl S (List Nat))} {s : GenSf Map} {g' : Comp.Gen Map}
    (hc : CondFam g0 rid laz0 Gs s) (hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks)
    (hp : ∀ e' ∈ Gs', ∀ t ∈ pickTs e'.1,
      (∃ e ∈ Gs, t ∈ pickTs e.1) ∨ (s.g.bo ≤ t ∧ ∃ b, HoonMap.get g'.blocks t = some b)) :
    ∀ e' ∈ Gs', ∀ t ∈ pickTs e'.1, RunLab g0 laz0 g'.blocks t := fun e' he' t ht =>
  RunLab.step hc.lz hc.bo hc.rg.lab hc.rg.jb hs ((hp e' he' t ht).imp (fun ⟨e, he, h⟩ => hc.pk e he t h) id)

/-- The pick clause at the same stack after such a step. -/
theorem CondFam.pkK {Gs : List (GEl S (List Nat))} {s : GenSf Map} {g' : Comp.Gen Map}
    (hc : CondFam g0 rid laz0 Gs s) (hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks) :
    ∀ e ∈ Gs, ∀ t ∈ pickTs e.1, RunLab g0 laz0 g'.blocks t :=
  hc.pkS hs fun e he t ht => Or.inl ⟨e, he, ht⟩

/-- The `%pick` targets of a stack whose top changed to an element with no new one. -/
theorem pickTs_top {e e' : GEl S (List Nat)} {Gs : List (GEl S (List Nat))}
    (h : ∀ t ∈ pickTs e'.1, t ∈ pickTs e.1) :
    ∀ x ∈ e' :: Gs, ∀ t ∈ pickTs x.1, ∃ y ∈ e :: Gs, t ∈ pickTs y.1 := fun x hx t ht => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨e, List.mem_cons_self .., h t ht⟩
  · exact ⟨x, List.mem_cons_of_mem _ hx, ht⟩

/-- **The label of a block just emitted is a label the run made** (track CU9). -/
theorem runLab_emit {Gs : List (GEl S (List Nat))} {b : Blob} {s s' : GenSf Map} {o : Nat}
    (hc : CondFam g0 rid laz0 Gs s) (e : liftS (emit b : CM Map Nat) s = some (o, s')) :
    RunLab g0 laz0 s'.g.blocks o := by
  obtain ⟨e1, -⟩ := liftS_run e
  obtain ⟨rfl, hg⟩ := Raw.emit_eq e1 hc.rg.drop
  have hget : ∀ k, k < s.g.bo → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [hg, HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  exact RunLab.step hc.lz hc.bo hc.rg.lab hc.rg.jb
    (fun k hk => ⟨fun b hb => ⟨b, (hget k hk).trans hb, rfl, rfl⟩, fun hn => (hget k hk).trans hn⟩)
    (Or.inr ⟨Nat.le_refl _, b, by rw [hg, HoonMap.get_put, if_pos rfl]⟩)

/-- **A neutral step that writes no `cond` entry keeps `CondFam`** (track U14, aim 2; U13 7.2): the field `neutral`
of `KUStepsGS.same` / `sameS` at C11's switch `Nr = true` (`NCRh Hh m Op true`: `NCR m` and `KC m`).  The stack is
kept, so every mark and every register of its trees stays; `cond` is kept; an old definition stays one at its label
(`FreshNJ` keeps the parameters, `bodyKeep_ofSim` puts ops only in front); no new path from an old label (`NC.rFrom`'s
argument, `noReach_step`).  Track U15: at `CondFam` alone, its side clauses read before the step; `RG` after by
`NCR`'s `RGK`, the stack's jumps fit after by `jfit_sameAt`. -/
theorem condFam_neutral {Gs : List (GEl S (List Nat))} {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat}
    {m : CM Map α} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat} (hm : NCR m) (hk : Comp.KC m)
    (hr : ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo)
    (hdf : ∀ g x g', m g = some (x, g') → ∀ y, y < g.re → ¬ Defd g.blocks y → ¬ Defd g'.blocks y) :
    KeepI GenSf.g (CondFam g0 rid laz0 Gs) (fun s => P s.g) ri (liftS m) D X := by
  intro s x s' p e hc _
  obtain ⟨e1, hsf⟩ := liftS_run e
  have L : LabLt s.g := hc.rg.lab
  have hbo := (hr s.g x s'.g p e1).2
  have hs := (hm.1.fnj s.g x s'.g L e1).2.2.1
  have hbk := (bodyKeep_ofSim hm.1.fnj hm.1.sim (fun _ => False) s.g x s'.g L e1).2
  refine ⟨hm.2 s.g x s'.g hc.rg e1, fun e he j hj => jfit_sameAt (hc.jf e he j hj) hbo hs, Nat.le_trans hc.bo hbo,
    Nat.le_trans hc.re (hr s.g x s'.g p e1).1, hc.lz, hc.pkK hs, fun _ k df tag h1 h2 h3 => ?_⟩
  rw [hk.keep _ _ _ e1] at h1
  refine (hc.why hc.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hc.rg.lab hc.rg.jb hs
    (fun o ho h => ?_) (fun o _ _ h => Or.inr (Or.inl h))
    (fun _ ⟨a, b, c⟩ => Or.inl ⟨Nat.lt_of_lt_of_le a (hr s.g x s'.g p e1).1, hdf s.g x s'.g e1 df a b,
      by rw [hsf]; exact c⟩)
  obtain ⟨i, hi⟩ := h
  obtain ⟨b, hb, -⟩ := defSite_mem hi
  obtain ⟨b', pre, hb', hpre⟩ := hbk o b ho (fun h => h) hb
  obtain ⟨b'', hb'', hpar, -⟩ := (hs o ho).1 b hb
  rw [hb'] at hb''
  cases hb''
  exact defAt_keep hb hb' hpar ⟨pre, hpre⟩ ⟨i, hi⟩

/-- **The state bundle of `CondFam` at the neutral steps that write no `cond` entry** (track U14, aim 2; track U15:
at `CondFam` alone, every op class `Op`): what `KUStepsGS.sameS` (and `same` by `toKUStepsI`) asks at C11's switch
`Nr = true` (`NCRh Hh m Op true`); the soft writes keep `CondFam`, which reads the `Gen` only (`CondFam.ofG`);
`+forl`, `+soft-ask` and the move under the flag `False`. -/
theorem kuStepsIS_condFam {Hh Nw : Bool} {Op : Option (Pole → Prop)} (Gs : List (GEl S (List Nat))) :
    KUStepsIS S Map (CondFam g0 rid laz0 Gs) (fun _ => [])
      (fun _ m => NCRh Hh m Op true Option.none true) False Nw where
  neutral := fun hb h => condFam_neutral (NCRh.ncr hb) (ncrh_kc_iff.mp hb.1).2 h
    fun g x g' e y hy hd => sameStep_noDef hb.2 e hy hd
  forl := fun h => h.elim
  ask := fun h => h.elim
  new s o c hn _ i := i.ofG rfl fun y hy => by
    cases Nw with
    | true => exact hn.elim
    | false => exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hy) (softPot_req.new s.soft o c hn y))
  move := fun h => h.elim
  pot := softPot_nil

/-- **A block emitted under a stack keeps `CondFam`** (track U15; track CU4: over the whole stack, so that `hopJoin`'s
second hop, which regroups three elements, is an instance): the block's jumps fit (`hfit`), it has no parameter and
passes nothing; a jump of the new stack `Gs' o` is to the new label `o` or one of the old stack (`hj`); every register
of the old stack's trees is one of the new stack's at its label or at `o` (`hv`); the new stack's trees hold no new
register but at `o` (`hv'`).  `emit` keeps `cond` and every old block, so a reason that moves to `o` is a `NewWhy`.
Track CU5: a register of the old stack's trees may also be DEFINED by the block (the third alternative of `hv`: a
`DefSite` at `o`, the narrowed `tail`); the block may have parameters where no goal of the new stack jumps to `o`
(`hj`), and its jumps may pass arguments unless it is two-way (`hn`; the call blocks of `mono`).  Track CU9 (the pick
clause): a target of a `%pick` goal of the new stack is the new label, a target of one of the old stack, or a label the
run made at the step's pre (`hp`). -/
theorem condFam_emitG {Gs : List (GEl S (List Nat))} {Gs' : Nat → List (GEl S (List Nat))} {b : Blob}
    {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    (hfit : ∀ s, P s → CondFam g0 rid laz0 Gs s → ∀ j ∈ getJmps b.fin, JFit s.g j)
    (hn : Compiler.twoWay b.fin = true → ∀ j ∈ getJmps b.fin, NoA j)
    (hj : ∀ o, ∀ e' ∈ Gs' o, ∀ j ∈ goalJmps e'.1, (j = jmp0 o ∧ b.par = []) ∨ ∃ e ∈ Gs, j ∈ goalJmps e.1)
    (hv : ∀ o z r, r ∈ elsV Gs z → r ∈ elsV (Gs' o) z ∨ r ∈ elsV (Gs' o) o ∨ r ∈ blockDefs b)
    (hv' : ∀ o z r, r ∈ elsV (Gs' o) z → r ∈ elsV (Gs' o) o ∨ ∃ z', r ∈ elsV Gs z')
    (hp : ∀ o, ∀ e' ∈ Gs' o, ∀ t ∈ pickTs e'.1,
      t = o ∨ (∃ e ∈ Gs, t ∈ pickTs e.1) ∨ ∀ s, P s → RunLab g0 laz0 s.g.blocks t) :
    KeepI GenSf.g (CondFam g0 rid laz0 Gs) P ri (liftS (emit b : CM Map Nat)) D X
      (fun o => CondFam g0 rid laz0 (Gs' o)) := by
  intro s o s' p ex hc _
  obtain ⟨e1, hsf⟩ := liftS_run ex
  have hge : s'.g = s.g.emitted b := ((Prod.mk.inj (Option.some.inj ((emit_apply b s.g).symm.trans e1))).2).symm
  have hf := hfit s p hc
  have R1 := rg_emitS (T := fun _ => True) (b := b) hc.rg (fun j hj => hf j (by rw [getJmps_eq]; exact hj))
    (fun _ _ => trivial) (fun h2 j hj => hn h2 j (by rw [getJmps_eq]; exact hj))
  obtain ⟨rfl, hg⟩ := Raw.emit_eq e1 hc.rg.drop
  have hget : ∀ k, k < s.g.bo → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [hg, HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks s'.g.blocks := fun k hk =>
    ⟨fun b hb => ⟨b, (hget k hk).trans hb, rfl, rfl⟩, fun hn => (hget k hk).trans hn⟩
  have hbo : s.g.bo ≤ s'.g.bo := by rw [hg]; exact Nat.le_succ _
  have hlt : ∃ b', HoonMap.get s'.g.blocks s.g.bo = some b' := ⟨b, by rw [hg, HoonMap.get_put, if_pos rfl]⟩
  have hcd : s'.g.cond = s.g.cond := by rw [hg]
  refine ⟨hge ▸ R1.1, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo, by rw [hg]; exact hc.re, hc.lz,
    fun e' he' t ht => RunLab.step hc.lz hc.bo hc.rg.lab hc.rg.jb hs (by
      rcases hp _ e' he' t ht with rfl | ⟨e, he, h⟩ | h
      · exact Or.inr ⟨Nat.le_refl _, hlt⟩
      · exact Or.inl (hc.pk e he t h)
      · exact Or.inl (h s p)),
    fun _ k df tag h1 h2 h3 => ?_⟩
  · rw [hge]
    rcases hj _ x hx j hjx with ⟨hjo, hpar⟩ | ⟨e, he, hje⟩
    · rw [hjo]; exact jfit_emitted hc.rg hpar
    · exact (hc.jf e he j hje).fr R1.2.1
  rw [hcd] at h1
  have hre : s'.g.re = s.g.re := by rw [hg]
  refine (hc.why hc.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hc.rg.lab hc.rg.jb hs
    (fun o ho h => ?_) (fun o ho _ h => ?_) (fun _ ⟨a, b', c⟩ => ?_)
  rotate_right
  · -- track CU2: the orphan is defined by the new block or a register of the new stack's trees at the new label (a
    -- reason there), or stays an orphan
    by_cases hdb : df ∈ blockDefs b
    · obtain ⟨⟨o', i⟩, ho', hsite⟩ := defSite_of_mem (bl := s'.g.blocks) (o := s.g.bo)
        (by rw [hg, HoonMap.get_put, if_pos rfl]) hdb
      cases ho'
      exact Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inl ⟨i, hsite⟩⟩
    by_cases hnw : df ∈ elsV (Gs' s.g.bo) s.g.bo
    · exact Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inr hnw⟩
    refine Or.inl ⟨by rw [hre]; exact a, fun ⟨st, hst⟩ => ?_, fun x => ⟨fun hm' => ?_, by rw [hsf]; exact (c x).2⟩⟩
    · obtain ⟨bk, hbk, hmem⟩ := defSite_mem hst
      by_cases hk : st.1 = s.g.bo
      · rw [hg, hk, HoonMap.get_put, if_pos rfl] at hbk
        cases hbk
        exact hdb hmem
      · rw [hg, HoonMap.get_put, if_neg hk] at hbk
        obtain ⟨st', -, hst'⟩ := defSite_of_mem hbk hmem
        exact b' ⟨st', hst'⟩
    · rcases hv' _ x df hm' with h | ⟨z', h⟩
      · exact hnw h
      · exact (c z').1 h
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, defSite_of_get (hget o ho) hi⟩
  · rcases hv _ o df h with hw | hw | hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inr hw⟩)
    · obtain ⟨⟨o', i⟩, ho', hsite⟩ := defSite_of_mem (bl := s'.g.blocks) (o := s.g.bo)
        (by rw [hg, HoonMap.get_put, if_pos rfl]) hw
      cases ho'
      exact Or.inr (Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inl ⟨i, hsite⟩⟩)

/-- **A block emitted under the top element keeps `CondFam`** (track U15; the common part of `brn` and `hop`;
`condFam_emitG` where the rest of the stack stays): the new top `e' o` jumps to the new label `o` only (`hj`); every
register of the old top's tree is one of the new top's at its label or at `o` (`hv`). -/
theorem condFam_emit {e : GEl S (List Nat)} {e' : Nat → GEl S (List Nat)} {b : Blob} {Gs : List (GEl S (List Nat))}
    {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    (hfit : ∀ s, P s → CondFam g0 rid laz0 (e :: Gs) s → ∀ j ∈ getJmps b.fin, JFit s.g j) (hpar : b.par = [])
    (hn : ∀ j ∈ getJmps b.fin, NoA j) (hj : ∀ o, ∀ j ∈ goalJmps (e' o).1, j = jmp0 o)
    (hv : ∀ o z r, TW (elEs e) z r → TW (elEs (e' o)) z r ∨ TW (elEs (e' o)) o r ∨ r ∈ blockDefs b)
    (hv' : ∀ o z r, TW (elEs (e' o)) z r → TW (elEs (e' o)) o r ∨ ∃ z', TW (elEs e) z' r)
    (hp : ∀ o, pickTs (e' o).1 = [] := by intro _; rfl) :
    KeepI GenSf.g (CondFam g0 rid laz0 (e :: Gs)) P ri (liftS (emit b : CM Map Nat)) D X
      (fun o => CondFam g0 rid laz0 (e' o :: Gs)) :=
  condFam_emitG (Gs' := fun o => e' o :: Gs) (hp := fun o x hx t ht => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hp o] at ht; cases ht
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hx, ht⟩)) hfit (fun _ => hn) (fun o x hx j hjx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl ⟨hj o j hjx, hpar⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hjx⟩)
    (fun o z r h => by
      rcases mem_elsV_cons.mp h with hw | h
      · exact (hv o z r hw).imp (fun h => mem_elsV_cons.mpr (Or.inl h))
          fun h => h.imp (fun h => mem_elsV_cons.mpr (Or.inl h)) id
      · exact Or.inl (mem_elsV_cons.mpr (Or.inr h)))
    fun o z r h => by
      rcases mem_elsV_cons.mp h with hw | h
      · exact (hv' o z r hw).imp (fun h => mem_elsV_cons.mpr (Or.inl h))
          fun ⟨z', h⟩ => ⟨z', mem_elsV_cons.mpr (Or.inl h)⟩
      · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inr h)⟩

/-- **The riders of a goal with no tree under a new `%next` goal at `th`** (track U15; track CU9: at any jump, was
`jmp0 o`): a register of the old element's tree (the riders' roots at the goal's targets, their entries) is one of the
new element's at its label, or at the new target. -/
theorem tw_elEs_noTree {G : CGoalL S} (hG : gTree G = []) {R : List (Lazy S)} {γ γ' : List Nat} {l : Lazy S}
    {th : Jmp} {z q : Nat} (hw : TW (elEs ((G, R, γ) : GEl S (List Nat))) z q) :
    TW (elEs ((CGoalL.next l th, R, γ') : GEl S (List Nat))) z q ∨
      TW (elEs ((CGoalL.next l th, R, γ') : GEl S (List Nat))) th.there q := by
  obtain ⟨p, hp, hpo, hq⟩ := hw
  simp only [elEs, hG, List.nil_append, List.mem_flatMap] at hp
  obtain ⟨l', hl, hp⟩ := hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
    exact Or.inr (tw_elEs_next.mpr ⟨l', List.mem_cons_of_mem _ hl, ⟨_, List.mem_cons_self .., rfl, hq⟩⟩)
  · exact Or.inl (tw_elEs_next.mpr ⟨l', List.mem_cons_of_mem _ hl, ⟨p, List.mem_cons_of_mem _ hp, hpo, hq⟩⟩)

/-- **The registers of a new `%next` top at a fresh target** (track CU2): a register of the element `%next l` at `o`
with the riders `R` is one at `o` (a root), or a register of the old element with these riders, when the entries of
`l` are the old element's. -/
theorem tw_elEs_back {G : CGoalL S} {R : List (Lazy S)} {γ γ' : List Nat} {l : Lazy S} {o z q : Nat}
    (hl : ∀ z q, TW (entries l) z q → ∃ z', TW (elEs ((G, R, γ) : GEl S (List Nat))) z' q)
    (hw : TW (elEs ((CGoalL.next l (jmp0 o), R, γ') : GEl S (List Nat))) z q) :
    TW (elEs ((CGoalL.next l (jmp0 o), R, γ') : GEl S (List Nat))) o q ∨
      ∃ z', TW (elEs ((G, R, γ) : GEl S (List Nat))) z' q := by
  obtain ⟨l', hl', hw'⟩ := tw_elEs_next.mp hw
  rcases tw_treeEs.mp hw' with ⟨hz, hq⟩ | hent
  · exact Or.inl (tw_elEs_next.mpr ⟨l', hl', tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩)⟩)
  · rcases List.mem_cons.mp hl' with rfl | hR
    · exact Or.inr (hl z q hent)
    · exact Or.inr ⟨z, TW.mono (fun e he => by
        show e ∈ gTree G ++ R.flatMap (riderEs G)
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l', hR, by
          show e ∈ (gTgts G).map (fun t => (t, l')) ++ entries l'
          exact List.mem_append_right _ he⟩)) hent⟩

/-- **`brn`: the test's block keeps `CondFam`** (track U14, aim 1): the field `KUStepsGS.brn` at the mark `condPd`
(not read since track CU4), at a goal with no tree (`gTree G = []`; the fork path emits the block at `%pick`, C11's
`brn` at `Nr = true`), at every potential and register list: `rc` is the root register of the new top's tree at
the new label; a rider's root moves from `G`'s targets to the new label, its entries stay.  Track U15: at `CondFam`
alone, an instance of `condFam_emit`, from a pre with `TailJ` (the block's jumps are `G`'s, which fit, or a label with
a block of no parameter). -/
theorem condFam_brn {G : CGoalL S} (hG : gTree G = []) (b : Blob) (rc : Nat) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat}
    {X : GenSf Map → List Nat} (hP : ∀ s, P s → TailJ G b s.g) (hpar : b.par = [])
    (hn : ∀ j ∈ getJmps b.fin, NoA j) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, R, pdG (some condPd) γ rc) :: Gs)) P ri
      (liftS (emit b : CM Map Nat)) D X
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)) :=
  condFam_emit (fun s p hc j hj => by
      rcases hP s p j hj with hg' | hg' | ⟨c, hc', hpc⟩
      · exact hc.jf _ (List.mem_cons_self ..) j hg'
      · rw [hc.rg.drop] at hg'; cases hg'
      · have ha : j.args = [] := hn j hj
        rcases j with ⟨a, t⟩
        simp only at ha; subst ha
        exact jfit_of_get hc.rg hc' (by rw [hpc]; rfl))
    hpar hn (fun o j hj => by simpa [goalJmps] using hj) (fun o z q hw => (tw_elEs_noTree hG hw).imp id Or.inl)
    fun o z q hw => tw_elEs_back (fun z q h => absurd h (by rw [entries_ofSure]; exact tw_nil)) hw

/-- A tree moved from the target `t` to `t'`: its root's registers go to `t'`, its entries' stay. -/
theorem tw_treeEs_move {l : Lazy S} {t t' z q : Nat} (h : TW (treeEs l t) z q) :
    TW (treeEs l t') z q ∨ TW (treeEs l t') t' q := by
  obtain ⟨p, hp, hpz, hq⟩ := h
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Or.inr ⟨_, List.mem_cons_self .., rfl, hq⟩
  · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hpz, hq⟩

/-- **`hop`: a hop block to the top goal's jump keeps `CondFam`** (track U15): the field `KUStepsG.hop`, an instance of
`condFam_emit`: the block jumps to the top's `th`, which fits (`jf`); the goal's and the riders' roots move from
`th.there` to the new label (`tw_treeEs_move`), their entries stay. -/
theorem condFam_emitNext (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hb : BlobOk true b Option.none Option.none) (hn : ∀ j ∈ getJmps b.fin, NoA j)
    (hf : ∀ j ∈ getJmps b.fin, j = th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) []
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next laz (jmp0 o), R, γ) :: Gs)) :=
  condFam_emit (fun s _ hc j hj => by
      rw [hf j hj]
      exact hc.jf _ (List.mem_cons_self ..) _ (List.mem_singleton_self _))
    hb hn (fun o j hj => by simpa [goalJmps] using hj) (fun o z q hw => by
      obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
      exact (tw_treeEs_move hw).imp (fun h => tw_elEs_next.mpr ⟨l, hl, h⟩) fun h => Or.inl (tw_elEs_next.mpr ⟨l, hl, h⟩))
    fun o z q hw => tw_elEs_back (fun z q h =>
      ⟨z, tw_elEs_next.mpr ⟨laz, List.mem_cons_self .., tw_treeEs.mpr (Or.inr h)⟩⟩) hw

/-- **`hop` keeps `CondFam`** (track U15): `condFam_emitNext` at a block that hops to the goal's target. -/
theorem condFam_hop (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hb : BlobOk true b Option.none Option.none) (hn : ∀ j ∈ getJmps b.fin, NoA j)
    (hf : b.fin = Termin.hop th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) []
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next laz (jmp0 o), R, γ) :: Gs)) :=
  condFam_emitNext b laz th R γ Gs hb hn fun j hj => by
    rw [hf] at hj; simpa [getJmps] using hj

/-- **A block emitted under a goal with no tree keeps `CondFam`** (track CU8; the step of `condFam_simpleNext`): the
block has no parameter and jumps only where the goal does; the new top is a sure tree at the new label, the riders'
roots move there. -/
theorem condFam_emitNoTree {G : CGoalL S} (hG : gTree G = []) (bk : Blob) (sr : Sure S) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))) (hpar : bk.par = []) (hn : ∀ j ∈ getJmps bk.fin, NoA j)
    (hjG : ∀ j ∈ getJmps bk.fin, j ∈ goalJmps G) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, R, γ) :: Gs)) (fun _ => True) []
      (liftS (emit bk : CM Map Nat)) noD (fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure sr) (jmp0 o), R, γ) :: Gs)) :=
  condFam_emit (e := (G, R, γ)) (e' := fun o => (CGoalL.next (ofSure sr) (jmp0 o), R, γ))
    (fun s1 _ hc1 j hj => hc1.jf _ (List.mem_cons_self ..) j (hjG j hj)) hpar hn
    (fun o j hj => by simpa [goalJmps] using hj) (fun o z q hw => (tw_elEs_noTree hG hw).imp id Or.inl)
    (fun o z q hw => tw_elEs_back (fun z q h => absurd h (by rw [entries_ofSure]; exact tw_nil)) hw)

/-- `CondFam` after `re` (track CU8): the next register handed out; nothing else changes. -/
theorem CondFam.reS {Gs : List (GEl S (List Nat))} {s : GenSf Map} (hc : CondFam g0 rid laz0 Gs s) :
    CondFam g0 rid laz0 Gs (⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ : GenSf Map) :=
  ⟨(RGK.ofQM QM.re') s.g s.g.re _ hc.rg (re_apply s.g), hc.jf, hc.bo, Nat.le_succ_of_le hc.re, hc.lz, hc.pk,
    fun hd k df tag h1 h2 h3 => (hc.why hd k df tag h1 h2 h3).imp id fun ⟨a, b, c, d⟩ =>
      ⟨a, Nat.lt_succ_of_lt b, c, d⟩⟩

/-- **`tail` at a block that defines the dropped goal's registers keeps `CondFam`** (track CU5): `KUBinI.tail` with the
one more premise `hd`: every register of the old top goal's tree is defined by the block (a `DefSite` at the new
label; with no premise the field is FALSE: the goal's tree may hold the only reason of an entry).  An instance of
`condFam_emit`: the new sure trees are at the new label, the old riders' roots move there, their entries stay. -/
theorem condFam_tail (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))) (ri : List Nat) (hb : BlobOk true b Option.none Option.none)
    (hn : ∀ j ∈ getJmps b.fin, NoA j) (hd : ∀ q ∈ sarG G, q ∈ blockDefs b) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, R, γ) :: Gs))
      (fun s => OkSel Option.none s.g b.body (TailJ G b s.g ∧ TailR sur rs ri s.g)) ri
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)) :=
  condFam_emit (e := (G, R, γ))
    (e' := fun o => (CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ))
    (fun s p hc j hj => by
      rcases p.1 j hj with hg' | hg' | ⟨c, hc', hpc⟩
      · exact hc.jf _ (List.mem_cons_self ..) j hg'
      · rw [hc.rg.drop] at hg'; cases hg'
      · have ha : j.args = [] := hn j hj
        rcases j with ⟨a, t⟩
        simp only at ha; subst ha
        exact jfit_of_get hc.rg hc' (by rw [hpc]; rfl))
    hb hn (fun o j hj => by simpa [goalJmps] using hj)
    (fun o z q hw => by
      rcases tw_elEs_iff.mp hw with hg | ⟨l, hl, hr | he⟩
      · refine Or.inr (Or.inr (hd q ?_))
        cases G with
        | next laz th => exact tw_sarR.mp ⟨z, hg⟩
        | pick _ _ => exact absurd hg tw_nil
        | done => exact absurd hg tw_nil
      · exact Or.inr (Or.inl (tw_elEs_iff.mpr (Or.inr ⟨l, List.mem_append_right _ hl,
          Or.inl ⟨List.mem_singleton_self _, hr.2⟩⟩)))
      · exact Or.inl (tw_elEs_iff.mpr (Or.inr ⟨l, List.mem_append_right _ hl, Or.inr he⟩)))
    fun o z q hw => by
      rcases tw_elEs_iff.mp hw with hg | ⟨l, hl, hr | he⟩
      · rcases tw_treeEs.mp hg with ⟨rfl, hq⟩ | he
        · exact Or.inl hw
        · rw [entries_ofSure] at he; exact absurd he tw_nil
      · have hz : z = o := by simpa [gTgts, jmp0] using hr.1
        subst hz; exact Or.inl hw
      · rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
          rw [entries_ofSure] at he; exact absurd he tw_nil
        · exact Or.inr ⟨z, tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inr he⟩)⟩

/-- A register of a list of trees per item is one of an item's (track CU4). -/
theorem tw_flatMap {α : Type} {f : α → List (Nat × Lazy S)} {L : List α} {z q : Nat} :
    TW (L.flatMap f) z q ↔ ∃ l ∈ L, TW (f l) z q := by
  simp only [TW, List.mem_flatMap]
  constructor
  · rintro ⟨e, ⟨l, hl, he⟩, h⟩; exact ⟨l, hl, e, he, h⟩
  · rintro ⟨l, hl, e, he, h⟩; exact ⟨e, ⟨l, hl, he⟩, h⟩

/-- A rider on a `%pick` goal: its tree at both targets (track CU4). -/
theorem tw_riderEs_pick {y n : Nat} {l : Lazy S} {z r : Nat} :
    TW (riderEs (CGoalL.pick (jmp0 y) (jmp0 n)) l) z r ↔ TW (treeEs l y) z r ∨ TW (treeEs l n) z r := by
  simp only [riderEs, gTgts, jmp0, List.map_cons, List.map_nil, treeEs, List.cons_append, List.nil_append, tw_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **The trees of `hopJoin`'s `%pick` element** (track CU4): branch 0's tree at `y`, branch 1's at `n` (the entries of
the new bunt-rooted rider), and every old rider's at both. -/
theorem tw_elEs_join {y n : Nat} {l0 l1 : Lazy S} {R : List (Lazy S)} {γ : List Nat} {z r : Nat} :
    TW (elEs ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) : GEl S (List Nat))) z r ↔
      TW (treeEs l0 y) z r ∨ TW (treeEs l1 n) z r ∨ ∃ l ∈ R, TW (treeEs l y) z r ∨ TW (treeEs l n) z r := by
  have hen : entries (mk (Sure.bunt : Sure S) [((y, l0), (n, l1))] []) = treeEs l0 y ++ treeEs l1 n := by
    simp [entries, bondEntries, forkEntries, treeEs]
  have hb : ∀ t, TW (treeEs (mk (Sure.bunt : Sure S) [((y, l0), (n, l1))] []) t) z r ↔
      TW (treeEs l0 y) z r ∨ TW (treeEs l1 n) z r := fun t => by
    rw [tw_treeEs, hen, tw_append]
    constructor
    · rintro (⟨-, h⟩ | h)
      · simp [Sure.bunt, flattenNeed] at h
      · exact h
    · exact Or.inr
  show TW (gTree (CGoalL.pick (jmp0 y) (jmp0 n)) ++ List.flatMap (riderEs (CGoalL.pick (jmp0 y) (jmp0 n))) (_ :: R)) z r ↔ _
  rw [List.flatMap_cons, tw_append, tw_append, tw_riderEs_pick, hb, hb, tw_flatMap]
  simp only [tw_riderEs_pick]
  constructor
  · rintro (h | (h | h) | h)
    · exact absurd h tw_nil
    · exact h.imp id Or.inl
    · exact h.imp id Or.inl
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr h)

/-- **`hopJoin`: branch 0's hop and the join of `%6` keep `CondFam`** (track CU4): the field `KUStepsG.hopJoin` at
`Nr = true`, where the calculus asks it at a goal `G` with no register (`sarG G = []`, track CU4's narrowing D4: the
step drops `G`'s tree).  The first hop is `condFam_hop`; the second is `condFam_emitG` over the three elements: branch
0's tree stays at `y`, branch 1's root and the old riders' roots move to the new label `n`, their entries stay, and
the new stack holds no register the old one did not but the riders' roots at `n`.  The ghosts `γ0`, `γ1` of the two
branch elements are dropped: the family does not read them. -/
theorem condFam_hopJoin (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : List Nat)
    (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hb0 : BlobOk true b0 Option.none Option.none) (hn0 : ∀ j ∈ getJmps b0.fin, NoA j) (hf0 : b0.fin = Termin.hop th0)
    (hb : BlobOk true b Option.none Option.none) (hn : ∀ j ∈ getJmps b.fin, NoA j) (hf : b.fin = Termin.hop th1)
    (hG : sarG G = []) (s : GenSf Map) (y : Nat) (s1 : GenSf Map) (n : Nat) (s' : GenSf Map)
    (e0 : liftS (emit b0 : CM Map Nat) s = some (y, s1)) (e : liftS (emit b : CM Map Nat) s1 = some (n, s'))
    (hc : CondFam g0 rid laz0 ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s) :
    CondFam g0 rid laz0 ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  have c1 := condFam_hop b0 l0 th0 [] γ0 ((CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) hb0 hn0 hf0 s y s1 trivial e0 hc
    (gxd_of_gxl (gxl_nil _))
  have hGt : ∀ z r, ¬ TW (gTree G) z r := fun z r hw => by
    cases G with
    | next laz th =>
      have := tw_sarR.mp ⟨z, hw⟩
      rw [show sarR laz = [] from hG] at this
      exact absurd this List.not_mem_nil
    | pick _ _ => exact tw_nil hw
    | done => exact tw_nil hw
  refine condFam_emitG (Gs := (CGoalL.next l0 (jmp0 y), [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs)
    (Gs' := fun n => (CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs)
    (b := b) (P := fun s => RunLab g0 laz0 s.g.blocks y) (ri := []) (D := noD) (X := fun _ => [])
    (hp := fun o x hx t ht => by
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [pickTs, jmp0, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inr (Or.inr fun _ p => p)
        · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), ht⟩))
    (fun s _ hc j hj => by
      rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact hc.jf _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (List.mem_singleton_self _))
    (fun _ => hn) (fun o x hx j hjx => ?_) (fun o z r h => Or.imp_right Or.inl ?_) (fun o z r h => ?_) s1 n s'
    (runLab_emit hc e0) e c1 (gxd_of_gxl (gxl_nil _))
  · rcases List.mem_cons.mp hx with rfl | hx
    · simp only [goalJmps, List.mem_cons, List.not_mem_nil, or_false] at hjx
      rcases hjx with rfl | rfl
      · exact Or.inr ⟨_, List.mem_cons_self .., List.mem_singleton_self _⟩
      · exact Or.inl ⟨rfl, hb⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), hjx⟩
  · rcases mem_elsV_cons.mp h with hw | h
    · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
      rw [List.mem_singleton] at hl; subst hl
      exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_join.mpr (Or.inl hw'))))
    rcases mem_elsV_cons.mp h with hw | h
    · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
      rw [List.mem_singleton] at hl; subst hl
      exact (tw_treeEs_move (t' := o) hw').imp
        (fun x => mem_elsV_cons.mpr (Or.inl (tw_elEs_join.mpr (Or.inr (Or.inl x)))))
        fun x => mem_elsV_cons.mpr (Or.inl (tw_elEs_join.mpr (Or.inr (Or.inl x))))
    rcases mem_elsV_cons.mp h with hw | h
    · rcases tw_append.mp hw with hw | hw
      · exact absurd hw (hGt z r)
      · obtain ⟨l, hl, hw⟩ := tw_flatMap.mp hw
        rcases tw_append.mp hw with hw | hw
        · obtain ⟨p, hp, hpz, hq⟩ := hw
          obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
          exact Or.inr (mem_elsV_cons.mpr (Or.inl (tw_elEs_join.mpr (Or.inr (Or.inr ⟨l, hl, Or.inr
            (tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩))⟩)))))
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_join.mpr (Or.inr (Or.inr ⟨l, hl, Or.inr
            (tw_treeEs.mpr (Or.inr hw))⟩)))))
    · exact Or.inl (mem_elsV_cons.mpr (Or.inr h))
  · rcases mem_elsV_cons.mp h with hw | h
    · rcases tw_elEs_join.mp hw with hw | hw | ⟨l, hl, hw⟩
      · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l0, List.mem_singleton_self _, hw⟩))⟩
      · obtain ⟨z', hw'⟩ := (tw_sarR (t := th1.there)).mpr (tw_sarR.mp ⟨z, hw⟩)
        exact Or.inr ⟨z', mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inl
          (tw_elEs_next.mpr ⟨l1, List.mem_singleton_self _, hw'⟩))))⟩
      · have key : ∀ t, TW (treeEs l t) z r → r ∈ elsV ((CGoalL.pick (jmp0 y) (jmp0 o), mk Sure.bunt [((y, l0), (o, l1))] [] :: R, γ) :: Gs) o ∨
            ∃ z', r ∈ elsV ((CGoalL.next l0 (jmp0 y), [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) z' := fun t ht => by
          rcases tw_treeEs.mp ht with ⟨-, hq⟩ | hent
          · exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_join.mpr (Or.inr (Or.inr ⟨l, hl, Or.inr
              (tw_treeEs.mpr (Or.inl ⟨rfl, hq⟩))⟩)))))
          · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inl
              (tw_append.mpr (Or.inr (tw_flatMap.mpr ⟨l, hl, tw_append.mpr (Or.inr hent)⟩))))))))⟩
        rcases hw with hw | hw
        · exact key _ hw
        · exact key _ hw
    · exact Or.inr ⟨z, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr h)))))⟩

/-- **`+simple-next` keeps `CondFam`** (track U15): the field `KUStepsG.simpleNext`.  At `%next` nothing changes; at
`%done` / `%pick` a fresh register `r` (which `CondFam` does not read) and then one block (`don r`, or `brn r z o` to
the goal's jumps, which fit), an instance of `condFam_emit`: the riders' roots move to the new label
(`tw_elEs_noTree`). -/
theorem condFam_simpleNext (goal : CGoalL S) (R : List (Lazy S)) (γ : List Nat) (Gs : List (GEl S (List Nat)))
    (hgj : GoalJ NoA goal) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal)
      (liftS (simpleNextL goal)) noD (fun _ => []) (fun x => CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs)) := by
  intro s x s' _ e hc _
  obtain ⟨e1, hsf⟩ := liftS_run e
  -- the block step from the state after the fresh register
  have step : ∀ (bk : Blob) (G : CGoalL S), gTree G = [] → bk.par = [] → (∀ j ∈ getJmps bk.fin, NoA j) →
      (∀ j ∈ getJmps bk.fin, j ∈ goalJmps G) → goal = G →
      (simpleNextL goal : CM Map (NextL S)) s.g = some (⟨ofSure ⟨Need.this s.g.re, HoonSet.empty⟩, jmp0 s.g.bo⟩,
        ({ s.g with re := s.g.re + 1 } : Comp.Gen Map).emitted bk) →
      CondFam g0 rid laz0 ((x.goal, R, γ) :: Gs) s' := by
    intro bk G hG hpar hn hjG hgo hsn
    subst hgo
    rw [hsn] at e1
    obtain ⟨rfl, hg'⟩ := Prod.mk.inj (Option.some.inj e1)
    have e2 : liftS (emit bk : CM Map Nat) (⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ : GenSf Map) = some (s.g.bo, s') := by
      rcases s' with ⟨g', sf'⟩
      simp only at hg' hsf
      subst hg' hsf
      simp only [liftS, emit_apply]; rfl
    exact condFam_emitNoTree hG bk ⟨Need.this s.g.re, HoonSet.empty⟩ R γ Gs hpar hn hjG _ _ _ trivial e2 hc.reS
      (gxd_of_gxl (gxl_nil _))
  cases goal with
  | next laz th =>
    obtain ⟨rfl, hg'⟩ := Prod.mk.inj (Option.some.inj e1)
    exact hc.ofG hg'.symm fun y hy => hsf ▸ hy
  | done =>
    exact step ⟨[], [], Termin.don s.g.re⟩ CGoalL.done rfl rfl (fun j hj => by simp [getJmps] at hj)
      (fun j hj => by simp [getJmps] at hj) rfl (by
        rcases s with ⟨⟨re, bo, id, drop, blocks, tags, cond⟩, soft⟩; cases drop <;> rfl)
  | pick y n =>
    exact step ⟨[], [], Termin.brn s.g.re y n⟩ (CGoalL.pick y n) rfl rfl
      (fun j hj => hgj j (by simpa [getJmps, goalJmps] using hj)) (fun j hj => by simpa [getJmps, goalJmps] using hj) rfl
      (by rcases s with ⟨⟨re, bo, id, drop, blocks, tags, cond⟩, soft⟩; cases drop <;> rfl)

/-- **`forl`: `+forl` at the collapse mark keeps `CondFam`** (track U15): the field `KUStepsG.forl` at C11's mark
`Ac = some condPd` (not read since track CU4).  `+forl r o` emits three new blocks only (`forl_apply`): `barg` with the
parameter `r`, a definition at the new label `barg` (`NewWhy`); `cond`, every old block and the stack's
trees are kept; `RG` after by `hr_forl` (the label `o` fits: the top's jump, or a block with no parameter). -/
theorem condFam_forl (r o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hth : NoA th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, acG (some condPd) γ (some (r, o))) :: Gs))
      (fun s => ForlAt o th s.g) [r] (liftS (Comp.forl r o : CM Map (Nat × Nat))) noD (fun _ => [])
      (fun _ => CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) := by
  intro s x s' ho e hc _
  obtain ⟨e1, hsf⟩ := liftS_run e
  have hcnt := (dAx_defD.forl (Map := Map) r o) s.g x s'.g trivial e1
  have hd : s.g.drop = false := hc.rg.drop
  have hjf : JFit s.g (jmp0 o) := by
    rcases ho with ho | ho | ⟨b, hb, hp⟩
    · obtain ⟨j1, j2, j3, j4⟩ := hc.jf _ (List.mem_cons_self ..) th (List.mem_singleton_self _)
      rw [ho]
      exact ⟨j1, j2, fun b hb => by rw [← j3 b hb, hth]; rfl, fun _ => rfl⟩
    · rw [hd] at ho; cases ho
    · exact jfit_of_get hc.rg hb (by rw [hp]; rfl)
  obtain ⟨hrg, ⟨hfr, -⟩, -⟩ := (hr_forl (T := fun _ => True) (A := fun _ => False) r o).run s.g x s'.g hc.rg
    ⟨hjf, trivial⟩ e1
  rw [forl_apply] at e1
  obtain ⟨-, hg⟩ := Prod.mk.inj (Option.some.inj e1)
  have hl := hc.rg.lab
  have hget : ∀ k, k < s.g.bo → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [← hg]
    simp only [hd, Bool.false_eq_true, if_false, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks s'.g.blocks := fun k hk =>
    ⟨fun b hb => ⟨b, (hget k hk).trans hb, rfl, rfl⟩, fun hn => (hget k hk).trans hn⟩
  have hbo : s.g.bo ≤ s'.g.bo := by rw [← hg]; show s.g.bo ≤ s.g.bo + 3; omega
  have hcd : s'.g.cond = s.g.cond := by rw [← hg]
  have hdef : DefSite s'.g.blocks r (s.g.bo, Option.none) := ⟨⟨[r], [], Termin.hop (jmp0 o)⟩, by
    rw [← hg]
    simp only [hd, Bool.false_eq_true, if_false, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), if_pos trivial], List.mem_singleton_self _⟩
  refine ⟨hrg, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo,
    by rw [← hg]; exact Nat.le_trans hc.re (Nat.le_add_right _ 2), hc.lz,
    hc.pkS hs fun e he t ht => Or.inl (pickTs_top (by pick_top) e he t ht),
    fun _ k df tag h1 h2 h3 => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact (hc.jf _ (List.mem_cons_self ..) j hjx).fr hfr
    · exact (hc.jf x (List.mem_cons_of_mem _ hx) j hjx).fr hfr
  rw [hcd] at h1
  refine (hc.why hc.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hc.rg.lab hc.rg.jb hs
    (fun o ho h => ?_) (fun o ho _ h => Or.inr (Or.inl (mem_elsV_cons.mpr (mem_elsV_cons.mp h))))
    (fun _ hor => ?_)
  rotate_right
  · -- track CU2: the orphan is the join's parameter (defined at the new label), or stays an orphan (`+forl`'s count)
    by_cases hdr : df = r
    · subst hdr
      exact Or.inr ⟨s.g.bo, Nat.le_refl _, (let ⟨b, hb, _⟩ := hdef; ⟨b, hb⟩), Or.inl ⟨Option.none, hdef⟩⟩
    · have hr0 : ([r] : List Nat).count df = 0 := List.count_eq_zero.mpr fun h => hdr (List.mem_singleton.mp h)
      have hc' : defD s'.g df + 0 + 0 ≤ defD s.g df + 0 + ([r] : List Nat).count df + fr s.g.re s'.g.re df :=
        hcnt.2.2.1 df
      rw [hr0] at hc'
      exact Or.inl (Orph.keepG (ri := []) (ro := []) (Gs' := (CGoalL.next laz th, R, γ) :: Gs) hor hcnt.1 hsf
        (by simp only [List.count_nil]; omega) (fun y hy => absurd hy List.not_mem_nil)
        fun z hz => Or.inr ⟨z, mem_elsV_cons.mpr (mem_elsV_cons.mp hz)⟩)
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, defSite_of_get (hget o ho) hi⟩

/-- **`pastFork`: `+past-fork` of the first rider keeps `CondFam`** (track CU2): the field `KUStepsG.pastFork`.  The
state is kept; the wrapped rider has the old rider's sure need and, at every label, its entries' registers both ways
(`pastFork_entries`, `tw_pastFork_entries`, DF1's `tw_elEs_rider`), so the stack's trees hold the same registers at every label. -/
theorem condFam_pastFork (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((G, laz :: R, γ) :: Gs)) (fun _ => True) []
      (liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S))) noD (fun _ => [])
      (fun l => CondFam g0 rid laz0 ((G, l :: R, γ) :: Gs)) := by
  intro s l s' _ e hc _
  obtain ⟨e1, hsf⟩ := liftS_run e
  unfold liftO at e1
  obtain ⟨l', hl, e2⟩ := Option.map_eq_some_iff.mp e1
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, hg⟩ := e2
  have hw := tw_elEs_rider (G := G) (R := R) (γ := γ)
    (tw_riderEs_congr (G := G) (pastFork_entries hl).1 (tw_pastFork_entries hl))
  exact (hc.top (e' := (G, l' :: R, γ)) (fun z r h => (hw z r).mpr h) (fun j hj => hj)
    fun z r h => ⟨z, (hw z r).mp h⟩).ofG hg.symm fun y hy => hsf ▸ hy

end Steps

/-- **`DI` does not read the top's ghost** (track U14): `gFam_and` takes the ghost of its FIRST family and asks the
second to be blind, and `CondFam` read the marks on the top until track CU4, so a product would be
`AndI (CondFam ..) DI`.  Track U15: no run takes it (`RunCondAt`'s start has no `DI`, and `DI`'s bundle asks `DISectF`,
built from `RunCondAt`); `CondFam` carries the jump part of `DI` itself. -/
theorem gBlind_DI {Γ : Type} : GBlind (S := S) (Γ := Γ) (DI (Map := Map)) := fun {g R γ γ' Gs} s h =>
  h.sub (fun z r hr => mem_elsV_cons.mpr (mem_elsV_cons.mp hr))
    (fun e he laz th hg => by
      rcases List.mem_cons.mp he with rfl | he
      · exact h.fit (g, R, γ) (List.mem_cons_self ..) laz th hg
      · exact h.fit e (List.mem_cons_of_mem _ he) laz th hg)
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact h.el (g, R, γ) (List.mem_cons_self ..)
      · exact h.el e (List.mem_cons_of_mem _ he))

#check @defSite_of_get
#check @defAt_keep
#check @NewWhy
#check @noReach_step
#check @RunLab.step
#check @CondFam.pkS
#check @CondFam.pkK
#check @pickTs_top
#check @runLab_emit
#check @NewWhy.why
#check @condFam_emitNext
#check @condFam_emitNoTree
#check @CondFam.reS
#check @CondWhy.step
#check @Orph.keep
#check @Orph.keepG
#check @sameStep_noDef
#check @tw_elEs_back
#check @condFam_neutral
#check @kuStepsIS_condFam
#check @condFam_brn
#check @gBlind_DI
#print axioms condFam_neutral
#print axioms kuStepsIS_condFam
#print axioms condFam_brn
#check @condFam_emitG
#check @condFam_emit
#check @tw_elEs_noTree
#check @tw_treeEs_move
#check @condFam_hop
#check @tw_flatMap
#check @tw_riderEs_pick
#check @tw_elEs_join
#check @condFam_hopJoin
#print axioms condFam_hopJoin
#check @condFam_simpleNext
#check @condFam_forl
#check @condFam_tail
#check @condFam_pastFork
#print axioms condFam_pastFork
#print axioms condFam_emit
#print axioms condFam_hop
#print axioms condFam_simpleNext
#print axioms condFam_forl

end Raw
end SkaModel
end Formalization
