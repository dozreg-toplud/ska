import lemmas.Ska.CondFamRun
import lemmas.Ska.RawInvCLKUJump
import lemmas.Ska.RunFamProd
import lemmas.Ska.DownParVRunSame

/-!
# Steps of `CondFam` proved as lemmas (track U14)

`CondStepOpen` (`Ska/CondFamRun.lean`) asks the fields of `KUStepsGS` at `CondFam g0 rid laz0`.  Track U13 showed it
FALSE as quantified at `collapse` (its atom register read before it is defined) and at `same` (a standalone `+proxy`
is in the neutral class); both are calculus changes (C11).  Here are the fields this track proves, each at the
product with `DI` (`AndI DI (CondFam ..)`, its pre; `DI` gives `RG`, so `drop = false`, `LabLt` and the jump bound
`JB`, read at EACH step, not frozen at the start), each in the form a second family's field takes in the product
(`keepI_and`'s `h2`, here not reading `DI` after the step):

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

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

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
  ∃ o, g.bo ≤ o ∧ o < g'.bo ∧ ((∃ i, DefSite g'.blocks df (o, i)) ∨ df ∈ elsV Gs o)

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

/-- `NewWhy` is a reason (track U14). -/
theorem NewWhy.why {g g' : Comp.Gen Map} {Gs : List (GEl S (List Nat))} {df : Nat} (h : NewWhy g g' Gs df)
    (hz : LabsLt laz0 g0.bo) (hb : g0.bo ≤ g.bo) (hj : JB g) (hs : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks) :
    CondWhy g0 laz0 Gs g' df := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact Or.inr ⟨o, Nat.le_trans hb h1, h2, noReach_step hz hb hj hs (Or.inl h1), h3⟩

/-- **A reason after a step that keeps the old blocks' parameters and ends** (track U14), from a state under the jump
bound past the run's start: each mark is a mark after or has a reason at a new label (`hp`), each definition at an
old label stays one there (`hd`), each register of the stack's trees at an old label is defined there after, still
one, or has a reason at a new label (`hv`). -/
theorem CondWhy.step {g g' : Comp.Gen Map} {Gs Gs' : List (GEl S (List Nat))} {df : Nat}
    (h : CondWhy g0 laz0 Gs g df) (hz : LabsLt laz0 g0.bo) (hb : g0.bo ≤ g.bo) (hbo : g.bo ≤ g'.bo) (hj : JB g)
    (hs : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks)
    (hp : ∀ e ∈ Gs, df ∈ e.2.2 → (∃ e' ∈ Gs', df ∈ e'.2.2) ∨ NewWhy g g' Gs' df)
    (hd : ∀ o, o < g.bo → (∃ i, DefSite g.blocks df (o, i)) → ∃ i, DefSite g'.blocks df (o, i))
    (hv : ∀ o, o < g.bo → df ∈ elsV Gs o →
      (∃ i, DefSite g'.blocks df (o, i)) ∨ df ∈ elsV Gs' o ∨ NewWhy g g' Gs' df) :
    CondWhy g0 laz0 Gs' g' df := by
  rcases h with ⟨e, he, hr⟩ | ⟨o, h1, h2, h3, h4⟩
  · rcases hp e he hr with h | h
    · exact Or.inl h
    · exact h.why hz hb hj hs
  · have hn := noReach_step hz hb hj hs (Or.inr h3)
    have h2' : o < g'.bo := Nat.lt_of_lt_of_le h2 hbo
    rcases h4 with h4 | h4
    · exact Or.inr ⟨o, h1, h2', hn, Or.inl (hd o h2 h4)⟩
    · rcases hv o h2 h4 with x | x | x
      · exact Or.inr ⟨o, h1, h2', hn, Or.inl x⟩
      · exact Or.inr ⟨o, h1, h2', hn, Or.inr x⟩
      · exact x.why hz hb hj hs

end Why

/-! ## The steps -/

section Steps
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **A neutral step that writes no `cond` entry keeps `CondFam`** (track U14, aim 2; U13 7.2): the field `neutral`
of `KUStepsGS.same` / `sameS` at the class C11 is to admit there (`NC` and `KC`, U13 7.2 item 4; `NCRh Hh m` gives
`NC m` by `(NCRh.ncr _).1`), in the product with `DI` (the jump bound at the step's start).  The stack is kept, so
every mark and every register of its trees stays; `cond` is kept; an old definition stays one at its label (`FreshNJ`
keeps the parameters, `bodyKeep_ofSim` puts ops only in front); no new path from an old label (`NC.rFrom`'s
argument, `noReach_step`). -/
theorem condFam_neutral {Gs : List (GEl S (List Nat))} {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat}
    {m : CM Map α} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat} (hm : NC m) (hk : Comp.KC m)
    (hr : ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo) :
    KeepI GenSf.g (AndI DI (CondFam g0 rid laz0) Gs) (fun s => P s.g) ri (liftS m) D X
      (fun _ => CondFam g0 rid laz0 Gs) := by
  intro s x s' p e i _
  obtain ⟨hdi, hc⟩ := i
  obtain ⟨e1, -⟩ := liftS_run e
  have L : LabLt s.g := hdi.rg.lab
  have hbo := (hr s.g x s'.g p e1).2
  have hs := (hm.fnj s.g x s'.g L e1).2.2.1
  have hbk := (bodyKeep_ofSim hm.fnj hm.sim (fun _ => False) s.g x s'.g L e1).2
  refine ⟨Nat.le_trans hc.bo hbo, hc.lz, fun _ k df tag h1 h2 h3 => ?_⟩
  rw [hk.keep _ _ _ e1] at h1
  refine (hc.why hdi.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hbo hdi.jb hs
    (fun e he hr => Or.inl ⟨e, he, hr⟩) (fun o ho h => ?_) (fun o _ h => Or.inr (Or.inl h))
  obtain ⟨i, hi⟩ := h
  obtain ⟨b, hb, -⟩ := defSite_mem hi
  obtain ⟨b', pre, hb', hpre⟩ := hbk o b ho (fun h => h) hb
  obtain ⟨b'', hb'', hpar, -⟩ := (hs o ho).1 b hb
  rw [hb'] at hb''
  cases hb''
  exact defAt_keep hb hb' hpar ⟨pre, hpre⟩ ⟨i, hi⟩

/-- **The state bundle of the product `AndI DI CondFam` at the neutral steps that write no `cond` entry** (track U14,
aim 2): what `KUStepsGS.sameS` (and `same` by `toKUStepsI`) asks at C11's class `NCRh Hh m ∧ KC m`; `DI`'s by
`di_same`, `CondFam`'s by `condFam_neutral` (`keepI_and`); the soft writes keep `CondFam`, which reads the `Gen` only
(`CondFam.ofG`); `+forl`, `+soft-ask` and the move under the flag `False`, `+soft-new` asked of no entry at `Nw = true`. -/
theorem kuStepsIS_condFam {Hh Nw : Bool} (Gs : List (GEl S (List Nat))) :
    KUStepsIS S Map (AndI DI (CondFam g0 rid laz0) Gs) (fun _ => []) (fun _ m => NCRh Hh m ∧ Comp.KC m) False Nw where
  neutral := fun hb h => keepI_and (F := fun _ => Gs) ((di_same Gs).neutral (NCRh.ncr hb.1) h)
    (fun s x s' p e i gx _ => condFam_neutral (D := noD) (X := fun _ => []) (NCRh.ncr hb.1).1 hb.2 h s x s' p e i gx)
  forl := fun h => h.elim
  ask := fun h => h.elim
  new s o c hr hh i := by
    cases Nw
    · exact ⟨(di_same Gs).new s o c hr hh i.1, i.2.ofG rfl⟩
    · exact (hr : False).elim
  move := fun h => h.elim
  pot := softPot_nil

/-- **`brn`: the test's block keeps `CondFam`** (track U14, aim 1): the field `KUStepsGS.brn` at the mark `condPd`,
at a goal with no tree (`gTree G = []`; the fork path emits the block at `%pick`), in the product with `DI`, at every
pre, potential and register list.  `emit` keeps `cond` and every old block; the mark `rc` comes off the top and is
the root register of the new top's tree at the new label (`NewWhy`); a rider's root moves from `G`'s targets to the
new label, its entries stay. -/
theorem condFam_brn {G : CGoalL S} (hG : gTree G = []) (b : Blob) (rc : Nat) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat}
    {X : GenSf Map → List Nat} :
    KeepI GenSf.g (AndI DI (CondFam g0 rid laz0) ((G, R, pdG (some condPd) γ rc) :: Gs)) P ri
      (liftS (emit b : CM Map Nat)) D X
      (fun o => CondFam g0 rid laz0 ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o), R, γ) :: Gs)) := by
  intro s o s' _ e i _
  obtain ⟨hdi, hc⟩ := i
  obtain ⟨e1, -⟩ := liftS_run e
  obtain ⟨rfl, hg⟩ := Raw.emit_eq e1 hdi.rg.drop
  have hget : ∀ k, k < s.g.bo → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [hg, HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks s'.g.blocks := fun k hk =>
    ⟨fun b hb => ⟨b, (hget k hk).trans hb, rfl, rfl⟩, fun hn => (hget k hk).trans hn⟩
  have hbo : s.g.bo ≤ s'.g.bo := by rw [hg]; exact Nat.le_succ _
  have hlt : s.g.bo < s'.g.bo := by rw [hg]; exact Nat.lt_succ_self _
  have hcd : s'.g.cond = s.g.cond := by rw [hg]
  have htop : ∀ l ∈ ofSure ⟨Need.this rc, HoonSet.empty⟩ :: R, ∀ z q, TW (treeEs l s.g.bo) z q →
      q ∈ elsV ((CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 s.g.bo), R, γ) :: Gs) z :=
    fun l hl z q hw => mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, hl, hw⟩))
  refine ⟨Nat.le_trans hc.bo hbo, hc.lz, fun _ k df tag h1 h2 h3 => ?_⟩
  rw [hcd] at h1
  refine (hc.why hdi.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hbo hdi.jb hs (fun e he hr => ?_)
    (fun o ho h => ?_) (fun o ho h => ?_)
  · rcases List.mem_cons.mp he with rfl | he
    · change df ∈ rc :: γ at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inr (htop _ (List.mem_cons_self ..) _ _
          ⟨_, List.mem_cons_self .., rfl, by simp [ofSure, flattenNeed]⟩)⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., hr⟩
    · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, hr⟩
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, defSite_of_get (hget o ho) hi⟩
  · rcases mem_elsV_cons.mp h with hw | h
    · obtain ⟨p, hp, hpo, hq⟩ := hw
      simp only [elEs, hG, List.nil_append, List.mem_flatMap] at hp
      obtain ⟨l, hl, hp⟩ := hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
        exact Or.inr (Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inr (htop l (List.mem_cons_of_mem _ hl) _ _
          ⟨_, List.mem_cons_self .., rfl, hq⟩)⟩)
      · exact Or.inr (Or.inl (htop l (List.mem_cons_of_mem _ hl) _ _ ⟨p, List.mem_cons_of_mem _ hp, hpo, hq⟩))
    · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr h)))

end Steps

/-- **`DI` does not read the top's ghost** (track U14): `gFam_and` takes the ghost of its FIRST family and asks the
second to be blind, and `CondFam` reads the marks on the top, so the product the run takes is
`AndI (CondFam ..) DI` (`gFam_and (gFam_condFam ..) gFam_DI gBlind_DI`, at `CondFam`'s frame); the lemmas above read
`DI` before the step only, so they plug in there with the two parts swapped. -/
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
#check @NewWhy.why
#check @CondWhy.step
#check @condFam_neutral
#check @kuStepsIS_condFam
#check @condFam_brn
#check @gBlind_DI
#print axioms condFam_neutral
#print axioms kuStepsIS_condFam
#print axioms condFam_brn

end Raw
end SkaModel
end Formalization
