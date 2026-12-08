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
of `KUStepsGS.same` / `sameS` at C11's switch `Nr = true` (`NCRh Hh m Op true`: `NCR m` and `KC m`).  The stack is
kept, so every mark and every register of its trees stays; `cond` is kept; an old definition stays one at its label
(`FreshNJ` keeps the parameters, `bodyKeep_ofSim` puts ops only in front); no new path from an old label (`NC.rFrom`'s
argument, `noReach_step`).  Track U15: at `CondFam` alone, its side clauses read before the step; `RG` after by
`NCR`'s `RGK`, the stack's jumps fit after by `jfit_sameAt`. -/
theorem condFam_neutral {Gs : List (GEl S (List Nat))} {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat}
    {m : CM Map α} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat} (hm : NCR m) (hk : Comp.KC m)
    (hr : ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo) :
    KeepI GenSf.g (CondFam g0 rid laz0 Gs) (fun s => P s.g) ri (liftS m) D X := by
  intro s x s' p e hc _
  obtain ⟨e1, -⟩ := liftS_run e
  have L : LabLt s.g := hc.rg.lab
  have hbo := (hr s.g x s'.g p e1).2
  have hs := (hm.1.fnj s.g x s'.g L e1).2.2.1
  have hbk := (bodyKeep_ofSim hm.1.fnj hm.1.sim (fun _ => False) s.g x s'.g L e1).2
  refine ⟨hm.2 s.g x s'.g hc.rg e1, fun e he j hj => jfit_sameAt (hc.jf e he j hj) hbo hs, Nat.le_trans hc.bo hbo,
    hc.lz, fun _ k df tag h1 h2 h3 => ?_⟩
  rw [hk.keep _ _ _ e1] at h1
  refine (hc.why hc.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hbo hc.rg.jb hs
    (fun e he hr => Or.inl ⟨e, he, hr⟩) (fun o ho h => ?_) (fun o _ h => Or.inr (Or.inl h))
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
    KUStepsIS S Map (CondFam g0 rid laz0 Gs) (fun _ => []) (fun _ m => NCRh Hh m Op true) False Nw where
  neutral := fun hb h => condFam_neutral (NCRh.ncr hb) (ncrh_kc_iff.mp hb).2 h
  forl := fun h => h.elim
  ask := fun h => h.elim
  new _ _ _ _ _ i := i.ofG rfl
  move := fun h => h.elim
  pot := softPot_nil

/-- **A block emitted under the top element keeps `CondFam`** (track U15; the common part of `brn` and `hop`): the
block's jumps fit (`hfit`), it has no parameter and passes nothing; the new top `e' o` jumps to the new label `o` only
(`hj`); every register of the old top's tree is one of the new top's at its label or at `o` (`hv`); every mark of the
old top is one of the new top or a register of its tree at `o` (`hm`).  `emit` keeps `cond` and every old block, so a
reason that moves to `o` is a `NewWhy`. -/
theorem condFam_emit {e : GEl S (List Nat)} {e' : Nat → GEl S (List Nat)} {b : Blob} {Gs : List (GEl S (List Nat))}
    {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    (hfit : ∀ s, P s → CondFam g0 rid laz0 (e :: Gs) s → ∀ j ∈ getJmps b.fin, JFit s.g j) (hpar : b.par = [])
    (hn : ∀ j ∈ getJmps b.fin, NoA j) (hj : ∀ o, ∀ j ∈ goalJmps (e' o).1, j = jmp0 o)
    (hv : ∀ o z r, TW (elEs e) z r → TW (elEs (e' o)) z r ∨ TW (elEs (e' o)) o r)
    (hm : ∀ o r, r ∈ e.2.2 → r ∈ (e' o).2.2 ∨ TW (elEs (e' o)) o r) :
    KeepI GenSf.g (CondFam g0 rid laz0 (e :: Gs)) P ri (liftS (emit b : CM Map Nat)) D X
      (fun o => CondFam g0 rid laz0 (e' o :: Gs)) := by
  intro s o s' p ex hc _
  obtain ⟨e1, -⟩ := liftS_run ex
  have hge : s'.g = s.g.emitted b := ((Prod.mk.inj (Option.some.inj ((emit_apply b s.g).symm.trans e1))).2).symm
  have hf := hfit s p hc
  have R1 := rg_emitS (T := fun _ => True) (b := b) hc.rg (fun j hj => hf j (by rw [getJmps_eq]; exact hj))
    (fun _ _ => trivial) (fun _ j hj => hn j (by rw [getJmps_eq]; exact hj))
  obtain ⟨rfl, hg⟩ := Raw.emit_eq e1 hc.rg.drop
  have hget : ∀ k, k < s.g.bo → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [hg, HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks s'.g.blocks := fun k hk =>
    ⟨fun b hb => ⟨b, (hget k hk).trans hb, rfl, rfl⟩, fun hn => (hget k hk).trans hn⟩
  have hbo : s.g.bo ≤ s'.g.bo := by rw [hg]; exact Nat.le_succ _
  have hlt : s.g.bo < s'.g.bo := by rw [hg]; exact Nat.lt_succ_self _
  have hcd : s'.g.cond = s.g.cond := by rw [hg]
  have hnew : ∀ q, TW (elEs (e' s.g.bo)) s.g.bo q → q ∈ elsV (e' s.g.bo :: Gs) s.g.bo :=
    fun q hw => mem_elsV_cons.mpr (Or.inl hw)
  refine ⟨hge ▸ R1.1, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo, hc.lz, fun _ k df tag h1 h2 h3 => ?_⟩
  · rw [hge]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hj _ j hjx]; exact jfit_emitted hc.rg hpar
    · exact (hc.jf x (List.mem_cons_of_mem _ hx) j hjx).fr R1.2.1
  rw [hcd] at h1
  refine (hc.why hc.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hbo hc.rg.jb hs (fun x hx hr => ?_)
    (fun o ho h => ?_) (fun o ho h => ?_)
  · rcases List.mem_cons.mp hx with rfl | hx
    · rcases hm _ df hr with h | h
      · exact Or.inl ⟨_, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inr (hnew _ h)⟩
    · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, hr⟩
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, defSite_of_get (hget o ho) hi⟩
  · rcases mem_elsV_cons.mp h with hw | h
    · rcases hv _ o df hw with hw | hw
      · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inl hw)))
      · exact Or.inr (Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inr (hnew _ hw)⟩)
    · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr h)))

/-- **The riders of a goal with no tree under a new `%next` goal at `o`** (track U15): a register of the old element's
tree (the riders' roots at the goal's targets, their entries) is one of the new element's at its label, or at `o`. -/
theorem tw_elEs_noTree {G : CGoalL S} (hG : gTree G = []) {R : List (Lazy S)} {γ γ' : List Nat} {l : Lazy S}
    {o z q : Nat} (hw : TW (elEs ((G, R, γ) : GEl S (List Nat))) z q) :
    TW (elEs ((CGoalL.next l (jmp0 o), R, γ') : GEl S (List Nat))) z q ∨
      TW (elEs ((CGoalL.next l (jmp0 o), R, γ') : GEl S (List Nat))) o q := by
  obtain ⟨p, hp, hpo, hq⟩ := hw
  simp only [elEs, hG, List.nil_append, List.mem_flatMap] at hp
  obtain ⟨l', hl, hp⟩ := hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
    exact Or.inr (tw_elEs_next.mpr ⟨l', List.mem_cons_of_mem _ hl, ⟨_, List.mem_cons_self .., rfl, hq⟩⟩)
  · exact Or.inl (tw_elEs_next.mpr ⟨l', List.mem_cons_of_mem _ hl, ⟨p, List.mem_cons_of_mem _ hp, hpo, hq⟩⟩)

/-- **`brn`: the test's block keeps `CondFam`** (track U14, aim 1): the field `KUStepsGS.brn` at the mark `condPd`,
at a goal with no tree (`gTree G = []`; the fork path emits the block at `%pick`, C11's `brn` at `Nr = true`), at
every potential and register list: the mark `rc` comes off the top and is the root register of the new top's tree at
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
    hpar hn (fun o j hj => by simpa [goalJmps] using hj) (fun o z q hw => tw_elEs_noTree hG hw)
    fun o q hq => by
      change q ∈ rc :: γ at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (tw_elEs_next.mpr ⟨_, List.mem_cons_self .., ⟨_, List.mem_cons_self .., rfl,
          by simp [ofSure, flattenNeed]⟩⟩)
      · exact Or.inl hq

/-- A tree moved from the target `t` to `t'`: its root's registers go to `t'`, its entries' stay. -/
theorem tw_treeEs_move {l : Lazy S} {t t' z q : Nat} (h : TW (treeEs l t) z q) :
    TW (treeEs l t') z q ∨ TW (treeEs l t') t' q := by
  obtain ⟨p, hp, hpz, hq⟩ := h
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Or.inr ⟨_, List.mem_cons_self .., rfl, hq⟩
  · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hpz, hq⟩

/-- **`hop`: a hop block to the top goal's jump keeps `CondFam`** (track U15): the field `KUStepsG.hop`, an instance of
`condFam_emit`: the block jumps to the top's `th`, which fits (`jf`); the goal's and the riders' roots move from
`th.there` to the new label (`tw_treeEs_move`), their entries stay; the marks stay. -/
theorem condFam_hop (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hb : BlobOk true b Option.none Option.none) (hn : ∀ j ∈ getJmps b.fin, NoA j)
    (hf : b.fin = Termin.hop th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) []
      (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => CondFam g0 rid laz0 ((CGoalL.next laz (jmp0 o), R, γ) :: Gs)) :=
  condFam_emit (fun s _ hc j hj => by
      rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact hc.jf _ (List.mem_cons_self ..) _ (List.mem_singleton_self _))
    hb hn (fun o j hj => by simpa [goalJmps] using hj) (fun o z q hw => by
      obtain ⟨l, hl, hw⟩ := tw_elEs_next.mp hw
      exact (tw_treeEs_move hw).imp (fun h => tw_elEs_next.mpr ⟨l, hl, h⟩) fun h => tw_elEs_next.mpr ⟨l, hl, h⟩)
    fun o q hq => Or.inl hq

/-- **`+simple-next` keeps `CondFam`** (track U15): the field `KUStepsG.simpleNext`.  At `%next` nothing changes; at
`%done` / `%pick` a fresh register `r` (which `CondFam` does not read) and then one block (`don r`, or `brn r z o` to
the goal's jumps, which fit), an instance of `condFam_emit`: the riders' roots move to the new label
(`tw_elEs_noTree`), the marks stay. -/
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
    exact condFam_emit (e := (goal, R, γ)) (e' := fun o => (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o), R, γ))
      (P := fun _ => True) (ri := []) (D := noD) (X := fun _ => [])
      (fun s1 _ hc1 j hj => hc1.jf _ (List.mem_cons_self ..) j (hjG j hj)) hpar hn
      (fun o j hj => by simpa [goalJmps] using hj) (fun o z q hw => tw_elEs_noTree hG hw) (fun o q hq => Or.inl hq)
      _ _ _ trivial e2 ⟨(RGK.ofQM QM.re') s.g s.g.re _ hc.rg (re_apply s.g), hc.jf, hc.bo, hc.lz, hc.why⟩
      (gxd_of_gxl (gxl_nil _))
  cases goal with
  | next laz th =>
    obtain ⟨rfl, hg'⟩ := Prod.mk.inj (Option.some.inj e1)
    exact hc.ofG hg'.symm
  | done =>
    exact step ⟨[], [], Termin.don s.g.re⟩ CGoalL.done rfl rfl (fun j hj => by simp [getJmps] at hj)
      (fun j hj => by simp [getJmps] at hj) rfl (by
        rcases s with ⟨⟨re, bo, id, drop, blocks, tags, cond⟩, soft⟩; cases drop <;> rfl)
  | pick y n =>
    exact step ⟨[], [], Termin.brn s.g.re y n⟩ (CGoalL.pick y n) rfl rfl
      (fun j hj => hgj j (by simpa [getJmps, goalJmps] using hj)) (fun j hj => by simpa [getJmps, goalJmps] using hj) rfl
      (by rcases s with ⟨⟨re, bo, id, drop, blocks, tags, cond⟩, soft⟩; cases drop <;> rfl)

/-- **`forl`: `+forl` at the collapse mark keeps `CondFam`** (track U15): the field `KUStepsG.forl` at C11's mark
`Ac = some condPd`.  `+forl r o` emits three new blocks only (`forl_apply`): `barg` with the parameter `r`, so the mark
`r` comes off the top and is a definition at the new label `barg` (`NewWhy`); `cond`, every old block and the stack's
trees are kept; `RG` after by `hr_forl` (the label `o` fits: the top's jump, or a block with no parameter). -/
theorem condFam_forl (r o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : List Nat)
    (Gs : List (GEl S (List Nat))) (hth : NoA th) :
    KeepI GenSf.g (CondFam g0 rid laz0 ((CGoalL.next laz th, R, acG (some condPd) γ (some (r, o))) :: Gs))
      (fun s => ForlAt o th s.g) [r] (liftS (Comp.forl r o : CM Map (Nat × Nat))) noD (fun _ => [])
      (fun _ => CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs)) := by
  intro s x s' ho e hc _
  obtain ⟨e1, -⟩ := liftS_run e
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
  have hlt : s.g.bo < s'.g.bo := by rw [← hg]; show s.g.bo < s.g.bo + 3; omega
  have hcd : s'.g.cond = s.g.cond := by rw [← hg]
  have hdef : DefSite s'.g.blocks r (s.g.bo, Option.none) := ⟨⟨[r], [], Termin.hop (jmp0 o)⟩, by
    rw [← hg]
    simp only [hd, Bool.false_eq_true, if_false, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), if_pos trivial], List.mem_singleton_self _⟩
  refine ⟨hrg, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo, hc.lz, fun _ k df tag h1 h2 h3 => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact (hc.jf _ (List.mem_cons_self ..) j hjx).fr hfr
    · exact (hc.jf x (List.mem_cons_of_mem _ hx) j hjx).fr hfr
  rw [hcd] at h1
  refine (hc.why hc.rg.drop k df tag h1 h2 h3).step hc.lz hc.bo hbo hc.rg.jb hs (fun x hx hr => ?_)
    (fun o ho h => ?_) (fun o ho h => Or.inr (Or.inl (mem_elsV_cons.mpr (mem_elsV_cons.mp h))))
  · rcases List.mem_cons.mp hx with rfl | hx
    · change df ∈ r :: γ at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr ⟨s.g.bo, Nat.le_refl _, hlt, Or.inl ⟨Option.none, hdef⟩⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., hr⟩
    · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, hr⟩
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, defSite_of_get (hget o ho) hi⟩

end Steps

/-- **`DI` does not read the top's ghost** (track U14): `gFam_and` takes the ghost of its FIRST family and asks the
second to be blind, and `CondFam` reads the marks on the top, so a product would be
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
#check @NewWhy.why
#check @CondWhy.step
#check @condFam_neutral
#check @kuStepsIS_condFam
#check @condFam_brn
#check @gBlind_DI
#print axioms condFam_neutral
#print axioms kuStepsIS_condFam
#print axioms condFam_brn
#check @condFam_emit
#check @tw_elEs_noTree
#check @tw_treeEs_move
#check @condFam_hop
#check @condFam_simpleNext
#check @condFam_forl
#print axioms condFam_emit
#print axioms condFam_hop
#print axioms condFam_simpleNext
#print axioms condFam_forl

end Raw
end SkaModel
end Formalization
