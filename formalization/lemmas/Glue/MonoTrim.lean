import lemmas.Glue.MonoLeavesGuard
import lemmas.Glue.GuardFinal
import lemmas.Glue.StraightRen
import lemmas.Ska.RawStRunLCH

/-!
# `TrimBr` of the hinted whole-subject finish from the raw run (track HT1, 2026-12-09)

`MonoEntry` (`Glue/MonoLeaves.lean`) asks of the whole-subject straight `finishLUCH env snd nm` the
bracket of its trace hints, `∃ K, TrimBr c.blocks K` (`monoEntry_of`'s `hB`, with `ReadsIn`).  The
straight is the raw state the top `+kerf` leaves, its block `o` moved to `0` and the registers renamed
(`+to-straight`'s renaming path: `toStraightF_run`, the chase of the bypassable blocks).  Here the
bracket is carried through that last step:

* `renKey`, `renStk`: a renaming of the registers on a trace key and a stack of frames; `traceKey_ren`,
  **`brOp_ren`**, **`brBody_ren`**: `brOp` / `brBody` commute with `renPole` (a pop of a key on top stays a
  pop of the renamed key on top);
* `BrFrom bl o K`: the bracket on every block reachable from `o`, the stack empty at `o`;
* **`trimBr_renStart`**: `BrFrom blocks o K` (with `DownRk`) gives `TrimBr` of `renameBlocks` of the
  blocks with `o` moved to `0`, at the stacks of `K` renamed (a chase passes only bypassable blocks, whose
  empty body hands their stack on);
* **`trimBr_toStraight`**: the same at `+to-straight` of one input register, from `RawSt`;
* **`RunBrH`** (the named run fact, OPEN, EXECUTED by `checks/Glue/MonoTrimCheck.lean`): `BrFrom` of the
  raw blocks at the state the top `+kerf` of `runLCH env snd true ~` hands on (`LUFin`), at its block;
* **`trimBr_finishLUCH`**: `∃ K, TrimBr` of `finishLUCH env snd nm` from `RunBrH` (and `rawSt_luFin`, a
  theorem).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy Raw

/-! ## Renaming the registers of the frames -/

/-- The registers of a trace key renamed (`renPole` on the ops that push and pop it). -/
def renKey (f : Nat → Nat) : TKey → TKey
  | TKey.clue n p => TKey.clue n (f p)
  | TKey.defer a v fn => TKey.defer a (v.map f) fn
  | TKey.konst n fn => TKey.konst n fn

/-- A stack of frames renamed. -/
def renStk (f : Nat → Nat) (g : List (Option TKey)) : List (Option TKey) := g.map (Option.map (renKey f))

theorem traceKey_ren (f : Nat → Nat) (op : Pole) :
    traceKey (renPole f op) = (traceKey op).map fun x => (x.1, renKey f x.2) := by
  cases op <;> simp only [renPole, traceKey] <;> (try split) <;> simp_all [renKey]

/-- **`brOp` commutes with a renaming** (a pop of the key on top stays one). -/
theorem brOp_ren (f : Nat → Nat) {g g' : List (Option TKey)} {op : Pole} (h : brOp g op = some g') :
    brOp (renStk f g) (renPole f op) = some (renStk f g') := by
  unfold brOp at h ⊢
  rw [traceKey_ren]
  rcases e : traceKey op with _ | ⟨b, k⟩
  · rw [e] at h
    simp only [Option.map_none]
    cases op with
    | hdp n p fn =>
      simp only [renPole] at h ⊢
      by_cases hs : stopTag n = true
      · rw [if_pos hs] at h ⊢; cases h; rfl
      · rw [if_neg hs] at h ⊢; cases h; rfl
    | hde n p fn =>
      simp only [renPole] at h ⊢
      by_cases hs : stopTag n = true
      · rw [if_pos hs] at h ⊢
        rcases g with _ | ⟨_ | k', g0⟩
        · cases h
        · cases h; rfl
        · cases h
      · rw [if_neg hs] at h ⊢; cases h; rfl
    | _ => simp only [renPole] at h ⊢; cases h; rfl
  · rw [e] at h
    simp only [Option.map_some]
    cases b with
    | true => cases h; rfl
    | false =>
      rcases g with _ | ⟨_ | k', g0⟩
      · cases h
      · cases h
      · simp only at h ⊢
        by_cases hk : k' = k
        · rw [if_pos hk] at h; cases h; subst hk; simp [renStk]
        · rw [if_neg hk] at h; cases h

/-- **`brBody` commutes with a renaming.** -/
theorem brBody_ren (f : Nat → Nat) :
    ∀ (l : List Pole) {g g' : List (Option TKey)}, brBody g l = some g' →
      brBody (renStk f g) (l.map (renPole f)) = some (renStk f g')
  | [], g, g', h => by simp only [brBody] at h; cases h; rfl
  | op :: l, g, g', h => by
    simp only [brBody, Option.bind_eq_some_iff] at h
    obtain ⟨g1, h1, h2⟩ := h
    simp only [List.map_cons, brBody, brOp_ren f h1, Option.bind_some]
    exact brBody_ren f l h2

/-! ## The bracket from a block, carried through `+to-straight` -/

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The trace hints bracketed from block `o`**: a stack of open frames at every block reachable from
`o`, empty at `o`, that the body takes to the stack of every jump target (`TrimBr` from `o`). -/
def BrFrom (bl : Map Blob) (o : Nat) (K : Nat → List (Option TKey)) : Prop :=
  K o = [] ∧ ∀ x b, RFrom bl o x → HoonMap.get bl x = some b →
    ∃ g, brBody (K x) b.body = some g ∧ ∀ j ∈ getJmps b.fin, K j.there = g

/-- A block `keepBlock` keeps: its registers renamed, its end chased. -/
theorem keepBlock_some {bs : Map Blob} {f : Nat → Nat} {k : Nat} {b b' : Blob}
    (h : keepBlock bs f k b = some (some b')) :
    ∃ fin', chaseFin bs f b.fin = some fin' ∧ b' = ⟨b.par.map f, b.body.map (renPole f), fin'⟩ := by
  unfold keepBlock at h
  split at h
  · cases h
  · obtain ⟨fin', hf, e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fin', hf, (Option.some.inj e).symm⟩

variable [HoonMapKeys Map]

/-- **`TrimBr` of the renaming path** of `+to-straight` (the start `o` moved to `0`, the registers
renamed by any `f`, the jumps chased past the bypassable blocks) from `BrFrom` at `o`. -/
theorem trimBr_renStart {blocks : Map Blob} {o : Nat} {start : Blob} {ρ : Nat → Nat}
    (hd : DownRk ρ blocks) (hst : HoonMap.get blocks o = some start) {K : Nat → List (Option TKey)}
    (hB : BrFrom blocks o K) {f : Nat → Nat} {new : Map Blob}
    (hn : renameBlocks (HoonMap.put (HoonMap.del blocks o) 0 start) f = some new) :
    TrimBr new fun x => renStk f (K (if x = 0 then o else x)) := by
  have ho1 : 1 ≤ o := (hd o start hst).1
  generalize hbs : HoonMap.put (HoonMap.del blocks o) 0 start = bs at hn
  have hbso : HoonMap.get bs o = Option.none := by
    simp [← hbs, HoonMap.get_put, HoonMap.get_del, show o ≠ 0 by omega]
  have hbsk : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get blocks k := fun k h0 hk => by
    simp [← hbs, HoonMap.get_put, HoonMap.get_del, h0, hk]
  -- a block of the output is a block of the raw map at its label (`o` for `0`), kept
  have OUT : ∀ y b', HoonMap.get new y = some b' → ∃ b fin', HoonMap.get blocks (if y = 0 then o else y) = some b ∧
      chaseFin bs f b.fin = some fin' ∧ b' = ⟨b.par.map f, b.body.map (renPole f), fin'⟩ := by
    intro y b' hy
    obtain ⟨b, hb, hk⟩ := renameBlocks_get hn hy
    obtain ⟨fin', hf, rfl⟩ := keepBlock_some hk
    refine ⟨b, fin', ?_, hf, rfl⟩
    by_cases y0 : y = 0
    · subst y0
      have h0 : HoonMap.get bs 0 = some start := by simp [← hbs, HoonMap.get_put]
      rw [h0] at hb; cases hb; rw [if_pos rfl]; exact hst
    · have yo : y ≠ o := fun e => by rw [e, hbso] at hb; cases hb
      rw [if_neg y0, ← hbsk y y0 yo]; exact hb
  -- along a chase from a reachable jump: the target is reachable, not `0`, with the same stack
  have CH : ∀ (g : List (Option TKey)) (j : Jmp) br j', chase bs br j = some j' →
      1 ≤ j.there → RFrom blocks o j.there → K j.there = g →
      1 ≤ j'.there ∧ RFrom blocks o j'.there ∧ K j'.there = g := by
    intro g j br j' hc h1 hr hk
    refine chase_step bs br (fun j => 1 ≤ j.there ∧ RFrom blocks o j.there ∧ K j.there = g) ?_ j j' hc ⟨h1, hr, hk⟩
    intro j b t hb hby ha ht ⟨h1, hr, hk⟩
    have jo : j.there ≠ o := fun e => by rw [e, hbso] at hb; cases hb
    rw [hbsk _ (by omega) jo] at hb
    have htm : t ∈ getJmps b.fin := by rw [ht]; simp [getJmps]
    refine ⟨((hd _ b hb).2 t (by rw [← getJmps_eq]; exact htm)).1, hr.trans (RFrom.step hb htm (RFrom.refl _)), ?_⟩
    obtain ⟨g1, hg1, hj⟩ := hB.2 _ b hr hb
    rw [bypassable_body hby] at hg1
    simp only [brBody] at hg1; cases hg1
    rw [hj t htm, hk]
  -- every reachable label of the output is reachable from `o` at its raw label
  have RE : ∀ y, Reach new y → RFrom blocks o (if y = 0 then o else y) := by
    intro y hy
    induction hy with
    | zero => rw [if_pos rfl]; exact RFrom.refl _
    | @jump y0 b0' j'' _ hb0' hj'' ih =>
      obtain ⟨b0, fin', hb0, hf, rfl⟩ := OUT y0 b0' hb0'
      obtain ⟨j, hj, br, j', hc, rfl⟩ := chaseFin_jmps hf j'' hj''
      have h1 : 1 ≤ j.there := ((hd _ b0 hb0).2 j (by rw [← getJmps_eq]; exact hj)).1
      obtain ⟨h1', hr', -⟩ := CH (K j.there) j br j' hc h1 (ih.trans (RFrom.step hb0 hj (RFrom.refl _))) rfl
      rw [show (renJmp f j').there = j'.there from rfl, if_neg (show j'.there ≠ 0 by omega)]
      exact hr'
  refine ⟨by simp [hB.1, renStk], fun y b' hy hb' => ?_⟩
  obtain ⟨b0, fin', hb0, hf, rfl⟩ := OUT y b' hb'
  obtain ⟨g, hg, hj⟩ := hB.2 _ b0 (RE y hy) hb0
  refine ⟨renStk f g, brBody_ren f b0.body hg, fun j'' hj'' => ?_⟩
  obtain ⟨j, hjm, br, j', hc, rfl⟩ := chaseFin_jmps hf j'' hj''
  have h1 : 1 ≤ j.there := ((hd _ b0 hb0).2 j (by rw [← getJmps_eq]; exact hjm)).1
  obtain ⟨h1', -, hk'⟩ := CH g j br j' hc h1 ((RE y hy).trans (RFrom.step hb0 hjm (RFrom.refl _))) (hj j hjm)
  show renStk f (K (if (renJmp f j').there = 0 then o else (renJmp f j').there)) = renStk f g
  rw [show (renJmp f j').there = j'.there from rfl, if_neg (show j'.there ≠ 0 by omega), hk']

end

/-! ## The named run fact and the finish -/

section
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`TrimBr` of `+to-straight` of one input register** from `RawSt` and `BrFrom` at the start. -/
theorem trimBr_toStraight {cond : Map (Nat × List Nat)} {blocks : Map Blob} {o sub : Nat} {c : Straight Map}
    (h : toStraightF cond blocks (Need.this sub) o = some c) (hR : RawSt blocks) {K : Nat → List (Option TKey)}
    (hB : BrFrom blocks o K) : ∃ K, TrimBr c.blocks K := by
  obtain ⟨⟨ρ, hd⟩, -, -⟩ := hR
  rw [toStraightF_run _ _ _ (by simp [isRun, flattenNeed])] at h
  obtain ⟨start, hst, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨new, hnew, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, trimBr_renStart hd hst hB hnew⟩

end

section
variable (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map]

/-- **Named run fact (OPEN, EXECUTED `checks/Glue/MonoTrimCheck.lean`)**: at the state `+compile-unary`'s
run with hints and the top `+kerf` hand to `+to-straight` (`LUFin`: `runLCH env snd true ~` toward `%done`
from `gen0`, `+kerf` with block `o`), the trace hints are bracketed on every block reachable from `o`, from
the empty stack. -/
def RunBrH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ o sub (g : Comp.Gen Map), LUFin (S := S) env snd nm o sub g → ∃ K, BrFrom g.blocks o K

variable {S Map}

/-- **`TrimBr` of the whole-subject straight with hints** from `RunBrH`. -/
theorem trimBr_finishLUCH {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} (hR : RunBrH S Map env snd nm)
    {c : Straight Map} (h : finishLUCH (S := S) env snd nm = some c) : ∃ K, TrimBr c.blocks K := by
  obtain ⟨o, sub, g, hf, h⟩ := luFin_of h
  obtain ⟨K, hK⟩ := hR o sub g hf
  exact trimBr_toStraight h (rawSt_luFin hf) hK

end

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.renKey
open Formalization SkaModel Glue in
#check @Glue.brOp_ren
open Formalization SkaModel Glue in
#check @Glue.brBody_ren
open Formalization SkaModel Glue in
#check @Glue.BrFrom
open Formalization SkaModel Glue in
#check @Glue.trimBr_renStart
open Formalization SkaModel Glue in
#check @Glue.RunBrH
open Formalization SkaModel Glue in
#check @Glue.trimBr_toStraight
open Formalization SkaModel Glue in
#check @Glue.trimBr_finishLUCH
open Formalization SkaModel Glue in
#print axioms Glue.trimBr_finishLUCH
