import lemmas.Glue.TabOf

/-!
# `SndFrame` is a theorem (track V1, 2026-12-06)

The hypothesis `hQ : SndFrame ArP inlP` of `full17_top` (`Glue/LeafStable.lean`): after
`+ska-poke`, the two finishers that read `+sound` (`finishLUCH`, `finishLFCS2`) give the same at an
old bell with `snP` of the new table as with `snP` of the old.  Proved here with no hypothesis, at
every `I14` state:

* `annot_callBells`: the direct calls of an annotated nomm are bells of the table (`CodeOK`, the
  clause `codeOK` of Q's `InvB`, so the old table is closed under the direct calls of its nomms);
* (a) **`snP_frame`**: `snP` of a table that keeps the old entries is `snP` of the old table at
  every nomm whose direct calls are old bells (`+sound-far` reads the code table at the calls only:
  `SccLoop.soundFar_mask` with the mask "old bell");
* `inlOf_callInfos`: the direct calls of the nomm of `+inlined` are direct calls of nomms of the
  table (`inlinedM_from`);
* (b) is `Comp.finishLUCH_congr` / `Comp.finishLFCS2_congr` (`Ska/CompEnvCongr.lean`), now
  congruent in `+sound` too (`Comp.SndOn`: the runs ask it at parts of the nomm only);
* (c) **`sndFrame17`**: `SndFrame ArP inlP`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The direct calls of an annotated nomm are bells of the table** (every constructor of `Annot`
annotates the parts; a direct call names a bell with a nomm). -/
theorem annot_callBells {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {n : Nomm}
    (h : Annot lib code P f n) : ∀ c ∈ Comp.callBells n, ∃ nb, code c = some nb := by
  induction h with
  | cons _ _ ihp ihq | indirect _ _ ihp ihq | inline _ _ _ ihp ihq | n5 _ _ ihp ihq | n7 _ _ ihp ihq
  | n9 _ _ ihp ihq | n10 _ _ _ ihp ihq | n11d _ _ ihp ihq | n11c _ _ ihp ihq | mean _ _ _ ihp ihq
  | n12 _ _ ihp ihq =>
    intro c hc
    simp only [Comp.callBells, List.mem_append, List.nil_append] at hc
    exact hc.elim (ihp c) (ihq c)
  | n8 _ _ ihp ihq =>
    intro c hc
    simp only [Comp.callBells, List.mem_append, List.append_nil] at hc
    exact hc.elim (ihp c) (ihq c)
  | n8g _ _ _ ihb ihr ihc =>
    intro c hc
    simp only [Comp.callBells, List.mem_append] at hc
    exact hc.elim (fun h => h.elim (ihb c) (ihr c)) (ihc c)
  | n8l _ _ ihq =>
    intro c hc
    simp only [Comp.callBells, List.mem_append, List.nil_append] at hc
    exact ihq c hc
  | direct _ _ hb _ _ ihp ihq =>
    intro c hc
    simp only [Comp.callBells, List.mem_append, List.mem_singleton] at hc
    rcases hc with (rfl | hc) | hc
    · exact ⟨_, hb⟩
    · exact ihp c hc
    · exact ihq c hc
  | n6 _ _ _ ihp ihq ihr =>
    intro c hc
    simp only [Comp.callBells, List.mem_append] at hc
    exact hc.elim (fun h => h.elim (ihp c) (ihq c)) (ihr c)
  | n3 _ ihp | n4 _ ihp | n11s _ ihp | memo _ _ ihp | six0 _ _ ihp | six1 _ _ ihp => exact ihp
  | n0 | n1 | bare _ | crash _ | fold _ | bareLit _ _ => intro c hc; simp [Comp.callBells] at hc

/-- **(a) The frame of `+sound-far`** (track V2: the core of `snP_frame`, which reads it through
`getD`): a table `L'` that keeps the entries of `L` has the same `+sound-far` as `L` at every nomm
whose direct calls are bells of `L`, when `L` is closed under the direct calls of its nomms
(`soundFar_mask`, the mask "a bell of `L`"). -/
theorem soundFar_frame {L L' : LongB FinMap} (hold : ∀ c n, realOf L.code c = some n → realOf L'.code c = some n)
    (hcl : ∀ c n, realOf L.code c = some n → ∀ c' ∈ Comp.callBells n, (realOf L.code c').isSome = true)
    {m : Nomm} (hm : ∀ c ∈ Comp.callBells m, (realOf L.code c).isSome = true) (nd : NeedOrd) :
    Comp.soundFar (realOf L'.code) 3 m nd = Comp.soundFar (realOf L.code) 3 m nd := by
  have hmask : (fun c => if (realOf L.code c).isSome then realOf L'.code c else Option.none) =
      fun c => if (realOf L.code c).isSome then realOf L.code c else Option.none := by
    funext c
    cases h0 : realOf L.code c with
    | none => rfl
    | some n => simp only [Option.isSome_some, if_true, hold c n h0]
  have hcl' : ∀ c n, (realOf L.code c).isSome = true → realOf L'.code c = some n →
      ∀ c' ∈ Comp.callBells n, (realOf L.code c').isSome = true := by
    intro c n hc hn
    obtain ⟨n0, h0⟩ := Option.isSome_iff_exists.1 hc
    rw [hold c n0 h0] at hn
    obtain rfl := Option.some.inj hn
    exact hcl c _ h0
  rw [← SccLoop.soundFar_mask (fun c => (realOf L.code c).isSome) _ hcl' 3 m nd hm,
    ← SccLoop.soundFar_mask (fun c => (realOf L.code c).isSome) _ (fun c n _ hn => hcl c n hn) 3 m nd hm, hmask]

/-- **(a) The frame of `snP`**: `soundFar_frame` read through `getD` (`+sound` as the runs ask it). -/
theorem snP_frame {L L' : LongB FinMap} (hold : ∀ c n, realOf L.code c = some n → realOf L'.code c = some n)
    (hcl : ∀ c n, realOf L.code c = some n → ∀ c' ∈ Comp.callBells n, (realOf L.code c').isSome = true)
    {m : Nomm} (hm : ∀ c ∈ Comp.callBells m, (realOf L.code c).isSome = true) (nd : NeedOrd) :
    snP L' m nd = snP L m nd := by
  have e : ∀ L0 : LongB FinMap, snP L0 m nd = (Comp.soundFar (realOf L0.code) 3 m nd).getD false := fun L0 => by
    show (Comp.soundFar (Compiler.nommOf (codeNoun flagsOf L0.code)) 3 m nd).getD false = _
    rw [nommOf_codeNoun]
  rw [e, e, soundFar_frame hold hcl hm nd]

/-- **The direct calls of the nomm of `+inlined` are direct calls of nomms of the table.** -/
theorem inlOf_callInfos {L : LongB FinMap} {hot : Bell → Bool} {b : Bell} {nm : Nomm} (hn : inlOf L hot b = some nm)
    {i : Bell × Option Noun} (hi : i ∈ Comp.callInfos nm) :
    ∃ c e, FinMap.get L.code c = some e ∧ i ∈ Comp.callInfos e.nomm := by
  unfold inlOf at hn
  split at hn
  · obtain ⟨b', e', -, he, hc⟩ := (inlinedM_from _ b nm hn).1 i hi
    exact ⟨b', e', he, hc⟩
  · cases hn

/-- The bell of a direct call is among the call bells. -/
theorem callBells_of_infos {nm : Nomm} {i : Bell × Option Noun} (hi : i ∈ Comp.callInfos nm) :
    i.1 ∈ Comp.callBells nm :=
  (mem_callBells_iff nm i.1).2 (callInfos_sub_infos nm i hi)

/-- **Two tables' `+sound`s agree where the runs on `nm` ask** (`Comp.SndOn`) across `+ska-poke`
from an `I14` state, when the direct calls of `nm` are old bells. -/
theorem sndOn_poke {st : PSt} {s f : Noun} {r : Bell × LongB FinMap × Noun × Noun} (hi : I14 st)
    (hp : ArP.skaPoke s f st.long st.jets st.hot = some r) {nm : Nomm}
    (hnm : ∀ c ∈ Comp.callBells nm, (realOf st.long.code c).isSome = true) :
    Comp.SndOn (snP r.2.1) (snP st.long) nm := by
  intro m hm nd
  have hp' := hp
  rw [route17.skaPoke] at hp'
  have hok : CodeOK libP (realOf st.long.code) := hi.2.1.codeOK
  refine snP_frame (fun c n hn => anaArmP_realOf_old hp' hn) (fun c n hn c' hc' => ?_) (fun c hc => ?_) nd
  · obtain ⟨nb, h⟩ := annot_callBells (hok c n hn) c' hc'
    rw [h]; rfl
  · obtain ⟨k, hk⟩ := callBells_infos m c hc
    exact hnm c (callBells_of_infos (hm _ hk))

/-- **(c) `SndFrame ArP inlP` is a theorem** (track V1): the hypothesis `hQ` of `full17_top`.
`mono`: the nomm is the table's (`annot_callBells` on it); `nary`: the nomm of `+inlined`, whose
direct calls are those of nomms of the table (`inlOf_callInfos`), so old bells.  Both by the
congruence of the finishers in `+sound` (`Comp.finishLUCH_congr`, `Comp.finishLFCS2_congr`) at
`sndOn_poke`. -/
theorem sndFrame17 : SndFrame ArP inlP where
  mono := fun st s f r b nm env hi hp hb hh => by
    have hok : CodeOK libP (realOf st.long.code) := hi.2.1.codeOK
    have hnm : ∀ c ∈ Comp.callBells nm, (realOf st.long.code c).isSome = true := fun c hc => by
      obtain ⟨nb, h⟩ := annot_callBells (hok b nm hb) c hc
      rw [h]; rfl
    exact Comp.finishLUCH_congr ⟨fun i _ => Comp.EnvAt.refl _ _ _ _, fun _ _ => rfl, fun _ _ _ => rfl⟩
      (sndOn_poke hi hp hnm)
  nary := fun st s f r b nb nm env ord cape bake pes hi hp hb hn => by
    have hok : CodeOK libP (realOf st.long.code) := hi.2.1.codeOK
    have hnm : ∀ c ∈ Comp.callBells nm, (realOf st.long.code c).isSome = true := fun c hc => by
      obtain ⟨k, hk⟩ := callBells_infos nm c hc
      obtain ⟨c0, e, he, hc0⟩ := inlOf_callInfos hn hk
      have hr : realOf st.long.code c0 = some e.nomm := by
        show (Treap.get st.long.code c0).map (·.nomm) = _
        rw [show Treap.get st.long.code c0 = some e from he]; rfl
      obtain ⟨nb', h⟩ := annot_callBells (hok c0 e.nomm hr) c (callBells_of_infos hc0)
      rw [h]; rfl
    exact Comp.finishLFCS2_congr TreapMap.tap ⟨fun i _ => Comp.EnvAt.refl _ _ _ _, fun _ _ => rfl, fun _ _ _ => rfl⟩
      (fun _ _ _ => rfl) (sndOn_poke hi hp hnm) ord cape bake pes fun _ _ => rfl

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.annot_callBells
open Formalization SkaModel Glue in
#check @Glue.snP_frame
open Formalization SkaModel Glue in
#check @Glue.soundFar_frame
open Formalization SkaModel Glue in
#check @Glue.inlOf_callInfos
open Formalization SkaModel Glue in
#check @Glue.sndOn_poke
open Formalization SkaModel Glue in
#check @Glue.sndFrame17
open Formalization SkaModel Glue in
#print axioms Glue.sndFrame17
