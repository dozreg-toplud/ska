import lemmas.Link.MoldsGen
import lemmas.Link.Lib.All
import lemmas.Link.Lib.Rep
import lemmas.Run.Model.Ska.CompLazyRun

/-!
# `+sect` (helper k19): the two `rep:by` gates over the proxies the branches made

Hoon 5957.  The accumulator of the two `rep`s is the whole subject (`dot`): `[args tars inside-branch o-target made-1
made-0 o-1-beg o-0-beg <+sect gate core>]`, the state `gen` in the context of the gate.  `sectDot` is that noun;
`sectStepN` is the product of one step (Hoon 6004..6016 with `yes`, 6022..6034 without), `sectStep_dot` says that it is
the model's `sectStep`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon Pill

abbrev TM := TreapMap Hoon.mugF

/-- `inside-branch`: is a tag of the block inside the region `rid`? -/
def insideN (rid : Nat) (tag : List Nat) : Bool := tag.any (· == rid)

/-- The formula of `inside-branch` (the row `s6/comp/$/sect/$/^0/$` of a table). -/
def insideFol : Noun := (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

/-- The subject of `+sect` under its `rep`s: what a step writes (`args`, `tars`, `re`, `cond`), the rest any nouns. -/
noncomputable def sectDot (y n : List (Option Nat)) (t : List Nat) (tars : TM Nat) (re : Nat) (cd : TM (Nat × List Nat))
    (ib ot m1 m0 o1b o0b sf sam dbat bo id mode bl tg fr pay : Noun) : Noun :=
  C (C (listNoun (unitNoun A) y) (C (listNoun (unitNoun A) n) (listNoun A t)))
    (C (HoonMap.toNoun A tars) (C ib (C ot (C m1 (C m0 (C o1b (C o0b (C sf (C sam (C dbat
      (C (C (A re) (C bo (C id (C mode (C bl (C tg (C (HoonMap.toNoun condNoun cd) fr))))))) pay)))))))))))

/-- One step of a `rep` of `+sect`, on the noun of its accumulator. -/
noncomputable def sectStepN (rid : Nat) (yes : Bool) (k df : Nat) (tag : List Nat) (y n : List (Option Nat)) (t : List Nat)
    (tars : TM Nat) (re : Nat) (cd : TM (Nat × List Nat))
    (ib ot m1 m0 o1b o0b sf sam dbat bo id mode bl tg fr pay : Noun) : Noun :=
  if insideN rid tag = true then sectDot y n t tars re cd ib ot m1 m0 o1b o0b sf sam dbat bo id mode bl tg fr pay
  else match HoonMap.get tars df with
    | some u => sectDot y n t tars re (HoonMap.put cd k (u, tag)) ib ot m1 m0 o1b o0b sf sam dbat bo id mode bl tg fr pay
    | Option.none =>
      sectDot (if yes = true then some df :: y else Option.none :: y) (if yes = true then Option.none :: n else some df :: n)
        (re :: t) (HoonMap.put tars df re) (re + 1) (HoonMap.put cd k (re, tag))
        ib ot m1 m0 o1b o0b sf sam dbat bo id mode bl tg fr pay

/-- The accumulator of the model as the noun of `dot`. -/
noncomputable def sectAccNoun (ib ot m1 m0 o1b o0b sf sam dbat fr pay : Noun) (s : SectAcc TM × Gen TM) : Noun :=
  sectDot s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.1.1 s.2.re s.2.cond ib ot m1 m0 o1b o0b sf sam dbat
    (A s.2.bo) (A s.2.id) (modeNoun s.2.drop) (HoonMap.toNoun Blob.toNoun s.2.blocks)
    (HoonMap.toNoun (listNoun A) s.2.tags) fr pay

/-- **The step on nouns is the model's `sectStep`.** -/
theorem sectStep_dot {rid : Nat} {yes : Bool} {made : TM (Nat × List Nat)} {k df : Nat} {tag : List Nat}
    (hm : HoonMap.get made k = some (df, tag)) {s s' : SectAcc TM × Gen TM}
    (h : sectStep rid yes made s.1 k s.2 = some s') (ib ot m1 m0 o1b o0b sf sam dbat fr pay : Noun) :
    sectAccNoun ib ot m1 m0 o1b o0b sf sam dbat fr pay s' =
      sectStepN rid yes k df tag s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.1.1 s.2.re s.2.cond ib ot m1 m0 o1b o0b sf sam dbat
        (A s.2.bo) (A s.2.id) (modeNoun s.2.drop) (HoonMap.toNoun Blob.toNoun s.2.blocks)
        (HoonMap.toNoun (listNoun A) s.2.tags) fr pay := by
  obtain ⟨⟨tars, y, n, t⟩, g⟩ := s
  unfold sectStep at h
  unfold sectStepN insideN
  simp only [hm] at h
  split at h
  · rename_i hi; cases h; rw [if_pos hi]; rfl
  · rename_i hi
    rw [if_neg hi]
    split at h
    · rename_i u hu; cases h; simp only [hu]; rfl
    · rename_i hu; cases h; simp only [hu]; cases yes <;> rfl

/-- `+put:by` on `cond.gen`, the value written out. -/
theorem putCond_l2 (lib : Lib) (m : TM (Nat × List Nat)) (k t : Nat) (tag : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (C (A t) (listNoun A tag))) (C by.battery (C (HoonMap.toNoun condNoun m) layer2))))
      by.put.battery = some (Tone.zero (HoonMap.toNoun condNoun (HoonMap.put m k (t, tag)))) :=
  putBy_l2 lib condNoun m k (t, tag) gul tr

/-- `+put:by` on `tars`. -/
theorem putTars_l2 (lib : Lib) (m : TM Nat) (k t : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (A t)) (C by.battery (C (HoonMap.toNoun A m) layer2))))
      by.put.battery = some (Tone.zero (HoonMap.toNoun A (HoonMap.put m k t))) :=
  putBy_l2 lib A m k t gul tr

end Link
end Formalization
