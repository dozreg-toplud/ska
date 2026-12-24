import lemmas.Link.MoldsGen
import lemmas.Link.Lib.All
import lemmas.Link.Lib.Rep
import lemmas.Link.Mold.IntBy
import lemmas.Link.ModelEq.JabLens
import lemmas.Compiler.TreapList
import lemmas.Hoon.DifBy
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

section
variable {ν : Type}

/-! `+dif:by` on the treaps of the model: the text of lemmas/Compiler/DifMap.lean, which stands on a module of the
old tree that no longer builds (lemmas/Ska/CompModel.lean). -/

theorem get_foldl_delMK19 (a : TreapMap mugF ν) : ∀ (ks : List Nat) (k : Nat),
    HoonMap.get (ks.foldl HoonMap.del a) k = if k ∈ ks then none else HoonMap.get a k
  | [], k => by simp
  | x :: xs, k => by
    simp only [List.foldl_cons]
    rw [get_foldl_delMK19 (HoonMap.del a x) xs k, HoonMap.get_del]
    by_cases h1 : k ∈ xs <;> by_cases h2 : k = x <;> simp [h1, h2]

/-- The lookups of `difM`: those of `a` off the keys of `b`. -/
theorem get_difMK19 (a b : TreapMap mugF ν) (k : Nat) :
    HoonMap.get (difM a b) k = if (HoonMap.get b k).isSome then none else HoonMap.get a k := by
  unfold difM
  rw [get_foldl_delMK19]
  simp only [HoonMapKeys.mem_keys]

/-- `+dif:by`'s model on the nouns of two treaps is the noun of `difM`. -/
theorem difByF_hoonMapK19 (f : ν → Noun) (a b : TreapMap mugF ν) :
    difByF mugF (HoonMap.toNoun f a) (HoonMap.toNoun f b) = some (HoonMap.toNoun f (difM a b)) := by
  obtain ⟨out, h, hm, hk⟩ := difByF_spec (isMap_hoonMap f b) _ (isMap_hoonMap f a)
  rw [h]
  congr 1
  apply isMap_ext hm (isMap_hoonMap f _)
  intro x w
  rw [hk]
  simp only [hoonMap_toNoun]
  rw [Tr.Get_toNoun_iff f _ (a.2 f), Tr.Get_toNoun_iff f _ ((difM a b).2 f)]
  constructor
  · rintro ⟨⟨k, v, rfl, ha, rfl⟩, hn⟩
    refine ⟨k, v, rfl, ?_, rfl⟩
    have hb : (HoonMap.get b k).isSome = false := by
      cases e : HoonMap.get b k with
      | none => rfl
      | some u =>
        exact absurd ((Tr.Get_toNoun_iff f _ (b.2 f) _ _).2 ⟨k, u, rfl, e, rfl⟩) (hn (f u))
    rw [← hoonMap_get, get_difMK19, hb]
    exact ha
  · rintro ⟨k, v, rfl, hd, rfl⟩
    rw [← hoonMap_get, get_difMK19] at hd
    split at hd
    · cases hd
    · rename_i hb
      refine ⟨⟨k, v, rfl, hd, rfl⟩, fun w' hw => ?_⟩
      obtain ⟨k', v', hk', hb', rfl⟩ := (Tr.Get_toNoun_iff f _ (b.2 f) _ _).1 hw
      cases hk'
      rw [← hoonMap_get] at hb'
      simp [hb'] at hb

/-- `+dif:by` on the nouns of two treaps gives the noun of `difM`. -/
theorem dif_by_hoonMapK19 (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) (f : ν → Noun)
    (a b : TreapMap mugF ν) :
    nock (C by.dif.battery (C (HoonMap.toNoun f b) (C by.battery (C (HoonMap.toNoun f a) ctx))))
      by.dif.battery = some (HoonMap.toNoun f (difM a b)) :=
  dif_by_gate ctx hc _ _ _ (difByF_hoonMapK19 f a b)

end

/-- `+dif:by` on two values of `cond`: the model's `difM`. -/
theorem difByM_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (a b : TM ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.dif.battery (C (HoonMap.toNoun f b) (C by.battery (C (HoonMap.toNoun f a) layer2))))
      by.dif.battery = some (Tone.zero (HoonMap.toNoun f (difM a b))) :=
  minkR_of_nock lib gul tr (dif_by_hoonMapK19 layer2 gorIn_morIn_layer2 f a b)

/-- A fold in the monad of the model is a fold over pairs. -/
theorem foldlM_pairs {σ : Type} (f : σ → Nat → CM TM σ) : ∀ (l : List Nat) (a : σ) (g : Gen TM),
    (l.foldlM f a : CM TM σ) g = l.foldlM (fun s k => f s.1 k s.2) (a, g)
  | [], _, _ => rfl
  | k :: l, a, g => by
    rw [List.foldlM_cons, List.foldlM_cons]
    change (f a k g).bind (fun r => (l.foldlM f r.1 : CM TM σ) r.2) = (f a k g).bind _
    exact congrArg _ (funext fun r => foldlM_pairs f l r.1 r.2)

theorem sectStep_drop {rid : Nat} {yes : Bool} {made : TM (Nat × List Nat)} {k : Nat} {s s' : SectAcc TM × Gen TM}
    (h : sectStep rid yes made s.1 k s.2 = some s') : s'.2.drop = s.2.drop := by
  unfold sectStep at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h <;> (cases h; rfl)

/-- **`+rep:by` at the two gates of `+sect`** (`yes`: over made-0; else over made-1), from the link of the gate (`hf`,
the row `^2` or `^4`). -/
theorem repSect_l2 (lib : Lib) (yes : Bool) {rid : Nat} {made : TM (Nat × List Nat)} {acc acc' : SectAcc TM} {g g' : Gen TM}
    {ib ot m1 m0 o1b o0b sf sam dbat fr pay mn x bp e bc ctx : Noun}
    (hr : ((HoonMapKeys.keys made).foldlM (sectStep rid yes made) acc : CM TM _) g = some (acc', g'))
    (hd : g.drop = false) (hm : mn = HoonMap.toNoun condNoun made)
    (hx : x = sectAccNoun ib ot m1 m0 o1b o0b sf sam dbat fr pay (acc, g))
    (hf : ∀ (k df : Nat) (tag : List Nat) (y n : List (Option Nat)) (t : List Nat) (tars : TM Nat) (re : Nat)
      (cd : TM (Nat × List Nat)) (bo id bl tg : Noun) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (C (A k) (C (A df) (listNoun A tag)))
        (sectDot y n t tars re cd ib ot m1 m0 o1b o0b sf sam dbat bo id (A 0x6e7572) bl tg fr pay)) bc)) bp
      = some (Tone.zero (sectStepN rid yes k df tag y n t tars re cd ib ot m1 m0 o1b o0b sf sam dbat bo id (A 0x6e7572) bl tg fr pay)))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C by.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (sectAccNoun ib ot m1 m0 o1b o0b sf sam dbat fr pay (acc', g'))) := by
  rw [foldlM_pairs] at hr
  refine repByK_l2 lib condNoun (sectAccNoun ib ot m1 m0 o1b o0b sf sam dbat fr pay)
    (fun k s => sectStep rid yes made s.1 k s.2) (fun s => s.2.drop = false) hr hm hx hd
    (fun k s s' h h' => (sectStep_drop h').trans h) ?_ gul tr
  intro k v hv s s' hs hs' gul tr
  obtain ⟨df, tag⟩ := v
  rw [sectStep_dot hv hs']
  have h := hf k df tag s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.1.1 s.2.re s.2.cond (A s.2.bo) (A s.2.id)
    (HoonMap.toNoun Blob.toNoun s.2.blocks) (HoonMap.toNoun (listNoun A) s.2.tags) gul tr
  unfold sectAccNoun
  rw [hs]
  exact h

end Link
end Formalization
