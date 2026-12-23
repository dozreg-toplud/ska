import lemmas.Fin.FinEnvDef
import lemmas.Total.ColDone

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Item C: the fields of `EnvOK` that are facts of one definition (track FIN, run eight, 2026-12-20)

* `not_envOK_sofTest`, `not_envOK_sofTest_sndOf`: **`EnvOK.sof` is FALSE of an environment whose test is
  `sofTest`** (the model of `SoundFar.lean`, which reads a crash of `+need-soft` or `+hinted` as `|`), as soon
  as `+sound` fails somewhere at a need that is a cell and one bell with the sock `%void` has no cell in its sure
  need.  So every theorem that takes `EnvOK env snd code` was empty at such environments.
* `sofTestS_sof`, `sofTestS_this`: the fields `sof` and `sofThis` of the driver's test `sofTestS`;
  `sofTestS_eq`: the bridge, `sofTestS` is `sofTest` wherever `+need-soft` and the two `+hinted` return.
* `soundFar_sound`, `sndOf_sound`: the field `sound`, a theorem about `soundFar` with NO premise (not even
  `Fits`: the reference runs the nomm of the code table at a direct call). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap ordHalves consOrd)

/-! ## 1. The test `sof` -/

theorem orB3_false : ∀ {a b c : Option Bool}, (orB a (orB b c)).getD true = false →
    a = some false ∧ b = some false ∧ c = some false := by
  intro a b c
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> simp [orB]

theorem orB3_some : ∀ {a b c : Option Bool}, a.isSome = true → b.isSome = true → c.isSome = true →
    (orB a (orB b c)).isSome = true := by
  intro a b c
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> simp [orB]

/-- **The field `sof`** of the driver's test. -/
theorem sofTestS_sof (snd : Nomm → NeedOrd → Bool) (cod : Bell → Option Bool) (sure : Bell → NeedOrd) :
    ∀ nom p q b ned, sofTestS snd cod sure nom p q b ned = false →
      snd nom ned = true ∨ (needSoft ned (sure b) b.less = some false ∧ hinted cod p = some false ∧
        hinted cod q = some false) := by
  intro nom p q b ned h
  unfold sofTestS at h
  cases hs : snd nom ned with
  | true => exact Or.inl rfl
  | false => rw [hs] at h; exact Or.inr (orB3_false (by simpa using h))

/-- **The field `sofThis`** of the driver's test at `+sound` of a code table. -/
theorem sofTestS_this (code : Bell → Option Nomm) (cod : Bell → Option Bool) (sure : Bell → NeedOrd)
    (nom p q : Nomm) (b : Bell) : sofTestS (sndOf code) cod sure nom p q b NeedOrd.this = false := by
  have h := (Total.sndOK_sndOf code nom).2.1
  simp [sofTestS, h]

/-- **The bridge**: where `+need-soft` and the two `+hinted` return, the driver's test is the model `sofTest`
that the checks of track MOD and the totality track use. -/
theorem sofTestS_eq (snd : Nomm → NeedOrd → Bool) (cod : Bell → Option Bool) (sure : Bell → NeedOrd)
    (m p q : Nomm) (c : Bell) (nd : NeedOrd) (h1 : (needSoft nd (sure c) c.less).isSome = true)
    (h2 : (hinted cod p).isSome = true) (h3 : (hinted cod q).isSome = true) :
    sofTestS snd cod sure m p q c nd = sofTest snd cod sure m p q c nd := by
  have h := orB3_some h1 h2 h3
  unfold sofTestS sofTest
  generalize orB (needSoft nd (sure c) c.less) (orB (hinted cod p) (hinted cod q)) = x at h
  cases x with
  | none => cases h
  | some _ => rfl

/-- **`EnvOK.sof` is false at `sofTest`.**  `env.sof` is `sofTest snd cod sure`; `+sound` fails at one nomm and
one need that is a cell; one bell with the sock `%void` has no cell at the root of its sure need (in `sure` and in
`env.sure`).  Then `EnvOK env snd code` does not hold, whatever `code` is. -/
theorem not_envOK_sofTest {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {cod : Bell → Option Bool} {sure : Bell → NeedOrd} (he : env.sof = sofTest snd cod sure)
    {nom : Nomm} {h t : NeedOrd} (hs : snd nom (NeedOrd.pair h t) = false) {f : Noun}
    (h1 : cellSure (sure ⟨Sock.void, f⟩) Sock.void = Option.none)
    (h2 : cellSure (env.sure ⟨Sock.void, f⟩) Sock.void = Option.none) : ¬ EnvOK (gul := gul) env snd code := by
  intro hen
  have hf : env.sof nom (Nomm.n0 1) (Nomm.n0 1) ⟨Sock.void, f⟩ (NeedOrd.pair h t) = false := by
    rw [he]; simp [sofTest, hs, needSoft, h1, orB]
  rcases hen.sof _ _ _ _ _ hf with h3 | ⟨h3, -⟩
  · rw [hs] at h3; cases h3
  · simp [needSoft, h2] at h3

/-- The same at `+sound` of a code table: an environment whose test is `sofTest` on its own sure needs, with one
bell of the sock `%void` whose sure need is `[%none ~]` (every environment built from a finite `sure.cache`),
does not satisfy `EnvOK`. -/
theorem not_envOK_sofTest_sndOf {env : CallEnv} {code code' : Bell → Option Nomm} {cod : Bell → Option Bool}
    {f : Noun} (he : env.sof = sofTest (sndOf code') cod env.sure)
    (hv : env.sure ⟨Sock.void, f⟩ = NeedOrd.none) : ¬ EnvOK (gul := gul) env (sndOf code') code :=
  not_envOK_sofTest (gul := gul) he (nom := Nomm.n2 (Nomm.n0 1) (Nomm.n0 1) Option.none) (h := NeedOrd.none)
    (t := NeedOrd.none) (by simp [sndOf, soundFar, sfAt]) (f := f) (by rw [hv]; rfl) (by rw [hv]; rfl)

/-! ## 2. `+sound-far` is sound -/

/-- A need that asks a cell. -/
def isNL : NeedOrd → Bool
  | NeedOrd.pair _ _ => true
  | NeedOrd.both _ _ => true
  | _ => false

theorem hp_leaf {ned : NeedOrd} (h : isNL ned = false) (v : Noun) : hasPartsOrd ned v = true := by
  cases ned <;> simp_all [isNL, hasPartsOrd]

theorem hp_cell (ned : NeedOrd) (a b : Noun) :
    hasPartsOrd ned (C a b) = (hasPartsOrd (ordHalves ned).1 a && hasPartsOrd (ordHalves ned).2 b) := by
  cases ned <;> simp [hasPartsOrd, ordHalves]

theorem andO_true {a b : Option Bool} (h : andO a b = some true) : a = some true ∧ b = some true := by
  rcases a with _ | (_ | _) <;> simp_all [andO]

theorem consOrd_parts {a b : NeedOrd} {x y : Noun} (h : hasPartsOrd (consOrd a b) (C x y) = true) :
    hasPartsOrd a x = true ∧ hasPartsOrd b y = true := by
  unfold consOrd at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨hp_leaf rfl x, hp_leaf rfl y⟩
  · simpa [hasPartsOrd] using h

theorem edit?_one (x t : Noun) : edit? 1 x t = some x := by
  simp [edit?, axisPath, axisPathFuel, editAtPath]

theorem slot?_zero (x : Noun) : slot? 0 x = Option.none := by
  simp [slot?, axisPath, axisPathFuel]

/-- **`+need-ord-edit` is right**: a noun with the parts of the need of what is put, put into a noun with the
parts of the need of the rest, has the parts of the need. -/
theorem needOrdEdit_parts : ∀ (a : Nat) (ned : NeedOrd) (e : NeedOrd × NeedOrd), needOrdEdit a ned = some e →
    ∀ (x tt r : Noun), edit? a x tt = some r → hasPartsOrd e.1 x = true → hasPartsOrd e.2 tt = true →
      hasPartsOrd ned r = true := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ned e he x tt r hr h1 h2
    rw [needOrdEdit.eq_def] at he
    by_cases ha : a = 1
    · subst ha
      rw [if_pos rfl] at he
      cases he
      rw [edit?_one] at hr
      cases hr
      exact h1
    · rw [if_neg ha] at he
      rcases ned with ⟨h, t⟩ | ⟨h, t⟩ | _ | _ | ⟨h, t⟩
      all_goals first
        | exact hp_leaf rfl r
        | (simp only [] at he
           by_cases hlt : a < 2
           · rw [dif_pos hlt] at he; cases he
           · rw [dif_neg hlt] at he
             have ha2 : 2 ≤ a := by omega
             rw [edit?_cap ha2] at hr
             cases tt with
             | atom _ => cases hr
             | cell th tl =>
               simp only [] at hr
               by_cases hc : cap a = 2
               · rw [if_pos hc] at he hr
                 obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 he
                 obtain ⟨rh, hrh, rfl⟩ := Option.map_eq_some_iff.1 hr
                 obtain ⟨p1, p2⟩ := consOrd_parts h2
                 have := ih (mas a) (mas_lt a ha2) h r' hr' x th rh hrh h1 p1
                 simp [hasPartsOrd, this, p2]
               · rw [if_neg hc] at he hr
                 obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 he
                 obtain ⟨rh, hrh, rfl⟩ := Option.map_eq_some_iff.1 hr
                 obtain ⟨p1, p2⟩ := consOrd_parts h2
                 have := ih (mas a) (mas_lt a ha2) t r' hr' x tl rh hrh h1 p2
                 simp [hasPartsOrd, this, p1])

/-- What a law of `+sound-far` says of one test. -/
def SoundP (code : Bell → Option Nomm) (f : Nomm → NeedOrd → Option Bool) (gul : Noun := A 0) : Prop :=
  ∀ nom ned, f nom ned = some true → ∀ m t x v,
    nommF libT gul code m t x nom = some (Tone.zero v) → hasPartsOrd ned v = true

set_option maxHeartbeats 1600000 in
/-- **One depth of `+sound-far` is sound, the two-table form**: the test reads the table `code`,
the reference runs over a sub-table `code'` of it.  The only case that reads a table is the
direct call: the test finds the callee `nb` in `code`; the reference either finds no callee in
`code'` (then it has no result at all, so nothing is claimed) or finds the same `nb`. -/
theorem sfAt_soundS (code code' : Bell → Option Nomm)
    (hsub : ∀ b n, code' b = some n → code b = some n)
    (dep : Nat) (rec : Nomm → NeedOrd → Option Bool)
    (hrec : SoundP (gul := gul) code' rec) : SoundP (gul := gul) code' (sfAt code dep rec) := by
  intro nom
  induction nom with
  | cons p q ihp ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : andO (sfAt code dep rec p (ordHalves ned).1) (sfAt code dep rec q (ordHalves ned).2) = some true := by
          cases ned <;> simp_all [isNL, sfAt, ordHalves]
        obtain ⟨h1, h2⟩ := andO_true hs'
        simp only [nommF, nommStep] at hr
        obtain ⟨a, ha, hr⟩ := tbind_zero hr
        obtain ⟨b, hb, hr⟩ := tbind_zero hr
        cases hr
        rw [hp_cell, ihp _ h1 m t x a ha, ihq _ h2 m t x b hb]
        rfl
  | n0 a =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have h0 : a = 0 := by cases ned <;> simp_all [isNL, sfAt]
        subst h0
        simp [nommF, nommStep, slot?_zero] at hr
  | n1 k =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true => cases ned <;> simp_all [isNL, sfAt]
  | n2 p q info ihp ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        rcases info with _ | ⟨b, k⟩
        · cases ned <;> simp_all [isNL, sfAt]
        · have hs' : dep ≠ 0 ∧ ∃ nb, code b = some nb ∧ rec nb ned = some true := by
            cases ned <;> simp_all [isNL, sfAt] <;>
              (cases hcb : code b <;> simp_all) <;> (split at hs <;> simp_all)
          obtain ⟨-, nb, hcb, hrb⟩ := hs'
          simp only [nommF, nommStep] at hr
          obtain ⟨s', -, hr⟩ := tbind_zero hr
          obtain ⟨_, -, hr⟩ := tbind_zero hr
          cases hcb' : code' b with
          | none => rw [hcb'] at hr; cases hr
          | some nb' =>
            rw [hcb'] at hr
            have he : nb' = nb := Option.some.inj ((hsub b nb' hcb').symm.trans hcb)
            subst he
            exact hrec nb' ned hrb m t s' v hr
  | n3 p ihp =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true => cases ned <;> simp_all [isNL, sfAt]
  | n4 p ihp =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true => cases ned <;> simp_all [isNL, sfAt]
  | n5 p q ihp ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true => cases ned <;> simp_all [isNL, sfAt]
  | n6 c q r ihc ihq ihr =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : andO (sfAt code dep rec q ned) (sfAt code dep rec r ned) = some true := by
          cases ned <;> simp_all [isNL, sfAt]
        obtain ⟨h1, h2⟩ := andO_true hs'
        simp only [nommF, nommStep] at hr
        obtain ⟨y, -, hr⟩ := tbind_zero hr
        split at hr
        · exact ihq _ h1 m t x v hr
        · exact ihr _ h2 m t x v hr
        · cases hr
  | n7 p q ihp ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : sfAt code dep rec q ned = some true := by cases ned <;> simp_all [isNL, sfAt]
        simp only [nommF, nommStep] at hr
        obtain ⟨s', -, hr⟩ := tbind_zero hr
        exact ihq _ hs' m t s' v hr
  | n10 a w q ihw ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : ∃ e, needOrdEdit a ned = some e ∧
            andO (sfAt code dep rec w e.1) (sfAt code dep rec q e.2) = some true := by
          cases ned <;> simp_all [isNL, sfAt] <;>
            (cases hed : needOrdEdit a _ <;> simp_all) <;> exact ⟨_, _, rfl, hs⟩
        obtain ⟨e, he, h12⟩ := hs'
        obtain ⟨h1, h2⟩ := andO_true h12
        simp only [nommF, nommStep] at hr
        split at hr
        · cases hr
        · obtain ⟨tt, htt, hr⟩ := tbind_zero hr
          obtain ⟨y, hy, hr⟩ := tbind_zero hr
          split at hr
          · cases hr
          · rename_i r' hed
            cases hr
            exact needOrdEdit_parts a ned e he y tt _ hed (ihw _ h1 m t x y hy) (ihq _ h2 m t x tt htt)
  | n11s tag q body ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : sfAt code dep rec q ned = some true := by cases ned <;> simp_all [isNL, sfAt]
        simp only [nommF, nommStep] at hr
        obtain ⟨y, hy, hr⟩ := tbind_zero hr
        cases hr
        exact ihq _ hs' m t x _ hy
  | n11d tag h q body ihh ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : sfAt code dep rec q ned = some true := by cases ned <;> simp_all [isNL, sfAt]
        simp only [nommF, nommStep] at hr
        obtain ⟨c, -, hr⟩ := tbind_zero hr
        obtain ⟨y, hy, hr⟩ := tbind_zero hr
        cases hr
        exact ihq _ hs' m _ x _ hy
  | n12 p q ihp ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true => cases ned <;> simp_all [isNL, sfAt]
  | mean p b q body k ihp ihq =>
    intro ned hs m t x v hr
    cases hn : isNL ned with
    | false => exact hp_leaf hn v
    | true =>
      cases m with
      | zero => cases hr
      | succ m =>
        have hs' : sfAt code dep rec q ned = some true := by cases ned <;> simp_all [isNL, sfAt]
        simp only [nommF, nommStep] at hr
        obtain ⟨c, -, hr⟩ := tbind_zero hr
        obtain ⟨y, hy, hr⟩ := tbind_zero hr
        cases hr
        exact ihq _ hs' m _ x _ hy

/-- **One depth of `+sound-far` is sound** when the depth below is. -/
theorem sfAt_sound (code : Bell → Option Nomm) (dep : Nat) (rec : Nomm → NeedOrd → Option Bool)
    (hrec : SoundP (gul := gul) code rec) : SoundP (gul := gul) code (sfAt code dep rec) :=
  sfAt_soundS (gul := gul) code code (fun _ _ h => h) dep rec hrec

/-- **`+sound-far` over `code` is sound for the reference over a sub-table**, at every depth. -/
theorem soundFar_soundS (code code' : Bell → Option Nomm)
    (hsub : ∀ b n, code' b = some n → code b = some n) :
    ∀ d, SoundP (gul := gul) code' (soundFar code d)
  | 0 => sfAt_soundS (gul := gul) code code' hsub 0 _ (fun _ _ h => by cases h)
  | d + 1 => sfAt_soundS (gul := gul) code code' hsub (d + 1) _ (soundFar_soundS code code' hsub d)

/-- **`+sound-far` is sound** at every depth, on every subject. -/
theorem soundFar_sound (code : Bell → Option Nomm) : ∀ d, SoundP (gul := gul) code (soundFar code d) :=
  soundFar_soundS (gul := gul) code code (fun _ _ h => h)

/-- **The flags of `code` are sound at every sub-table**: a `true` of `+sound` computed on the
table `code` holds of the reference run over any `code'` below it. -/
theorem sndOf_soundS (code code' : Bell → Option Nomm)
    (hsub : ∀ b n, code' b = some n → code b = some n) :
    ∀ nom ned, sndOf code nom ned = true → SoundAt (gul := gul) code' nom ned := by
  intro nom ned h x m t v _ hr
  have h' : soundFar code 3 nom ned = some true := by
    unfold sndOf at h
    cases hh : soundFar code 3 nom ned with
    | none => rw [hh] at h; cases h
    | some b => rw [hh] at h; cases b <;> simp_all
  exact soundFar_soundS (gul := gul) code code' hsub 3 nom ned h' m t x v hr

/-- **The flags of the real table are sound at the empty table** (the form the closure of
`+run` at the empty code table reads as its `EnvOK.sound`). -/
theorem sndOf_sound_empty (code : Bell → Option Nomm) :
    ∀ nom ned, sndOf code nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned :=
  sndOf_soundS (gul := gul) code (fun _ => none) (fun _ _ h => by cases h)

/-- **The field `sound`** of `+sound` on the code table: no premise. -/
theorem sndOf_sound (code : Bell → Option Nomm) :
    ∀ nom ned, sndOf code nom ned = true → SoundAt (gul := gul) code nom ned := by
  intro nom ned h x m t v _ hr
  have h' : soundFar code 3 nom ned = some true := by
    unfold sndOf at h
    cases hh : soundFar code 3 nom ned with
    | none => rw [hh] at h; cases h
    | some b => rw [hh] at h; cases b <;> simp_all
  exact soundFar_sound (gul := gul) code 3 nom ned h' m t x v hr

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.sndOf_sound_empty
