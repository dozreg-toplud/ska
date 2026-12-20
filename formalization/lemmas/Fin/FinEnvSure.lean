import lemmas.Fin.FinEnvC
import lemmas.Fin.FinOracleGap

/-! # Items C and E: `sure` from (SURE-READ); the assembly of `EnvOK` of the driver's environment (track FIN, run eight)

* `envOK_sure`: **the field `sure` follows from `SureRead`** and the definition of `+need-soft`, at ANY need
  (`needSoft_atom`: where `+need-soft` is false and a part of the need is missing, there is an axis where
  `+sure-at` is `&` and the subject is an atom).  So the field is not sensitive to the need of the sweep.
* `sureReadAt_none`: an absent entry of `sure.cache` (`[%none ~]`) satisfies (SURE-READ) at a bell whose cape is
  NORMAL (`capeNorm`: no `[| |]`).  At a cape that holds `[| |]` it does not: `+cell-sure` answers `&` there and
  `Fits` lets an atom through (finding 3 of run five, (CAPE-NORM)).
* `sureRead_envOf`: `SureRead` of the driver's environment from (SURE-READ) of every entry of `sure.cache`
  (`SureReadAt`) and (CAPE-NORM) of the bells of the table.
* `envOK_envOf`: **the assembly.**  `EnvOK (envOf ..) (sndOf T.code) T.code` from what is NOT proved in this
  run, each as it stands: `PureOK` (the flags of `+eval-finalized`), `SureRead`, and the two decidable facts of
  the driver's state (no `%lax` and a sock at every need; no `%lax` in a sure need).  `sound`, `sof`, `sofThis`
  and `sure` are discharged.
* `envOK_model`: `EnvOK` and `SureRead` with the test `sofTestS` hold at a table (the witness table of
  `FinOracleGap.lean` with its bell in `nary.cache`): the pair is not empty. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap ordHalves consOrd)

/-! ## 1. Axes -/

/-- Every axis is the rest of an axis that starts into the head, and of one that starts into the tail. -/
theorem axis_child : ∀ z : Nat, 1 ≤ z →
    (∃ w, 2 ≤ w ∧ cap w = 2 ∧ mas w = z) ∧ (∃ w, 2 ≤ w ∧ cap w = 3 ∧ mas w = z) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz
    by_cases h1 : z = 1
    · subst h1
      exact ⟨⟨2, by omega, by simp [cap], by simp [mas]⟩, ⟨3, by omega, by simp [cap], by simp [mas]⟩⟩
    · obtain ⟨⟨w2, hw2, c2, m2⟩, ⟨w3, hw3, c3, m3⟩⟩ := ih (z / 2) (by omega) (by omega)
      have hb : z % 2 ≤ 1 := by omega
      refine ⟨⟨2 * w2 + z % 2, by omega, ?_, ?_⟩, ⟨2 * w3 + z % 2, by omega, ?_, ?_⟩⟩
      · rw [cap_child hw2 hb, c2]
      · rw [mas_child hw2 hb, m2]; omega
      · rw [cap_child hw3 hb, c3]
      · rw [mas_child hw3 hb, m3]; omega

theorem slot?_one (x : Noun) : slot? 1 x = some x := by
  simp [slot?, axisPath, axisPathFuel, slotAtPath]

theorem orB_false {a b : Option Bool} (h : orB a b = some false) : a = some false ∧ b = some false := by
  rcases a with _ | (_ | _) <;> simp_all [orB]

/-! ## 2. `sure` from (SURE-READ) -/

/-- What `needSoft_atom` says of one need. -/
def AtomAt (ned : NeedOrd) : Prop :=
  ∀ (sur : NeedOrd) (k : Sock) (x : Noun), needSoft ned sur k = some false → hasPartsOrd ned x = false →
    ∃ z a, 1 ≤ z ∧ sureAt z sur k = some true ∧ slot? z x = some (Noun.atom a)

theorem needSoft_step {h t : NeedOrd} (ihh : AtomAt h) (iht : AtomAt t) {sur : NeedOrd} {k : Sock} {x : Noun}
    (hs : ((cellSure sur k).bind fun c =>
      if c then orB (needSoft h (ordHed sur) (So.hed k)) (needSoft t (ordTel sur) (So.tel k))
      else some true) = some false)
    (hp : ∀ a b, x = C a b → (hasPartsOrd h a && hasPartsOrd t b) = false) :
    ∃ z a, 1 ≤ z ∧ sureAt z sur k = some true ∧ slot? z x = some (Noun.atom a) := by
  cases hc : cellSure sur k with
  | none => rw [hc] at hs; cases hs
  | some c =>
    rw [hc] at hs
    cases c with
    | false => cases hs
    | true =>
      obtain ⟨hh, ht⟩ := orB_false (by simpa using hs)
      cases x with
      | atom a => exact ⟨1, a, Nat.le_refl 1, by rw [sureAt_one]; exact hc, slot?_one _⟩
      | cell xa xb =>
        have hab := hp xa xb rfl
        rcases Bool.and_eq_false_iff.1 hab with h1 | h1
        · obtain ⟨z, a, hz, s1, s2⟩ := ihh _ _ xa hh h1
          obtain ⟨⟨w, hw, cw, mw⟩, -⟩ := axis_child z hz
          refine ⟨w, a, by omega, ?_, ?_⟩
          · rw [sureAt_step hw, if_pos cw, mw]; exact s1
          · rw [slot?_cap hw]
            show slot? (mas w) (if cap w = 2 then xa else xb) = _
            rw [if_pos cw, mw]; exact s2
        · obtain ⟨z, a, hz, s1, s2⟩ := iht _ _ xb ht h1
          obtain ⟨-, ⟨w, hw, cw, mw⟩⟩ := axis_child z hz
          have hne : ¬ cap w = 2 := by rw [cw]; decide
          refine ⟨w, a, by omega, ?_, ?_⟩
          · rw [sureAt_step hw, if_neg hne, mw]; exact s1
          · rw [slot?_cap hw]
            show slot? (mas w) (if cap w = 2 then xa else xb) = _
            rw [if_neg hne, mw]; exact s2

/-- **Where `+need-soft` is false and the subject lacks a part of the need, `+sure-at` is `&` at an axis where
the subject is an atom.** -/
theorem needSoft_atom : ∀ ned : NeedOrd, AtomAt ned := by
  intro ned
  induction ned with
  | none => intro sur k x _ h; simp [hasPartsOrd] at h
  | this => intro sur k x _ h; simp [hasPartsOrd] at h
  | lax h t _ _ => intro sur k x _ h; simp [hasPartsOrd] at h
  | pair h t ihh iht =>
    intro sur k x hs hp
    exact needSoft_step ihh iht hs (fun a b hx => by subst hx; exact hp)
  | both h t ihh iht =>
    intro sur k x hs hp
    exact needSoft_step ihh iht hs (fun a b hx => by subst hx; exact hp)

/-- (SURE) at a bell and a need from (SURE-READ) of the sure need that `+need-soft` was asked with. -/
theorem sureAt_of_sureReadAt {code : Bell → Option Nomm} {b : Bell} {sur ned : NeedOrd}
    (hsr : SureReadAt code b sur) (hn : needSoft ned sur b.less = some false) : SureAt code b ned := by
  intro nb hcb x hx hp m t r hr
  obtain ⟨z, a, -, h1, h2⟩ := needSoft_atom ned sur b.less x hn hp
  exact hsr nb hcb x hx z a h1 h2 m t r hr

/-- **The field `sure` of `EnvOK` follows from `SureRead`**, at any need. -/
theorem envOK_sure {env : CallEnv} {code : Bell → Option Nomm} (hsr : SureRead env code) :
    ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false → SureAt code b ned :=
  fun b _ _ hn => sureAt_of_sureReadAt (fun nb hcb x hx z a h1 h2 m t r hr => hsr b nb hcb x hx z a h1 h2 m t r hr) hn

/-! ## 3. An absent entry of `sure.cache` -/

/-- (CAPE-NORM) of a sock: its cape holds no `[| |]`. -/
def sockNorm : Sock → Bool
  | Sock.void => true
  | Sock.mk c _ => capeNorm c

theorem fits_hed {k : Sock} {xa xb : Noun} (hn : sockNorm k = true) (hf : SkaModel.Fits k (C xa xb)) :
    sockNorm (So.hed k) = true ∧ SkaModel.Fits (So.hed k) xa := by
  rcases k with _ | ⟨c, d⟩
  · exact hf.elim
  · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
      simp_all [So.hed, Sock.dunno, sockNorm, capeNorm, SkaModel.Fits, FitsCape]
    all_goals
      rcases hf with ⟨h1, h2⟩ | ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, f1, f2⟩
      · rcases hn.1.1 with h | h <;> simp_all
      · assumption

theorem fits_tel {k : Sock} {xa xb : Noun} (hn : sockNorm k = true) (hf : SkaModel.Fits k (C xa xb)) :
    sockNorm (So.tel k) = true ∧ SkaModel.Fits (So.tel k) xb := by
  rcases k with _ | ⟨c, d⟩
  · exact hf.elim
  · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
      simp_all [So.tel, Sock.dunno, sockNorm, capeNorm, SkaModel.Fits, FitsCape]
    all_goals
      rcases hf with ⟨h1, h2⟩ | ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, f1, f2⟩
      · rcases hn.1.1 with h | h <;> simp_all
      · assumption

/-- At a normal sock, `+sure-at` of `[%none ~]` is `&` only where every subject that fits is a cell. -/
theorem sureAt_none_cell : ∀ (z : Nat) (k : Sock) (x : Noun) (a : Nat), sockNorm k = true → SkaModel.Fits k x →
    sureAt z NeedOrd.none k = some true → slot? z x = some (Noun.atom a) → False := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro k x a hn hf h hs
    by_cases h1 : z = 1
    · subst h1
      rw [sureAt_one] at h
      rw [slot?_one] at hs
      cases hs
      rcases k with _ | ⟨c, d⟩
      · exact hf.elim
      · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
          simp_all [cellSure, sockNorm, capeNorm, SkaModel.Fits, FitsCape]
    · by_cases h0 : z = 0
      · subst h0
        rw [sureAt] at h
        simp at h
      · have hz : 2 ≤ z := by omega
        rw [sureAt_step hz] at h
        rw [slot?_cap hz] at hs
        cases x with
        | atom _ => cases hs
        | cell xa xb =>
          have hs' : slot? (mas z) (if cap z = 2 then xa else xb) = some (Noun.atom a) := hs
          by_cases hc : cap z = 2
          · rw [if_pos hc] at h hs'
            exact ih (mas z) (mas_lt z hz) _ xa a (fits_hed hn hf).1 (fits_hed hn hf).2 h hs'
          · rw [if_neg hc] at h hs'
            exact ih (mas z) (mas_lt z hz) _ xb a (fits_tel hn hf).1 (fits_tel hn hf).2 h hs'

/-- **An absent entry satisfies (SURE-READ)** at a bell with a normal cape. -/
theorem sureReadAt_none (code : Bell → Option Nomm) (b : Bell) (hn : sockNorm b.less = true) :
    SureReadAt code b NeedOrd.none :=
  fun _ _ x hx z a h1 h2 _ _ _ _ => (sureAt_none_cell z b.less x a hn hx h1 h2).elim

/-- **`SureRead` of the driver's environment** from (SURE-READ) of every entry of `sure.cache` and (CAPE-NORM) of
the bells of the table. -/
theorem sureRead_envOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache)
    (hcn : ∀ b nb, T.code b = some nb → sockNorm b.less = true)
    (hent : ∀ b sur, get c.sure b = some sur → SureReadAt T.code b sur) :
    SureRead (envOf T scc ml top c) T.code := by
  intro b nb hcb x hx z a hs
  have key : SureReadAt T.code b (sureOf T c b) := by
    unfold sureOf
    split
    · exact sureReadAt_none _ _ (hcn b nb hcb)
    · cases hg : get c.sure b with
      | none => exact sureReadAt_none _ _ (hcn b nb hcb)
      | some sur => exact hent b sur hg
  exact key nb hcb x hx z a hs

/-! ## 4. The assembly -/

/-- **`EnvOK` of the driver's environment**, from what this run does not prove: (PURE), (SURE-READ), and the two
decidable facts of the driver's state. -/
theorem envOK_envOf (T : Tab) (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache)
    (hp : PureOK (envOf T scc ml top c) T.code) (hsr : SureRead (envOf T scc ml top c) T.code)
    (hnd : ∀ b ned, needOf T scc ml top c b = some ned → ordNoLax ned = true ∧ b.less ≠ Sock.void)
    (hsl : ∀ b ned, needOf T scc ml top c b = some ned → sureNoLax (sureOf T c b) = true) :
    EnvOK (envOf T scc ml top c) (sndOf T.code) T.code where
  pure := hp
  sound := sndOf_sound T.code
  sure := envOK_sure hsr
  sof := sofTestS_sof _ _ _
  nolax := fun b ned h => (hnd b ned h).1
  sofThis := fun nom p q b => sofTestS_this _ _ _ nom p q b
  surNoLax := hsl
  bell := fun b ned h => (hnd b ned h).2

/-! ## 5. The pair is not empty -/

/-- The witness table of `FinOracleGap.lean`: one bell, no flag, no jet. -/
def tabW : Tab := ⟨Gap.codeW, Gap.codeW, fun _ => Option.none, fun _ => Option.none, fun _ => Option.none, fun _ => []⟩

/-- Its cache after the compile of its bell: the need `[%none ~]`. -/
def cacheW : Cache := ⟨[(Gap.bW, ⟨NeedOrd.none, 0, HoonMap.empty⟩)], []⟩

/-- **`EnvOK` and `SureRead` with the driver's test hold at a table whose bell has a need**: the hypotheses of
the per-function laws are not empty at `sofTestS`. -/
theorem envOK_model : EnvOK (envOf tabW [] [] [] cacheW) (sndOf Gap.codeW) Gap.codeW ∧
    SureRead (envOf tabW [] [] [] cacheW) Gap.codeW := by
  have hsr : SureRead (envOf tabW [] [] [] cacheW) tabW.code :=
    sureRead_envOf tabW [] [] [] cacheW
      (fun b nb h => by
        have hb : b = Gap.bW := by
          by_cases hb : b = Gap.bW
          · exact hb
          · simp [tabW, Gap.codeW, hb] at h
        subst hb; rfl)
      (fun b sur h => by simp [cacheW, get] at h)
  have hnd : ∀ b ned, needOf tabW [] [] [] cacheW b = some ned → b = Gap.bW ∧ ned = NeedOrd.none := by
    intro b ned h
    by_cases hb : Gap.bW = b
    · subst hb; simp [needOf, tabW, cacheW, get] at h; exact ⟨rfl, h.symm⟩
    · simp [needOf, tabW, cacheW, get, hb] at h
  refine ⟨envOK_envOf tabW [] [] [] cacheW ?_ hsr ?_ ?_, hsr⟩
  · intro b nb h
    rcases h with h | h <;> simp [envOf, tabW] at h
  · intro b ned h
    obtain ⟨rfl, rfl⟩ := hnd b ned h
    exact ⟨rfl, by simp [Gap.bW, Gap.lessW]⟩
  · intro b ned h
    simp [sureOf, tabW, cacheW, get, sureNoLax]

end Drv
end Formalization.SkaModel.RunSpec
