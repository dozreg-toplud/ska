import lemmas.RunS.RunLerfGate
import lemmas.RunS.RunFamUse

/-!
# The pass of (HOME): the gate and the walk of `+lerf` at blocks that are no soft labels (track RN1, Fable 5.2, run 36)

The first laws below the posts that carry (FAM-HOME): `lerfGate_law` hands back (USES) of the gate since this
run (`UseG`, from the law of `+meet`), and here it is read at the state level.

* `FamHome.atLerfGate`: (FAM-HOME), the frame of the families and (FAM-KEEP) across the gate at a block that is a
  home block of no open call, when the registers of `l` and of the entry's need are in no family.
* `FamHome.atLerfWalk`: the same across the walk over the entries (several OLD blocks, so no single `UseG`): by
  induction, the registers of `l` and of the later entries stay in no family by (FAM-KEEP).

No post cites them yet (the site is `lerf` in `RunLerf.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A block that is a home block of no open call is bare. -/
theorem bare_of_noHome {s : GenSf TM} {x : Nat}
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c x) : Bare s x := by
  refine ⟨?_, fun o c hc _ e => ho o c hc (Or.inr (Or.inl e.symm))⟩
  cases hc : HoonMap.get s.soft x with
  | none => rfl
  | some c => exact absurd (Or.inl rfl) (ho x c hc)

/-- **(FAM-HOME) across the gate of `+lerf`** at a block that is a home block of no open call. -/
theorem FamHome.atLerfGate {N : Nat} {l : Need} {s : GenSf TM} {g' : Gen TM} {x : Nat} {sur : Sure LS}
    (h : FamHome s) (hok : StOK s) (hg : lerfGate l x sur s.g = some ((), g')) (pre : GPre N l s.g x sur)
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c x)
    (hl : ∀ y ∈ flattenNeed l, NoFam s y) (hs : ∀ y ∈ flattenNeed sur.ned, NoFam s y) :
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ ∧ FamKeep s ⟨g', s.soft, s.sofp⟩ := by
  obtain ⟨st, _, _, U⟩ := lerfGate_law hg pre
  obtain ⟨a, b⟩ := h.use hok st U ho (fun y hy => hy.elim (hl y) (hs y))
  exact ⟨a, b, FamKeep.use hok st ho⟩

/-- **(FAM-HOME) across the walk of `+lerf`** over entries at blocks that are home blocks of no open call. -/
theorem FamHome.atLerfWalk {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (s : GenSf TM) (g' : Gen TM),
    FamHome s → StOK s → walkEnts (lerfGate l) ents s.g = some ((), g') → WPre N l s.g ents →
    (∀ e ∈ ents, ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) →
    (∀ y ∈ flattenNeed l, NoFam s y) → (∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, NoFam s y) →
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ ∧ FamKeep s ⟨g', s.soft, s.sofp⟩
  | [], s, g', h, _, hw, _, _, _, _ => by
    obtain ⟨_, hgg⟩ := pureC_some hw
    subst hgg
    exact ⟨h, FamFr.refl s, FamKeep.refl s⟩
  | e :: rest, s, g', h, hok, hw, pre, ho, hl, hs => by
    obtain ⟨u, g1, hg, hw'⟩ := bindC_some hw
    obtain ⟨_, hkr⟩ := List.nodup_cons.1 pre.keys
    have gpre : GPre N l s.g e.o e.sure :=
      ⟨pre.ok, pre.ho e (by simp), pre.hN, pre.lreg, pre.sreg e (by simp), pre.nodup e (by simp),
        pre.lax e (by simp)⟩
    obtain ⟨s1, _, _, _⟩ := lerfGate_law hg gpre
    obtain ⟨h1, f1, k1⟩ := h.atLerfGate hok hg gpre (ho e (by simp)) hl (hs e (by simp))
    have hok1 : StOK ⟨g1, s.soft, s.sofp⟩ :=
      s1.okS s rfl hok (fun y _ (hy : y = e.o) => by rw [hy]; exact bare_of_noHome (ho e (by simp)))
    have wpre : WPre N l g1 rest :=
      ⟨s1.ok pre.ok, Nat.le_trans pre.hN s1.re_le,
        fun y hy => ⟨(pre.lreg y hy).1, Nat.lt_of_lt_of_le (pre.lreg y hy).2 s1.re_le⟩, hkr,
        fun e' he' => Nat.lt_of_lt_of_le (pre.ho e' (by simp [he'])) s1.bo_le,
        fun e' he' y hy => by
          have := pre.sreg e' (by simp [he']) y hy
          refine ⟨this.1, ?_⟩
          rw [s1.cond_old y (Nat.lt_of_lt_of_le this.1 pre.hN)]; exact this.2,
        fun e' he' => pre.nodup e' (by simp [he']), fun e' he' => pre.lax e' (by simp [he'])⟩
    obtain ⟨h2, f2, k2⟩ := FamHome.atLerfWalk rest ⟨g1, s.soft, s.sofp⟩ g' h1 hok1 hw' wpre
      (fun e' he' => ho e' (by simp [he'])) (fun y hy => k1.noFam (hl y hy))
      (fun e' he' y hy => k1.noFam (hs e' (by simp [he']) y hy))
    exact ⟨h2, f1.trans f2 s1.re_le, k1.trans k2⟩

end Formalization.SkaModel.RunSpec
