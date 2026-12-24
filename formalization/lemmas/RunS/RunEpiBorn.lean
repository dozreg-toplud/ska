import lemmas.RunS.RunEpiPath
import lemmas.RunS.RunBorn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (EPI-DOM) at the birth of a call

(Track RN1, thirty-fourth run, Fable 5.2, 2026-12-21.)

The clauses of `RunEpiPath.lean` across `bornS s1 B c region` (the block of the call `B`, `+soft-new`,
`+soft-bond`): the head at `bo-gen + 3` hops to the block of the bond at `bo-gen + 2`, which hops to `last` at
`bo-gen + 1`, which hops to the block of the call at `bo-gen`; the call goes on at `c.out`.

* `CallExt.pfr`, `CallExt.recFr`, `PFr.born`, `RecFr.born`: nothing old changes.
* `EJ.born`: the frame of the edges (the twin of `bornS_jmps`).
* `ThP.born`: a way from the head to an old block goes on from a target of `B` or from `c.out`.
* `born_head_free`: the head is not behind the epilogue of the call just born (its one jump is to the block of
  the bond).
* `BornP.born`: the clause of the calls born since `n` behind the birth, at the head.  It asks of the new call
  that no block below `n` reaches its epilogue in the state before (the epilogue is the target of the goal of
  the hinted formula, a block that nothing jumped to when it was made).

NO LAW CARRIES THESE CLAUSES YET (see `RunEpiPath.lean`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- An edge as a jump target of the open code or the `out` of a call. -/
theorem Edge.targ {s : GenSf TM} {u y : Nat} (he : Edge s u y) :
    (∃ b, HoonMap.get (unpM s.g) u = some b ∧ y ∈ finTargets b.fin) ∨
      (∃ c, HoonMap.get s.soft u = some c ∧ c.kin ≠ 1 ∧ c.out = y) := by
  rcases he with ⟨b, j, hb, hj, rfl⟩ | h
  · exact Or.inl ⟨b, hb, by rw [finTargets_jmps]; exact List.mem_map_of_mem hj⟩
  · exact Or.inr h

/-- **The path frame of blocks that change nothing old** (`CallExt`). -/
theorem CallExt.pfr {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) (hok : StOK s1) :
    PFr s1.g.bo s1 s3 := PFr.of_lt hok X.frame X.soft_old

theorem CallExtX.pfr {ex : Nat → Prop} {s1 s3 : GenSf TM} {region : List Nat} (X : CallExtX ex s1 s3 region)
    (hok : StOK s1) : PFr s1.g.bo s1 s3 := PFr.of_lt hok X.frame X.soft_old

theorem CallExt.recFr {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) :
    RecFr s1.g.bo s1 s3 := RecFr.of_lt X.soft_old

section born
variable (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat)

theorem PFr.born (hok : StOK s1) : PFr s1.g.bo s1 (bornS s1 B c region) :=
  PFr.of_lt hok
    (fun o ho => by
      rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    (fun o ho => by rw [bornS_soft, if_neg (by omega), if_neg (by omega)])

theorem RecFr.born : RecFr s1.g.bo s1 (bornS s1 B c region) := fun x c' hx hc' => by
  rw [bornS_soft, if_neg (by omega), if_neg (by omega)] at hc'
  exact ⟨c', hc', rfl, rfl⟩

/-- The one jump of the head is to the block of the bond. -/
theorem edge_born_head (hok : StOK s1) {y : Nat} (he : Edge (bornS s1 B c region) (s1.g.bo + 3) y) :
    y = s1.g.bo + 2 := by
  rcases he.targ with ⟨b, hb, hy⟩ | ⟨c', hc', _, _⟩
  · rw [bornS_unpM, if_pos rfl] at hb
    cases hb
    simpa [hopB, finTargets, jmp0] using hy
  · rw [bornS_soft, if_neg (by omega), if_neg (by omega), hok.soft_none (by omega)] at hc'
    cases hc'

/-- The block of the bond hops to `last`, and the call goes on at `c.out`. -/
theorem edge_born_bond {y : Nat} (he : Edge (bornS s1 B c region) (s1.g.bo + 2) y) :
    y = s1.g.bo + 1 ∨ (c.kin ≠ 1 ∧ y = c.out) := by
  rcases he.targ with ⟨b, hb, hy⟩ | ⟨c', hc', hk, e⟩
  · rw [bornS_unpM, if_neg (by omega), if_pos rfl] at hb
    cases hb
    exact Or.inl (by simpa [hopB, finTargets, jmp0] using hy)
  · rw [bornS_soft, if_pos rfl] at hc'
    cases hc'
    exact Or.inr ⟨hk, e.symm⟩

theorem edge_born_last (hok : StOK s1) {y : Nat} (he : Edge (bornS s1 B c region) (s1.g.bo + 1) y) :
    y = s1.g.bo := by
  rcases he.targ with ⟨b, hb, hy⟩ | ⟨c', hc', _, _⟩
  · rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_pos rfl] at hb
    cases hb
    simpa [hopB, finTargets, jmp0] using hy
  · rw [bornS_soft, if_neg (by omega), if_neg (by omega), hok.soft_none (by omega)] at hc'
    cases hc'

theorem edge_born_plain {y : Nat} (he : Edge (bornS s1 B c region) s1.g.bo y) : y ∈ finTargets B.fin := by
  rcases he.targ with ⟨b, hb, hy⟩ | ⟨c', hc', _, _⟩
  · rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at hb
    cases hb
    simpa only [renBlob, finTargets_renFin] using hy
  · rw [bornS_soft, if_neg (by omega), if_pos rfl] at hc'
    cases hc'

/-- **The frame of the edges of a birth** (the twin of `bornS_jmps`): the hop blocks go to new blocks; the block
of the call and the call go where `B` and `c` do. -/
theorem EJ.born (hok : StOK s1) {T : Nat → Prop} (hB : ∀ t ∈ finTargets B.fin, s1.g.bo ≤ t ∨ T t)
    (hout : c.kin ≠ 1 → s1.g.bo ≤ c.out ∨ T c.out) : EJ s1.g.bo s1 (bornS s1 B c region) T := by
  have hold : ∀ u t, u < s1.g.bo → (Edge (bornS s1 B c region) u t ↔ Edge s1 u t) := by
    intro u t hu
    have e1 : HoonMap.get (unpM (bornS s1 B c region).g) u = HoonMap.get (unpM s1.g) u := by
      rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e2 : HoonMap.get (bornS s1 B c region).soft u = HoonMap.get s1.soft u := by
      rw [bornS_soft, if_neg (by omega), if_neg (by omega)]
    unfold Edge
    rw [e1, e2]
  have new : ∀ t, s1.g.bo ≤ t ∨ T t → (s1.g.bo ≤ t ∧ (fun _ : Nat => (none : Option Nat)) t = none) ∨
      (t < s1.g.bo ∧ T t) := fun t h => by
    rcases Nat.lt_or_ge t s1.g.bo with h2 | h2
    · exact Or.inr ⟨h2, h.resolve_left (by omega)⟩
    · exact Or.inl ⟨h2, rfl⟩
  refine ⟨fun _ => none, ⟨fun u t hu he => ?_, (fun _ _ _ _ hc _ => by cases hc), fun u t hu _ he => ?_,
    (fun _ _ _ hc => by cases hc), fun y t he => ⟨y, ((hold y t (Edge.lt hok he).1).2 he)⟩⟩⟩
  · have he0 := (hold u t hu).1 he
    exact Or.inl ⟨(Edge.lt hok he0).2, he0⟩
  · by_cases h3 : u = s1.g.bo + 3
    · subst h3
      exact new t (Or.inl (by rw [edge_born_head s1 B c region hok he]; omega))
    by_cases h2 : u = s1.g.bo + 2
    · subst h2
      rcases edge_born_bond s1 B c region he with e | ⟨hk, e⟩
      · exact new t (Or.inl (by omega))
      · rw [e]; exact new _ (hout hk)
    by_cases h1 : u = s1.g.bo + 1
    · subst h1
      exact new t (Or.inl (by rw [edge_born_last s1 B c region hok he]; exact Nat.le_refl _))
    by_cases h0 : u = s1.g.bo
    · subst h0
      exact new t (hB t (edge_born_plain s1 B c region he))
    · exfalso
      rcases he.targ with ⟨b, hb, _⟩ | ⟨c', hc', _, _⟩
      · rw [bornS_unpM, if_neg h3, if_neg h2, if_neg h1, if_neg h0] at hb
        have hs : (HoonMap.get (unpM s1.g) u).isSome = true := by rw [hb]; rfl
        rw [get_unpM] at hs
        cases hg : HoonMap.get s1.g.blocks u with
        | none => rw [hg] at hs; cases hs
        | some b0 =>
          have := (hok.lab u b0 hg).1
          omega
      · rw [bornS_soft, if_neg h2, if_neg h0, hok.soft_none hu] at hc'
        cases hc'

/-- **The ways from the head of a call just born**: to an old block, on from a target of the block of the call
or from where the call goes on. -/
theorem ThP.born (hok : StOK s1) (hB : ∀ t ∈ finTargets B.fin, t < s1.g.bo) (hout : c.kin ≠ 1 → c.out < s1.g.bo) :
    ThP s1.g.bo s1 (bornS s1 B c region) (fun g => g ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ g = c.out))
      (s1.g.bo + 3) := by
  have P := PFr.born s1 B c region hok
  have hplain : ThP s1.g.bo s1 (bornS s1 B c region) (fun g => g ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ g = c.out))
      s1.g.bo :=
    ThP.succ (Nat.le_refl _) (fun y he => by
      have hy := edge_born_plain s1 B c region he
      exact ThP.old P (Or.inl hy) (hB y hy))
  have hlast : ThP s1.g.bo s1 (bornS s1 B c region) (fun g => g ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ g = c.out))
      (s1.g.bo + 1) :=
    ThP.succ (by omega) (fun y he => by
      rw [edge_born_last s1 B c region hok he]; exact hplain)
  have hbond : ThP s1.g.bo s1 (bornS s1 B c region) (fun g => g ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ g = c.out))
      (s1.g.bo + 2) :=
    ThP.succ (by omega) (fun y he => by
      rcases edge_born_bond s1 B c region he with rfl | ⟨hk, rfl⟩
      · exact hlast
      · exact ThP.old P (Or.inr ⟨hk, rfl⟩) (hout hk))
  exact ThP.succ (by omega) (fun y he => by
    rw [edge_born_head s1 B c region hok he]; exact hbond)

/-- **The head is not behind the epilogue of the call just born.** -/
theorem born_head_free (hok : StOK s1) {ep : Nat} (hep : ep < s1.g.bo) :
    ¬ Before (bornS s1 B c region) (s1.g.bo + 2) ep (s1.g.bo + 3) := by
  intro hb
  rcases hb.inv with e | ⟨_, y, he, hy⟩
  · omega
  · rw [edge_born_head s1 B c region hok he] at hy
    rcases hy.inv with e | ⟨hne, _⟩
    · omega
    · exact hne rfl

/-- **The clause of the calls born since `n`, behind a birth, at the head.**  `th1` is what the call before
handed back: the block of the call hops to it and the call goes on there.  Of a deferred `%mean` born here: its
epilogue is an old block that no block below `n` reaches. -/
theorem BornP.born (hok : StOK s1) {n th1 : Nat} (hn : n ≤ s1.g.bo) (h1 : BornP n s1 th1)
    (hth1 : th1 < s1.g.bo) (hT1 : ∀ g ∈ finTargets B.fin, g = th1) (hout : c.kin ≠ 1 → c.out = th1)
    (hep : c.kin = 2 → ∀ ep body, c.aux = some (ep, body) →
      ep < s1.g.bo ∧ ∀ u, u < n → ¬ Before s1 (s1.g.bo + 2) ep u) :
    BornP n (bornS s1 B c region) (s1.g.bo + 3) := by
  have P := PFr.born s1 B c region hok
  intro x c' ep body hc' hk ha hx
  rw [bornS_soft] at hc'
  split at hc'
  · rename_i hx2
    cases hc'
    obtain ⟨hlt, hold⟩ := hep hk ep body ha
    rw [hx2]
    exact ⟨born_head_free s1 B c region hok hlt, fun u hu hb => hold u hu (P _ ep u (by omega) hlt hb)⟩
  · split at hc'
    · cases hc'
    · have hlt : ep < s1.g.bo := hok.soft.epi x c' hc' hk ep body ha
      obtain ⟨d1, d2⟩ := h1 x c' ep body hc' hk ha hx
      refine ⟨fun hb => ?_, fun u hu hb => d2 u hu (P x ep u (by omega) hlt hb)⟩
      obtain ⟨g, hg, hbg⟩ := ThP.born s1 B c region hok (fun t ht => by rw [hT1 t ht]; exact hth1)
        (fun hk1 => by rw [hout hk1]; exact hth1) x ep hlt hb
      rcases hg with hg | ⟨hk1, rfl⟩
      · rw [hT1 g hg] at hbg; exact d1 hbg
      · rw [hout hk1] at hbg; exact d1 hbg

/-- **A birth of a call that is no deferred `%mean`** (the soft call of a direct call, kind 0; the tail call,
kind 1): no deferred `%mean` is open at or above `bo-gen` of the state before, so nothing is to show. -/
theorem BornP.bornK (hs : SoftTop s1) (hk : c.kin ≠ 2) (th : Nat) :
    BornP s1.g.bo (bornS s1 B c region) th :=
  BornP.of_kin fun x c' hx hc' => by
    rw [bornS_soft] at hc'
    split at hc'
    · cases hc'; exact hk
    · split at hc'
      · cases hc'
      · rw [hs x hx] at hc'; cases hc'

end born

end Formalization.SkaModel.RunSpec
