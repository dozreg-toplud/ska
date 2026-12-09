import lemmas.Ska.DownParVSteps
import lemmas.Ska.CollapseRel

/-!
# `DPV` through `+sect`'s threading, through `cond` (track C2)

`+sect` (`sectThread`) moves no jump: it adds parameters to the join (fresh: `+re` in `sectStep`)
and prepends arguments to the hops of the two branch ends into it: `~` or the definition `df` of a
proxy that a branch made (`cond.gen` after the branch minus before) and that is read outside the
branch's region.  So `DPV` is kept when each such `df` is below `re` and is no parameter or virtual
parameter of a label below the join (`SectCondOK`, read off `cond`).

* **`downParV_rethread`**: a step that keeps every block's label and jump targets, only adds
  parameters at least `R` and arguments in a set `D` of registers safe below the targets they are
  passed to, keeps `DPV` (and every argument below `R`) when every old argument is below `R`.
* **`downParV_sectThread`**: `DPV` through `sectThread` from `SectCondOK`; track M26: read off `+sect`'s spec
  (`sectThread_spec`, `Ska/SectSpec.lean`).
* **`downParV_sect`** (track C3): `+sect` whole keeps `DPV` from `SectCondOK` at the state it starts
  from: the two blocks where the branches begin pass nothing (`+sect` crashes otherwise), `set-tag`
  is quiet, and the new blocks are at fresh labels the join's target does not reach.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- Every argument of every jump is below `R`. -/
def ArgLt (bl : Map Blob) (R : Nat) : Prop :=
  ∀ y b j r, HoonMap.get bl y = some b → j ∈ getJmps b.fin → some r ∈ j.args → r < R

/-- Paths of blocks whose jumps keep their targets are old paths. -/
theorem rfrom_of_there {bl bl' : Map Blob}
    (hf : ∀ y b', HoonMap.get bl' y = some b' → ∃ b, HoonMap.get bl y = some b ∧
      ∀ j' ∈ getJmps b'.fin, ∃ j ∈ getJmps b.fin, j.there = j'.there) :
    ∀ x z, RFrom bl' x z → RFrom bl x z := by
  intro x z h
  induction h with
  | refl => exact RFrom.refl _
  | step hb hj _ ih =>
    obtain ⟨b, hb0, hj0⟩ := hf _ _ hb
    obtain ⟨j, hj1, e⟩ := hj0 _ hj
    exact RFrom.step hb0 hj1 (e ▸ ih)

/-- **A step that moves no jump keeps `DPV`** when its new parameters are at least `R`, above every
old argument, and its new arguments are in `D`, each safe below the target it is passed to; every
argument after is below `R` (track C9i). -/
theorem downParV_rethread {bl bl' : Map Blob} {V : Nat → List Nat} {R : Nat} {D : Nat → Nat → Prop}
    (hd : DownParV bl V) (ha : ArgLt bl R)
    (hpar : ∀ z bz', HoonMap.get bl' z = some bz' → ∃ bz, HoonMap.get bl z = some bz ∧ ∀ p ∈ bz'.par, p ∈ bz.par ∨ R ≤ p)
    (hj : ∀ y b' j', HoonMap.get bl' y = some b' → j' ∈ getJmps b'.fin → ∃ b j, HoonMap.get bl y = some b ∧
      j ∈ getJmps b.fin ∧ j.there = j'.there ∧ ∀ r, some r ∈ j'.args → some r ∈ j.args ∨ D j'.there r)
    (hD : ∀ t r, D t r → r < R ∧ ∀ z, RFrom bl t z → r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par) :
    DownParV bl' V ∧ ArgLt bl' R := by
  refine ⟨?_, fun y b' j' r hb' hj' hr' => ?_⟩
  rotate_left
  · obtain ⟨b, j, hb, hjj, -, harg⟩ := hj y b' j' hb' hj'
    rcases harg r hr' with h1 | h1
    · exact ha y b j r hb hjj h1
    · exact (hD _ r h1).1
  have hr := rfrom_of_there (bl := bl) (bl' := bl') fun y b' hb' => by
    obtain ⟨b, hb, -⟩ := hpar y b' hb'
    refine ⟨b, hb, fun j' hj' => ?_⟩
    obtain ⟨b1, j, hb1, hj1, e, -⟩ := hj y b' j' hb' hj'
    rw [hb] at hb1; cases hb1
    exact ⟨j, hj1, e⟩
  intro y b' j' hb' hj' r hr' z hz
  obtain ⟨b, j, hb, hjj, e, harg⟩ := hj y b' j' hb' hj'
  have hz0 : RFrom bl j.there z := e ▸ hr _ _ hz
  -- the old facts of `r` below the target
  have old : r < R ∧ r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par := by
    rcases harg r hr' with h1 | h1
    · exact ⟨ha y b j r hb hjj h1, hd y b j hb hjj r h1 z hz0⟩
    · obtain ⟨l, s⟩ := hD _ r h1
      exact ⟨l, s z (hr _ _ hz)⟩
  refine ⟨old.2.1, fun bz' hbz' hm => ?_⟩
  obtain ⟨bz, hbz, hp⟩ := hpar z bz' hbz'
  rcases hp r hm with h1 | h1
  · exact old.2.2 bz hbz h1
  · exact absurd old.1 (Nat.not_lt.mpr h1)

/-- **The cond fact of `+sect`**: each proxy a branch made (the yes branch: `cond` minus `cw`, the no
branch: `cw` minus `cb`) and reads outside the branch's region `rid` has its definition below `re`,
and that definition is no parameter or virtual parameter of a label below the join `t`. -/
def SectCondOK [HoonMapKeys Map] (g : Comp.Gen Map) (V : Nat → List Nat) (rid t : Nat)
    (cb cw : Map (Nat × List Nat)) : Prop :=
  ∀ k df tag, (HoonMap.get (difM g.cond cw) k = some (df, tag) ∨ HoonMap.get (difM cw cb) k = some (df, tag)) →
    tag.any (· == rid) = false →
    df < g.re ∧ ∀ z, RFrom g.blocks t z → df ∉ V z ∧ ∀ bz, HoonMap.get g.blocks z = some bz → df ∉ bz.par

/-- **`+sect`'s threading keeps `DPV`**, from the cond fact at the join (`SectCondOK`), every
argument below `re`, and the join and the two branch ends distinct.  Track C9i: and every argument
below the old `re`, `re` grows, every block keeps its jump targets, and every label
but the join keeps its parameters (or its lack of a block). -/
theorem downParV_sectThread [HoonMapKeys Map] {g g' : Comp.Gen Map} {V : Nat → List Nat} {rid o0end o1end : Nat}
    {cb cw : Map (Nat × List Nat)} {u : Unit} (hd : DownParV g.blocks V) (ha : ArgLt g.blocks g.re)
    (hc : ∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK g V rid t0.there cb cw ∧ o0end ≠ t0.there ∧ o1end ≠ t0.there ∧ o0end ≠ o1end)
    (h : sectThread rid o0end o1end cb cw g = some (u, g')) :
    DownParV g'.blocks V ∧ ArgLt g'.blocks g.re ∧ g.re ≤ g'.re ∧
      (∀ x b, HoonMap.get g.blocks x = some b → ∃ b', HoonMap.get g'.blocks x = some b' ∧
        ∀ j ∈ getJmps b.fin, ∃ j' ∈ getJmps b'.fin, j'.there = j.there) ∧
      ∀ b0 t0, HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 → ∀ k, k ≠ t0.there →
        (HoonMap.get g'.blocks k).map Blob.par = (HoonMap.get g.blocks k).map Blob.par := by
  obtain ⟨b0, b1, bt, t0, t1, ths, d⟩ := sectThread_spec h
  have hco := (hc b0 t0 d.hb0 d.hf0).1
  refine (fun (H : _ ∧ _) => ⟨H.1, H.2, by rw [d.re]; omega, fun x b hb => ?rp, fun b0' t0' hb0' hf0' k hk => ?par⟩)
    (downParV_rethread (R := g.re) (D := fun t r => t = t0.there ∧ ∃ k tag, SectSel g.cond rid cb cw k r tag) hd ha
    (fun z bz' hz => ?_) (fun y b' j' hy hj' => ?_) (fun t r ⟨et, k, tag, s⟩ => ?_))
  case rp =>
    obtain ⟨b', hb'⟩ := d.fwd hb
    refine ⟨b', hb', fun j hj => ?_⟩
    rcases (d.fin hb hb').2.2 with ⟨-, -, bf⟩ | ⟨y, t, -, hf, ht, bf⟩
    · rw [bf]; exact ⟨j, hj, rfl⟩
    · rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj
      rw [bf]; exact ⟨_, List.mem_singleton_self _, ht.symm⟩
  case par =>
    rw [d.hb0] at hb0'; cases hb0'; rw [d.hf0] at hf0'; cases hf0'
    rw [d.blocks]
    cases HoonMap.get g.blocks k with
    | none => rfl
    | some b => simp [sectEdit, hk]
  · obtain ⟨bz, hbz⟩ := d.bwd hz
    refine ⟨bz, hbz, fun p hp => ?_⟩
    rw [(d.fin hbz hz).2.1, List.mem_append] at hp
    rcases hp with hp | hp
    · split at hp
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp; exact Or.inr (d.tn_rng ht).1
      · cases hp
    · exact Or.inl hp
  · obtain ⟨b, hb⟩ := d.bwd hy
    rcases (d.fin hb hy).2.2 with ⟨-, -, bf⟩ | ⟨y', t, -, hf, ht, bf⟩
    · rw [bf] at hj'; exact ⟨b, j', hb, hj', rfl, fun r hr => Or.inl hr⟩
    · rw [bf] at hj'; simp only [getJmps, List.mem_singleton] at hj'; subst hj'
      refine ⟨b, t, hb, by simp [hf, getJmps], ht, fun r hr => ?_⟩
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨t', ht', e, -⟩ := mem_thX hr
        obtain ⟨k, tag, s⟩ := sectSel_of_src (d.src t' ht')
        exact Or.inr ⟨rfl, k, tag, e ▸ s⟩
      · exact Or.inl hr
  · subst et
    exact hco k r tag s.1 s.2

/-! ## `+sect` whole -/

variable {S : Type} [HoonSet S]

/-- **`+sect` keeps `DPV`**: the two blocks where the branches begin hop to the branches' starts
passing nothing (`+sect` crashes otherwise), `set-tag` is quiet, and the threading keeps `DPV` from
the cond fact (`SectCondOK`) at the state `+sect` starts from. -/
theorem downParV_sect [HoonMapKeys Map] {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat}
    {cb cw : Map (Nat × List Nat)} {g g' : Comp.Gen Map} {x : Lazy S × Nat × Nat} {V : Nat → List Nat}
    (hd : DownParV g.blocks V) (hl : LabLt g) (hj : JmpLt g) (ha : ArgLt g.blocks g.re)
    (ho0 : o0end < g.bo) (ho1 : o1end < g.bo)
    (hc : ∀ rid b0 t0, rb.head? = some rid → HoonMap.get g.blocks o0end = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK g V rid t0.there cb cw ∧ o0end ≠ t0.there ∧ o1end ≠ t0.there ∧ o0end ≠ o1end)
    (h : sect nex0 nex1 o0end o1end rb cb cw g = some (x, g')) : DownParV g'.blocks V := by
  obtain ⟨rid, rest, rfl, -, e0, e1, hT, hF⟩ := sect_specF h
  cases hdr : g.drop with
  | true => rw [hT hdr, sixGenL_dropT _ _ _ hdr]; exact hd
  | false =>
  have Gb := sixGenL_get nex0.th nex1.th (rid :: rest) hdr
  have Gre := sixGenL_re g nex0.th nex1.th (rid :: rest)
  have Gcond := sixGenL_cond g nex0.th nex1.th (rid :: rest)
  generalize sixGenL g nex0.th nex1.th (rid :: rest) = G at Gb Gre Gcond hF
  have Gget : ∀ k, k < g.bo → HoonMap.get G.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [Gb, if_neg (by omega), if_neg (by omega)]
  have Gnew : ∀ k b, HoonMap.get G.blocks k = some b → g.bo ≤ k → ∀ j ∈ getJmps b.fin, j.args = [] := by
    intro k b hk hk' j hj
    rw [Gb] at hk
    split at hk
    · cases hk; simp [getJmps] at hj; subst hj; exact e1
    split at hk
    · cases hk; simp [getJmps] at hj; subst hj; exact e0
    · have := hl k b hk; omega
  have GlabLt : ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo := hl
  have dG : DownParV G.blocks V :=
    downParV_fresh hd GlabLt (fun k b j hb hj' => hj k b j hb hj') Gget
      fun y b' j hb' hy hj' => safeV_nil fun r hr => by rw [Gnew y b' hb' hy j hj'] at hr; cases hr
  have sG : ∀ x, x < g.bo → SameAt x g.blocks G.blocks := fun x hx => sameAt_of_get (Gget x hx)
  have hnG : ∀ y b j, HoonMap.get g.blocks y = some b → j ∈ getJmps b.fin → SameAt j.there g.blocks G.blocks :=
    fun y b j hb hj' => sG _ (hj y b j hb hj')
  -- the threading
  · refine (downParV_sectThread dG ?_ (fun b0 t0 hb0 hf0 => ?_) (hF hdr)).1
    · intro y b j r hb hj' hr
      by_cases hy : y < g.bo
      · rw [Gget y hy] at hb; rw [Gre]; exact ha y b j r hb hj' hr
      · rw [Gnew y b hb (Nat.le_of_not_lt hy) j hj'] at hr; cases hr
    · rw [Gget _ ho0] at hb0
      have ht : t0.there < g.bo := hj _ _ t0 hb0 (by simp [getJmps, hf0])
      obtain ⟨hco, n0, n1, n01⟩ := hc rid b0 t0 rfl hb0 hf0
      refine ⟨fun k df tag hk ht' => ?_, n0, n1, n01⟩
      rw [Gcond] at hk
      obtain ⟨l, s⟩ := hco k df tag hk ht'
      refine ⟨Gre ▸ l, fun z hz => ?_⟩
      obtain ⟨hz0, hsz⟩ := rfrom_sameAt hnG _ _ hz (sG _ ht)
      obtain ⟨s1, s2⟩ := s z hz0
      refine ⟨s1, fun bz hbz => ?_⟩
      cases hbz0 : HoonMap.get g.blocks z with
      | none => rw [hsz.2 hbz0] at hbz; cases hbz
      | some bz0 =>
        obtain ⟨bz1, hbz1, hp1, -⟩ := hsz.1 bz0 hbz0
        rw [hbz] at hbz1; cases hbz1
        rw [hp1]; exact s2 bz0 hbz0

#check @downParV_rethread
#check @downParV_sectThread
#check @downParV_sect

end Raw
end SkaModel
end Formalization
