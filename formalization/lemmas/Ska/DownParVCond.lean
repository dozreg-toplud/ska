import lemmas.Ska.DownParVSect
import lemmas.Ska.RawInvCLKUDefs

/-!
# `+sect`'s cond fact from `DefUniq`'s count (track C3)

`downParV_sectThread` asks `SectCondOK`: each definition `df` that `+sect` threads to the join (a
proxy a branch made, read outside the branch's region) is below `re` and is no parameter or virtual
parameter of a label the join's target reaches.  It is not a compiler assumption: `df` sits in the
branch (defined there, or a register of the branch's result tree), above the join, and a register sits
at one place only (`DefUniq`, with the trees' registers counted: `GXD defD`).

* `CondSite` (open, a run fact about `cond`): each such `df` is a virtual parameter of, or defined in,
  a label `o` the join's target does not reach.
* **`sectCondOK_of_site`**: `SectCondOK` from `GXD defD` (the potential of `kur_sect`'s count at
  `defD`), the virtual parameters read off the counted trees, and `CondSite`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- **Where `+sect`'s threaded definitions sit** (a run fact about `cond`, open): the definition `df`
of each proxy a branch made and reads outside the branch's region `rid` is a virtual parameter of a
label `o`, or defined in the block `o`, where the join's target `t` does not reach `o`. -/
def CondSite [HoonMapKeys Map] (g : Comp.Gen Map) (V : Nat → List Nat) (rid t : Nat)
    (cb cw : Map (Nat × List Nat)) : Prop :=
  ∀ k df tag, (HoonMap.get (difM g.cond cw) k = some (df, tag) ∨ HoonMap.get (difM cw cb) k = some (df, tag)) →
    tag.any (· == rid) = false →
    ∃ o, ¬ RFrom g.blocks t o ∧ (df ∈ V o ∨ ∃ i, DefSite g.blocks df (o, i))

/-- **`SectCondOK` from `DefUniq`'s count**: at a state whose potential over the definitions of the
blocks and the registers `l` (the trees) is at most one (`GXD defD`), with every virtual parameter in
`l` and a register at two labels counted twice there, the cond fact of `+sect` is where its
definitions sit (`CondSite`). -/
theorem sectCondOK_of_site [HoonMapKeys Map] [MapKeys Map] {g : Comp.Gen Map} {l : List Nat} {V : Nat → List Nat}
    {rid t : Nat} {cb cw : Map (Nat × List Nat)} (hG : GXD defD g l)
    (hVl : ∀ z r, r ∈ V z → r ∈ l) (hVu : ∀ z z' r, r ∈ V z → r ∈ V z' → z = z' ∨ 2 ≤ l.count r)
    (hs : CondSite g V rid t cb cw) : SectCondOK g V rid t cb cw := by
  obtain ⟨du, dlt, dl⟩ := du_of_gxd hG
  intro k df tag hk ht
  obtain ⟨o, hno, hso⟩ := hs k df tag hk ht
  have hlt : df < g.re := by
    rcases hso with hv | ⟨i, hd⟩
    · have := List.count_pos_iff.mpr (hVl o df hv)
      have := hG df
      split at this <;> omega
    · exact dlt df ⟨_, hd⟩
  refine ⟨hlt, fun z hz => ⟨fun hv => ?_, fun bz hbz hp => ?_⟩⟩
  · rcases hso with hv' | ⟨i, hd⟩
    · rcases hVu z o df hv hv' with rfl | h2
      · exact hno hz
      · have := hG df; omega
    · exact dl df (hVl z df hv) ⟨_, hd⟩
  · have hz' : DefSite g.blocks df (z, Option.none) := ⟨bz, hbz, hp⟩
    rcases hso with hv' | ⟨i, hd⟩
    · exact dl df (hVl o df hv') ⟨_, hz'⟩
    · have := du df _ _ hz' hd
      cases this
      exact hno hz

#check @CondSite
#check @sectCondOK_of_site

end Raw
end SkaModel
end Formalization
