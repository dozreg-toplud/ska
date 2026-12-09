import lemmas.Ska.SccLoopSoft

/-!
# The one spec of `+soft-bond` (track M35)

    ++  soft-bond
      |=  [nex=next region=(list @uxid)]
      ^-  [next _gen]
      =/  call=@uwoo  there.then.nex
      =^  l  gen  (emit ~ ~ %hop then.nex)
      =^  o  gen  (emit ~ ~ %hop ~ l)
      =^  h  gen  (emit ~ ~ %hop ~ o)
      =.  gen  (set-tag o region)
      =/  s=soft-call  (~(got by soft.gen) call)
      =.  soft.gen  (~(put by (~(del by soft.gen) call)) o s(head h, last l))
      :_  gen
      [%next [*sure ~ [o [sure.laz.nex ~ ~]]~] ~ h]

Straight-line, so the spec is one equation (`softBond_eq`): over the entry `c` of the call in the
soft map (`none` where `+got:by` crashes), the result is `softBondNex nex bo`, the `Gen` after is
`softBondG nex.th region g` (`bo` up by `3` and, unless dropping, the hops `l`, `o`, `h` at `bo`,
`bo + 1`, `bo + 2` (`softBondBlocks`) and the tag `region` at `o`), and the soft map is
`softBondSoft`: the entry moved from the call to `o`, its `head` `h` and its `last` `l`.  No premise.

Read off it: the inversion `softBond_inv`, the blocks of `softBondG` at `l` and below `bo`, and the
same `Gen` as the three `+emit`s and the `+set-tag` (`softBond_steps`), for the step lemmas stated
over one `+emit`.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The three hops of `+soft-bond` at `g.bo`: `l` to the call, `o` to `l`, `h` to `o`. -/
def softBondBlocks (th : Jmp) (g : Gen Map) : Map Blob :=
  HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop th⟩) (g.bo + 1)
    ⟨[], [], Termin.hop (jmp0 g.bo)⟩) (g.bo + 2) ⟨[], [], Termin.hop (jmp0 (g.bo + 1))⟩

/-- The `Gen` after `+soft-bond`. -/
def softBondG (th : Jmp) (region : List Nat) (g : Gen Map) : Gen Map :=
  { g with
    bo := g.bo + 3
    blocks := if g.drop then g.blocks else softBondBlocks th g
    tags := if g.drop then g.tags else HoonMap.put g.tags (g.bo + 1) region }

/-- The `next` that `+soft-bond` returns, from the label counter `bo` before it. -/
def softBondNex (nex : NextL S) (bo : Nat) : NextL S :=
  ⟨mk Sure.bunt [] [(bo + 1, ofSure nex.laz.sure)], jmp0 (bo + 2)⟩

/-- The soft map after `+soft-bond`: the entry `c` of the call moved to `o = bo + 1`, its `head` and
`last` the new hops. -/
def softBondSoft (call bo : Nat) (c : SoftCall) (sm : Map SoftCall) : Map SoftCall :=
  HoonMap.put (HoonMap.del sm call) (bo + 1) { c with head := bo + 2, last := bo }

/-- **The spec of `+soft-bond`.** -/
theorem softBond_eq (nex : NextL S) (region : List Nat) (s : GenSf Map) :
    softBond nex region s = (HoonMap.get s.soft nex.th.there).map fun c =>
      (softBondNex nex s.g.bo, ⟨softBondG nex.th region s.g, softBondSoft nex.th.there s.g.bo c s.soft⟩) := by
  rcases s with ⟨⟨re, bo, id, drop, blocks, tags, cond⟩, soft⟩
  cases drop <;> rfl

theorem softBond_inv {nex : NextL S} {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : softBond nex region s = some (x, s')) : ∃ c, HoonMap.get s.soft nex.th.there = some c ∧
      x = softBondNex nex s.g.bo ∧ s' = ⟨softBondG nex.th region s.g, softBondSoft nex.th.there s.g.bo c s.soft⟩ := by
  rw [softBond_eq] at e
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨c, hc, rfl, rfl⟩

theorem softBondG_blocks {th : Jmp} {region : List Nat} {g : Gen Map} (hd : g.drop = false) :
    (softBondG th region g).blocks = softBondBlocks th g := by
  simp [softBondG, hd]

theorem softBondBlocks_l (th : Jmp) (g : Gen Map) :
    HoonMap.get (softBondBlocks th g) g.bo = some ⟨[], [], Termin.hop th⟩ := by
  simp [softBondBlocks, HoonMap.get_put]

theorem softBondBlocks_lt {th : Jmp} {g : Gen Map} {k : Nat} (hk : k < g.bo) :
    HoonMap.get (softBondBlocks th g) k = HoonMap.get g.blocks k := by
  simp [softBondBlocks, HoonMap.get_put, show k ≠ g.bo by omega, show k ≠ g.bo + 1 by omega,
    show k ≠ g.bo + 2 by omega]

/-- The blocks after `+soft-bond` below `bo` are the old ones, in either mode. -/
theorem softBondG_lt {th : Jmp} {region : List Nat} {g : Gen Map} {k : Nat} (hk : k < g.bo) :
    HoonMap.get (softBondG th region g).blocks k = HoonMap.get g.blocks k := by
  simp only [softBondG]; split
  · rfl
  · exact softBondBlocks_lt hk

/-- The three `+emit`s and the `+set-tag` of `+soft-bond`, from `g` to `softBondG`, for the step
lemmas stated over one step. -/
theorem softBond_steps (th : Jmp) (region : List Nat) (g : Gen Map) : ∃ g1 g2 g3 : Gen Map,
    (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) g = some (g.bo, g1) ∧
    (emit ⟨[], [], Termin.hop (jmp0 g.bo)⟩ : CM Map Nat) g1 = some (g.bo + 1, g2) ∧
    (emit ⟨[], [], Termin.hop (jmp0 (g.bo + 1))⟩ : CM Map Nat) g2 = some (g.bo + 2, g3) ∧
    (setTag (g.bo + 1) region : CM Map Unit) g3 = some ((), softBondG th region g) := by
  refine ⟨_, _, _, emit_apply _ _, emit_apply _ _, emit_apply _ _, ?_⟩
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  cases drop <;> rfl

end Comp
end SkaModel
end Formalization
