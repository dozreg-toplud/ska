import lemmas.Ska.RawInvCLKURunS

/-!
# The req potential of the soft map (track O46)

The potential `X` of `kurT` over the soft run (`softX`, `SoftPot`, `RawInvCLKURunS.lean`) at the
registers the entries' `req` stand for: `reqPot`.  A req `(src, ned)` stands for the registers of
`ned` but `src` (`reqRegs`: `+soft-ask` of `+crash-need` with a register `p` asks with `src = p`, and
`p` stays in the count).

* `mapPot F m`: the lists `F v` of a map's values, over its keys (`MapKeys`: listed once);
  `mapPot_put`, `mapPot_del`: the count at a write.
* **`softPot_req`**: `SoftPot reqPot`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## Lists over the keys of a map -/

/-- **The lists of a map's values**, over its keys. -/
def mapPot {ν : Type} (F : ν → List Nat) (m : Map ν) : List Nat :=
  (MapKeys.keys m).flatMap fun k => ((HoonMap.get m k).map F).getD []

/-- The list of the value at `o` (none when there is none). -/
def potAt {ν : Type} (F : ν → List Nat) (m : Map ν) (o : Nat) : List Nat := ((HoonMap.get m o).map F).getD []

/-- The lists of the values at the keys other than `o`. -/
def potRest {ν : Type} (F : ν → List Nat) (m : Map ν) (o : Nat) : List Nat :=
  ((MapKeys.keys m).filter (· != o)).flatMap fun k => potAt F m k

theorem flatMap_congr_mem {L : List Nat} {f g : Nat → List Nat} (h : ∀ k ∈ L, f k = g k) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self), ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem mem_keys_iff {ν : Type} (m : Map ν) (k : Nat) : k ∈ MapKeys.keys m ↔ ∃ v, HoonMap.get m k = some v := by
  rw [MapKeys.mem_keys, Option.isSome_iff_exists]

/-- **`potRest` reads the values at the other keys only.** -/
theorem potRest_congr {ν : Type} (F : ν → List Nat) {m m' : Map ν} {o : Nat}
    (h : ∀ k, k ≠ o → HoonMap.get m' k = HoonMap.get m k) (y : Nat) :
    (potRest F m' o).count y = (potRest F m o).count y := by
  have hp : ((MapKeys.keys m').filter (· != o)).Perm ((MapKeys.keys m).filter (· != o)) := by
    rw [List.perm_ext_iff_of_nodup ((MapKeys.nodup m').filter _) ((MapKeys.nodup m).filter _)]
    intro k
    simp only [List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨hk, hne⟩
      refine ⟨?_, hne⟩
      rw [mem_keys_iff] at hk ⊢; rw [← h k hne]; exact hk
    · rintro ⟨hk, hne⟩
      refine ⟨?_, hne⟩
      rw [mem_keys_iff] at hk ⊢; rw [h k hne]; exact hk
  unfold potRest
  rw [flatMap_congr_mem (L := (MapKeys.keys m').filter (· != o)) (g := fun k => potAt F m k) fun k hk => by
    have hne : k ≠ o := by simp only [List.mem_filter, bne_iff_ne] at hk; exact hk.2
    simp only [potAt, h k hne]]
  exact (hp.flatMap_right _).count_eq y

/-- **A map's lists split at a key.** -/
theorem mapPot_split {ν : Type} (F : ν → List Nat) (m : Map ν) (o y : Nat) :
    (mapPot F m).count y = (potAt F m o).count y + (potRest F m o).count y := by
  unfold mapPot potRest
  by_cases ho : o ∈ MapKeys.keys m
  · have hp : (MapKeys.keys m).Perm (o :: (MapKeys.keys m).filter (· != o)) := by
      rw [List.perm_ext_iff_of_nodup (MapKeys.nodup m)]
      · intro k
        simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
        constructor
        · intro hk; by_cases e : k = o
          · exact Or.inl e
          · exact Or.inr ⟨hk, e⟩
        · rintro (rfl | ⟨hk, -⟩)
          · exact ho
          · exact hk
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, (MapKeys.nodup m).filter _⟩
        simp at hm
    rw [(hp.flatMap_right _).count_eq y, List.flatMap_cons, List.count_append]
    rfl
  · have hn : HoonMap.get m o = Option.none := by
      rw [mem_keys_iff] at ho
      cases e : HoonMap.get m o with
      | none => rfl
      | some v => exact absurd ⟨v, e⟩ ho
    have hf : (MapKeys.keys m).filter (· != o) = MapKeys.keys m :=
      List.filter_eq_self.mpr fun k hk => by
        have : k ≠ o := fun e => ho (e ▸ hk)
        simp [this]
    rw [hf]
    simp only [potAt, hn, Option.map_none, Option.getD_none, List.count_nil, Nat.zero_add]

/-- **The lists at a `put`.** -/
theorem mapPot_put {ν : Type} (F : ν → List Nat) (m : Map ν) (o : Nat) (v : ν) (y : Nat) :
    (mapPot F (HoonMap.put m o v)).count y + (potAt F m o).count y = (mapPot F m).count y + (F v).count y := by
  rw [mapPot_split F (HoonMap.put m o v) o y, mapPot_split F m o y,
    potRest_congr F (m' := HoonMap.put m o v) (m := m) (fun k hk => by rw [HoonMap.get_put, if_neg hk]) y]
  have : potAt F (HoonMap.put m o v) o = F v := by simp [potAt, HoonMap.get_put]
  rw [this]; omega

/-- **The lists at a `del`.** -/
theorem mapPot_del {ν : Type} (F : ν → List Nat) (m : Map ν) (o : Nat) (y : Nat) :
    (mapPot F (HoonMap.del m o)).count y + (potAt F m o).count y = (mapPot F m).count y := by
  rw [mapPot_split F (HoonMap.del m o) o y, mapPot_split F m o y,
    potRest_congr F (m' := HoonMap.del m o) (m := m) (fun k hk => by rw [HoonMap.get_del, if_neg hk]) y]
  have : potAt F (HoonMap.del m o) o = [] := by simp [potAt, HoonMap.get_del]
  rw [this]; simp only [List.count_nil]; omega

theorem mapPot_empty {ν : Type} (F : ν → List Nat) : mapPot F (HoonMap.empty : Map ν) = [] := by
  have : MapKeys.keys (HoonMap.empty : Map ν) = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
    rw [MapKeys.mem_keys, HoonMap.get_empty] at hk; cases hk
  simp [mapPot, this]

/-! ## The req potential -/

/-- **The registers a req `(src, ned)` stands for**: the need's, but `src`. -/
def reqRegs (src : Nat) (ned : Need) : List Nat := (flattenNeed ned).filter (· != src)

/-- An entry's req registers. -/
def reqRegsC (c : SoftCall) : List Nat := c.req.flatMap fun p => reqRegs p.1 p.2

/-- **The req potential of a soft map.** -/
abbrev reqPot : Map SoftCall → List Nat := mapPot reqRegsC

theorem potAt_some {ν : Type} {F : ν → List Nat} {m : Map ν} {o : Nat} {v : ν} (h : HoonMap.get m o = some v) :
    potAt F m o = F v := by simp [potAt, h]

/-- **`SoftPot` of the req potential**: `+soft-ask` adds the asked req's registers, `+soft-new` an
entry with none, `+soft-bond` moves an entry with its `req`. -/
theorem softPot_req : SoftPot (Map := Map) reqPot where
  ask m o src ned c hc y := by
    simp only [reqPot]
    have := mapPot_put reqRegsC m o { c with req := (src, ned) :: c.req } y
    rw [potAt_some hc] at this
    simp only [reqRegsC, List.flatMap_cons, List.count_append] at this ⊢
    simp only [reqRegs] at this
    omega
  new m o c hr y := by
    simp only [reqPot]
    have := mapPot_put reqRegsC m o c y
    simp only [reqRegsC, hr, List.flatMap_nil, List.count_nil] at this ⊢
    omega
  move m call o h l c hc y := by
    simp only [reqPot]
    have h1 := mapPot_put reqRegsC (HoonMap.del m call) o { c with head := h, last := l } y
    have h2 := mapPot_del reqRegsC m call y
    rw [potAt_some hc] at h2
    have : reqRegsC { c with head := h, last := l } = reqRegsC c := rfl
    rw [this] at h1
    omega

#check @mapPot_split
#check @mapPot_put
#check @mapPot_del
#check @mapPot_empty
#check @reqPot
#check @softPot_req
#print axioms softPot_req

end Raw
end SkaModel
end Formalization
