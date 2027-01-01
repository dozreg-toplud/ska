import proofs.Sound.Optimizer.OptAliasPlain
import proofs.Sound.Optimizer.OptTopoOK
import proofs.Total.OptFuel

/-!
# The static invariant that `+eval-sane` checks

`+eval-sane` (`nock-compilation.hoon`) checks a whole function.  Of every block of the map, reached or not
(`+eval-ends`): its exits go to blocks, with as many arguments as the target has parameters and none from a
test, the constant of a `%lti` is a direct atom, and a product comes in eight parts at most.  Of the blocks that block `0` reaches (`+eval-flow`): no
jump leads back in the order of `+eval-topo`, and no register is written twice or is an argument.  `SaneInv n bl`
is that property as the proofs of the optimizer state such properties: `EndsOK` of every block, and of the blocks
`Reach bl` (`OptTopo.lean`) a rank that falls along every jump, every block there, distinct parameters,
`DefOnceR` (`OptAliasPlain.lean`), and no definition of a register below `n`.

What is proved here is about the walk `+bb-topo` (`bbTopo`, `OptTopo.lean`), which `+eval-topo` is:

* **`SaneInv.topo`**: on blocks with `SaneInv`, the walk returns with one more unit of fuel than the map has
  keys, its order has no duplicates, holds reachable blocks only, and every jump of a member goes to a later
  member.

The fuel: the walk is as deep as a path of jumps is long (`dfs_isSome_path`), a path on ranked blocks does not
repeat a block (`jpath_nodup`), and its blocks are keys (`length_le_of_nodup_subset`).  The rank of `SaneInv`
is asked of the reachable blocks only (after `+switch-chains` a block that nothing reaches may jump anywhere),
and `bbTopo_ok` asks it of every block; so the walk is taken on the map cut to its reachable blocks
(`reachMap`, a map that is a function), where it is the same walk (`dfs_congr`).

`proofs/Link/Interpreter/SaneOf.lean` derives `evalSane s = true` from `SaneInv s.nargs s.blocks`.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

/-- A map that is its lookup. -/
def FunMap (ν : Type) : Type := Nat → Option ν

instance : HoonMap FunMap where
  empty := fun _ => none
  get m k := m k
  put m k v := fun k' => if k' = k then some v else m k'
  del m k := fun k' => if k' = k then none else m k'
  toNoun _ _ := A 0
  get_empty _ := rfl
  get_put _ _ _ _ := rfl
  get_del _ _ _ := rfl
  toNoun_empty _ := rfl

section
variable {Map : Type → Type} [HoonMap Map]

/-- What `+eval-ends` checks of a block, reached or not: the constant of a `%lti` is a direct atom, a product
comes in eight parts at most, which a `%rtl` takes by an index below eight, and every exit goes to a block and
passes as many arguments as that block has parameters, none if the block ends in a test. -/
def EndsOK (bl : Map Blob) (b : Blob) : Prop :=
  (∀ n s z o, b.fin = Termin.lti n s z o → n < 2147483648) ∧
  (∀ v n, b.fin = Termin.dox v n → v.length < 9) ∧
  (∀ i d, Pole.rtl i d ∈ b.body → i < 8) ∧
  ∀ j ∈ getJmps b.fin, ∃ t, HoonMap.get bl j.there = some t ∧ j.args.length = t.par.length ∧
    ((∃ t', b.fin = Termin.hop t') ∨ j.args = [])

/-- **What `+eval-sane` checks**: `ends` of every block of the map, the rest of the blocks that block `0`
reaches. -/
structure SaneInv (n : Nat) (bl : Map Blob) : Prop where
  /-- every block ends in exits that the runtime takes -/
  ends : ∀ o b, HoonMap.get bl o = some b → EndsOK bl b
  /-- a rank falls along every jump -/
  rank : ∃ ρ : Nat → Nat, ∀ o b j, Reach bl o → HoonMap.get bl o = some b → j ∈ getJmps b.fin →
    ρ j.there < ρ o
  /-- a reachable label has a block -/
  closed : ∀ o, Reach bl o → (HoonMap.get bl o).isSome
  /-- the parameters of a block are distinct -/
  par : ∀ o b, Reach bl o → HoonMap.get bl o = some b → b.par.Nodup
  /-- a register has one definition -/
  once : DefOnceR bl
  /-- no argument register is defined -/
  args : ∀ o b, Reach bl o → HoonMap.get bl o = some b → ∀ r ∈ blockDefs b, n ≤ r

/-! ## The walk on two maps that agree -/

theorem foldlM_congr_mem {α σ : Type} (f g : σ → α → Option σ) :
    ∀ (l : List α) (a : σ), (∀ x ∈ l, ∀ a, f a x = g a x) → l.foldlM f a = l.foldlM g a
  | [], _, _ => rfl
  | x :: t, a, h => by
    simp only [List.foldlM_cons]
    rw [h x (by simp)]
    cases g a x with
    | none => rfl
    | some a' =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact foldlM_congr_mem f g t a' (fun y hy => h y (by simp [hy]))

/-- **The walk reads the blocks it reaches only**: on two maps, of any two kinds, that agree on a set of labels
closed under the jumps, the walk from a label of the set is the same. -/
theorem dfs_congr {M1 M2 : Type → Type} [HoonMap M1] [HoonMap M2] (b1 : M1 Blob) (b2 : M2 Blob)
    (R : Nat → Prop) (hg : ∀ o, R o → HoonMap.get b1 o = HoonMap.get b2 o)
    (hj : ∀ o b j, R o → HoonMap.get b2 o = some b → j ∈ getJmps b.fin → R j.there) :
    ∀ (n o : Nat) (acc : List Nat × List Nat), R o → dfs b1 n o acc = dfs b2 n o acc
  | 0, _, _, _ => rfl
  | n + 1, o, (out, saw), ho => by
    simp only [dfs, hg o ho]
    cases hb : HoonMap.get b2 o with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have key := foldlM_congr_mem
        (fun (acc : List Nat × List Nat) (j : Jmp) => if j.there ∈ acc.2 then some acc else dfs b1 n j.there acc)
        (fun (acc : List Nat × List Nat) (j : Jmp) => if j.there ∈ acc.2 then some acc else dfs b2 n j.there acc)
        (getJmps b.fin) (out, o :: saw) (fun j hj' a => by
          by_cases hm : j.there ∈ a.2
          · simp only [hm, ite_true]
          · simp only [hm, ite_false]
            exact dfs_congr b1 b2 R hg hj n j.there a (hj o b j ho hb hj'))
      rw [key]

/-! ## The depth of the walk -/

/-- A path of jumps. -/
def JPath (bl : Map Blob) : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => (∃ b j, HoonMap.get bl x = some b ∧ j ∈ getJmps b.fin ∧ j.there = y) ∧ JPath bl (y :: t)

theorem jpath_tail {bl : Map Blob} : ∀ {x : Nat} {t : List Nat}, JPath bl (x :: t) → JPath bl t
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem jpath_rank {bl : Map Blob} {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    ∀ (l : List Nat) (x : Nat), JPath bl (x :: l) → ∀ y ∈ l, ρ y < ρ x
  | [], _, _, y, hy => absurd hy List.not_mem_nil
  | z :: t, x, h, y, hy => by
    obtain ⟨⟨b, j, hb, hj, rfl⟩, ht⟩ := h
    have h1 := hρ x b j hb hj
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1
    · exact Nat.lt_trans (jpath_rank hρ t _ ht y hy) h1

/-- A path on ranked blocks does not repeat a block. -/
theorem jpath_nodup {bl : Map Blob} {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    ∀ (l : List Nat), JPath bl l → l.Nodup
  | [], _ => List.nodup_nil
  | x :: t, h =>
    List.nodup_cons.2 ⟨fun hx => Nat.lt_irrefl _ (jpath_rank hρ t x h x hx), jpath_nodup hρ t (jpath_tail h)⟩

/-- The labels of a path from a block, on closed blocks, have blocks. -/
theorem jpath_blocks {bl : Map Blob}
    (hc : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → (HoonMap.get bl j.there).isSome) :
    ∀ (t : List Nat) (x : Nat), (HoonMap.get bl x).isSome → JPath bl (x :: t) →
      ∀ y ∈ x :: t, (HoonMap.get bl y).isSome
  | [], x, hx, _, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact absurd hy List.not_mem_nil
  | z :: t, x, hx, h, y, hy => by
    obtain ⟨⟨b, j, hb, hj, rfl⟩, ht⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact jpath_blocks hc t _ (hc x b j hb hj) ht y hy

/-- A list without duplicates is no longer than a list that holds its members. -/
theorem length_le_of_nodup_subset : ∀ (l k : List Nat), l.Nodup → (∀ x ∈ l, x ∈ k) → l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | x :: t, k, hn, hs => by
    have hx : x ∈ k := hs x (by simp)
    have hn' := List.nodup_cons.1 hn
    have h1 := length_le_of_nodup_subset t (k.erase x) hn'.2
      (fun y hy => (List.mem_erase_of_ne (fun (e : y = x) => hn'.1 (by rw [← e]; exact hy))).2
        (hs y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at h1
    have h2 : 0 < k.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- **The walk returns where its fuel is above the length of every path** from its block, on closed blocks. -/
theorem dfs_isSome_path {bl : Map Blob}
    (hc : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → (HoonMap.get bl j.there).isSome) :
    ∀ (n o : Nat) (acc : List Nat × List Nat), (HoonMap.get bl o).isSome →
      (∀ p, JPath bl (o :: p) → p.length < n) → (dfs bl n o acc).isSome := by
  intro n
  induction n with
  | zero =>
    intro o acc _ h
    exact absurd (h [] trivial) (Nat.lt_irrefl _)
  | succ n ih =>
    intro o ⟨out, saw⟩ hb h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
    simp only [dfs, hb, Option.bind_some, Option.isSome_map]
    refine TotOpt.foldlM_isSome _ _ _ (fun j hj acc => ?_)
    split
    · rfl
    · refine ih j.there acc (hc o b j hb hj) (fun p hp => ?_)
      have := h (j.there :: p) ⟨⟨b, j, hb, hj, rfl⟩, hp⟩
      simp only [List.length_cons] at this
      omega

/-- **`+bb-topo` returns with one more unit of fuel than there are blocks**, on ranked closed blocks with a
block `0`: `keys` is any list that holds the labels of the blocks. -/
theorem bbTopo_keys {bl : Map Blob} {keys : List Nat} (hk : ∀ o, (HoonMap.get bl o).isSome → o ∈ keys)
    (hc : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → (HoonMap.get bl j.there).isSome)
    (h0 : (HoonMap.get bl 0).isSome) {ρ : Nat → Nat}
    (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) :
    (bbTopo (keys.length + 1) bl).isSome := by
  simp only [bbTopo, Option.isSome_map]
  refine dfs_isSome_path hc _ 0 _ h0 (fun p hp => ?_)
  have h1 := length_le_of_nodup_subset _ keys (jpath_nodup hρ _ hp)
    (fun x hx => hk x (jpath_blocks hc p 0 h0 hp x hx))
  simp only [List.length_cons] at h1
  omega

/-! ## The map cut to its reachable blocks -/

open Classical in
/-- The blocks that block `0` reaches. -/
noncomputable def reachMap (bl : Map Blob) : FunMap Blob :=
  fun o => if Reach bl o then HoonMap.get bl o else none

theorem reachMap_get {bl : Map Blob} {o : Nat} (h : Reach bl o) :
    HoonMap.get (reachMap bl) o = HoonMap.get bl o :=
  ite_eq_left h

theorem reachMap_some {bl : Map Blob} {o : Nat} {b : Blob} (h : HoonMap.get (reachMap bl) o = some b) :
    Reach bl o ∧ HoonMap.get bl o = some b := by
  by_cases hr : Reach bl o
  · exact ⟨hr, by rw [← reachMap_get hr]; exact h⟩
  · have : HoonMap.get (reachMap bl) o = none := ite_eq_right hr
    rw [this] at h
    cases h

/-- **The walk of `+eval-topo` on blocks with `SaneInv`**: it returns with one more unit of fuel than `keys` is
long, for any list `keys` that holds the labels of the blocks; its order has no duplicates and holds reachable
blocks only, and every jump of a member goes to a later member. -/
theorem SaneInv.topo {n : Nat} {bl : Map Blob} (h : SaneInv n bl) {keys : List Nat}
    (hk : ∀ o, (HoonMap.get bl o).isSome → o ∈ keys) :
    ∃ topo, bbTopo (keys.length + 1) bl = some topo ∧ topo.Nodup ∧ (∀ o ∈ topo, Reach bl o) ∧
      ∀ (i o : Nat) (b : Blob) (j : Jmp), topo[i]? = some o → HoonMap.get bl o = some b → j ∈ getJmps b.fin →
        ∃ k : Nat, i < k ∧ topo[k]? = some j.there := by
  obtain ⟨ρ, hρ⟩ := h.rank
  have hρ' : ∀ o b j, HoonMap.get (reachMap bl) o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o :=
    fun o b j hb hj => hρ o b j (reachMap_some hb).1 (reachMap_some hb).2 hj
  have hc' : ∀ o b j, HoonMap.get (reachMap bl) o = some b → j ∈ getJmps b.fin →
      (HoonMap.get (reachMap bl) j.there).isSome := by
    intro o b j hb hj
    have hr := Reach.jump (reachMap_some hb).1 (reachMap_some hb).2 hj
    rw [reachMap_get hr]
    exact h.closed _ hr
  have h0' : (HoonMap.get (reachMap bl) 0).isSome := by
    rw [reachMap_get Reach.zero]
    exact h.closed 0 Reach.zero
  have hk' : ∀ o, (HoonMap.get (reachMap bl) o).isSome → o ∈ keys := by
    intro o ho
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ho
    exact hk o (by rw [(reachMap_some hb).2]; rfl)
  obtain ⟨topo, ht⟩ := Option.isSome_iff_exists.1 (bbTopo_keys hk' hc' h0' hρ')
  have he : bbTopo (keys.length + 1) (reachMap bl) = bbTopo (keys.length + 1) bl := by
    simp only [bbTopo]
    rw [dfs_congr (reachMap bl) bl (Reach bl) (fun o ho => reachMap_get ho)
      (fun o b j ho hb hj => Reach.jump ho hb hj) _ 0 _ Reach.zero]
  obtain ⟨hn, -, hb, -, hf⟩ := bbTopo_ok ⟨ρ, hρ'⟩ ht
  refine ⟨topo, he ▸ ht, hn, fun o ho => ?_, fun i o b j hi hbo hj => ?_⟩
  · obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 (hb o ho)
    exact (reachMap_some hb').1
  · have hr : Reach bl o := by
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hb o (List.mem_of_getElem? hi))
      exact (reachMap_some hb').1
    exact hf i o b j hi (by rw [reachMap_get hr]; exact hbo) hj

end

end Opt
end SkaModel
end Formalization
