import lemmas.Ska.DefFirstRunSoft

/-!
# The region of `+soft-emit`, and liveness by paths of bounded length (track O49i)

At an entry of `+soft-done` with tries whose `+soft-free` holds (`softFreeF ... = some true`), the
tries go after `last`, so no try register (`dfn`, the registers of the tried needs) may be read from
the key `o` to `last`.  `+soft-free` checks the RAW bodies of the blocks it walks; three gaps remain
between it and that fact in the virtual form modulo `unproxy` (track O49g 3): the blocks' ends
(`brn` / `clq` tests and jump arguments), the virtual ops of OTHER entries whose heads lie in the
region, and `unproxy` renaming a register into a try register (`SoftGaps`).  **`softRegion_free`**
proves the region fact (`SoftRegion`, the form `checks/Ska/DefFirstRunSoftCheck.lean` [27] executes)
from `softFree_sound` and the three gaps.

`LiveD` is `Live` with the length of its path (`live_depth`, `LiveD.live`); paths shorter than a bound
have the inversion of `Live` (`liveInv_depth`), so the chain lemmas (`tryFold_live`, over any
`LiveInv` relation) return a shorter path, for an induction on the path through a chain of tries.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-! ## Liveness by paths of bounded length -/

/-- **Liveness by a path of at most `d` jumps** (`Live` with its length). -/
inductive LiveD (bl : Map Blob) : Nat → Nat → Nat → Prop
  | here {d k : Nat} {b : Blob} {r : Nat} : HoonMap.get bl k = some b → BlockRF b r → LiveD bl d k r
  | next {d k : Nat} {b : Blob} {j : Jmp} {r : Nat} : HoonMap.get bl k = some b → j ∈ getJmps b.fin →
      LiveD bl d j.there r → r ∉ blockDefs b → LiveD bl (d + 1) k r

theorem live_depth {bl : Map Blob} {k r : Nat} (h : Live bl k r) : ∃ d, LiveD bl d k r := by
  induction h with
  | here hb hr => exact ⟨0, LiveD.here hb hr⟩
  | next hb hj _ hd ih => obtain ⟨d, h⟩ := ih; exact ⟨d + 1, LiveD.next hb hj h hd⟩

theorem LiveD.live {bl : Map Blob} {d k r : Nat} (h : LiveD bl d k r) : Live bl k r := by
  induction h with
  | here hb hr => exact Live.here hb hr
  | next hb hj _ hd ih => exact Live.next hb hj ih hd

/-- **Paths shorter than `D`** have the inversion of `Live`. -/
theorem liveInv_depth (bl : Map Blob) (D : Nat) : LiveInv bl (fun k y => ∃ d, d < D ∧ LiveD bl d k y) := by
  rintro k y ⟨d, hd, h⟩
  cases h with
  | here hb hr => exact ⟨_, hb, Or.inl hr⟩
  | next hb hj hl hdf => exact ⟨_, hb, Or.inr ⟨_, hj, ⟨_, by omega, hl⟩, hdf⟩⟩

/-! ## The region -/

/-- **The region fact** of an entry with tries (EXECUTED, `checks/Ska/DefFirstRunSoftCheck.lean` [27]):
in `bl` (the virtual form of the entries after it, modulo `unproxy`), no try register is live at the
key `o` with the try registers killed at `las`. -/
def SoftRegion (bl : Map Blob) (o las : Nat) (dfn : List Nat) : Prop :=
  ∀ y ∈ dfn, ¬ LiveK bl (fun x r => x = las ∧ r ∈ dfn) o y

/-- **The three gaps** between `+soft-free` (raw bodies) and the region fact, over the region
(`SoftReg`) of the raw blocks `bs`: the blocks' ends mention no try register (`fin`); the heads of the
other entries `cs` in the region read no try register virtually (`heads`); `unproxy` renames into a
try register only a try register, among the registers the region's blocks mention (`unp`). -/
structure SoftGaps (bs : Map Blob) (u : Nat → Nat) (cs : List SoftCall) (o las : Nat) (dfn : List Nat) : Prop where
  fin : ∀ k b, SoftReg bs o las k → HoonMap.get bs k = some b → ∀ z ∈ finRegs b.fin, z ∉ dfn
  heads : ∀ c ∈ cs, SoftReg bs o las c.head → ∀ p ∈ c.req, u p.1 ∉ dfn
  unp : ∀ k b, SoftReg bs o las k → HoonMap.get bs k = some b →
    ∀ z, (z ∈ finRegs b.fin ∨ ∃ op ∈ b.body, z ∈ Opt.poleRegs op) → u z ∈ dfn → z ∈ dfn

/-- The jumps of a block `+soft-free` goes on from are its `finNext`. -/
theorem getJmps_finNext {t : Termin} (h : finNext t ≠ []) {j : Jmp} (hj : j ∈ getJmps t) :
    j.there ∈ finNext t := by
  cases t <;> simp only [getJmps, finNext, List.mem_cons, List.not_mem_nil, or_false] at hj h ⊢
  all_goals first
    | exact absurd rfl h
    | exact hj.elim
    | (subst hj; simp)
    | (rcases hj with rfl | rfl <;> simp)

/-- **The region lies in the set `+soft-free` accepted.** -/
theorem softReg_free {bs : Map Blob} {o las : Nat} {dfn S : List Nat} (hS : FreeSet bs las dfn S)
    (ho : o = las ∨ o ∈ S) {k : Nat} (h : SoftReg bs o las k) : k ∈ S := by
  induction h with
  | key hne => exact ho.resolve_left hne
  | step _ hb hj hne ih =>
    obtain ⟨-, b', hb', -, hf, hs⟩ := hS _ ih
    rw [hb] at hb'; cases hb'
    exact (hs _ (getJmps_finNext hf hj)).resolve_left hne

theorem mem_poleRegs_of_aliasReads {op : Pole} {z : Nat} (h : z ∈ aliasReads op) : z ∈ Opt.poleRegs op := by
  unfold aliasReads at h
  split at h
  · exact List.mem_of_mem_erase h
  · exact h

/-- The registers of a renamed end (moved here from `DefFirstRunStraight.lean`). -/
theorem finRegs_renFin (u : Nat → Nat) (t : Termin) : finRegs (renFin u t) = (finRegs t).map u := by
  cases t <;> simp [renFin, finRegs, jmpRegs_ren]

/-- **The region fact from `+soft-free` and the three gaps** (track O49i). -/
theorem softRegion_free [HoonMapKeys Map] [MapKeys Map] {bs bl : Map Blob} {u : Nat → Nat} {cs : List SoftCall} {o las F : Nat}
    {dfn : List Nat} (hF : softFreeF bs las dfn F [o] [] = some true) (G : SoftGaps bs u cs o las dfn)
    (hbl : ∀ k, HoonMap.get bl k = (HoonMap.get bs k).map fun b => post (vOpsL u cs k) (renBlob u b)) :
    SoftRegion bl o las dfn := by
  obtain ⟨S, ho, hS⟩ := softFree_sound hF
  have key : ∀ k r, LiveK bl (fun x r => x = las ∧ r ∈ dfn) k r → r ∈ dfn → SoftReg bs o las k → False := by
    intro k r h
    induction h with
    | @here k b2 r hb2 hr hk =>
      intro hy hR
      obtain ⟨-, b, hb, ha, -, -⟩ := hS k (softReg_free hS ho hR)
      rw [hbl k, hb] at hb2
      simp only [Option.map_some, Option.some.injEq] at hb2
      subst hb2
      simp only [List.any_eq_false, List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at ha
      obtain ⟨-, hr⟩ := hr
      simp only [post, renBlob] at hr
      rcases hr with hr | ⟨-, hr⟩
      · rcases opsRF_append.mp hr with hr | ⟨-, hr⟩
        · obtain ⟨z, rfl, hz⟩ := opsRF_ren_back b.body hr
          obtain ⟨op, hop, hz⟩ := opsRF_mem hz
          have hz' := mem_poleRegs_of_aliasReads hz
          exact ha op hop z hz' (G.unp k b hR hb z (Or.inr ⟨op, hop, hz'⟩) hy)
        · obtain ⟨c, hc, ch, p, hp, rfl⟩ := opsRF_vOpsL.mp hr
          exact G.heads c hc (by rw [ch]; exact hR) p hp hy
      · rw [finRegs_renFin] at hr
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
        exact G.fin k b hR hb z hz (G.unp k b hR hb z (Or.inl hz) hy)
    | @next k b2 j r hb2 hj hl _ _ ih =>
      intro hy hR
      obtain ⟨-, b, hb, -, -, -⟩ := hS k (softReg_free hS ho hR)
      rw [hbl k, hb] at hb2
      simp only [Option.map_some, Option.some.injEq] at hb2
      subst hb2
      simp only [post, renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      by_cases e : j0.there = las
      · exact hl.not_kill ⟨e, hy⟩
      · exact ih hy (SoftReg.step (j := j0) hR hb hj0 e)
  intro y hy hl
  rcases ho with e | e
  · exact hl.not_kill ⟨e, hy⟩
  · exact key o y hl hy (SoftReg.key fun h => by
      obtain ⟨hne, -⟩ := hS o e
      exact hne h)

#check @LiveD
#check @live_depth
#check @LiveD.live
#check @liveInv_depth
#check @SoftRegion
#check @SoftGaps
#check @getJmps_finNext
#check @softReg_free
#check @mem_poleRegs_of_aliasReads
#check @softRegion_free

end Raw
end SkaModel
end Formalization
