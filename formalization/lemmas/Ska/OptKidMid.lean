import lemmas.Ska.OptKidPar
import lemmas.Ska.OptAliasSSAMid

/-!
# The path side of a simulation for `+remove-empty-middle` (track O50f)

`Compiler.MidKeeps (RobustKids N)` (`lemmas/Compiler/OptLinkTotalKid.lean`) is the one open per-pass fact of
`ReadsLoop` at the finish's straights.  The pass keeps every block and its body and rewrites each jump to the end
of a chain of bypassed relays (`SskChain`, `ssk_mfin`), so it is no `KSim` (which keeps or merges edges).  This
file is the path side of its simulation, the analogue of `KSim.keptLift` / `KSim.keptDom` / `KSim.dom`:

* **`ExU`**, the union of the levels (the after side of the simulation aims at it: the checker's levels are not
  monotone, track O50e), closed under the two rules of the levels (`exU_kid`, `exU_test`).
* **`mid_keptLift`**: a kept path after lifts to a kept path before, with bypassed blocks inserted, given the
  KEY STEP `MidKey` at its edges: a kept after-edge `P → Y'` into a block without a kid (`dead`) has a lift (a jump
  of `P` before with its chain of bypassed blocks to `Y'`) none of whose edges is excluded before.  `MidKey` is
  EXECUTED (track O50f, `scratch-2026-12-07/track-o50f/K2.lean`) with `ex` the union of the levels before, `ex'`
  the union after and `dead` a kid after, on the one-relay variants of the hand witnesses and the corpus middle
  steps.
* **`mid_keptDom`**, **`mid_dom`**: domination (over the kept edges) goes over for a dominator that is not
  bypassable (`SskByp`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **The union of the levels**: the edges excluded at some level. -/
def ExU (bl : Map Blob) (one cp ge : Bool) (P Y : Nat) : Prop := ∃ k, ExN bl one cp ge k P Y

section
variable {bl : Map Blob} {one : Bool}

/-- The union is closed under the kid rule. -/
theorem exU_kid {P Y : Nat} (h : KidAt bl (ExU bl one cp ge) one false cp P) : ExU bl one cp ge P Y := by
  obtain ⟨k, hk⟩ := kidAt_sup (bl := bl) h
  exact ⟨k + 1, Or.inl hk⟩

/-- The union is closed under the test rule. -/
theorem exU_test {P Y : Nat} {bP : Blob} {r d : Nat} (hR : Reach bl P) (hb : HoonMap.get bl P = some bP)
    (hT : TestSide true r d Y bP.fin) (hs : Src bl (ExU bl one cp ge) one false cp P r (1 - d)) :
    ExU bl one cp ge P Y := by
  obtain ⟨K, hK⟩ := exN_sup (bl := bl) (one := one) (cp := cp) (ge := ge)
  exact ⟨K + 1, Or.inr (Or.inl ⟨bP, r, d, hR, hb, hT,
    src_mono (fun P Y hE hx => let ⟨k, hk⟩ := hx; hK P Y hE k hk) (fun h => h)
      (fun h => absurd h Bool.false_ne_true) id hs⟩)⟩

end

/-- A kept segment ending at `P`, then a kept path from `P`. -/
theorem keptPath_app {ex : Nat → Nat → Prop} {P : Nat} {rest : List Nat} :
    ∀ (A : List Nat) (Y : Nat), KeptPath ex (Y :: (A ++ [P])) → KeptPath ex (P :: rest) →
      KeptPath ex (Y :: (A ++ P :: rest))
  | [], _, h1, h2 => keptPath_cons.mpr ⟨(keptPath_cons.mp h1).1, h2⟩
  | a :: A, _, h1, h2 => keptPath_cons.mpr ⟨(keptPath_cons.mp h1).1, keptPath_app A a (keptPath_cons.mp h1).2 h2⟩

section mid
variable {fuel : Nat} {bl bl' : Map Blob}

/-- **The key step of the middle pass** (track O50f; O50c 7.2, O50e 7.2): every after-edge `P → Y'` that `ex'` keeps,
out of a block `P` that a kept path reaches after, into a block that is not `dead`, has a lift before (a jump of `P`
with its chain of bypassed blocks to `Y'`) that `ex` keeps.  Executed (contrapositive form, `keyStepU`) with `ex` the
union of the levels before, `ex'` the union after, and `dead` a kid after (a block that no kept path reaches after
counts too: by the kept path to `P`, `Y'` is not one). -/
def MidKey (bl bl' : Map Blob) (ex ex' : Nat → Nat → Prop) (dead : Nat → Prop) : Prop :=
  ∀ P b' j', (∃ π, BPath bl' (P :: π) ∧ KeptPath ex' (P :: π)) → HoonMap.get bl' P = some b' → j' ∈ getJmps b'.fin → ¬ ex' P j'.there →
    ¬ dead j'.there → ∃ bP j l, HoonMap.get bl P = some bP ∧ j ∈ getJmps bP.fin ∧ SskChain bl j.there l j'.there ∧
      KeptPath ex (j'.there :: (l ++ [P]))

/-- **A kept path after lifts to a kept path before** (bypassed blocks inserted), from a block that is not `dead`,
when a `dead` block's edges are excluded after (`hdE`: a kid's, `exU_kid`) and the key step holds. -/
theorem mid_keptLift (hM : MidBlocks fuel bl bl') {ex ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hdE : ∀ Y Z, dead Y → ex' Y Z) (hkey : MidKey bl bl' ex ex' dead) :
    ∀ {L : List Nat}, BPath bl' L → ∀ o p, L = o :: p → KeptPath ex' (o :: p) → ¬ dead o →
      ∃ q, BPath bl (o :: q) ∧ KeptPath ex (o :: q) ∧ ∀ x ∈ q, x ∈ p ∨ SskByp bl x := by
  intro L h
  induction h with
  | start => intro o p e _ _; cases e; exact ⟨[], BPath.start, trivial, fun x hx => by cases hx⟩
  | @step p0 o0 b' j' hp hb hj ih =>
    intro o p e hk hd
    cases e
    obtain ⟨hn, hk0⟩ := keptPath_cons.mp hk
    obtain ⟨q0, hq0, hkq0, hm0⟩ := ih o0 p0 rfl hk0 (fun h => hn (hdE _ _ h))
    obtain ⟨bP, j, l, hbP, hjP, hl, hkl⟩ := hkey o0 b' j' ⟨p0, hp, hk0⟩ hb hj hn hd
    refine ⟨l ++ o0 :: q0, ssk_chain_bpath hl _ (BPath.step hq0 hbP hjP), keptPath_app l _ hkl hkq0,
      fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr (ssk_chain_byp hl x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rcases hm0 x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- **Kept domination goes over** for a dominator that is not bypassable, at a block that is not `dead`. -/
theorem mid_keptDom (hM : MidBlocks fuel bl bl') {ex ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (hdE : ∀ Y Z, dead Y → ex' Y Z) (hkey : MidKey bl bl' ex ex' dead) {K G : Nat} (h : KeptDom bl ex K G)
    (hK : ¬ SskByp bl K) (hG : ¬ dead G) : KeptDom bl' ex' K G := by
  intro π' hπ' hk'
  obtain ⟨q, hq, hkq, hm⟩ := mid_keptLift hM hdE hkey hπ' G π' rfl hk' hG
  rcases List.mem_cons.mp (h q hq hkq) with e | hx
  · exact e ▸ List.mem_cons_self
  · rcases hm K hx with h | h
    · exact List.mem_cons_of_mem _ h
    · exact absurd h hK

/-- **The key step with nothing excluded** holds: every jump after is the rewrite of a jump before (`ssk_mfin`). -/
theorem mid_key_false (hM : MidBlocks fuel bl bl') :
    MidKey bl bl' (fun _ _ => False) (fun _ _ => False) (fun _ => False) := by
  intro P b' j' _ hb hj _ _
  obtain ⟨b, f', hb0, hf, rfl⟩ := hM.back hb
  obtain ⟨j, hj0, l, hl⟩ := (ssk_mfin hf).1 _ hj
  exact ⟨b, j, l, hb0, hj0, hl, keptPath_false _⟩

/-- **Domination goes over** for a dominator that is not bypassable. -/
theorem mid_dom (hM : MidBlocks fuel bl bl') {K G : Nat} (h : Dom bl K G) (hK : ¬ SskByp bl K) : Dom bl' K G :=
  fun π' hπ' => mid_keptDom hM (fun _ _ h => h) (mid_key_false hM) (dom_kept h) hK id π' hπ' (keptPath_false _)

/-- **A test side after is the rewrite of the side's jump** (track O50q; the core of `mid_test`): the jump `j` to the
side `L` of a test before goes to `j'` (`rewriteJump`); `j'.there` is the test's side `s = v` after, unless the other
side's chain ends there too (then the test has `j'.there` on both sides). -/
theorem mid_test_rw {f f' : Termin} (h : middleFin bl (readersOf bl) fuel f = some f') {all : Bool} {s v L : Nat}
    (hT : TestSide all s v L f) :
    ∃ j j', j ∈ getJmps f ∧ j.there = L ∧ rewriteJump bl fuel j = some j' ∧ (TestSide all s v j'.there f' ∨
      ∃ jo ∈ getJmps f, jo.there ≠ L ∧ ∃ lo, SskChain bl jo.there lo j'.there) := by
  cases f with
  | brn s0 z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    obtain ⟨rfl, hT⟩ := hT
    rcases hT with ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩
    · refine ⟨z, z', by simp [getJmps], rfl, hz, ?_⟩
      by_cases e : o'.there = z'.there
      · exact Or.inr ⟨o, by simp [getJmps], hne, lo, e ▸ hlo⟩
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, e⟩⟩
    · refine ⟨o, o', by simp [getJmps], rfl, ho, ?_⟩
      by_cases e : z'.there = o'.there
      · exact Or.inr ⟨z, by simp [getJmps], hne, lz, e ▸ hlz⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, e⟩⟩
  | brz s0 z o =>
    simp only [middleFin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z', hz, o', ho, rfl⟩ := h
    obtain ⟨⟨lz, hlz⟩, -⟩ := ssk_rj fuel z z' hz
    obtain ⟨⟨lo, hlo⟩, -⟩ := ssk_rj fuel o o' ho
    obtain ⟨rfl, hT⟩ := hT
    rcases hT with ⟨rfl, rfl, hne⟩ | ⟨hall, rfl, rfl, hne⟩
    · refine ⟨z, z', by simp [getJmps], rfl, hz, ?_⟩
      by_cases e : o'.there = z'.there
      · exact Or.inr ⟨o, by simp [getJmps], hne, lo, e ▸ hlo⟩
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, e⟩⟩
    · refine ⟨o, o', by simp [getJmps], rfl, ho, ?_⟩
      by_cases e : z'.there = o'.there
      · exact Or.inr ⟨z, by simp [getJmps], hne, lz, e ▸ hlz⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨hall, rfl, rfl, e⟩⟩
  | _ => simp [TestSide] at hT

/-- **A test side after** (track O50f; O50c 7.2): the side `L` of a test before goes to the end `L'` of its chain
(`rewriteJump`); `L'` is the test's side `s = v` after, unless the other side's chain ends there too (then the test
has `L'` on both sides: O50c's case for `kid_contra`).  Track O50q: from `mid_test_rw`. -/
theorem mid_test {f f' : Termin} (h : middleFin bl (readersOf bl) fuel f = some f') {all : Bool} {s v L : Nat}
    (hT : TestSide all s v L f) :
    ∃ L' lL, SskChain bl L lL L' ∧ (TestSide all s v L' f' ∨
      ∃ jo ∈ getJmps f, jo.there ≠ L ∧ ∃ lo, SskChain bl jo.there lo L') := by
  obtain ⟨j, j', -, rfl, hj, h⟩ := mid_test_rw h hT
  obtain ⟨⟨l, hl⟩, -⟩ := ssk_rj fuel j j' hj
  exact ⟨j'.there, l, hl, h⟩

/-! ### The level induction of `MidKey` (track O50g): its frame

`MidKey` over the union of the levels before follows from `MidKey` at every level (the levels stabilize,
`exN_sup`), and at level `0` it holds (no edge is excluded; every jump after has a lift, `ssk_mfin`).  OPEN: the
step from the levels `≤ k` to `k + 1`, mutual with the kid transport (O50c 7.3-7.6). -/

/-- No edge excluded: every list of blocks is kept. -/
theorem keptPath_of_none {ex : Nat → Nat → Prop} (h : ∀ P Y, ¬ ex P Y) : ∀ L, KeptPath ex L
  | Y :: P :: p => keptPath_cons.mpr ⟨h P Y, keptPath_of_none h (P :: p)⟩
  | [_] => trivial
  | [] => trivial

/-- `keptPath_mono` for a SEGMENT of a path from `0`: the inclusion is asked at the reachable edges only. -/
theorem keptPath_seg_mono {ex ex' : Nat → Nat → Prop} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y) :
    ∀ (A : List Nat) (Y : Nat) {Q : List Nat}, BPath bl (Y :: (A ++ Q)) → KeptPath ex' (Y :: A) → KeptPath ex (Y :: A)
  | [], _, _, _, _ => trivial
  | a :: A, _, _, hB, h => by
    cases hB with
    | step hp hb hj =>
      exact keptPath_cons.mpr ⟨fun hx => (keptPath_cons.mp h).1
        (hex _ _ ⟨_, _, ssk_bpath_reach hp _ List.mem_cons_self, hb, hj, rfl⟩ hx),
        keptPath_seg_mono hex A a hp (keptPath_cons.mp h).2⟩

/-- **The key step at level `0`**: nothing is excluded before, and every jump after has a lift (`ssk_mfin`). -/
theorem midKey_zero (hM : MidBlocks fuel bl bl') {one cp : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop} :
    MidKey bl bl' (ExN bl one cp ge 0) ex' dead := by
  intro P b' j' _ hb hj _ _
  obtain ⟨b, f', hb0, hf, rfl⟩ := hM.back hb
  obtain ⟨j, hj0, l, hl⟩ := (ssk_mfin hf).1 _ hj
  exact ⟨b, j, l, hb0, hj0, hl, keptPath_of_none (fun _ _ h => h.elim) _⟩

/-- **The key step over the union of the levels before** from the key step at every level (the levels stabilize,
`exN_sup`; the lift's edges are reachable, `awi_reach_bpath`, `ssk_chain_bpath`). -/
theorem midKey_union (hM : MidBlocks fuel bl bl') {one cp : Bool} {ex' : Nat → Nat → Prop} {dead : Nat → Prop}
    (h : ∀ k, MidKey bl bl' (ExN bl one cp ge k) ex' dead) : MidKey bl bl' (ExU bl one cp ge) ex' dead := by
  obtain ⟨K, hK⟩ := exN_sup (bl := bl) (one := one) (cp := cp) (ge := ge)
  intro P b' j' hπ hb hj hn hd
  obtain ⟨bP, j, l, hbP, hjP, hl, hkl⟩ := h K P b' j' hπ hb hj hn hd
  obtain ⟨π, hπ', -⟩ := hπ
  obtain ⟨q, hq⟩ := awi_reach_bpath (ssk_mid_reach hM (ssk_bpath_reach hπ' P List.mem_cons_self))
  have hB : BPath bl (j'.there :: ((l ++ [P]) ++ q)) := by
    simpa using ssk_chain_bpath hl _ (BPath.step hq hbP hjP)
  exact ⟨bP, j, l, hbP, hjP, hl,
    keptPath_seg_mono (fun x y hR hx => let ⟨k, hk⟩ := hx; hK x y hR k hk) (l ++ [P]) j'.there hB hkl⟩

end mid

#check @ExU
#check @exU_kid
#check @exU_test
#check @keptPath_app
#check @MidKey
#check @mid_keptLift
#check @mid_keptDom
#check @mid_key_false
#check @mid_dom
#check @mid_test
#check @mid_test_rw
#check @keptPath_of_none
#check @keptPath_seg_mono
#check @midKey_zero
#check @midKey_union

end Opt
end SkaModel
end Formalization
