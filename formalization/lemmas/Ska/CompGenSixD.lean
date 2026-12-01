import lemmas.Ska.CompGenTop
import lemmas.Ska.CompSixLSClass
import lemmas.Ska.CompMinkC
import lemmas.Ska.CompRelCopy

/-!
# `[6 c a b]` under `%done` with any test, on the REAL result (`RunOKGD`)

README Gaps 12.39.  `six_doneGBW` (`CompSixLSWrap.lean`) states the relation
of a `%6` with a calling test on the UNWRAPPED result `nexU` (`WalkEq`),
since the wrapped fork of `+past-fork` repeats labels and `RunOKGB` asks
`nodup`.  `RunOKGD` (`CompGenTop.lean`) takes repeated labels (`LabDisj`,
`AgreeG` per label), so the relation is stated here on the result itself:

* `SixDG`, `SixD.toG`: `SixDW` with `RunOKGD` of the real result.
* `atL_none`, `atL_cons_ne`, `atL_cons_eq`, `notMem_of_atL`, `FillSemL.mono`,
  `FillSemL.toOne` (a conjunction of one need and `bunt`s is that need),
  `AgreeGA.part` (a part's `AgreeG` from the whole's, its labels apart from
  the other parts').
* `WrapL` (a branch's need, plain or wrapped at the fork's label) with
  `WrapL.cases`, `WrapL.atL_ne`, `WrapL.atL_self`, `WrapL.pairwise`.
* `sixBlk_fwdG`, `sixBlk_bwdG`: `sixBlk_fwd/bwd` with `RunOKGD` and `AgreeG`.
* `six_doneGD`: `six_doneGBW` on the real result.
* `sixDG_callTest`: the `q` of `[7 [[0 2] [0 3]] [6 [2 [0 3] [0 2]] [0 2] [0 2]]]`;
  `finishLUC_contractSixDG`, `sixCallTest22_contractG`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Needs at one label -/

theorem atL_none {es : List (Nat × Lazy S)} {o : Nat} (h : ∀ e ∈ es, e.1 ≠ o) : atL es o = [] := by
  unfold atL
  rw [List.filter_eq_nil_iff.mpr (fun e he hd => h e he (of_decide_eq_true hd))]
  rfl

theorem atL_cons_ne {e : Nat × Lazy S} {es : List (Nat × Lazy S)} {o : Nat} (h : e.1 ≠ o) :
    atL (e :: es) o = atL es o := by
  simp [atL, List.filter_cons, h]

theorem atL_cons_eq (e : Nat × Lazy S) (es : List (Nat × Lazy S)) : atL (e :: es) e.1 = e.2.sure :: atL es e.1 := by
  simp [atL, List.filter_cons]

theorem notMem_of_atL {es : List (Nat × Lazy S)} {o : Nat} (h : atL es o = []) : o ∉ es.map Prod.fst := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have hf : e ∈ es.filter (fun x => decide (x.1 = e.1)) := List.mem_filter.mpr ⟨he, by simp⟩
  unfold atL at h
  rw [List.map_eq_nil_iff] at h
  rw [h] at hf
  cases hf

section Fill
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
  {ned : Need} {lo : Nat} {A : List Pole} {s0 s : Noun}

theorem FillSemL.mono {Ls : List (Sure S)} {lo' : Nat} (h : FillSemL lib O c gul st t ned lo Ls A s0 s)
    (hl : lo' ≤ lo) : FillSemL lib O c gul st t ned lo' Ls A s0 s :=
  fun R hR => ⟨fun f => by
    obtain ⟨R', r, hh, k⟩ := (h R hR).1 f
    exact ⟨R', r, hh, fun x hx hn => k x (hx.elim Or.inl fun e => Or.inr (Nat.lt_of_lt_of_le e hl)) hn⟩,
    (h R hR).2⟩

/-- **The entry semantics under a map of the fills** (same input need). -/
theorem EntA.imp {Ls Ls' : List (Sure S)} {lo' : Nat} {a : Nat} {B : List Pole} {fin : Termin}
    (h : EntA lib O c gul st t ned lo Ls a B fin s0 s)
    (hF : ∀ A', FillSemL lib O c gul st t ned lo Ls A' s0 s → FillSemL lib O c gul st t ned lo' Ls' A' s0 s) :
    EntA lib O c gul st t ned lo' Ls' a B fin s0 s :=
  let ⟨A', hf, hj⟩ := h
  ⟨A', hF A' hf, hj⟩

/-- **A jump into a block that is a fill of one need and a hop** (the form
of `fillSem_runK`, from the entry semantics). -/
theorem entA_runK {L : Sure S} {a : Nat} {th : Jmp}
    (E : EntA lib O c gul st t ned lo [L] a [] (Termin.hop th) s0 s) {R : Map (Option Noun)} (hR : HoldsN ned R s0) :
    (FitsS L s → ∃ R', HoldsS L R' s ∧
      (∀ x, (NMem ned x ∨ x < lo) → ¬ NMem L.ned x → SkaModel.read x R' = SkaModel.read x R) ∧
      goJ lib O c gul st R t (jmp0 a) = goJ lib O c gul st R' t th) ∧
    (¬ FitsS L s → goJ lib O c gul st R t (jmp0 a) = some (Tone.two t, st)) := by
  refine ⟨fun f => ?_, fun f => (E.goes hR).2 ⟨L, List.mem_singleton.mpr rfl, f⟩⟩
  obtain ⟨R', e, hh, k⟩ := (E.goes hR).1 (fun L' hL' => by rw [List.mem_singleton.mp hL']; exact f)
  exact ⟨R', hh L (List.mem_singleton.mpr rfl),
    fun x hx hn => k x hx (fun L' hL' => by rw [List.mem_singleton.mp hL']; exact hn), by rw [e, execBlob_hop]⟩

/-- **A conjunction of one need and `bunt`s fills that need.** -/
theorem FillSemL.toOne {Ls : List (Sure S)} {M : Sure S} (h : FillSemL lib O c gul st t ned lo Ls A s0 s)
    (hm : M ∈ Ls) (hb : ∀ L ∈ Ls, L = M ∨ L = Sure.bunt) : FillSem lib O c gul st t ned lo M A s0 s := by
  intro R hR
  refine ⟨fun f => ?_, fun nf => (h R hR).2 ⟨M, hm, nf⟩⟩
  obtain ⟨R', r, hh, k⟩ := (h R hR).1 (fun L hL => by
    rcases hb L hL with rfl | rfl
    · exact f
    · exact fitsS_bunt s)
  exact ⟨R', r, hh M hm, fun x hx hn => k x hx (fun L hL => by
    rcases hb L hL with rfl | rfl
    · exact hn
    · exact fun h' => by simp [Sure.bunt, NMem] at h')⟩

end Fill

/-- **A part's `AgreeG` from the whole's**: the part's blocks are the whole's
in its range, its entries are the whole's, and at every label of its range the
whole has the part's needs and no other. -/
theorem AgreeGA.part {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ} {t : Trace}
    {cf : Map (Nat × List Nat)} {ned : Need} {gW0 gW1 gA gB : Gen Map} {W laz : Lazy S} {s0 s : Noun}
    (ag : AgreeGA lib O c gul st t cf ned gW0 gW1 W s0 s)
    (h0 : gW0.bo ≤ gA.bo) (h1 : gB.bo ≤ gW1.bo) (hre : gB.re ≤ gW1.re)
    (hblk : ∀ o, gA.bo ≤ o → o < gB.bo → HoonMap.get gW1.blocks o = HoonMap.get gB.blocks o)
    (hlab : ∀ e ∈ entries laz, e.1 < gB.bo)
    (hsub : ∀ e ∈ entries laz, e ∈ entries W)
    (hsu : ∀ o, gA.bo ≤ o → o < gB.bo → suresAt W o = suresAt laz o) :
    AgreeGA lib O c gul st t cf ned gA gB laz s0 s := by
  refine ⟨fun o l u hn => ?_, fun o ho l => ?_⟩
  · have hW : o ∉ (entries W).map Prod.fst := by
      apply notMem_of_atL
      show suresAt W o = []
      rw [hsu o l u]; exact suresAt_nil hn
    rw [ag.1 o (by omega) (by omega) hW, hblk o l u]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
    have u := hlab e he
    obtain ⟨B, th, hg, hE⟩ := ag.2 e.1 (List.mem_map_of_mem (hsub e he)) (by omega)
    refine ⟨B, th, (hblk e.1 l u).symm.trans hg, ?_⟩
    rw [← hsu e.1 l u]; exact hE.imp (fun A hA => hA.mono hre)

/-! ## A branch's need, plain or wrapped -/

/-- **The need of a branch as `+past-fork` leaves it**: plain, or wrapped in
a bond at the fork's own label. -/
def WrapL (y : Nat) (x l : Lazy S) : Prop := l = x ∨ l = mk (Sure.bunt : Sure S) [] [(y, x)]

/-- **The entries of a branch at the fork**: the wrapper (`bunt`, at `y`),
the branch's need at `y`, or an entry of the branch's need. -/
theorem WrapL.cases {y : Nat} {x l : Lazy S} (h : WrapL y x l) :
    ∀ e ∈ (y, l) :: entries l, (e.1 = y ∧ e.2.sure = Sure.bunt) ∨ e = (y, x) ∨ e ∈ entries x := by
  intro e he
  rcases h with h | h <;> subst l
  · rcases List.mem_cons.mp he with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [entries_wrap] at he
    rcases List.mem_cons.mp he with h | h
    · exact Or.inl ⟨by rw [h], by rw [h]; rfl⟩
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem WrapL.mem_self {y : Nat} {x l : Lazy S} (h : WrapL y x l) : (y, x) ∈ (y, l) :: entries l := by
  rcases h with h | h <;> subst l
  · exact List.mem_cons_self
  · rw [entries_wrap]; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem WrapL.atL_ne {y : Nat} {x l : Lazy S} (h : WrapL y x l) {o : Nat} (ho : y ≠ o) :
    atL ((y, l) :: entries l) o = atL (entries x) o := by
  rcases h with h | h <;> subst l
  · exact atL_cons_ne ho
  · rw [entries_wrap, atL_cons_ne ho, atL_cons_ne ho]

theorem WrapL.atL_self {y : Nat} {x l : Lazy S} (h : WrapL y x l) (hx : ∀ e ∈ entries x, e.1 ≠ y) :
    atL ((y, l) :: entries l) y = [x.sure] ∨ atL ((y, l) :: entries l) y = [Sure.bunt, x.sure] := by
  rcases h with h | h <;> subst l
  · left
    rw [atL_cons_eq (y, x) (entries x), atL_none hx]
  · right
    rw [entries_wrap, atL_cons_eq (y, _) _, atL_cons_eq (y, x) (entries x), atL_none hx]
    rfl

/-- The entries of a branch at the fork are apart within a label. -/
theorem WrapL.pairwise {y : Nat} {x l : Lazy S} (h : WrapL y x l) (hd : LabDisj x) (hx : ∀ e ∈ entries x, e.1 ≠ y) :
    ((y, l) :: entries l).Pairwise fun e e' => e.1 = e'.1 → ∀ r, NMem e.2.sure.ned r → ¬ NMem e'.2.sure.ned r := by
  rcases h with h | h <;> subst l
  · refine List.Pairwise.cons (fun e' he' heq => absurd heq.symm (hx e' he')) hd
  · rw [entries_wrap]
    refine List.Pairwise.cons (fun e' _ _ r hr => by simp [Sure.bunt, NMem] at hr) ?_
    exact List.Pairwise.cons (fun e' he' heq => absurd heq.symm (hx e' he')) hd

/-- Two lists of entries whose labels are apart are apart within a label. -/
theorem pairwise_apart {l1 l2 : List (Nat × Lazy S)}
    (h1 : l1.Pairwise fun e e' => e.1 = e'.1 → ∀ r, NMem e.2.sure.ned r → ¬ NMem e'.2.sure.ned r)
    (h2 : l2.Pairwise fun e e' => e.1 = e'.1 → ∀ r, NMem e.2.sure.ned r → ¬ NMem e'.2.sure.ned r)
    (hap : ∀ e ∈ l1, ∀ e' ∈ l2, e.1 ≠ e'.1) :
    (l1 ++ l2).Pairwise fun e e' => e.1 = e'.1 → ∀ r, NMem e.2.sure.ned r → ¬ NMem e'.2.sure.ned r :=
  List.pairwise_append.mpr ⟨h1, h2, fun a ha b hb hab => absurd hab (hap a ha b hb)⟩

/-! ## The relation -/

theorem SixGoal.notNext {pk : Bool} {bo : Nat} {goal : CGoal S} (h : SixGoal pk bo goal) : NotNext goal := by
  cases goal with
  | done => trivial
  | pick _ _ => trivial
  | next _ _ => exact h.elim

/-- **`SixDW` on the real result**: every run under a goal of `SixGoal pk`
(`%done`, or `%pick` for a test) returns a result that meets `RunOKGD`
(labels possibly repeated).  (No count of entries since `six_doneGD` covers
the big fork: a count fed only its own premise.) -/
abbrev SixDG (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) (pk : Bool) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (goal : CGoal S),
    SixGoal pk g0.bo goal → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm goal.toL region g0 = some (nex, g1) →
    RunOKGD lib N P f goal g0 g1 nex

/-- **At most `k` entries** in the result of every run of `nm` under a goal
of `SixGoal pk`. -/
abbrev DoneCount (env : CallEnv) (nm : Nomm) (pk : Bool) (k : Nat) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (goal : CGoal S),
    SixGoal pk g0.bo goal → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm goal.toL region g0 = some (nex, g1) → (entries nex.laz).length ≤ k

/-- **A clean sure need, apart from the entries' needs,** in the result of
every run of a test under `%pick` (from a state as `SixDG` has it).  The
second half (`SureApart` of `CompGenClass.lean`) is what `+lazy-shut` asks
since the fills may read the sure registers (`SuOf`). -/
abbrev PickClean (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (goal : CGoal S),
    SixGoal true g0.bo goal → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm goal.toL region g0 = some (nex, g1) → Clean (nex.laz : Lazy S).sure.ned ∧
      ∀ e ∈ entries (nex.laz : Lazy S), ∀ r, NMem e.2.sure.ned r → ¬ NMem nex.laz.sure.ned r

theorem SixD.toG {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : SixD (S := S) (Map := Map) lib N env P f nm 0) : SixDG (S := S) (Map := Map) lib N env P f nm false :=
  fun goal hg b0 d0 hu hcl hcb hr => by
    obtain rfl := hg.done
    exact (H b0 d0 hu hcl hcb hr).1.toGD (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (H b0 d0 hu hcl hcb hr).2))
      (fun _ h => h.off)

theorem SixD.count {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} {k : Nat}
    (H : SixD (S := S) (Map := Map) lib N env P f nm k) : DoneCount (S := S) (Map := Map) env nm false k :=
  fun goal hg b0 d0 hu hcl hcb hr => by
    obtain rfl := hg.done
    exact (H b0 d0 hu hcl hcb hr).2

/-- **A test of `PickD` with no entry meets `SixDG` at `%pick`** (`RunOKGB.toGD`,
which since C16 asks an entry-free result). -/
theorem PickD.toG {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : PickD (S := S) (Map := Map) lib N env P f nm 0) : SixDG (S := S) (Map := Map) lib N env P f nm true := by
  intro sup region g0 g1 nex goal hg b0 d0 hu hcl hcb hr
  cases goal with
  | pick z o =>
    have H' := H z o hg.2.1 hg.2.2.1 hg.2.2.2 b0 d0 hu hcl hcb hr
    exact H'.1.toGD (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp H'.2)) (fun _ h => h.off)
  | done => exact absurd (show true = false from hg) (by decide)
  | next _ _ => exact hg.elim

theorem WrapL.mem_of {y : Nat} {x l : Lazy S} (h : WrapL y x l) {e : Nat × Lazy S} (he : e ∈ entries x) :
    e ∈ (y, l) :: entries l := by
  rcases h with h | h <;> subst l
  · exact List.mem_cons_of_mem _ he
  · rw [entries_wrap]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)

/-! ## The end behind `+lazy-shut` (shared by `%next` and `%done`) -/

/-- **The gate of `+kern` does nothing on a need that asks nothing.** -/
theorem kernGate_bunt (r o oL : Nat) (g : Gen Map) :
    (kernGate r o oL (Sure.bunt : Sure S) : CM Map Unit) g = some ((), g) := by
  unfold kernGate
  rw [bind_apply, sureRequireLook_bunt]
  simp [pure_apply]

/-- **`+kern` on a lazy need whose sure part asks nothing**: the walk over
the entries only, the block `o` untouched (`kern_specL` without the root). -/
theorem kern_specBunt {o : Nat} {F : List (ForkE S)} {B : List (Nat × Lazy S)} {g g' : Gen Map} {r : Nat}
    (h : kern o (mk Sure.bunt F B) g = some (r, g')) (hd : g.drop = false) (hI : CondBelow g) :
    r = g.re ∧ WalkOKL (ProxyFor r) (KernPW (S := S) (Map := Map) r) { g with re := g.re + 1 } g'
      (entries (mk Sure.bunt F B : Lazy S)) := by
  obtain ⟨rfl, h3⟩ := kern_walk h hd
  have hI1 : CondBelow ({ g with re := g.re + 1 } : Gen Map) := fun k hk => by
    have := hI k hk; simp only; omega
  refine ⟨rfl, ?_⟩
  unfold walkLazy at h3
  rw [bind_apply, kernGate_bunt, Option.bind_some] at h3
  split at h3
  · rename_i hfb
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
    obtain ⟨rfl, rfl⟩ := hfb
    have h' : some ((), ({ g with re := g.re + 1 } : Gen Map)) = some ((), g') := h3
    cases h'
    have e : entries (mk (Sure.bunt : Sure S) [] [] : Lazy S) = [] := by simp [entries, bondEntries, forkEntries]
    rw [e]; exact WalkOKL.nil (ProxyFor.refl g.re) _ _
  · obtain ⟨u2, g2, h2, h4⟩ := bind_some h3
    have WF := walkForks_okL (ProxyFor.refl g.re) (fun _ _ _ a b => ProxyFor.trans a b)
      (fun _ _ h _ hk => ProxyFor.get_lt h hk) (fun _ _ h hb => h.1.below hb) (kernPW_mono g.re)
      (kernGate_okW g.re o) F _ g2 h2 hd hI1
    have WB := walkBonds_okL (ProxyFor.refl g.re) (fun _ _ _ a b => ProxyFor.trans a b)
      (fun _ _ h _ hk => ProxyFor.get_lt h hk) (fun _ _ h hb => h.1.below hb) (kernPW_mono g.re)
      (kernGate_okW g.re o) B g2 g' h4 (WF.drop.trans hd) (WF.cnd.1.below hI1)
    refine (WalkOKL.trans (C := ProxyFor g.re) (fun _ _ _ a b => ProxyFor.trans a b)
      (fun _ _ h _ hk => ProxyFor.get_lt h hk) (kernPW_mono g.re) WF WB).perm ?_
    simp only [entries]
    exact List.perm_append_comm

/-- **A walk that puts ops in front of lazy blocks grows the state**, the
blocks at its labels being `[[] B fin]`. -/
theorem WalkOKL.growU {C : Gen Map → Gen Map → Prop}
    {P : Map (Nat × List Nat) → Nat → Nat → Nat → Sure S → List Pole → Prop} {g g' : Gen Map}
    {es : List (Nat × Lazy S)} (W : WalkOKL C P g g' es)
    (hb : ∀ e ∈ es, ∃ B fin, HoonMap.get g.blocks e.1 = some ⟨[], B, fin⟩) : GrowU g g' := by
  have key : ∀ k, (HoonMap.get g'.blocks k = HoonMap.get g.blocks k) ∨
      ∃ B fin A, HoonMap.get g.blocks k = some ⟨[], B, fin⟩ ∧ HoonMap.get g'.blocks k = some ⟨[], A, fin⟩ := by
    intro k
    by_cases hm : k ∈ es.map Prod.fst
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨B, fin, hB⟩ := hb e he
      obtain ⟨As, hA, -, -⟩ := W.at_ e.1
      exact Or.inr ⟨B, fin, _, hB, hA B fin hB⟩
    · exact Or.inl (W.other k hm)
  refine ⟨Nat.le_of_eq W.bo.symm, W.drop, fun k b _ h => ?_, fun k b' h => ?_⟩
  · rcases key k with e | ⟨B, fin, A, h1, h2⟩
    · exact ⟨b, e.trans h, rfl, rfl⟩
    · rw [h1] at h; cases h; exact ⟨_, h2, rfl, rfl⟩
  · rcases key k with e | ⟨B, fin, A, h1, h2⟩
    · exact Or.inl ⟨b', e.symm.trans h, rfl, rfl⟩
    · rw [h2] at h; cases h; exact Or.inl ⟨_, h1, rfl, rfl⟩

/-- **The block of `+copy`**: its ops, on registers of the two needs or
fresh ones, in front of the hop; and the copy grows the state. -/
theorem copy_blk {first : Next S} {second : Sure S} {g g' : Gen Map} {nex : Next S}
    (h : copy first second g = some (nex, g')) (hd : g.drop = false) (h1 : NB g.re first.laz.ned)
    (h2 : NB g.re second.ned) (hj : JumpsBelow (Termin.hop first.th) g.bo) (hu : UpBelow g) :
    (∃ A, HoonMap.get g'.blocks g.bo = some ⟨[], A, Termin.hop first.th⟩ ∧
      RegsIn (fun y => NMem first.laz.ned y ∨ NMem second.ned y ∨ (g.re ≤ y ∧ y < g'.re)) A) ∧
    GrowU g g' ∧ g'.cond = g.cond := by
  simp only [copy] at h
  obtain ⟨o, g0, h0, h⟩ := bind_some h
  rw [emit_apply] at h0
  simp only [Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨laz, g3, h1', h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [copyLazy] at h1'
  obtain ⟨⟨n1, o1⟩, g2, h2', h1'⟩ := bind_some h1'
  obtain ⟨_, g4, h3, h1'⟩ := bind_some h1'
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  obtain ⟨Aops, eA, O⟩ := copyNeed_spec _ _ _ _ _ _ h2'
  have RA := copyNeed_regsA (P := fun y => NMem first.laz.ned y ∨ NMem second.ned y ∨ g.re ≤ y) _ _ _ _ _ _ h2'
    (fun y hy => Or.inr (Or.inr hy)) (fun y hy => Or.inl hy) (fun y hy => Or.inr (Or.inl hy)) (RegsIn.nil _)
  have RB := copyNeed_regs _ _ _ _ _ _ h2' h1 h2 (RegsIn.nil _)
  have dE : (g.emitted ⟨[], [], Termin.hop first.th⟩).drop = false := by simp [Gen.emitted, hd]
  have d2 : g2.drop = false := by rw [O.gen]; exact dE
  have GE := growU_emit (b := ⟨[], [], Termin.hop first.th⟩) hj hu
  have G2 : GrowU (g.emitted ⟨[], [], Termin.hop first.th⟩) g2 := by
    rw [O.gen]; exact growU_same rfl rfl (fun _ => rfl)
  have G3 := growU_addOps h3 (G2.up (GE.up hu))
  obtain ⟨b, hb, rfl⟩ := addOps_spec h3 d2
  have hb' : b = ⟨[], [], Termin.hop first.th⟩ := by
    rw [O.gen] at hb
    have e := emitted_get g ⟨[], [], Termin.hop first.th⟩ hd
    have e' : HoonMap.get ({ g.emitted ⟨[], [], Termin.hop first.th⟩ with re := g2.re } : Gen Map).blocks g.bo =
      some ⟨[], [], Termin.hop first.th⟩ := e
    rw [e'] at hb; cases hb; rfl
  subst hb'
  refine ⟨⟨o1, by simp [HoonMap.get_put], fun p hp x hx => ?_⟩, GE.trans (G2.trans G3), ?_⟩
  · simp only at RA RB
    rcases RA p hp x hx with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e, RB p hp x hx⟩)
  · show g2.cond = g.cond
    rw [O.gen]; unfold Gen.emitted; split <;> rfl

/-- **A bind whose first step is known.** -/
theorem bind_eq_of {α β : Type} {x : CM Map α} {f : α → CM Map β} {g g' : Gen Map} {a : α} {r : β × Gen Map}
    (hx : x g = some (a, g')) (h : (x >>= f) g = some r) : f a g' = some r := by
  rw [bind_apply, hx] at h; exact h

/-- **`+copy` of a lazy first with a sure second** keeps the first's forks
and bonds and copies the sure parts. -/
theorem copyL_sure (X : Lazy S) (th : Jmp) (s2 : Sure S) :
    (copyL ⟨X, th⟩ (ofSure s2) : CM Map (NextL S)) =
      (fun n : Next S => (⟨mk n.laz X.fork X.bond, n.th⟩ : NextL S)) <$> copy ⟨X.sure, th⟩ s2 := by
  rcases X with ⟨s1, f1, b1⟩
  simp [copyL, copy, copyLazyL, copyLazy, ofSure]

/-- **The end of a run behind `+lazy-shut`**, the part a `%6` under
`%next` (`runOKGen_shut`) and under `%done` (`six_doneGD`) share: the run's
lazy result `W` is the copy of a first `X` with the fork `lw` (labels apart);
`+kern` fills the lazy blocks of `lw` from one register (`g1.re`) and
`+copy` adds it to `X`'s sure part.  `sem`: a program that agrees with the
end agrees with the run at the input need `[ned g1.re]` for `[s0 s]`, and the
copy block puts the subject in `g1.re`; the input need is one of `NedOK`,
its sure registers kept by the copy block (`copy_okR`) and, where they are
`X`'s, sure registers of the run's result `W`. -/
structure ShutEnd (lib : Lib) (g0 g1 g9 : Gen Map) (X W lw : Lazy S) (o : Nat) (nex : NextL S) : Prop where
  re : g1.re + 1 ≤ g9.re
  bo : g9.bo = g1.bo + 1
  drop : g9.drop = g1.drop
  blk : ∀ k, k < g1.bo → k ∉ (entries lw).map Prod.fst → HoonMap.get g9.blocks k = HoonMap.get g1.blocks k
  grow : GrowU g1 g9
  cfr : CondFresh g1 g9
  cond : ∀ k, k < g1.re → HoonMap.get g9.cond k = HoonMap.get g1.cond k
  th : nex.th = jmp0 g1.bo
  hop : ∃ A, HoonMap.get g9.blocks g1.bo = some ⟨[], A, Termin.hop (jmp0 o)⟩
  laz : nex.laz = mk nex.laz.sure X.fork X.bond
  ent : entries nex.laz = entries X
  regs : ∀ y, NMem nex.laz.sure.ned y → NMem X.sure.ned y ∨ (g1.re ≤ y ∧ y < g9.re)
  dist : Distinct nex.laz.sure.ned
  ncond : ∀ y, NMem nex.laz.sure.ned y → HoonMap.get g9.cond y = Option.none
  fits : ∀ s, FitsS W.sure s → FitsS nex.laz.sure s
  clean : Clean nex.laz.sure.ned
  sem : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
    ∀ (c : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ) (gul s0 s : Noun),
    NedOK g0.re g9.re (SuOf nex.laz) (fun x => ∃ e ∈ entries W, NMem e.2.sure.ned x) ned →
    (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf ned g0 g9 nex.laz s0 s) →
    (∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k) ∧
    (∀ (st' : σ) (t' : Trace), AgreeGA lib O c gul st' t' cf (Need.pair ned (Need.this g1.re)) g0 g1 W (C s0 s) s) ∧
    (∀ x, NMem (Need.pair ned (Need.this g1.re)) x → g1.re ≤ x ∨ SuOf W x ∨ x < g0.re) ∧
    ∀ (st : σ) (t : Trace) (regs : Map (Option Noun)), HoldsS nex.laz.sure regs s → HoldsN ned regs s0 →
      ∃ R', HoldsS W.sure R' s ∧ HoldsN (Need.pair ned (Need.this g1.re)) R' (C s0 s) ∧
        (∀ x, (x < g0.re ∨ NMem ned x) → SkaModel.read x R' = SkaModel.read x regs) ∧
        goJ lib O c gul st regs t nex.th = goJ lib O c gul st R' t (jmp0 o)

/-- **`ShutEnd` of the run's end**, from the run's facts at its final state
`g1` (`+copy`'s `addOps o []` of `gE`): its result `W` with the labels,
registers and `cond` of a `RunOKGen` / `RunOKGD` result. -/
theorem shutEnd_of (lib : Lib) {g0 g1 gE gK g9 : Gen Map} {X W : Lazy S} {F : List (ForkE S)}
    {B : List (Nat × Lazy S)} {o r : Nat} {nex : NextL S}
    (hW : W.sure = ⟨X.sure.ned, HoonSet.uni X.sure.lok HoonSet.empty⟩)
    (hEE : entries W = entries X ++ entries (mk (Sure.bunt : Sure S) F B))
    (hXl : ∀ e ∈ entries X, e.1 ∉ (entries (mk (Sure.bunt : Sure S) F B)).map Prod.fst)
    (labs : ∀ e ∈ entries W, g0.bo ≤ e.1 ∧ e.1 < g1.bo ∧
      ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (eregs : ∀ e ∈ entries W, Distinct e.2.sure.ned ∧ ∀ x, NMem e.2.sure.ned x → x < gE.re)
    (econd : ∀ e ∈ entries W, ∀ x, NMem e.2.sure.ned x → HoonMap.get g1.cond x = Option.none)
    (hLD : LabDisj W) (dist : Distinct X.sure.ned) (hcl : Clean X.sure.ned)
    (hsa : ∀ e ∈ entries W, ∀ x, NMem e.2.sure.ned x → ¬ NMem X.sure.ned x)
    (ncond : ∀ x, NMem X.sure.ned x → HoonMap.get g1.cond x = Option.none)
    (hs1 : ∀ x, NMem X.sure.ned x → g0.re ≤ x ∧ x < gE.re) (hre : g0.re ≤ gE.re) (hbo : g0.bo ≤ g1.bo)
    (ho : 1 ≤ o ∧ o < g1.bo)
    (hadd : addOps o [] gE = some ((), g1)) (hdE : gE.drop = false) (cbE : CondBelow gE) (uE : UpBelow gE)
    (hk : kern o (mk Sure.bunt F B) gE = some (r, gK))
    (hc : copyL ⟨X, jmp0 o⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) gK = some (nex, g9)) :
    ShutEnd lib g0 g1 g9 X W (mk (Sure.bunt : Sure S) F B) o nex := by
  have cl9 : Clean nex.laz.sure.ned := clean_copyL hc hcl (by simp [ofSure, Clean])
  obtain ⟨A1, r1, b1, d1⟩ := addOps_nil hadd
  have c1 : g1.cond = gE.cond := (KC.addOps' _ _).keep _ _ _ hadd
  obtain ⟨rfl, Wk⟩ := kern_specBunt hk hdE cbE
  have cbE1 : CondBelow ({ gE with re := gE.re + 1 } : Gen Map) := fun k hk => by
    have := cbE k hk; simp only; omega
  have cbK : CondBelow gK := Wk.cnd.1.below cbE1
  have reK : gE.re + 1 ≤ gK.re := Wk.le
  have boK : gK.bo = gE.bo := Wk.bo
  have dK : gK.drop = false := Wk.drop.trans hdE
  have inL : ∀ e ∈ entries (mk (Sure.bunt : Sure S) F B), e ∈ entries W := fun e he => by
    rw [hEE]; exact List.mem_append_right _ he
  have GK0 := Wk.growU (fun e he => by
    obtain ⟨_, _, B, th', h2⟩ := labs e (inL e he)
    exact ⟨B, _, (A1 e.1).symm.trans h2⟩)
  have GK : GrowU gE gK := ⟨GK0.bo, GK0.drop, GK0.keep, GK0.new⟩
  have G1E : GrowU g1 gE := growU_same b1.symm d1.symm (fun k => (A1 k).symm)
  -- `+copy`
  rw [copyL_sure, map_apply] at hc
  obtain ⟨⟨nexO, g9'⟩, hcO, e9⟩ := Option.map_eq_some_iff.mp hc
  simp only [Prod.mk.injEq] at e9
  obtain ⟨hnx, e9b⟩ := e9
  obtain rfl := e9b.symm
  have hlz : nex.laz = mk nexO.laz X.fork X.bond := by rw [← hnx]
  have hth : nex.th = nexO.th := by rw [← hnx]
  have hsu : nex.laz.sure = nexO.laz := by rw [hlz]; rfl
  obtain ⟨EK9, thO, bo9, regO, CP⟩ := copy_ok hcO
  have e9re : gK.re ≤ g9.re := EK9.1
  obtain ⟨⟨A9, hA9, rA9⟩, GK9, cK9⟩ := copy_blk hcO dK (fun y hy => by have := hs1 y hy; omega)
    (fun y hy => by simp only [NMem] at hy; omega) (jumpsBelow_hop ho.1 (by simp only [jmp0]; omega)) (GK.up uE)
  have CPre : CopyPre X.sure.ned (Need.this gE.re) gK.re :=
    ⟨hcl, trivial, ⟨dist, trivial, fun x hx hx' => by
      have := hs1 x hx; simp only [NMem] at hx'; omega⟩, fun y hy => by
      rcases hy with hy | hy
      · have := hs1 y hy; omega
      · simp only [NMem] at hy; omega⟩
  obtain ⟨Dist9, FitsIff, -⟩ := CP CPre
  have hreg : ∀ y, NMem nex.laz.sure.ned y → NMem X.sure.ned y ∨ y = gE.re ∨ (gK.re ≤ y ∧ y < g9.re) :=
    fun y hy => by
      rw [hsu] at hy
      rcases regO y hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have eN : entries nex.laz = entries X := by
    rw [hlz, entries_eq, entries_eq X]; rfl
  -- `cond` along the way
  have cE : ∀ k, k < gE.re + 1 → HoonMap.get gK.cond k = HoonMap.get gE.cond k := fun k hk =>
    Wk.cnd.get_lt hk
  have nE : ∀ x, NMem X.sure.ned x → HoonMap.get g9.cond x = Option.none := fun x hx => by
    rw [cK9, cE x (by have := hs1 x hx; omega), ← c1]; exact ncond x hx
  have nr : HoonMap.get g9.cond gE.re = Option.none := by
    rw [cK9, cE _ (Nat.lt_succ_self _)]; exact condBelow_none cbE (Nat.le_refl _)
  have nK : ∀ x, gK.re ≤ x → HoonMap.get g9.cond x = Option.none := fun x hx => by
    rw [cK9]; exact condBelow_none cbK hx
  have hcf1 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
      ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k := fun cf hcf k hk => by
    rw [hcf k (by omega), cK9, cE k (by omega), c1]
  -- the copy block, unproxied
  have blk9 : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < g9.re → HoonMap.get cf k = HoonMap.get g9.cond k) →
      (HoonMap.get g9.blocks gK.bo).map (unproxyBlob cf) = HoonMap.get g9.blocks gK.bo := fun cf hcf => by
    rw [hA9, Option.map_some]
    congr 1
    refine unproxyBlob_fix (P := fun y => NMem X.sure.ned y ∨ y = gE.re ∨ (gK.re ≤ y ∧ y < g9.re))
      (b := ⟨[], A9, Termin.hop (jmp0 o)⟩) (fun x hx => ?_)
      ⟨fun x hx => absurd hx List.not_mem_nil, fun p hp x hx => ?_, jmpIn_jmp0 _ _⟩
    · rcases hx with hx | rfl | ⟨h1, h2⟩
      · rw [hcf x (by have := hs1 x hx; omega)]; exact nE x hx
      · rw [hcf _ (by omega)]; exact nr
      · rw [hcf x h2]; exact nK x h1
    · rcases rA9 p hp x hx with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
  refine { re := by omega
           bo := by omega
           drop := by rw [EK9.2.2.1, dK, d1, hdE]
           blk := fun k hk hn => by rw [EK9.2.2.2 k (by omega), Wk.other k hn, A1 k]
           grow := G1E.trans (GK.trans GK9)
           cfr := (condFresh_of_eq (by omega) c1.symm).trans
             ((condFresh_of_eq (g0 := gE) (g1 := { gE with re := gE.re + 1 }) (Nat.le_succ _) rfl).trans
               (Wk.cnd.1.trans (condFresh_of_eq EK9.1 cK9)))
           cond := fun k hk => by rw [cK9, cE k (by omega), c1]
           th := by rw [hth, thO, boK, b1]
           hop := ⟨A9, by rw [b1, ← boK]; exact hA9⟩
           laz := by rw [hlz]; rfl
           ent := eN
           regs := fun y hy => by
             rw [hsu] at hy
             rcases regO y hy with h | h | h
             · exact Or.inl h
             · simp only [NMem] at h; exact Or.inr ⟨by omega, by omega⟩
             · exact Or.inr ⟨by omega, h.2⟩
           dist := by rw [hsu]; exact Dist9
           ncond := fun y hy => by
             rw [hsu] at hy
             rcases regO y hy with h | h | h
             · exact nE y h
             · simp only [NMem] at h; subst h; exact nr
             · exact nK y h.1
           fits := fun s f => by
             rw [hW] at f; rw [hsu]
             exact (FitsIff s).mpr ⟨⟨f.1, (looks_uni_empty _ _).mp f.2⟩,
               ⟨trivial, fun a ha => by rw [toList_empty] at ha; cases ha⟩⟩
           clean := cl9
           sem := ?_ }
  intro cf hcf cc ned σ O gul s0 s hned ag
  have hcfK : ∀ k, k < gK.re → HoonMap.get cf k = HoonMap.get gK.cond k := fun k hk => by
    rw [hcf k (by omega), cK9]
  -- the agreement the run asks, from the program's
  have ag6 : ∀ (st : σ) (t : Trace), AgreeGA lib O cc gul st t cf (Need.pair ned (Need.this gE.re)) g0 g1 W (C s0 s) s := by
    intro st t
    have ag' := ag st t
    refine ⟨fun k h0 h1 hnl => ?_, fun k hk h0 => ?_⟩
    · have hnX : k ∉ (entries nex.laz).map Prod.fst := by
        rw [eN]; exact fun hm => hnl (by rw [hEE, List.map_append]; exact List.mem_append_left _ hm)
      have hnL : k ∉ (entries (mk (Sure.bunt : Sure S) F B)).map Prod.fst := fun hm =>
        hnl (by rw [hEE, List.map_append]; exact List.mem_append_right _ hm)
      rw [ag'.1 k h0 (by omega) hnX, EK9.2.2.2 k (by omega), Wk.other k hnL, A1 k]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, he1, Bb, th', hB⟩ := labs e he
      have heW := he
      rw [hEE] at he
      rcases List.mem_append.mp he with heX | heL
      · -- an entry of `X`: the program's fill, at the pair
        have hnL := hXl e heX
        obtain ⟨B', th'', hb9, hF⟩ := ag'.2 e.1 (by rw [eN]; exact List.mem_map_of_mem heX) h0
        have hb1 : HoonMap.get g1.blocks e.1 = some ⟨[], B', Termin.hop th''⟩ := by
          rw [A1 e.1]; rw [EK9.2.2.2 e.1 (by omega), Wk.other e.1 hnL] at hb9; exact hb9
        refine ⟨B', th'', hb1, ?_⟩
        have es : suresAt W e.1 = suresAt nex.laz e.1 := by
          show atL (entries W) e.1 = atL (entries nex.laz) e.1
          rw [hEE, eN, atL_append, atL_none (es := entries (mk (Sure.bunt : Sure S) F B))
            (fun e' he' heq => hnL (by rw [← heq]; exact List.mem_map_of_mem he')), List.append_nil]
        rw [es]
        refine (hF.conv (N1 := Need.pair ned (Need.this gE.re)) (x1 := C s0 s) (fun R hR => hR.1)
          (fun z hz => ?_)).imp (fun A' hA => hA.mono (by omega))
        rcases hz with h | h
        · exact Or.inl h
        · simp only [NMem] at h; exact Or.inr (by omega)
      · -- an entry of the fork: the kern's pieces
        have hnX : e.1 ∉ (entries X).map Prod.fst := fun hm => by
          obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
          exact hXl e' he' (by rw [heq]; exact List.mem_map_of_mem heL)
        obtain ⟨As, hA, pA, qA⟩ := Wk.at_ e.1
        have pA' : (As.map Prod.fst).Perm (suresAt W e.1) := by
          have e2 : suresAt W e.1 = atL (entries (mk (Sure.bunt : Sure S) F B)) e.1 := by
            show atL (entries W) e.1 = _
            rw [hEE, atL_append, atL_none (es := entries X)
              (fun e' he' heq => hnX (by rw [← heq]; exact List.mem_map_of_mem he')), List.nil_append]
          rw [e2]; exact pA
        have hen : ∀ e' ∈ entries W, Distinct e'.2.sure.ned ∧
            ∀ x, NMem e'.2.sure.ned x → x < gE.re ∧ HoonMap.get cf x = Option.none :=
          fun e' he' => ⟨(eregs e' he').1, fun x hx => by
            have hlt := (eregs e' he').2 x hx
            refine ⟨hlt, ?_⟩
            rw [hcfK x (by omega), cE x (by omega), ← c1]; exact econd e' he' x hx⟩
        have hK6 : ∀ x, NMem (Need.pair ned (Need.this gE.re)) x → x = gE.re ∨ gK.re ≤ x ∨
            (x < gE.re ∧ ∀ e ∈ entries W, ¬ NMem e.2.sure.ned x) := fun x hx => by
          rcases hx with hx | hx
          · rcases hned x hx with h | h | h
            · exact Or.inr (Or.inl (by omega))
            · rcases hreg x h.mem with h' | h' | h'
              · exact Or.inr (Or.inr ⟨(hs1 x h').2, fun e he hm => hsa e he x hm h'⟩)
              · exact Or.inl h'
              · exact Or.inr (Or.inl h'.1)
            · exact Or.inr (Or.inr ⟨by omega, fun e he hm => h.2 ⟨e, he, hm⟩⟩)
          · exact Or.inl hx
        have hcr : HoonMap.get cf gE.re = Option.none := by rw [hcf _ (by omega)]; exact nr
        refine ⟨Bb, th', hB, EntA.ofBlock ?_ ((kernFillL pA' qA hLD hen (Nat.lt_succ_self _) (by omega) hcr hcfK
          (Wk.cnd.unproxy_range cbE1 hcfK)
          (fun R (hR : HoldsN (Need.pair ned (Need.this gE.re)) R (C s0 s)) => hR.2) hK6).mono (Nat.le_of_eq r1))⟩
        rw [ag'.1 e.1 (by omega) (by omega) (by rw [eN]; exact hnX), EK9.2.2.2 e.1 (by omega),
          hA Bb _ ((A1 e.1).symm.trans hB)]
        simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, List.map_append]
  refine ⟨hcf1 cf hcf, by rw [r1]; exact ag6, fun x hx => by
    rcases hx with hx | hx
    · rcases hned x hx with h | h | h
      · exact Or.inl (by omega)
      · rcases hreg x h.mem with h' | h' | h'
        · exact Or.inr (Or.inl (h.to (by rw [hW]; exact h')))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h.1)
    · simp only [NMem] at hx; exact Or.inl (by omega), fun st t regs hh hn => ?_⟩
  have agK : Agree cc gK g9 := fun k h0 h1 => by
    have ek : k = gK.bo := by omega
    subst ek
    rw [(ag st t).1 gK.bo (by omega) h1 (by
      rw [eN]; intro hm; obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      have := (labs e (by rw [hEE]; exact List.mem_append_left _ he)).2.1; omega), blk9 cf hcf]
  obtain ⟨R', hR1, hR2, kR, kM, eJ⟩ := copy_okR hcO CPre dK cc agK lib σ O st regs t gul s
    (by rw [hsu] at hh; exact hh)
  have kO : ∀ x, (x < g0.re ∨ g9.re ≤ x) → SkaModel.read x R' = SkaModel.read x regs := fun x hx =>
    kR x (fun hm => by have := hs1 x hm; omega) (fun hm => by simp only [NMem] at hm; omega)
  have kK : ∀ x, (x < g0.re ∨ NMem ned x) → SkaModel.read x R' = SkaModel.read x regs := fun x hx => by
    rcases hx with h | h
    · exact kO x (Or.inl h)
    · rcases hned x h with h' | h' | h'
      · exact kO x (Or.inr h')
      · exact kM x (by rw [← hsu]; exact h'.mem)
      · exact kO x (Or.inl h'.1)
  refine ⟨R', by rw [hW]; exact ⟨hR1.1, (looks_uni_empty _ _).mpr hR1.2⟩, ?_, kK, by rw [hth]; exact eJ⟩
  rw [r1]
  exact ⟨HoldsN.agree ned (fun y hy => kK y (Or.inr hy)) hn, hR2.1⟩

/-! ## A lazy block of the fork -/

/-- **A lazy block of the fork, forward** (`sixBlk_fwd` with `RunOKGD`), at
a goal that is no `%next`: the fill, then the branch at its goal. -/
theorem sixBlk_fwdG {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {goal : CGoal S} {gA gB : Gen Map}
    {x : NextL S} (hg : NotNext goal) (Rx : RunOKGD lib N P f goal gA gB x)
    {cf : Map (Nat × List Nat)} {cc : Straight Map} {ned : Need} {σ : Type} {Inv : σ → Prop} {ν : σ → Needs}
    {O : Oracle σ} {n : Nat} {gul : Noun} (hN : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O)
    (hF : OracleFwd lib Inv ν O n) (hcf : ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k)
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → gB.re ≤ y ∨ y < gA.re) {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, EntA lib O cc gul st' t ned lo [x.laz.sure] o [] (Termin.hop x.th) s0 s)
    (ag : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gA gB x.laz s0 s)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {r : Tone} (hm : minkF lib gul n tm s f = some r) :
    GoalSemCM lib O cc gul Inv ν (fun x => (x < gA.re ∨ NMem ned x) ∧ ¬ GMem goal x) st R2 t tm (jmp0 o) goal r := by
  have gm : ∀ y, ¬ GMem goal y := fun y => by cases goal <;> first | exact fun e => e | exact hg.elim
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := (Rx.regs y hy').resolve_left (gm y); rcases hned y hy with h | h <;> omega
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (entA_runK (hblk st) hR2).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    exact goalSemCM_step (Needs.le_refl _)
      (fun y hy => k3 y (hy.1.elim (fun h => Or.inr (by have := Rx.ext.1; omega)) Or.inl)
        (fun h => hy.1.elim (fun h' => by have := ((Rx.regs y h).resolve_left (gm y)).1; omega)
          (fun hn => dj y hn h)))
      e3 goal r
      (goalSemCM_monoK (fun y hy => KeepN.old hy) goal r
        (Rx.sem cf hcf cc ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag
          (fun y hy => (hned y hy).elim Or.inl (fun h => Or.inr (Or.inr ⟨h, gm y⟩)))
          R3 hh3 hn3))
  · have hb := (Rx.nec s hs fi).1 gul n tm r hm
    have e2 : r = Tone.two tm := by
      rcases hb with e | ⟨p, _, hp⟩
      · exact e
      · cases goal <;> first | exact hp.elim | exact hg.elim
    subst e2
    exact goalSemCM_ret goal _ (fun p e => by cases e)
      ⟨Tone.two t, st, hI, Needs.le_refl _, (entA_runK (hblk st) hR2).2 fi, ToneRel.two htr⟩

/-- **A lazy block of the fork, backward** (`sixBlk_bwd` with `RunOKGD`), at
a goal that is no `%next`. -/
theorem sixBlk_bwdG {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {goal : CGoal S} {gA gB : Gen Map}
    {x : NextL S} (hg : NotNext goal) (Rx : RunOKGD lib N P f goal gA gB x)
    {cf : Map (Nat × List Nat)} {cc : Straight Map} {ned : Need} {σ : Type} {Inv : σ → Prop} {ν : σ → Needs}
    {O : Oracle σ} {gul : Noun} (hN : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O)
    (hB : OracleBwd lib Inv ν O) (hcf : ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k)
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → gB.re ≤ y ∨ y < gA.re) {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, EntA lib O cc gul st' t ned lo [x.laz.sure] o [] (Termin.hop x.th) s0 s)
    (ag : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned gA gB x.laz s0 s)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {res : Tone × σ}
    (hres : goJ lib O cc gul st R2 t (jmp0 o) = some res) :
    ∃ r, Mink lib gul tm s f r ∧
      GoalSemCM lib O cc gul Inv ν (fun x => (x < gA.re ∨ NMem ned x) ∧ ¬ GMem goal x) st R2 t tm (jmp0 o) goal r := by
  have gm : ∀ y, ¬ GMem goal y := fun y => by cases goal <;> first | exact fun e => e | exact hg.elim
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := (Rx.regs y hy').resolve_left (gm y); rcases hned y hy with h | h <;> omega
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (entA_runK (hblk st) hR2).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    obtain ⟨r, hr, G⟩ := Rx.semB cf hcf cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag
      (fun y hy => (hned y hy).elim Or.inl (fun h => Or.inr (Or.inr ⟨h, gm y⟩)))
      R3 hh3 hn3 res (e3.symm.trans hres)
    exact ⟨r, hr, goalSemCM_step (Needs.le_refl _)
      (fun y hy => k3 y (hy.1.elim (fun h => Or.inr (by have := Rx.ext.1; omega)) Or.inl)
        (fun h => hy.1.elim (fun h' => by have := ((Rx.regs y h).resolve_left (gm y)).1; omega)
          (fun hn => dj y hn h)))
      e3 goal r (goalSemCM_monoK (fun y hy => KeepN.old hy) goal r G)⟩
  · obtain ⟨r, hr, hb⟩ := (Rx.nec s hs fi).2 gul tm
    have e2 : r = Tone.two tm := by
      rcases hb with e | ⟨p, _, hp⟩
      · exact e
      · cases goal <;> first | exact hp.elim | exact hg.elim
    subst e2
    exact ⟨_, hr, goalSemCM_ret goal _ (fun p e => by cases e)
      ⟨Tone.two t, st, hI, Needs.le_refl _, (entA_runK (hblk st) hR2).2 fi, ToneRel.two htr⟩⟩

/-! ## `[6 c a b]` under `%done` or `%pick` with any test, on the real result -/

/-- **`[6 c a b]` under `%done` or `%pick z o` (`SixGoal pk`) with any test
of `SixDG` at `%pick` and branches of `SixDG` at `pk`** (both goals take the
same `| _` branch of `runLC`, the branches run under the goal itself), the
relation on the REAL result (`six_doneGBW` without `nexU`):
`+past-fork` may wrap each branch's need in a bond at the fork's own label
(`WrapL`), so the labels repeat; `LabDisj` holds since the wrapper's need is
`bunt` and the parts' labels lie apart, and at the fork's labels the whole's
`AgreeG` fills `[x.sure]` or `[bunt, x.sure]`, which is the branch's fill
(`FillSemL.toOne`).  Branches of `SixDG` may be `%6` again.  When the fork is
past `+lazy-max`, `+lazy-shut` runs `+kern` on it behind the test and `+copy`
adds its register (`shutEnd_of`): this asks the test's sure need clean
(`PickClean`), unless the branches' counts keep the fork small. -/
theorem six_doneGD (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {f fc fa fb : Noun} {c a b : Nomm}
    {pk : Bool} (M : MinkC6 lib P f fc fa fb) (Hc : SixDG (S := S) (Map := Map) lib N env P fc c true)
    (Ha : SixDG (S := S) (Map := Map) lib N env P fa a pk) (Hb : SixDG (S := S) (Map := Map) lib N env P fb b pk)
    (hcs : PickClean (S := S) (Map := Map) env c ∨ ∃ ka kb, DoneCount (S := S) (Map := Map) env a pk ka ∧
      DoneCount (S := S) (Map := Map) env b pk kb ∧ ka + kb + 5 ≤ lazyMax) :
    SixDG (S := S) (Map := Map) lib N env P f (Nomm.n6 c a b) pk := by
  intro sup region g0 g4 nex goal hg b0 d0 hu hcl0 hcb0 h
  have gm : ∀ r, ¬ GMem goal r := hg.noMem
  obtain ⟨x1, x0, xc, g1, g2, g3, l0, l1, h1, h2, hx0a, hx1a, h3, hl01, hrest⟩ := runLC_six_done_apartW env sup hg.toL h
  have Rb := Hb goal hg b0 d0 hu hcl0 hcb0 h1
  have u1 : UpBelow g1 := Rb.grow.up hu
  have d1 : g1.drop = false := Rb.ext.2.2.1.trans d0
  have b01 : g0.bo ≤ g1.bo := Rb.ext.2.1
  have b1 : 1 ≤ g1.bo := Nat.le_trans b0 b01
  have cl1 : Clear g1 := hcl0.growR Rb.grow
  have cb1 : CondBelow g1 := Rb.cfr.below hcb0
  have Ra := Ha goal (hg.mono b01) b1 d1 u1 cl1 cb1 h2
  have lo0 : 1 ≤ x0.th.there := Ra.lo
  have hi0 : x0.th.there < g2.bo := Ra.hi
  have lo1 : 1 ≤ x1.th.there := Rb.lo
  have hi1 : x1.th.there < g1.bo := Rb.hi
  have cl2 : Clear g2 := cl1.growR Ra.grow
  have cb2 : CondBelow g2 := Ra.cfr.below cb1
  have u2 : UpBelow g2 := Ra.grow.up u1
  have d2 : g2.drop = false := Ra.ext.2.2.1.trans d1
  have b12 : g1.bo ≤ g2.bo := Ra.ext.2.1
  have GU : GrowU g2 (sixGenL g2 x0.th x1.th region) := (grow_sixGenL region (jumpsBelow_hop lo0 hi0)
    (jumpsBelow_hop lo1 (by omega))).toU u2
  have uG : UpBelow (sixGenL g2 x0.th x1.th region) := GU.up u2
  have w0 : WrapL g2.bo x0.laz l0 := hl01.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have w1 : WrapL (g2.bo + 1) x1.laz l1 := hl01.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  -- the test
  have dG : (sixGenL g2 x0.th x1.th region).drop = false := by simp [d2]
  have cbG : CondBelow (sixGenL g2 x0.th x1.th region) := fun k hk => by
    simp only [sixGenL_cond, sixGenL_re] at hk ⊢; exact cb2 k hk
  have hgc : SixGoal true (sixGenL g2 x0.th x1.th region).bo (CGoal.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1)) : CGoal S) :=
    ⟨rfl, rfl, rfl, ⟨by simp only [jmp0]; omega, by simp only [jmp0, sixGenL_bo]; omega⟩,
      by simp only [jmp0]; omega, by simp only [jmp0, sixGenL_bo]; omega⟩
  have bG : 1 ≤ (sixGenL g2 x0.th x1.th region).bo := by simp only [sixGenL_bo]; omega
  have Rc := Hc _ hgc bG dG uG (cl2.growU GU) cbG h3
  have u3 : UpBelow g3 := Rc.grow.up uG
  have d3 : g3.drop = false := Rc.ext.2.2.1.trans dG
  have bG3 : g2.bo + 2 ≤ g3.bo := by have := Rc.ext.2.1; simpa using this
  have hap : ∀ e ∈ xc.laz.fork, e.1.1 ≠ g2.bo := fun e he => by
    have hm : e.1 ∈ entries xc.laz := by rw [entries_eq]; exact List.mem_append_right _ (fork_mem_entries he)
    have := (Rc.labs _ hm).1; simp only [sixGenL_bo] at this; omega
  -- `+copy` of the test with the fork: the result when the fork is small
  have dE3 : (g3.emitted ⟨[], [], Termin.hop xc.th⟩).drop = false := by simp [Gen.emitted, d3]
  obtain ⟨nexV, g4V, hcpV⟩ : ∃ nexV g4V, copyL xc (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] []) g3 = some (nexV, g4V) := by
    rw [copyL_six_apart xc l0 l1 g2.bo (g2.bo + 1) g3 hap]
    unfold addOps
    rw [if_neg (by simp [dE3]), emitted_get g3 _ d3]
    exact ⟨_, _, rfl⟩
  have hcp' := hcpV
  rw [copyL_six_apart xc l0 l1 g2.bo (g2.bo + 1) g3 hap] at hcp'
  obtain ⟨⟨u, g4'⟩, hadd, e4⟩ := Option.map_eq_some_iff.mp hcp'
  simp only [Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  obtain ⟨A4, r4, bo4, _⟩ := addOps_nil hadd
  simp only [emitted_re, emitted_bo] at r4 bo4
  -- the states
  have E2 : Ext g2 (sixGenL g2 x0.th x1.th region) := ext_sixGenL _ _ _ _
  have E4 : Ext g3 g4' := (ext_emit g3 _).trans (ext_addOps_nil hadd)
  have E24 : Ext g2 g4' := E2.trans (Rc.ext.trans E4)
  have E14 : Ext g1 g4' := Ra.ext.trans E24
  have E04 : Ext g0 g4' := Rb.ext.trans E14
  have re01 := Rb.ext.1
  have re12 := Ra.ext.1
  have re2G : g2.re ≤ g3.re := by have := Rc.ext.1; simpa using this
  have h4k : ∀ k, k ≠ g3.bo → HoonMap.get g4'.blocks k = HoonMap.get g3.blocks k := fun k hk =>
    (A4 k).trans (get_emitted_ne hk)
  have h4o : HoonMap.get g4'.blocks g3.bo = some ⟨[], [], Termin.hop xc.th⟩ :=
    (A4 g3.bo).trans (emitted_get g3 _ d3)
  have hG3 : ∀ k, k < g2.bo + 2 → HoonMap.get g3.blocks k =
      HoonMap.get (sixGenL g2 x0.th x1.th region).blocks k := fun k hk => Rc.ext.2.2.2 k (by simpa using hk)
  have h4y : HoonMap.get g4'.blocks g2.bo = some ⟨[], [], Termin.hop x0.th⟩ := by
    rw [h4k _ (by omega), hG3 _ (by omega)]; exact sixGenL_get_y _ _ _ d2
  have h4n : HoonMap.get g4'.blocks (g2.bo + 1) = some ⟨[], [], Termin.hop x1.th⟩ := by
    rw [h4k _ (by omega), hG3 _ (by omega)]; exact sixGenL_get_n _ _ _ d2
  have h42 : ∀ k, k < g2.bo → HoonMap.get g4'.blocks k = HoonMap.get g2.blocks k := E24.2.2.2
  have h41 : ∀ k, k < g1.bo → HoonMap.get g4'.blocks k = HoonMap.get g1.blocks k := E14.2.2.2
  -- the registers of the parts
  have raR : ∀ r, NMem x0.laz.sure.ned r → g1.re ≤ r ∧ r < g2.re := fun r hr => (Ra.regs r hr).resolve_left (gm r)
  have rbR : ∀ r, NMem x1.laz.sure.ned r → g0.re ≤ r ∧ r < g1.re := fun r hr => (Rb.regs r hr).resolve_left (gm r)
  -- the labels
  have lc : ∀ e ∈ entries xc.laz, g2.bo + 2 ≤ e.1 ∧ e.1 < g3.bo := fun e he => by
    have := Rc.labs e he; simp only [sixGenL_bo] at this; exact ⟨this.1, this.2.1⟩
  have la : ∀ e ∈ entries x0.laz, g1.bo ≤ e.1 ∧ e.1 < g2.bo := fun e he =>
    ⟨(Ra.labs e he).1, (Ra.labs e he).2.1⟩
  have lb : ∀ e ∈ entries x1.laz, g0.bo ≤ e.1 ∧ e.1 < g1.bo := fun e he =>
    ⟨(Rb.labs e he).1, (Rb.labs e he).2.1⟩
  have c0 := w0.cases
  have c1 := w1.cases
  have hd0 : ∀ e ∈ (g2.bo, l0) :: entries l0, e.1 = g2.bo ∨ (g1.bo ≤ e.1 ∧ e.1 < g2.bo) := fun e he => by
    rcases c0 e he with ⟨h, _⟩ | rfl | h
    · exact Or.inl h
    · exact Or.inl rfl
    · exact Or.inr (la e h)
  have hd1 : ∀ e ∈ (g2.bo + 1, l1) :: entries l1, e.1 = g2.bo + 1 ∨ (g0.bo ≤ e.1 ∧ e.1 < g1.bo) := fun e he => by
    rcases c1 e he with ⟨h, _⟩ | rfl | h
    · exact Or.inl h
    · exact Or.inl rfl
    · exact Or.inr (lb e h)
  have en := entries_copy_six xc.laz (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
    g2.bo (g2.bo + 1) l0 l1
  have memK : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond),
      e ∈ entries xc.laz ∨ e ∈ (g2.bo, l0) :: entries l0 ∨ e ∈ (g2.bo + 1, l1) :: entries l1 := by
    intro e he
    rw [en] at he
    rcases List.mem_append.mp he with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have inC : ∀ e ∈ entries xc.laz, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_left _ he
  have in0 : ∀ e ∈ (g2.bo, l0) :: entries l0, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_right _ (List.mem_append_left _ he)
  have in1 : ∀ e ∈ (g2.bo + 1, l1) :: entries l1, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) := fun e he => by
    rw [en]; exact List.mem_append_right _ (List.mem_append_right _ he)
  have labW : ∀ e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond), g0.bo ≤ e.1 ∧ e.1 < g3.bo := fun e he => by
    rcases memK e he with h | h | h
    · have := lc e h; omega
    · rcases hd0 e h with h' | h' <;> omega
    · rcases hd1 e h with h' | h' <;> omega
  have hsW : ∀ o, suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) o =
      atL (entries xc.laz) o ++ (atL ((g2.bo, l0) :: entries l0) o ++ atL ((g2.bo + 1, l1) :: entries l1) o) :=
    fun o => by
      show atL _ o = _
      rw [en, atL_append, atL_append]
  have sC : ∀ o, g2.bo + 2 ≤ o → o < g3.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) o = suresAt xc.laz o := fun o h0 h1 => by
    rw [hsW, atL_none (es := (g2.bo, l0) :: entries l0) (fun e he => by rcases hd0 e he with h | h <;> omega),
      atL_none (es := (g2.bo + 1, l1) :: entries l1) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil]; rfl
  have sA : ∀ o, g1.bo ≤ o → o < g2.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) o = suresAt x0.laz o := fun o h0 h1 => by
    rw [hsW, atL_none (es := entries xc.laz) (fun e he => by have := lc e he; omega), w0.atL_ne (by omega),
      atL_none (es := (g2.bo + 1, l1) :: entries l1) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil, List.nil_append]; rfl
  have sB : ∀ o, g0.bo ≤ o → o < g1.bo → suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) o = suresAt x1.laz o := fun o h0 h1 => by
    rw [hsW, atL_none (es := entries xc.laz) (fun e he => by have := lc e he; omega),
      atL_none (es := (g2.bo, l0) :: entries l0) (fun e he => by rcases hd0 e he with h | h <;> omega), w1.atL_ne (by omega)]
    simp only [List.nil_append]; rfl
  have sY : suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) g2.bo = [x0.laz.sure] ∨
      suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) g2.bo = [Sure.bunt, x0.laz.sure] := by
    rw [hsW, atL_none (es := entries xc.laz) (fun e he => by have := lc e he; omega),
      atL_none (es := (g2.bo + 1, l1) :: entries l1) (fun e he => by rcases hd1 e he with h | h <;> omega)]
    simp only [List.append_nil, List.nil_append]
    exact w0.atL_self (fun e he => by have := la e he; omega)
  have sN : suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) (g2.bo + 1) = [x1.laz.sure] ∨
      suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
      (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) (g2.bo + 1) = [Sure.bunt, x1.laz.sure] := by
    rw [hsW, atL_none (es := entries xc.laz) (fun e he => by have := lc e he; omega),
      atL_none (es := (g2.bo, l0) :: entries l0) (fun e he => by rcases hd0 e he with h | h <;> omega)]
    simp only [List.nil_append]
    exact w1.atL_self (fun e he => by have := lb e he; omega)
  have hc43 : g4'.cond = g3.cond := by rw [(KC.addOps' _ _).keep _ _ _ hadd, emitted_cond]
  have cf34 : CondFresh g3 g4' := condFresh_of_eq E4.1 hc43
  have cfG : CondFresh g2 (sixGenL g2 x0.th x1.th region) :=
    condFresh_of_eq (by simp only [sixGenL_re]; omega) (by rw [sixGenL_cond])
  have cf24 : CondFresh g2 g4' := cfG.trans (Rc.cfr.trans cf34)
  have cf14 : CondFresh g1 g4' := Ra.cfr.trans cf24
  have hxca : xc.th.args = [] := by
    rcases Rc.ent with ⟨_, _, _, e⟩ | e
    · exact e
    · simp only [GoalJ] at e; rcases e with e | e <;> rw [e] <;> rfl
  -- what the program gives the parts
  have core : ∀ (cf : Map (Nat × List Nat)) (cc : Straight Map) (ned : Need) (σ : Type) (O : Oracle σ)
      (gul : Noun) (t : Trace) (s0 s : Noun) (st : σ),
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned g0 g4'
        (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
          (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) s0 s) →
      HoonMap.get cc.blocks g3.bo = some ⟨[], [], Termin.hop xc.th⟩ ∧
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned (sixGenL g2 x0.th x1.th region) g3 xc.laz s0 s) ∧
      (∀ st' : σ, EntA lib O cc gul st' t ned g4'.re [x0.laz.sure] g2.bo [] (Termin.hop x0.th) s0 s) ∧
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned g1 g2 x0.laz s0 s) ∧
      (∀ st' : σ, EntA lib O cc gul st' t ned g4'.re [x1.laz.sure] (g2.bo + 1) [] (Termin.hop x1.th) s0 s) ∧
      (∀ st' : σ, AgreeGA lib O cc gul st' t cf ned g0 g1 x1.laz s0 s) := by
    intro cf cc ned σ O gul t s0 s st ag
    have fork : ∀ (o : Nat) (x : NextL S) (st' : σ),
        o ∈ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
          (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond)).map Prod.fst → g0.bo ≤ o →
        HoonMap.get g4'.blocks o = some ⟨[], [], Termin.hop x.th⟩ → x.th.args = [] →
        (suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
          (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) o = [x.laz.sure] ∨
         suresAt (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
          (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) o = [Sure.bunt, x.laz.sure]) →
        EntA lib O cc gul st' t ned g4'.re [x.laz.sure] o [] (Termin.hop x.th) s0 s := by
      intro o x st' hm hlo hb hxa hsu
      obtain ⟨B, th, hg, hE⟩ := (ag st').2 o hm hlo
      rw [hb] at hg
      simp only [Option.some.injEq, Blob.mk.injEq, Termin.hop.injEq, true_and] at hg
      obtain ⟨rfl, rfl⟩ := hg
      simp only [List.map_nil, renJmp_nil _ hxa] at hE
      refine hE.imp (fun A' hA => (hA.toOne ?_ ?_).toL)
      · rcases hsu with e | e <;> rw [e] <;> simp
      · rcases hsu with e | e <;> rw [e] <;> simp
    refine ⟨?_, fun st' => ?_, fun st' => fork g2.bo x0 st' (List.mem_map_of_mem (in0 _ List.mem_cons_self))
        (by omega) h4y hx0a sY,
      fun st' => ?_,
      fun st' => fork (g2.bo + 1) x1 st' (List.mem_map_of_mem (in1 _ List.mem_cons_self)) (by omega) h4n hx1a sN,
      fun st' => ?_⟩
    · have hn : g3.bo ∉ (entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S)
          (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond)).map Prod.fst := fun hm => by
        obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
        have := (labW e he).2; omega
      rw [(ag st).1 g3.bo (by omega) (by omega) hn, h4o]
      simp only [Option.map_some, unproxyBlob, renBlob, List.map_nil, renFin, renJmp_nil _ hxca]
    · exact AgreeGA.part (ag st') (by simp only [sixGenL_bo]; omega) (by omega) (by omega)
        (fun o h0 h1 => h4k o (by omega)) (fun e he => (lc e he).2) (fun e he => inC e he)
        (fun o h0 h1 => sC o (by simpa using h0) h1)
    · exact AgreeGA.part (ag st') (by omega) (by omega) (by omega)
        (fun o h0 h1 => h42 o h1) (fun e he => (la e he).2) (fun e he => in0 e (w0.mem_of he)) sA
    · exact AgreeGA.part (ag st') (by omega) (by omega) (by omega)
        (fun o h0 h1 => h41 o h1) (fun e he => (lb e he).2) (fun e he => in1 e (w1.mem_of he)) sB
  have RS : RunOKGD lib N P f goal g0 g4'
      ⟨mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond, jmp0 g3.bo⟩ := by
    refine ⟨E04, ?_, Rb.cfr.trans cf14, by simp only [jmp0]; omega, by simp only [jmp0]; omega,
      Or.inl ⟨⟨[], [], Termin.hop xc.th⟩, h4o, rfl, rfl⟩, fun r hr => ?_, Rc.dist, ?_, ?_, ?_, fun s hs hfs => ?_,
      fun r hr => by rw [hc43]; exact Rc.ncond r hr, ?_, ?_, ?_⟩
    · -- grow
      have GE := growU_emit (b := ⟨[], [], Termin.hop xc.th⟩) (jumpsBelow_hop Rc.lo Rc.hi) u3
      exact Rb.grow.trans (Ra.grow.trans (GU.toR.trans
        (Rc.grow.trans (GE.trans (growU_addOps hadd (GE.up u3))).toR)))
    · -- regs
      have := (Rc.regs r hr).resolve_left (fun e => e); simp only [sixGenL_re] at this
      exact Or.inr ⟨by omega, by omega⟩
    · -- eregs
      intro e he
      rcases memK e he with h | h | h
      · refine ⟨(Rc.eregs e h).1, fun r hr => ?_⟩
        have := (Rc.eregs e h).2 r hr
        have h1' := this.1.resolve_left (fun e => e); simp only [sixGenL_re] at h1'
        exact ⟨Or.inr (by omega), by omega⟩
      · rcases c0 e h with ⟨_, hb⟩ | rfl | h
        · rw [hb]; exact ⟨trivial, fun r hr => by simp [Sure.bunt, NMem] at hr⟩
        · exact ⟨Ra.dist, fun r hr => ⟨Or.inr (by have := raR r hr; omega), by have := raR r hr; omega⟩⟩
        · refine ⟨(Ra.eregs e h).1, fun r hr => ?_⟩
          have := (Ra.eregs e h).2 r hr
          have h1' := this.1.resolve_left (gm r)
          exact ⟨Or.inr (by omega), by omega⟩
      · rcases c1 e h with ⟨_, hb⟩ | rfl | h
        · rw [hb]; exact ⟨trivial, fun r hr => by simp [Sure.bunt, NMem] at hr⟩
        · exact ⟨Rb.dist, fun r hr => ⟨Or.inr (by have := rbR r hr; omega), by have := rbR r hr; omega⟩⟩
        · refine ⟨(Rb.eregs e h).1, fun r hr => ?_⟩
          have := (Rb.eregs e h).2 r hr
          have h1' := this.1.resolve_left (gm r)
          exact ⟨Or.inr (by omega), by omega⟩
    · -- labs
      intro e he
      rcases memK e he with h | h | h
      · obtain ⟨_, _, B, th, hth⟩ := Rc.labs e h
        have := lc e h
        exact ⟨by omega, by omega, B, th, (h4k _ (by omega)).trans hth⟩
      · rcases c0 e h with ⟨hy, _⟩ | rfl | h
        · rw [hy]; exact ⟨by omega, by omega, [], x0.th, h4y⟩
        · exact ⟨by dsimp only; omega, by dsimp only; omega, [], x0.th, h4y⟩
        · obtain ⟨_, _, B, th, hth⟩ := Ra.labs e h
          have := la e h
          exact ⟨by omega, by omega, B, th, (h42 _ this.2).trans hth⟩
      · rcases c1 e h with ⟨hy, _⟩ | rfl | h
        · rw [hy]; exact ⟨by omega, by omega, [], x1.th, h4n⟩
        · exact ⟨by dsimp only; omega, by dsimp only; omega, [], x1.th, h4n⟩
        · obtain ⟨l1', _, B, th, hth⟩ := Rb.labs e h
          have := lb e h
          exact ⟨l1', by omega, B, th, (h41 _ this.2).trans hth⟩
    · -- labDisj
      unfold LabDisj
      rw [en]
      refine pairwise_apart Rc.labDisj
        (pairwise_apart (w0.pairwise Ra.labDisj (fun e he => by have := la e he; omega))
          (w1.pairwise Rb.labDisj (fun e he => by have := lb e he; omega))
          (fun e he e' he' => by rcases hd0 e he with h | h <;> rcases hd1 e' he' with h' | h' <;> omega))
        (fun e he e' he' => by
          have := lc e he
          rcases List.mem_append.mp he' with h | h
          · rcases hd0 e' h with h' | h' <;> omega
          · rcases hd1 e' h with h' | h' <;> omega)
    · -- nec
      have fo' : ¬ FitsS xc.laz.sure s := fun f => hfs ⟨f.1, (looks_uni_empty _ _).mpr f.2⟩
      obtain ⟨N1, N2⟩ := Rc.nec s hs fo'
      refine ⟨fun gul n tm r hm => ?_, fun gul tm => ?_⟩
      · obtain ⟨n', hn', rb, hb, hcase⟩ := M.fwd hs hm
        have e2 : rb = Tone.two tm := by
          rcases N1 gul n' tm rb hb with e | ⟨p, _, hp⟩
          · exact e
          · exact hp.elim
        subst e2
        rcases hcase with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨p, e, _⟩
        · exact Or.inl e
        · cases e
        · cases e
        · cases e
      · obtain ⟨rb, hb, hbad⟩ := N2 gul tm
        have e2 : rb = Tone.two tm := by
          rcases hbad with e | ⟨p, _, hp⟩
          · exact e
          · exact hp.elim
        subst e2
        exact ⟨_, (M.bwd hs hb).1 (fun _ e => by cases e), Or.inl rfl⟩
    · -- econd
      intro e he r hr
      rcases memK e he with h | h | h
      · rw [hc43]; exact Rc.econd e h r hr
      · rcases c0 e h with ⟨_, hb⟩ | rfl | h
        · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
        · rw [cf24.get_lt (raR r hr).2]; exact Ra.ncond r hr
        · rw [cf24.get_lt ((Ra.eregs e h).2 r hr).2]; exact Ra.econd e h r hr
      · rcases c1 e h with ⟨_, hb⟩ | rfl | h
        · rw [hb] at hr; simp [Sure.bunt, NMem] at hr
        · rw [cf14.get_lt (rbR r hr).2]; exact Rb.ncond r hr
        · rw [cf14.get_lt ((Rb.eregs e h).2 r hr).2]; exact Rb.econd e h r hr
    · -- forward
      intro cf hcf cc ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
      have hned2 : ∀ x, NMem ned x → g4'.re ≤ x ∨ x < g0.re ∨
          ((sixGenL g2 x0.th x1.th region).re ≤ x ∧ SuOf xc.laz x) := fun x hx => by
        rcases hned x hx with h | h | h
        · exact Or.inl h
        · have hm : NMem xc.laz.sure.ned x := h.mem
          exact Or.inr (Or.inr ⟨((Rc.regs x hm).resolve_left (fun e => e)).1, h.to hm⟩)
        · exact Or.inr (Or.inl h.1)
      have hnedC : NedOK (sixGenL g2 x0.th x1.th region).re g3.re (SuOf xc.laz)
          (GMem (CGoal.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1)) : CGoal S)) ned := fun x hx => by
        rcases hned2 x hx with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨by simp only [sixGenL_re]; omega, fun e => e⟩)
        · exact Or.inr (Or.inl h.2)
      have hnedA : ∀ y, NMem ned y → g2.re ≤ y ∨ y < g1.re := fun y hy => by
        rcases hned2 y hy with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl (by have := h.1; simp only [sixGenL_re] at this; omega)
      have hnedB : ∀ y, NMem ned y → g1.re ≤ y ∨ y < g0.re := fun y hy => by
        rcases hned2 y hy with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
        · exact Or.inl (by have := h.1; simp only [sixGenL_re] at this; omega)
      obtain ⟨hc3, -, yesB, -, nuhB, -⟩ := core cf cc ned σ O gul t s0 s st (fun st' => ag st' t)
      have agC : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned (sixGenL g2 x0.th x1.th region) g3 xc.laz
          s0 s := fun st' t' => (core cf cc ned σ O gul t' s0 s st (fun st'' => ag st'' t')).2.1 st'
      have agA : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned g1 g2 x0.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st (fun st'' => ag st'' t')).2.2.2.1 st'
      have agB : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned g0 g1 x1.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st (fun st'' => ag st'' t')).2.2.2.2.2 st'
      have hcf3 : ∀ k, k < g3.re → HoonMap.get cf k = HoonMap.get g3.cond k := fun k hk =>
        (hcf k (by omega)).trans (by rw [hc43])
      have hcf2 : ∀ k, k < g2.re → HoonMap.get cf k = HoonMap.get g2.cond k := fun k hk =>
        (hcf k (by omega)).trans (cf24.get_lt hk)
      have hcf1 : ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k := fun k hk =>
        (hcf k (by omega)).trans (cf14.get_lt hk)
      obtain ⟨n', hn', rb, hb, hcase⟩ := M.fwd hs hm
      have Gc := Rc.sem cf hcf3 cc ned σ Inv ν O n' gul hN hS (oracleFwd_le hF (hn')) st t tm s0 s rb
        hI htr hs hb agC hnedC regs
        ⟨hh.1, (looks_uni_empty _ _).mp hh.2⟩ hn
      have e0 : goJ lib O cc gul st regs t (jmp0 g3.bo) = goJ lib O cc gul st regs t xc.th := by
        rw [goJ_jmp0 _ _ _ _ hc3, execBlob_hop]
      have kW : ∀ x, ((x < g0.re ∨ NMem ned x) ∧ ¬ GMem goal x) →
          KeepN (sixGenL g2 x0.th x1.th region).re (SuOf xc.laz)
            (GMem (CGoal.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1)) : CGoal S)) ned x :=
        fun x hx => KeepN.old ⟨hx.1.imp (fun h => by simp only [sixGenL_re]; omega) id, fun e => e⟩
      rcases hcase with ⟨hnz, hrr⟩ | ⟨rfl, ha⟩ | ⟨rfl, hb'⟩ | ⟨p, rfl, h0, h1, rfl⟩
      · rw [hrr]
        cases rb with
          | zero q => exact absurd rfl (hnz q)
          | one q => exact goalSemCM_ret goal _ (fun p e => by cases e) (returnsC_step (Needs.le_refl _) e0 Gc)
          | two q => exact goalSemCM_ret goal _ (fun p e => by cases e) (returnsC_step (Needs.le_refl _) e0 Gc)
      · obtain ⟨G0, -, -⟩ := Gc
        obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G0 rfl
        exact goalSemCM_step hν (fun x hx => k2 x (kW x (hx.noGoal (gm x)))) (e0.trans e2) goal r
          (goalSemCM_monoK (fun x hx => ⟨(hx.noGoal (gm x)).1.imp (fun h => by omega) id, gm x⟩) goal r
            (sixBlk_fwdG hg.notNext Ra hN hS (oracleFwd_le hF (hn')) hcf2
              (by omega) hnedA hs yesB agA hI' (frames_mono hν htr)
              (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn) ha))
      · obtain ⟨-, G1, -⟩ := Gc
        obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G1 rfl
        exact goalSemCM_step hν (fun x hx => k2 x (kW x (hx.noGoal (gm x)))) (e0.trans e2) goal r
          (goalSemCM_monoK (fun x hx => hx.noGoal (gm x)) goal r <| sixBlk_fwdG hg.notNext Rb hN hS (oracleFwd_le hF (hn')) hcf1
            (by omega) hnedB hs nuhB agB hI' (frames_mono hν htr)
            (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn) hb')
      · obtain ⟨-, -, G2⟩ := Gc
        exact goalSemCM_ret goal _ (fun p e => by cases e) (returnsC_step (Needs.le_refl _) e0 (G2 h0 h1))
    · -- backward
      intro cf hcf cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
      have hned2 : ∀ x, NMem ned x → g4'.re ≤ x ∨ x < g0.re ∨
          ((sixGenL g2 x0.th x1.th region).re ≤ x ∧ SuOf xc.laz x) := fun x hx => by
        rcases hned x hx with h | h | h
        · exact Or.inl h
        · have hm : NMem xc.laz.sure.ned x := h.mem
          exact Or.inr (Or.inr ⟨((Rc.regs x hm).resolve_left (fun e => e)).1, h.to hm⟩)
        · exact Or.inr (Or.inl h.1)
      have hnedC : NedOK (sixGenL g2 x0.th x1.th region).re g3.re (SuOf xc.laz)
          (GMem (CGoal.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1)) : CGoal S)) ned := fun x hx => by
        rcases hned2 x hx with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨by simp only [sixGenL_re]; omega, fun e => e⟩)
        · exact Or.inr (Or.inl h.2)
      have hnedA : ∀ y, NMem ned y → g2.re ≤ y ∨ y < g1.re := fun y hy => by
        rcases hned2 y hy with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl (by have := h.1; simp only [sixGenL_re] at this; omega)
      have hnedB : ∀ y, NMem ned y → g1.re ≤ y ∨ y < g0.re := fun y hy => by
        rcases hned2 y hy with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
        · exact Or.inl (by have := h.1; simp only [sixGenL_re] at this; omega)
      obtain ⟨hc3, -, yesB, -, nuhB, -⟩ := core cf cc ned σ O gul t s0 s st (fun st' => ag st' t)
      have agC : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned (sixGenL g2 x0.th x1.th region) g3 xc.laz
          s0 s := fun st' t' => (core cf cc ned σ O gul t' s0 s st (fun st'' => ag st'' t')).2.1 st'
      have agA : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned g1 g2 x0.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st (fun st'' => ag st'' t')).2.2.2.1 st'
      have agB : ∀ (st' : σ) (t' : Trace), AgreeGA lib O cc gul st' t' cf ned g0 g1 x1.laz s0 s := fun st' t' =>
        (core cf cc ned σ O gul t' s0 s st (fun st'' => ag st'' t')).2.2.2.2.2 st'
      have hcf3 : ∀ k, k < g3.re → HoonMap.get cf k = HoonMap.get g3.cond k := fun k hk =>
        (hcf k (by omega)).trans (by rw [hc43])
      have hcf2 : ∀ k, k < g2.re → HoonMap.get cf k = HoonMap.get g2.cond k := fun k hk =>
        (hcf k (by omega)).trans (cf24.get_lt hk)
      have hcf1 : ∀ k, k < g1.re → HoonMap.get cf k = HoonMap.get g1.cond k := fun k hk =>
        (hcf k (by omega)).trans (cf14.get_lt hk)
      have e0 : goJ lib O cc gul st regs t (jmp0 g3.bo) = goJ lib O cc gul st regs t xc.th := by
        rw [goJ_jmp0 _ _ _ _ hc3, execBlob_hop]
      obtain ⟨rb, hmb, Gc⟩ := Rc.semB cf hcf3 cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs agC
        hnedC regs
        ⟨hh.1, (looks_uni_empty _ _).mp hh.2⟩ hn res
        (e0.symm.trans hres)
      have MB := M.bwd hs hmb
      have kW : ∀ x, ((x < g0.re ∨ NMem ned x) ∧ ¬ GMem goal x) →
          KeepN (sixGenL g2 x0.th x1.th region).re (SuOf xc.laz)
            (GMem (CGoal.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1)) : CGoal S)) ned x :=
        fun x hx => KeepN.old ⟨hx.1.imp (fun h => by simp only [sixGenL_re]; omega) id, fun e => e⟩
      cases rb with
      | zero p =>
        by_cases h0 : p = A 0
        · subst h0
          obtain ⟨G0, -, -⟩ := Gc
          obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G0 rfl
          obtain ⟨r, hr, G⟩ := sixBlk_bwdG hg.notNext Ra hN hS hB hcf2 (by omega) hnedA hs yesB agA hI'
            (frames_mono hν htr) (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn)
            ((e0.trans e2).symm.trans hres)
          exact ⟨r, MB.2.1 r rfl hr, goalSemCM_step hν (fun x hx => k2 x (kW x (hx.noGoal (gm x)))) (e0.trans e2) goal r
            (goalSemCM_monoK (fun x hx => ⟨(hx.noGoal (gm x)).1.imp (fun h => by omega) id, gm x⟩) goal r G)⟩
        · by_cases h1 : p = A 1
          · subst h1
            obtain ⟨-, G1, -⟩ := Gc
            obtain ⟨st', regs', hI', hν, -, k2, e2⟩ := G1 rfl
            obtain ⟨r, hr, G⟩ := sixBlk_bwdG hg.notNext Rb hN hS hB hcf1 (by omega) hnedB hs nuhB agB hI'
              (frames_mono hν htr) (HoldsN.agree ned (fun x hx => k2 x (KeepN.old ⟨Or.inr hx, fun e => e⟩)) hn)
              ((e0.trans e2).symm.trans hres)
            exact ⟨r, MB.2.2.1 r rfl hr, goalSemCM_step hν (fun x hx => k2 x (kW x (hx.noGoal (gm x)))) (e0.trans e2) goal r
              (goalSemCM_monoK (fun x hx => hx.noGoal (gm x)) goal r G)⟩
          · obtain ⟨-, -, G2⟩ := Gc
            exact ⟨_, MB.2.2.2 p rfl h0 h1,
              goalSemCM_ret goal _ (fun p e => by cases e) (returnsC_step (Needs.le_refl _) e0 (G2 h0 h1))⟩
      | one q => exact ⟨_, MB.1 (fun _ e => by cases e),
          goalSemCM_ret goal _ (fun p e => by cases e) (returnsC_step (Needs.le_refl _) e0 Gc)⟩
      | two q => exact ⟨_, MB.1 (fun _ e => by cases e),
          goalSemCM_ret goal _ (fun p e => by cases e) (returnsC_step (Needs.le_refl _) e0 Gc)⟩
  -- the end: the fork small (`+copy` of the test with it) or past `+lazy-max`
  cases hbg : lazyBig (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])
  · have e := (sixTail_small hrest hbg).symm.trans hcpV
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact RS
  · -- `+lazy-shut` runs `+kern` on the fork behind the test, `+copy` adds its register
    have hcl2 : Clean xc.laz.sure.ned ∧
        ∀ e ∈ entries xc.laz, ∀ r, NMem e.2.sure.ned r → ¬ NMem xc.laz.sure.ned r := by
      rcases hcs with hcs | ⟨ka, kb, ca, cb, hk⟩
      · exact hcs _ hgc bG dG uG (cl2.growU GU) cbG h3
      · exfalso
        have sa := ca goal (hg.mono b01) b1 d1 u1 cl1 cb1 h2
        have sb := cb goal hg b0 d0 hu hcl0 hcb0 h1
        have e0l : (entries l0).length ≤ ka + 1 := by
          rcases hl01 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · omega
          · rw [entries_wrap]; simp only [List.length_cons]; omega
        have e1l : (entries l1).length ≤ kb + 1 := by
          rcases hl01 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · omega
          · rw [entries_wrap]; simp only [List.length_cons]; omega
        have hsm := lazyBig_entries (l := (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [] : Lazy S))
          (by rw [entries_six]; simp only [List.length_append, List.length_cons]; omega)
        rw [hbg] at hsm; cases hsm
    have hcl := hcl2.1
    rw [hbg] at hrest
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    have h12 := bind_eq_of (emit_apply ⟨[], [], Termin.hop xc.th⟩ g3) hrest
    obtain ⟨lz', gL, hL', h13⟩ := bind_some h12
    unfold lazyShut at hL'
    rw [softLess_noSoft, hbg] at hL'
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL'
    obtain ⟨rk, gK, hK, hP⟩ := bind_some hL'
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have hEE : entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) = entries xc.laz ++ entries (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] []) := by rw [en, entries_six]
    have inL : ∀ e ∈ entries (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] []), e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) := fun e he => by
      rw [hEE]; exact List.mem_append_right _ he
    have hXl : ∀ e ∈ entries xc.laz, e.1 ∉ (entries (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])).map Prod.fst := fun e he hm => by
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      have := lc e he
      rw [entries_six] at he'
      rcases List.mem_append.mp he' with h' | h'
      · rcases hd0 e' h' with h'' | h'' <;> omega
      · rcases hd1 e' h' with h'' | h'' <;> omega
    have hs1 : ∀ x, NMem xc.laz.sure.ned x → g0.re ≤ x ∧ x < (g3.emitted ⟨[], [], Termin.hop xc.th⟩).re :=
      fun x hx => by
        have := (Rc.regs x hx).resolve_left (fun e => e); simp only [sixGenL_re] at this
        rw [emitted_re]; exact ⟨by omega, this.2⟩
    have cb3 : CondBelow g3 := Rc.cfr.below cbG
    have GE := growU_emit (b := ⟨[], [], Termin.hop xc.th⟩) (jumpsBelow_hop Rc.lo Rc.hi) u3
    have E := shutEnd_of lib (X := xc.laz) (W := mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) rfl hEE hXl RS.labs
      (fun e he => ⟨(RS.eregs e he).1, fun x hx => by
        have := ((RS.eregs e he).2 x hx).2; rw [emitted_re]; omega⟩)
      RS.econd RS.labDisj Rc.dist hcl
      (fun e he x hx hx' => by
        have hlo := ((Rc.regs x hx').resolve_left (fun e => e)).1
        simp only [sixGenL_re] at hlo
        rcases memK e he with h | h | h
        · exact hcl2.2 e h x hx hx'
        · rcases c0 e h with ⟨_, hb⟩ | rfl | h
          · rw [hb] at hx; simp [Sure.bunt, NMem] at hx
          · have := raR x hx; omega
          · have := ((Ra.eregs e h).2 x hx).2; omega
        · rcases c1 e h with ⟨_, hb⟩ | rfl | h
          · rw [hb] at hx; simp [Sure.bunt, NMem] at hx
          · have := rbR x hx; omega
          · have := ((Rb.eregs e h).2 x hx).2; omega)
      RS.ncond hs1 (by rw [emitted_re]; omega) E04.2.1
      ⟨by omega, by omega⟩ hadd dE3
      (fun k hk => by rw [emitted_cond] at hk; rw [emitted_re]; exact cb3 k hk) (GE.up u3) hK h13
    have Wl : ∀ e ∈ entries nex.laz, e ∈ entries (mk (⟨xc.laz.sure.ned, HoonSet.uni xc.laz.sure.lok HoonSet.empty⟩ : Sure S) (xc.laz.fork ++ [((g2.bo, l0), (g2.bo + 1, l1))]) xc.laz.bond) := fun e he => by
      rw [E.ent] at he; exact inC e he
    have nL : ∀ e ∈ entries nex.laz, e.1 ∉ (entries (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])).map Prod.fst := fun e he => by
      rw [E.ent] at he; exact hXl e he
    have nB : ∀ k, k < g0.bo → k ∉ (entries (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])).map Prod.fst := fun k hk hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have := (RS.labs e (inL e he)).1; omega
    refine ⟨⟨by have := E04.1; have := E.re; omega, by have := E04.2.1; rw [E.bo]; omega,
        by rw [E.drop]; exact E04.2.2.1, fun k hk => by
          rw [E.blk k (by have := E04.2.1; omega) (nB k hk)]; exact E04.2.2.2 k hk⟩,
      RS.grow.trans E.grow.toR, RS.cfr.trans E.cfr, by rw [E.th]; simp only [jmp0]; omega,
      by rw [E.th, E.bo]; simp only [jmp0]; omega, ?_, fun r hr => ?_, E.dist, fun e he => ?_, fun e he => ?_,
      ?_, fun s hs hf => RS.nec s hs (fun f => hf (E.fits s f)), E.ncond, fun e he r hr => ?_, ?_, ?_⟩
    · -- ent
      obtain ⟨A, hA⟩ := E.hop
      exact Or.inl ⟨⟨[], A, Termin.hop (jmp0 g3.bo)⟩, by rw [E.th]; exact hA, rfl, by rw [E.th]; rfl⟩
    · -- regs
      rcases E.regs r hr with h | h
      · exact Or.inr ⟨(hs1 r h).1, by have := (hs1 r h).2; rw [emitted_re] at this; have := E.re; omega⟩
      · exact Or.inr ⟨by have := E04.1; omega, h.2⟩
    · -- eregs
      obtain ⟨d, hr⟩ := RS.eregs e (Wl e he)
      exact ⟨d, fun r h => ⟨(hr r h).1, by have := (hr r h).2; have := E.re; omega⟩⟩
    · -- labs
      obtain ⟨l0', l1', B, th, hB⟩ := RS.labs e (Wl e he)
      exact ⟨l0', by rw [E.bo]; omega, B, th, by rw [E.blk e.1 l1' (nL e he)]; exact hB⟩
    · -- labDisj
      unfold LabDisj; rw [E.ent]; exact Rc.labDisj
    · -- econd
      rw [E.cond r (by have := ((RS.eregs e (Wl e he)).2 r hr).2; omega)]
      exact RS.econd e (Wl e he) r hr
    · -- forward
      intro cf hcf cc ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
      have gm : ∀ y, ¬ GMem goal y := fun y => by
        cases goal <;> first | exact fun e => e | exact hg.notNext.elim
      obtain ⟨hcf1, ag6, hb6, K⟩ := E.sem cf hcf cc ned σ O gul s0 s
        (hned.mono (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => Or.inr (Or.inl h))
          (fun x hx ⟨e, he, hm⟩ => False.elim (by
            have := ((RS.eregs e he).2 x hm).1.resolve_left (gm x); omega))) ag
      obtain ⟨R', hW', hN', kK, eJ⟩ := K st t regs hh hn
      exact goalSemCM_step (Needs.le_refl _) (fun x hx => kK x (hx.noGoal (gm x)).1) eJ _ r
        (goalSemCM_monoK (fun x hx => KeepN.old ⟨(hx.noGoal (gm x)).1.imp id Or.inl, gm x⟩) _ _
          (RS.sem cf hcf1 cc _ σ Inv ν O n gul hN hS hF st t tm (C s0 s) s r hI htr hs hm ag6
            (fun x hx => (hb6 x hx).elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h))
              (fun h => Or.inr (Or.inr ⟨h, gm x⟩)))) R' hW' hN'))
    · -- backward
      intro cf hcf cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
      have gm : ∀ y, ¬ GMem goal y := fun y => by
        cases goal <;> first | exact fun e => e | exact hg.notNext.elim
      obtain ⟨hcf1, ag6, hb6, K⟩ := E.sem cf hcf cc ned σ O gul s0 s
        (hned.mono (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => Or.inr (Or.inl h))
          (fun x hx ⟨e, he, hm⟩ => False.elim (by
            have := ((RS.eregs e he).2 x hm).1.resolve_left (gm x); omega))) ag
      obtain ⟨R', hW', hN', kK, eJ⟩ := K st t regs hh hn
      obtain ⟨rt, hrt, G6⟩ := RS.semB cf hcf1 cc _ σ Inv ν O gul hN hS hB st t tm (C s0 s) s hI htr hs ag6
        (fun x hx => (hb6 x hx).elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h))
              (fun h => Or.inr (Or.inr ⟨h, gm x⟩))))
        R' hW' hN' res (eJ.symm.trans hres)
      exact ⟨rt, hrt, goalSemCM_step (Needs.le_refl _) (fun x hx => kK x (hx.noGoal (gm x)).1) eJ _ rt
        (goalSemCM_monoK (fun x hx => KeepN.old ⟨(hx.noGoal (gm x)).1.imp id Or.inl, gm x⟩) _ _ G6)⟩

/-! ## The example's `q` and the contract -/

/-- **The `q` of the example** `[7 [[0 2] [0 3]] [6 [2 [0 3] [0 2]] [0 2] [0 2]]]`:
a `%6` with a calling test and the branches `[0 2]` meets `SixDG` (its
result's labels repeat). -/
theorem sixDG_callTest (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) :
    SixDG (S := S) (Map := Map) lib N env P (n4 (A 6) (n3 (A 2) (slot 3) (slot 2)) (slot 2) (slot 2))
      (Nomm.n6 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 2) (Nomm.n0 2)) false :=
  have H : SixD (S := S) (Map := Map) lib N env P (slot 2) (Nomm.n0 2) 0 :=
    sixD_of_callTreeA lib env (CallTreeA.n0 2) (NoEntF.pure rfl rfl) P
  six_doneGD lib env (minkC6_six lib P _ _ _) (PickD.toG (sixTest_pickD lib env P sixTest_ind)) (SixD.toG H) (SixD.toG H)
    (Or.inr ⟨0, 0, SixD.count H, SixD.count H, by decide⟩)

/-- **The contract from `SixDG`** (through `finishLUC_contractGD`). -/
theorem finishLUC_contractSixDG (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : SixDG (S := S) (Map := Map) lib N env P f nm false) {c : Straight Map}
    (hc : finishLUC (S := S) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  finishLUC_contractGD lib N (fun hr => H CGoal.done rfl (by simp [gen0]) rfl upBelow_gen0 clear_gen0 condBelow_gen0 hr) hc


/-- **The contract of the example's `q` alone**, `[6 [2 [0 3] [0 2]] [0 2] [0 2]]`,
through the new relation (`RunOKGD` of the real result, labels repeated). -/
theorem sixCallTest22_contractG (lib : Lib) (env : CallEnv) {c : Straight Map}
    (hc : finishLUC (S := S) (Map := Map) env
      (Nomm.n6 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 2) (Nomm.n0 2)) = some c)
    (N : Needs) : c.need = NeedOrd.this ∧ ∀ s,
      ContractFwd lib N s (n4 (A 6) (n3 (A 2) (slot 3) (slot 2)) (slot 2) (slot 2)) [s] c ∧
      ContractBwd lib N s (n4 (A 6) (n3 (A 2) (slot 3) (slot 2)) (slot 2) (slot 2)) [s] c :=
  have H := finishLUC_contractSixDG lib env (sixDG_callTest (S := S) (Map := Map) lib N env (fun _ => True)) hc
  ⟨H.1, fun s => H.2 s trivial⟩

end Comp
end SkaModel
end Formalization
