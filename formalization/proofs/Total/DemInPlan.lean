import proofs.Total.PlanInv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The bridge: the compile on demand stays inside the plan's cache

(B1) of (DEM-BRIDGE) (`DemBridge.lean`): the cache `c'` in which the compile on demand of the class of `b` ends
(`Dem T S c0 (S b) c'`) is BELOW the cache `U` that the model's driver leaves on the plan of `b`
(`Drv.compileAll` along `plan T S N b` from `c0`): every straight of `c'` is in `U`, with its sure need.

* `AskReach T S b x`: `x` is `b`, or an ask of the class of `b`, or an ask of the class of an ask, and so on.
  `Under T S x a`: `a` is a member of the class of a bell that `x` reaches.
* `ask_apart` (THEOREM): nothing under an ask of a class is a member of the class (the rank; `S` is constant on a
  class).
* `plan_cov` (THEOREM): the plan of `b` holds the class of every bell that `b` reaches (the rank is below the
  plan's depth).
* `compileScc_canon2` (THEOREM): (CANON) at two fuels.
* `dem_in_plan` / `demL_in_plan` (THEOREMS, mutual recursion on `Dem` / `DemL`): from a cache below `U` in which a sure need
  without a straight is nowhere under the class, the compile on demand ends below `U`; it changes a sure need only
  where it leaves a straight; it adds straights only under the class.  At a miss: the class has nothing in the
  cache behind its asks, `PlanInv.canon` gives the plan's compile of the class under a cache below `U`, and the two
  compiles agree (`compileScc_canon2`).
* **`bridge_in_plan`** (THEOREM): (B1).  Hypotheses beyond those of `Bridge`: `ClsS S`, `AskRank T S rk`, `rk b ≤ N`
  (each a theorem at the instance), in the place of the statics of the plan: `WholeS S c0`.  It reads the plan's run
  at ONE fuel, and it does not read the clause "asked" of `Dem.miss`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

theorem compileScc_mono' {T : Drv.Tab} {n : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (h : Drv.compileScc T n scc order c log = some r) :
    ∀ j, Drv.compileScc T (n + j) scc order c log = some r
  | 0 => h
  | j + 1 => compileScc_mono T (n + j) scc order c log r (compileScc_mono' h j)

/-- **(CANON) at two fuels.** -/
theorem compileScc_canon2 {T : Drv.Tab} {f1 f2 : Nat} {X order : List Bell} (hord : ∀ b ∈ order, b ∈ X)
    {c1 c2 C : Drv.Cache} {log1 log2 : List Drv.Ev} (h1 : CacheLe [] c1 C) (h2 : CacheLe [] c2 C)
    (hn1 : ∀ b ∈ X, Drv.get c1.nary b = Option.none) (hs1 : ∀ b ∈ X, Drv.get c1.sure b = Option.none)
    (hn2 : ∀ b ∈ X, Drv.get c2.nary b = Option.none) (hs2 : ∀ b ∈ X, Drv.get c2.sure b = Option.none)
    {r1 r2 : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (e1 : Drv.compileScc T f1 X order c1 log1 = some r1) (e2 : Drv.compileScc T f2 X order c2 log2 = some r2) :
    r1.1 = r2.1 ∧ ∀ b ∈ X, Drv.get r1.2.1.sure b = Drv.get r2.2.1.sure b := by
  have e1' := compileScc_mono' e1 f2
  have e2' := compileScc_mono' e2 f1
  rw [Nat.add_comm] at e2'
  exact compileScc_canon hord h1 h2 hn1 hs1 hn2 hs2 e1' e2'

/-! ## What a bell reaches by asks -/

/-- `x` is `b`, or an ask of the class of `b`, or an ask of the class of an ask, and so on. -/
inductive AskReach (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Bell → Bell → Prop
  | refl (b : Bell) : AskReach T S b b
  | step {b k x : Bell} : k ∈ asksOf T (S b) → AskReach T S k x → AskReach T S b x

theorem AskReach.trans {T : Drv.Tab} {S : Bell → List Bell × List Bell} {b k x : Bell} (h : AskReach T S b k)
    (h' : AskReach T S k x) : AskReach T S b x := by
  induction h with
  | refl => exact h'
  | step hk _ ih => exact AskReach.step hk (ih h')

theorem AskReach.rank {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (hr : AskRank T S rk)
    {b x : Bell} (h : AskReach T S b x) : rk x ≤ rk b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hk _ ih =>
    have := hr.down _ _ hk
    omega

/-- `a` is a member of the class of a bell that `x` reaches. -/
def Under (T : Drv.Tab) (S : Bell → List Bell × List Bell) (x a : Bell) : Prop :=
  ∃ k, AskReach T S x k ∧ a ∈ (S k).1

/-- **Nothing under an ask of a class is a member of the class.** -/
theorem ask_apart {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (hS : ClsS S)
    (hr : AskRank T S rk) {x k k' a : Bell} (hk : k ∈ asksOf T (S x)) (hkk : AskReach T S k k')
    (ha : a ∈ (S k').1) : a ∉ (S x).1 := by
  intro hx
  have e : S k' = S x := (hS.same k' a ha).symm.trans (hS.same x a hx)
  have h1 : rk k < rk k' := hr.down k' k (by rw [e]; exact hk)
  have h2 := hkk.rank hr
  omega

/-- **The plan of `b` holds the class of every bell that `b` reaches.** -/
theorem plan_cov {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (hr : AskRank T S rk) :
    ∀ (n : Nat) (b : Bell), rk b ≤ n → ∀ x, AskReach T S b x → S x ∈ plan T S n b
  | 0, b, hn, x, h => by
    cases h with
    | refl => exact plan_last T S 0 b
    | step hk hx =>
      have := hr.down b _ hk
      omega
  | n + 1, b, hn, x, h => by
    cases h with
    | refl => exact plan_last T S (n + 1) b
    | step hk hx =>
      have := hr.down b _ hk
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hk, plan_cov hr n _ (by omega) x hx⟩)

/-! ## The induction -/

/-- What the induction holds fixed: the table of classes, the rank, the invariant of the plan's cache `U`, and that
`U` has the class of every bell that the root reaches. -/
structure DemInPlanCtx (T : Drv.Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) (c0 U : Drv.Cache) (b : Bell) :
    Prop where
  cls : ClsS S
  rank : AskRank T S rk
  inv : PlanInv T S c0 U
  cov : ∀ x, AskReach T S b x → ∀ a ∈ (S x).1, (Drv.get U.nary a).isSome = true

/-- **A miss of the compile on demand, seen from a cache `c'` behind it**: the class of `y` was compiled, with the
asks `ks`, from a cache `cn` that is inside `c'`, holds the start cache, holds nothing of the class and is below
the plan's cache; `c'` has the class; and the clause "asked" of `Dem.miss` at every bell of `ks`. -/
def NodeIn (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 U c' : Drv.Cache) (y : Bell) (ks : List Bell) :
    Prop :=
  ∃ (cn : Drv.Cache) (F : Nat) (lg : List Drv.Ev) (r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev),
    (∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c'.nary a).isSome = true) ∧
    (∀ a ∈ (S y).1, (Drv.get c'.nary a).isSome = true) ∧
    (∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get cn.nary a).isSome = true) ∧
    (∀ a ∈ (S y).1, Drv.get cn.nary a = Option.none) ∧ (∀ a ∈ (S y).1, Drv.get cn.sure a = Option.none) ∧
    CacheLe [] cn U ∧ Drv.compileScc T F (S y).1 (S y).2 cn lg = some r ∧
    (∀ k ∈ ks, k ∈ asksOf T (S y)) ∧
    ∀ k ∈ ks, ∀ (c2 : Drv.Cache) (log2 : List Drv.Ev), CacheLe (S y).1 (delKey cn k) c2 →
      Drv.get c2.nary k = Option.none → (∀ b ∈ (S y).1, Drv.get c2.nary b = Option.none) →
      Drv.compileScc T F (S y).1 (S y).2 c2 log2 = Option.none

theorem NodeIn.mono {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U c' c'' : Drv.Cache} {y : Bell}
    {ks : List Bell} (h : NodeIn T S c0 U c' y ks)
    (hm : ∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c''.nary a).isSome = true) :
    NodeIn T S c0 U c'' y ks := by
  obtain ⟨cn, F, lg, r, h1, h2, rest⟩ := h
  exact ⟨cn, F, lg, r, fun a ha => hm a (h1 a ha), fun a ha => hm a (h2 a ha), rest⟩

theorem NodeIn.cls {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U c' : Drv.Cache} {y a : Bell}
    {ks : List Bell} (hS : ClsS S) (h : NodeIn T S c0 U c' y ks) (ha : a ∈ (S y).1) :
    NodeIn T S c0 U c' a ks := by
  have e : S a = S y := hS.same y a ha
  unfold NodeIn
  rw [e]
  exact h

mutual
/-- **The compile on demand of a class that the root reaches ends below the plan's cache**; it changes a sure need
only where it leaves a straight, and it adds straights only under the class. -/
theorem dem_in_plan {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache} {b : Bell}
    (hC : DemInPlanCtx T S rk c0 U b) :
    ∀ {c : Drv.Cache} {so : List Bell × List Bell} {c' : Drv.Cache}, Dem T S c so c' → ∀ x, so = S x →
      AskReach T S b x → CacheLe [] c U → WholeS S c →
      (∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c.nary a).isSome = true) →
      (∀ a, (Drv.get c.sure a).isSome = true → (Drv.get c.nary a).isSome = true ∨ ¬ Under T S x a) →
      CacheLe [] c' U ∧ (∀ a, Drv.get c'.sure a = Drv.get c.sure a ∨ (Drv.get c'.nary a).isSome = true) ∧
        (∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨ Under T S x a) ∧
        (∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨ a ∈ (S x).1 ∨
          ∃ y ks k, NodeIn T S c0 U c' y ks ∧ k ∈ ks ∧ a ∈ (S k).1) ∧
        ∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨
          ∃ ks, NodeIn T S c0 U c' a ks
  | c, so, _, Dem.hit hh, _, _, _, h1, _, _, _ =>
    ⟨h1, fun _ => Or.inl rfl, fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | c, so, _, @Dem.miss _ _ _ cn _ asks fuel log r hmiss hL hin hask hc, x, hso, hx, h1, h2, h3, h4 => by
    have key := fun (p : ∀ a ∈ so.1, Drv.get c.nary a = Option.none) =>
      demL_in_plan hC hL x (congrArg Prod.fst hso) hx (fun k hk => hso ▸ hin k hk) p h1 h2 h3 h4
    subst hso
    have hS := hC.cls
    have hord := hS.ord x
    have hXn : ∀ a ∈ (S x).1, Drv.get c.nary a = Option.none := (members_none (h2 x) hmiss).1
    have hXs : ∀ a ∈ (S x).1, Drv.get c.sure a = Option.none := fun a ha => by
      cases hg : Drv.get c.sure a with
      | none => rfl
      | some v =>
        rcases h4 a (by rw [hg]; rfl) with h | h
        · rw [hXn a ha] at h; cases h
        · exact absurd ⟨x, AskReach.refl x, ha⟩ h
    obtain ⟨hkL, hwn⟩ := demL_keep hS.partS hL h2
    obtain ⟨g1, g4, g5, g6, g7⟩ := key hXn
    have hXn' : ∀ a ∈ (S x).1, Drv.get cn.nary a = Option.none := fun a ha => by
      cases hg : Drv.get cn.nary a with
      | none => rfl
      | some v =>
        rcases g5 a (by rw [hg]; rfl) with h | ⟨k, hk, k', hkk, hak⟩
        · rw [hXn a ha] at h; cases h
        · exact absurd ha (ask_apart hS hC.rank hk hkk hak)
    have hXs' : ∀ a ∈ (S x).1, Drv.get cn.sure a = Option.none := fun a ha => by
      rw [hkL.2.1 a (Or.inr ha)]; exact hXs a ha
    have hnot : ((S x).1.all fun b => (Drv.get cn.nary b).isSome) = false := by
      rw [all_none hXn hXn']; exact hmiss
    have hUx : (Drv.get U.nary x).isSome = true := hC.cov x hx x (hS.self x)
    rcases hC.inv.canon x hUx with h0 | ⟨f0, C0, l0, r0, hle0, hn0, hs0, hc0, hrd⟩
    · have hh := h3 x h0
      rw [hXn x (hS.self x)] at hh; cases hh
    · obtain ⟨efin, esure⟩ := compileScc_canon2 hord g1 hle0 hXn' hXs' hn0 hs0 hc hc0
      obtain ⟨fin, c', log'⟩ := r
      obtain ⟨f1, f2, f3⟩ := compileScc_fin hnot hc
      have efin' : fin = r0.1 := efin
      have hout : ∀ a, a ∉ (S x).1 → Drv.get c'.sure a = Drv.get cn.sure a := compileScc_sureOut hord hc
      have hall : (∀ a, a ∈ (S x).1 → (Drv.get c'.nary a).isSome = true) ∧
          ∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c'.nary a).isSome = true := compileScc_all hc
      have hcnOf : ∀ a, a ∉ (S x).1 → (Drv.get c'.nary a).isSome = true → (Drv.get cn.nary a).isSome = true :=
        fun a hax ha => by
          have ha' : (Drv.get (fin ++ cn.nary) a).isSome = true := by rw [← f1]; exact ha
          rw [get_append] at ha'
          cases hf : Drv.get fin a with
          | some v => exact absurd (f2 a v hf) hax
          | none => rw [hf] at ha'; exact ha'
      have hNode : NodeIn T S c0 U c' x asks :=
        ⟨cn, fuel, log, (fin, c', log'), hall.2, hall.1, fun a ha => by
            obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp (h3 a ha)
            rw [hkL.1 a s hs0]; rfl,
          hXn', hXs', g1, hc, hin, hask⟩
      refine ⟨⟨fun a s ha => ?_, fun a ha => ?_, g1.2.2.trans (Drv.compileScc_rets hc).symm⟩, fun a => ?_,
        fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · have ha' : Drv.get (fin ++ cn.nary) a = some s := by rw [← f1]; exact ha
        rw [get_append] at ha'
        cases hf : Drv.get fin a with
        | some v =>
          rw [hf] at ha'
          have hax := f2 a v hf
          rw [(hrd a hax).1, ← efin', hf]; exact ha'
        | none =>
          rw [hf] at ha'
          exact g1.1 a s ha'
      · rcases ha with ha | ha
        · by_cases hax : a ∈ (S x).1
          · show Drv.get U.sure a = Drv.get c'.sure a
            rw [(hrd a hax).2]; exact (esure a hax).symm
          · have ha' : (Drv.get (fin ++ cn.nary) a).isSome = true := by rw [← f1]; exact ha
            rw [get_append] at ha'
            cases hf : Drv.get fin a with
            | some v => exact absurd (f2 a v hf) hax
            | none =>
              rw [hf] at ha'
              show Drv.get U.sure a = Drv.get c'.sure a
              rw [hout a hax]; exact g1.2.1 a (Or.inl ha')
        · cases ha
      · by_cases hax : a ∈ (S x).1
        · exact Or.inr (hall.1 a hax)
        · rcases g4 a with h | h
          · exact Or.inl ((hout a hax).trans h)
          · exact Or.inr (hall.2 a h)
      · by_cases hax : a ∈ (S x).1
        · exact Or.inr ⟨x, AskReach.refl x, hax⟩
        · have ha' : (Drv.get (fin ++ cn.nary) a).isSome = true := by rw [← f1]; exact ha
          rw [get_append] at ha'
          cases hf : Drv.get fin a with
          | some v => exact absurd (f2 a v hf) hax
          | none =>
            rw [hf] at ha'
            rcases g5 a ha' with h | ⟨k, hk, k', hkk, hak⟩
            · exact Or.inl h
            · exact Or.inr ⟨k', AskReach.step hk hkk, hak⟩
      · by_cases hax : a ∈ (S x).1
        · exact Or.inr (Or.inl hax)
        · rcases g6 a (hcnOf a hax ha) with h | ⟨k, hk, hak⟩ | ⟨y, ks', k', hN, hk', hak⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨x, asks, k, hNode, hk, hak⟩)
          · exact Or.inr (Or.inr ⟨y, ks', k', hN.mono hall.2, hk', hak⟩)
      · by_cases hax : a ∈ (S x).1
        · exact Or.inr ⟨asks, hNode.cls hS hax⟩
        · rcases g7 a (hcnOf a hax ha) with h | ⟨ks', hN⟩
          · exact Or.inl h
          · exact Or.inr ⟨ks', hN.mono hall.2⟩
/-- **The compiles on demand inside the compile of a class that the root reaches**, from a cache without the
class: the same, and the straights they add are under the asks of the class. -/
theorem demL_in_plan {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache} {b : Bell}
    (hC : DemInPlanCtx T S rk c0 U b) :
    ∀ {X : List Bell} {c : Drv.Cache} {ks : List Bell} {cn : Drv.Cache}, DemL T S X c ks cn → ∀ x, X = (S x).1 →
      AskReach T S b x → (∀ k ∈ ks, k ∈ asksOf T (S x)) → (∀ a ∈ X, Drv.get c.nary a = Option.none) →
      CacheLe [] c U → WholeS S c →
      (∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c.nary a).isSome = true) →
      (∀ a, (Drv.get c.sure a).isSome = true → (Drv.get c.nary a).isSome = true ∨ ¬ Under T S x a) →
      CacheLe [] cn U ∧ (∀ a, Drv.get cn.sure a = Drv.get c.sure a ∨ (Drv.get cn.nary a).isSome = true) ∧
        (∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨
          ∃ k, k ∈ asksOf T (S x) ∧ Under T S k a) ∧
        (∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨
          (∃ k, k ∈ ks ∧ a ∈ (S k).1) ∨ ∃ y ks' k', NodeIn T S c0 U cn y ks' ∧ k' ∈ ks' ∧ a ∈ (S k').1) ∧
        ∀ a, (Drv.get cn.nary a).isSome = true → (Drv.get c.nary a).isSome = true ∨
          ∃ ks', NodeIn T S c0 U cn a ks'
  | X, c, _, _, DemL.nil, _, _, _, _, _, h1, _, _, _ =>
    ⟨h1, fun _ => Or.inl rfl, fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | X, c, _, cn, @DemL.cons _ _ _ _ d d' c1 _ k ks hk hkX hs hD hs' hsure hL, x, hX, hx, hin, hXn, h1, h2, h3,
      h4 => by
    have keyL := fun (p1 : ∀ a ∈ X, Drv.get c1.nary a = Option.none) (p2 : CacheLe [] c1 U) (p3 : WholeS S c1)
        (p4 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get c1.nary a).isSome = true)
        (p5 : ∀ a, (Drv.get c1.sure a).isSome = true → (Drv.get c1.nary a).isSome = true ∨ ¬ Under T S x a) =>
      demL_in_plan hC hL x hX hx (fun k' hk' => hin k' (List.mem_cons_of_mem _ hk')) p1 p2 p3 p4 p5
    have keyD := fun (hr : AskReach T S b k) (p1 : CacheLe [] d U) (p2 : WholeS S d)
        (p3 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get d.nary a).isSome = true)
        (p4 : ∀ a, (Drv.get d.sure a).isSome = true → (Drv.get d.nary a).isSome = true ∨ ¬ Under T S k a) =>
      dem_in_plan hC hD k rfl hr p1 p2 p3 p4
    subst hX
    have hS := hC.cls
    have hka : k ∈ asksOf T (S x) := hin k List.mem_cons_self
    have hapart : ∀ a, Under T S k a → a ∉ (S x).1 := fun a ⟨k', hkk, hak⟩ => ask_apart hS hC.rank hka hkk hak
    have d1 : CacheLe [] d U := by
      refine ⟨fun a s ha => h1.1 a s (by rw [← hs.1 a]; exact ha), fun a ha => ?_, h1.2.2.trans hs.2.2.symm⟩
      rcases ha with ha | ha
      · have hc : (Drv.get c.nary a).isSome = true := by rw [← hs.1 a]; exact ha
        have hax : a ∉ (S x).1 := fun hax => by rw [hXn a hax] at hc; cases hc
        rw [hs.2.1 a hax]; exact h1.2.1 a (Or.inl hc)
      · cases ha
    have d2 : WholeS S d := h2.same hs.1
    have d3 : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get d.nary a).isSome = true := fun a ha => by
      rw [hs.1 a]; exact h3 a ha
    have d4 : ∀ a, (Drv.get d.sure a).isSome = true → (Drv.get d.nary a).isSome = true ∨ ¬ Under T S k a := by
      intro a ha
      by_cases hax : a ∈ (S x).1
      · exact Or.inr (fun hu => hapart a hu hax)
      · rw [hs.2.1 a hax] at ha
        rcases h4 a ha with h | h
        · exact Or.inl (by rw [hs.1 a]; exact h)
        · exact Or.inr (fun ⟨k', hkk, hak⟩ => h ⟨k', AskReach.step hka hkk, hak⟩)
    obtain ⟨e1, e4, e5, e6, e7⟩ := keyD (hx.trans (AskReach.step hka (AskReach.refl k))) d1 d2 d3 d4
    obtain ⟨hdd, hwd', -⟩ := dem_keep hS.partS hD k rfl d2
    have hXn1 : ∀ a ∈ (S x).1, Drv.get c1.nary a = Option.none := fun a ha => by
      cases hg : Drv.get c1.nary a with
      | none => rfl
      | some v =>
        have hd' : (Drv.get d'.nary a).isSome = true := by rw [← hs'.1 a, hg]; rfl
        rcases e5 a hd' with h | h
        · rw [hs.1 a, hXn a ha] at h; cases h
        · exact absurd ha (hapart a h)
    have c1le : CacheLe [] c1 U := by
      refine ⟨fun a s ha => e1.1 a s (by rw [← hs'.1 a]; exact ha), fun a ha => ?_, e1.2.2.trans hs'.2.2.symm⟩
      rcases ha with ha | ha
      · have hax : a ∉ (S x).1 := fun hax => by rw [hXn1 a hax] at ha; cases ha
        rw [hs'.2.1 a hax]; exact e1.2.1 a (Or.inl (by rw [← hs'.1 a]; exact ha))
      · cases ha
    have c1w : WholeS S c1 := hwd'.same hs'.1
    have up : ∀ a, (Drv.get c.nary a).isSome = true → (Drv.get c1.nary a).isSome = true := fun a h => by
      obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp h
      rw [hs'.1 a, hdd.1 a s (by rw [hs.1 a]; exact hs0)]; rfl
    have c14 : ∀ a, (Drv.get c1.sure a).isSome = true → (Drv.get c1.nary a).isSome = true ∨ ¬ Under T S x a := by
      intro a ha
      by_cases hax : a ∈ (S x).1
      · rw [hsure a hax] at ha
        exact (h4 a ha).imp (up a) id
      · rw [hs'.2.1 a hax] at ha
        rcases e4 a with h | h
        · rw [h, hs.2.1 a hax] at ha
          exact (h4 a ha).imp (up a) id
        · exact Or.inl (by rw [hs'.1 a]; exact h)
    obtain ⟨g1, g4, g5, g6, g7⟩ := keyL hXn1 c1le c1w (fun a ha => up a (h3 a ha)) c14
    obtain ⟨hkL, -⟩ := demL_keep hS.partS hL c1w
    have d'cn : ∀ a, (Drv.get d'.nary a).isSome = true → (Drv.get cn.nary a).isSome = true := fun a h => by
      obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp h
      rw [hkL.1 a s (by rw [hs'.1 a]; exact hs0)]; rfl
    refine ⟨g1, fun a => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rcases g4 a with h | h
      · by_cases hax : a ∈ (S x).1
        · exact Or.inl (h.trans (hsure a hax))
        · rcases e4 a with h' | h'
          · exact Or.inl (h.trans ((hs'.2.1 a hax).trans (h'.trans (hs.2.1 a hax))))
          · obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp h'
            exact Or.inr (by rw [hkL.1 a s (by rw [hs'.1 a]; exact hs0)]; rfl)
      · exact Or.inr h
    · rcases g5 a ha with h | h
      · have hd' : (Drv.get d'.nary a).isSome = true := by rw [← hs'.1 a]; exact h
        rcases e5 a hd' with h' | h'
        · exact Or.inl (by rw [← hs.1 a]; exact h')
        · exact Or.inr ⟨k, hka, h'⟩
      · exact Or.inr h
    · rcases g6 a ha with h | ⟨k', hk', hak⟩ | ⟨y, ks', k', hN, hk', hak⟩
      · have hd' : (Drv.get d'.nary a).isSome = true := by rw [← hs'.1 a]; exact h
        rcases e6 a hd' with h' | h' | ⟨y, ks', k', hN, hk', hak⟩
        · exact Or.inl (by rw [← hs.1 a]; exact h')
        · exact Or.inr (Or.inl ⟨k, List.mem_cons_self, h'⟩)
        · exact Or.inr (Or.inr ⟨y, ks', k', hN.mono d'cn, hk', hak⟩)
      · exact Or.inr (Or.inl ⟨k', List.mem_cons_of_mem _ hk', hak⟩)
      · exact Or.inr (Or.inr ⟨y, ks', k', hN, hk', hak⟩)
    · rcases g7 a ha with h | ⟨ks', hN⟩
      · have hd' : (Drv.get d'.nary a).isSome = true := by rw [← hs'.1 a]; exact h
        rcases e7 a hd' with h' | ⟨ks', hN⟩
        · exact Or.inl (by rw [← hs.1 a]; exact h')
        · exact Or.inr ⟨ks', hN.mono d'cn⟩
      · exact Or.inr ⟨ks', hN⟩
end

/-! ## (B1) -/

/-- The context of the induction at the plan of `b`. -/
theorem demInPlanCtx_plan {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {b : Bell}
    {c0 U : Drv.Cache} {lg : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk) (hN : rk b ≤ N) (hw : WholeS S c0)
    (hd : SureDom c0) (hU : Drv.compileAll T n (plan T S N b) c0 [] = some (U, lg)) :
    DemInPlanCtx T S rk c0 U b ∧ CacheLe [] c0 U := by
  have hpl : ∀ so ∈ plan T S N b, ∃ k, so = S k := fun so hso => by
    obtain ⟨k, -, e⟩ := plan_mem (Q := fun _ => True) (fun _ _ _ _ => trivial) N b trivial so hso
    exact ⟨k, e⟩
  obtain ⟨hI, hle⟩ := planInv_all hS (plan T S N b) hpl c0 [] (U, lg) (planInv_start hw hd) hU
  have hall := (compileAll_all _ _ _ _ hU).1
  exact ⟨⟨hS, hr, hI, fun x hx a ha => hall (S x) (plan_cov hr N b hN x hx) a ha⟩, hle⟩

/-- **(B1): the compile on demand of the class of `b` ends below the cache of the driver on the plan of `b`**:
every straight of `c'` is in the plan's cache, with its sure need.  And: the compile on demand changes a sure need
only where it leaves a straight; its straights are those of the start and of the classes that `b` reaches; a
straight that the start does not have is of the class of `b` or of the class of an ask of a miss (`NodeIn`); and
the class of a straight that the start does not have was compiled at a miss. -/
theorem bridge_in_plan {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {b : Bell}
    {c0 c' U : Drv.Cache} {lg : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk) (hN : rk b ≤ N)
    (hw : WholeS S c0) (hd : SureDom c0) (hU : Drv.compileAll T n (plan T S N b) c0 [] = some (U, lg))
    (hD : Dem T S c0 (S b) c') :
    CacheLe [] c' U ∧ (∀ a, Drv.get c'.sure a = Drv.get c0.sure a ∨ (Drv.get c'.nary a).isSome = true) ∧
      (∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c0.nary a).isSome = true ∨ Under T S b a) ∧
      (∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c0.nary a).isSome = true ∨ a ∈ (S b).1 ∨
        ∃ y ks k, NodeIn T S c0 U c' y ks ∧ k ∈ ks ∧ a ∈ (S k).1) ∧
      ∀ a, (Drv.get c'.nary a).isSome = true → (Drv.get c0.nary a).isSome = true ∨
        ∃ ks, NodeIn T S c0 U c' a ks := by
  obtain ⟨hC, hle⟩ := demInPlanCtx_plan hS hr hN hw hd hU
  exact dem_in_plan hC hD b rfl (AskReach.refl b) hle hw (fun _ h => h) (fun a ha => Or.inl (hd a ha))

end Formalization.SkaModel.Total
