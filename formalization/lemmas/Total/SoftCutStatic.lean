import lemmas.Total.GSwap
import lemmas.RunS.RunSoftEmitCuts
import lemmas.RunS.RunSoftCover

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The ops of `+soft-cut`, statically (track TOT, run twenty-three, task 2)

What the single-assignment view needs of the ops that `+soft-cut` (`softCutM`) makes for one request, and of the
loop over the requests (`softCutsM`): no run of the ops, only which registers they define and read.

`CutS B org src x N got g ops tops got' g'`: the cut of a need with the registers `N` (all below `B`, `B` at most
`re-gen`), of the noun in `src`, the part at axis `x` of the noun of `org`:

* `dst`, `nd`: an op defines a register of `N` or a new one (`g.re ≤ d < g'.re`), each once;
* `cov`, `topr`, `topnd`: every register of `N` is defined by an op or is of the need of a top (a part handed on
  whole or tried); the registers of the tops are of `N`, are defined by no op, and are distinct;
* `tops`: the source of a top is `src`, a register an op defines, or a register of the table `got` at an axis
  under `x`;
* `rd`: an op reads `src`, a register that an earlier op defines, or such a register of the table;
* `tab`, `gotB`: a register of the table behind is of the table in front or defined by an op; all are at or
  above `B`.

`softCut_static`: `softCutM` has `CutS`.  The read clause is `RdOK P ops`: every op reads registers of `P` or
destinations of earlier ops (`RdOK.get` for the indexed form).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)

/-! ## Reads behind definitions -/

/-- Every op of the list reads registers of `P` or destinations of earlier ops of the list. -/
def RdOK (P : Nat → Prop) : List Pole → Prop
  | [] => True
  | op :: rest => (∀ r ∈ aliasReads op, P r) ∧ RdOK (fun r => P r ∨ aliasDst op = some r) rest

theorem RdOK.mono {P Q : Nat → Prop} : ∀ {l : List Pole}, (∀ r, P r → Q r) → RdOK P l → RdOK Q l
  | [], _, _ => trivial
  | _ :: _, h, ⟨h1, h2⟩ => ⟨fun r hr => h r (h1 r hr), RdOK.mono (fun r hr => hr.imp (h r) id) h2⟩

theorem RdOK.append {P : Nat → Prop} : ∀ {l1 l2 : List Pole}, RdOK P l1 →
    RdOK (fun r => P r ∨ r ∈ l1.filterMap aliasDst) l2 → RdOK P (l1 ++ l2)
  | [], _, _, h2 => RdOK.mono (fun r hr => hr.elim id (fun h => absurd h List.not_mem_nil)) h2
  | op :: l1, _, ⟨h1, h1'⟩, h2 => ⟨h1, RdOK.append h1' (RdOK.mono (fun r hr => by
      rcases hr with c | c
      · exact Or.inl (Or.inl c)
      · obtain ⟨a, ha, had⟩ := List.mem_filterMap.1 c
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inl (Or.inr had)
        · exact Or.inr (List.mem_filterMap.2 ⟨a, ha, had⟩)) h2)⟩

theorem RdOK.get {P : Nat → Prop} : ∀ {l : List Pole}, RdOK P l → ∀ (i : Nat) (op : Pole) (r : Nat),
    l[i]? = some op → r ∈ aliasReads op → P r ∨ r ∈ (l.take i).filterMap aliasDst
  | [], _, i, op, r, hi, _ => by simp at hi
  | c :: rest, ⟨h1, h2⟩, 0, op, r, hi, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact Or.inl (h1 r hr)
  | c :: rest, ⟨h1, h2⟩, i + 1, op, r, hi, hr => by
    simp only [List.getElem?_cons_succ] at hi
    rcases RdOK.get h2 i op r hi hr with (c1 | c1) | c1
    · exact Or.inl c1
    · exact Or.inr (List.mem_filterMap.2 ⟨c, by simp, c1⟩)
    · obtain ⟨a, ha, had⟩ := List.mem_filterMap.1 c1
      exact Or.inr (List.mem_filterMap.2 ⟨a, by rw [List.take_succ_cons]; exact List.mem_cons_of_mem _ ha, had⟩)

theorem nodup_single (a : Nat) : [a].Nodup := List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩

theorem nodup_app {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup) (h : ∀ a ∈ l1, a ∉ l2) : (l1 ++ l2).Nodup :=
  List.nodup_append.2 ⟨h1, h2, fun a ha b hb e => h a ha (e ▸ hb)⟩

/-! ## The spec -/

/-- **The static spec of a cut** (see the head of the file). -/
structure CutS (B org src x : Nat) (N : List Nat) (got : SoftGot) (g : Comp.Gen TM)
    (ops : List Pole) (tops : List (Nat × Nat × Need)) (got' : SoftGot) (g' : Comp.Gen TM) : Prop where
  gen : g' = { g with re := g'.re }
  le : g.re ≤ g'.re
  dst : ∀ d ∈ ops.filterMap aliasDst, d ∈ N ∨ (g.re ≤ d ∧ d < g'.re)
  nd : (ops.filterMap aliasDst).Nodup
  cov : ∀ r ∈ N, r ∈ ops.filterMap aliasDst ∨ ∃ t ∈ tops, r ∈ flattenNeed t.2.2
  topr : ∀ t ∈ tops, ∀ r ∈ flattenNeed t.2.2, r ∈ N ∧ r ∉ ops.filterMap aliasDst
  topnd : (tops.flatMap fun t => flattenNeed t.2.2).Nodup
  tsrc : ∀ t ∈ tops, t.2.1 = src ∨ (t.2.1 ∈ ops.filterMap aliasDst ∧ B ≤ t.2.1) ∨
    ∃ y, 2 * x ≤ y ∧ got.lookup (org, y) = some t.2.1
  rd : RdOK (fun r => r = src ∨ ∃ y, 2 * x ≤ y ∧ got.lookup (org, y) = some r) ops
  tab : ∀ key v, got'.lookup key = some v → got.lookup key = some v ∨ v ∈ ops.filterMap aliasDst
  gotB : ∀ key v, got'.lookup key = some v → B ≤ v
  topk : ∀ t ∈ tops, ∀ a b c d, t.2.2 ≠ Need.lax a b c d

/-- A part handed on whole. -/
theorem cutS_top {B org src x : Nat} {got : SoftGot} {g : Comp.Gen TM} (node : Nat) (ned : Need)
    (hN : (flattenNeed ned).Nodup) (hgot : ∀ key v, got.lookup key = some v → B ≤ v)
    (hk : ∀ a b c d, ned ≠ Need.lax a b c d) :
    CutS B org src x (flattenNeed ned) got g [] [(node, src, ned)] got g := by
  refine ⟨rfl, Nat.le_refl _, fun d hd => absurd hd List.not_mem_nil, List.nodup_nil,
    fun r hr => Or.inr ⟨_, List.mem_singleton.2 rfl, hr⟩, fun t ht r hr => ?_, by simpa using hN,
    fun t ht => ?_, trivial, fun key v h => Or.inl h, hgot, fun t ht => ?_⟩
  · rw [List.mem_singleton.1 ht] at hr
    exact ⟨hr, List.not_mem_nil⟩
  · rw [List.mem_singleton.1 ht]
    exact Or.inl rfl
  · rw [List.mem_singleton.1 ht]
    exact hk

/-- No op, no top. -/
theorem cutS_nil {B org src x : Nat} {got : SoftGot} {g : Comp.Gen TM}
    (hgot : ∀ key v, got.lookup key = some v → B ≤ v) : CutS B org src x [] got g [] [] got g :=
  ⟨rfl, Nat.le_refl _, fun d hd => absurd hd List.not_mem_nil, List.nodup_nil,
    fun r hr => absurd hr List.not_mem_nil, fun t ht => absurd ht List.not_mem_nil, List.nodup_nil,
    fun t ht => absurd ht List.not_mem_nil, trivial, fun key v h => Or.inl h, hgot,
    fun t ht => absurd ht List.not_mem_nil⟩

/-- The move of the noun whole. -/
theorem cutS_mov {B org src x r : Nat} {got : SoftGot} {g : Comp.Gen TM}
    (hgot : ∀ key v, got.lookup key = some v → B ≤ v) : CutS B org src x [r] got g [Pole.mov src r] [] got g :=
  ⟨rfl, Nat.le_refl _, fun d hd => Or.inl hd, nodup_single _,
    fun r' hr => Or.inl hr, fun t ht => absurd ht List.not_mem_nil, List.nodup_nil,
    fun t ht => absurd ht List.not_mem_nil, ⟨fun r' hr => Or.inl (reads_mov hr), trivial⟩,
    fun key v h => Or.inl h, hgot, fun t ht => absurd ht List.not_mem_nil⟩

/-! ## The walk into a cell -/

set_option maxHeartbeats 1600000 in
/-- The spec of the ops of a cell from the specs of its halves, the pieces abstract. -/
theorem cutS_join {B org src x : Nat} {pr Nh Nt : List Nat} {pfx celL hedL talL oa ob : List Pole}
    {ta tb : List (Nat × Nat × Need)} {got got2 got3 got' : SoftGot} {g g1 g2 g3 g' : Comp.Gen TM} {rh rt : Nat}
    {useH useT : Bool}
    (hpfx : (pfx = [] ∧ pr = []) ∨ ∃ r, pfx = [Pole.mov src r] ∧ pr = [r])
    (hN : (pr ++ (Nh ++ Nt)).Nodup) (hB : ∀ r ∈ pr ++ (Nh ++ Nt), r < B) (hg : B ≤ g.re) (hx : 1 ≤ x)
    (hre1 : g.re ≤ g1.re) (hre2 : g1.re ≤ g2.re)
    (hC : celL = [] ∨ celL = [Pole.cel src])
    (hHd : (hedL = [] ∧ (useH = true → got.lookup (org, 2 * x) = some rh)) ∨
      (hedL = [Pole.hed src rh] ∧ rh = g.re ∧ g.re < g1.re ∧ useH = true))
    (hTl : (talL = [] ∧ (useT = true → got.lookup (org, 2 * x + 1) = some rt)) ∨
      (talL = [Pole.tal src rt] ∧ rt = g1.re ∧ g1.re < g2.re ∧ useT = true))
    (look2 : ∀ key v, got2.lookup key = some v →
      (useT = true ∧ key = (org, 2 * x + 1) ∧ v = rt) ∨ (useH = true ∧ key = (org, 2 * x) ∧ v = rh) ∨
        got.lookup key = some v)
    (SH : CutS B org rh (2 * x) Nh got2 g2 oa ta got3 g3) (nH : useH = false → oa = [] ∧ ta = [])
    (ST : CutS B org rt (2 * x + 1) Nt got3 g3 ob tb got' g') (nT : useT = false → ob = [] ∧ tb = [])
    (hgen : g' = { g with re := g'.re }) :
    CutS B org src x (pr ++ (Nh ++ Nt)) got g (pfx ++ celL ++ hedL ++ oa ++ talL ++ ob) (ta ++ tb) got' g' := by
  have hre3 := SH.le
  have hre4 := ST.le
  have hdN : ∀ a ∈ pr, a ∉ Nh ++ Nt := fun a ha hb => by
    have := (List.nodup_append.1 hN).2.2 a ha a hb
    exact this rfl
  have hdHT : ∀ a ∈ Nh, a ∉ Nt := fun a ha hb => by
    have := (List.nodup_append.1 (List.nodup_append.1 hN).2.1).2.2 a ha a hb
    exact this rfl
  have E1 : pfx.filterMap aliasDst = pr := by
    rcases hpfx with ⟨e, e'⟩ | ⟨r, e, e'⟩ <;> rw [e, e'] <;> rfl
  have E2 : celL.filterMap aliasDst = [] := by
    rcases hC with e | e <;> rw [e] <;> rfl
  have cH : ∀ d ∈ hedL.filterMap aliasDst, d = rh ∧ rh = g.re ∧ g.re < g1.re ∧ useH = true := by
    intro d hd
    rcases hHd with ⟨e, _⟩ | ⟨e, c1, c2, c3⟩
    · rw [e] at hd; exact absurd hd List.not_mem_nil
    · rw [e] at hd
      have hd : d ∈ [rh] := hd
      exact ⟨List.mem_singleton.1 hd, c1, c2, c3⟩
  have cT : ∀ d ∈ talL.filterMap aliasDst, d = rt ∧ rt = g1.re ∧ g1.re < g2.re ∧ useT = true := by
    intro d hd
    rcases hTl with ⟨e, _⟩ | ⟨e, c1, c2, c3⟩
    · rw [e] at hd; exact absurd hd List.not_mem_nil
    · rw [e] at hd
      have hd : d ∈ [rt] := hd
      exact ⟨List.mem_singleton.1 hd, c1, c2, c3⟩
  have hrhD : useH = true → rh ∈ hedL.filterMap aliasDst ∨ got.lookup (org, 2 * x) = some rh := by
    intro hu
    rcases hHd with ⟨_, c⟩ | ⟨e, _, _, _⟩
    · exact Or.inr (c hu)
    · left
      rw [e]
      show rh ∈ [rh]
      exact List.mem_singleton.2 rfl
  have hrtD : useT = true → rt ∈ talL.filterMap aliasDst ∨ got.lookup (org, 2 * x + 1) = some rt := by
    intro hu
    rcases hTl with ⟨_, c⟩ | ⟨e, _, _, _⟩
    · exact Or.inr (c hu)
    · left
      rw [e]
      show rt ∈ [rt]
      exact List.mem_singleton.2 rfl
  have cA : ∀ d ∈ oa.filterMap aliasDst, (d ∈ Nh ∧ d < B) ∨ (g2.re ≤ d ∧ d < g3.re) := fun d hd =>
    (SH.dst d hd).imp (fun c => ⟨c, hB d (List.mem_append_right _ (List.mem_append_left _ c))⟩) id
  have cB : ∀ d ∈ ob.filterMap aliasDst, (d ∈ Nt ∧ d < B) ∨ (g3.re ≤ d ∧ d < g'.re) := fun d hd =>
    (ST.dst d hd).imp (fun c => ⟨c, hB d (List.mem_append_right _ (List.mem_append_right _ c))⟩) id
  have cP : ∀ d ∈ pr, d < B := fun d hd => hB d (List.mem_append_left _ hd)
  have hprnd : pr.Nodup := (List.nodup_append.1 hN).1
  have Eall : (pfx ++ celL ++ hedL ++ oa ++ talL ++ ob).filterMap aliasDst =
      pr ++ (hedL.filterMap aliasDst ++ (oa.filterMap aliasDst ++
        (talL.filterMap aliasDst ++ ob.filterMap aliasDst))) := by
    simp only [List.filterMap_append, E1, E2, List.append_assoc, List.nil_append]
  have hHnd : (hedL.filterMap aliasDst).Nodup := by
    rcases hHd with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact List.nodup_nil
    · exact nodup_single _
  have hTnd : (talL.filterMap aliasDst).Nodup := by
    rcases hTl with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact List.nodup_nil
    · exact nodup_single _
  have mem_all : ∀ d, d ∈ (pfx ++ celL ++ hedL ++ oa ++ talL ++ ob).filterMap aliasDst ↔
      d ∈ pr ∨ d ∈ hedL.filterMap aliasDst ∨ d ∈ oa.filterMap aliasDst ∨
        d ∈ talL.filterMap aliasDst ∨ d ∈ ob.filterMap aliasDst := by
    intro d
    rw [Eall]
    simp only [List.mem_append]
  refine ⟨hgen, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ST.gotB, fun t ht => (List.mem_append.1 ht).elim (SH.topk t) (ST.topk t)⟩
  · -- dst
    intro d hd
    rcases (mem_all d).1 hd with c | c | c | c | c
    · exact Or.inl (List.mem_append_left _ c)
    · obtain ⟨e, e', lt, _⟩ := cH d c
      exact Or.inr (by omega)
    · rcases cA d c with ⟨c, _⟩ | c
      · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ c))
      · exact Or.inr (by omega)
    · obtain ⟨e, e', lt, _⟩ := cT d c
      exact Or.inr (by omega)
    · rcases cB d c with ⟨c, _⟩ | c
      · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ c))
      · exact Or.inr (by omega)
  · -- nd
    rw [Eall]
    refine nodup_app hprnd (nodup_app hHnd (nodup_app SH.nd (nodup_app hTnd ST.nd ?_) ?_) ?_) ?_
    · intro a ha hb
      obtain ⟨e, e', lt, _⟩ := cT a ha
      rcases cB a hb with ⟨_, c⟩ | c <;> omega
    · intro a ha hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨e, e', lt, _⟩ := cT a hb
        rcases cA a ha with ⟨_, c⟩ | c <;> omega
      · rcases cA a ha with ⟨c, c'⟩ | c
        · rcases cB a hb with ⟨d, _⟩ | d
          · exact hdHT a c d
          · omega
        · rcases cB a hb with ⟨_, d⟩ | d <;> omega
    · intro a ha hb
      obtain ⟨e, e', lt, _⟩ := cH a ha
      rcases List.mem_append.1 hb with hb | hb
      · rcases cA a hb with ⟨_, c⟩ | c <;> omega
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨f, f', flt, _⟩ := cT a hb
          omega
        · rcases cB a hb with ⟨_, c⟩ | c <;> omega
    · intro a ha hb
      have hlt := cP a ha
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨e, e', lt, _⟩ := cH a hb
        omega
      · rcases List.mem_append.1 hb with hb | hb
        · rcases cA a hb with ⟨c, _⟩ | c
          · exact hdN a ha (List.mem_append_left _ c)
          · omega
        · rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨f, f', flt, _⟩ := cT a hb
            omega
          · rcases cB a hb with ⟨c, _⟩ | c
            · exact hdN a ha (List.mem_append_right _ c)
            · omega
  · -- cov
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl ((mem_all r).2 (Or.inl hr))
    · rcases List.mem_append.1 hr with hr | hr
      · rcases SH.cov r hr with c | ⟨t, ht, c⟩
        · exact Or.inl ((mem_all r).2 (Or.inr (Or.inr (Or.inl c))))
        · exact Or.inr ⟨t, List.mem_append_left _ ht, c⟩
      · rcases ST.cov r hr with c | ⟨t, ht, c⟩
        · exact Or.inl ((mem_all r).2 (Or.inr (Or.inr (Or.inr (Or.inr c)))))
        · exact Or.inr ⟨t, List.mem_append_right _ ht, c⟩
  · -- topr
    intro t ht r hr
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨h1, h2⟩ := SH.topr t ht r hr
      have hlt := hB r (List.mem_append_right _ (List.mem_append_left _ h1))
      refine ⟨List.mem_append_right _ (List.mem_append_left _ h1), fun hd => ?_⟩
      rcases (mem_all r).1 hd with c | c | c | c | c
      · exact hdN r c (List.mem_append_left _ h1)
      · obtain ⟨e, e', lt, _⟩ := cH r c
        omega
      · exact h2 c
      · obtain ⟨e, e', lt, _⟩ := cT r c
        omega
      · rcases cB r c with ⟨c, _⟩ | c
        · exact hdHT r h1 c
        · omega
    · obtain ⟨h1, h2⟩ := ST.topr t ht r hr
      have hlt := hB r (List.mem_append_right _ (List.mem_append_right _ h1))
      refine ⟨List.mem_append_right _ (List.mem_append_right _ h1), fun hd => ?_⟩
      rcases (mem_all r).1 hd with c | c | c | c | c
      · exact hdN r c (List.mem_append_right _ h1)
      · obtain ⟨e, e', lt, _⟩ := cH r c
        omega
      · rcases cA r c with ⟨c, _⟩ | c
        · exact hdHT r c h1
        · omega
      · obtain ⟨e, e', lt, _⟩ := cT r c
        omega
      · exact h2 c
  · -- topnd
    rw [List.flatMap_append]
    refine nodup_app SH.topnd ST.topnd fun a ha hb => ?_
    obtain ⟨t, ht, hat⟩ := List.mem_flatMap.1 ha
    obtain ⟨t', ht', hat'⟩ := List.mem_flatMap.1 hb
    exact hdHT a (SH.topr t ht a hat).1 (ST.topr t' ht' a hat').1
  · -- tops
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · have hu : useH = true := by
        cases hu : useH with
        | true => rfl
        | false => rw [(nH hu).2] at ht; exact absurd ht List.not_mem_nil
      rcases SH.tsrc t ht with c | c | ⟨y, hy, c⟩
      · rcases hrhD hu with d | d
        · exact Or.inr (Or.inl ⟨(mem_all _).2 (Or.inr (Or.inl (by rw [c]; exact d))), by
            have := (cH rh d).2.1; rw [c]; omega⟩)
        · exact Or.inr (Or.inr ⟨2 * x, Nat.le_refl _, by rw [c]; exact d⟩)
      · exact Or.inr (Or.inl ⟨(mem_all _).2 (Or.inr (Or.inr (Or.inl c.1))), c.2⟩)
      · rcases look2 _ _ c with ⟨_, e, _⟩ | ⟨_, e, _⟩ | c
        · simp only [Prod.mk.injEq, true_and] at e; omega
        · simp only [Prod.mk.injEq, true_and] at e; omega
        · exact Or.inr (Or.inr ⟨y, by omega, c⟩)
    · have hu : useT = true := by
        cases hu : useT with
        | true => rfl
        | false => rw [(nT hu).2] at ht; exact absurd ht List.not_mem_nil
      rcases ST.tsrc t ht with c | c | ⟨y, hy, c⟩
      · rcases hrtD hu with d | d
        · exact Or.inr (Or.inl ⟨(mem_all _).2 (Or.inr (Or.inr (Or.inr (Or.inl (by rw [c]; exact d))))), by
            have := (cT rt d).2.1; rw [c]; omega⟩)
        · exact Or.inr (Or.inr ⟨2 * x + 1, by omega, by rw [c]; exact d⟩)
      · exact Or.inr (Or.inl ⟨(mem_all _).2 (Or.inr (Or.inr (Or.inr (Or.inr c.1)))), c.2⟩)
      · have hB3 := SH.gotB _ _ c
        rcases SH.tab _ _ c with c | c
        · rcases look2 _ _ c with ⟨_, e, _⟩ | ⟨_, e, _⟩ | c
          · simp only [Prod.mk.injEq, true_and] at e; omega
          · simp only [Prod.mk.injEq, true_and] at e; omega
          · exact Or.inr (Or.inr ⟨y, by omega, c⟩)
        · exact Or.inr (Or.inl ⟨(mem_all _).2 (Or.inr (Or.inr (Or.inl c))), hB3⟩)
  · -- rd
    have rP : RdOK (fun r => r = src ∨ ∃ y, 2 * x ≤ y ∧ got.lookup (org, y) = some r) pfx := by
      rcases hpfx with ⟨e, _⟩ | ⟨r, e, _⟩ <;> rw [e]
      · trivial
      · exact ⟨fun r' hr => Or.inl (reads_mov hr), trivial⟩
    have rC : ∀ Q : Nat → Prop, (∀ r, r = src → Q r) → RdOK Q celL := by
      intro Q hQ
      rcases hC with e | e <;> rw [e]
      · trivial
      · exact ⟨fun r' hr => hQ r' (reads_cel hr), trivial⟩
    have rHd : ∀ Q : Nat → Prop, (∀ r, r = src → Q r) → RdOK Q hedL := by
      intro Q hQ
      rcases hHd with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · trivial
      · exact ⟨fun r' hr => hQ r' (reads_hed hr), trivial⟩
    have rTl : ∀ Q : Nat → Prop, (∀ r, r = src → Q r) → RdOK Q talL := by
      intro Q hQ
      rcases hTl with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · trivial
      · exact ⟨fun r' hr => hQ r' (reads_tal hr), trivial⟩
    refine RdOK.append (RdOK.append (RdOK.append (RdOK.append (RdOK.append rP (rC _ fun r h => Or.inl (Or.inl h)))
      (rHd _ fun r h => Or.inl (Or.inl h))) ?_) (rTl _ fun r h => Or.inl (Or.inl h))) ?_
    · -- the head half
      cases hu : useH with
      | false => rw [(nH hu).1]; trivial
      | true =>
        refine RdOK.mono (fun r hr => ?_) SH.rd
        rcases hr with c | ⟨y, hy, c⟩
        · rcases hrhD hu with d | d
          · right
            rw [List.filterMap_append]
            exact List.mem_append_right _ (by rw [c]; exact d)
          · exact Or.inl (Or.inr ⟨2 * x, Nat.le_refl _, by rw [c]; exact d⟩)
        · rcases look2 _ _ c with ⟨_, e, _⟩ | ⟨_, e, _⟩ | c
          · simp only [Prod.mk.injEq, true_and] at e; omega
          · simp only [Prod.mk.injEq, true_and] at e; omega
          · exact Or.inl (Or.inr ⟨y, by omega, c⟩)
    · -- the tail half
      cases hu : useT with
      | false => rw [(nT hu).1]; trivial
      | true =>
        refine RdOK.mono (fun r hr => ?_) ST.rd
        rcases hr with c | ⟨y, hy, c⟩
        · rcases hrtD hu with d | d
          · right
            rw [List.filterMap_append]
            exact List.mem_append_right _ (by rw [c]; exact d)
          · exact Or.inl (Or.inr ⟨2 * x + 1, by omega, by rw [c]; exact d⟩)
        · rcases SH.tab _ _ c with c | c
          · rcases look2 _ _ c with ⟨_, e, _⟩ | ⟨_, e, _⟩ | c
            · simp only [Prod.mk.injEq, true_and] at e; omega
            · simp only [Prod.mk.injEq, true_and] at e; omega
            · exact Or.inl (Or.inr ⟨y, by omega, c⟩)
          · right
            rw [List.filterMap_append, List.filterMap_append]
            exact List.mem_append_left _ (List.mem_append_right _ c)
  · -- tab
    intro key v h
    rcases ST.tab key v h with c | c
    · rcases SH.tab key v c with c | c
      · rcases look2 key v c with ⟨hu, e, e'⟩ | ⟨hu, e, e'⟩ | c
        · rcases hrtD hu with d | d
          · exact Or.inr ((mem_all _).2 (Or.inr (Or.inr (Or.inr (Or.inl (by rw [e']; exact d))))))
          · exact Or.inl (by rw [e, e']; exact d)
        · rcases hrhD hu with d | d
          · exact Or.inr ((mem_all _).2 (Or.inr (Or.inl (by rw [e']; exact d))))
          · exact Or.inl (by rw [e, e']; exact d)
        · exact Or.inl c
      · exact Or.inr ((mem_all _).2 (Or.inr (Or.inr (Or.inl c))))
    · exact Or.inr ((mem_all _).2 (Or.inr (Or.inr (Or.inr (Or.inr c)))))

set_option maxHeartbeats 1600000 in
/-- **`cutGo` has the spec**, when the walks into the halves have it. -/
theorem cutGo_static {B org : Nat} {pfx : List Pole} {pr : List Nat} {useH useT : Bool}
    {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM} {Nh Nt : List Nat}
    {src x : Nat} {ph pt : Nat × Nat} {got : SoftGot} {chk : SoftChk} {g g' : Comp.Gen TM} {ops : List Pole}
    {tops : List (Nat × Nat × Need)} {got' : SoftGot} {chk' : SoftChk}
    (hpfx : (pfx = [] ∧ pr = []) ∨ ∃ r, pfx = [Pole.mov src r] ∧ pr = [r])
    (hN : (pr ++ (Nh ++ Nt)).Nodup) (hB : ∀ r ∈ pr ++ (Nh ++ Nt), r < B) (hg : B ≤ g.re) (hx : 1 ≤ x)
    (hgot : ∀ key v, got.lookup key = some v → B ≤ v)
    (hH : ∀ (s : Nat) (gt : SoftGot) (c : SoftChk) (g0 : Comp.Gen TM) (oa : List Pole)
      (ta : List (Nat × Nat × Need)) (gt' : SoftGot) (c' : SoftChk) (g1 : Comp.Gen TM) (n p : Nat), B ≤ g0.re →
      B ≤ s → (∀ key v, gt.lookup key = some v → B ≤ v) →
      fh s (2 * x) n p gt c g0 = some ((oa, ta, gt', c'), g1) →
      CutS B org s (2 * x) Nh gt g0 oa ta gt' g1 ∧ (useH = false → oa = [] ∧ ta = []))
    (hT : ∀ (s : Nat) (gt : SoftGot) (c : SoftChk) (g0 : Comp.Gen TM) (ob : List Pole)
      (tb : List (Nat × Nat × Need)) (gt' : SoftGot) (c' : SoftChk) (g1 : Comp.Gen TM) (n p : Nat), B ≤ g0.re →
      B ≤ s → (∀ key v, gt.lookup key = some v → B ≤ v) →
      ft s (2 * x + 1) n p gt c g0 = some ((ob, tb, gt', c'), g1) →
      CutS B org s (2 * x + 1) Nt gt g0 ob tb gt' g1 ∧ (useT = false → ob = [] ∧ tb = []))
    (hk : cutGo org pfx useH useT fh ft src x ph pt got chk g = some ((ops, tops, got', chk'), g')) :
    CutS B org src x (pr ++ (Nh ++ Nt)) got g ops tops got' g' := by
  unfold cutGo at hk
  simp only [pegF_2, pegF_3] at hk
  obtain ⟨rh, g1, e1, hk⟩ := bindC_some hk
  obtain ⟨rt, g2, e2, hk⟩ := bindC_some hk
  obtain ⟨⟨oa, ta, got3, chk2⟩, g3, eh, hk⟩ := bindC_some hk
  obtain ⟨⟨ob, tb, gotZ, chkZ⟩, gZ, et, hk⟩ := bindC_some hk
  have hk' := Option.some.inj hk
  cases hk'
  have c1 := gotReg_cases _ g g1 rh e1
  have c2 := gotReg_cases _ g1 g2 rt e2
  have G1 : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re := by
    rcases c1 with ⟨_, e⟩ | ⟨_, _, e⟩ <;> subst e
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_succ _⟩
  have G2 : g2 = { g1 with re := g2.re } ∧ g1.re ≤ g2.re := by
    rcases c2 with ⟨_, e⟩ | ⟨_, _, e⟩ <;> subst e
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_succ _⟩
  have hRh : got.lookup (org, 2 * x) = some rh ∨
      (got.lookup (org, 2 * x) = none ∧ rh = g.re ∧ g.re < g1.re) := by
    rcases c1 with ⟨e, _⟩ | ⟨e, e', ex⟩
    · exact Or.inl e
    · subst ex; exact Or.inr ⟨e, e', Nat.lt_succ_self _⟩
  have hRt : got.lookup (org, 2 * x + 1) = some rt ∨
      (got.lookup (org, 2 * x + 1) = none ∧ rt = g1.re ∧ g1.re < g2.re) := by
    rcases c2 with ⟨e, _⟩ | ⟨e, e', ex⟩
    · exact Or.inl e
    · subst ex; exact Or.inr ⟨e, e', Nat.lt_succ_self _⟩
  have hre1 : g.re ≤ g1.re := G1.2
  have hre2 : g1.re ≤ g2.re := G2.2
  have hrhB : B ≤ rh := by
    rcases hRh with c | ⟨_, c, _⟩
    · exact hgot _ _ c
    · omega
  have hrtB : B ≤ rt := by
    rcases hRt with c | ⟨_, c, _⟩
    · exact hgot _ _ c
    · omega
  have look2 : ∀ key v, (if useT then ((org, 2 * x + 1), rt) :: (if useH then ((org, 2 * x), rh) :: got else got)
      else (if useH then ((org, 2 * x), rh) :: got else got)).lookup key = some v →
      (useT = true ∧ key = (org, 2 * x + 1) ∧ v = rt) ∨ (useH = true ∧ key = (org, 2 * x) ∧ v = rh) ∨
        got.lookup key = some v := fun key v h => lookup_got2 h
  have got2B : ∀ key v, (if useT then ((org, 2 * x + 1), rt) :: (if useH then ((org, 2 * x), rh) :: got else got)
      else (if useH then ((org, 2 * x), rh) :: got else got)).lookup key = some v → B ≤ v := by
    intro key v h
    rcases look2 key v h with ⟨_, _, c⟩ | ⟨_, _, c⟩ | c
    · rw [c]; exact hrtB
    · rw [c]; exact hrhB
    · exact hgot _ _ c
  obtain ⟨SH, nH⟩ := hH rh _ _ g2 oa ta got3 chk2 g3 ph.1 ph.2 (by omega) hrhB got2B eh
  obtain ⟨ST, nT⟩ := hT rt got3 chk2 g3 ob tb _ _ _ pt.1 pt.2 (by have := SH.le; omega) hrtB SH.gotB et
  refine cutS_join (g1 := g1) (g2 := g2) (rh := rh) (rt := rt) (useH := useH) (useT := useT) hpfx hN hB hg hx hre1
    hre2 ?_ ?_ ?_ look2 SH nH ST nT (gen_re_trans (gen_re_trans (gen_re_trans G1.1 G2.1) SH.gen) ST.gen)
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · cases useH with
    | false => exact Or.inl ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
    | true =>
      rcases hRh with c | ⟨c, c1, c2⟩
      · left
        rw [c]
        exact ⟨rfl, fun _ => rfl⟩
      · right
        rw [c]
        exact ⟨rfl, c1, c2, rfl⟩
  · cases useT with
    | false => exact Or.inl ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
    | true =>
      rcases hRt with c | ⟨c, c1, c2⟩
      · left
        rw [c]
        exact ⟨rfl, fun _ => rfl⟩
      · right
        rw [c]
        exact ⟨rfl, c1, c2, rfl⟩

/-! ## `softCutM` -/

set_option maxHeartbeats 1600000 in
/-- **`softCutM` has the spec.**  The registers of the need are distinct and below `B`, `B` is at most `re-gen`,
the source is no register of the need, and the registers of the table are at or above `B`. -/
theorem softCut_static (B : Nat) (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk) (g g' : Comp.Gen TM) (ops : List Pole) (tops : List (Nat × Nat × Need))
    (got' : SoftGot) (chk' : SoftChk),
    (flattenNeed ned).Nodup → (∀ r ∈ flattenNeed ned, r < B) → B ≤ g.re → src ∉ flattenNeed ned → 1 ≤ x →
    (∀ key v, got.lookup key = some v → B ≤ v) →
    softCutM sur k org src ned x node pre got chk g = some ((ops, tops, got', chk'), g') →
    CutS B org src x (flattenNeed ned) got g ops tops got' g' ∧ (ned = Need.none → ops = [] ∧ tops = [])
  | Need.none, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', _, _, _, _, _, hgot, hk => by
    have hk' := Option.some.inj hk
    cases hk'
    exact ⟨cutS_nil hgot, fun _ => ⟨rfl, rfl⟩⟩
  | Need.lax _ _ _ _, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', _, _, _, _, _, _, hk => by
    simp [softCutM, crashM] at hk
  | Need.this r, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', hN, hB, hg, hsrc, hx, hgot, hk => by
    rw [softCutM] at hk
    refine ⟨?_, fun h => by cases h⟩
    split at hk
    · have hk' := Option.some.inj hk
      cases hk'
      exact cutS_top node (Need.this r) hN hgot (fun _ _ _ _ h => by cases h)
    · have hne : src ≠ r := fun e => hsrc (by rw [e]; exact List.mem_singleton.2 rfl)
      rw [if_neg hne] at hk
      have hk' := Option.some.inj hk
      cases hk'
      exact cutS_mov hgot
  | Need.pair h t, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', hN, hB, hg, hsrc, hx, hgot, hk => by
    rw [softCutM_pair] at hk
    refine ⟨?_, fun h => by cases h⟩
    have hN' : (([] : List Nat) ++ (flattenNeed h ++ flattenNeed t)).Nodup := hN
    have hB' : ∀ r ∈ ([] : List Nat) ++ (flattenNeed h ++ flattenNeed t), r < B := hB
    have go : cutGoH sur k org [] h t src x node pre got chk g = some ((ops, tops, got', chk'), g') →
        CutS B org src x (flattenNeed (Need.pair h t)) got g ops tops got' g' := by
      intro hk
      unfold cutGoH at hk
      cases hh : softHalves node pre with
      | none => rw [hh] at hk; simp [crashM] at hk
      | some p =>
        obtain ⟨ph, pt⟩ := p
        rw [hh] at hk
        exact cutGo_static (pr := []) (Or.inl ⟨rfl, rfl⟩) hN' hB' hg hx hgot
          (fun s gt c g0 oa ta gt' c' g1 n p hg0 hs hgt e => by
            have R := softCut_static B sur k org h s (2 * x) n p gt c g0 g1 oa ta gt' c'
              (List.nodup_append.1 hN).1 (fun r hr => hB r (List.mem_append_left _ hr)) hg0
              (fun hm => by have := hB s (List.mem_append_left _ hm); omega) (by omega) hgt
              e
            exact ⟨R.1, fun hu => R.2 (Classical.not_not.1 (of_decide_eq_false hu))⟩)
          (fun s gt c g0 ob tb gt' c' g1 n p hg0 hs hgt e => by
            have R := softCut_static B sur k org t s (2 * x + 1) n p gt c g0 g1 ob tb gt' c'
              (List.nodup_append.1 hN).2.1 (fun r hr => hB r (List.mem_append_right _ hr)) hg0
              (fun hm => by have := hB s (List.mem_append_right _ hm); omega) (by omega) hgt
              e
            exact ⟨R.1, fun hu => R.2 (Classical.not_not.1 (of_decide_eq_false hu))⟩) hk
    split at hk
    · split at hk
      · simp [crashM] at hk
      · have hk' := Option.some.inj hk
        cases hk'
        exact cutS_top node (Need.pair h t) hN hgot (fun _ _ _ _ h => by cases h)
      · exact go hk
    · exact go hk
  | Need.both r h t, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', hN, hB, hg, hsrc, hx, hgot, hk => by
    rw [softCutM_both] at hk
    refine ⟨?_, fun h => by cases h⟩
    have hne : src ≠ r := fun e => hsrc (by rw [e]; exact List.mem_cons_self)
    simp only [if_neg hne] at hk
    have hN' : ([r] ++ (flattenNeed h ++ flattenNeed t)).Nodup := hN
    have hB' : ∀ r' ∈ [r] ++ (flattenNeed h ++ flattenNeed t), r' < B := hB
    have hNht : (flattenNeed h ++ flattenNeed t).Nodup := (List.nodup_append.1 hN').2.1
    have go : cutGoH sur k org [Pole.mov src r] h t src x node pre got chk g = some ((ops, tops, got', chk'), g') →
        CutS B org src x (flattenNeed (Need.both r h t)) got g ops tops got' g' := by
      intro hk
      unfold cutGoH at hk
      cases hh : softHalves node pre with
      | none => rw [hh] at hk; simp [crashM] at hk
      | some p =>
        obtain ⟨ph, pt⟩ := p
        rw [hh] at hk
        exact cutGo_static (pr := [r]) (Or.inr ⟨r, rfl, rfl⟩) hN' hB' hg hx hgot
          (fun s gt c g0 oa ta gt' c' g1 n p hg0 hs hgt e => by
            have R := softCut_static B sur k org h s (2 * x) n p gt c g0 g1 oa ta gt' c'
              (List.nodup_append.1 hNht).1
              (fun r' hr => hB' r' (List.mem_append_right _ (List.mem_append_left _ hr))) hg0
              (fun hm => by
                have := hB' s (List.mem_append_right _ (List.mem_append_left _ hm)); omega) (by omega) hgt
              e
            exact ⟨R.1, fun hu => R.2 (Classical.not_not.1 (of_decide_eq_false hu))⟩)
          (fun s gt c g0 ob tb gt' c' g1 n p hg0 hs hgt e => by
            have R := softCut_static B sur k org t s (2 * x + 1) n p gt c g0 g1 ob tb gt' c'
              (List.nodup_append.1 hNht).2.1
              (fun r' hr => hB' r' (List.mem_append_right _ (List.mem_append_right _ hr))) hg0
              (fun hm => by
                have := hB' s (List.mem_append_right _ (List.mem_append_right _ hm)); omega) (by omega) hgt
              e
            exact ⟨R.1, fun hu => R.2 (Classical.not_not.1 (of_decide_eq_false hu))⟩) hk
    split at hk
    · split at hk
      · simp [crashM] at hk
      · have hk' := Option.some.inj hk
        cases hk'
        exact cutS_top node (Need.both r h t) hN hgot (fun _ _ _ _ h => by cases h)
      · exact go hk
    · exact go hk

/-! ## The loop over the requests -/

/-- **The static spec of the cuts so far**: the ops define registers of the needs cut (`N`) or new ones
(`B ≤ d < g.re`), each once; every register of `N` is defined by an op or is of a top; the source of a top and
what an op reads are sources of requests (`S`) or defined by an (earlier) op; the registers of the table are
defined by the ops. -/
structure CutsS (B : Nat) (S : Nat → Prop) (N : List Nat) (g : Comp.Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got : SoftGot) : Prop where
  dst : ∀ d ∈ ops.filterMap aliasDst, d ∈ N ∨ (B ≤ d ∧ d < g.re)
  nd : (ops.filterMap aliasDst).Nodup
  cov : ∀ r ∈ N, r ∈ ops.filterMap aliasDst ∨ ∃ t ∈ tops, r ∈ flattenNeed t.2.2
  topr : ∀ t ∈ tops, ∀ r ∈ flattenNeed t.2.2, r ∈ N ∧ r ∉ ops.filterMap aliasDst
  topnd : (tops.flatMap fun t => flattenNeed t.2.2).Nodup
  tsrc : ∀ t ∈ tops, S t.2.1 ∨ (t.2.1 ∈ ops.filterMap aliasDst ∧ B ≤ t.2.1)
  rd : RdOK S ops
  tab : ∀ key v, got.lookup key = some v → v ∈ ops.filterMap aliasDst ∧ B ≤ v
  topk : ∀ t ∈ tops, ∀ a b c d, t.2.2 ≠ Need.lax a b c d

theorem cutsS_nil (B : Nat) (S : Nat → Prop) (g : Comp.Gen TM) : CutsS B S [] g [] [] [] :=
  ⟨fun d hd => absurd hd List.not_mem_nil, List.nodup_nil, fun r hr => absurd hr List.not_mem_nil,
    fun t ht => absurd ht List.not_mem_nil, List.nodup_nil, fun t ht => absurd ht List.not_mem_nil, trivial,
    fun key v h => by simp at h, fun t ht => absurd ht List.not_mem_nil⟩

set_option maxHeartbeats 1600000 in
/-- **The loop of `+soft-emit` over the requests has the spec.** -/
theorem softCuts_static (B : Nat) (S : Nat → Prop) (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (N : List Nat) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g : Comp.Gen TM)
      (r : (List Pole × List (Nat × Nat × Need)) × Comp.Gen TM),
    CutsS B S N g acc.1 acc.2 got → B ≤ g.re →
    (N ++ reqs.flatMap fun q => flattenNeed q.2.1).Nodup →
    (∀ x ∈ N ++ reqs.flatMap fun q => flattenNeed q.2.1, x < B) →
    (∀ q ∈ reqs, S q.1 ∧ q.1 ∉ flattenNeed q.2.1) →
    softCutsM axs sur k reqs got chk acc g = some r →
    (∃ got', CutsS B S (N ++ reqs.flatMap fun q => flattenNeed q.2.1) r.2 r.1.1 r.1.2 got') ∧
      g.re ≤ r.2.re ∧ r.2 = { g with re := r.2.re } := by
  intro reqs
  induction reqs with
  | nil =>
    intro N got chk acc g r hI hg _ _ _ h
    have h' : some (acc, g) = some r := h
    cases h'
    exact ⟨⟨got, by simpa using hI⟩, Nat.le_refl _, rfl⟩
  | cons q rest ih =>
    obtain ⟨src, ned, node, pre⟩ := q
    intro N got chk acc g r hI hg hN hB hS h
    obtain ⟨o, t, got1, chk1, g1, e1, h⟩ := softCutsM_cons h
    have hN' : ((N ++ flattenNeed ned) ++ rest.flatMap fun q => flattenNeed q.2.1).Nodup := by
      simpa [List.flatMap_cons, List.append_assoc] using hN
    have hB' : ∀ x ∈ (N ++ flattenNeed ned) ++ rest.flatMap fun q => flattenNeed q.2.1, x < B := by
      simpa [List.flatMap_cons, List.append_assoc] using hB
    have hNn : (N ++ flattenNeed ned).Nodup := (List.nodup_append.1 hN').1
    have hdis : ∀ a ∈ N, a ∉ flattenNeed ned := fun a ha hb =>
      (List.nodup_append.1 hNn).2.2 a ha a hb rfl
    have hBn : ∀ x ∈ flattenNeed ned, x < B := fun x hx =>
      hB' x (List.mem_append_left _ (List.mem_append_right _ hx))
    have hBN : ∀ x ∈ N, x < B := fun x hx => hB' x (List.mem_append_left _ (List.mem_append_left _ hx))
    obtain ⟨C, _⟩ := softCut_static B sur k _ ned src 1 node pre got chk g g1 o t got1 chk1
      (List.nodup_append.1 hNn).2.1 hBn hg (hS _ List.mem_cons_self).2 (Nat.le_refl 1)
      (fun key v hv => (hI.tab key v hv).2) e1
    have hre := C.le
    have cO : ∀ d ∈ o.filterMap aliasDst, (d ∈ flattenNeed ned ∧ d < B) ∨ (g.re ≤ d ∧ d < g1.re) := fun d hd =>
      (C.dst d hd).imp (fun c => ⟨c, hBn d c⟩) id
    have cA : ∀ d ∈ acc.1.filterMap aliasDst, (d ∈ N ∧ d < B) ∨ (B ≤ d ∧ d < g.re) := fun d hd =>
      (hI.dst d hd).imp (fun c => ⟨c, hBN d c⟩) id
    have hI1 : CutsS B S (N ++ flattenNeed ned) g1 (acc.1 ++ o) (acc.2 ++ t) got1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun t' ht' => (List.mem_append.1 ht').elim (hI.topk t') (C.topk t')⟩
      · intro d hd
        rw [List.filterMap_append] at hd
        rcases List.mem_append.1 hd with c | c
        · rcases cA d c with ⟨c, _⟩ | c
          · exact Or.inl (List.mem_append_left _ c)
          · exact Or.inr (by omega)
        · rcases cO d c with ⟨c, _⟩ | c
          · exact Or.inl (List.mem_append_right _ c)
          · exact Or.inr (by omega)
      · rw [List.filterMap_append]
        refine nodup_app hI.nd C.nd fun a ha hb => ?_
        rcases cA a ha with ⟨c, c'⟩ | c
        · rcases cO a hb with ⟨d, _⟩ | d
          · exact hdis a c d
          · omega
        · rcases cO a hb with ⟨_, d⟩ | d <;> omega
      · intro x hx
        rw [List.filterMap_append]
        rcases List.mem_append.1 hx with c | c
        · rcases hI.cov x c with c | ⟨t', ht', c⟩
          · exact Or.inl (List.mem_append_left _ c)
          · exact Or.inr ⟨t', List.mem_append_left _ ht', c⟩
        · rcases C.cov x c with c | ⟨t', ht', c⟩
          · exact Or.inl (List.mem_append_right _ c)
          · exact Or.inr ⟨t', List.mem_append_right _ ht', c⟩
      · intro t' ht' x hx
        rw [List.filterMap_append]
        rcases List.mem_append.1 ht' with ht' | ht'
        · obtain ⟨h1, h2⟩ := hI.topr t' ht' x hx
          refine ⟨List.mem_append_left _ h1, fun hd => ?_⟩
          rcases List.mem_append.1 hd with c | c
          · exact h2 c
          · have := hBN x h1
            rcases cO x c with ⟨d, _⟩ | d
            · exact hdis x h1 d
            · omega
        · obtain ⟨h1, h2⟩ := C.topr t' ht' x hx
          refine ⟨List.mem_append_right _ h1, fun hd => ?_⟩
          rcases List.mem_append.1 hd with c | c
          · have := hBn x h1
            rcases cA x c with ⟨d, _⟩ | d
            · exact hdis x d h1
            · omega
          · exact h2 c
      · rw [List.flatMap_append]
        refine nodup_app hI.topnd C.topnd fun a ha hb => ?_
        obtain ⟨t1, ht1, hat1⟩ := List.mem_flatMap.1 ha
        obtain ⟨t2, ht2, hat2⟩ := List.mem_flatMap.1 hb
        exact hdis a (hI.topr t1 ht1 a hat1).1 (C.topr t2 ht2 a hat2).1
      · intro t' ht'
        rw [List.filterMap_append]
        rcases List.mem_append.1 ht' with ht' | ht'
        · exact (hI.tsrc t' ht').imp id (fun c => ⟨List.mem_append_left _ c.1, c.2⟩)
        · rcases C.tsrc t' ht' with c | c | ⟨y, _, c⟩
          · exact Or.inl (by rw [c]; exact (hS _ List.mem_cons_self).1)
          · exact Or.inr ⟨List.mem_append_right _ c.1, c.2⟩
          · exact Or.inr ⟨List.mem_append_left _ (hI.tab _ _ c).1, (hI.tab _ _ c).2⟩
      · refine RdOK.append hI.rd (RdOK.mono (fun x hx => ?_) C.rd)
        rcases hx with c | ⟨y, _, c⟩
        · exact Or.inl (by rw [c]; exact (hS _ List.mem_cons_self).1)
        · exact Or.inr (hI.tab _ _ c).1
      · intro key v hv
        rw [List.filterMap_append]
        refine ⟨?_, C.gotB key v hv⟩
        rcases C.tab key v hv with c | c
        · exact List.mem_append_left _ (hI.tab key v c).1
        · exact List.mem_append_right _ c
    obtain ⟨⟨got', hF⟩, hle, hgen⟩ := ih (N ++ flattenNeed ned) got1 chk1 (acc.1 ++ o, acc.2 ++ t) g1 r hI1
      (by omega) hN' hB' (fun q hq => hS q (List.mem_cons_of_mem _ hq)) h
    refine ⟨⟨got', ?_⟩, by omega, gen_re_trans C.gen hgen⟩
    have e : N ++ List.flatMap (fun q => flattenNeed q.2.1) ((src, ned, node, pre) :: rest) =
        (N ++ flattenNeed ned) ++ rest.flatMap fun q => flattenNeed q.2.1 := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [e]
    exact hF

end Formalization.SkaModel.Total
