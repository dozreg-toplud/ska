import lemmas.Total.StartCache
import lemmas.Total.SccParts
import lemmas.Total.MonoThis

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cache at the start of a poke: `Whole` (track TOT, run twenty-one, task 3)

FIN's `naryOK_of_run_start` takes `hw : ∀ so ∈ l, Whole c0 so.1`: an SCC of the list is wholly in `nary.cache`
or wholly out of it.  This file proves it at the instance, at every state of the full model-level reach, for the
classes of the code table (`WholeX`), which the SCCs of every plan are.

The run of a poke compiles the SCCs of a plan in the order of the list and then cuts the cache to what was asked
(`pruneC` with `wanted`).  Three facts carry the proof:

* **`compileScc_all`**: where `+compile-scc-in` returns, every member of the SCC has a straight, and no straight
  is lost;
* **`wanted_src`**: under (L-ORDER) of the list (an ask of an SCC is a member of an SCC before it), a wanted bell
  is a root or a member of an SCC of the list ALL of whose members are wanted.  (The asks are `askedScc`, bells
  of `asksOf`; that is all the proof reads of them.)
* **`demandScc_whole`**, **`demandRun_whole`**: so a bell with a straight behind the cut had one before the run or
  is a member of an SCC that is wholly there.

`WholeX` is stated on `CReach` of the code table; the scan keeps it because a bell with code reaches only bells
with code, through entries that the scan keeps (`wholeX_scan`).

* **`sccArmX_whole`**, **`unaryArmX_whole`**: the two compile arms of the instance keep `WholeX` (an SCC of a plan
  is a class: `planX_cls`; (L-ORDER) of the plans with nothing in the cache: `planX_order`);
* **`InvXW`**: `InvXS` and `WholeX`; **`stepKeepsW`**, **`direKeepsW`**, **`fullKeepsW`**, **`fastKeepsW`**,
  **`reachI_invW`**: every state of the full model-level reach has it;
* **`startWhole`**, **`startWhole_plan`**: FIN's `Whole (cacheOf st.cache) so.1` at the SCC of any bell and at
  every SCC of a plan of the instance: the premise `hw` of `naryOK_of_run_start`.

Premises of the instance theorems: those of `haltsI` (`env.registerFast = registerFastN`, (SOFT-RET), `WalkPre`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## Tables -/

theorem isSome_or_l {α : Type} {x y : Option α} (h : x.isSome = true) : (x.or y).isSome = true := by
  cases x with
  | none => cases h
  | some v => rfl

theorem isSome_or_r {α : Type} {x y : Option α} (h : y.isSome = true) : (x.or y).isSome = true := by
  cases x with
  | none => exact h
  | some v => rfl

theorem isSome_or_elim {α : Type} {x y : Option α} (h : (x.or y).isSome = true) :
    x.isSome = true ∨ y.isSome = true := by
  cases x with
  | none => exact Or.inr h
  | some v => exact Or.inl rfl

theorem isSome_append_l {α : Type} (l r : Drv.Tbl α) (b : Bell) (h : (Drv.get l b).isSome = true) :
    (Drv.get (l ++ r) b).isSome = true := by
  rw [get_append]
  exact isSome_or_l h

theorem isSome_append_r {α : Type} (l r : Drv.Tbl α) (b : Bell) (h : (Drv.get r b).isSome = true) :
    (Drv.get (l ++ r) b).isSome = true := by
  rw [get_append]
  exact isSome_or_r h

theorem tap_isSome {α : Type} {m : M Bell α} {k : Bell} (h : (Drv.get (Treap.tap m) k).isSome = true) :
    (Treap.get m k).isSome = true := by
  cases hg : Drv.get (Treap.tap m) k with
  | none => rw [hg] at h; cases h
  | some v =>
    rw [(Treap.mem_tap _ k v).mp (tbl_get_mem _ k v hg)]
    rfl

theorem tbl_mem_isSome {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), (k, v) ∈ l → (Drv.get l k).isSome = true
  | [], _, _, h => by cases h
  | (k0, v0) :: l, k, v, h => by
    show (if k0 = k then some v0 else Drv.get l k).isSome = true
    by_cases e : k0 = k
    · rw [if_pos e]
      rfl
    · rw [if_neg e]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h).symm e
      · exact tbl_mem_isSome l k v h

theorem isSome_tap {α : Type} {m : M Bell α} {k : Bell} (h : (Treap.get m k).isSome = true) :
    (Drv.get (Treap.tap m) k).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact tbl_mem_isSome _ k v ((Treap.mem_tap _ k v).mpr hv)

/-! ## The driver gives every member of an SCC a straight and loses none -/

theorem finalOne_fin {T : Drv.Tab} {scc : List Bell} {keep : Bool} {x y : Drv.FinSt} {b : Bell}
    (h : Drv.finalOne T scc keep x b = some y) :
    y.2.2.1.nary = x.2.2.1.nary ∧ (Drv.get y.2.1 b).isSome = true ∧
      ∀ k, (Drv.get x.2.1 k).isSome = true → (Drv.get y.2.1 k).isSome = true := by
  unfold Drv.finalOne at h
  obtain ⟨⟨o, ml', c'⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, -⟩ := doneMember_inl hr
  refine ⟨e, ?_, fun k hk => ?_⟩
  · show (if b = b then some o.str else Drv.get x.2.1 b).isSome = true
    rw [if_pos rfl]
    rfl
  · show (if b = k then some o.str else Drv.get x.2.1 k).isSome = true
    split
    · rfl
    · exact hk

theorem finalFold_fin {T : Drv.Tab} {scc : List Bell} {keep : Bool} : ∀ (l : List Bell) (x y : Drv.FinSt),
    l.foldlM (Drv.finalOne T scc keep) x = some y →
    y.2.2.1.nary = x.2.2.1.nary ∧ (∀ k, (Drv.get x.2.1 k).isSome = true → (Drv.get y.2.1 k).isSome = true) ∧
      ∀ b, b ∈ l → (Drv.get y.2.1 b).isSome = true
  | [], x, y, h => by
    have e : some x = some y := h
    cases e
    exact ⟨rfl, fun _ h => h, fun _ hb => by cases hb⟩
  | b :: l, x, y, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨x1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e1, hb1, m1⟩ := finalOne_fin h1
    obtain ⟨e2, m2, a2⟩ := finalFold_fin l x1 y h2
    refine ⟨e2.trans e1, fun k hk => m2 k (m1 k hk), fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with e | hb'
    · rw [e]
      exact m2 _ hb1
    · exact a2 b' hb'

/-- **The final pass gives every member a straight and loses none.** -/
theorem final_all {T : Drv.Tab} {scc : List Bell} {keep : Bool} {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    {log : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (h : Drv.final T scc keep ml c log = some r) :
    (∀ b, b ∈ scc → (Drv.get r.2.1.nary b).isSome = true) ∧
      ∀ k, (Drv.get c.nary k).isSome = true → (Drv.get r.2.1.nary k).isSome = true := by
  unfold Drv.final at h
  obtain ⟨⟨ml', fin, c', log'⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, -, ha⟩ := finalFold_fin scc (ml, [], c, log) (ml', fin, c', log') hx
  have e' : c'.nary = c.nary := e
  refine ⟨fun b hb => ?_, fun k hk => ?_⟩
  · show (Drv.get (fin ++ c'.nary) b).isSome = true
    exact isSome_append_l _ _ _ (ha b hb)
  · show (Drv.get (fin ++ c'.nary) k).isSome = true
    rw [e']
    exact isSome_append_r _ _ _ hk

/-- **`+compile-scc-in`: where it returns, every member of the SCC has a straight, and no straight is lost.** -/
theorem compileScc_all {T : Drv.Tab} {n : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (h : Drv.compileScc T n scc order c log = some r) :
    (∀ b, b ∈ scc → (Drv.get r.2.1.nary b).isSome = true) ∧
      ∀ k, (Drv.get c.nary k).isSome = true → (Drv.get r.2.1.nary k).isSome = true := by
  unfold Drv.compileScc at h
  split at h
  · rename_i hall
    cases h
    exact ⟨fun b hb => List.all_eq_true.mp hall b hb, fun _ h => h⟩
  · split at h
    · exact final_all h
    · obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      have e1 : m.2.1.nary = c.nary :=
        foldlM_rel (P := fun a b : Drv.SwSt => b.2.1.nary = a.2.1.nary) (fun _ => rfl)
          (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ h => mayOne_nary h) order ([], c, log) m hm
      have e2 : x.2.1.nary = m.2.1.nary := sweepLoop_nary _ _ ([], m.2.1, m.2.2) x hx
      obtain ⟨h3, h4⟩ := final_all h
      rw [e2, e1] at h4
      exact ⟨h3, h4⟩

theorem compileAll_all {T : Drv.Tab} {n : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (r : Drv.Cache × List Drv.Ev), Drv.compileAll T n l c log = some r →
    (∀ so, so ∈ l → ∀ b, b ∈ so.1 → (Drv.get r.1.nary b).isSome = true) ∧
      ∀ k, (Drv.get c.nary k).isSome = true → (Drv.get r.1.nary k).isSome = true
  | [], c, log, r, h => by
    have e : some (c, log) = some r := h
    cases e
    exact ⟨fun _ h => (by cases h), fun _ h => h⟩
  | (scc, order) :: l, c, log, r, h => by
    rw [Drv.compileAll] at h
    obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, g1⟩ := compileScc_all h1
    obtain ⟨a2, g2⟩ := compileAll_all l _ _ _ h2
    refine ⟨fun so hso b hb => ?_, fun k hk => g2 k (g1 k hk)⟩
    rcases List.mem_cons.mp hso with e | hso
    · rw [e] at hb
      exact g2 b (a1 b hb)
    · exact a2 so hso b hb

theorem compileUnary_all {T : Drv.Tab} {n : Nat} {scc order : List Bell} {func : Bell} {c : Drv.Cache}
    {log : List Drv.Ev} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (h : Drv.compileUnary T n scc order func c log = some u) :
    (∀ b, b ∈ scc → (Drv.get u.2.1.nary b).isSome = true) ∧
      ∀ k, (Drv.get c.nary k).isSome = true → (Drv.get u.2.1.nary k).isSome = true := by
  unfold Drv.compileUnary at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact compileScc_all hr

/-! ## The asks of the list, and what is wanted -/

/-- **The asks of an SCC of the list are members of SCCs before it** (or satisfy `P`): the form of (L-ORDER) on
the list `compileAllD` records. -/
def SrcP : List (List Bell × List Bell) → (Bell → Prop) → Prop
  | [], _ => True
  | e :: es, P => (∀ x, x ∈ e.2 → P x) ∧ SrcP es (fun k => P k ∨ k ∈ e.1)

theorem srcP_cons (e : List Bell × List Bell) (es : List (List Bell × List Bell)) (P : Bell → Prop) :
    SrcP (e :: es) P ↔ (∀ x, x ∈ e.2 → P x) ∧ SrcP es (fun k => P k ∨ k ∈ e.1) := Iff.rfl

/-- **What `compileAllD` records, under (L-ORDER) of the list**: the asks of an SCC are members of SCCs before it,
and the SCCs recorded are those of the list. -/
theorem compileAllD_edges {T : Drv.Tab} {n : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (q : (Drv.Cache × List Drv.Ev) × List (List Bell × List Bell)) (P : Bell → Prop),
    ListOrder T l P → compileAllD T n l c log = some q →
    SrcP q.2 P ∧ (∀ e, e ∈ q.2 → ∃ so, so ∈ l ∧ e.1 = so.1) ∧ ∀ so, so ∈ l → ∃ e, e ∈ q.2 ∧ e.1 = so.1
  | [], c, log, q, P, _, h => by
    have e : some ((c, log), []) = some q := h
    cases e
    exact ⟨trivial, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | so :: l, c, log, q, P, ho, h => by
    have h' : ((Drv.compileScc T n so.1 so.2 c log).bind fun r =>
      (compileAllD T n l r.2.1 r.2.2).map fun q => (q.1, (so.1, askedScc T n so c) :: q.2)) = some q := h
    obtain ⟨r, hr, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨ho1, ho2⟩ := (listOrder_cons so l P).mp ho
    obtain ⟨s1, s2, s3⟩ := compileAllD_edges l _ _ q' _ ho2 hq'
    refine ⟨(srcP_cons _ _ _).mpr ⟨fun x hx => ?_, s1⟩, fun e he => ?_, fun so' hso' => ?_⟩
    · obtain ⟨m, nm, hm, hi, hk, hh, hs⟩ := asksOf_mem (List.mem_filter.mp hx).1
      exact ho1 m hm nm hi x hk hh hs
    · rcases List.mem_cons.mp he with e1 | he
      · exact ⟨so, List.mem_cons_self .., by rw [e1]⟩
      · obtain ⟨so', h1, h2⟩ := s2 e he
        exact ⟨so', List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.mp hso' with e1 | hso'
      · exact ⟨(so.1, askedScc T n so c), List.mem_cons_self .., by rw [e1]⟩
      · obtain ⟨e, h1, h2⟩ := s3 so' hso'
        exact ⟨e, List.mem_cons_of_mem _ h1, h2⟩

theorem wanted_cons (e : List Bell × List Bell) (es : List (List Bell × List Bell)) (roots : List Bell) :
    wanted (e :: es) roots = if e.1.any (fun m => decide (m ∈ wanted es roots))
      then e.1 ++ (e.2 ++ wanted es roots) else wanted es roots := rfl

theorem wanted_mono {x : Bell} {e : List Bell × List Bell} {es : List (List Bell × List Bell)} {roots : List Bell}
    (h : x ∈ wanted es roots) : x ∈ wanted (e :: es) roots := by
  rw [wanted_cons]
  split
  · exact List.mem_append_right _ (List.mem_append_right _ h)
  · exact h

theorem wanted_head {e : List Bell × List Bell} {es : List (List Bell × List Bell)} {roots : List Bell}
    (hany : e.1.any (fun m => decide (m ∈ wanted es roots)) = true) :
    ∀ k, k ∈ e.1 → k ∈ wanted (e :: es) roots := by
  intro k hk
  rw [wanted_cons, if_pos hany]
  exact List.mem_append_left _ hk

theorem wanted_any {a : Bell} {e : List Bell × List Bell} {es : List (List Bell × List Bell)} {roots : List Bell}
    (h1 : a ∈ e.1) (h2 : a ∈ wanted es roots) : e.1.any (fun m => decide (m ∈ wanted es roots)) = true :=
  List.any_eq_true.mpr ⟨a, h1, decide_eq_true h2⟩

theorem wanted_cases {a : Bell} {e : List Bell × List Bell} {es : List (List Bell × List Bell)} {roots : List Bell}
    (h : a ∈ wanted (e :: es) roots) :
    (e.1.any (fun m => decide (m ∈ wanted es roots)) = true ∧ (a ∈ e.1 ∨ a ∈ e.2)) ∨ a ∈ wanted es roots := by
  rw [wanted_cons] at h
  split at h
  · rename_i hany
    rcases List.mem_append.mp h with h | h
    · exact Or.inl ⟨hany, Or.inl h⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl ⟨hany, Or.inr h⟩
      · exact Or.inr h
  · exact Or.inr h

/-- **Where a wanted bell comes from**: it is a root, or (an ask satisfied outside the list,) or a member of an
SCC of the list all of whose members are wanted. -/
theorem wanted_src : ∀ (edges : List (List Bell × List Bell)) (P : Bell → Prop) (roots : List Bell),
    SrcP edges P → ∀ a, a ∈ wanted edges roots →
    a ∈ roots ∨ P a ∨ ∃ e, e ∈ edges ∧ a ∈ e.1 ∧ ∀ k, k ∈ e.1 → k ∈ wanted edges roots
  | [], _, _, _, _, h => Or.inl h
  | e :: es, P, roots, hs, a, h => by
    obtain ⟨hs1, hs2⟩ := (srcP_cons e es P).mp hs
    rcases wanted_cases h with ⟨hany, h1 | h1⟩ | h1
    · exact Or.inr (Or.inr ⟨e, List.mem_cons_self .., h1, wanted_head hany⟩)
    · exact Or.inr (Or.inl (hs1 a h1))
    · rcases wanted_src es (fun k => P k ∨ k ∈ e.1) roots hs2 a h1 with h2 | (h2 | h2) | ⟨e', he', ha', hk'⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨e, List.mem_cons_self .., h2, wanted_head (wanted_any h2 h1)⟩)
      · exact Or.inr (Or.inr ⟨e', List.mem_cons_of_mem _ he', ha', fun k hk => wanted_mono (hk' k hk)⟩)

/-- A root that is a member of an SCC of the list makes all its members wanted. -/
theorem wanted_root_edge {roots : List Bell} {x : Bell} (hx : x ∈ roots) :
    ∀ (edges : List (List Bell × List Bell)) (e : List Bell × List Bell), e ∈ edges → x ∈ e.1 →
    ∀ k, k ∈ e.1 → k ∈ wanted edges roots
  | [], _, he, _, _, _ => by cases he
  | e0 :: es, e, he, hxe, k, hk => by
    rcases List.mem_cons.mp he with e1 | he
    · rw [e1] at hxe hk
      exact wanted_head (wanted_any hxe (mem_wanted_roots hx es)) k hk
    · exact wanted_mono (wanted_root_edge hx es e he hxe k hk)

/-! ## The cache behind the cut -/

theorem pruneC_wanted {c0 c : Drv.Cache} {keep : List Bell} {a : Bell}
    (ha : (Drv.get (pruneC c0 c keep).nary a).isSome = true) (hc : ¬ (Drv.get c0.nary a).isSome = true) :
    a ∈ keep := by
  unfold pruneC at ha
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))] at ha
  split at ha
  · rename_i hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
    exact hp.resolve_left hc
  · cases ha

/-- **Behind `+compile-scc` with the cut, a bell with a straight had one before, or is a member of an SCC of the
list all of whose members have one.** -/
theorem demandScc_whole {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (ho : ListOrder T pl (fun _ => False))
    (hroots : ∀ x, x ∈ roots → ∃ so, so ∈ pl ∧ x ∈ so.1)
    (h : demandScc T n pl roots c = some u) {a : Bell} (ha : (Drv.get u.1.nary a).isSome = true) :
    (Drv.get c.nary a).isSome = true ∨
      ∃ so, so ∈ pl ∧ a ∈ so.1 ∧ ∀ k, k ∈ so.1 → (Drv.get u.1.nary k).isSome = true := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have hall : Drv.compileAll T n pl c [] = some q.1 := by
    rw [← compileAllD_fst, hq]
    rfl
  obtain ⟨hmem, -⟩ := compileAll_all pl c [] q.1 hall
  obtain ⟨hsrc, hed, hed'⟩ := compileAllD_edges pl c [] q _ ho hq
  have ha' : (Drv.get (pruneC c q.1.1 (wanted q.2 roots)).nary a).isSome = true := ha
  by_cases hc : (Drv.get c.nary a).isSome = true
  · exact Or.inl hc
  · right
    have hw : a ∈ wanted q.2 roots := pruneC_wanted ha' hc
    have key : ∀ e, e ∈ q.2 → a ∈ e.1 → (∀ k, k ∈ e.1 → k ∈ wanted q.2 roots) →
        ∃ so, so ∈ pl ∧ a ∈ so.1 ∧
          ∀ k, k ∈ so.1 → (Drv.get (pruneC c q.1.1 (wanted q.2 roots)).nary k).isSome = true := by
      intro e he hae hk
      obtain ⟨so, hso, e1⟩ := hed e he
      rw [e1] at hae hk
      refine ⟨so, hso, hae, fun k hkso => ?_⟩
      rw [pruneC_get_keep (hk k hkso)]
      exact hmem so hso k hkso
    rcases wanted_src q.2 _ roots hsrc a hw with h1 | h1 | ⟨e, he, hae, hk⟩
    · obtain ⟨so, hso, hx⟩ := hroots a h1
      obtain ⟨e, he, e1⟩ := hed' so hso
      rw [← e1] at hx
      exact key e he hx (wanted_root_edge h1 q.2 e he hx)
    · exact h1.elim
    · exact key e he hae hk

/-- **Behind `+compile-unary` with the cut, a bell with a straight had one before, or is a member of the SCC of
`func` or of an SCC of the list, all of whose members have one.** -/
theorem demandRun_whole {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell}
    {func : Bell} {c : Drv.Cache} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (ho : ListOrder T pl (fun _ => False)) (hcands : ∀ x, x ∈ cands → ∃ so, so ∈ pl ∧ x ∈ so.1)
    (h : demandRun T n pl cands scc order func c = some u) {a : Bell}
    (ha : (Drv.get u.2.1.nary a).isSome = true) :
    (Drv.get c.nary a).isSome = true ∨
      (a ∈ scc ∧ ∀ k, k ∈ scc → (Drv.get u.2.1.nary k).isSome = true) ∨
      ∃ so, so ∈ pl ∧ a ∈ so.1 ∧ ∀ k, k ∈ so.1 → (Drv.get u.2.1.nary k).isSome = true := by
  unfold demandRun at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.mp h
  have hall : Drv.compileAll T n pl c [] = some q.1 := by
    rw [← compileAllD_fst, hq]
    rfl
  obtain ⟨hmem, -⟩ := compileAll_all pl c [] q.1 hall
  obtain ⟨hsc, hgrow⟩ := compileUnary_all hu0
  obtain ⟨hsrc, hed, hed'⟩ := compileAllD_edges pl c [] q _ ho hq
  have ha' : (Drv.get (pruneC c u0.2.1
      (wanted q.2 (scc ++ askedU T n scc order func cands q.1.1))).nary a).isSome = true := ha
  by_cases hc : (Drv.get c.nary a).isSome = true
  · exact Or.inl hc
  · right
    have hw : a ∈ wanted q.2 (scc ++ askedU T n scc order func cands q.1.1) := pruneC_wanted ha' hc
    have key : ∀ e, e ∈ q.2 → a ∈ e.1 →
        (∀ k, k ∈ e.1 → k ∈ wanted q.2 (scc ++ askedU T n scc order func cands q.1.1)) →
        ∃ so, so ∈ pl ∧ a ∈ so.1 ∧ ∀ k, k ∈ so.1 → (Drv.get (pruneC c u0.2.1
          (wanted q.2 (scc ++ askedU T n scc order func cands q.1.1))).nary k).isSome = true := by
      intro e he hae hk
      obtain ⟨so, hso, e1⟩ := hed e he
      rw [e1] at hae hk
      refine ⟨so, hso, hae, fun k hkso => ?_⟩
      rw [pruneC_get_keep (hk k hkso)]
      exact hgrow k (hmem so hso k hkso)
    rcases wanted_src q.2 _ _ hsrc a hw with h1 | h1 | ⟨e, he, hae, hk⟩
    · rcases List.mem_append.mp h1 with h2 | h2
      · refine Or.inl ⟨h2, fun k hk => ?_⟩
        rw [pruneC_get_keep (mem_wanted_roots (List.mem_append_left _ hk) q.2)]
        exact hsc k hk
      · obtain ⟨so, hso, hx⟩ := hcands a (List.mem_filter.mp h2).1
        obtain ⟨e, he, e1⟩ := hed' so hso
        rw [← e1] at hx
        exact Or.inr (key e he hx (wanted_root_edge h1 q.2 e he hx))
    · exact h1.elim
    · exact Or.inr (key e he hae hk)

/-! ## The classes of the code table -/

/-- **`Whole` on the classes of the code table**: with a bell, `nary.cache` has every bell that it reaches and
that reaches it. -/
def WholeX (code : M Bell (VarEntry M)) (nary : M Bell (Straight TM)) : Prop :=
  ∀ a k, CReach code a k → CReach code k a → (Treap.get nary a).isSome = true → (Treap.get nary k).isSome = true

theorem wholeX_empty (code : M Bell (VarEntry M)) : WholeX code (Treap.empty : M Bell (Straight TM)) :=
  fun a k _ _ h => by simp [Treap.get_empty] at h

/-- **The scan keeps `WholeX`**: the code table grows and keeps its old entries, and a bell with code reaches only
bells with code. -/
theorem wholeX_scan {code code' : M Bell (VarEntry M)} {nary : M Bell (Straight TM)}
    (hold : ∀ b e, Treap.get code b = some e → Treap.get code' b = some e) (hin : CallsIn code)
    (hK : ∀ b s, Treap.get nary b = some s → ∃ e, Treap.get code b = some e) (hw : WholeX code nary) :
    WholeX code' nary := by
  have hdn : ∀ a c, CReach code' a c → (∃ e, Treap.get code a = some e) →
      CReach code a c ∧ ∃ e, Treap.get code c = some e := by
    intro a c h
    induction h with
    | refl => exact fun ha => ⟨CReach.refl _, ha⟩
    | step e _ ih =>
      intro ha
      obtain ⟨e0, he0⟩ := ha
      obtain ⟨e', ha', hc⟩ := e
      rw [hold _ e0 he0] at ha'
      cases ha'
      obtain ⟨h1, h2⟩ := ih (hin _ e0 _ he0 hc)
      exact ⟨CReach.step ⟨e0, he0, hc⟩ h1, h2⟩
  intro a k hak hka ha
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨g1, gk⟩ := hdn a k hak (hK a s hs)
  exact hw a k g1 (hdn k a hka gk).1 ha

theorem sccIs_whole {code : M Bell (VarEntry M)} {sc : Bell → List Bell} (hs : SccIs code sc) {x a k : Bell}
    (ha : a ∈ sc x) (hak : CReach code a k) (hka : CReach code k a) : k ∈ sc x := by
  obtain ⟨h1, h2⟩ := (hs.1 x a).mp ha
  exact (hs.1 x k).mpr ⟨h1.trans hak, hka.trans h2⟩

theorem get_writeBack {α : Type} (l : Drv.Tbl α) (m : M Bell α) (k : Bell) :
    Treap.get (writeBack l m) k = (Drv.get l k).or (Treap.get m k) := by
  unfold writeBack
  exact get_foldr_put m l k

/-! ## The plans of the instance -/

/-- (L-ORDER) of a plan of the instance, with nothing in the cache. -/
theorem planX_order {lib : Lib} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) (b : Bell) (P : Bell → Prop) :
    ListOrder (tabX sccFuelX L j sccs scc inl)
      (plan (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) (Treap.tap L.code).length b) P := by
  rw [tabX_eq hinl (sccX_sccT sccFuelX_ok hS hin hscc)]
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  unfold ordX tab0X
  rw [e]
  exact plan_order (askRank_scan hI hcov hs _ _) _ b (rkOf_le L.code b) P

/-- An SCC of a plan of the instance is the class of a bell. -/
theorem planX_cls {T : Drv.Tab} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    (n : Nat) (b : Bell) :
    ∀ so, so ∈ plan T (ordX sccFuelX L j sccs scc) n b → ∃ k, so.1 = sccX sccFuelX L sccs scc k := by
  intro so hso
  obtain ⟨k, -, rfl⟩ := plan_mem (T := T) (S := ordX sccFuelX L j sccs scc) (Q := fun _ => True)
    (fun _ _ _ _ => trivial) n b trivial so hso
  exact ⟨k, rfl⟩

/-! ## The two compile arms keep `WholeX` -/

/-- **`+compile-scc` of the instance keeps `WholeX`.** -/
theorem sccArmX_whole {lib : Lib} {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {b : Bell} {fC : UnaFuel M R} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b x ∧ CReach L.code x b)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) {h : H}
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)} (hu : sccArmX sccFuelX fC scc L j h c = some u) :
    WholeX L.code u.2.nary := by
  unfold sccArmX at hu
  cases hh : (tapKeys scc).head? with
  | none =>
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact hw
  | some func =>
    have hfm : func ∈ tapKeys scc := List.mem_of_mem_head? hh
    obtain ⟨hf1, hf2⟩ := (hscc func).mp ((has_iff scc func).mpr ((mem_tapKeys scc func).mp hfm))
    have hscc' : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func := fun x => by
      rw [hscc x]
      exact ⟨fun h => ⟨hf2.trans h.1, h.2.trans hf1⟩, fun h => ⟨hf1.trans h.1, h.2.trans hf2⟩⟩
    have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc'
    have ef : sccX sccFuelX L c.sccs scc func = tapKeys scc := by simp [sccX, hfm]
    simp only [hh] at hu
    obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw'
    have hroots : ∀ x, x ∈ tapKeys scc → ∃ so, so ∈ plan (tabX sccFuelX L j c.sccs scc c.rest.inl)
        (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length func ∧ x ∈ so.1 := fun x hx =>
      ⟨ordX sccFuelX L j c.sccs scc func, plan_last _ _ _ func, by
        show x ∈ sccX sccFuelX L c.sccs scc func
        rw [ef]
        exact hx⟩
    intro a k hak hka ha
    have ha0 : (Treap.get (writeBack w.1.nary c.nary) a).isSome = true := ha
    rw [get_writeBack] at ha0
    show (Treap.get (writeBack w.1.nary c.nary) k).isSome = true
    rw [get_writeBack]
    rcases isSome_or_elim ha0 with h1 | h1
    · rcases demandScc_whole (planX_order hI hcov hin hS hscc' hinl func _) hroots hw' h1 with
        h2 | ⟨so, hso, haso, hk⟩
      · exact isSome_or_r (hw a k hak hka (tap_isSome h2))
      · obtain ⟨x, ex⟩ := planX_cls _ func so hso
        rw [ex] at haso
        refine isSome_or_l (hk k ?_)
        rw [ex]
        exact sccIs_whole hs haso hak hka
    · exact isSome_or_r (hw a k hak hka h1)

/-- **`+compile-unary` of the instance keeps `WholeX`.** -/
theorem unaryArmX_whole {lib : Lib} {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {func : Bell} {fU : UnaFuel M R} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX fU func scc L j h c = some u) : WholeX L.code u.2.nary := by
  have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  unfold unaryArmX at hu
  obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw'
  have ho : ListOrder (tabX sccFuelX L j c.sccs scc c.rest.inl)
      (planU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length
        func) (fun _ => False) := by
    unfold planU
    exact listOrder_flatMap _ _ (fun k _ P => planX_order hI hcov hin hS hscc hinl k P) _
  have hcands : ∀ x, x ∈ asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
        asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func) →
      ∃ so, so ∈ planU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
        (Treap.tap L.code).length func ∧ x ∈ so.1 := by
    intro x hx
    refine ⟨ordX sccFuelX L j c.sccs scc x, ?_, sccIs_self hs x⟩
    unfold planU
    exact List.mem_flatMap.mpr ⟨x, hx, plan_last _ _ _ x⟩
  intro a k hak hka ha
  have ha0 : (Treap.get (writeBack w.2.1.nary c.nary) a).isSome = true := ha
  rw [get_writeBack] at ha0
  show (Treap.get (writeBack w.2.1.nary c.nary) k).isSome = true
  rw [get_writeBack]
  rcases isSome_or_elim ha0 with h1 | h1
  · rcases demandRun_whole ho hcands hw' h1 with h2 | ⟨h2, hk⟩ | ⟨so, hso, haso, hk⟩
    · exact isSome_or_r (hw a k hak hka (tap_isSome h2))
    · refine isSome_or_l (hk k ?_)
      obtain ⟨g1, g2⟩ := (hscc a).mp ((has_iff scc a).mpr ((mem_tapKeys scc a).mp h2))
      exact (mem_tapKeys scc k).mpr ((has_iff scc k).mp ((hscc k).mpr ⟨g1.trans hak, hka.trans g2⟩))
    · have hso2 := hso
      unfold planU at hso2
      obtain ⟨x, -, hso'⟩ := List.mem_flatMap.mp hso2
      obtain ⟨y, ey⟩ := planX_cls _ x so hso'
      rw [ey] at haso
      refine isSome_or_l (hk k ?_)
      rw [ey]
      exact sccIs_whole hs haso hak hka
  · exact isSome_or_r (hw a k hak hka h1)

/-! ## (SURE-DOM) through the two compile arms (run twenty-five) -/

/-- A run of the driver keeps (SURE-DOM). -/
theorem compileAll_sureDom {T : Drv.Tab} {n : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (c' : Drv.Cache) (log' : List Drv.Ev), (∀ so ∈ l, ∀ b ∈ so.2, b ∈ so.1) →
    Drv.compileAll T n l c log = some (c', log') → SureDom c → SureDom c'
  | [], c, log, c', log', _, h, hd => by
    simp only [Drv.compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hd
  | (scc, order) :: l, c, log, c', log', hord, h, hd => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    exact compileAll_sureDom l c1 log1 c' log' (fun so hso => hord so (List.mem_cons_of_mem _ hso)) h2
      (compileScc_sureDom (hord (scc, order) List.mem_cons_self) h1 hd)

/-- The cut keeps (SURE-DOM). -/
theorem pruneC_sureDom {c0 c : Drv.Cache} (keep : List Bell) (h0 : SureDom c0) (h : SureDom c) :
    SureDom (pruneC c0 c keep) := by
  intro b hb
  unfold pruneC at hb ⊢
  rw [get_filter_key (fun b => (Drv.get c0.sure b).isSome || decide (b ∈ keep))] at hb
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))]
  split at hb
  · rename_i hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
    have hq : ((Drv.get c0.nary b).isSome || decide (b ∈ keep)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hp.imp (h0 b) id
    rw [if_pos hq]
    exact h b hb
  · cases hb

theorem demandScc_dom {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (hord : ∀ so ∈ pl, ∀ b ∈ so.2, b ∈ so.1)
    (h : demandScc T n pl roots c = some u) (hd : SureDom c) : SureDom u.1 := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have e := compileAllD_fst T n pl c []
  rw [hq] at e
  exact pruneC_sureDom _ hd (compileAll_sureDom pl c [] q.1.1 q.1.2 hord e.symm hd)

theorem demandRun_dom {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell}
    {func : Bell} {c : Drv.Cache} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (hord : ∀ so ∈ pl, ∀ b ∈ so.2, b ∈ so.1) (hord2 : ∀ b ∈ order, b ∈ scc)
    (h : demandRun T n pl cands scc order func c = some u) (hd : SureDom c) : SureDom u.2.1 := by
  unfold demandRun at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have e := compileAllD_fst T n pl c []
  rw [hq] at e
  have h1 := compileAll_sureDom pl c [] q.1.1 q.1.2 hord e.symm hd
  unfold Drv.compileUnary at hv
  obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨nm, -, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact pruneC_sureDom _ hd (compileScc_sureDom hord2 hr h1)

/-- The write-back of a table with (SURE-DOM) into a cache with (SURE-DOM). -/
theorem sureDom_writeBack {c : PokeM.Cache M TM (CRX M)} {w : Drv.Cache} (h0 : SureDom (cacheOf c))
    (hw : SureDom w) :
    SureDom ⟨Treap.tap (writeBack w.nary c.nary), Treap.tap (writeBack w.sure c.rest.sure)⟩ := by
  intro b hb
  have hb' : (Treap.get (writeBack w.sure c.rest.sure) b).isSome = true := tap_isSome hb
  rw [get_writeBack] at hb'
  refine isSome_tap ?_
  rw [get_writeBack]
  rcases isSome_or_elim hb' with h1 | h1
  · exact isSome_or_l (hw b h1)
  · exact isSome_or_r (tap_isSome (h0 b (isSome_tap h1)))

/-- The second order of an SCC of a plan of the instance holds members only. -/
theorem planX_ord {T : Drv.Tab} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    (n : Nat) (b : Bell) :
    ∀ so, so ∈ plan T (ordX sccFuelX L j sccs scc) n b → ∀ x ∈ so.2, x ∈ so.1 := by
  intro so hso x hx
  obtain ⟨k, -, rfl⟩ := plan_mem (T := T) (S := ordX sccFuelX L j sccs scc) (Q := fun _ => True)
    (fun _ _ _ _ => trivial) n b trivial so hso
  exact (sccOrd_mem _ _ k x).mp hx

/-- **`+compile-scc` of the instance keeps (SURE-DOM).** -/
theorem sccArmX_dom {fC : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} {h : H} {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hd : SureDom (cacheOf c)) (hu : sccArmX sccFuelX fC scc L j h c = some u) : SureDom (cacheOf u.2) := by
  unfold sccArmX at hu
  cases hh : (tapKeys scc).head? with
  | none =>
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact hd
  | some func =>
    simp only [hh] at hu
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw
    exact sureDom_writeBack hd (demandScc_dom (planX_ord _ func) hw hd)

/-- **`+compile-unary` of the instance keeps (SURE-DOM)**, at a `func` of the SCC handed. -/
theorem unaryArmX_dom {fU : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit} {func : Bell}
    {c : PokeM.Cache M TM (CRX M)} {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)} (hfm : func ∈ tapKeys scc)
    (hd : SureDom (cacheOf c)) (hu : unaryArmX sccFuelX fU func scc L j h c = some u) :
    SureDom (cacheOf u.2) := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw
  refine sureDom_writeBack hd (demandRun_dom (fun so hso => ?_) (fun b hb => ?_) hw hd)
  · unfold planU at hso
    obtain ⟨k, -, hso⟩ := List.mem_flatMap.mp hso
    exact planX_ord _ k so hso
  · have hb' := (sccOrd_mem _ _ func b).mp hb
    have e : sccX sccFuelX L c.sccs scc func = tapKeys scc := by simp [sccX, hfm]
    rw [e] at hb'
    exact hb'

/-! ## The invariant -/

/-- **The invariant with `Whole`**: `InvXS`, and `nary.cache` holds whole classes of the code table. -/
structure InvXW (lib : Lib) (RG : R → Prop) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvXS lib RG st
  whole : WholeX st.long.code st.cache.nary
  /-- (SURE-DOM), run twenty-five: a bell with a sure need in `sure.cache` has a straight in `nary.cache` -/
  dom : SureDom (cacheOf st.cache)
  /-- run twenty-five (track OPT's clause `one`): a straight of `mono.cache` takes the whole subject, in one
  argument (`MonoThis.lean`) -/
  one : ∀ b s, Treap.get st.cache.mono b = some s → s.need = NeedOrd.this ∧ s.nargs = 1

theorem invXW_empty (lib : Lib) {RG : R → Prop} {reg : R} (hR : RG reg) (hot : H) :
    InvXW lib RG (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty⟩⟩⟩ : CSt M TM (JX M R) H (CRX M)) where
  inv := invXS_empty lib hR hot
  whole := wholeX_empty _
  dom := fun b hb => by
    have := tap_isSome hb
    simp [Treap.get_empty] at this
  one := fun b s h => by simp [Treap.get_empty] at h

/-- **FIN's `Whole` of the cache of the driver at a state with `InvXW`**, at the SCC of any bell. -/
theorem whole_of {lib : Lib} {RG : R → Prop} {st : CSt M TM (JX M R) H (CRX M)}
    (hI : InvXW (M := M) (H := H) lib RG st) {sc : Bell → List Bell} (hs : SccIs st.long.code sc) (b : Bell) :
    Drv.Whole (cacheOf st.cache) (sc b) := by
  intro a ha h k hk
  obtain ⟨a1, a2⟩ := (hs.1 b a).mp ha
  obtain ⟨k1, k2⟩ := (hs.1 b k).mp hk
  exact isSome_tap (hI.whole a k (a2.trans k1) (k2.trans a1) (tap_isSome h))

/-- **The compile step of a poke keeps (SURE-DOM) when it returns.** -/
theorem stepKeepsDom {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXW (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    SureDom (cacheOf p.2.cache) := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show SureDom (cacheOf p0.2)
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv.inv
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hd1 : SureDom (cacheOf ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) := hI.dom
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hI.dom
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hfm : b ∈ tapKeys q.1 :=
        (mem_tapKeys q.1 b).mpr ((has_iff q.1 b).mp ((hscc b).mpr ⟨CReach.refl _, CReach.refl _⟩))
      exact unaryArmX_dom (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hfm hd1 hu
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hI.dom
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      exact sccArmX_dom (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hd1 hu

/-- **The compile step of a poke keeps the clause `one`**: `+compiled-mono` puts the straight of `+compile-unary`
(`unaryArmX_this`) and nothing else into `mono.cache`; `+compiled-nary` does not write there. -/
theorem stepKeepsOne {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXW (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    ∀ k s, Treap.get p.2.cache.mono k = some s → s.need = NeedOrd.this ∧ s.nargs = 1 := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show ∀ k s, Treap.get p0.2.mono k = some s → s.need = NeedOrd.this ∧ s.nargs = 1
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hI.one
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have ht := unaryArmX_this hu
      unfold unaryArmX at hu
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
      intro k s hk
      simp only [Treap.get_put] at hk
      split at hk
      · cases hk
        exact ht
      · exact hI.one k s hk
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hI.one
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      unfold sccArmX at hu
      split at hu
      · cases hu
        exact hI.one
      · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
        exact hI.one

/-- **The compile step of a poke keeps `InvXW` when it returns.** -/
theorem stepKeepsW {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXW (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    InvXW lib RG p.2 := by
  refine ⟨stepKeepsS hA hsoft ho opt hI.inv h, ?_, stepKeepsDom hA opt hI h, stepKeepsOne hA opt hI h⟩
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show WholeX st.long.code p0.2.nary
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv.inv
  have hB := hJ.scan.invB
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hI.whole
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hbc := (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      exact unaryArmX_whole (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hS' hcls hJ.inl hI.whole hu
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hI.whole
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ := sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      have hbc : ∃ e, Treap.get st.long.code b = some e := by
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      exact sccArmX_whole (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hS' hcls hJ.inl hI.whole hu

/-- **A `%dire` poke keeps `InvXW` when it returns.** -/
theorem direKeepsW {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib} {RG : R → Prop}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXW (M := M) (H := H) lib RG st) {b : Bell} {m : Bool}
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.dire b m) = some (out, st')) : InvXW lib RG st' := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  exact stepKeepsW hA hsoft ho opt hI hp1

/-- **A `%full` poke keeps `InvXW` when it returns.** -/
theorem fullKeepsW (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {RG : R → Prop} (hfast : FastOK env RG) (hX : RegsOK RG X) (hsoft : SoftRetX M R lib sccFuelX)
    (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {s f : Noun} (hI : InvXW (M := M) (H := H) lib RG st)
    {out : Prod TM} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF (armsXC A0 env jet fold frozen X) opt st (Ovum.full s f) = some (out, st'))
    (hA : StepArms (armsXC A0 env jet fold frozen X)) : InvXW lib RG st' := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hk' : scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f st.long st.jets st.hot
      = some r := hk
  have hJ := hI.inv.inv.inv.inv
  obtain ⟨-, -, -, -, -, hold, -, -⟩ := scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hJ.flags hk'
  have hI1 : InvXW lib RG ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) :=
    ⟨⟨scanKeepsD A0 hfast hX hI.inv.inv hk, hI.inv.sure⟩,
      wholeX_scan hold hJ.callsIn hI.inv.inv.naryK hI.whole, hI.dom, hI.one⟩
  split at hp
  · cases hp
    exact hI1
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    exact stepKeepsW hA hsoft ho opt hI1 hp1

/-- **A `%fast` poke keeps `InvXW lib RGN` when it returns**: the cache is kept or dropped. -/
theorem fastKeepsW (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXW (M := M) (H := H) lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXW lib RGN st' := by
  have h0 := fastKeepsS Ar hA opt hI.inv hp
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  refine ⟨h0, ?_, ?_, ?_⟩
  · show WholeX st.long.code q.2.nary
    rcases hc with e | e
    · rw [e]
      exact hI.whole
    · rw [e]
      exact fun a k _ _ h => by simp [dropCache, Treap.get_empty] at h
  · show SureDom (cacheOf q.2)
    rcases hc with e | e
    · rw [e]
      exact hI.dom
    · rw [e]
      intro b hb
      have := tap_isSome hb
      simp [dropCache, Treap.get_empty] at this
  · show ∀ b s, Treap.get q.2.mono b = some s → s.need = NeedOrd.this ∧ s.nargs = 1
    rcases hc with e | e
    · rw [e]
      exact hI.one
    · rw [e]
      intro b s h
      simp [dropCache, Treap.get_empty] at h

/-! ## The instance, and the full model-level reach -/

/-- **The two pokes that the interpreter issues keep `InvXW lib RGN`** on the instance. -/
theorem pokeKeepsWI (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre)
    (opt : Straight TM → Option (Straight TM)) :
    PokeKeeps (pokeSF (armsI A0 env fold frozen) opt) (InvXW (M := M) (H := H) lib RGN) where
  dire := fun _ _ _ _ _ hI hp =>
    direKeepsW (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft) opt hI hp
  full := fun _ _ _ _ _ hI hp =>
    fullKeepsW _ (fastOK_N hrf) regsOK_N hsoft (optInvX_of_walkPre hW hsoft) opt hI hp
      (stepArms_I A0 env fold frozen)

/-- **Every state of the full model-level reach has `InvXW lib RGN`.** -/
theorem reachI_invW (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st) : InvXW lib RGN st :=
  reachI_keeps lib (pokeKeepsWI A0 hrf hsoft hW _)
    (fun _ _ _ _ _ hI hp => fastKeepsW (armsI A0 env fold frozen) rfl _ hI hp)
    (invXW_empty lib (rgN_empty (A 0)) hot) h

/-- **The premise `hw` of FIN's `naryOK_of_run_start` at the instance**: at every state of the full model-level
reach, the SCC of any bell (any `sc` that gives the classes of the code table) is wholly in the cache that a
poke hands to the driver, or wholly out of it. -/
theorem startWhole (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st)
    {sc : Bell → List Bell} (hs : SccIs st.long.code sc) (b : Bell) : Drv.Whole (cacheOf st.cache) (sc b) :=
  whole_of (reachI_invW A0 hrf hsoft hW hot h) hs b

/-- **The same at every SCC of a plan of the instance**, in the form `∀ so ∈ l, Whole c0 so.1` that FIN's theorem
takes: `scc` is the class of `func` (what `+scc-of` hands the compile). -/
theorem startWhole_plan (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachI lib (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (emptyN hot) st)
    {scc : M Bell Unit} {func : Bell} {sccs : M Bell (M Bell Unit)} (hS : SccsOK st.long.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach st.long.code func x ∧ CReach st.long.code x func)
    (T : Drv.Tab) (n : Nat) (b : Bell) :
    ∀ so, so ∈ plan T (ordX sccFuelX st.long st.jets sccs scc) n b → Drv.Whole (cacheOf st.cache) so.1 := by
  intro so hso
  have hI := reachI_invW A0 hrf hsoft hW hot h
  obtain ⟨k, ek⟩ := planX_cls n b so hso
  rw [ek]
  exact whole_of hI (sccX_is sccFuelX_ok hS hI.inv.inv.inv.inv.callsIn hscc) k

end Formalization.SkaModel.Total
