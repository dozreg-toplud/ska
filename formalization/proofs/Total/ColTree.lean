import proofs.Total.ColLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The collapsed shape is above every entry and answers its looks

`shapeCol_cover`: when `+shape-collapse` returns the shape `P` for a lazy need under (NORM) and (LOOK0), then for the
sure need of the `next` and of every entry: the need is under `P` (`LeO`), and `P` answers every look that the
cape does not know (`InO`).  These are the clauses C1 and C2 of `cover_of` (`ColLook.lean`).

The way of the proof is the way of the Hoon:

* `+ways-to-inter1` (`waysToI1_cover`): an entry with no way left is united into its node (`leO_uni`, the union
  of the looks); an entry with a way goes to the side of the fork that its way begins with, less that step, and
  the forks that hold entries are all walked (`waysScan_cover`); so every entry is under SOME node of the tree;
* `+inter1-to-inter2` (`i12_cover`): `+look-ord` at a node is above the node's shape and answers the looks that
  the cape does not know (`lookFold_in`, `lokLess_mem`);
* `+inter2-orig` and `+lax-out`: `orig_cover`, `leO_laxOut` of `ColCover.lean`, and `inO_mono`.

The fixed point of `+inter2-collapse` is not read: the product of `+inter2-orig` is above every node for any `fix`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

set_option linter.unusedSectionVars false

section Tree

variable {S : Type} [HoonSet S]

/-! ## 1. The map `kid` -/

theorem kidHas_iff (kid : WayKid S) (f : Nat) : kidHas kid f = true ↔ ∃ x ∈ kid, x.1 = f := by
  unfold kidHas
  simp [List.any_eq_true]

theorem kidGut_mem_has {kid : WayKid S} {f : Nat} {x : WayEnt S}
    (h : x ∈ (kidGut kid f).1 ∨ x ∈ (kidGut kid f).2) : kidHas kid f = true := by
  unfold kidGut at h
  cases hf : kid.find? (fun x => x.1 == f) with
  | none => rw [hf] at h; rcases h with h | h <;> cases h
  | some z =>
    have hz : (z.1 == f) = true := List.find?_some (p := fun x : Nat × List (WayEnt S) × List (WayEnt S) => x.1 == f) hf
    exact (kidHas_iff kid f).2 ⟨z, List.mem_of_find?_eq_some hf, beq_iff_eq.1 hz⟩

theorem find_map_put (f g : Nat) (v : List (WayEnt S) × List (WayEnt S)) : ∀ kid : WayKid S,
    (kid.map (fun x => if x.1 == f then (f, v) else x)).find? (fun x => x.1 == g) =
      (kid.find? (fun x => x.1 == g)).map (fun x => if x.1 == f then (f, v) else x)
  | [] => rfl
  | x :: r => by
    have hk : (if x.1 == f then (f, v) else x).1 = x.1 := by
      split
      · rename_i c; exact (beq_iff_eq.1 c).symm
      · rfl
    rw [List.map_cons, List.find?_cons, List.find?_cons, hk]
    cases hx : (x.1 == g)
    · exact find_map_put f g v r
    · rfl

theorem kidGut_put_same (kid : WayKid S) (f : Nat) (v : List (WayEnt S) × List (WayEnt S)) :
    kidGut (kidPut kid f v) f = v := by
  by_cases c : kidHas kid f = true
  · obtain ⟨x, hx, e⟩ := (kidHas_iff kid f).1 c
    unfold kidGut kidPut
    rw [ite_eq_left c, find_map_put]
    cases hf : kid.find? (fun x => x.1 == f) with
    | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp [e])
    | some z =>
      have hz : (z.1 == f) = true := List.find?_some (p := fun x : Nat × List (WayEnt S) × List (WayEnt S) => x.1 == f) hf
      simp [beq_iff_eq.1 hz]
  · unfold kidGut kidPut
    rw [ite_eq_right c]
    simp [List.find?_cons]

theorem kidGut_put_other (kid : WayKid S) {f g : Nat} (hne : g ≠ f) (v : List (WayEnt S) × List (WayEnt S)) :
    kidGut (kidPut kid f v) g = kidGut kid g := by
  by_cases c : kidHas kid f = true
  · unfold kidGut kidPut
    rw [ite_eq_left c, find_map_put]
    cases hf : kid.find? (fun x => x.1 == g) with
    | none => rfl
    | some z =>
      have hz0 : (z.1 == g) = true := List.find?_some (p := fun x : Nat × List (WayEnt S) × List (WayEnt S) => x.1 == g) hf
      have hz : z.1 = g := beq_iff_eq.1 hz0
      have hzf : ¬ z.1 = f := by rw [hz]; exact hne
      simp [hzf]
  · unfold kidGut kidPut
    rw [ite_eq_right c]
    have hfg : (f == g) = false := by simp [Ne.symm hne]
    simp [List.find?_cons, hfg]

theorem kidHas_put (kid : WayKid S) (f g : Nat) (v : List (WayEnt S) × List (WayEnt S)) :
    kidHas (kidPut kid f v) g = true → g = f ∨ kidHas kid g = true := by
  intro h
  obtain ⟨x, hx, e⟩ := (kidHas_iff _ g).1 h
  by_cases c : kidHas kid f = true
  · unfold kidPut at hx
    rw [ite_eq_left c] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    by_cases cz : (z.1 == f) = true
    · rw [ite_eq_left cz] at e; exact Or.inl e.symm
    · rw [ite_eq_right cz] at e; exact Or.inr ((kidHas_iff kid g).2 ⟨z, hz, e⟩)
  · unfold kidPut at hx
    rw [ite_eq_right c] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl e.symm
    · exact Or.inr ((kidHas_iff kid g).2 ⟨x, hx, e⟩)

/-! ## 2. `+ways-to-inter1` -/

/-- What the trap of `+ways-to-inter1` does with its entries. -/
structure ScanCover (ents : List (WayEnt S)) (ned : NeedOrd) (lok : S) (kid : WayKid S)
    (R : NeedOrd × S × List Nat × WayKid S) : Prop where
  root : LeO ned R.1 ∧ ∀ a ∈ HoonSet.toList lok, a ∈ HoonSet.toList R.2.1
  has : ∀ f, kidHas R.2.2.2 f = true → f ∈ R.2.2.1
  keep : ∀ f x, (x ∈ (kidGut kid f).1 → x ∈ (kidGut R.2.2.2 f).1) ∧ (x ∈ (kidGut kid f).2 → x ∈ (kidGut R.2.2.2 f).2)
  here : ∀ e ∈ ents, e.1 = [] → LeO e.2.1 R.1 ∧ ∀ a ∈ HoonSet.toList e.2.2, a ∈ HoonSet.toList R.2.1
  yes : ∀ e ∈ ents, ∀ f tw, e.1 = (f, true) :: tw → (tw, e.2.1, e.2.2) ∈ (kidGut R.2.2.2 f).1
  no : ∀ e ∈ ents, ∀ f tw, e.1 = (f, false) :: tw → (tw, e.2.1, e.2.2) ∈ (kidGut R.2.2.2 f).2

theorem waysScan_cover : ∀ (ents : List (WayEnt S)) (ned : NeedOrd) (lok : S) (ord : List Nat) (kid : WayKid S),
    (∀ e ∈ ents, NormO e.2.1) → NormO ned → (∀ f, kidHas kid f = true → f ∈ ord) →
    ScanCover ents ned lok kid (waysScan ents ned lok ord kid)
  | [], ned, lok, ord, kid, _, _, hk =>
    { root := ⟨leO_refl _, fun a h => h⟩
      has := hk
      keep := fun f x => ⟨fun h => h, fun h => h⟩
      here := fun e h => absurd h List.not_mem_nil
      yes := fun e h => absurd h List.not_mem_nil
      no := fun e h => absurd h List.not_mem_nil }
  | (way, eNed, eLok) :: rest, ned, lok, ord, kid, he, hn, hk => by
    have h1 : NormO eNed := he _ List.mem_cons_self
    have hr : ∀ e ∈ rest, NormO e.2.1 := fun e h => he e (List.mem_cons_of_mem _ h)
    cases way with
    | nil =>
      have hu := leO_uni eNed ned h1 hn
      have ih := waysScan_cover rest (uniOrd eNed ned) (HoonSet.uni lok eLok) ord kid hr hu.1.2.2 hk
      exact
        { root := ⟨leO_trans hu.1.2.1 ih.root.1, fun a h => ih.root.2 a ((HoonSet.mem_uni _ _ _).2 (Or.inl h))⟩
          has := ih.has
          keep := ih.keep
          here := fun e h hw => by
            rcases List.mem_cons.1 h with rfl | h
            · exact ⟨leO_trans hu.1.1 ih.root.1, fun a ha => ih.root.2 a ((HoonSet.mem_uni _ _ _).2 (Or.inr ha))⟩
            · exact ih.here e h hw
          yes := fun e h f tw hw => by
            rcases List.mem_cons.1 h with rfl | h
            · cases hw
            · exact ih.yes e h f tw hw
          no := fun e h f tw hw => by
            rcases List.mem_cons.1 h with rfl | h
            · cases hw
            · exact ih.no e h f tw hw }
    | cons fy tw =>
      obtain ⟨f, y⟩ := fy
      have hord : ∀ (v : List (WayEnt S) × List (WayEnt S)) (g : Nat), kidHas (kidPut kid f v) g = true →
          g ∈ (if kidHas kid f then ord else f :: ord) := by
        intro v g hg
        rcases kidHas_put kid f g v hg with rfl | hg
        · by_cases c : kidHas kid g = true
          · rw [ite_eq_left c]; exact hk g c
          · rw [ite_eq_right c]; exact List.mem_cons_self
        · have := hk g hg
          split
          · exact this
          · exact List.mem_cons_of_mem _ this
      have hkeep : ∀ (v : List (WayEnt S) × List (WayEnt S)),
          (∀ x ∈ (kidGut kid f).1, x ∈ v.1) → (∀ x ∈ (kidGut kid f).2, x ∈ v.2) → ∀ g x,
          (x ∈ (kidGut kid g).1 → x ∈ (kidGut (kidPut kid f v) g).1) ∧
            (x ∈ (kidGut kid g).2 → x ∈ (kidGut (kidPut kid f v) g).2) := by
        intro v h1' h2' g x
        by_cases c : g = f
        · subst c; rw [kidGut_put_same]; exact ⟨h1' x, h2' x⟩
        · rw [kidGut_put_other kid c]; exact ⟨fun h => h, fun h => h⟩
      cases y with
      | true =>
        have ih := waysScan_cover rest ned lok (if kidHas kid f then ord else f :: ord)
          (kidPut kid f ((tw, eNed, eLok) :: (kidGut kid f).1, (kidGut kid f).2)) hr hn (hord _)
        have hkp := hkeep ((tw, eNed, eLok) :: (kidGut kid f).1, (kidGut kid f).2)
          (fun x h => List.mem_cons_of_mem _ h) (fun x h => h)
        exact
          { root := ih.root
            has := ih.has
            keep := fun g x => ⟨fun h => (ih.keep g x).1 ((hkp g x).1 h), fun h => (ih.keep g x).2 ((hkp g x).2 h)⟩
            here := fun e h hw => by
              rcases List.mem_cons.1 h with rfl | h
              · cases hw
              · exact ih.here e h hw
            yes := fun e h g tw' hw => by
              rcases List.mem_cons.1 h with rfl | h
              · cases hw
                exact (ih.keep f _).1 (by rw [kidGut_put_same]; exact List.mem_cons_self)
              · exact ih.yes e h g tw' hw
            no := fun e h g tw' hw => by
              rcases List.mem_cons.1 h with rfl | h
              · cases hw
              · exact ih.no e h g tw' hw }
      | false =>
        have ih := waysScan_cover rest ned lok (if kidHas kid f then ord else f :: ord)
          (kidPut kid f ((kidGut kid f).1, (tw, eNed, eLok) :: (kidGut kid f).2)) hr hn (hord _)
        have hkp := hkeep ((kidGut kid f).1, (tw, eNed, eLok) :: (kidGut kid f).2)
          (fun x h => h) (fun x h => List.mem_cons_of_mem _ h)
        exact
          { root := ih.root
            has := ih.has
            keep := fun g x => ⟨fun h => (ih.keep g x).1 ((hkp g x).1 h), fun h => (ih.keep g x).2 ((hkp g x).2 h)⟩
            here := fun e h hw => by
              rcases List.mem_cons.1 h with rfl | h
              · cases hw
              · exact ih.here e h hw
            yes := fun e h g tw' hw => by
              rcases List.mem_cons.1 h with rfl | h
              · cases hw
              · exact ih.yes e h g tw' hw
            no := fun e h g tw' hw => by
              rcases List.mem_cons.1 h with rfl | h
              · cases hw
                exact (ih.keep f _).2 (by rw [kidGut_put_same]; exact List.mem_cons_self)
              · exact ih.no e h g tw' hw }

mutual
/-- Some node of the tree of `+ways-to-inter1` has `Q` of its shape and its looks. -/
def anyN1 (Q : NeedOrd → S → Prop) : I1 S → Prop
  | I1.mk ned lok fk => Q ned lok ∨ anyNF1 Q fk
def anyNF1 (Q : NeedOrd → S → Prop) : List (I1 S × I1 S) → Prop
  | [] => False
  | (y, n) :: r => anyN1 Q y ∨ anyN1 Q n ∨ anyNF1 Q r
end

theorem anyNF1_mem {Q : NeedOrd → S → Prop} : ∀ (fk : List (I1 S × I1 S)) (p : I1 S × I1 S), p ∈ fk →
    (anyN1 Q p.1 ∨ anyN1 Q p.2) → anyNF1 Q fk
  | [], _, h, _ => absurd h List.not_mem_nil
  | (y, n) :: r, p, h, hq => by
    rw [anyNF1]
    rcases List.mem_cons.1 h with rfl | h
    · rcases hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (anyNF1_mem r p h hq))

theorem mapM_mem {α β : Type} (g : α → Option β) : ∀ (l : List α) (ys : List β), l.mapM g = some ys →
    ∀ x ∈ l, ∃ y ∈ ys, g x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: r, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hr : r.mapM g with
      | none => rw [ha, hr] at h; cases h
      | some bs =>
        rw [ha, hr] at h
        cases h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨b, List.mem_cons_self, ha⟩
        · obtain ⟨y, hy, e⟩ := mapM_mem g r bs hr x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- The cover of an entry by a node: the shape of the node is above its shape, and its looks are looks of the
node. -/
def EntIn (e : WayEnt S) : NeedOrd → S → Prop :=
  fun n l => LeO e.2.1 n ∧ ∀ a ∈ HoonSet.toList e.2.2, a ∈ HoonSet.toList l

/-- **Every entry of `+ways-to-inter1` is under a node of its tree**, and the sure need under the root. -/
theorem waysToI1_cover : ∀ (B : Nat) (ned : NeedOrd) (lok : S) (ents : List (WayEnt S)) (t : I1 S),
    (∀ e ∈ ents, EntP (B + 1) e) → NormO ned → 0 ∉ HoonSet.toList lok →
    waysToI1 (B + 1) ned lok ents = some t →
    anyN1 (fun n l => LeO ned n ∧ ∀ a ∈ HoonSet.toList lok, a ∈ HoonSet.toList l) t ∧
      ∀ e ∈ ents, anyN1 (EntIn e) t
  | B, ned, lok, ents, t, he, hn, hl, h => by
    have hc := waysScan_cover ents ned lok [] [] (fun e h' => (he e h').2.1) hn
      (fun f hf => by simp [kidHas] at hf)
    have h0 := waysScan_ok B ents ned lok [] [] he hn hl (fun x hx => by cases hx)
    rw [waysToI1_succ] at h
    cases hm : (waysScan ents ned lok [] []).2.2.1.reverse.mapM (wayKid B (waysScan ents ned lok [] []).2.2.2) with
    | none => rw [hm] at h; cases h
    | some fk =>
      rw [hm] at h
      cases h
      refine ⟨by rw [anyN1]; exact Or.inl hc.root, fun e hin => ?_⟩
      rw [anyN1]
      obtain ⟨way, eNed, eLok⟩ := e
      cases way with
      | nil => exact Or.inl (hc.here _ hin rfl)
      | cons fy tw =>
        obtain ⟨f, y⟩ := fy
        refine Or.inr ?_
        have hside : ((tw, eNed, eLok) : WayEnt S) ∈ (kidGut (waysScan ents ned lok [] []).2.2.2 f).1 ∨
            ((tw, eNed, eLok) : WayEnt S) ∈ (kidGut (waysScan ents ned lok [] []).2.2.2 f).2 := by
          cases y
          · exact Or.inr (hc.no _ hin f tw rfl)
          · exact Or.inl (hc.yes _ hin f tw rfl)
        have hf : f ∈ (waysScan ents ned lok [] []).2.2.1.reverse :=
          List.mem_reverse.2 (hc.has f (kidGut_mem_has hside))
        obtain ⟨p, hp, ep⟩ := mapM_mem _ _ fk hm f hf
        refine anyNF1_mem fk p hp ?_
        have hk := kidGut_ok h0.2.2 f
        unfold wayKid at ep
        cases hy : waysToI1 B NeedOrd.none (HoonSet.empty : S)
            (kidGut (waysScan ents ned lok [] []).2.2.2 f).1.reverse with
        | none => rw [hy] at ep; cases ep
        | some yT =>
          cases hnn : waysToI1 B NeedOrd.none (HoonSet.empty : S)
              (kidGut (waysScan ents ned lok [] []).2.2.2 f).2.reverse with
          | none => rw [hy, hnn] at ep; cases ep
          | some nT =>
            rw [hy, hnn] at ep
            cases ep
            cases B with
            | zero => rw [waysToI1] at hy; cases hy
            | succ B' =>
              rcases hside with hs | hs
              · exact Or.inl ((waysToI1_cover B' NeedOrd.none HoonSet.empty _ yT
                  (fun e h' => hk.1 e (List.mem_reverse.1 h')) trivial (HoonSet.mem_empty 0) hy).2 (tw, eNed, eLok)
                  (List.mem_reverse.2 hs))
              · exact Or.inr ((waysToI1_cover B' NeedOrd.none HoonSet.empty _ nT
                  (fun e h' => hk.2 e (List.mem_reverse.1 h')) trivial (HoonSet.mem_empty 0) hnn).2 (tw, eNed, eLok)
                  (List.mem_reverse.2 hs))

/-! ## 3. `+inter1-to-inter2` -/

theorem lokFold_none (less : Cape) : ∀ l : List Nat, l.foldl (lokStep (S := S) less) none = none
  | [] => rfl
  | _ :: r => by rw [List.foldl_cons]; exact lokFold_none less r

theorem lokFold_mem (less : Cape) : ∀ (l : List Nat) (acc s : S), l.foldl (lokStep less) (some acc) = some s →
    (∀ y ∈ HoonSet.toList acc, y ∈ HoonSet.toList s) ∧
      ∀ a ∈ l, a ≠ 0 → axeInCape a less = false → a ∈ HoonSet.toList s
  | [], acc, s, e => by
    cases e
    exact ⟨fun y h => h, fun a h => absurd h List.not_mem_nil⟩
  | a :: r, acc, s, e => by
    rw [List.foldl_cons] at e
    by_cases ha : a = 0
    · have e1 : lokStep less (some acc) a = none := by unfold lokStep axeInLessCape; simp [ha]
      rw [e1, lokFold_none] at e
      cases e
    · rw [lokStep_some less acc ha] at e
      obtain ⟨i1, i2⟩ := lokFold_mem less r _ s e
      refine ⟨fun y hy => i1 y ?_, fun b hb hb0 hbc => ?_⟩
      · split
        · exact hy
        · exact (HoonSet.mem_put _ _ _).2 (Or.inr hy)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact i1 b (by rw [ite_eq_right (by simp [hbc])]; exact (HoonSet.mem_put _ _ _).2 (Or.inl rfl))
        · exact i2 b hb hb0 hbc

/-- The looks of a node that the cape does not know are among those `+inter1-to-inter2` makes sure. -/
theorem lokLess_mem {less : Cape} {lok l : S} (h : lokLess lok less = some l) :
    ∀ a ∈ HoonSet.toList lok, a ≠ 0 → axeInCape a less = false → a ∈ HoonSet.toList l := by
  rw [lokLess_eq] at h
  exact (lokFold_mem less _ _ _ h).2

/-- `+look-ord` is above its shape and answers every look it is given. -/
theorem lookFold_in : ∀ (l : List Nat) (n s : NeedOrd), NormO n → l.foldlM Comp.lookStep n = some s →
    LeO n s ∧ ∀ a ∈ l, InO s a
  | [], n, s, _, e => by
    rw [List.foldlM_nil] at e
    cases e
    exact ⟨leO_refl _, fun a h => absurd h List.not_mem_nil⟩
  | a :: r, n, s, hn, e => by
    rw [List.foldlM_cons] at e
    by_cases h1 : a = 1
    · have e1 : Comp.lookStep n a = some n := by unfold Comp.lookStep; rw [ite_eq_left h1]
      rw [e1] at e
      obtain ⟨i1, i2⟩ := lookFold_in r n s hn e
      refine ⟨i1, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact inO_le_one s (by omega)
      · exact i2 b hb
    · by_cases h0 : a = 0
      · have e1 : Comp.lookStep n a = none := by unfold Comp.lookStep; rw [ite_eq_right h1, ite_eq_left h0]
        rw [e1] at e
        cases e
      · have e1 : Comp.lookStep n a = some (sureLook a n) := by
          unfold Comp.lookStep; rw [ite_eq_right h1, ite_eq_right h0]
        rw [e1] at e
        obtain ⟨i1, i2⟩ := lookFold_in r _ s (normO_sureLook a n hn) e
        refine ⟨leO_trans (leO_sureLook_self a n hn) i1, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact inO_mono _ _ _ (inO_sureLook b n) i1
        · exact i2 b hb

/-- The cover of an entry by a node of the tree of `+inter1-to-inter2`: the shape of the node is above its shape
and answers its looks that the cape does not know. -/
def EntIn2 (less : Cape) (e : WayEnt S) : NeedOrd → Prop :=
  fun s => LeO e.2.1 s ∧ ∀ a ∈ HoonSet.toList e.2.2, a ≠ 0 → axeInCape a less = false → InO s a

mutual
theorem i12_cover (less : Cape) (e : WayEnt S) : ∀ (t : I1 S) (t' : I2), allN t → i12 less t = some t' →
    anyN1 (EntIn e) t → anyI (EntIn2 less e) t'
  | I1.mk ned lok fk, t', ha, h, hq => by
    rw [allN] at ha
    rw [i12] at h
    cases hl : lokLess lok less with
    | none => rw [hl] at h; cases h
    | some l =>
      cases hs : lookOrd ned l with
      | none => rw [hl] at h; simp only [Option.bind_some, hs] at h; cases h
      | some s =>
        cases hf : i12Forks less fk with
        | none => rw [hl] at h; simp only [Option.bind_some, hs, hf] at h; cases h
        | some f =>
          rw [hl] at h
          simp only [Option.bind_some, hs, hf, Option.map_some] at h
          cases h
          rw [anyN1] at hq
          rw [anyI]
          rcases hq with hq | hq
          · obtain ⟨i1, i2⟩ := lookFold_in _ ned s ha.1 hs
            exact Or.inl ⟨leO_trans hq.1 i1, fun a hae ha0 hac =>
              i2 a ((mem_looks _ _).2 (lokLess_mem hl a (hq.2 a hae) ha0 hac))⟩
          · exact Or.inr (i12Forks_cover less e fk f ha.2.2 hf hq)
theorem i12Forks_cover (less : Cape) (e : WayEnt S) : ∀ (fk : List (I1 S × I1 S)) (fk' : List (I2 × I2)),
    allNF fk → i12Forks less fk = some fk' → anyNF1 (EntIn e) fk → anyF (EntIn2 less e) fk'
  | [], _, _, _, hq => by rw [anyNF1] at hq; exact hq.elim
  | (y, n) :: r, fk', ha, h, hq => by
    rw [allNF] at ha
    rw [i12Forks] at h
    cases hy : i12 less y with
    | none => rw [hy] at h; cases h
    | some y' =>
      cases hn : i12 less n with
      | none => rw [hy, hn] at h; cases h
      | some n' =>
        cases hr : i12Forks less r with
        | none => rw [hy, hn, hr] at h; cases h
        | some r' =>
          rw [hy, hn, hr] at h
          cases h
          rw [anyNF1] at hq
          rw [anyF]
          rcases hq with hq | hq | hq
          · exact Or.inl (i12_cover less e y y' ha.1 hy hq)
          · exact Or.inr (Or.inl (i12_cover less e n n' ha.2.1 hn hq))
          · exact Or.inr (Or.inr (i12Forks_cover less e r r' ha.2.2 hr hq))
end

end Tree

/-! ## 4. `+shape-collapse` -/

mutual
theorem anyI_ex {Q : NeedOrd → Prop} : ∀ t : I2, anyI Q t → ∃ s, Q s ∧ anyI (fun s' => LeO s s') t
  | I2.mk s f, h => by
    rw [anyI] at h
    rcases h with h | h
    · exact ⟨s, h, by rw [anyI]; exact Or.inl (leO_refl s)⟩
    · obtain ⟨x, hx, ax⟩ := anyF_ex f h
      exact ⟨x, hx, by rw [anyI]; exact Or.inr ax⟩
theorem anyF_ex {Q : NeedOrd → Prop} : ∀ f : List (I2 × I2), anyF Q f → ∃ s, Q s ∧ anyF (fun s' => LeO s s') f
  | [], h => by rw [anyF] at h; exact h.elim
  | (y, n) :: r, h => by
    rw [anyF] at h
    rcases h with h | h | h
    · obtain ⟨x, hx, ax⟩ := anyI_ex y h
      exact ⟨x, hx, by rw [anyF]; exact Or.inl ax⟩
    · obtain ⟨x, hx, ax⟩ := anyI_ex n h
      exact ⟨x, hx, by rw [anyF]; exact Or.inr (Or.inl ax)⟩
    · obtain ⟨x, hx, ax⟩ := anyF_ex r h
      exact ⟨x, hx, by rw [anyF]; exact Or.inr (Or.inr ax)⟩
end

/-- **The collapsed shape is above every sure need of the lazy need and answers its looks**: the clauses C1 and
C2 of `cover_of`, for the sure need of the `next` and of every entry, from (NORM) and (LOOK0). -/
theorem shapeCol_cover {S : Type} [HoonSet S] {laz : Lazy S} {less : Lore} {P : NeedOrd}
    (hn : NormO (needToOrd laz.sure.ned)) (hl : 0 ∉ HoonSet.toList laz.sure.lok)
    (he : ∀ e ∈ laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok)
    (h : shapeColT laz less = some P) :
    ∀ sur : Sure S, (sur = laz.sure ∨ ∃ e ∈ laz.ents, sur = e.sure) →
      LeO (needToOrd sur.ned) P ∧
        ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a less.les = false → InO P a := by
  obtain ⟨t1, h1, a1⟩ := l2i_ok hn hl he
  obtain ⟨t2, h2, a2⟩ := i12_ok less.les t1 a1
  unfold shapeColT shapeCol at h
  rw [h1] at h
  simp only [Option.bind_some, h2] at h
  unfold inter2Collapse at h
  cases h3 : fixLoop less (colFuel (some t2)) t2 with
  | none => rw [h3] at h; cases h
  | some fx =>
    rw [h3] at h
    simp only [Option.bind_some] at h
    cases h4 : orig less t2 fx with
    | none => rw [h4] at h; cases h
    | some o =>
      rw [h4] at h
      cases h
      obtain ⟨no, co⟩ := orig_cover less t2 fx o a2 h4
      -- the tree of `+ways-to-inter1`
      have hc : anyN1 (fun n l => LeO (needToOrd laz.sure.ned) n ∧
            ∀ a ∈ HoonSet.toList laz.sure.lok, a ∈ HoonSet.toList l) t1 ∧
          ∀ e ∈ laz.ents.map (fun e => ((e.way, needToOrd e.sure.ned, e.sure.lok) : WayEnt S)),
            anyN1 (EntIn e) t1 := by
        have h1' := h1
        unfold l2i waysFuel at h1'
        refine waysToI1_cover _ _ _ _ t1 (fun e hin => ?_) hn hl h1'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hin
        exact ⟨Nat.lt_succ_of_le (le_foldl_max _ 0 _ (Or.inl (List.mem_map.2 ⟨_, hin, rfl⟩))),
          (he x hx).1, (he x hx).2⟩
      -- one entry, as a `WayEnt`, to the product
      have key : ∀ e : WayEnt S, anyN1 (EntIn e) t1 →
          LeO e.2.1 (laxOut true o) ∧
            ∀ a ∈ HoonSet.toList e.2.2, a ≠ 0 → axeInCape a less.les = false → InO (laxOut true o) a := by
        intro e hq
        obtain ⟨s, hs, as⟩ := anyI_ex t2 (i12_cover less.les e t1 t2 a1 h2 hq)
        have hso : LeO s (laxOut true o) := leO_laxOut o s no (co s as)
        exact ⟨leO_trans hs.1 hso, fun a ha ha0 hac => inO_mono _ _ _ (hs.2 a ha ha0 hac) hso⟩
      intro sur hsur
      rcases hsur with rfl | ⟨e, hin, rfl⟩
      · exact key ([], needToOrd laz.sure.ned, laz.sure.lok) hc.1
      · exact key (e.way, needToOrd e.sure.ned, e.sure.lok) (hc.2 _ (List.mem_map.2 ⟨e, hin, rfl⟩))

end Formalization.SkaModel.Total
