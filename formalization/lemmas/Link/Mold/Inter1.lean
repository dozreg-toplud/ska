import lemmas.Link.Mold.Lazy
import lemmas.Run.Model.Ska.ShapeCollapse

/-!
# The mold `need-inter1` (helper k2)

    +$  need-inter1  $;  |-  $:  sure=sure-ordered  fork=(list [y=$ n=$])  ==

The model's type is `I1 S` (`ned`, `lok`, `fork`).  Recursive through the list of forks: the encoder is mutual, its
equations open at a constructor only.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S]

mutual
/-- The noun of a `need-inter1`. -/
def inter1Noun : I1 S → Noun
  | I1.mk ned lok fork => C (C ned.toNoun (HoonSet.toNoun lok)) (inter1Forks fork)
/-- The noun of its forks. -/
def inter1Forks : List (I1 S × I1 S) → Noun
  | [] => A 0
  | (y, n) :: r => C (C (inter1Noun y) (inter1Noun n)) (inter1Forks r)
end

/-- The forks as a list of pairs, for the library arms on lists. -/
theorem inter1Forks_list : ∀ l : List (I1 S × I1 S),
    inter1Forks l = listNoun (fun p => C (inter1Noun p.1) (inter1Noun p.2)) l
  | [] => by simp [inter1Forks, listNoun]
  | (y, n) :: r => by simp [inter1Forks, listNoun, inter1Forks_list r]

/-! ## The entries that `+laze-to-inter1`, `+lazy-to-inter1` hand to `+ways-to-inter1` -/

/-- `[way=lazy-way sur=sure-ordered]`, an entry of the sample of `+ways-to-inter1`. -/
def wayEntNoun (e : WayEnt S) : Noun := C (listNoun wayStepNoun e.1) (C e.2.1.toNoun (HoonSet.toNoun e.2.2))

/-- The gate of `+laze-to-inter1`: `[way.e sure.e]`. -/
def lazeWayEnt (e : LazeEnt S) : WayEnt S := (e.way, e.sure.ned, e.sure.lok)

/-- The gate of `+lazy-to-inter1`: `[way.e (need-to-ordered ned.sure.e) lok.sure.e]`. -/
def lazyWayEnt (e : LazyEnt S) : WayEnt S := (e.way, needToOrd e.sure.ned, e.sure.lok)

theorem listNoun_map_comp {α β : Type} (f : β → Noun) (g : α → β) : ∀ l : List α,
    listNoun (fun x => f (g x)) l = listNoun f (l.map g)
  | [] => rfl
  | a :: l => by simp [listNoun, listNoun_map_comp f g l]

theorem listNoun_lazeWay (l : List (LazeEnt S)) :
    listNoun (fun e => wayEntNoun (lazeWayEnt e)) l = listNoun wayEntNoun (l.map lazeWayEnt) := listNoun_map_comp _ _ _

theorem listNoun_lazyWay (l : List (LazyEnt S)) :
    listNoun (fun e => wayEntNoun (lazyWayEnt e)) l = listNoun wayEntNoun (l.map lazyWayEnt) := listNoun_map_comp _ _ _

/-- The gate of `+laze-to-inter1` as Nock, on any context. -/
theorem lazeWay_gate (e : LazeEnt S) (b c : Noun) :
    nock (C b (C (lazeEntNoun e) c)) (C (C (A 0) (A 26)) (C (A 0) (A 27))) = some (wayEntNoun (lazeWayEnt e)) := by
  simp [lazeEntNoun, sureONoun, wayEntNoun, lazeWayEnt, nock_exec]

/-- The gate of `+lazy-to-inter1` as Nock: `[[0 26] [8 [9 ax 0 a] 9 2 10 [6 0 118] 0 2] 0 55]`, where the core with
`+need-to-ordered` stands at `a`; `F` makes its gate `[f bunt core]`, `h4` is its link. -/
theorem lazyWay_gate (e : LazyEnt S) {ax a : Nat} {b r core F f t : Noun}
    (h1 : slot? a (C b (C (lazyEntNoun e) r)) = some core) (h2 : slot? ax core = some F)
    (h3 : nock core F = some (C f (C t core)))
    (h4 : nock (C f (C (needNoun e.sure.ned) core)) f = some (needToOrd e.sure.ned).toNoun) :
    nock (C b (C (lazyEntNoun e) r)) (C (C (A 0) (A 26)) (C (C (A 8) (C (C (A 9) (C (A ax) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 0) (A 55))))
      = some (wayEntNoun (lazyWayEnt e)) := by
  obtain ⟨o, way, ⟨ned, lok⟩⟩ := e
  simp only [lazyEntNoun_mk, sureNoun_eq] at h1 h4 ⊢
  simp [nock_exec, h1, h2, h3, h4, wayEntNoun, lazyWayEnt]

/-! ## `+inter1-to-inter2`: the model by the library arms that the Hoon calls -/

/-- Induction on a `need-inter1` through its list of forks. -/
theorem I1.ind {P : I1 S → Prop} (h : ∀ ned lok fk, (∀ p ∈ fk, P p.1 ∧ P p.2) → P (I1.mk ned lok fk)) : ∀ i, P i
  | I1.mk ned lok fk => h ned lok fk (fun p hp => by
      have hs := List.sizeOf_lt_of_mem hp
      obtain ⟨y, n⟩ := p
      exact ⟨I1.ind h y, I1.ind h n⟩)
termination_by i => sizeOf i
decreasing_by all_goals (simp_wf; simp only [Prod.mk.sizeOf_spec] at hs; omega)

/-- `lokLess` is `(silt (skip ~(tap in lok) ..))`, and it returns only where no look is 0. -/
theorem lokLess_eq {lok r : S} {less : Cape} (h : lokLess lok less = some r) :
    r = ((HoonSet.toList lok).filter fun a => !axeInCape a less).foldl HoonSet.put HoonSet.empty ∧
      ∀ a ∈ HoonSet.toList lok, a ≠ 0 := by
  have h0 : axeInLessCape 0 less = none := by simp [axeInLessCape]
  have ha' : ∀ a, a ≠ 0 → axeInLessCape a less = some (axeInCape a less) := by intro a ha; simp [axeInLessCape, ha]
  have hn : ∀ l : List Nat, l.foldl (fun (acc : Option S) axe => acc.bind fun s =>
      (axeInLessCape axe less).map fun inLess => if inLess then s else HoonSet.put s axe) none = none := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  have key : ∀ (l : List Nat) (s r : S), l.foldl (fun (acc : Option S) axe => acc.bind fun s =>
      (axeInLessCape axe less).map fun inLess => if inLess then s else HoonSet.put s axe) (some s) = some r →
      r = (l.filter fun a => !axeInCape a less).foldl HoonSet.put s ∧ ∀ a ∈ l, a ≠ 0 := by
    intro l; induction l with
    | nil => intro s r h; simp at h; simp [h]
    | cons a l ih =>
      intro s r h
      by_cases ha : a = 0
      · subst ha; simp only [List.foldl_cons, Option.bind_some, h0, Option.map_none, hn] at h; cases h
      · simp only [List.foldl_cons, Option.bind_some, ha' a ha, Option.map_some] at h
        obtain ⟨h1, h2⟩ := ih _ _ h
        refine ⟨?_, by simpa [ha] using h2⟩
        rw [h1]; cases hc : axeInCape a less <;> simp [hc]
  exact key _ _ _ h

/-- `lokLess_eq` with the list in the order of `~(tap in lok)`, as the Hoon has it, at the look set of the model. -/
theorem lokLess_tap {lok r : LS} {less : Cape} (h : lokLess lok less = some r) :
    r = ((lsTap lok).filter fun a => !axeInCape a less).foldl HoonSet.put HoonSet.empty ∧
      ∀ a ∈ lsTap lok, a ≠ 0 := by
  have hm : ∀ a, a ∈ lsTap lok ↔ a ∈ HoonSet.toList lok := by
    intro a
    simp only [lsTap, ls_toList, List.mem_map, Prod.exists, Compiler.TreapMap.mem_tap, Compiler.TreapMap.mem_rap]
  obtain ⟨rfl, h0⟩ := lokLess_eq h
  refine ⟨ls_ext fun x => ?_, fun a ha => h0 a ((hm a).1 ha)⟩
  rw [mem_foldl_putS, mem_foldl_putS]
  simp only [List.mem_filter, hm]

/-- A fork with both sides collapsed, as a noun. -/
def i12N (less : Cape) (p : I1 S × I1 S) : Noun :=
  C (((i12 less p.1).map I2.toNoun).getD (A 0)) (((i12 less p.2).map I2.toNoun).getD (A 0))

theorem i12Forks_eq {less : Cape} : ∀ {f : List (I1 S × I1 S)} {fk : List (I2 × I2)}, i12Forks less f = some fk →
    I2.forksNoun fk = listNoun (i12N less) f ∧ ∀ p ∈ f, (i12 less p.1).isSome ∧ (i12 less p.2).isSome
  | [], fk, h => by simp only [i12Forks, Option.some.injEq] at h; subst h; simp [I2.forksNoun, listNoun]
  | (y, n) :: r, fk, h => by
    simp only [i12Forks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨y', hy, n', hn, r', hr, rfl⟩ := h
    obtain ⟨h1, h2⟩ := i12Forks_eq hr
    refine ⟨by simp [I2.forksNoun, listNoun, h1, i12N, hy, hn], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [hy, hn]
    · exact h2 p hp

/-- The gate of its `+turn`, `|=([y=need-inter1 n=need-inter1] [this-buc(intr y) this-buc(intr n)])`, from the
induction hypothesis on the forks. -/
theorem forks_gate {lib : Lib} {less : Cape} {fk : List (I1 S × I1 S)} {fx c : Noun}
    (ih : ∀ p ∈ fk, (∀ r, i12 less p.1 = some r → ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C fx (C (C (inter1Noun p.1) less.toNoun) c)) fx = some (Tone.zero r.toNoun)) ∧
      (∀ r, i12 less p.2 = some r → ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C fx (C (C (inter1Noun p.2) less.toNoun) c)) fx = some (Tone.zero r.toNoun)))
    (hm : ∀ p ∈ fk, (i12 less p.1).isSome ∧ (i12 less p.2).isSome) :
    ∀ p ∈ fk, ∀ b X : Noun, nock (C b (C (C (inter1Noun p.1) (inter1Noun p.2)) (C fx (C (C X less.toNoun) c))))
      (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 12))) (C (A 0) (A 7)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 13))) (C (A 0) (A 7)))))))
      = some (i12N less p) := by
  intro p hp b X
  obtain ⟨h1, h2⟩ := hm p hp
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2
  have a1 := nock_of_minkR ((ih p hp).1 y hy (A 0) [])
  have a2 := nock_of_minkR ((ih p hp).2 n hn (A 0) [])
  simp [nock_exec, a1, a2, i12N, hy, hn]

/-- The gate of its `+skip`, `|=(axe=@ (axe-in-less-cape axe less))`: the core with `+axe-in-less-cape` stands at `a`
of the subject, `F` makes its gate `[f bunt core]`, `h4` is its link. -/
theorem less_gate {less : Cape} {x ax a : Nat} {b f0 X c core F f t : Noun}
    (h1 : slot? a (C b (C (A x) (C f0 (C (C X less.toNoun) c)))) = some core) (h2 : slot? ax core = some F)
    (h3 : nock core F = some (C f (C t core)))
    (h4 : nock (C f (C (C (A x) less.toNoun) core)) f = some (flag (axeInCape x less))) :
    nock (C b (C (A x) (C f0 (C (C X less.toNoun) c))))
      (C (A 8) (C (C (A 9) (C (A ax) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 125)))) (C (A 0) (A 2))))))))
      = some (flag (axeInCape x less)) := by
  simp [nock_exec, h1, h2, h3, h4]

/-! ## `+look-ord`: the walk of its trap with the test of the axis outermost -/

/-- `Compiler.sureLook` with `if cap axe = 2` outermost: the form on which `fun_induction` splits the two sides of the
axis, as the Hoon's `?-  (cap axe)` does. -/
def lookWalk (axe : Nat) (new : NeedOrd) : NeedOrd :=
  if _h : axe ≤ 1 then (if new = NeedOrd.none then NeedOrd.this else new)
  else if cap axe = 2 then
    Compiler.ordRebuild new (Compiler.consOrd (lookWalk (mas axe) (Compiler.ordHalves new).1) (Compiler.ordHalves new).2)
  else
    Compiler.ordRebuild new (Compiler.consOrd (Compiler.ordHalves new).1 (lookWalk (mas axe) (Compiler.ordHalves new).2))
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem lookWalk_eq (axe : Nat) (new : NeedOrd) : lookWalk axe new = Compiler.sureLook axe new := by
  fun_induction lookWalk axe new <;> rw [Compiler.sureLook] <;> simp_all <;> (intro h; omega)

end Link
end Formalization

#print axioms Formalization.Link.lookWalk_eq
#print axioms Formalization.Link.inter1Forks_list
