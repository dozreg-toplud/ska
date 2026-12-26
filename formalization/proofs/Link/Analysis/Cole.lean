import proofs.Link.Molds.Graph
import proofs.Link.Molds.Bell
import proofs.Link.Library.JugOps
import proofs.Total.ColeMatch
import proofs.Link.Hoon.TapIn

/-!
# `+cole-match` (Hoon 1347): its three loops, restated for a run of the Nock

The model `Total.coleMatch` (`proofs/Total/ColeMatch.lean`) reads the registrations as nouns and answers `~` at a noun that is
no treap, where the Nock crashes.  The restated functions here (`folT`, `tmplsR`, `pathsR`) are `none` there; on the nouns of typed maps
the two are equal (`coleMatchR_eq`), which is how the arm is stated: `core`, `arms`, `hot` are maps of `FinMap`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon SkaModel.Total

/-- The size of a noun, for the recursion of `folT`. -/
def szN : Noun → Nat
  | Noun.atom _ => 0
  | Noun.cell a b => szN a + szN b + 1

def szS : Sock → Nat
  | Sock.void => 0
  | Sock.mk _ d => szN d

theorem szS_hed (c : Cape) (a t : Noun) : szS (So.hed (Sock.mk c (Noun.cell a t))) < szN (Noun.cell a t) := by
  cases c <;> simp [So.hed, szS, szN, Sock.dunno] <;> omega

theorem szS_tel (c : Cape) (a t : Noun) : szS (So.tel (Sock.mk c (Noun.cell a t))) < szN (Noun.cell a t) := by
  cases c <;> simp [So.tel, szS, szN, Sock.dunno] <;> omega

/-- `fol-loop`, as the Hoon recurses (`+hed:so`, `+tel:so`). -/
def folT (fol : Noun) : Sock → Nat → Option Nat
  | Sock.void, _ => none
  | Sock.mk c (Noun.cell (Noun.cell a b) t), n =>
    if Ca.all c = true then
      if C (C a b) t = fol then some n else
        match folT fol (So.hed (Sock.mk c (Noun.cell (Noun.cell a b) t))) (pegF n 2) with
        | some x => some x
        | none => folT fol (So.tel (Sock.mk c (Noun.cell (Noun.cell a b) t))) (pegF n 3)
    else none
  | Sock.mk c d, n => if Ca.all c = true then (if d = fol then some n else none) else none
termination_by s => szS s
decreasing_by
  · exact szS_hed _ _ _
  · exact szS_tel _ _ _

theorem so_hed_all {c : Cape} (h : Ca.all c = true) (a t : Noun) :
    ∃ c', Ca.all c' = true ∧ So.hed (Sock.mk c (Noun.cell a t)) = Sock.mk c' a := by
  cases c with
  | yes => exact ⟨Cape.yes, rfl, rfl⟩
  | no => simp [Ca.all] at h
  | cell x y => simp only [Ca.all, Bool.and_eq_true] at h; exact ⟨x, h.1, rfl⟩

theorem so_tel_all {c : Cape} (h : Ca.all c = true) (a t : Noun) :
    ∃ c', Ca.all c' = true ∧ So.tel (Sock.mk c (Noun.cell a t)) = Sock.mk c' t := by
  cases c with
  | yes => exact ⟨Cape.yes, rfl, rfl⟩
  | no => simp [Ca.all] at h
  | cell x y => simp only [Ca.all, Bool.and_eq_true] at h; exact ⟨y, h.2, rfl⟩

theorem folT_all (fol : Noun) : ∀ (d : Noun) (c : Cape) (n : Nat), Ca.all c = true → folT fol (Sock.mk c d) n = cmFolD fol d n
  | Noun.atom _, c, n, h => by simp [folT, cmFolD, h]
  | Noun.cell (Noun.atom _) _, c, n, h => by simp [folT, cmFolD, h]
  | Noun.cell (Noun.cell a b) t, c, n, h => by
    obtain ⟨c1, h1, e1⟩ := so_hed_all h (Noun.cell a b) t
    obtain ⟨c2, h2, e2⟩ := so_tel_all h (Noun.cell a b) t
    rw [folT, cmFolD, ite_eq_left h, e1, e2, folT_all fol (Noun.cell a b) c1 _ h1, folT_all fol t c2 _ h2]
    rfl

theorem folT_eq (fol : Noun) (tf : Sock) (n : Nat) : folT fol tf n = cmFol fol tf n := by
  cases tf with
  | void => simp [folT, cmFol]
  | mk c d =>
    unfold cmFol
    simp only
    by_cases h : Ca.all c = true
    · rw [ite_eq_left h, folT_all fol d c n h]
    · rw [ite_eq_right h]
      rcases d with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> simp [folT, h]

theorem pegF_pos {n : Nat} (h : 1 ≤ n) : 1 ≤ pegF n 2 ∧ 1 ≤ pegF n 3 := by
  constructor <;> (unfold pegF; simp; try omega)

/-- One template. -/
def tmplR (b : Bell) (seek : Cape) (hot path : Noun) (tem : Sock) : Option (Option Nat) :=
  let sought : Bool := match tem with
    | Sock.mk c _ => !(Ca.yea (Ca.int seek c)).isEmpty
    | Sock.void => false
  if sought = true then some none else
    (So.huge b.less tem).bind fun nest =>
      if (nest || So.jibe b.less tem) = false then some none else
        match folT b.fol (So.hed tem) 2 with
        | none => some none
        | some axe => if nest = true then some (some axe) else
          (hasInF mugF (C path (A axe)) hot).map fun h => if h = true then some axe else none

/-- `template-loop`. -/
def tmplsR (b : Bell) (seek : Cape) (hot path : Noun) : Noun → Option (Option Nat)
  | Noun.cell n (Noun.cell l r) =>
    match sockOfNoun? n with
    | none => none
    | some tem =>
      match tmplR b seek hot path tem with
      | none => none
      | some (some a) => some (some a)
      | some none =>
        match tmplsR b seek hot path l with
        | none => none
        | some (some a) => some (some a)
        | some none => tmplsR b seek hot path r
  | Noun.atom 0 => some none
  | _ => none

/-- `path-loop`. -/
def pathsR (b : Bell) (seek : Cape) (hot cands : Noun) : Noun → Option (Option Noun)
  | Noun.cell (Noun.cell p q) (Noun.cell l r) =>
    match hasInF mugF p cands with
    | none => none
    | some h =>
      match (if h = true then tmplsR b seek hot p q else some none) with
      | none => none
      | some (some a) => some (some (C p (A a)))
      | some none =>
        match pathsR b seek hot cands l with
        | none => none
        | some (some rg) => some (some rg)
        | some none => pathsR b seek hot cands r
  | Noun.atom 0 => some none
  | _ => none

/-- `+cole-match` on the nouns of typed registrations. -/
noncomputable def coleMatchN (b : Bell) (seek : Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) : Option (Option Noun) :=
  if Treap.setNoun (getJuB arms b.fol) = A 0 then some none
  else pathsR b seek (Treap.setNoun hot) (Treap.setNoun (getJuB arms b.fol)) (Treap.toNoun Treap.setNoun core)

/-! ## The registrations as typed trees, for the runs

The loops read the trees of `core` and of its template sets; their typed restated functions `tmplsT`, `pathsT` recurse
on `STree`, `PTree`, whose nouns are the trees (`tmplsT_eq`, `pathsT_eq`), and every registration of the typed maps is
such a tree. -/

inductive STree where
  | nil
  | node (s : Sock) (l r : STree)

def STree.toNoun : STree → Noun
  | .nil => A 0
  | .node s l r => C s.toNoun (C l.toNoun r.toNoun)

theorem STree.toNoun_nil : STree.nil.toNoun = A 0 := rfl
theorem STree.toNoun_node (s : Sock) (l r : STree) : (STree.node s l r).toNoun = C s.toNoun (C l.toNoun r.toNoun) := rfl

def STree.ofNoun? : Noun → Option STree
  | Noun.cell n (Noun.cell l r) =>
    match sockOfNoun? n, STree.ofNoun? l, STree.ofNoun? r with
    | some s, some l', some r' => some (.node s l' r')
    | _, _, _ => none
  | Noun.atom 0 => some .nil
  | _ => none

inductive PTree where
  | nil
  | node (p : Noun) (q : STree) (l r : PTree)

def PTree.toNoun : PTree → Noun
  | .nil => A 0
  | .node p q l r => C (C p q.toNoun) (C l.toNoun r.toNoun)

theorem PTree.toNoun_nil : PTree.nil.toNoun = A 0 := rfl
theorem PTree.toNoun_node (p : Noun) (q : STree) (l r : PTree) :
    (PTree.node p q l r).toNoun = C (C p q.toNoun) (C l.toNoun r.toNoun) := rfl

def PTree.ofNoun? : Noun → Option PTree
  | Noun.cell (Noun.cell p q) (Noun.cell l r) =>
    match STree.ofNoun? q, PTree.ofNoun? l, PTree.ofNoun? r with
    | some q', some l', some r' => some (.node p q' l' r')
    | _, _, _ => none
  | Noun.atom 0 => some .nil
  | _ => none

/-- `template-loop` on the typed tree. -/
def tmplsT (b : Bell) (seek : Cape) (hot path : Noun) : STree → Option (Option Nat)
  | .nil => some none
  | .node s l r =>
    match tmplR b seek hot path s with
    | none => none
    | some (some a) => some (some a)
    | some none =>
      match tmplsT b seek hot path l with
      | none => none
      | some (some a) => some (some a)
      | some none => tmplsT b seek hot path r

/-- `path-loop` on the typed tree. -/
def pathsT (b : Bell) (seek : Cape) (hot cands : Noun) : PTree → Option (Option Noun)
  | .nil => some none
  | .node p q l r =>
    match hasInF mugF p cands with
    | none => none
    | some h =>
      match (if h = true then tmplsT b seek hot p q else some none) with
      | none => none
      | some (some a) => some (some (C p (A a)))
      | some none =>
        match pathsT b seek hot cands l with
        | none => none
        | some (some rg) => some (some rg)
        | some none => pathsT b seek hot cands r

/-- The tree of the map `core` (its noun read back; `PTree.ofMap_toNoun`). -/
noncomputable def PTree.ofMap (core : FinMap Noun (FinMap Sock Unit)) : PTree :=
  (PTree.ofNoun? (Treap.toNoun Treap.setNoun core)).getD .nil

/-- **`+cole-match`** on typed registrations: the loops on the tree of `core`. -/
noncomputable def coleMatchR (b : Bell) (seek : Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) : Option (Option Noun) :=
  if Treap.setNoun (getJuB arms b.fol) = A 0 then some none
  else pathsT b seek (Treap.setNoun hot) (Treap.setNoun (getJuB arms b.fol)) (PTree.ofMap core)

/-! ## The restated functions equal the model functions -/

theorem hasInF_setHasN (k : Noun) : ∀ a : Noun, Tree a → hasInF mugF k a = some (setHasN k a) := by
  intro a h
  induction h with
  | nil => rfl
  | @node n l r _ _ il ir =>
    show (if k = n then some true else if gorF mugF k n then hasInF mugF k l else hasInF mugF k r) =
      some (if k = n then true else if gorF mugF k n then setHasN k l else setHasN k r)
    split
    · rfl
    · split
      · exact il
      · exact ir

theorem hot_eq (s : FinMap Noun Unit) (k : Noun) : hasInF mugF k (Treap.setNoun s) = some (Treap.has s k) := by
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (Treap.setNoun s) k (fs_isSet s)
  rw [ht]
  congr 1
  rw [Bool.eq_iff_iff, hiff, fs_has]
  constructor
  · rintro ⟨k', h, e⟩
    have e' : k = k' := e
    rw [e']; exact h
  · intro h
    exact ⟨k, h, rfl⟩

theorem tmplR_eq (b : Bell) (seek : Cape) (hot : FinMap Noun Unit) (path : Noun) (tem : Sock) :
    tmplR b seek (Treap.setNoun hot) path tem =
      cmTemplate b seek (fun p a => Treap.has hot (C p (A a))) path tem := by
  unfold tmplR cmTemplate
  simp only [hot_eq, folT_eq, Option.map_some]
  generalize So.huge b.less tem = hu
  generalize So.jibe b.less tem = j
  generalize cmFol b.fol (So.hed tem) 2 = fo
  rcases tem with _ | ⟨c, d⟩ <;> rcases hu with _ | ⟨_ | _⟩ <;> rcases j with _ | _ <;> rcases fo with _ | _ <;> simp

theorem tmplsR_eq (b : Bell) (seek : Cape) (hot : FinMap Noun Unit) (path : Noun) : ∀ a : Noun, Tree a →
    (∀ x, Has a x → ∃ s, sockOfNoun? x = some s) →
    tmplsR b seek (Treap.setNoun hot) path a = cmTemplates b seek (fun p a => Treap.has hot (C p (A a))) path a := by
  intro a h
  induction h with
  | nil => intro _; rfl
  | @node n l r _ _ il ir =>
    intro hs
    obtain ⟨s, e⟩ := hs n (by unfold Has; rw [toMap_node]; exact Get.here)
    have il := il fun x hx => hs x (by unfold Has at hx ⊢; rw [toMap_node]; exact Get.left hx)
    have ir := ir fun x hx => hs x (by unfold Has at hx ⊢; rw [toMap_node]; exact Get.right hx)
    simp only [C] at *
    unfold tmplsR cmTemplates
    simp only [e, Option.bind_some, tmplR_eq, il, ir]
    cases cmTemplate b seek (fun p a => Treap.has hot (Noun.cell p (A a))) path s with
    | none => rfl
    | some m =>
      cases m with
      | some a => rfl
      | none =>
        simp only [Option.bind_some]
        cases cmTemplates b seek (fun p a => Treap.has hot (Noun.cell p (A a))) path l with
        | none => rfl
        | some x => cases x <;> rfl

theorem pathsR_eq (b : Bell) (seek : Cape) (hot : FinMap Noun Unit) (cands : Noun) (hc : Tree cands) : ∀ a : Noun, IsMap mugF a →
    (∀ p q, Get a p q → ∃ t : FinMap Sock Unit, q = Treap.setNoun t) → PathKeys a →
    pathsR b seek (Treap.setNoun hot) cands a =
      (cmPaths b seek (fun p a => Treap.has hot (C p (A a))) cands a).map (Option.map Ring.toNoun) := by
  intro a h
  induction h with
  | nil => intro _ _; rfl
  | @node p q l r _ _ _ _ il ir =>
    intro hs hk
    obtain ⟨t, e⟩ := hs p q Get.here
    have hp : listNoun A (pathOfNoun p) = p := hk p q Get.here
    have il := il (fun x y hx => hs x y (Get.left hx)) (fun x y hx => hk x y (Get.left hx))
    have ir := ir (fun x y hx => hs x y (Get.right hx)) (fun x y hx => hk x y (Get.right hx))
    have ht := tmplsR_eq b seek hot p q (e ▸ Tree.of_isSet (fs_isSet t)) (fun x hx => by
      rw [e, fs_has] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact ⟨k, sockOfNoun?_toNoun k⟩)
    simp only [C] at *
    unfold pathsR cmPaths
    simp only [hasInF_setHasN p cands hc, ht, il, ir]
    cases (if setHasN p cands = true then cmTemplates b seek (fun p a => Treap.has hot (Noun.cell p (A a))) p q else some none) with
    | none => rfl
    | some m =>
      cases m with
      | some a =>
        show some (some (Noun.cell p (Noun.atom a))) = some (some (Noun.cell (listNoun A (pathOfNoun p)) (Noun.atom a)))
        rw [hp]
      | none =>
        simp only [Option.bind_some]
        cases cmPaths b seek (fun p a => Treap.has hot (Noun.cell p (A a))) cands l with
        | none => rfl
        | some x => cases x <;> rfl

/-- **The restated function gives the noun of what the model function gives** on the nouns of the typed
registrations, where the keys of `core` are nouns of paths. -/
theorem coleMatchN_eq (b : Bell) (seek : Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) (hpaths : PathKeys (Treap.toNoun Treap.setNoun core)) :
    coleMatchN b seek core arms hot = (coleMatch b seek (Treap.toNoun Treap.setNoun core) (Treap.toNoun Treap.setNoun arms)
      (fun p a => Treap.has hot (C p (A a)))).map (Option.map Ring.toNoun) := by
  have hg : getF mugF b.fol (Treap.toNoun Treap.setNoun arms) = some (unitNoun Treap.setNoun (Treap.get arms b.fol)) :=
    FinMap.getF_toNoun Treap.setNoun arms b.fol
  have hp := fun cands hc => pathsR_eq b seek hot cands hc (Treap.toNoun Treap.setNoun core) (FinMap.isMap_toNoun Treap.setNoun core)
    (fun p q h => by
      obtain ⟨k, v, -, -, rfl⟩ := (FinMap.get_toNoun Treap.setNoun core p q).1 h
      exact ⟨v, rfl⟩) hpaths
  unfold coleMatchN coleMatch
  rw [hg, show getJuB arms b.fol = (Treap.get arms b.fol).getD Treap.empty from rfl]
  cases Treap.get arms b.fol with
  | none => simp [unitNoun, fs_empty, A]
  | some s =>
    simp only [unitNoun, Option.getD_some, C]
    split
    · rfl
    · exact hp _ (Tree.of_isSet (fs_isSet s))

/-! ## For the scripts -/

/-- `+has:in` on any noun where the loop answers. -/
theorem hasInN_link (lib : Lib) (k a : Noun) (t : Bool) (gul : Noun) (tr : Trace) (h : hasInF mugF k a = some t) :
    minkR lib gul tr (C Pill.in.has.battery (C k (C Pill.in.battery (C a Pill.layer2)))) Pill.in.has.battery
      = some (Tone.zero (flag t)) :=
  minkR_of_nock lib gul tr (has_in_gate Pill.layer2 gorIn_morIn_layer2.1 k a t h)

theorem capeOf_toNoun : ∀ {n : Noun} {c : Cape}, Cape.ofNoun? n = some c → c.toNoun = n
  | Noun.atom 0, c, h => by simp [Cape.ofNoun?] at h; subst h; rfl
  | Noun.atom 1, c, h => by simp [Cape.ofNoun?] at h; subst h; rfl
  | Noun.atom (_ + 2), c, h => by simp [Cape.ofNoun?] at h
  | Noun.cell x y, c, h => by
    simp only [Cape.ofNoun?, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨cx, hx, cy, hy, rfl⟩ := h
    simp [Cape.toNoun, capeOf_toNoun hx, capeOf_toNoun hy]

theorem sockOfNoun?_some {n : Noun} {s : Sock} (h : sockOfNoun? n = some s) : n = s.toNoun := by
  cases n with
  | atom v =>
    simp only [sockOfNoun?] at h
    split at h
    · cases h; subst_vars; rfl
    · cases h
  | cell c d =>
    simp only [sockOfNoun?, Option.map_eq_some_iff] at h
    obtain ⟨c', hc, rfl⟩ := h
    show Noun.cell c d = Noun.cell c'.toNoun d
    rw [capeOf_toNoun hc]

theorem listNoun_eq_nil (l : List Nat) : (listNoun A l = A 0) = (l.isEmpty = true) := by
  cases l <;> simp [listNoun, A, C]

theorem nil_eq_listNoun (l : List Nat) : (A 0 = listNoun A l) = (l.isEmpty = true) := by
  cases l <;> simp [listNoun, A, C]

/-! ## The restated functions on typed trees equal those on nouns -/

theorem STree.ofNoun?_some : ∀ {n : Noun} {t : STree}, STree.ofNoun? n = some t → t.toNoun = n
  | Noun.atom 0, t, h => by simp only [STree.ofNoun?, Option.some.injEq] at h; subst h; rfl
  | Noun.atom (_ + 1), t, h => by simp [STree.ofNoun?] at h
  | Noun.cell _ (Noun.atom _), t, h => by simp [STree.ofNoun?] at h
  | Noun.cell n (Noun.cell l r), t, h => by
    unfold STree.ofNoun? at h
    cases e1 : sockOfNoun? n <;> cases e2 : STree.ofNoun? l <;> cases e3 : STree.ofNoun? r <;>
      simp only [e1, e2, e3, reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    show C _ (C _ _) = C n (C l r)
    rw [← sockOfNoun?_some e1, STree.ofNoun?_some e2, STree.ofNoun?_some e3]

theorem PTree.ofNoun?_some : ∀ {n : Noun} {t : PTree}, PTree.ofNoun? n = some t → t.toNoun = n
  | Noun.atom 0, t, h => by simp only [PTree.ofNoun?, Option.some.injEq] at h; subst h; rfl
  | Noun.atom (_ + 1), t, h => by simp [PTree.ofNoun?] at h
  | Noun.cell (Noun.atom _) _, t, h => by simp [PTree.ofNoun?] at h
  | Noun.cell (Noun.cell _ _) (Noun.atom _), t, h => by simp [PTree.ofNoun?] at h
  | Noun.cell (Noun.cell p q) (Noun.cell l r), t, h => by
    unfold PTree.ofNoun? at h
    cases e1 : STree.ofNoun? q <;> cases e2 : PTree.ofNoun? l <;> cases e3 : PTree.ofNoun? r <;>
      simp only [e1, e2, e3, reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    show C (C p _) (C _ _) = C (C p q) (C l r)
    rw [STree.ofNoun?_some e1, PTree.ofNoun?_some e2, PTree.ofNoun?_some e3]

theorem STree.ofNoun?_of : ∀ a : Noun, Tree a → (∀ x, Has a x → ∃ s, sockOfNoun? x = some s) →
    ∃ t, STree.ofNoun? a = some t := by
  intro a h
  induction h with
  | nil => intro _; exact ⟨.nil, rfl⟩
  | @node n l r _ _ il ir =>
    intro hs
    obtain ⟨s, e⟩ := hs n (by unfold Has; rw [toMap_node]; exact Get.here)
    obtain ⟨l', hl⟩ := il fun x hx => hs x (by unfold Has at hx ⊢; rw [toMap_node]; exact Get.left hx)
    obtain ⟨r', hr⟩ := ir fun x hx => hs x (by unfold Has at hx ⊢; rw [toMap_node]; exact Get.right hx)
    refine ⟨.node s l' r', ?_⟩
    simp only [C]
    unfold STree.ofNoun?
    rw [e, hl, hr]

theorem PTree.ofNoun?_of : ∀ a : Noun, IsMap mugF a →
    (∀ p q, Get a p q → ∃ t : FinMap Sock Unit, q = Treap.setNoun t) → ∃ t, PTree.ofNoun? a = some t := by
  intro a h
  induction h with
  | nil => intro _; exact ⟨.nil, rfl⟩
  | @node p q l r _ _ _ _ il ir =>
    intro hs
    obtain ⟨t, e⟩ := hs p q Get.here
    obtain ⟨l', hl⟩ := il fun x y hx => hs x y (Get.left hx)
    obtain ⟨r', hr⟩ := ir fun x y hx => hs x y (Get.right hx)
    obtain ⟨q', hq⟩ := STree.ofNoun?_of q (e ▸ Tree.of_isSet (fs_isSet t)) (fun x hx => by
      rw [e, fs_has] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact ⟨k, sockOfNoun?_toNoun k⟩)
    refine ⟨.node p q' l' r', ?_⟩
    simp only [C]
    unfold PTree.ofNoun?
    rw [hq, hl, hr]

theorem tmplsT_eq (b : Bell) (seek : Cape) (hot path : Noun) :
    ∀ t : STree, tmplsT b seek hot path t = tmplsR b seek hot path t.toNoun
  | .nil => rfl
  | .node s l r => by
    have il := tmplsT_eq b seek hot path l
    have ir := tmplsT_eq b seek hot path r
    show _ = tmplsR b seek hot path (Noun.cell s.toNoun (Noun.cell l.toNoun r.toNoun))
    unfold tmplsT tmplsR
    simp only [sockOfNoun?_toNoun, il, ir]

theorem pathsT_eq (b : Bell) (seek : Cape) (hot cands : Noun) :
    ∀ t : PTree, pathsT b seek hot cands t = pathsR b seek hot cands t.toNoun
  | .nil => rfl
  | .node p q l r => by
    have il := pathsT_eq b seek hot cands l
    have ir := pathsT_eq b seek hot cands r
    show _ = pathsR b seek hot cands (Noun.cell (Noun.cell p q.toNoun) (Noun.cell l.toNoun r.toNoun))
    unfold pathsT pathsR
    simp only [tmplsT_eq, il, ir]

theorem PTree.ofMap_toNoun (core : FinMap Noun (FinMap Sock Unit)) :
    (PTree.ofMap core).toNoun = Treap.toNoun Treap.setNoun core := by
  obtain ⟨pt, hpt⟩ : ∃ pt, PTree.ofNoun? (Treap.toNoun Treap.setNoun core) = some pt :=
    PTree.ofNoun?_of _ (FinMap.isMap_toNoun Treap.setNoun core) (fun p q h => by
      obtain ⟨k, v, -, -, rfl⟩ := (FinMap.get_toNoun Treap.setNoun core p q).1 h
      exact ⟨v, rfl⟩)
  unfold PTree.ofMap
  rw [hpt]
  exact PTree.ofNoun?_some hpt

/-- **The restated function gives the noun of what the model function gives** on typed registrations, where the
keys of `core` are nouns of paths. -/
theorem coleMatchR_eq (b : Bell) (seek : Cape) (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit))
    (hot : FinMap Noun Unit) (hpaths : PathKeys (Treap.toNoun Treap.setNoun core)) :
    coleMatchR b seek core arms hot = (coleMatch b seek (Treap.toNoun Treap.setNoun core) (Treap.toNoun Treap.setNoun arms)
      (fun p a => Treap.has hot (C p (A a)))).map (Option.map Ring.toNoun) := by
  rw [← coleMatchN_eq b seek core arms hot hpaths]
  unfold coleMatchR coleMatchN
  split
  · rfl
  · rw [pathsT_eq, PTree.ofMap_toNoun]

end Link
end Formalization
