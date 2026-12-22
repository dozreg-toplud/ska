import lemmas.Link.Eval

/-!
# Link generator, part 3: the check of a dumped analysis (track LG1, a prototype)

A `Cert` is a nomm of the dump with the nouns as ids of the store, the callee bells as rows of the
table, and the rule of `Annot` where the nomm alone does not say it (`fold`, `six0`, `six1`, the
three ways a `%9` is compiled).  `nommOf` is the nomm it stands for.  `chk st tab n c k f` walks the
certificate and the formula `f` together under the knowledge `k` of the subject, and returns what
it knows of the product.  `chk_sound`: when it returns, the nomm satisfies `Annot` for the formula
on every set of subjects within `k`, and the products are within the answer.

A call's product is not known (`any`): this is the check "mode none" of tools/linkgen/check.py.
-/

namespace Formalization
namespace Link

open Nock SkaModel

inductive Cert where
  /-- `[1 v]` -/
  | lit (v : Ref)
  /-- a formula that `+know` folded to the literal `v` -/
  | fold (v : Ref)
  | cons (p q : Cert)
  | n0 (ax : Nat)
  | indirect (p q : Cert)
  | direct (p q : Cert) (j : Nat) (key : Option Ref)
  | n3 (p : Cert)
  | n4 (p : Cert)
  | n5 (p q : Cert)
  | n6 (p q r : Cert)
  /-- a `%6` whose condition is known to be `0`: the nomm of the first branch -/
  | six0 (c : Cert)
  | six1 (c : Cert)
  | n7 (p q : Cert)
  | n8 (p q : Cert)
  /-- `[9 ax c]`, a direct call of the row `j` -/
  | n9d (q : Cert) (ax j : Nat) (key : Option Ref)
  /-- `[9 ax c]`, a direct call of the row `j` whose formula the bake left as `[0 ax]` -/
  | n9u (q : Cert) (ax j : Nat) (key : Option Ref)
  /-- `[9 ax c]`, an indirect call -/
  | n9i (q : Cert) (ax : Nat)
  /-- `[9 ax c]` with the arm `g` inlined -/
  | n9inl (q : Cert) (ax g : Nat) (body : Cert)
  | n10 (ax : Nat) (p q : Cert)
  | n11s (tag : Nat) (q : Cert) (body : Ref)
  | n11d (tag : Nat) (p q : Cert) (body : Ref)
  | mean (p : Cert) (j : Nat) (q : Cert) (body : Ref) (key : Option Ref)
  /-- `[11 [%memo clue] body]`, a direct call of the row `j` -/
  | memo (j : Nat) (key : Option Ref) (body : Ref)
  /-- `[11 %bare ...]`, the formula `g` itself given to `+mink` -/
  | bare (g : Ref)

/-- A bell of the table: what its sock knows, its formula, the certificate of its nomm. -/
structure Row where
  k : K
  f : Nat
  c : Cert

/-! ## The sock of a knowledge -/

def K.cape : K → Cape
  | .atom _ => .yes
  | .lit _ => .yes
  | .cell a b => .cell a.cape b.cape
  | _ => .no

def K.data (st : Store) : K → Noun
  | .atom n => A n
  | .lit i => st.env i
  | .cell a b => C (a.data st) (b.data st)
  | _ => A 0

def K.isAny : K → Bool
  | .any => true
  | _ => false

/-- A knowledge that a normal sock has: no `void`, no cell that knows nothing. -/
def K.good : K → Bool
  | .void => false
  | .cell a b => a.good && b.good && !(a.isAny && b.isAny)
  | _ => true

theorem cape_isNo {k : K} (hg : k.good = true) : k.cape.isNo = k.isAny := by
  induction k with
  | any => rfl
  | void => cases hg
  | atom n => rfl
  | lit i => rfl
  | cell a b iha ihb =>
    simp only [K.good, Bool.and_eq_true, Bool.not_eq_true'] at hg
    simp only [K.cape, Cape.isNo, iha hg.1.1, ihb hg.1.2]
    rw [hg.2]; rfl

theorem fits_iff {st : Store} : ∀ {k : K} {y : Noun}, k.good = true →
    (FitsCape k.cape (k.data st) y ↔ den st k y) := by
  intro k
  induction k with
  | any => intro y _; exact Iff.rfl
  | void => intro y hg; cases hg
  | atom n => intro y _; exact Iff.rfl
  | lit i => intro y _; exact Iff.rfl
  | cell a b iha ihb =>
    intro y hg
    have hno := cape_isNo hg
    simp only [K.good, Bool.and_eq_true, Bool.not_eq_true'] at hg
    have hno' : (a.cape.isNo && b.cape.isNo) = false := by
      rw [cape_isNo hg.1.1, cape_isNo hg.1.2]; exact hg.2
    constructor
    · intro h
      rcases h with h | ⟨dh, dt, nh, nt, e1, e2, h1, h2⟩
      · rw [hno'] at h; cases h
      · cases e1
        exact ⟨nh, nt, e2, (iha hg.1.1).mp h1, (ihb hg.1.2).mp h2⟩
    · rintro ⟨h, t, rfl, h1, h2⟩
      exact Or.inr ⟨_, _, h, t, rfl, rfl, (iha hg.1.1).mpr h1, (ihb hg.1.2).mpr h2⟩

def bellOf (st : Store) (row : Row) : Bell := ⟨Sock.mk row.k.cape (row.k.data st), st.env row.f⟩

def bellAt (st : Store) (tab : Tr Row) (j : Nat) : Bell :=
  match tab.get j with
  | some row => bellOf st row
  | none => ⟨Sock.void, A 0⟩

theorem bellAt_eq {st : Store} {tab : Tr Row} {j : Nat} {row : Row} (h : tab.get j = some row) :
    bellAt st tab j = bellOf st row := by
  unfold bellAt; rw [h]

/-! ## The nomm of a certificate -/

def nommOf (st : Store) (tab : Tr Row) : Cert → Nomm
  | .lit v => .n1 (st.val v)
  | .fold v => .n1 (st.val v)
  | .cons p q => .cons (nommOf st tab p) (nommOf st tab q)
  | .n0 ax => .n0 ax
  | .indirect p q => .n2 (nommOf st tab p) (nommOf st tab q) none
  | .direct p q j key => .n2 (nommOf st tab p) (nommOf st tab q) (some (bellAt st tab j, key.map st.val))
  | .n3 p => .n3 (nommOf st tab p)
  | .n4 p => .n4 (nommOf st tab p)
  | .n5 p q => .n5 (nommOf st tab p) (nommOf st tab q)
  | .n6 p q r => .n6 (nommOf st tab p) (nommOf st tab q) (nommOf st tab r)
  | .six0 c => nommOf st tab c
  | .six1 c => nommOf st tab c
  | .n7 p q => .n7 (nommOf st tab p) (nommOf st tab q)
  | .n8 p q => .n7 (.cons (nommOf st tab p) (.n0 1)) (nommOf st tab q)
  | .n9d q _ j key => .n7 (nommOf st tab q)
      (.n2 (.n0 1) (.n1 (bellAt st tab j).fol) (some (bellAt st tab j, key.map st.val)))
  | .n9u q ax j key => .n7 (nommOf st tab q)
      (.n2 (.n0 1) (.n0 ax) (some (bellAt st tab j, key.map st.val)))
  | .n9i q ax => .n7 (nommOf st tab q) (.n2 (.n0 1) (.n0 ax) none)
  | .n9inl q _ _ body => .n7 (nommOf st tab q) (.n7 (.n0 1) (nommOf st tab body))
  | .n10 ax p q => .n10 ax (nommOf st tab p) (nommOf st tab q)
  | .n11s tag q body => .n11s tag (nommOf st tab q) (st.val body)
  | .n11d tag p q body => .n11d tag (nommOf st tab p) (nommOf st tab q) (st.val body)
  | .mean p j q body key => .mean (nommOf st tab p) (bellAt st tab j) (nommOf st tab q) (st.val body)
      (key.map st.val)
  | .memo j key body => .n2 (.n0 1) (.n1 (st.val body)) (some (bellAt st tab j, key.map st.val))
  | .bare g => .n2 (.n0 1) (.n1 (st.val g)) none

/-! ## The check -/

def Ref.beq : Ref → Ref → Bool
  | .a n, .a m => Nat.beq n m
  | .r i, .r j => Nat.beq i j
  | _, _ => false

theorem Ref.beq_eq {a b : Ref} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [Ref.beq] at h <;> first | (subst h; rfl) | skip

/-- Go on when the test holds. -/
def gd {α : Type} (b : Bool) (x : Option α) : Option α := bif b then x else none

theorem gd_some {α : Type} {b : Bool} {x : Option α} {r : α} (h : gd b x = some r) :
    b = true ∧ x = some r := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

def chk (st : Store) (tab : Tr Row) (n : Nat) : Cert → K → Ref → Option K
  | .lit v, _, f => (st.arg 1 f).bind fun v' => gd (v'.beq v) (some (K.ofRef v))
  | .fold v, k, f => (ev st n k f).bind fun r => gd (r.isRef st v) (some (K.ofRef v))
  | .cons p q, k, f => (st.cell? f).bind fun ht => (st.cell? ht.1).bind fun _ =>
      (chk st tab n p k ht.1).bind fun a => (chk st tab n q k ht.2).bind fun b => some (K.mkCell a b)
  | .n0 ax, k, f => (st.arg 0 f).bind fun t => gd (t.beq (.a ax))
      (some (match axisPath ax with
        | some p => K.slotP st p k
        | none => .void))
  | .indirect p q, k, f => (st.arg2 2 f).bind fun bc => (chk st tab n p k bc.1).bind fun _ =>
      (chk st tab n q k bc.2).bind fun _ => some .any
  | .direct p q j _, k, f => (st.arg2 2 f).bind fun bc => (tab.get j).bind fun row =>
      (chk st tab n p k bc.1).bind fun S => (chk st tab n q k bc.2).bind fun G =>
        gd (G.isRef st (.r row.f) && S.le st row.k) (some .any)
  | .n3 p, k, f => (st.arg 3 f).bind fun b => (chk st tab n p k b).bind fun _ => some .any
  | .n4 p, k, f => (st.arg 4 f).bind fun b => (chk st tab n p k b).bind fun _ => some .any
  | .n5 p q, k, f => (st.arg2 5 f).bind fun bc => (chk st tab n p k bc.1).bind fun _ =>
      (chk st tab n q k bc.2).bind fun _ => some .any
  | .n6 p q r, k, f => (st.arg2 6 f).bind fun bcd => (st.cell? bcd.2).bind fun cd =>
      (chk st tab n p k bcd.1).bind fun _ => (chk st tab n q k cd.1).bind fun a =>
        (chk st tab n r k cd.2).bind fun b => some (K.join a b)
  | .six0 c, k, f => (st.arg2 6 f).bind fun bcd => (st.cell? bcd.2).bind fun cd =>
      (ev st n k bcd.1).bind fun cv => gd (cv.isRef st (.a 0)) (chk st tab n c k cd.1)
  | .six1 c, k, f => (st.arg2 6 f).bind fun bcd => (st.cell? bcd.2).bind fun cd =>
      (ev st n k bcd.1).bind fun cv => gd (cv.isRef st (.a 1)) (chk st tab n c k cd.2)
  | .n7 p q, k, f => (st.arg2 7 f).bind fun bc => (chk st tab n p k bc.1).bind fun S =>
      chk st tab n q S bc.2
  | .n8 p q, k, f => (st.arg2 8 f).bind fun bc => (chk st tab n p k bc.1).bind fun S =>
      chk st tab n q (K.mkCell S k) bc.2
  | .n9d q ax j _, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((tab.get j).bind fun row => (axisPath ax).bind fun p => (chk st tab n q k ac.2).bind fun S =>
        (K.slotD st p S).bind fun G => gd (G.isRef st (.r row.f) && S.le st row.k) (some .any))
  | .n9u q ax j _, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((tab.get j).bind fun row => (axisPath ax).bind fun p => (chk st tab n q k ac.2).bind fun S =>
        (K.slotD st p S).bind fun G => gd (G.isRef st (.r row.f) && S.le st row.k) (some .any))
  | .n9i q ax, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((chk st tab n q k ac.2).bind fun _ => some .any)
  | .n9inl q ax g body, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((axisPath ax).bind fun p => (chk st tab n q k ac.2).bind fun S =>
        (K.slotD st p S).bind fun G => gd (G.isRef st (.r g)) (chk st tab n body S (.r g)))
  | .n10 ax p q, k, f => (st.arg2 10 f).bind fun at' => (st.cell? at'.1).bind fun av =>
      gd (av.1.beq (.a ax)) ((axisPath ax).bind fun pa => (chk st tab n p k av.2).bind fun V =>
        (chk st tab n q k at'.2).bind fun T => some (K.editP st pa V T))
  | .n11s tag q body, k, f => (st.arg2 11 f).bind fun hn =>
      gd (hn.1.beq (.a tag) && hn.2.beq body) (chk st tab n q k hn.2)
  | .n11d tag p q body, k, f => (st.arg2 11 f).bind fun hn => (st.cell? hn.1).bind fun tc =>
      gd (tc.1.beq (.a tag) && hn.2.beq body)
        ((chk st tab n p k tc.2).bind fun _ => chk st tab n q k hn.2)
  | .mean p j q body _, k, f => (st.arg2 11 f).bind fun hn => (st.cell? hn.1).bind fun tc =>
      (tab.get j).bind fun row => gd (tc.1.beq (.a Tag.mean) && hn.2.beq body)
        ((chk st tab n p k tc.2).bind fun S => (K.slotD st [false] S).bind fun G =>
          gd (G.isRef st (.r row.f) && S.le st row.k) (chk st tab n q k hn.2))
  | .memo j _ body, k, f => (st.arg2 11 f).bind fun hn => (st.cell? hn.1).bind fun tc =>
      (tab.get j).bind fun row =>
        gd (tc.1.beq (.a Tag.memo) && hn.2.beq body && body.beq (.r row.f) && k.le st row.k)
          ((ev st n k tc.2).bind fun _ => some .any)
  | .bare g, _, f => (st.arg2 11 f).bind fun hn =>
      gd (hn.1.beq (.a Tag.bare) && f.beq g) (some .any)

/-! ## Soundness -/

/-- What `chk` promises of a certificate on a formula. -/
def Sound (lib : Lib) (st : Store) (code : Bell → Option Nomm) (k : K) (f : Noun) (nm : Nomm) (r : K) :
    Prop :=
  (∀ P : Noun → Prop, (∀ x, P x → den st k x) → Annot lib code P f nm) ∧
  (∀ x gul y, den st k x → Mink lib gul [] x f (Tone.zero y) → den st r y)

theorem tot_mink {lib : Lib} {st : Store} {k r : K} {f : Noun} (h : Tot lib st k f r) {x : Noun}
    (hx : den st k x) (gul : Noun) : ∃ y, Mink lib gul [] x f (Tone.zero y) ∧ den st r y := by
  obtain ⟨y, m, hy⟩ := h x hx gul
  exact ⟨y, M_iff.mp m, hy⟩

theorem slot?_path {ax : Nat} {x y : Noun} (h : slot? ax x = some y) :
    ∃ p, axisPath ax = some p ∧ slotAtPath x p = some y := by
  unfold slot? at h
  cases hp : axisPath ax with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, h⟩

theorem chk_sound (lib : Lib) {st : Store} (hS : st.OK) (tab : Tr Row) (n : Nat)
    (code : Bell → Option Nomm)
    (hcode : ∀ j row, tab.get j = some row → ∃ nb, code (bellOf st row) = some nb)
    (hgood : ∀ j row, tab.get j = some row → row.k.good = true) :
    ∀ (c : Cert) (k : K) (f : Ref) (r : K), chk st tab n c k f = some r →
      Sound lib st code k (st.val f) (nommOf st tab c) r := by
  intro c
  induction c with
  | lit v =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    cases h
    have := Ref.beq_eq hb
    subst this
    rw [Store.arg_sound hS hv]
    exact ⟨fun P _ => Annot.n1, fun x gul y _ hm => den_ofRef.mpr (mink_inv_n1 hm)⟩
  | fold v =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨r', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    cases h
    have ht := ev_sound lib hS _ _ _ _ hv
    refine ⟨fun P hP => Annot.fold fun x gul hx => ?_, fun x gul y hx hm => ?_⟩
    · obtain ⟨y, m, hy⟩ := tot_mink ht (hP x hx) gul
      rw [← isRef_sound hS _ _ _ hb hy]; exact m
    · obtain ⟨y', m, hy⟩ := tot_mink ht hx gul
      cases Mink.det hm m
      exact den_ofRef.mpr (isRef_sound hS _ _ _ hb hy)
  | cons p q ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨hd, tl⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h1, h2⟩, hc2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have e2 := Store.cell?_sound hS hc2
    obtain ⟨A1, B1⟩ := ihp _ _ _ ha
    obtain ⟨A2, B2⟩ := ihq _ _ _ hb
    rw [Store.cell?_sound hS hc]
    simp only at e2 A1 B1 A2 B2 ⊢
    rw [e2] at A1 B1 ⊢
    refine ⟨fun P hP => Annot.cons (A1 P hP) (A2 P hP), fun x gul y hx hm => ?_⟩
    obtain ⟨p1, p2, rfl, m1, m2⟩ := mink_inv_cons hm
    exact den_mkCell (B1 x gul p1 hx m1) (B2 x gul p2 hx m2)
  | n0 ax =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    cases h
    have := Ref.beq_eq hb
    subst this
    rw [Store.arg_sound hS ht]
    refine ⟨fun P _ => Annot.n0, fun x gul y hx hm => ?_⟩
    obtain ⟨p, hp, hy⟩ := slot?_path (mink_inv_n0 hm)
    rw [hp]
    exact slotP_sound hS p k x y hx hy
  | indirect p q ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.arg2_sound hS hc]
    exact ⟨fun P hP => Annot.indirect ((ihp _ _ _ ha).1 P hP) ((ihq _ _ _ hb).1 P hP),
      fun _ _ _ _ _ => trivial⟩
  | direct p q j key ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    cases h
    simp only [Bool.and_eq_true] at hg
    rw [Store.arg2_sound hS hc]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    refine ⟨fun P hP => ?_, fun _ _ _ _ _ => trivial⟩
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.direct ((ihp _ _ _ ha).1 P hP) ((ihq _ _ _ hb).1 P hP) hnb ?_ ?_
    · intro x gul y hx hm
      exact (fits_iff (hgood j row hrow)).mpr
        (le_sound hS _ _ _ hg.2 ((ihp _ _ _ ha).2 x gul y (hP x hx) hm))
    · intro x gul g hx hm
      exact isRef_sound hS _ _ _ hg.1 ((ihq _ _ _ hb).2 x gul g (hP x hx) hm)
  | n3 p ihp =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.arg_sound hS hc]
    exact ⟨fun P hP => Annot.n3 ((ihp _ _ _ ha).1 P hP), fun _ _ _ _ _ => trivial⟩
  | n4 p ihp =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.arg_sound hS hc]
    exact ⟨fun P hP => Annot.n4 ((ihp _ _ _ ha).1 P hP), fun _ _ _ _ _ => trivial⟩
  | n5 p q ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.arg2_sound hS hc]
    exact ⟨fun P hP => Annot.n5 ((ihp _ _ _ ha).1 P hP) ((ihq _ _ _ hb).1 P hP),
      fun _ _ _ _ _ => trivial⟩
  | n6 p q r' ihp ihq ihr =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, hd, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS hcd]
    refine ⟨fun P hP => Annot.n6 ((ihp _ _ _ ha).1 P hP) ((ihq _ _ _ hb).1 P hP) ((ihr _ _ _ hd).1 P hP),
      fun x gul y hx hm => ?_⟩
    rcases mink_inv_n6 hm with m | m
    · exact join_sound _ _ _ (Or.inl ((ihq _ _ _ hb).2 x gul y hx m))
    · exact join_sound _ _ _ (Or.inr ((ihr _ _ _ hd).2 x gul y hx m))
  | six0 c ih =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    have ht := ev_sound lib hS _ _ _ _ hcv
    have h0 : ∀ x gul, den st k x → M lib gul x (st.val b) (A 0) := by
      intro x gul hx
      obtain ⟨y, m, hy⟩ := ht x hx gul
      have e := isRef_sound hS _ (.a 0) _ hg hy
      subst e; exact m
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS hcd]
    refine ⟨fun P hP => Annot.six0 (fun x gul hx => M_iff.mp (h0 x gul (hP x hx))) ((ih _ _ _ h).1 P hP),
      fun x gul y hx hm => (ih _ _ _ h).2 x gul y hx (M_iff.mp ?_)⟩
    have hm' := M_iff.mpr hm
    have h1 := h0 x gul hx
    unfold M at hm' h1 ⊢
    rw [minkR_op6, h1, tbind_zero] at hm'
    exact hm'
  | six1 c ih =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    have ht := ev_sound lib hS _ _ _ _ hcv
    have h0 : ∀ x gul, den st k x → M lib gul x (st.val b) (A 1) := by
      intro x gul hx
      obtain ⟨y, m, hy⟩ := ht x hx gul
      have e := isRef_sound hS _ (.a 1) _ hg hy
      subst e; exact m
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS hcd]
    refine ⟨fun P hP => Annot.six1 (fun x gul hx => M_iff.mp (h0 x gul (hP x hx))) ((ih _ _ _ h).1 P hP),
      fun x gul y hx hm => (ih _ _ _ h).2 x gul y hx (M_iff.mp ?_)⟩
    have hm' := M_iff.mpr hm
    have h1 := h0 x gul hx
    unfold M at hm' h1 ⊢
    rw [minkR_op6, h1, tbind_zero] at hm'
    exact hm'
  | n7 p q ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.arg2_sound hS hc]
    refine ⟨fun P hP => Annot.n7 ((ihp _ _ _ ha).1 P hP) ((ihq _ _ _ h).1 _ ?_), fun x gul y hx hm => ?_⟩
    · rintro y ⟨x, gul, hx, hm⟩
      exact (ihp _ _ _ ha).2 x gul y (hP x hx) hm
    · obtain ⟨s', m1, m2⟩ := mink_inv_n7 hm
      exact (ihq _ _ _ h).2 s' gul y ((ihp _ _ _ ha).2 x gul s' hx m1) m2
  | n8 p q ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.arg2_sound hS hc]
    refine ⟨fun P hP => Annot.n8 ((ihp _ _ _ ha).1 P hP) ((ihq _ _ _ h).1 _ ?_), fun x gul y hx hm => ?_⟩
    · rintro z ⟨x, y, gul, hx, hm, rfl⟩
      exact den_mkCell ((ihp _ _ _ ha).2 x gul y (hP x hx) hm) (hP x hx)
    · obtain ⟨s', m1, m2⟩ := mink_inv_n8 hm
      exact (ihq _ _ _ h).2 _ gul y (den_mkCell ((ihp _ _ _ ha).2 x gul s' hx m1) hx) m2
  | n9d q ax j key ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    cases h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    rw [Store.arg2_sound hS hc]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    refine ⟨fun P hP => ?_, fun _ _ _ _ _ => trivial⟩
    simp only [nommOf, bellAt_eq hrow]
    have hI : ∀ s, Img lib P (st.val c) s → den st S s := by
      rintro s ⟨x, gul, hx, hm⟩
      exact (ihq _ _ _ ha).2 x gul s (hP x hx) hm
    have harm : ∀ s, den st S s → slot? ax s = some (st.env row.f) := by
      intro s hs
      obtain ⟨y, hy, hGy⟩ := slotD_slot hS hp hG hs
      rw [hy, isRef_sound hS _ _ _ hg.1 hGy]; rfl
    refine Annot.n9 ((ihq _ _ _ ha).1 P hP) (Annot.direct Annot.n0 (Annot.fold ?_) hnb ?_ ?_)
    · intro s gul hs
      exact mink_mk_n0 (harm s (hI s hs))
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      exact (fits_iff (hgood j row hrow)).mpr (le_sound hS _ _ _ hg.2 (hI s hs))
    · intro s gul g hs hm
      have e := mink_inv_n0 hm
      rw [harm s (hI s hs)] at e
      cases e; rfl
  | n9u q ax j key ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    cases h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    rw [Store.arg2_sound hS hc]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    refine ⟨fun P hP => ?_, fun _ _ _ _ _ => trivial⟩
    simp only [nommOf, bellAt_eq hrow]
    have hI : ∀ s, Img lib P (st.val c) s → den st S s := by
      rintro s ⟨x, gul, hx, hm⟩
      exact (ihq _ _ _ ha).2 x gul s (hP x hx) hm
    have harm : ∀ s, den st S s → slot? ax s = some (st.env row.f) := by
      intro s hs
      obtain ⟨y, hy, hGy⟩ := slotD_slot hS hp hG hs
      rw [hy, isRef_sound hS _ _ _ hg.1 hGy]; rfl
    refine Annot.n9 ((ihq _ _ _ ha).1 P hP) (Annot.direct Annot.n0 Annot.n0 hnb ?_ ?_)
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      exact (fits_iff (hgood j row hrow)).mpr (le_sound hS _ _ _ hg.2 (hI s hs))
    · intro s gul g hs hm
      have e := mink_inv_n0 hm
      rw [harm s (hI s hs)] at e
      cases e; rfl
  | n9i q ax ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have := Ref.beq_eq hax
    subst this
    rw [Store.arg2_sound hS hc]
    exact ⟨fun P hP => Annot.n9 ((ihq _ _ _ ha).1 P hP) (Annot.indirect Annot.n0 Annot.n0),
      fun _ _ _ _ _ => trivial⟩
  | n9inl q ax g body ihq ihb =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    have := Ref.beq_eq hax
    subst this
    rw [Store.arg2_sound hS hc]
    have harm : ∀ s, den st S s → slot? ax s = some (st.env g) := by
      intro s hs
      obtain ⟨y, hy, hGy⟩ := slotD_slot hS hp hG hs
      rw [hy, isRef_sound hS _ _ _ hg hGy]; rfl
    refine ⟨fun P hP => ?_, fun x gul y hx hm => ?_⟩
    · have hI : ∀ s, Img lib P (st.val c) s → den st S s := by
        rintro s ⟨x, gul, hx, hm⟩
        exact (ihq _ _ _ ha).2 x gul s (hP x hx) hm
      refine Annot.n9 ((ihq _ _ _ ha).1 P hP) (Annot.inline (g := st.env g) Annot.n0 ?_ ((ihb _ _ _ hfin).1 _ ?_))
      · intro s gul hs
        exact mink_mk_n0 (harm s (hI s hs))
      · rintro y ⟨s, gul, hs, hm⟩
        have e := mink_inv_n0 hm
        simp at e
        subst e
        exact hI s hs
    · obtain ⟨core, arm, m1, e, m2⟩ := mink_inv_n9 hm
      have hcore := (ihq _ _ _ ha).2 x gul core hx m1
      rw [harm core hcore] at e
      cases e
      exact (ihb _ _ _ hfin).2 core gul y hcore m2
  | n10 ax p q ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨av, tg⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, v⟩, hav, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨pa, hpa, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have := Ref.beq_eq hax
    subst this
    have h0 : ax ≠ 0 := by
      intro h0; subst h0; cases hpa
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS hav]
    refine ⟨fun P hP => Annot.n10 h0 ((ihp _ _ _ hV).1 P hP) ((ihq _ _ _ hT).1 P hP),
      fun x gul y hx hm => ?_⟩
    obtain ⟨tgv, vv, m1, m2, e⟩ := mink_inv_n10 hm
    unfold edit? at e
    rw [hpa] at e
    exact editP_sound hS pa V T vv tgv y ((ihq _ _ _ hT).2 x gul tgv hx m1)
      ((ihp _ _ _ hV).2 x gul vv hx m2) e
  | n11s tag q body ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    rw [Store.arg2_sound hS hc]
    exact ⟨fun P hP => Annot.n11s ((ihq _ _ _ hfin).1 P hP),
      fun x gul y hx hm => (ihq _ _ _ hfin).2 x gul y hx (mink_inv_n11s hm)⟩
  | n11d tag p q body ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨cv, hcv, hfin⟩ := Option.bind_eq_some_iff.mp h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS htc]
    exact ⟨fun P hP => Annot.n11d ((ihp _ _ _ hcv).1 P hP) ((ihq _ _ _ hfin).1 P hP),
      fun x gul y hx hm => (ihq _ _ _ hfin).2 x gul y hx (mink_inv_n11d hm).2⟩
  | mean p j q body key ihp ihq =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨S, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg2, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg hg2
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS htc]
    refine ⟨fun P hP => ?_, fun x gul y hx hm => (ihq _ _ _ hfin).2 x gul y hx (mink_inv_n11d hm).2⟩
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.mean ((ihp _ _ _ hcv).1 P hP) ((ihq _ _ _ hfin).1 P hP) (hcode j row hrow) ?_ ?_
    · intro x gul y hx hm
      exact (fits_iff (hgood j row hrow)).mpr
        (le_sound hS _ _ _ hg2.2 ((ihp _ _ _ hcv).2 x gul y (hP x hx) hm))
    · intro x gul y hx hm
      have hs := (ihp _ _ _ hcv).2 x gul y (hP x hx) hm
      obtain ⟨z, hz, hGz⟩ := slotD_sound hS [false] S G y hG hs
      have e := isRef_sound hS _ _ _ hg2.1 hGz
      cases y with
      | atom a => cases hz
      | cell hd tl =>
        simp only [slotAtPath, Option.some.injEq] at hz
        subst hz
        exact ⟨tl, by rw [e]; rfl⟩
  | memo j key body =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1.1.1
    subst this
    have := Ref.beq_eq hg.1.1.2
    subst this
    have := Ref.beq_eq hg.1.2
    subst this
    have ht := ev_sound lib hS _ _ _ _ hcv
    rw [Store.arg2_sound hS hc, Store.cell?_sound hS htc]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    refine ⟨fun P hP => ?_, fun _ _ _ _ _ => trivial⟩
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.memo (fun x gul hx => ?_) (Annot.direct Annot.n0 Annot.n1 hnb ?_ ?_)
    · obtain ⟨y, m, _⟩ := tot_mink ht (hP x hx) gul
      exact ⟨y, m⟩
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      exact (fits_iff (hgood j row hrow)).mpr (le_sound hS _ _ _ hg.2 (hP s hs))
    · intro s gul g hs hm
      exact mink_inv_n1 hm
  | bare g =>
    intro k f r h
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    cases h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    refine ⟨fun P hP => ?_, fun _ _ _ _ _ => trivial⟩
    simp only [nommOf]
    refine Annot.bare ?_
    rw [Store.arg2_sound hS hc]
    show isBare (C (A 11) (C (A Tag.bare) _)) = true
    simp [isBare]

end Link
end Formalization
