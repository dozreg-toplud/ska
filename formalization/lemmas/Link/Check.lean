import lemmas.Link.Eval
import lemmas.Link.Vars

/-!
# Link generator, part 3: the check of a dumped analysis (track LG1; claims with provenance: track PIL)

A `Cert` is a nomm of the dump with the nouns as ids of the store, the callee bells as rows of the
table, and the rule of `Annot` where the nomm alone does not say it (`fold`, `six0`, `six1`, the
three ways a `%9` is compiled).  `nommOf` is the nomm it stands for.  `chk st tab n base c k f` walks
the certificate and the formula `f` together under the knowledge `k` of the subject, and returns what
it knows of the product.

**Claims.**  A row of the table has a claim `cl`: a knowledge of the bell's product, over the bell's
subject (the part of the subject at axis `a` is the literal `base + a`, `lemmas/Link/Vars.lean`).  A
direct call's product is the callee's claim, with the caller's knowledge of the call's subject put for
the variables (`K.subst`).  A claim is never trusted: `claims_mink` proves every claim of a table whose
rows pass the walk from the seeded sock (`K.seed`) with a product within the claim.  The walk runs on
the store extended by the parts of a subject (`Store.withVars`); it never reads the nouns of a store
(`Store.Same.chk`), so one run of the kernel serves every subject.

Soundness is two theorems.  `chk_prod`: the product of a run is within the answer, for runs of `+mink`
of a bounded depth (`EN`), the callees' claims taken one level below; `claims_fuel` closes the circle
by induction on the depth.  `chk_annot`: the nomm satisfies `Annot` for the formula on every set of
subjects within the knowledge, each in its own store; its side conditions are `chk_prod`'s.

A `%6` whose test is known to be 0 or 1 has the product of that branch (`K.pick6`); the other branch
is still checked.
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
  /-- the claim: what is known of the product, over the subject (`K.lit (base + axis)`) -/
  cl : K := K.any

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

def chk (st : Store) (tab : Tr Row) (n base : Nat) : Cert → K → Ref → Option K
  | .lit v, _, f => (st.arg 1 f).bind fun v' => gd (v'.beq v) (some (K.ofRef v))
  | .fold v, k, f => (ev st n k f).bind fun r => gd (r.isRef st v && v.lt base) (some (K.ofRef v))
  | .cons p q, k, f => (st.cell? f).bind fun ht => (st.cell? ht.1).bind fun _ =>
      (chk st tab n base p k ht.1).bind fun a => (chk st tab n base q k ht.2).bind fun b => some (K.mkCell a b)
  | .n0 ax, k, f => (st.arg 0 f).bind fun t => gd (t.beq (.a ax))
      (some (match axisPath ax with
        | some p => K.slotP st p k
        | none => .void))
  | .indirect p q, k, f => (st.arg2 2 f).bind fun bc => (chk st tab n base p k bc.1).bind fun _ =>
      (chk st tab n base q k bc.2).bind fun _ => some .any
  | .direct p q j _, k, f => (st.arg2 2 f).bind fun bc => (tab.get j).bind fun row =>
      (chk st tab n base p k bc.1).bind fun S => (chk st tab n base q k bc.2).bind fun G =>
        gd (G.isRef st (.r row.f) && S.le st row.k) (some (K.subst st base S row.cl))
  | .n3 p, k, f => (st.arg 3 f).bind fun b => (chk st tab n base p k b).bind fun _ => some .any
  | .n4 p, k, f => (st.arg 4 f).bind fun b => (chk st tab n base p k b).bind fun _ => some .any
  | .n5 p q, k, f => (st.arg2 5 f).bind fun bc => (chk st tab n base p k bc.1).bind fun _ =>
      (chk st tab n base q k bc.2).bind fun _ => some .any
  | .n6 p q r, k, f => (st.arg2 6 f).bind fun bcd => (st.cell? bcd.2).bind fun cd =>
      (chk st tab n base p k bcd.1).bind fun c => (chk st tab n base q k cd.1).bind fun a =>
        (chk st tab n base r k cd.2).bind fun b => some (K.pick6 st c a b)
  | .six0 c, k, f => (st.arg2 6 f).bind fun bcd => (st.cell? bcd.2).bind fun cd =>
      (ev st n k bcd.1).bind fun cv => gd (cv.isRef st (.a 0)) (chk st tab n base c k cd.1)
  | .six1 c, k, f => (st.arg2 6 f).bind fun bcd => (st.cell? bcd.2).bind fun cd =>
      (ev st n k bcd.1).bind fun cv => gd (cv.isRef st (.a 1)) (chk st tab n base c k cd.2)
  | .n7 p q, k, f => (st.arg2 7 f).bind fun bc => (chk st tab n base p k bc.1).bind fun S =>
      chk st tab n base q S bc.2
  | .n8 p q, k, f => (st.arg2 8 f).bind fun bc => (chk st tab n base p k bc.1).bind fun S =>
      chk st tab n base q (K.mkCell S k) bc.2
  | .n9d q ax j _, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((tab.get j).bind fun row => (axisPath ax).bind fun p => (chk st tab n base q k ac.2).bind fun S =>
        (K.slotD st p S).bind fun G => gd (G.isRef st (.r row.f) && S.le st row.k) (some (K.subst st base S row.cl)))
  | .n9u q ax j _, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((tab.get j).bind fun row => (axisPath ax).bind fun p => (chk st tab n base q k ac.2).bind fun S =>
        (K.slotD st p S).bind fun G => gd (G.isRef st (.r row.f) && S.le st row.k) (some (K.subst st base S row.cl)))
  | .n9i q ax, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((chk st tab n base q k ac.2).bind fun _ => some .any)
  | .n9inl q ax g body, k, f => (st.arg2 9 f).bind fun ac => gd (ac.1.beq (.a ax))
      ((axisPath ax).bind fun p => (chk st tab n base q k ac.2).bind fun S =>
        (K.slotD st p S).bind fun G => gd (G.isRef st (.r g) && Nat.blt g base) (chk st tab n base body S (.r g)))
  | .n10 ax p q, k, f => (st.arg2 10 f).bind fun at' => (st.cell? at'.1).bind fun av =>
      gd (av.1.beq (.a ax)) ((axisPath ax).bind fun pa => (chk st tab n base p k av.2).bind fun V =>
        (chk st tab n base q k at'.2).bind fun T => some (K.editP st pa V T))
  | .n11s tag q body, k, f => (st.arg2 11 f).bind fun hn =>
      gd (hn.1.beq (.a tag) && hn.2.beq body) (chk st tab n base q k hn.2)
  | .n11d tag p q body, k, f => (st.arg2 11 f).bind fun hn => (st.cell? hn.1).bind fun tc =>
      gd (tc.1.beq (.a tag) && hn.2.beq body)
        ((chk st tab n base p k tc.2).bind fun _ => chk st tab n base q k hn.2)
  | .mean p j q body _, k, f => (st.arg2 11 f).bind fun hn => (st.cell? hn.1).bind fun tc =>
      (tab.get j).bind fun row => gd (tc.1.beq (.a Tag.mean) && hn.2.beq body)
        ((chk st tab n base p k tc.2).bind fun S => (K.slotD st [false] S).bind fun G =>
          gd (G.isRef st (.r row.f) && S.le st row.k) (chk st tab n base q k hn.2))
  | .memo j _ body, k, f => (st.arg2 11 f).bind fun hn => (st.cell? hn.1).bind fun tc =>
      (tab.get j).bind fun row =>
        gd (tc.1.beq (.a Tag.memo) && hn.2.beq body && body.beq (.r row.f) && k.le st row.k)
          ((ev st n k tc.2).bind fun _ => some (K.subst st base k row.cl))
  | .bare g, _, f => (st.arg2 11 f).bind fun hn =>
      gd (hn.1.beq (.a Tag.bare) && f.beq g) (some .any)

/-! ## The check does not read the nouns of a store -/

/-- Two stores with the same shape: they may differ in their nouns. -/
structure Store.Same (s1 s2 : Store) : Prop where
  kids : s1.kids = s2.kids
  kidsW : s1.kidsW = s2.kidsW

theorem same_withVars (st : Store) (base : Nat) (x : Noun) (c : Nat) (x' : Noun) (c' : Nat) :
    (st.withVars base x c).Same (st.withVars base x' c') := ⟨rfl, rfl⟩

theorem Store.Same.cell? {s1 s2 : Store} (h : s1.Same s2) : s1.cell? = s2.cell? := by
  funext r; cases r <;> simp [Store.cell?, h.kids]

theorem Store.Same.arg {s1 s2 : Store} (h : s1.Same s2) : s1.arg = s2.arg := by
  funext op f; simp only [Store.arg, h.cell?]

theorem Store.Same.arg2 {s1 s2 : Store} (h : s1.Same s2) : s1.arg2 = s2.arg2 := by
  funext op f; simp only [Store.arg2, h.arg, h.cell?]

theorem Store.Same.split {s1 s2 : Store} (h : s1.Same s2) : K.split s1 = K.split s2 := by
  funext k; cases k <;> simp [K.split, h.kids]

theorem Store.Same.parts {s1 s2 : Store} (h : s1.Same s2) : K.parts s1 = K.parts s2 := by
  funext k; simp only [K.parts, h.split, h.kidsW]

theorem Store.Same.slotP {s1 s2 : Store} (h : s1.Same s2) : K.slotP s1 = K.slotP s2 := by
  funext p
  induction p with
  | nil => rfl
  | cons b rest ih => funext k; simp only [K.slotP, h.parts, ih]

theorem Store.Same.slotD {s1 s2 : Store} (h : s1.Same s2) : K.slotD s1 = K.slotD s2 := by
  funext p
  induction p with
  | nil => rfl
  | cons b rest ih => funext k; simp only [K.slotD, h.split, ih]

theorem Store.Same.editP {s1 s2 : Store} (h : s1.Same s2) : K.editP s1 = K.editP s2 := by
  funext p
  induction p with
  | nil => rfl
  | cons b rest ih => funext v k; simp only [K.editP, h.parts, ih]

theorem Store.Same.editD {s1 s2 : Store} (h : s1.Same s2) : K.editD s1 = K.editD s2 := by
  funext p
  induction p with
  | nil => rfl
  | cons b rest ih => funext v k; simp only [K.editD, h.split, ih]

theorem Store.Same.isRef {s1 s2 : Store} (h : s1.Same s2) : K.isRef s1 = K.isRef s2 := by
  funext k
  induction k with
  | cell a b iha ihb => funext r; cases r <;> simp only [K.isRef, h.kids, iha, ihb]
  | _ => funext r; cases r <;> rfl

theorem Store.Same.le {s1 s2 : Store} (h : s1.Same s2) : K.le s1 = K.le s2 := by
  funext a b
  induction b generalizing a with
  | cell b1 b2 ih1 ih2 => cases a <;> simp only [K.le, h.split, ih1, ih2]
  | _ => cases a <;> simp only [K.le, h.isRef]

theorem Store.Same.subst {s1 s2 : Store} (h : s1.Same s2) : K.subst s1 = K.subst s2 := by
  funext base S k
  induction k with
  | cell a b iha ihb => simp only [K.subst, iha, ihb]
  | _ => simp only [K.subst, h.slotP]

theorem Store.Same.isCell {s1 s2 : Store} (h : s1.Same s2) : K.isCell s1 = K.isCell s2 := by
  funext k; cases k <;> simp [K.isCell, h.kids]

theorem Store.Same.wut {s1 s2 : Store} (h : s1.Same s2) : K.wut s1 = K.wut s2 := by
  funext k; simp only [K.wut, h.isCell]

theorem Store.Same.eqK {s1 s2 : Store} (h : s1.Same s2) : K.eqK s1 = K.eqK s2 := by
  funext a b; unfold K.eqK; simp only [h.isCell, h.isRef]

theorem Store.Same.joinL {s1 s2 : Store} (h : s1.Same s2) : K.joinL s1 = K.joinL s2 := by
  funext r b
  induction b generalizing r with
  | cell b1 b2 ih1 ih2 => cases r <;> simp only [K.joinL, h.cell?, ih1, ih2]
  | _ => cases r <;> rfl

theorem Store.Same.join {s1 s2 : Store} (h : s1.Same s2) : K.join s1 = K.join s2 := by
  funext a b
  induction a generalizing b with
  | cell a1 a2 ih1 ih2 => cases b <;> simp only [K.join, h.joinL, ih1, ih2]
  | _ => cases b <;> simp only [K.join, h.joinL]

theorem Store.Same.pick6 {s1 s2 : Store} (h : s1.Same s2) : K.pick6 s1 = K.pick6 s2 := by
  funext c a b; simp only [K.pick6, h.join]

theorem Store.Same.evOp {s1 s2 : Store} (h : s1.Same s2) : Link.evOp s1 = Link.evOp s2 := by
  funext go k op t
  unfold Link.evOp
  simp only [h.cell?, h.slotD, h.wut, h.eqK, h.editD, h.kids]

theorem Store.Same.ev {s1 s2 : Store} (h : s1.Same s2) : Link.ev s1 = Link.ev s2 := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => funext k f; simp only [Link.ev, h.cell?, h.kids, h.evOp, ih]

/-- **The walk does not read the nouns of the store.** -/
theorem Store.Same.chk {s1 s2 : Store} (h : s1.Same s2) (tab : Tr Row) (n base : Nat) :
    chk s1 tab n base = chk s2 tab n base := by
  funext c
  induction c <;> funext k f <;>
    simp only [Link.chk, h.arg, h.arg2, h.cell?, h.ev, h.isRef, h.le, h.slotP, h.slotD, h.editP, h.subst, h.pick6, *]

/-! ## Runs of `+mink` of a bounded depth -/

/-- `+mink` returns `y` on `[x f]` within fewer than `N` levels. -/
def EN (lib : Lib) (N : Nat) (gul x f y : Noun) : Prop :=
  ∃ m, m < N ∧ minkF lib gul m [] x f = some (Tone.zero y)

section Depth

variable {lib : Lib} {gul : Noun} {N : Nat}

theorem en_succ {x f y : Noun} (h : EN lib (N + 1) gul x f y) :
    ∃ n, n < N ∧ minkStep lib gul (minkF lib gul n) [] x f = some (Tone.zero y) := by
  obtain ⟨m, hm, h⟩ := h
  cases m with
  | zero => simp [minkF] at h
  | succ n => exact ⟨n, by omega, h⟩

theorem en_sub {x f y : Noun} (h : EN lib N gul x f y) : EN lib (N + 1) gul x f y := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, by omega, h⟩

theorem en_mink {x f y : Noun} (h : EN lib N gul x f y) : Mink lib gul [] x f (Tone.zero y) := by
  obtain ⟨m, _, h⟩ := h
  exact ⟨m, h⟩

theorem mink_en {x f y : Noun} (h : Mink lib gul [] x f (Tone.zero y)) : ∃ N, EN lib (N + 1) gul x f y := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, m, by omega, h⟩

theorem en_inv_cons {x a b q p : Noun} (h : EN lib (N + 1) gul x (C (C a b) q) p) :
    ∃ p1 p2, p = C p1 p2 ∧ EN lib N gul x (C a b) p1 ∧ EN lib N gul x q p2 := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨p1, h1, hn⟩ := tbind_zero_inv hn
  obtain ⟨p2, h2, hn⟩ := tbind_zero_inv hn
  cases hn
  exact ⟨p1, p2, rfl, ⟨n, hl, h1⟩, ⟨n, hl, h2⟩⟩

theorem en_inv_n0 {x p : Noun} {ax : Nat} (h : EN lib (N + 1) gul x (C (A 0) (A ax)) p) :
    slot? ax x = some p := mink_inv_n0 (en_mink h)

theorem en_inv_n1 {x k p : Noun} (h : EN lib (N + 1) gul x (C (A 1) k) p) : p = k :=
  mink_inv_n1 (en_mink h)

theorem en_inv_n2 {x b c p : Noun} (h : EN lib (N + 1) gul x (n3 (A 2) b c) p) :
    ∃ y g, EN lib N gul x b y ∧ EN lib N gul x c g ∧ EN lib N gul y g p := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨y, h1, hn⟩ := tbind_zero_inv hn
  obtain ⟨g, h2, hn⟩ := tbind_zero_inv hn
  exact ⟨y, g, ⟨n, hl, h1⟩, ⟨n, hl, h2⟩, ⟨n, hl, hn⟩⟩

/-- A `%6` that returned took the branch its test named. -/
theorem en_inv_n6 {x b c d p : Noun} (h : EN lib (N + 1) gul x (n4 (A 6) b c d) p) :
    (EN lib N gul x b (A 0) ∧ EN lib N gul x c p) ∨ (EN lib N gul x b (A 1) ∧ EN lib N gul x d p) := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨t, ht, hn⟩ := tbind_zero_inv hn
  match t, ht, hn with
  | Noun.atom 0, ht, hn => exact Or.inl ⟨⟨n, hl, ht⟩, ⟨n, hl, hn⟩⟩
  | Noun.atom 1, ht, hn => exact Or.inr ⟨⟨n, hl, ht⟩, ⟨n, hl, hn⟩⟩
  | Noun.atom (_ + 2), _, hn => simp at hn
  | Noun.cell _ _, _, hn => simp at hn

theorem en_inv_n7 {x b c p : Noun} (h : EN lib (N + 1) gul x (n3 (A 7) b c) p) :
    ∃ y, EN lib N gul x b y ∧ EN lib N gul y c p := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨y, h1, hn⟩ := tbind_zero_inv hn
  exact ⟨y, ⟨n, hl, h1⟩, ⟨n, hl, hn⟩⟩

theorem en_inv_n8 {x b c p : Noun} (h : EN lib (N + 1) gul x (n3 (A 8) b c) p) :
    ∃ y, EN lib N gul x b y ∧ EN lib N gul (C y x) c p := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨y, h1, hn⟩ := tbind_zero_inv hn
  exact ⟨y, ⟨n, hl, h1⟩, ⟨n, hl, hn⟩⟩

theorem en_inv_n9 {x c p : Noun} {ax : Nat} (h : EN lib (N + 1) gul x (n3 (A 9) (A ax) c) p) :
    ∃ core arm, EN lib N gul x c core ∧ slot? ax core = some arm ∧ EN lib N gul core arm p := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨core, h1, hn⟩ := tbind_zero_inv hn
  revert hn
  cases hs : slot? ax core with
  | none => simp
  | some arm => intro hn; exact ⟨core, arm, ⟨n, hl, h1⟩, hs, ⟨n, hl, hn⟩⟩

theorem en_inv_n10 {x v t p : Noun} {ax : Nat} (h : EN lib (N + 1) gul x (n3 (A 10) (n2 (A ax) v) t) p) :
    ∃ tg vv, EN lib N gul x t tg ∧ EN lib N gul x v vv ∧ edit? ax vv tg = some p := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  split at hn
  · simp at hn
  · obtain ⟨tg, h1, hn⟩ := tbind_zero_inv hn
    obtain ⟨vv, h2, hn⟩ := tbind_zero_inv hn
    revert hn
    cases he : edit? ax vv tg with
    | none => simp
    | some r => simp only [Option.some.injEq, Tone.zero.injEq]; intro hr; subst hr
                exact ⟨tg, vv, ⟨n, hl, h1⟩, ⟨n, hl, h2⟩, he⟩

theorem en_inv_n11s {x q p : Noun} {tag : Nat} (h : EN lib (N + 1) gul x (n3 (A 11) (A tag) q) p) :
    EN lib N gul x q p := by
  obtain ⟨n, hl, hn⟩ := en_succ h
  simp only [minkStep] at hn
  obtain ⟨y, h1, hn⟩ := tbind_zero_inv hn
  cases hn
  exact ⟨n, hl, h1⟩

theorem en_inv_n11d {x h f p : Noun} {tag : Nat} (hm : EN lib (N + 1) gul x (n3 (A 11) (C (A tag) h) f) p) :
    EN lib N gul x f p := by
  obtain ⟨n, hl, hn⟩ := en_succ hm
  simp only [minkStep] at hn
  obtain ⟨c, h1, hn⟩ := tbind_zero_inv hn
  obtain ⟨y, h2, hn⟩ := tbind_zero_inv hn
  cases hn
  exact ⟨n, hl, mink_nil_of_zero h2⟩

end Depth

/-! ## Soundness, the products -/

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

theorem isAny_eq {k : K} (h : k.isAny = true) : k = K.any := by
  cases k <;> first | rfl | cases h

/-- The rows of a table name nouns of the store proper. -/
def RowsUnder (tab : Tr Row) (base : Nat) : Prop :=
  ∀ j row, tab.get j = some row → row.k.under base = true ∧ row.f < base

/-- The claims of a table hold of the runs of depth below `N`. -/
def ClaimsN (lib : Lib) (st : Store) (tab : Tr Row) (base N : Nat) : Prop :=
  ∀ j row, tab.get j = some row → ∀ s gul y, den st row.k s → EN lib N gul s (st.env row.f) y →
    ∀ c, den (st.withVars base s c) row.cl y

/-- Every row with a claim passes the walk from its seeded sock, with a product within the claim. -/
def ClaimsChecked (st : Store) (tab : Tr Row) (n base : Nat) : Prop :=
  ∀ j row, tab.get j = some row → ∀ x0 c0, row.cl = K.any ∨
    ∃ r, chk (st.withVars base x0 c0) tab n base row.c (K.seed base 1 row.k) (.r row.f) = some r ∧
      r.le (st.withVars base x0 c0) row.cl = true

section Prod

variable (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row}
  (hrw : RowsUnder tab base) {N : Nat} (hcl : ClaimsN lib st tab base N) {x0 : Noun} {c0 : Nat}

include hS hB hrw hcl

/-- A direct call: the product is within the callee's claim, read at the call's subject. -/
theorem call_prod {j : Nat} {row : Row} (hj : tab.get j = some row) {S : K} {s g y gul : Noun}
    (hs : den (st.withVars base x0 c0) S s) (hle : S.le (st.withVars base x0 c0) row.k = true)
    (hg : g = (st.withVars base x0 c0).env row.f) (hm : EN lib N gul s g y) :
    den (st.withVars base x0 c0) (K.subst (st.withVars base x0 c0) base S row.cl) y := by
  have hC := withVars_ok hS hB x0 c0
  have hk := (den_withVars (hrw j row hj).1).mp (le_sound hC _ _ _ hle hs)
  rw [withVars_env_lt (hrw j row hj).2] at hg
  subst hg
  have hc := hcl j row hj s gul y hk hm
  exact subst_sound hC (fun i hi => withVars_env_lt hi) hs row.cl y (hc 0) (hc 1)

/-- **The products of the walk**, for runs of depth `N` whose callees' claims hold one level below. -/
theorem chk_prod (n : Nat) :
    ∀ (c : Cert) (k : K) (f : Ref) (r : K), chk (st.withVars base x0 c0) tab n base c k f = some r →
      ∀ x gul y, den (st.withVars base x0 c0) k x →
        EN lib (N + 1) gul x ((st.withVars base x0 c0).val f) y → den (st.withVars base x0 c0) r y := by
  have hC := withVars_ok hS hB x0 c0
  have hcall := @call_prod lib st hS base hB tab hrw N hcl x0 c0
  generalize st.withVars base x0 c0 = sC at hC hcall ⊢
  intro c
  induction c with
  | lit v =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    cases h
    have := Ref.beq_eq hb
    subst this
    rw [Store.arg_sound hC hv] at hm
    exact den_ofRef.mpr (en_inv_n1 hm)
  | fold v =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨r', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    cases h
    simp only [Bool.and_eq_true] at hb
    obtain ⟨y', m, hy⟩ := tot_mink (ev_sound lib hC _ _ _ _ hv) hx gul
    cases Mink.det (en_mink hm) m
    exact den_ofRef.mpr (isRef_sound hC _ _ _ hb.1 hy)
  | cons p q ihp ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨hd, tl⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h1, h2⟩, hc2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have e2 : sC.val hd = C (sC.val h1) (sC.val h2) := Store.cell?_sound hC hc2
    have B1 := ihp _ _ _ ha x gul
    have B2 := ihq _ _ _ hb x gul
    rw [Store.cell?_sound hC hc] at hm
    simp only at B1 B2 hm
    rw [e2] at B1 hm
    obtain ⟨p1, p2, rfl, m1, m2⟩ := en_inv_cons hm
    exact den_mkCell (B1 p1 hx (en_sub m1)) (B2 p2 hx (en_sub m2))
  | n0 ax =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    cases h
    have := Ref.beq_eq hb
    subst this
    rw [Store.arg_sound hC ht] at hm
    obtain ⟨p, hp, hy⟩ := slot?_path (en_inv_n0 hm)
    rw [hp]
    exact slotP_sound hC p k x y hx hy
  | indirect p q ihp ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    trivial
  | direct p q j key ihp ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    cases h
    simp only [Bool.and_eq_true] at hg
    rw [Store.arg2_sound hC hc] at hm
    obtain ⟨s, g, m1, m2, m3⟩ := en_inv_n2 hm
    have hs := ihp _ _ _ ha x gul s hx (en_sub m1)
    have hgg := isRef_sound hC _ _ _ hg.1 (ihq _ _ _ hb x gul g hx (en_sub m2))
    exact hcall hrow hs hg.2 hgg m3
  | n3 p ihp =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    trivial
  | n4 p ihp =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    trivial
  | n5 p q ihp ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    trivial
  | n6 p q r' ihp ihq ihr =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, hd, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC hcd] at hm
    rcases en_inv_n6 hm with ⟨t, m⟩ | ⟨t, m⟩
    · exact pick6_sound hC (ihp _ _ _ ha x gul _ hx (en_sub t))
        (Or.inl ⟨rfl, ihq _ _ _ hb x gul y hx (en_sub m)⟩)
    · exact pick6_sound hC (ihp _ _ _ ha x gul _ hx (en_sub t))
        (Or.inr ⟨rfl, ihr _ _ _ hd x gul y hx (en_sub m)⟩)
  | six0 c ih =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨t0, m0, ht0⟩ := tot_mink (ev_sound lib hC _ _ _ _ hcv) hx gul
    have e0 := isRef_sound hC _ (.a 0) _ hg ht0
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC hcd] at hm
    rcases en_inv_n6 hm with ⟨t, m⟩ | ⟨t, m⟩
    · exact ih _ _ _ h x gul y hx (en_sub m)
    · have e1 := Mink.det (en_mink t) m0
      rw [e0] at e1
      cases e1
  | six1 c ih =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨t0, m0, ht0⟩ := tot_mink (ev_sound lib hC _ _ _ _ hcv) hx gul
    have e0 := isRef_sound hC _ (.a 1) _ hg ht0
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC hcd] at hm
    rcases en_inv_n6 hm with ⟨t, m⟩ | ⟨t, m⟩
    · have e1 := Mink.det (en_mink t) m0
      rw [e0] at e1
      cases e1
    · exact ih _ _ _ h x gul y hx (en_sub m)
  | n7 p q ihp ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.arg2_sound hC hc] at hm
    obtain ⟨s', m1, m2⟩ := en_inv_n7 hm
    exact ihq _ _ _ h s' gul y (ihp _ _ _ ha x gul s' hx (en_sub m1)) (en_sub m2)
  | n8 p q ihp ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.arg2_sound hC hc] at hm
    obtain ⟨s', m1, m2⟩ := en_inv_n8 hm
    exact ihq _ _ _ h _ gul y (den_mkCell (ihp _ _ _ ha x gul s' hx (en_sub m1)) hx) (en_sub m2)
  | n9d q ax j key ihq =>
    intro k f r h x gul y hx hm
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
    rw [Store.arg2_sound hC hc] at hm
    obtain ⟨core, arm, m1, e, m2⟩ := en_inv_n9 hm
    have hcore := ihq _ _ _ ha x gul core hx (en_sub m1)
    obtain ⟨z, hz, hGz⟩ := slotD_slot hC hp hG hcore
    rw [hz] at e
    cases e
    exact hcall hrow hcore hg.2 (isRef_sound hC _ _ _ hg.1 hGz) m2
  | n9u q ax j key ihq =>
    intro k f r h x gul y hx hm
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
    rw [Store.arg2_sound hC hc] at hm
    obtain ⟨core, arm, m1, e, m2⟩ := en_inv_n9 hm
    have hcore := ihq _ _ _ ha x gul core hx (en_sub m1)
    obtain ⟨z, hz, hGz⟩ := slotD_slot hC hp hG hcore
    rw [hz] at e
    cases e
    exact hcall hrow hcore hg.2 (isRef_sound hC _ _ _ hg.1 hGz) m2
  | n9i q ax ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    trivial
  | n9inl q ax g body ihq ihb =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    rw [Store.arg2_sound hC hc] at hm
    obtain ⟨core, arm, m1, e, m2⟩ := en_inv_n9 hm
    have hcore := ihq _ _ _ ha x gul core hx (en_sub m1)
    obtain ⟨z, hz, hGz⟩ := slotD_slot hC hp hG hcore
    rw [hz] at e
    cases e
    rw [isRef_sound hC _ _ _ hg.1 hGz] at m2
    exact ihb _ _ _ hfin core gul y hcore (en_sub m2)
  | n10 ax p q ihp ihq =>
    intro k f r h x gul y hx hm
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
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC hav] at hm
    obtain ⟨tgv, vv, m1, m2, e⟩ := en_inv_n10 hm
    unfold edit? at e
    rw [hpa] at e
    exact editP_sound hC pa V T vv tgv y (ihq _ _ _ hT x gul tgv hx (en_sub m1))
      (ihp _ _ _ hV x gul vv hx (en_sub m2)) e
  | n11s tag q body ihq =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    rw [Store.arg2_sound hC hc] at hm
    exact ihq _ _ _ hfin x gul y hx (en_sub (en_inv_n11s hm))
  | n11d tag p q body ihp ihq =>
    intro k f r h x gul y hx hm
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
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC htc] at hm
    exact ihq _ _ _ hfin x gul y hx (en_sub (en_inv_n11d hm))
  | mean p j q body key ihp ihq =>
    intro k f r h x gul y hx hm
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
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC htc] at hm
    exact ihq _ _ _ hfin x gul y hx (en_sub (en_inv_n11d hm))
  | memo j key body =>
    intro k f r h x gul y hx hm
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
    rw [Store.arg2_sound hC hc, Store.cell?_sound hC htc] at hm
    exact hcall hrow hx hg.2 rfl (en_inv_n11d hm)
  | bare g =>
    intro k f r h x gul y hx hm
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    cases h
    trivial

end Prod

/-! ## The claims -/

theorem slot?_one (x : Noun) : slot? 1 x = some x := by
  cases x <;> rfl

section Claims

variable (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row} {n : Nat}
  (hrw : RowsUnder tab base) (hchk : ClaimsChecked st tab n base)

include hS hB hrw hchk

/-- The claims hold at every depth: at depth `N + 1` by the walk, whose calls run at depth `N`. -/
theorem claims_fuel : ∀ N, ClaimsN lib st tab base N := by
  intro N
  induction N with
  | zero =>
    intro j row hj s gul y _ hm
    obtain ⟨m, hm, _⟩ := hm
    omega
  | succ N ih =>
    intro j row hj s gul y hk hm c
    rcases hchk j row hj s c with ha | ⟨r, hr, hle⟩
    · rw [ha]; trivial
    · have hu := hrw j row hj
      have hx := den_seed (st := st) (base := base) (x0 := s) (c := c) hu.1 (Nat.le_refl 1) hk (slot?_one s)
      have hm' : EN lib (N + 1) gul s ((st.withVars base s c).val (.r row.f)) y := by
        show EN lib (N + 1) gul s ((st.withVars base s c).env row.f) y
        rw [withVars_env_lt hu.2]; exact hm
      exact le_sound (withVars_ok hS hB s c) _ _ _ hle
        (chk_prod lib hS hB hrw ih n _ _ _ _ hr s gul y hx hm')

/-- **The claims of a checked table hold**: the product of a row's formula on a subject of the row's
sock is within the row's claim, read in the store extended by that subject's parts. -/
theorem claims_mink {j : Nat} {row : Row} (hj : tab.get j = some row) {x gul y : Noun}
    (hx : den st row.k x) (hm : Mink lib gul [] x (st.env row.f) (Tone.zero y)) (c : Nat) :
    den (st.withVars base x c) row.cl y := by
  obtain ⟨N, hN⟩ := mink_en hm
  exact claims_fuel lib hS hB hrw hchk (N + 1) j row hj x gul y hx hN c

/-- The products of the walk, for `+mink` itself; the walk was run on the store of any subject. -/
theorem prodW {c : Cert} {k : K} {f : Ref} {r : K}
    (h : chk (st.withVars base (A 0) 0) tab n base c k f = some r) (hf : f.lt base = true)
    {x0 : Noun} {c0 : Nat} {x gul y : Noun} (hx : den (st.withVars base x0 c0) k x)
    (hm : Mink lib gul [] x (st.val f) (Tone.zero y)) : den (st.withVars base x0 c0) r y := by
  obtain ⟨N, hN⟩ := mink_en hm
  have h' : chk (st.withVars base x0 c0) tab n base c k f = some r := by
    rw [(same_withVars st base x0 c0 (A 0) 0).chk]; exact h
  refine chk_prod lib hS hB hrw (claims_fuel lib hS hB hrw hchk N) n _ _ _ _ h' x gul y hx ?_
  rw [withVars_val_lt hf]; exact hN

end Claims

/-! ## Soundness, the nomm -/

section AtBase

variable {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {x0 : Noun} {c0 : Nat}

include hB in
theorem cell?_lt {r h t : Ref} (e : (st.withVars base x0 c0).cell? r = some (h, t)) :
    h.lt base = true ∧ t.lt base = true := by
  cases r with
  | a n => cases e
  | r i =>
    have e' : (bif Nat.blt i base then st.kids i else none) = some (h, t) := e
    cases hb : Nat.blt i base with
    | false => rw [hb] at e'; cases e'
    | true => rw [hb] at e'; exact hB i h t ((Nat.blt_eq).mp hb) (Or.inl e')

include hB in
theorem arg_lt {op : Nat} {f t : Ref} (e : (st.withVars base x0 c0).arg op f = some t) :
    t.lt base = true := by
  unfold Store.arg at e
  split at e
  · rename_i o t' hc
    cases ho : (o == op) with
    | false => rw [ho] at e; cases e
    | true => rw [ho] at e; cases e; exact (cell?_lt hB hc).2
  · cases e

include hB in
theorem arg2_lt {op : Nat} {f b c : Ref} (e : (st.withVars base x0 c0).arg2 op f = some (b, c)) :
    b.lt base = true ∧ c.lt base = true := by
  unfold Store.arg2 at e
  obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  exact cell?_lt hB e2

include hS hB

/-- A cell of the extended store that is a noun of the store proper, read in the store proper. -/
theorem cell_at {r h t : Ref} (hr : r.lt base = true) (e : (st.withVars base x0 c0).cell? r = some (h, t)) :
    st.val r = C (st.val h) (st.val t) ∧ h.lt base = true ∧ t.lt base = true := by
  have l := cell?_lt hB e
  have s := Store.cell?_sound (withVars_ok hS hB x0 c0) e
  rw [withVars_val_lt hr, withVars_val_lt l.1, withVars_val_lt l.2] at s
  exact ⟨s, l⟩

theorem arg_at {op : Nat} {f t : Ref} (hf : f.lt base = true)
    (e : (st.withVars base x0 c0).arg op f = some t) :
    st.val f = C (A op) (st.val t) ∧ t.lt base = true := by
  have l := arg_lt hB e
  have s := Store.arg_sound (withVars_ok hS hB x0 c0) e
  rw [withVars_val_lt hf, withVars_val_lt l] at s
  exact ⟨s, l⟩

theorem arg2_at {op : Nat} {f b c : Ref} (hf : f.lt base = true)
    (e : (st.withVars base x0 c0).arg2 op f = some (b, c)) :
    st.val f = C (A op) (C (st.val b) (st.val c)) ∧ b.lt base = true ∧ c.lt base = true := by
  have l := arg2_lt hB e
  have s := Store.arg2_sound (withVars_ok hS hB x0 c0) e
  rw [withVars_val_lt hf, withVars_val_lt l.1, withVars_val_lt l.2] at s
  exact ⟨s, l⟩

/-! What the walk found on one store, used on the store of a subject. -/

theorem leW {S T : K} {s : Noun} {x1 : Noun} {c1 : Nat} (h : S.le (st.withVars base x1 c1) T = true)
    (hs : den (st.withVars base x0 c0) S s) : den (st.withVars base x0 c0) T s :=
  le_sound (withVars_ok hS hB x0 c0) _ _ _ (by rw [(same_withVars st base x0 c0 x1 c1).le]; exact h) hs

theorem isRefW {G : K} {r : Ref} {y : Noun} {x1 : Noun} {c1 : Nat}
    (h : G.isRef (st.withVars base x1 c1) r = true) (hy : den (st.withVars base x0 c0) G y) :
    y = (st.withVars base x0 c0).val r :=
  isRef_sound (withVars_ok hS hB x0 c0) _ _ _ (by rw [(same_withVars st base x0 c0 x1 c1).isRef]; exact h) hy

theorem slotDW {p : List Bool} {k r : K} {x : Noun} {x1 : Noun} {c1 : Nat}
    (e : K.slotD (st.withVars base x1 c1) p k = some r) (hx : den (st.withVars base x0 c0) k x) :
    ∃ y, slotAtPath x p = some y ∧ den (st.withVars base x0 c0) r y :=
  slotD_sound (withVars_ok hS hB x0 c0) p k r x (by rw [(same_withVars st base x0 c0 x1 c1).slotD]; exact e) hx

theorem slotW {ax : Nat} {p : List Bool} {k r : K} {x : Noun} {x1 : Noun} {c1 : Nat}
    (hp : axisPath ax = some p) (e : K.slotD (st.withVars base x1 c1) p k = some r)
    (hx : den (st.withVars base x0 c0) k x) : ∃ y, slot? ax x = some y ∧ den (st.withVars base x0 c0) r y := by
  obtain ⟨y, hy, hr⟩ := slotDW hS hB e hx
  exact ⟨y, by unfold slot?; rw [hp]; exact hy, hr⟩

theorem evW (lib : Lib) {n : Nat} {k r : K} {f : Ref} {x1 : Noun} {c1 : Nat}
    (h : ev (st.withVars base x1 c1) n k f = some r) :
    Tot lib (st.withVars base x0 c0) k ((st.withVars base x0 c0).val f) r :=
  ev_sound lib (withVars_ok hS hB x0 c0) _ _ _ _ (by rw [(same_withVars st base x0 c0 x1 c1).ev]; exact h)

end AtBase

section Annot

variable (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row} {n : Nat}
  (hrw : RowsUnder tab base) (hchk : ClaimsChecked st tab n base)
  (code : Bell → Option Nomm)
  (hcode : ∀ j row, tab.get j = some row → ∃ nb, code (bellOf st row) = some nb)
  (hgood : ∀ j row, tab.get j = some row → row.k.good = true)

include hS hB hrw hchk hcode hgood

/-- **The nomm of a certificate that passes the walk satisfies `Annot`**, on every set of subjects each
of which is within the walk's knowledge in the store extended by the parts of some subject. -/
theorem chk_annot :
    ∀ (c : Cert) (k : K) (f : Ref) (r : K), chk (st.withVars base (A 0) 0) tab n base c k f = some r →
      f.lt base = true → ∀ P : Noun → Prop, (∀ x, P x → ∃ x0 c0, den (st.withVars base x0 c0) k x) →
        Annot lib code P (st.val f) (nommOf st tab c) := by
  have fit : ∀ {j : Nat} {row : Row} (_ : tab.get j = some row) {S : K} {y x0 : Noun} {c0 : Nat},
      S.le (st.withVars base (A 0) 0) row.k = true → den (st.withVars base x0 c0) S y →
      Fits (bellOf st row).less y := by
    intro j row hrow S y x0 c0 hle hs
    exact (fits_iff (hgood j row hrow)).mpr ((den_withVars (hrw j row hrow).1).mp (leW hS hB hle hs))
  intro c
  induction c with
  | lit v =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    have := Ref.beq_eq hb
    subst this
    rw [(arg_at hS hB hf hv).1]
    exact Annot.n1
  | fold v =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨r', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hb
    refine Annot.fold fun x gul hx => ?_
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib hv) hx0 gul
    rw [withVars_val_lt hf] at m
    have e := isRefW hS hB hb.1 hy
    rw [withVars_val_lt hb.2] at e
    rw [← e]; exact m
  | cons p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hd, tl⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h1, h2⟩, hc2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e1, l1, l2⟩ := cell_at hS hB hf hc
    have e2 : st.val hd = C (st.val h1) (st.val h2) := (cell_at hS hB l1 hc2).1
    have A1 : Annot lib code P (st.val hd) (nommOf st tab p) := ihp _ _ _ ha l1 P hP
    have A2 : Annot lib code P (st.val tl) (nommOf st tab q) := ihq _ _ _ hb l2 P hP
    rw [e1]
    rw [e2] at A1 ⊢
    exact Annot.cons A1 A2
  | n0 ax =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    have := Ref.beq_eq hb
    subst this
    rw [(arg_at hS hB hf ht).1]
    exact Annot.n0
  | indirect p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.indirect (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l2 P hP)
  | direct p q j key ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.direct (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l2 P hP) hnb ?_ ?_
    · intro x gul y hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact fit hrow hg.2 (prodW lib hS hB hrw hchk ha l1 hx0 hm)
    · intro x gul g hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      rw [isRefW hS hB hg.1 (prodW lib hS hB hrw hchk hb l2 hx0 hm)]
      exact withVars_env_lt (hrw j row hrow).2
  | n3 p ihp =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1⟩ := arg_at hS hB hf hc
    rw [e]
    exact Annot.n3 (ihp _ _ _ ha l1 P hP)
  | n4 p ihp =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1⟩ := arg_at hS hB hf hc
    rw [e]
    exact Annot.n4 (ihp _ _ _ ha l1 P hP)
  | n5 p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.n5 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l2 P hP)
  | n6 p q r' ihp ihq ihr =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
    rw [e, e2]
    exact Annot.n6 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l3 P hP) (ihr _ _ _ hd l4 P hP)
  | six0 c ih =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
    rw [e, e2]
    refine Annot.six0 (fun x gul hx => ?_) (ih _ _ _ h l3 P hP)
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib hcv) hx0 gul
    rw [withVars_val_lt l1] at m
    have e3 : y = A 0 := isRefW hS hB hg hy
    subst e3; exact m
  | six1 c ih =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
    rw [e, e2]
    refine Annot.six1 (fun x gul hx => ?_) (ih _ _ _ h l4 P hP)
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib hcv) hx0 gul
    rw [withVars_val_lt l1] at m
    have e3 : y = A 1 := isRefW hS hB hg hy
    subst e3; exact m
  | n7 p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    refine Annot.n7 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ h l2 _ ?_)
    rintro y ⟨x, gul, hx, hm⟩
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l1 hx0 hm⟩
  | n8 p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    refine Annot.n8 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ h l2 _ ?_)
    rintro z ⟨x, y, gul, hx, hm, rfl⟩
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    exact ⟨x0, c0, den_mkCell (prodW lib hS hB hrw hchk ha l1 hx0 hm) hx0⟩
  | n9d q ax j key ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    have hI : ∀ s, Img lib P (st.val c) s → ∃ x0 c0, den (st.withVars base x0 c0) S s := by
      rintro s ⟨x, gul, hx, hm⟩
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l2 hx0 hm⟩
    have harm : ∀ s, Img lib P (st.val c) s → slot? ax s = some (st.env row.f) := by
      intro s hs
      obtain ⟨x0, c0, h0⟩ := hI s hs
      obtain ⟨y, hy, hGy⟩ := slotW hS hB hp hG h0
      rw [hy, isRefW hS hB hg.1 hGy]
      exact congrArg some (withVars_env_lt (hrw j row hrow).2)
    refine Annot.n9 (ihq _ _ _ ha l2 P hP) (Annot.direct Annot.n0 (Annot.fold ?_) hnb ?_ ?_)
    · intro s gul hs
      exact mink_mk_n0 (harm s hs)
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      obtain ⟨x0, c0, h0⟩ := hI s hs
      exact fit hrow hg.2 h0
    · intro s gul g hs hm
      have e := mink_inv_n0 hm
      rw [harm s hs] at e
      cases e; rfl
  | n9u q ax j key ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    have hI : ∀ s, Img lib P (st.val c) s → ∃ x0 c0, den (st.withVars base x0 c0) S s := by
      rintro s ⟨x, gul, hx, hm⟩
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l2 hx0 hm⟩
    have harm : ∀ s, Img lib P (st.val c) s → slot? ax s = some (st.env row.f) := by
      intro s hs
      obtain ⟨x0, c0, h0⟩ := hI s hs
      obtain ⟨y, hy, hGy⟩ := slotW hS hB hp hG h0
      rw [hy, isRefW hS hB hg.1 hGy]
      exact congrArg some (withVars_env_lt (hrw j row hrow).2)
    refine Annot.n9 (ihq _ _ _ ha l2 P hP) (Annot.direct Annot.n0 Annot.n0 hnb ?_ ?_)
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      obtain ⟨x0, c0, h0⟩ := hI s hs
      exact fit hrow hg.2 h0
    · intro s gul g hs hm
      have e := mink_inv_n0 hm
      rw [harm s hs] at e
      cases e; rfl
  | n9i q ax ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.n9 (ihq _ _ _ ha l2 P hP) (Annot.indirect Annot.n0 Annot.n0)
  | n9inl q ax g body ihq ihb =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    have hgl : (Ref.r g).lt base = true := hg.2
    have hI : ∀ s, Img lib P (st.val c) s → ∃ x0 c0, den (st.withVars base x0 c0) S s := by
      rintro s ⟨x, gul, hx, hm⟩
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l2 hx0 hm⟩
    have harm : ∀ s, Img lib P (st.val c) s → slot? ax s = some (st.env g) := by
      intro s hs
      obtain ⟨x0, c0, h0⟩ := hI s hs
      obtain ⟨y, hy, hGy⟩ := slotW hS hB hp hG h0
      rw [hy, isRefW hS hB hg.1 hGy]
      exact congrArg some (withVars_env_lt ((Nat.blt_eq).mp hg.2))
    refine Annot.n9 (ihq _ _ _ ha l2 P hP)
      (Annot.inline (g := st.env g) Annot.n0 ?_ (ihb _ _ _ hfin hgl _ ?_))
    · intro s gul hs
      exact mink_mk_n0 (harm s hs)
    · rintro y ⟨s, gul, hs, hm⟩
      have e := mink_inv_n0 hm
      simp at e
      subst e
      exact hI s hs
  | n10 ax p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨av, tg⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, v⟩, hav, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨pa, hpa, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
    have := Ref.beq_eq hax
    subst this
    have h0 : ax ≠ 0 := by
      intro h0; subst h0; cases hpa
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 hav
    rw [e, e2]
    exact Annot.n10 h0 (ihp _ _ _ hV l4 P hP) (ihq _ _ _ hT l2 P hP)
  | n11s tag q body ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.n11s (ihq _ _ _ hfin l2 P hP)
  | n11d tag p q body ihp ihq =>
    intro k f r h hf P hP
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
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
    rw [e, e2]
    exact Annot.n11d (ihp _ _ _ hcv l4 P hP) (ihq _ _ _ hfin l2 P hP)
  | mean p j q body key ihp ihq =>
    intro k f r h hf P hP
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
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
    rw [e, e2]
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.mean (ihp _ _ _ hcv l4 P hP) (ihq _ _ _ hfin l2 P hP) (hcode j row hrow) ?_ ?_
    · intro x gul y hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact fit hrow hg2.2 (prodW lib hS hB hrw hchk hcv l4 hx0 hm)
    · intro x gul y hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      have hs := prodW lib hS hB hrw hchk hcv l4 hx0 hm
      obtain ⟨z, hz, hGz⟩ := slotDW hS hB hG hs
      have e3 := isRefW hS hB hg2.1 hGz
      cases y with
      | atom a => cases hz
      | cell hd tl =>
        simp only [slotAtPath, Option.some.injEq] at hz
        subst hz
        refine ⟨tl, ?_⟩
        rw [e3]
        exact congrArg (fun z => C z tl) (withVars_env_lt (hrw j row hrow).2)
  | memo j key body =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1.1.1
    subst this
    have := Ref.beq_eq hg.1.1.2
    subst this
    have := Ref.beq_eq hg.1.2
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
    rw [e, e2]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.memo (fun x gul hx => ?_) (Annot.direct Annot.n0 Annot.n1 hnb ?_ ?_)
    · obtain ⟨x0, c0, hx0⟩ := hP x hx
      obtain ⟨y, m, _⟩ := tot_mink (evW hS hB lib hcv) hx0 gul
      rw [withVars_val_lt l4] at m
      exact ⟨y, m⟩
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      obtain ⟨x0, c0, hx0⟩ := hP s hs
      exact fit hrow hg.2 hx0
    · intro s gul g hs hm
      exact mink_inv_n1 hm
  | bare g =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    simp only [nommOf]
    refine Annot.bare ?_
    rw [(arg2_at hS hB hf hc).1]
    show isBare (C (A 11) (C (A Tag.bare) _)) = true
    simp [isBare]

end Annot

#print axioms Store.Same.chk
#print axioms chk_prod
#print axioms claims_mink
#print axioms chk_annot

end Link
end Formalization
