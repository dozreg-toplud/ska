import lemmas.Ska.BakeGraph

/-!
# When a bake implies its code requirement

A bake of `+bake-graph` is `norm-sock (uni-sock less.c meet)`, intersected
with the old bake by `+purr:so` and `+norm-sock` when it is not a loss.
`uniSock_drops_less` (`Bake.lean`) shows that it need not imply `less.c`.
This file proves how far it does:

* `uniSock_left`: if `less.c` and the meet share a noun, every noun of
  `uni-sock less.c meet` fits `less.c`;
* `purr_sub`: the `+purr:so` of two socks that each have a noun and imply a
  sock `L` implies `L` (no normal form needed);
* `normSockH_rev`: `+norm-sock` adds no noun (with `normSockH_fits`, it keeps
  exactly the nouns of its sock);
* `bakeOf_sub`, `rebake_sub`: so a bake implies `less.c` and has a noun when
  one of the sites it is made from shares a noun with `less.c`, and a rebake
  of two such bakes does too.

Through the worklist (`bakeLoop_pred`, a generic invariant of the bakes),
every bake at the end is `less.c` or is under `less.c` and has a noun
(`bakes_ok_of_meet`), given `SitesMeet`: under every bake that is under its
function's code requirement, every site `+know` lists, of a callee that is
not the root, has a sock that shares a noun with the callee's code
requirement.  `SitesMeet` is what is left of the question.  A site that some
subject of the bake reaches meets it (the call's subject is in both), so it
can fail only at a site no subject of the bake reaches, whose sock
contradicts the callee's code requirement: by the argument in the report of
this track, only where `dat` gives the product of a never-returning callee
from another identity of its code bell than the one the analysis used.

Why two identities of one code bell are rare within a poke (an argument
about the Hoon, not proved here).  A call is resolved by an exact match in
the graph first, then by `+git:mi` on the finished functions, which hits any
entry whose code requirement the subject provides, then by
`+recursive-call`, which sends it to the latest function in progress with
the same formula whose current code requirement the subject provides (the
bunt's, `|+~`, during that function's first run, so always then).  Only then
is a new identity analysed.  So a second identity of a code bell is made
only when its subject does not provide the code requirement of the first
when it is called (which, as code requirements only grow, means it never
does, so the two bells differ, if `+huge:so` says yes whenever the subject
provides the code requirement), or by the `.indi` test of both arms, or by a
`%he` generalization.  Within a component, the members run until no entry
changes, so a caller's final run read its callees' final entries, except that
`+pop` turns a `%void` product into `|+~`, which knows less.  And
`+double-int` keeps a part of a product only where both branches agree on
the sock and on the provenance, so a constant without provenance in a
product is one of the formula's constants, kept where every branch that
returns gives it.  What is left for a witness: an identity made by the
`.indi` test or by `%he` whose product contradicts that of the identity the
caller's analysis used.  A proof would need a new invariant of the analysis
relating the socks of the analysis at a call site to those `+know` computes
under a bake: for example, that the products of two identities of one code
bell share a noun after `+patch-prod` for any sock.

Checked on the real compiler (runhoon.sh, 2026-11-23), with no failure:
`SitesMeet` itself, on fifteen pokes in sequence on the library core (from
`(add 2 3)` up to `(ream '(add 1 2)')`, sharing one `long-ska`), for every
pair of a code bell and a bake of the state after each poke: every variant
`v` of `vars` under its own bake `less.v`, and every memo entry under its
own code requirement.  `+know` with the memo as `dat` listed 11,370 sites
for 3,033 pairs, and each site of a callee that is not a root shares a noun
with the callee's code requirement (a test on capes and data written for
the purpose).  Also, every variant's bake is under its code bell's code
requirement (`huge:so less.c less.v`) in 375 variants after eleven of those
pokes.  Why a witness looks out of reach (an argument, not proved): two
datums of one code bell made by the `.indi` test differ only where the
second subject knows a part the first used for an indirect call; if that
part is a formula with cape exactly `&`, the call becomes direct and the
code requirement grows, so the code bells differ; otherwise (an atom, or a
cell consed as `[& &]`) the call stays indirect in both, its product is
unknown in both, and the products differ only in parts with provenance,
which `+patch-prod` overwrites.  A `%he` identity generalizes the subject by
`+msg-sock`, so it can share a code bell with an identity on the stack only
when the generalization dropped no part the function uses as code.  What
remains is the choice that `+resolve` makes between an
exact match, `+git:mi`, `%rec` and a new identity, which can differ between
two subjects of one code bell; their products can contradict only where
the callee never returns on any subject of its code requirement, since both
products are sound there.
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Bake

/-- Every noun of `a` is a noun of `b`. -/
def Sub (a b : Sock) : Prop := ∀ x, Fits a x → Fits b x

theorem Sub.refl (a : Sock) : Sub a a := fun _ h => h

theorem Sub.trans {a b c : Sock} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := fun x h => h2 x (h1 x h)

/-! ## Facts about the nouns of a sock -/

/-- A cape that every noun fits, on some data, knows nothing. -/
theorem isNo_of_all : ∀ {c : Cape} {d : Noun}, (∀ x, FitsCape c d x) → c.isNo = true
  | Cape.yes, d, h => by
    exfalso
    cases d with
    | atom n =>
      have := h (A (n + 1))
      simp [FitsCape, A] at this
    | cell _ _ =>
      have := h (A 0)
      simp [FitsCape, A] at this
  | Cape.no, _, _ => rfl
  | Cape.cell _ _, _, h => by
    have := h (A 0)
    simp only [FitsCape] at this
    rcases this with hno | ⟨_, _, _, _, _, hn, _⟩
    · exact hno
    · cases hn

/-- A sock that every noun fits is blank. -/
theorem blank_of_all {s : Sock} (h : ∀ x, Fits s x) : s.Blank := by
  cases s with
  | void => exact absurd (h (A 0)) id
  | mk c d => exact ⟨c, d, rfl, isNo_of_all h⟩

/-- The nouns of a cons of two socks: every noun, if both know nothing, else
the cells of their nouns. -/
theorem knit_fits_inv {u v : Sock} {x : Noun} (h : Fits (So.knit u v) x) :
    (u.Blank ∧ v.Blank) ∨ ∃ x1 x2, x = C x1 x2 ∧ Fits u x1 ∧ Fits v x2 := by
  cases u with
  | void => exact absurd h id
  | mk l d1 =>
  cases v with
  | void => exact absurd h id
  | mk r d2 =>
  simp only [So.knit] at h
  split at h
  · rename_i hc
    unfold Ca.con at hc
    split at hc
    · rename_i hlr
      obtain ⟨rfl, rfl⟩ := hlr
      exact Or.inl ⟨⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩
    · cases hc
  · rename_i hc
    simp only [Fits] at h
    rw [con_ne_no hc] at h
    simp only [FitsCape] at h
    rcases h with hno | ⟨dh, dt, nh, nt, hd, rfl, hh, ht⟩
    · simp only [Bool.and_eq_true] at hno
      exact Or.inl ⟨⟨_, _, rfl, hno.1⟩, ⟨_, _, rfl, hno.2⟩⟩
    · cases hd
      exact Or.inr ⟨nh, nt, rfl, hh, ht⟩

/-- A sock with a cell among its nouns has every cell of a noun of its head
and a noun of its tail. -/
theorem fits_join_of_cell {s : Sock} {y1 y2 x1 x2 : Noun} (hy : Fits s (C y1 y2))
    (h1 : Fits (So.hed s) x1) (h2 : Fits (So.tel s) x2) : Fits s (C x1 x2) := by
  cases s with
  | void => exact absurd hy id
  | mk c d =>
  cases c with
  | no => trivial
  | yes =>
    simp only [Fits, FitsCape] at hy
    subst hy
    simp only [Fits, FitsCape, So.hed, So.tel] at h1 h2 ⊢
    rw [h1, h2]
  | cell ch ct =>
    simp only [Fits, FitsCape] at hy
    rcases hy with hno | ⟨dh, dt, _, _, rfl, _, _, _⟩
    · exact Or.inl hno
    · exact Or.inr ⟨dh, dt, x1, x2, rfl, rfl, h1, h2⟩

/-- A sock with a cell among its nouns, whose head and tail every noun fits,
is blank. -/
theorem blank_of_hed_tel {s : Sock} {y1 y2 : Noun} (hy : Fits s (C y1 y2))
    (h1 : ∀ x, Fits (So.hed s) x) (h2 : ∀ x, Fits (So.tel s) x) : s.Blank := by
  cases s with
  | void => exact absurd hy id
  | mk c d =>
  cases c with
  | no => exact ⟨_, _, rfl, rfl⟩
  | yes =>
    simp only [Fits, FitsCape] at hy
    subst hy
    exact absurd (isNo_of_all (c := Cape.yes) (d := y1) (h1 ·)) (by simp [Cape.isNo])
  | cell ch ct =>
    simp only [Fits, FitsCape] at hy
    rcases hy with hno | ⟨dh, dt, _, _, rfl, _, _, _⟩
    · exact ⟨_, _, rfl, hno⟩
    · have e1 := isNo_of_all (c := ch) (d := dh) (h1 ·)
      have e2 := isNo_of_all (c := ct) (d := dt) (h2 ·)
      exact ⟨_, _, rfl, by simp [Cape.isNo, e1, e2]⟩

/-- The three kinds of sock: blank, only cells, or at most one noun. -/
theorem sock_cases (L : Sock) :
    L.Blank ∨ (∀ x, Fits L x → ∃ x1 x2, x = C x1 x2) ∨ (∀ x y, Fits L x → Fits L y → x = y) := by
  cases L with
  | void => exact Or.inr (Or.inl fun _ h => absurd h id)
  | mk c d =>
  cases c with
  | no => exact Or.inl ⟨_, _, rfl, rfl⟩
  | yes => exact Or.inr (Or.inr fun _ _ hx hy => hx.trans hy.symm)
  | cell ch ct =>
    by_cases hno : (ch.isNo && ct.isNo) = true
    · exact Or.inl ⟨_, _, rfl, hno⟩
    · refine Or.inr (Or.inl fun x hx => ?_)
      simp only [Fits, FitsCape] at hx
      rcases hx with h | ⟨_, _, nh, nt, _, rfl, _, _⟩
      · exact absurd h hno
      · exact ⟨nh, nt, rfl⟩

/-- The head of a sock under a sock with a cell among its nouns is under the
head. -/
theorem hed_sub {a L : Sock} {y1 y2 : Noun} (h : Sub a L) (hy : Fits a (C y1 y2)) :
    Sub (So.hed a) (So.hed L) := fun x hx =>
  hed_fits (h _ (fits_join_of_cell hy hx (tel_fits hy)))

theorem tel_sub {a L : Sock} {y1 y2 : Noun} (h : Sub a L) (hy : Fits a (C y1 y2)) :
    Sub (So.tel a) (So.tel L) := fun x hx =>
  tel_fits (h _ (fits_join_of_cell hy (hed_fits hy) hx))

/-- **A cons under a sock with a cell among its nouns**: if the head is
under its head and the tail under its tail. -/
theorem knit_sub {u v L : Sock} {y1 y2 : Noun} (hy : Fits L (C y1 y2)) (hu : Sub u (So.hed L))
    (hv : Sub v (So.tel L)) : Sub (So.knit u v) L := by
  intro x hx
  rcases knit_fits_inv hx with ⟨bu, bv⟩ | ⟨x1, x2, rfl, h1, h2⟩
  · exact (blank_of_hed_tel hy (fun z => hu z (bu.fits z)) (fun z => hv z (bv.fits z))).fits x
  · exact fits_join_of_cell hy (hu x1 h1) (hv x2 h2)

/-! ## `+uni-sock` -/

/-- **`+uni-sock` keeps the first sock when the two share a noun**: every
noun of the union fits the first sock. -/
theorem uniSock_left : ∀ (k : Nat) (a b : Sock), So.depth a + So.depth b < k → ∀ x0, Fits a x0 → Fits b x0 →
    Sub (uniSock a b) a := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk x0 ha hb x hx
  rw [uniSock.eq_def] at hx
  by_cases hab : a = b
  · rw [if_pos hab] at hx; exact hx
  rw [if_neg hab] at hx
  cases a with
  | void => exact absurd ha id
  | mk ca da =>
  cases b with
  | void => exact hx
  | mk cb db =>
  dsimp only at hx
  by_cases e1 : Ca.all ca = true
  · rw [if_pos e1] at hx; exact hx
  rw [if_neg e1] at hx
  by_cases e2 : Ca.all cb = true
  · rw [if_pos e2] at hx
    have h1 : x = db := all_fits e2 hx
    have h2 : x0 = db := all_fits e2 hb
    rw [h1, ← h2]; exact ha
  rw [if_neg e2] at hx
  by_cases e3 : ca = Cape.no
  · subst e3; trivial
  rw [if_neg e3] at hx
  by_cases e4 : cb = Cape.no
  · rw [if_pos e4] at hx; exact hx
  rw [if_neg e4] at hx
  cases ca with
  | yes => exact hx
  | no => exact absurd rfl e3
  | cell ah aT =>
  cases cb with
  | yes => exact hx
  | no => exact absurd rfl e4
  | cell bh bT =>
  dsimp only at hx
  have d1 := So.depth_hed_lt (ch := ah) (ct := aT) (d := da)
  have d2 := So.depth_hed_lt (ch := bh) (ct := bT) (d := db)
  have d3 := So.depth_tel_lt (ch := ah) (ct := aT) (d := da)
  have d4 := So.depth_tel_lt (ch := bh) (ct := bT) (d := db)
  by_cases hno : (ah.isNo && aT.isNo) = true
  · exact Or.inl hno
  have ha' := ha
  simp only [Fits, FitsCape] at ha'
  rcases ha' with h | ⟨dah, dat, x01, x02, rfl, rfl, _, _⟩
  · exact absurd h hno
  have hu := ih _ _ (by omega) x01 (hed_fits ha) (hed_fits hb)
  have hv := ih _ _ (by omega) x02 (tel_fits ha) (tel_fits hb)
  exact knit_sub ha hu hv x hx

/-! ## `+purr:so` -/

/-- The meet of two nouns of `L` is under `L`. -/
theorem purrData_sub : ∀ (d1 d2 : Noun) (L : Sock), Fits L d1 → Fits L d2 → Sub (So.purrData d1 d2) L
  | d1, d2, L, h1, h2 => by
    intro x hx
    rw [So.purrData.eq_def] at hx
    by_cases e : d1 = d2
    · rw [if_pos e] at hx
      simp only [Fits, FitsCape] at hx
      rw [hx]; exact h1
    rw [if_neg e] at hx
    have hblank : (¬ ∃ p q r s, d1 = C p q ∧ d2 = C r s) → Fits L x := by
      intro hnc
      rcases sock_cases L with hb | hc | hs
      · exact hb.fits x
      · obtain ⟨p, q, rfl⟩ := hc d1 h1
        obtain ⟨r, s, rfl⟩ := hc d2 h2
        exact absurd ⟨p, q, r, s, rfl, rfl⟩ hnc
      · exact absurd (hs _ _ h1 h2) e
    match d1, d2, h1, h2, hx with
    | Noun.cell p q, Noun.cell r s, h1, h2, hx =>
      exact knit_sub h1 (purrData_sub p r _ (hed_fits h1) (hed_fits h2))
        (purrData_sub q s _ (tel_fits h1) (tel_fits h2)) x hx
    | Noun.atom _, _, _, _, _ => exact hblank (fun ⟨_, _, _, _, h, _⟩ => Noun.noConfusion h)
    | Noun.cell _ _, Noun.atom _, _, _, _ => exact hblank (fun ⟨_, _, _, _, _, h⟩ => Noun.noConfusion h)

/-- The cons case of `+purr:so`: both socks have a cell among their nouns. -/
theorem purr_knit_sub {a b L : Sock} {ya1 ya2 yb1 yb2 : Noun} (ha : Sub a L) (hb : Sub b L)
    (hya : Fits a (C ya1 ya2)) (hyb : Fits b (C yb1 yb2))
    (ih : ∀ a' b' L', Sub a' L' → Sub b' L' → (∃ y, Fits a' y) → (∃ y, Fits b' y) →
      (a' = So.hed a ∧ b' = So.hed b ∨ a' = So.tel a ∧ b' = So.tel b) → Sub (So.purr a' b') L') :
    Sub (So.knit (So.purr (So.hed a) (So.hed b)) (So.purr (So.tel a) (So.tel b))) L :=
  knit_sub (ha _ hya)
    (ih _ _ _ (hed_sub ha hya) (hed_sub hb hyb) ⟨_, hed_fits hya⟩ ⟨_, hed_fits hyb⟩ (Or.inl ⟨rfl, rfl⟩))
    (ih _ _ _ (tel_sub ha hya) (tel_sub hb hyb) ⟨_, tel_fits hya⟩ ⟨_, tel_fits hyb⟩ (Or.inr ⟨rfl, rfl⟩))

/-- In the cons case, a sock with a noun under `L` has a cell among its nouns
when another one does, unless `L` is blank. -/
theorem cell_of_other {a b L : Sock} {y : Noun} {yb1 yb2 : Noun} (ha : Sub a L) (hb : Sub b L)
    (hy : Fits a y) (hyb : Fits b (C yb1 yb2)) :
    L.Blank ∨ ∃ y1 y2, Fits a (C y1 y2) := by
  rcases sock_cases L with hl | hc | hs
  · exact Or.inl hl
  · obtain ⟨y1, y2, rfl⟩ := hc y (ha y hy)
    exact Or.inr ⟨y1, y2, hy⟩
  · have e := hs _ _ (ha y hy) (hb _ hyb)
    subst e
    exact Or.inr ⟨yb1, yb2, hy⟩

/-- **The meet of two socks under `L` is under `L`**, when each has a noun. -/
theorem purr_sub : ∀ (k : Nat) (a b L : Sock), So.depth a + So.depth b < k → Sub a L → Sub b L →
    (∃ y, Fits a y) → (∃ y, Fits b y) → Sub (So.purr a b) L := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
  intro a b L hk ha hb ⟨ya, hya⟩ ⟨yb, hyb⟩ x hx
  rw [So.purr.eq_def] at hx
  by_cases hab : a = b
  · rw [if_pos hab] at hx; exact ha x hx
  rw [if_neg hab] at hx
  cases a with
  | void => exact absurd hya id
  | mk c1 d1 =>
  cases b with
  | void => exact absurd hyb id
  | mk c2 d2 =>
  dsimp only at hx
  by_cases e : c1 = Cape.no ∨ c2 = Cape.no
  · rw [if_pos e] at hx
    rcases e with rfl | rfl
    · exact ha x trivial
    · exact hb x trivial
  rw [if_neg e] at hx
  have ihk : ∀ (a' b' : Sock), So.depth a' + So.depth b' < k → ∀ L', Sub a' L' → Sub b' L' →
      (∃ y, Fits a' y) → (∃ y, Fits b' y) → Sub (So.purr a' b') L' :=
    fun a' b' hd L' => ih a' b' L' hd
  -- a cell cape that knows nothing makes `L` blank
  have hblankA : ∀ ch ct, c1 = Cape.cell ch ct → (ch.isNo && ct.isNo) = true → Fits L x := by
    intro ch ct hc hno; subst hc; exact ha x (Or.inl hno)
  have hblankB : ∀ ch ct, c2 = Cape.cell ch ct → (ch.isNo && ct.isNo) = true → Fits L x := by
    intro ch ct hc hno; subst hc; exact hb x (Or.inl hno)
  cases c1 with
  | no => exact absurd (Or.inl rfl) e
  | yes =>
    cases c2 with
    | no => exact absurd (Or.inr rfl) e
    | yes =>
      simp only [Fits, FitsCape] at hya hyb
      subst hya hyb
      exact purrData_sub _ _ L (ha _ rfl) (hb _ rfl) x hx
    | cell bh bT =>
      dsimp only at hx
      by_cases hno : (bh.isNo && bT.isNo) = true
      · exact hblankB bh bT rfl hno
      have hyb' := hyb
      simp only [Fits, FitsCape] at hyb'
      rcases hyb' with h | ⟨db1, db2, yb1, yb2, rfl, rfl, _, _⟩
      · exact absurd h hno
      rcases cell_of_other ha hb hya hyb with hl | ⟨ya1, ya2, hya2⟩
      · exact hl.fits x
      have d1' := So.depth_hed_le (Sock.mk Cape.yes d1)
      have d2' := So.depth_hed_lt (ch := bh) (ct := bT) (d := C db1 db2)
      have d3' := So.depth_tel_le (Sock.mk Cape.yes d1)
      have d4' := So.depth_tel_lt (ch := bh) (ct := bT) (d := C db1 db2)
      refine purr_knit_sub ha hb hya2 hyb (fun a' b' L' h1 h2 h3 h4 hw => ?_) x hx
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ihk _ _ (by omega) L' h1 h2 h3 h4
      · exact ihk _ _ (by omega) L' h1 h2 h3 h4
  | cell ah aT =>
    by_cases hno : (ah.isNo && aT.isNo) = true
    · exact hblankA ah aT rfl hno
    have hya' := hya
    simp only [Fits, FitsCape] at hya'
    rcases hya' with h | ⟨da1, da2, ya1, ya2, rfl, rfl, _, _⟩
    · exact absurd h hno
    have d1' := So.depth_hed_lt (ch := ah) (ct := aT) (d := C da1 da2)
    have d2' := So.depth_hed_le (Sock.mk c2 d2)
    have d3' := So.depth_tel_lt (ch := ah) (ct := aT) (d := C da1 da2)
    have d4' := So.depth_tel_le (Sock.mk c2 d2)
    rcases cell_of_other hb ha hyb hya with hl | ⟨yb1, yb2, hyb2⟩
    · exact hl.fits x
    have key := purr_knit_sub ha hb hya hyb2 (fun a' b' L' h1 h2 h3 h4 hw => by
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ihk _ _ (by omega) L' h1 h2 h3 h4
      · exact ihk _ _ (by omega) L' h1 h2 h3 h4)
    cases c2 with
    | no => exact absurd (Or.inr rfl) e
    | yes => exact key x hx
    | cell bh bT => exact key x hx

/-! ## `+norm-sock` -/

/-- `+norm-sock` adds no noun. -/
theorem normCD_rev : ∀ {c : Cape} {d x : Noun} {p : Cape × Noun}, normCD c d = some p →
    FitsCape p.1 p.2 x → FitsCape c d x
  | Cape.no, _, _, _, _, _ => trivial
  | Cape.yes, _, _, _, h, hf => by simp only [normCD, Option.some.injEq] at h; rw [← h] at hf; exact hf
  | Cape.cell _ _, Noun.atom _, _, _, h, _ => by simp [normCD] at h
  | Cape.cell h t, Noun.cell dh dt, x, p, e, hf => by
    simp only [normCD, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨l, hl, r, hr, rfl⟩ := e
    -- a part normalized to `|` knows nothing
    have allL : l.1 = Cape.no → h.isNo = true := fun hn =>
      isNo_of_all (d := dh) fun z => normCD_rev hl (by rw [hn]; trivial)
    have allR : r.1 = Cape.no → t.isNo = true := fun hn =>
      isNo_of_all (d := dt) fun z => normCD_rev hr (by rw [hn]; trivial)
    split at hf
    · rename_i hnn
      exact Or.inl (by simp [allL hnn.1, allR hnn.2])
    · rename_i hnn
      dsimp only at hf
      split at hf
      · rename_i hy
        obtain ⟨hy1 | hy1, hy2⟩ := hy
        · rw [hy1] at hf
          simp only [FitsCape] at hf
          subst hf
          have fl : FitsCape l.1 l.2 l.2 := by rw [hy1]; rfl
          have fr : FitsCape r.1 r.2 r.2 := by rw [← hy2, hy1]; rfl
          exact Or.inr ⟨dh, dt, l.2, r.2, rfl, rfl, normCD_rev hl fl, normCD_rev hr fr⟩
        · exact absurd ⟨hy1, hy2 ▸ hy1⟩ hnn
      · simp only [FitsCape] at hf
        rcases hf with hno | ⟨_, _, xh, xt, hd, rfl, fh, ft⟩
        · simp only [Bool.and_eq_true] at hno
          have e1 : h.isNo = true := isNo_of_all (d := dh) fun z => normCD_rev hl (FitsCape_isNo hno.1 _ _)
          have e2 : t.isNo = true := isNo_of_all (d := dt) fun z => normCD_rev hr (FitsCape_isNo hno.2 _ _)
          exact Or.inl (by simp [e1, e2])
        · cases hd
          exact Or.inr ⟨dh, dt, xh, xt, rfl, rfl, normCD_rev hl fh, normCD_rev hr ft⟩

theorem normSockH_rev {s s' : Sock} (h : normSockH s = some s') : Sub s' s := by
  intro x hx
  cases s with
  | void => simp only [normSockH, Option.some.injEq] at h; subst h; exact hx
  | mk c d =>
    simp only [normSockH, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact normCD_rev hp hx

/-! ## The bake -/

/-- A bake is under the code requirement, or is the code requirement, and has
a noun when it is not: the invariant that keeps a bake from promising what its
code does not keep. -/
def BakeOK (lessc s : Sock) : Prop := s = lessc ∨ (Sub s lessc ∧ ∃ y, Fits s y)

theorem BakeOK.sub {lessc s : Sock} (h : BakeOK lessc s) : Sub s lessc := by
  rcases h with rfl | ⟨h, _⟩
  · exact Sub.refl _
  · exact h

/-- `+knit:so` of two socks that are not `%void` is not `%void`. -/
theorem knit_ne_void {u v : Sock} (hu : u ≠ Sock.void) (hv : v ≠ Sock.void) : So.knit u v ≠ Sock.void := by
  cases u with
  | void => exact absurd rfl hu
  | mk l d1 =>
  cases v with
  | void => exact absurd rfl hv
  | mk r d2 =>
  unfold So.knit
  dsimp only
  split <;> simp [Sock.dunno]

theorem hed_mk_ne_void (c : Cape) (d : Noun) : So.hed (Sock.mk c d) ≠ Sock.void := by
  cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem tel_mk_ne_void (c : Cape) (d : Noun) : So.tel (Sock.mk c d) ≠ Sock.void := by
  cases c <;> cases d <;> simp [So.tel, Sock.dunno]

/-- **`+uni-sock` is `%void` only of two `%void`s.** -/
theorem uniSock_void : ∀ (k : Nat) (a b : Sock), So.depth a + So.depth b < k → uniSock a b = Sock.void →
    a = Sock.void ∧ b = Sock.void := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk hu
  rw [uniSock.eq_def] at hu
  by_cases hab : a = b
  · rw [if_pos hab] at hu; subst hu; exact ⟨rfl, hab.symm⟩
  rw [if_neg hab] at hu
  cases a with
  | void => exact ⟨rfl, hu⟩
  | mk ca da =>
  exfalso
  cases b with
  | void => cases hu
  | mk cb db =>
  dsimp only at hu
  by_cases e1 : Ca.all ca = true
  · rw [if_pos e1] at hu; cases hu
  rw [if_neg e1] at hu
  by_cases e2 : Ca.all cb = true
  · rw [if_pos e2] at hu; cases hu
  rw [if_neg e2] at hu
  by_cases e3 : ca = Cape.no
  · rw [if_pos e3] at hu; cases hu
  rw [if_neg e3] at hu
  by_cases e4 : cb = Cape.no
  · rw [if_pos e4] at hu; cases hu
  rw [if_neg e4] at hu
  cases ca with
  | yes => cases hu
  | no => exact absurd rfl e3
  | cell ah aT =>
  cases cb with
  | yes => cases hu
  | no => exact absurd rfl e4
  | cell bh bT =>
  dsimp only at hu
  have d1 := So.depth_hed_lt (ch := ah) (ct := aT) (d := da)
  have d2 := So.depth_hed_lt (ch := bh) (ct := bT) (d := db)
  have d3 := So.depth_tel_lt (ch := ah) (ct := aT) (d := da)
  have d4 := So.depth_tel_lt (ch := bh) (ct := bT) (d := db)
  refine knit_ne_void (fun h => ?_) (fun h => ?_) hu
  · exact hed_mk_ne_void _ _ (ih _ _ (by omega) h).1
  · exact tel_mk_ne_void _ _ (ih _ _ (by omega) h).1

/-- **`+norm-sock` gives a sock with a noun**: its own data. -/
theorem normCD_inhab : ∀ {c : Cape} {d : Noun} {p : Cape × Noun}, normCD c d = some p → FitsCape p.1 p.2 p.2
  | Cape.no, _, _, h => by simp only [normCD, Option.some.injEq] at h; rw [← h]; trivial
  | Cape.yes, _, _, h => by simp only [normCD, Option.some.injEq] at h; rw [← h]; rfl
  | Cape.cell _ _, Noun.atom _, _, h => by simp [normCD] at h
  | Cape.cell h t, Noun.cell dh dt, p, e => by
    simp only [normCD, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨l, hl, r, hr, rfl⟩ := e
    have fl := normCD_inhab hl
    have fr := normCD_inhab hr
    split
    · trivial
    · rename_i hnn
      dsimp only
      split
      · rename_i hy
        obtain ⟨hy1 | hy1, hy2⟩ := hy
        · rw [hy1]; rfl
        · exact absurd ⟨hy1, hy2 ▸ hy1⟩ hnn
      · simp only [FitsCape]
        exact Or.inr ⟨l.2, r.2, l.2, r.2, rfl, rfl, fl, fr⟩

/-- **The normal floor is under `less.c`**: `norm-sock less.c` has the nouns
of `less.c`, and a noun unless it is `%void`, and then it is `less.c`. -/
theorem normSockH_ok {lessc s : Sock} (h : normSockH lessc = some s) : BakeOK lessc s := by
  cases lessc with
  | void => simp only [normSockH, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | mk c d =>
    refine Or.inr ⟨normSockH_rev h, ?_⟩
    simp only [normSockH, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p.2, normCD_inhab hp⟩

/-- **A guarded bake is under `less.c`** (the guard of commit 8f2162e): a
fixed bake is `less.c`, and the floor (no site informs, or the guard says
no) is `norm-sock less.c` (`normSockH_ok`); otherwise `both` is the bake
only when `+huge:so less.c both` says yes, so every noun of it fits `less.c`,
and `both` has a noun unless it is `%void`, which `+uni-sock` gives only when
`less.c` is `%void` too, and then `both` is `less.c`. -/
theorem bakeOf_ok {fixed : Bool} {lessc s : Sock} {ks : List Sock} (h : bakeOf fixed lessc ks = some s) :
    BakeOK lessc s := by
  unfold bakeOf at h
  split at h
  · cases h; exact Or.inl rfl
  · split at h
    · exact normSockH_ok h
    · rename_i k0 ks0
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨both, hb, hv, hh, h⟩ := h
      cases hv with
      | false =>
        simp only [Bool.false_eq_true, if_false] at h
        exact normSockH_ok h
      | true =>
      rw [if_pos rfl, Option.some.injEq] at h
      rw [← h]
      by_cases e : both = lessc
      · exact Or.inl e
      refine Or.inr ⟨fun y hy => huge_sound hh hy, ?_⟩
      generalize hu : uniSock lessc (meet k0 ks0) = u at hb
      cases u with
      | void =>
        simp only [normSockH, Option.some.injEq] at hb
        subst hb
        obtain ⟨hl, hm⟩ := uniSock_void _ _ _ (Nat.lt_succ_self _) hu
        exact absurd hl.symm e
      | mk c d =>
        simp only [normSockH, Option.map_eq_some_iff] at hb
        obtain ⟨p, hp, rfl⟩ := hb
        exact ⟨p.2, normCD_inhab hp⟩

theorem hugeMk_self (c : Cape) (d : Noun) : So.hugeMk c d c d = some true := by
  unfold So.hugeMk; simp

/-- **A rebake keeps the invariant**: the `+norm-sock` of the `+purr:so` of
two bakes under `less.c` is under `less.c`. -/
theorem rebakeG_ok {lessc bake s : Sock} {old : Option Sock} {g g' : Nat} (hb : BakeOK lessc bake)
    (ho : ∀ o, old = some o → BakeOK lessc o) (h : rebakeG bake old g = some (s, g')) : BakeOK lessc s := by
  unfold rebakeG at h
  split at h
  · cases h; exact hb
  · rename_i o
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨hv, hh, h⟩ := h
    split at h
    · cases h; exact hb
    · rename_i hnot
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨s', hs', rfl, -⟩ := h
      have hoo := ho o rfl
      -- both are `less.c` only if `+huge:so` says yes
      have hinh : (∃ y, Fits bake y) ∧ ∃ y, Fits o y := by
        rcases hb with rfl | ⟨hbs, yb⟩
        · rcases hoo with rfl | ⟨hos, yo⟩
          · exfalso
            have hself : ∀ z : Sock, So.huge z z = some true := fun z => by
              cases z <;> simp [So.huge, hugeMk_self]
            rw [hself] at hh
            exact hnot (Option.some.inj hh).symm
          · obtain ⟨y, hy⟩ := yo
            exact ⟨⟨y, hos y hy⟩, ⟨y, hy⟩⟩
        · rcases hoo with rfl | ⟨_, yo⟩
          · obtain ⟨y, hy⟩ := yb
            exact ⟨⟨y, hy⟩, ⟨y, hbs y hy⟩⟩
          · exact ⟨yb, yo⟩
      have hp := purr_sub _ bake o lessc (Nat.lt_succ_self _) hb.sub hoo.sub hinh.1 hinh.2
      obtain ⟨y, hy⟩ := hinh.1
      exact Or.inr ⟨(normSockH_rev hs').trans hp, y, normSockH_fits (purr_fits_left _ _ _ hy) hs'⟩

/-! ## Through the worklist

A property `Q c s` of the bake `s` of each callee `c` that holds of the
root's, and that each new bake keeps given `I c k` of every sock `k` it is
made from, holds at the end of the worklist, if every site `+know` lists
under a bake with `Q` satisfies `I` (`bakeLoop_pred`). -/

section Loop

variable {M : Type → Type → Type} [Treap M]

/-- Every sock of `new` comes from a site. -/
theorem newFold_back (vars : M Bell (M Bell Unit)) :
    ∀ (l : List Site) (acc new : M Bell (List Sock)), l.foldl (newStep vars) (some acc) = some new →
      ∀ b ks, Treap.get new b = some ks → ∀ k ∈ ks, (∃ ks0, Treap.get acc b = some ks0 ∧ k ∈ ks0) ∨ (b, k) ∈ l
  | [], acc, new, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    intro b ks hb k hk
    exact Or.inl ⟨ks, hb, hk⟩
  | s :: l, acc, new, h => by
    simp only [List.foldl_cons] at h
    cases h1 : newStep vars (some acc) s with
    | none => rw [h1, newFold_none] at h; cases h
    | some acc1 =>
    rw [h1] at h
    intro b ks hb k hk
    rcases newFold_back vars l acc1 new h b ks hb k hk with ⟨ks0, h0, hk0⟩ | hm
    · simp only [newStep, Option.bind_some, Option.map_eq_some_iff] at h1
      obtain ⟨p, _, hp⟩ := h1
      cases p with
      | some _ => subst hp; exact Or.inl ⟨ks0, h0, hk0⟩
      | none =>
        subst hp
        rw [Treap.get_put] at h0
        split at h0
        · rename_i hbs
          cases h0
          rcases List.mem_cons.mp hk0 with rfl | hk0
          · subst hbs; exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · unfold Treap.gut at hk0
            cases hg : Treap.get acc s.1 with
            | none => simp [hg] at hk0
            | some ks1 =>
              simp only [hg, Option.getD_some] at hk0
              exact Or.inl ⟨ks1, by rw [hbs]; exact hg, hk0⟩
        · exact Or.inl ⟨ks0, h0, hk0⟩
    · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem innUpd_get (new : M Bell (List Sock)) (cur c : Bell) (m : M Bell (List Sock)) (b : Bell) {ks : List Sock}
    (h : Treap.get (innUpd new cur c m) b = some ks) : Treap.get m b = some ks ∨ Treap.get new c = some ks := by
  unfold innUpd at h
  split at h
  · rw [Treap.get_del] at h
    split at h
    · cases h
    · exact Or.inl h
  · rename_i ks' hn
    rw [Treap.get_put] at h
    split at h
    · cases h; exact Or.inr hn
    · exact Or.inl h

/-- The state invariant: `Q` of every bake, `I` of every sock a callee is
told. -/
def PredInv (Q I : Bell → Sock → Prop) (st : BSt M) : Prop :=
  (∀ c s, Treap.get st.bak c = some s → Q c s) ∧
    ∀ c b ks, Treap.get (Treap.gut st.inn c Treap.empty) b = some ks → ∀ k ∈ ks, I c k

theorem touchFold_pred (E : BEnv M) {Q I : Bell → Sock → Prop}
    (hstep : ∀ c fixed ks bake old g bake' g', c ≠ E.root → (∀ k ∈ ks, I c k) → bakeOf fixed c.less ks = some bake →
      (∀ o, old = some o → Q c o) → rebakeG bake old g = some (bake', g') → Q c bake')
    (cur : Bell) (new : M Bell (List Sock)) (hnew : ∀ c ks, Treap.get new c = some ks → ∀ k ∈ ks, I c k) :
    ∀ (l : List Bell) (ch0 ch1 : List Bell) (st0 st1 : BSt M), PredInv Q I st0 →
      l.foldl (touchStep E cur new) (some (ch0, st0)) = some (ch1, st1) → PredInv Q I st1
  | [], _, _, _, _, hI, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hI
  | c :: l, ch0, ch1, st0, st1, hI, h => by
    simp only [List.foldl_cons] at h
    cases h1 : touchStep E cur new (some (ch0, st0)) c with
    | none => rw [h1, touchFold_none] at h; cases h
    | some p =>
    obtain ⟨chm, stm⟩ := p
    rw [h1] at h
    refine touchFold_pred E hstep cur new hnew l chm ch1 stm st1 ?_ h
    obtain ⟨hinn, -, hcase⟩ := touchStep_cases h1
    -- what `c` is told now
    have hm : ∀ b ks, Treap.get (innUpd new cur c (Treap.gut st0.inn c Treap.empty)) b = some ks →
        ∀ k ∈ ks, I c k := by
      intro b ks hb k hk
      rcases innUpd_get _ _ _ _ _ hb with h0 | h0
      · exact hI.2 c b ks h0 k hk
      · exact hnew c ks h0 k hk
    have hinn' : PredInv Q I stm → True := fun _ => trivial
    clear hinn'
    have hI2 : ∀ c' b ks, Treap.get (Treap.gut stm.inn c' Treap.empty) b = some ks → ∀ k ∈ ks, I c' k := by
      intro c' b ks hb k hk
      rw [hinn] at hb
      simp only [Treap.gut, Treap.get_put] at hb
      by_cases e : c' = c
      · subst e
        simp only [if_true, Option.getD_some] at hb
        exact hm b ks hb k hk
      · rw [if_neg e] at hb
        exact hI.2 c' b ks hb k hk
    rcases hcase with ⟨_, hbak, _⟩ | ⟨hc, fixed, bake, bake', g, g', -, hbake, hre, hcase⟩
    · exact ⟨fun c' s hs => hI.1 c' s (by rw [← hbak]; exact hs), hI2⟩
    · have hQ : Q c bake' := by
        refine hstep c fixed _ bake _ g bake' g' hc (fun k hk => ?_) hbake (fun o ho => hI.1 c o ho) hre
        obtain ⟨ks, hks, hk⟩ := List.mem_flatten.mp hk
        obtain ⟨⟨b, ks'⟩, hb, rfl⟩ := List.mem_map.mp hks
        exact hm b ks' ((Treap.mem_tap _ _ _).mp hb) k hk
      rcases hcase with ⟨_, hbak, _⟩ | ⟨_, hbak, _⟩
      · exact ⟨fun c' s hs => hI.1 c' s (by rw [← hbak]; exact hs), hI2⟩
      · refine ⟨fun c' s hs => ?_, hI2⟩
        rw [hbak, Treap.get_put] at hs
        split at hs
        · rename_i e; cases hs; subst e; exact hQ
        · exact hI.1 c' s hs

theorem bakeStep_pred (E : BEnv M) {Q I : Bell → Sock → Prop}
    (hsites : ∀ cur s d out sites, Q cur s → E.dat cur = some d →
      know E.fold d.nomm s E.dat idc = some (out, sites) → ∀ c k, (c, k) ∈ sites → I c k)
    (hstep : ∀ c fixed ks bake old g bake' g', c ≠ E.root → (∀ k ∈ ks, I c k) → bakeOf fixed c.less ks = some bake →
      (∀ o, old = some o → Q c o) → rebakeG bake old g = some (bake', g') → Q c bake')
    {cur : Bell} {rest q' : List Bell} {qs qs' : M Bell Unit} {st st' : BSt M}
    (hI : PredInv Q I st) (h : bakeStep E cur rest qs st = some (q', qs', st')) : PredInv Q I st' := by
  simp only [bakeStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨sites, hs, new, hnew, ⟨changed, st3⟩, hfold, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, rfl⟩ := he
  have hS : ∀ c k, (c, k) ∈ sites → I c k := by
    simp only [sitesOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨d, hd, s, hsb, ⟨out, sites'⟩, hk, rfl⟩ := hs
    exact hsites cur s d out sites' (hI.1 cur s hsb) hd hk
  have hN : ∀ c ks, Treap.get new c = some ks → ∀ k ∈ ks, I c k := by
    intro c ks hc k hk
    rcases newFold_back E.vars sites Treap.empty new hnew c ks hc k hk with ⟨_, h0, _⟩ | hm
    · simp [Treap.get_empty] at h0
    · exact hS c k hm
  refine touchFold_pred E hstep cur new hN _ [] changed _ _ ?_ hfold
  exact ⟨hI.1, hI.2⟩

/-- **A property of the bakes that the worklist keeps** holds of every bake
at its end. -/
theorem bakeLoop_pred (E : BEnv M) {Q I : Bell → Sock → Prop} (hroot : Q E.root E.root.less)
    (hsites : ∀ cur s d out sites, Q cur s → E.dat cur = some d →
      know E.fold d.nomm s E.dat idc = some (out, sites) → ∀ c k, (c, k) ∈ sites → I c k)
    (hstep : ∀ c fixed ks bake old g bake' g', c ≠ E.root → (∀ k ∈ ks, I c k) → bakeOf fixed c.less ks = some bake →
      (∀ o, old = some o → Q c o) → rebakeG bake old g = some (bake', g') → Q c bake')
    {n : Nat} {st : BSt M}
    (h : bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st) :
    ∀ c s, Treap.get st.bak c = some s → Q c s := by
  suffices ∀ n q qs (st0 st1 : BSt M), PredInv Q I st0 → bakeLoop E n q qs st0 = some st1 → PredInv Q I st1 by
    refine (this n _ _ _ st ⟨fun c s hs => ?_, fun c b ks hb => ?_⟩ h).1
    · simp only [bakeInit, Treap.get_put, Treap.get_empty] at hs
      split at hs
      · rename_i e; cases hs; subst e; exact hroot
      · cases hs
    · simp [bakeInit, Treap.gut, Treap.get_empty] at hb
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; simp [bakeLoop] at h
  | succ n ih =>
    intro q qs st0 st1 hI h
    cases q with
    | nil => simp only [bakeLoop, Option.some.injEq] at h; subst h; exact hI
    | cons cur rest =>
      simp only [bakeLoop, Option.bind_eq_some_iff] at h
      obtain ⟨⟨q', qs', st2⟩, h1, h2⟩ := h
      exact ih q' qs' st2 st1 (bakeStep_pred E hsites hstep hI h1) h2

/-- **What is left of HImp**: under every bake that is under its function's
code requirement (or is it), every site `+know` lists, of a callee that is
not the root, has a sock that shares a noun with the callee's code
requirement.  **False on the real compiler** (`SitesMeetFalse.lean`,
`bakeDropWitness`): a site after a call that never returns, in a branch that
`+know` folds to and the analysis did not keep, and with it the conclusion
of `bakes_ok_of_meet`.  Do not build on it. -/
def SitesMeet (E : BEnv M) : Prop :=
  ∀ cur s d out sites, BakeOK cur.less s → E.dat cur = some d →
    know E.fold d.nomm s E.dat idc = some (out, sites) → ∀ c k, (c, k) ∈ sites → c ≠ E.root →
      ∃ y, Fits c.less y ∧ Fits k y

/-- **Every bake at the end of the worklist is under its code bell's code
requirement** (`BakeOK`, the conclusion `SitesMeet` was to give), with no
hypothesis: the guard of `+bake-graph` makes every new bake `BakeOK`
(`bakeOf_ok`) and a rebake keeps it (`rebakeG_ok`). -/
theorem bakes_ok (E : BEnv M) {n : Nat} {st : BSt M}
    (h : bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st) :
    ∀ c s, Treap.get st.bak c = some s → BakeOK c.less s :=
  bakeLoop_pred E (I := fun _ _ => True) (Or.inl rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ hb ho hre => rebakeG_ok (bakeOf_ok hb) ho hre) h

/-- **HImp from the sites**, now a corollary of `bakes_ok` (the hypothesis
`SitesMeet` is not used). -/
theorem bakes_ok_of_meet {E : BEnv M} (_hm : SitesMeet E) {n : Nat} {st : BSt M}
    (h : bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st) :
    ∀ c s, Treap.get st.bak c = some s → BakeOK c.less s :=
  bakes_ok E h

end Loop

end Bake

end SkaModel
end Formalization
