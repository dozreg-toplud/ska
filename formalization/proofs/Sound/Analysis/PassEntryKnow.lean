import proofs.Sound.Analysis.PassMeasure
import proofs.Sound.Analysis.SockNorm
import proofs.Sound.Analysis.ConvergeRel

/-!
# The per-entry measure of the pass loop: knowledge, the mask, the map

`PassMeasure.lean` measured on the real compiler that a run of `+run` moves an
entry `[less-code prod map indi seek]` the right way in a lexicographic order.
This file proves it of the model `runDatum` for the first three fields.

## 1. One weight for `less-code` and the product

`kS` weighs what a sock knows: an atom known as `&` weighs `1`, a cell known
as `&` weighs `2` more than its two halves (so `&` over a cell is above the
cell of capes `[& &]` over it, which is what the six runs of `[[& &] |]` to
`[& |]` need), a cell of capes one more than its parts, a `|` part `0` if its
data is `0` and `1` otherwise.  `GenZ T S` (`S` forgets parts of `T`: `S` is
`T`, the unknown sock, the folding cons `+knit-fold:so` of such of `T`'s head
and tail, or, for a `T` that knows a cell, their cons `+knit:so`) is what
`+app:ca` makes of a sock (`genZ_app`), what the merge of `+run` makes of the
old product (`mergeProd_genZ`), and, through `+uni:ca` with the old cape, what
the old `less-code` is of the new one (`less_genZ`).  Along `GenZ` the weight
only falls, and strictly unless the socks are equal, for a `T` that is not
`%void` (`genZ_k`).  Example: `[& 1 2]` weighs 4, the `[[| |] 0 0]` that a
join may keep of it weighs 1, and `[| 0]` weighs 0.

So, per entry, after its first run: `less-code` only rises in `kS`, strictly
when it changes, and stays at most `kS bus` (`runDatum_less_step`); and the
product only falls in `kS`, strictly when it changes (`runDatum_prod_step`).

`less-code` needs a condition on `bus`: `Tidy` (data `0` under every `|`, a cell of data under every cell of
the cape, no `[| |]`).  Without it the step is false: on
`bus = [[& |] [1 7]]` the old `less-code` `+app:ca [& |]` is `bus` itself and
the new one with a `want` of `[& &]` is `[[& |] [1 0]]`, with the same cape, and
a later `want` of `|` gives `bus` again.  The subject sock of an
identity is tidy: the root `&+sub` is, and the identity of a call is the sock
of the call site through `+fold-dark` (`foldDark_tidy`).  The sock of a call
site and a product are only loosely tidy (`TidyLoose`: `Tidy` without the
clause "no `[| |]`"), because `+knit:so` keeps the cell of two unknown nouns
as `[[| |] 0 0]`.  `+hed:so`, `+tel:so`, `+knit-fold:so` and `+app:ca` keep
`Tidy` and `+knit:so` keeps `TidyLoose` (here); the other operations, every
run of `fol-loop` and every write of the graph are in `PassTidy.lean`.

## 2. The map

For a product that does not change, the map moves in the order `MapLt`: the
number of leaves of the product's cape whose map is not `~` falls, else the
number of cells of the cape at which the map is a non-zero atom falls.  The map must be `PiNorm` (no `[~ ~]`, which `+cons:pi`
never makes); the merge keeps it.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## The weight -/

/-- The weight of a noun known as `&`. -/
def kW : Noun → Nat
  | Noun.atom _ => 1
  | Noun.cell x y => kW x + kW y + 2

/-- The weight of a cape over its data.  A cell of capes over an atom of data
weighs `2`, one more than the `[[| |] 0 0]` that a join may keep of it (no
sock of the scan is such a sock; the value only makes `genZ_k` hold of every
sock). -/
def kC : Cape → Noun → Nat
  | Cape.no, d => if d = A 0 then 0 else 1
  | Cape.yes, d => kW d
  | Cape.cell _ _, Noun.atom _ => 2
  | Cape.cell l r, Noun.cell x y => kC l x + kC r y + 1

/-- **What a sock knows**, as a number. -/
def kS : Sock → Nat
  | Sock.void => 0
  | Sock.mk c d => kC c d

theorem kS_dunno : kS Sock.dunno = 0 := rfl

/-- **`S` forgets parts of `T`**: `S` is `T`, the unknown sock, the folding
cons (`+knit-fold:so`) of such of the head and the tail of `T`, or, for a `T`
that knows a cell, the cons (`+knit:so`) of such.  (`GenLe` with the unknown
sock `[| ~]` only.)  The last case is what a join that is sure of the cell
makes: of `[& 1 2]` it may keep `[[| |] 0 0]`, the cons of two unknown
socks. -/
inductive GenZ : Sock → Sock → Prop where
  | refl (T : Sock) : GenZ T T
  | dunno (T : Sock) : GenZ T Sock.dunno
  | knit {T S1 S2 : Sock} : GenZ (So.hed T) S1 → GenZ (So.tel T) S2 → GenZ T (So.knitFold S1 S2)
  | cons {T S1 S2 : Sock} : So.cell T = true → GenZ (So.hed T) S1 → GenZ (So.tel T) S2 →
      GenZ T (So.knit S1 S2)

theorem knitFold_dunno_dunno : So.knitFold Sock.dunno Sock.dunno = Sock.dunno := by decide

theorem hed_dunno : So.hed Sock.dunno = Sock.dunno := rfl
theorem tel_dunno : So.tel Sock.dunno = Sock.dunno := rfl

theorem genZ_dunno_inv {T S : Sock} (h : GenZ T S) : T = Sock.dunno → S = Sock.dunno := by
  induction h with
  | refl => exact id
  | dunno => intro _; rfl
  | knit _ _ ih1 ih2 =>
    intro e; subst e
    rw [ih1 hed_dunno, ih2 tel_dunno]; exact knitFold_dunno_dunno
  | cons hc _ _ _ _ =>
    intro e; subst e
    exact absurd hc (by decide)

/-- The folding cons of two socks: `%void`, the unknown sock, or a cell of
capes over a cell of data with the two socks as its head and tail. -/
theorem knitFold_cases (S1 S2 : Sock) :
    So.knitFold S1 S2 = Sock.void ∨ So.knitFold S1 S2 = Sock.dunno ∨
      ∃ l r d1 d2, S1 = Sock.mk l d1 ∧ S2 = Sock.mk r d2 ∧ ¬ (l = Cape.no ∧ r = Cape.no) ∧
        So.knitFold S1 S2 = Sock.mk (Cape.cell l r) (C d1 d2) := by
  cases S1 with
  | void => left; cases S2 <;> rfl
  | mk l d1 =>
    cases S2 with
    | void => left; rfl
    | mk r d2 =>
      right
      simp only [So.knitFold, Ca.con]
      by_cases hc : l = Cape.no ∧ r = Cape.no
      · left; simp [hc]
      · right; exact ⟨l, r, d1, d2, rfl, rfl, hc, by simp [hc]⟩

/-- The cons of two socks: `%void`, or a cell of capes over a cell of data
with the two socks as its head and tail. -/
theorem knit_cases (S1 S2 : Sock) :
    So.knit S1 S2 = Sock.void ∨
      ∃ l r d1 d2, S1 = Sock.mk l d1 ∧ S2 = Sock.mk r d2 ∧
        So.knit S1 S2 = Sock.mk (Cape.cell l r) (C d1 d2) := by
  cases S1 with
  | void => left; cases S2 <;> rfl
  | mk l d1 =>
    cases S2 with
    | void => left; rfl
    | mk r d2 => right; exact ⟨l, r, d1, d2, rfl, rfl, rfl⟩

theorem kS_knitFold_le (S1 S2 : Sock) : kS (So.knitFold S1 S2) ≤ kS S1 + kS S2 + 1 := by
  rcases knitFold_cases S1 S2 with e | e | ⟨l, r, d1, d2, rfl, rfl, _, e⟩
  · rw [e]; simp [kS]
  · rw [e, kS_dunno]; omega
  · rw [e]; simp [kS, kC]

theorem kS_knit_le (S1 S2 : Sock) : kS (So.knit S1 S2) ≤ kS S1 + kS S2 + 1 := by
  rcases knit_cases S1 S2 with e | ⟨l, r, d1, d2, rfl, rfl, e⟩
  · rw [e]; simp [kS]
  · rw [e]; simp [kS, kC]

theorem kW_pos : ∀ d : Noun, 1 ≤ kW d
  | Noun.atom _ => by simp [kW]
  | Noun.cell x y => by simp [kW]

theorem kC_zero : ∀ (c : Cape) (d : Noun), kC c d = 0 → Sock.mk c d = Sock.dunno
  | Cape.no, d, h => by
    simp only [kC] at h
    by_cases hd : d = A 0
    · subst hd; rfl
    · rw [ite_eq_right hd] at h; cases h
  | Cape.yes, d, h => by have := kW_pos d; simp only [kC] at h; omega
  | Cape.cell _ _, Noun.atom _, h => by simp [kC] at h
  | Cape.cell _ _, Noun.cell _ _, h => by simp [kC] at h

/-- **Along `GenZ` the weight falls, strictly unless the socks are equal**, for
a `T` that is not `%void`. -/
theorem genZ_k {T S : Sock} (h : GenZ T S) : T ≠ Sock.void → S = T ∨ kS S < kS T := by
  induction h with
  | refl => intro _; exact Or.inl rfl
  | dunno T =>
    intro hv
    cases T with
    | void => exact absurd rfl hv
    | mk c d =>
      by_cases h0 : kC c d = 0
      · left; exact (kC_zero c d h0).symm
      · right; show 0 < kC c d; omega
  | @knit T S1 S2 g1 g2 ih1 ih2 =>
    intro hv
    cases T with
    | void => exact absurd rfl hv
    | mk c d =>
    have flat : So.hed (Sock.mk c d) = Sock.dunno → So.tel (Sock.mk c d) = Sock.dunno →
        So.knitFold S1 S2 = Sock.mk c d ∨ kS (So.knitFold S1 S2) < kS (Sock.mk c d) := by
      intro e1 e2
      rw [genZ_dunno_inv g1 e1, genZ_dunno_inv g2 e2, knitFold_dunno_dunno]
      by_cases h0 : kC c d = 0
      · left; exact (kC_zero c d h0).symm
      · right; show 0 < kC c d; omega
    have i1 := ih1 (hed_ne_void hv)
    have i2 := ih2 (tel_ne_void hv)
    have b1 : kS S1 ≤ kS (So.hed (Sock.mk c d)) := by
      rcases i1 with e | e
      · exact Nat.le_of_eq (congrArg kS e)
      · exact Nat.le_of_lt e
    have b2 : kS S2 ≤ kS (So.tel (Sock.mk c d)) := by
      rcases i2 with e | e
      · exact Nat.le_of_eq (congrArg kS e)
      · exact Nat.le_of_lt e
    have kl := kS_knitFold_le S1 S2
    cases c with
    | no => exact flat rfl rfl
    | yes =>
      cases d with
      | atom _ => exact flat rfl rfl
      | cell x y =>
        right
        have b1' : kS S1 ≤ kW x := b1
        have b2' : kS S2 ≤ kW y := b2
        show kS (So.knitFold S1 S2) < kW x + kW y + 2
        omega
    | cell l r =>
      cases d with
      | atom _ => exact flat rfl rfl
      | cell x y =>
        simp only [So.hed, So.tel] at i1 i2 b1 b2
        rcases knitFold_cases S1 S2 with e | e | ⟨l', r', d1, d2, rfl, rfl, _, e⟩
        · right; rw [e]; show 0 < kC l x + kC r y + 1; omega
        · right; rw [e]; show 0 < kC l x + kC r y + 1; omega
        · rcases i1 with e1 | e1
          · rcases i2 with e2 | e2
            · left; cases e1; cases e2; exact e
            · right; rw [e]; simp only [kS] at e2 b1 ⊢; show kC l' d1 + kC r' d2 + 1 < kC l x + kC r y + 1; omega
          · right; rw [e]; simp only [kS] at e1 b2 ⊢; show kC l' d1 + kC r' d2 + 1 < kC l x + kC r y + 1; omega
  | @cons T S1 S2 hc g1 g2 ih1 ih2 =>
    intro hv
    cases T with
    | void => exact absurd rfl hv
    | mk c d =>
    have i1 := ih1 (hed_ne_void hv)
    have i2 := ih2 (tel_ne_void hv)
    have b1 : kS S1 ≤ kS (So.hed (Sock.mk c d)) := by
      rcases i1 with e | e
      · exact Nat.le_of_eq (congrArg kS e)
      · exact Nat.le_of_lt e
    have b2 : kS S2 ≤ kS (So.tel (Sock.mk c d)) := by
      rcases i2 with e | e
      · exact Nat.le_of_eq (congrArg kS e)
      · exact Nat.le_of_lt e
    have kl := kS_knit_le S1 S2
    cases c with
    | no => exact absurd hc (by simp [So.cell])
    | yes =>
      cases d with
      | atom _ => exact absurd hc (by simp [So.cell])
      | cell x y =>
        right
        have b1' : kS S1 ≤ kW x := b1
        have b2' : kS S2 ≤ kW y := b2
        show kS (So.knit S1 S2) < kW x + kW y + 2
        omega
    | cell l r =>
      cases d with
      | atom k =>
        right
        rw [genZ_dunno_inv g1 rfl, genZ_dunno_inv g2 rfl]
        show kS (So.knit Sock.dunno Sock.dunno) < 2
        decide
      | cell x y =>
        simp only [So.hed, So.tel] at i1 i2 b1 b2
        rcases knit_cases S1 S2 with e | ⟨l', r', d1, d2, rfl, rfl, e⟩
        · right; rw [e]; show 0 < kC l x + kC r y + 1; omega
        · rcases i1 with e1 | e1
          · rcases i2 with e2 | e2
            · left; cases e1; cases e2; exact e
            · right; rw [e]; simp only [kS] at e2 b1 ⊢; show kC l' d1 + kC r' d2 + 1 < kC l x + kC r y + 1; omega
          · right; rw [e]; simp only [kS] at e1 b2 ⊢; show kC l' d1 + kC r' d2 + 1 < kC l x + kC r y + 1; omega


/-! ## `+app:ca` on a tidy sock -/

/-- `S` forgets parts of `s` when it is `+app:ca` of a mask on `s`. -/
theorem genZ_app : ∀ (c : Cape) (s : Sock), GenZ s (Ca.app c s) := by
  intro c
  induction c with
  | yes =>
    intro s; cases s with
    | void => exact GenZ.refl _
    | mk cs d => unfold Ca.app; split <;> (try split) <;> first | exact GenZ.refl _ | exact GenZ.dunno _
  | no =>
    intro s; cases s with
    | void => exact GenZ.refl _
    | mk cs d => unfold Ca.app; split <;> (try split) <;> first | exact GenZ.refl _ | exact GenZ.dunno _
  | cell x y ihx ihy =>
    intro s; cases s with
    | void => exact GenZ.refl _
    | mk cs d =>
      unfold Ca.app; split
      · exact GenZ.refl _
      · split
        · exact GenZ.dunno _
        · exact GenZ.knit (ihx _) (ihy _)

/-- **A tidy cape over its data**: `0` under every `|`, a cell of data under
every cell of the cape, and no cell `[| |]`. -/
def TidyC : Cape → Noun → Prop
  | Cape.no, d => d = A 0
  | Cape.yes, _ => True
  | Cape.cell _ _, Noun.atom _ => False
  | Cape.cell l r, Noun.cell x y => ¬ (l = Cape.no ∧ r = Cape.no) ∧ TidyC l x ∧ TidyC r y

/-- A tidy sock (`%void` is tidy). -/
def Tidy : Sock → Prop
  | Sock.void => True
  | Sock.mk c d => TidyC c d

theorem tidy_dunno : Tidy Sock.dunno := rfl

theorem tidy_root (sub : Noun) : Tidy (Sock.mk Cape.yes sub) := trivial

theorem tidy_hed {s : Sock} (h : Tidy s) : Tidy (So.hed s) := by
  cases s with
  | void => trivial
  | mk c d =>
    cases c with
    | no => exact tidy_dunno
    | yes => cases d with
      | atom _ => exact tidy_dunno
      | cell _ _ => trivial
    | cell l r => cases d with
      | atom _ => exact absurd h id
      | cell x y => exact h.2.1

theorem tidy_tel {s : Sock} (h : Tidy s) : Tidy (So.tel s) := by
  cases s with
  | void => trivial
  | mk c d =>
    cases c with
    | no => exact tidy_dunno
    | yes => cases d with
      | atom _ => exact tidy_dunno
      | cell _ _ => trivial
    | cell l r => cases d with
      | atom _ => exact absurd h id
      | cell x y => exact h.2.2

/-! ## Loosely tidy socks: tidy but for `[| |]` -/

/-- **A loosely tidy cape over its data**: `0` under every `|` of the cape and
a cell of data under every cell of the cape.  A cell `[| |]` of two unknown
capes is allowed, and that is all that tells a loosely tidy sock from a tidy
one: the product `[[| |] 0 0]` of a cons of two unknown nouns is loosely tidy
and not tidy.  The products of the scan and the socks of its call sites are
loosely tidy; its identities, which pass through `+fold-dark`, and its code
requirements are tidy.  These are the two clauses that `+norm-sock` and
`+huge:so` need in order not to crash. -/
def TidyLooseC : Cape → Noun → Prop
  | Cape.no, d => d = A 0
  | Cape.yes, _ => True
  | Cape.cell _ _, Noun.atom _ => False
  | Cape.cell l r, Noun.cell x y => TidyLooseC l x ∧ TidyLooseC r y

/-- A loosely tidy sock (`%void` is loosely tidy). -/
def TidyLoose : Sock → Prop
  | Sock.void => True
  | Sock.mk c d => TidyLooseC c d

theorem tidyLoose_void : TidyLoose Sock.void := trivial

theorem tidyLoose_dunno : TidyLoose Sock.dunno := rfl

theorem tidyLoose_yes (d : Noun) : TidyLoose (Sock.mk Cape.yes d) := trivial

/-- The sock `[[| |] 0 0]` of a cell of which nothing else is known is loosely tidy. -/
theorem tidyLoose_darkCell : TidyLoose Sock.darkCell := ⟨rfl, rfl⟩

theorem noDark_cell_of {l r : Cape} (e : ¬ (l = Cape.no ∧ r = Cape.no)) (h1 : l.noDark = true)
    (h2 : r.noDark = true) : (Cape.cell l r).noDark = true := by
  cases l <;> cases r <;> simp_all [Cape.noDark]

theorem tidyC_iff : ∀ (c : Cape) (d : Noun), TidyC c d ↔ TidyLooseC c d ∧ c.noDark = true
  | Cape.no, _ => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  | Cape.yes, _ => ⟨fun _ => ⟨trivial, rfl⟩, fun _ => trivial⟩
  | Cape.cell _ _, Noun.atom _ => ⟨fun h => absurd h id, fun h => absurd h.1 id⟩
  | Cape.cell l r, Noun.cell x y => by
    constructor
    · intro h
      obtain ⟨a1, b1⟩ := (tidyC_iff l x).mp h.2.1
      obtain ⟨a2, b2⟩ := (tidyC_iff r y).mp h.2.2
      exact ⟨⟨a1, a2⟩, noDark_cell_of h.1 b1 b2⟩
    · intro h
      obtain ⟨e, n1, n2⟩ := noDark_cell' h.2
      exact ⟨e, (tidyC_iff l x).mpr ⟨h.1.1, n1⟩, (tidyC_iff r y).mpr ⟨h.1.2, n2⟩⟩

/-- **A tidy sock is a loosely tidy sock with no `[| |]` in its cape.** -/
theorem tidy_iff {s : Sock} : Tidy s ↔ TidyLoose s ∧ s.capeD.noDark = true := by
  cases s with
  | void => exact ⟨fun _ => ⟨trivial, rfl⟩, fun _ => trivial⟩
  | mk c d => exact tidyC_iff c d

/-- A tidy sock is loosely tidy. -/
theorem tidy_loose {s : Sock} (h : Tidy s) : TidyLoose s := (tidy_iff.mp h).1

theorem tidyLoose_hed {s : Sock} (h : TidyLoose s) : TidyLoose (So.hed s) := by
  cases s with
  | void => trivial
  | mk c d =>
    cases c with
    | no => exact tidyLoose_dunno
    | yes => cases d with
      | atom _ => exact tidyLoose_dunno
      | cell _ _ => trivial
    | cell l r => cases d with
      | atom _ => exact absurd h id
      | cell x y => exact h.1

theorem tidyLoose_tel {s : Sock} (h : TidyLoose s) : TidyLoose (So.tel s) := by
  cases s with
  | void => trivial
  | mk c d =>
    cases c with
    | no => exact tidyLoose_dunno
    | yes => cases d with
      | atom _ => exact tidyLoose_dunno
      | cell _ _ => trivial
    | cell l r => cases d with
      | atom _ => exact absurd h id
      | cell x y => exact h.2

theorem tidyLoose_sockAt : ∀ (ρ : List Bool) {s : Sock}, TidyLoose s → TidyLoose (sockAt s ρ)
  | [], _, h => h
  | false :: ρ, _, h => tidyLoose_sockAt ρ (tidyLoose_hed h)
  | true :: ρ, _, h => tidyLoose_sockAt ρ (tidyLoose_tel h)

/-- **A loosely tidy sock is well formed**: no part of it is a cell cape over
atom data, because every part of a loosely tidy sock is loosely tidy and a
loosely tidy cell cape lies over a cell of data. -/
theorem tidyLoose_wellFormed {s : Sock} (h : TidyLoose s) : WellFormed s := by
  intro ρ c1 c2 k e
  have ht := tidyLoose_sockAt ρ h
  rw [e] at ht
  exact ht

/-- **A tidy sock is well formed.** -/
theorem tidy_wellFormed {s : Sock} (h : Tidy s) : WellFormed s := tidyLoose_wellFormed (tidy_loose h)

theorem tidy_knitFold {a b : Sock} (ha : Tidy a) (hb : Tidy b) : Tidy (So.knitFold a b) := by
  rcases knitFold_cases a b with e | e | ⟨l, r, d1, d2, rfl, rfl, hn, e⟩
  · rw [e]; trivial
  · rw [e]; exact tidy_dunno
  · rw [e]; exact ⟨hn, ha, hb⟩

/-- **`+knit:so` keeps loosely tidy socks**: the cons of two unknown socks is
`[[| |] 0 0]`, which is loosely tidy and not tidy. -/
theorem tidyLoose_knit {a b : Sock} (ha : TidyLoose a) (hb : TidyLoose b) : TidyLoose (So.knit a b) := by
  rcases knit_cases a b with e | ⟨l, r, d1, d2, rfl, rfl, e⟩
  · rw [e]; trivial
  · rw [e]; exact ⟨ha, hb⟩

theorem tidyLoose_knitFold {a b : Sock} (ha : TidyLoose a) (hb : TidyLoose b) :
    TidyLoose (So.knitFold a b) := by
  rcases knitFold_cases a b with e | e | ⟨l, r, d1, d2, rfl, rfl, _, e⟩
  · rw [e]; trivial
  · rw [e]; exact tidyLoose_dunno
  · rw [e]; exact ⟨ha, hb⟩

/-- The cons of a join keeps loosely tidy socks, sure of the cell or not. -/
theorem tidyLoose_joinKnit (sure : Bool) {a b : Sock} (ha : TidyLoose a) (hb : TidyLoose b) :
    TidyLoose (joinKnit sure a b) := by
  unfold joinKnit; split
  · exact tidyLoose_knit ha hb
  · exact tidyLoose_knitFold ha hb

theorem tidyC_norm : ∀ (c : Cape) (d : Noun), TidyC c d → NormCape c
  | Cape.no, _, _ => trivial
  | Cape.yes, _, _ => trivial
  | Cape.cell _ _, Noun.atom _, h => absurd h id
  | Cape.cell l r, Noun.cell x y, h => by
    have nl := tidyC_norm l x h.2.1
    have nr := tidyC_norm r y h.2.2
    refine ⟨?_, nl, nr⟩
    cases e1 : l.isNo <;> cases e2 : r.isNo <;> simp
    exact h.1 ⟨nl.eq_no e1, nr.eq_no e2⟩

theorem tidy_norm {s : Sock} (h : Tidy s) : NormSock s := by
  cases s with
  | void => trivial
  | mk c d => exact tidyC_norm c d h

theorem tidyC_of_loose : ∀ (c : Cape) (d : Noun), TidyLooseC c d → NormCape c → TidyC c d
  | Cape.no, _, h, _ => h
  | Cape.yes, _, _, _ => trivial
  | Cape.cell _ _, Noun.atom _, h, _ => absurd h id
  | Cape.cell l r, Noun.cell x y, h, hn =>
    ⟨by rintro ⟨rfl, rfl⟩; exact absurd hn.1 (by simp [Cape.isNo]),
      tidyC_of_loose l x h.1 hn.2.1, tidyC_of_loose r y h.2 hn.2.2⟩

/-- A loosely tidy sock with a normal cape (no `[| |]`) is tidy. -/
theorem tidy_of_loose {s : Sock} (h : TidyLoose s) (hn : NormSock s) : Tidy s := by
  cases s with
  | void => trivial
  | mk c d => exact tidyC_of_loose c d h hn

theorem foldDarkGo_loose : ∀ (c : Cape) (d : Noun) (r : Cape × Noun), TidyLooseC c d →
    foldDarkGo c d = some r → TidyLooseC r.1 r.2 := by
  intro c
  induction c with
  | no => intro d r h e; rw [foldDarkGo_no] at e; cases e; exact h
  | yes => intro d r h e; rw [foldDarkGo_yes] at e; cases e; trivial
  | cell ch ct ih1 ih2 =>
    intro d r h e
    cases d with
    | atom k => exact absurd h id
    | cell dh dt =>
      simp only [foldDarkGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨l, hl, r', hr, rfl⟩ := e
      have nl := ih1 dh l h.1 hl
      have nr := ih2 dt r' h.2 hr
      split
      · rfl
      · split
        · exact h
        · exact ⟨nl, nr⟩

/-- **`+fold-dark` makes a tidy sock of a loosely tidy one**: the subject sock
of an identity of the scan is tidy. -/
theorem foldDark_tidy {s s' : Sock} (h : TidyLoose s) (e : foldDark s = some s') : Tidy s' := by
  refine tidy_of_loose ?_ (foldDark_norm e)
  cases s with
  | void => cases e; trivial
  | mk c d =>
    simp only [foldDark, Option.map_eq_some_iff] at e
    obtain ⟨r, hr, rfl⟩ := e
    exact foldDarkGo_loose c d r h hr

/-- `+fold-dark` returns a tidy sock as it is. -/
theorem foldDark_of_tidy {s : Sock} (h : Tidy s) : foldDark s = some s :=
  foldDark_of_norm (tidy_norm h) (tidy_wellFormed h)

/-- `+fold-dark` does not crash on a loosely tidy sock. -/
theorem foldDark_some_loose {s : Sock} (h : TidyLoose s) : ∃ s', foldDark s = some s' ∧ Tidy s' := by
  obtain ⟨s', e⟩ := foldDark_some (tidyLoose_wellFormed h)
  exact ⟨s', e, foldDark_tidy h e⟩

theorem app_dunno (c : Cape) : Ca.app c Sock.dunno = Sock.dunno := by
  cases c <;> simp [Ca.app, Sock.dunno]

theorem app_no_tidy {s : Sock} (hs : Tidy s) (hv : s ≠ Sock.void) : Ca.app Cape.no s = Sock.dunno := by
  cases s with
  | void => exact absurd rfl hv
  | mk cs d =>
    unfold Ca.app; split
    · rename_i h; subst h; have : d = A 0 := hs; subst this; rfl
    · rw [ite_eq_left (Or.inl rfl)]

theorem app_yes_tidy {s : Sock} (hs : Tidy s) : Ca.app Cape.yes s = s := by
  cases s with
  | void => rfl
  | mk cs d =>
    unfold Ca.app; split
    · rfl
    · split
      · rename_i _ h
        rcases h with h | h
        · cases h
        · subst h; have : d = A 0 := hs; subst this; rfl
      · rfl

theorem app_cell_tidy {s : Sock} (x y : Cape) (hs : Tidy s) (hv : s ≠ Sock.void) :
    Ca.app (Cape.cell x y) s = So.knitFold (Ca.app x (So.hed s)) (Ca.app y (So.tel s)) := by
  cases s with
  | void => exact absurd rfl hv
  | mk cs d =>
    by_cases h1 : Cape.cell x y = cs
    · subst h1
      cases d with
      | atom _ => exact absurd hs id
      | cell dh dt =>
        rw [app_self]
        simp only [So.hed, So.tel, app_self]
        simp [So.knitFold, Ca.con, hs.1]
    · by_cases h2 : cs = Cape.no
      · subst h2
        have : d = A 0 := hs; subst this
        show Ca.app (Cape.cell x y) Sock.dunno = So.knitFold (Ca.app x Sock.dunno) (Ca.app y Sock.dunno)
        rw [app_dunno, app_dunno, app_dunno, knitFold_dunno_dunno]
      · rw [Ca.app.eq_def]; dsimp only
        rw [ite_eq_right h1, ite_eq_right (by rintro (h | h) <;> first | exact h2 h | cases h)]

theorem tidy_app : ∀ (c : Cape) {s : Sock}, Tidy s → Tidy (Ca.app c s) := by
  intro c
  induction c with
  | yes => intro s hs; rw [app_yes_tidy hs]; exact hs
  | no =>
    intro s hs
    by_cases hv : s = Sock.void
    · subst hv; rw [app_void]; trivial
    · rw [app_no_tidy hs hv]; exact tidy_dunno
  | cell x y ihx ihy =>
    intro s hs
    by_cases hv : s = Sock.void
    · subst hv; rw [app_void]; trivial
    · rw [app_cell_tidy x y hs hv]; exact tidy_knitFold (ihx (tidy_hed hs)) (ihy (tidy_tel hs))

theorem app_capeNo {c : Cape} (hc : CapeNo c) : ∀ {s : Sock}, Tidy s → s ≠ Sock.void → Ca.app c s = Sock.dunno := by
  induction hc with
  | no => intro s hs hv; exact app_no_tidy hs hv
  | cell _ _ iha ihb =>
    intro s hs hv
    rw [app_cell_tidy _ _ hs hv, iha (tidy_hed hs) (hed_ne_void hv), ihb (tidy_tel hs) (tel_ne_void hv)]
    exact knitFold_dunno_dunno

theorem knitFold_eq_dunno {a b : Sock} (e : So.knitFold a b = Sock.dunno) (ha : Tidy a) (hb : Tidy b) :
    a = Sock.dunno ∧ b = Sock.dunno := by
  rcases knitFold_cases a b with e' | e' | ⟨l, r, d1, d2, rfl, rfl, hn, e'⟩
  · rw [e'] at e; cases e
  · cases a with
    | void => simp [So.knitFold, Sock.dunno] at e
    | mk l d1 =>
      cases b with
      | void => simp [So.knitFold, Sock.dunno] at e
      | mk r d2 =>
        simp only [So.knitFold, Ca.con] at e
        by_cases hc : l = Cape.no ∧ r = Cape.no
        · obtain ⟨rfl, rfl⟩ := hc
          have e1 : d1 = A 0 := ha
          have e2 : d2 = A 0 := hb
          subst e1; subst e2; exact ⟨rfl, rfl⟩
        · simp [hc, Sock.dunno] at e
  · rw [e'] at e; cases e

/-- The folding cons of two forgetful socks forgets the folding cons. -/
theorem genZ_knitFold_cong {X1 X2 Y1 Y2 : Sock} (g1 : GenZ X1 Y1) (g2 : GenZ X2 Y2) (t1 : Tidy X1) (t2 : Tidy X2)
    (v1 : X1 ≠ Sock.void) (v2 : X2 ≠ Sock.void) :
    GenZ (So.knitFold X1 X2) (So.knitFold Y1 Y2) := by
  rcases knitFold_cases X1 X2 with e | e | ⟨l, r, d1, d2, rfl, rfl, hn, e⟩
  · exact absurd e (knitFold_ne_void v1 v2)
  · obtain ⟨h1, h2⟩ := knitFold_eq_dunno e t1 t2
    subst h1; subst h2
    rw [e, genZ_dunno_inv g1 rfl, genZ_dunno_inv g2 rfl, knitFold_dunno_dunno]
    exact GenZ.refl _
  · rw [e]
    exact GenZ.knit g1 g2

/-- **`+app:ca` is monotone in the mask** (`CapeLe`) on a tidy sock: a higher
mask forgets less. -/
theorem app_mono {c1 c2 : Cape} (h : CapeLe c1 c2) : ∀ {s : Sock}, Tidy s → GenZ (Ca.app c2 s) (Ca.app c1 s) := by
  induction h with
  | no hc d =>
    intro s hs
    by_cases hv : s = Sock.void
    · subst hv; rw [app_void, app_void]; exact GenZ.refl _
    · rw [app_capeNo hc hs hv]; exact GenZ.dunno _
  | yes c =>
    intro s hs; rw [app_yes_tidy hs]; exact genZ_app c s
  | cell _ _ ih1 ih2 =>
    intro s hs
    by_cases hv : s = Sock.void
    · subst hv; rw [app_void, app_void]; exact GenZ.refl _
    · rw [app_cell_tidy _ _ hs hv, app_cell_tidy _ _ hs hv]
      exact genZ_knitFold_cong (ih1 (tidy_hed hs)) (ih2 (tidy_tel hs))
        (tidy_app _ (tidy_hed hs)) (tidy_app _ (tidy_tel hs))
        (app_ne_void _ (hed_ne_void hv)) (app_ne_void _ (tel_ne_void hv))

/-- **`+app:ca` with the cape of its own result** gives the result again, on a
tidy sock. -/
theorem app_idem : ∀ (c : Cape) {s : Sock}, Tidy s → Ca.app (darkOf (Ca.app c s)) s = Ca.app c s := by
  intro c
  induction c with
  | yes =>
    intro s hs; rw [app_yes_tidy hs]
    cases s with
    | void => rfl
    | mk cs d => exact app_self cs d
  | no =>
    intro s hs
    by_cases hv : s = Sock.void
    · subst hv; rfl
    · rw [app_no_tidy hs hv]; exact app_no_tidy hs hv
  | cell x y ihx ihy =>
    intro s hs
    by_cases hv : s = Sock.void
    · subst hv; rfl
    rw [app_cell_tidy x y hs hv]
    rcases knitFold_cases (Ca.app x (So.hed s)) (Ca.app y (So.tel s)) with e | e | ⟨l, r, d1, d2, e1, e2, _, e⟩
    · exact absurd e (knitFold_ne_void (app_ne_void _ (hed_ne_void hv)) (app_ne_void _ (tel_ne_void hv)))
    · rw [e]; exact app_no_tidy hs hv
    · rw [e]
      show Ca.app (Cape.cell l r) s = Sock.mk (Cape.cell l r) (C d1 d2)
      rw [app_cell_tidy l r hs hv]
      have i1 := ihx (tidy_hed hs); rw [e1] at i1; simp only [darkOf] at i1
      have i2 := ihy (tidy_tel hs); rw [e2] at i2; simp only [darkOf] at i2
      rw [i1, i2]; rw [e1, e2] at e; exact e

/-- **The new `less-code` of `+run` is above the old one**: the old one forgets
parts of it, on a tidy `bus`. -/
theorem less_genZ {bus : Sock} (hb : Tidy bus) (want c0 : Cape) :
    GenZ (Ca.app (Ca.uni want (darkOf (Ca.app c0 bus))) bus) (Ca.app c0 bus) := by
  have h := app_mono (capeLe_uni_right want (darkOf (Ca.app c0 bus))) hb
  rw [app_idem c0 hb] at h
  exact h

/-! ## The product -/

theorem genZ_ne_void {T S : Sock} (h : GenZ T S) : T ≠ Sock.void → S ≠ Sock.void := by
  induction h with
  | refl => exact id
  | dunno => intro _ h; cases h
  | knit _ _ ih1 ih2 => intro hv; exact knitFold_ne_void (ih1 (hed_ne_void hv)) (ih2 (tel_ne_void hv))
  | cons _ _ _ ih1 ih2 => intro hv; exact knit_ne_void (ih1 (hed_ne_void hv)) (ih2 (tel_ne_void hv))

/-- The cons of a join, on the forgetful halves of a sock that knows a cell. -/
theorem genZ_joinKnit (sure : Bool) {T S1 S2 : Sock} (hc : So.cell T = true) (g1 : GenZ (So.hed T) S1)
    (g2 : GenZ (So.tel T) S2) : GenZ T (joinKnit sure S1 S2) := by
  unfold joinKnit; split
  · exact GenZ.cons hc g1 g2
  · exact GenZ.knit g1 g2

/-- What a join gives where a side knows only cells, of a sock that knows a
cell: `[[| |] 0 0]`, the cons of two unknown socks, or the unknown sock. -/
theorem genZ_joinDark (sure : Bool) {T : Sock} (hc : So.cell T = true) : GenZ T (joinDark sure).sock := by
  unfold joinDark; split
  · exact GenZ.cons (S1 := Sock.dunno) (S2 := Sock.dunno) hc (GenZ.dunno _) (GenZ.dunno _)
  · exact GenZ.dunno _

theorem doubleInt_genZ : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    b.sock ≠ Sock.void → GenZ b.sock (doubleInt a b).sock := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk hb
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact GenZ.refl _
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  simp only at hb
  cases sb with
  | void => exact absurd rfl hb
  | mk cb db =>
  cases sa with
  | void => rw [doubleInt_void_left rfl hab]; exact GenZ.refl _
  | mk ca da =>
    apply doubleInt_cases_cell (fun r => GenZ (Sock.mk cb db) r.sock) hab (GenZ.dunno _)
    · intro _ hcb _
      exact GenZ.cons (S1 := Sock.dunno) (S2 := Sock.dunno) hcb (GenZ.dunno _) (GenZ.dunno _)
    · intro hno _ hcb
      simp only [not_or] at hno
      have h1 := msr_hed_lt hno.1 da; have h2 := msr_hed_lt hno.2 db
      have h3 := msr_tel_lt hno.1 da; have h4 := msr_tel_lt hno.2 db
      simp only at hk
      exact genZ_joinKnit _ hcb
        (ih ⟨So.hed (Sock.mk ca da), Pi.hed ra⟩ ⟨So.hed (Sock.mk cb db), Pi.hed rb⟩ (by simp only; omega)
          (hed_ne_void (s := Sock.mk cb db) (by intro h; cases h)))
        (ih ⟨So.tel (Sock.mk ca da), Pi.tel ra⟩ ⟨So.tel (Sock.mk cb db), Pi.tel rb⟩ (by simp only; omega)
          (tel_ne_void (s := Sock.mk cb db) (by intro h; cases h)))

theorem msgAnno_genZ : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    b.sock ≠ Sock.void → GenZ b.sock (msgAnno a b).sock := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk hb
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  simp only at hb
  unfold msgAnno
  split
  · rename_i heq
    simp only [Anno.mk.injEq] at heq
    rw [heq.1]; exact GenZ.refl _
  · split
    · exact GenZ.refl _
    · exfalso
      rename_i hh _
      simp only [Anno.mk.injEq] at hh
      exact hb hh.1
    · rename_i ah aT da ra' bh bT db rb' heq1 heq2
      simp only [Anno.mk.injEq] at heq1 heq2
      obtain ⟨rfl, rfl⟩ := heq1
      obtain ⟨rfl, rfl⟩ := heq2
      simp only at hk
      have h1 := msr_hed_lt (c := Cape.cell ah aT) (by simp) da
      have h2 := msr_hed_lt (c := Cape.cell bh bT) (by simp) db
      have h3 := msr_tel_lt (c := Cape.cell ah aT) (by simp) da
      have h4 := msr_tel_lt (c := Cape.cell bh bT) (by simp) db
      split
      · exact genZ_joinDark _ rfl
      · exact genZ_joinKnit _ rfl
          (ih ⟨So.hed (Sock.mk (Cape.cell ah aT) da), Pi.hed ra⟩ ⟨So.hed (Sock.mk (Cape.cell bh bT) db), Pi.hed rb⟩
            (by simp only; omega) (hed_ne_void (s := Sock.mk (Cape.cell bh bT) db) (by intro h; cases h)))
          (ih ⟨So.tel (Sock.mk (Cape.cell ah aT) da), Pi.tel ra⟩ ⟨So.tel (Sock.mk (Cape.cell bh bT) db), Pi.tel rb⟩
            (by simp only; omega) (tel_ne_void (s := Sock.mk (Cape.cell bh bT) db) (by intro h; cases h)))
    · exact GenZ.dunno _

/-- **The product an entry keeps forgets parts of the old one.** -/
theorem mergeProd_genZ (moved : Bool) (new old : Anno) (hv : old.sock ≠ Sock.void) :
    GenZ old.sock (mergeProd moved new old).sock := by
  unfold mergeProd
  split
  · exact msgAnno_genZ _ new old (Nat.lt_succ_self _) hv
  · exact doubleInt_genZ _ new old (Nat.lt_succ_self _) hv

/-- **The product of an entry only falls in `kS`, strictly when it changes**,
and stays not `%void`, once it is not `%void`.  The product is compared as it
is, with its `[| |]`: a product `[& 1 2]` that becomes `[[| |] 0 0]` and then
`[| 0]` falls twice. -/
theorem runDatum_prod_step {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    {rd : Datum × Bool × Bool} (hr : runDatum moved bus out gen' old = some rd)
    (hv : old.prod ≠ Sock.void) :
    (rd.1.prod = old.prod ∨ kS rd.1.prod < kS old.prod) ∧ rd.1.prod ≠ Sock.void := by
  have g := mergeProd_genZ moved out.prod ⟨old.prod, old.map⟩ hv
  have e : rd.1.prod = (mergeProd moved out.prod ⟨old.prod, old.map⟩).sock :=
    congrArg Anno.sock (runDatum_parts hr).2.2.1
  rw [e]
  exact ⟨genZ_k g hv, genZ_ne_void g hv⟩

/-! ## `less-code` -/

/-- **`less-code` of an entry only rises in `kS`, strictly when it changes, and
stays at most `kS bus`**, on a tidy `bus`, once it is a mask of `bus` (which
it is after the first run). -/
theorem runDatum_less_step {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    {rd : Datum × Bool × Bool} (hr : runDatum moved bus out gen' old = some rd)
    (hb : Tidy bus) {c0 : Cape} (h0 : old.less = Ca.app c0 bus) :
    (rd.1.less = old.less ∨ kS old.less < kS rd.1.less) ∧ kS rd.1.less ≤ kS bus := by
  rw [(runDatum_parts hr).2.1]
  by_cases hv : bus = Sock.void
  · subst hv; rw [h0, app_void, app_void]; exact ⟨Or.inl rfl, Nat.le_refl _⟩
  refine ⟨?_, ?_⟩
  · have g := less_genZ hb gen'.want c0
    rw [← h0] at g
    rcases genZ_k g (app_ne_void _ hv) with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  · rcases genZ_k (genZ_app (Ca.uni gen'.want (darkOf old.less)) bus) hv with e | e
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt e


/-! ## The map, for a product that does not change -/

/-- A map with no `[~ ~]`, which `+cons:pi` never makes. -/
def PiNorm : Noun → Prop
  | Noun.atom _ => True
  | Noun.cell x y => ¬ (x = A 0 ∧ y = A 0) ∧ PiNorm x ∧ PiNorm y

theorem pi_hed_cons (x y : Noun) : Pi.hed (Pi.cons x y) = x := by
  unfold Pi.cons; split
  · rename_i h; rw [h.1]; rfl
  · rfl

theorem pi_tel_cons (x y : Noun) : Pi.tel (Pi.cons x y) = y := by
  unfold Pi.cons; split
  · rename_i h; rw [h.2]; rfl
  · rfl

theorem piNorm_hed {m : Noun} (h : PiNorm m) : PiNorm (Pi.hed m) := by
  cases m with
  | atom p => cases p <;> trivial
  | cell x y => exact h.2.1

theorem piNorm_tel {m : Noun} (h : PiNorm m) : PiNorm (Pi.tel m) := by
  cases m with
  | atom p => cases p <;> trivial
  | cell x y => exact h.2.2

/-- `1` where the map at a cell of the cape is a non-zero atom (an axis not
spelled out along the cells). -/
def mapInd : Noun → Nat
  | Noun.atom 0 => 0
  | Noun.atom _ => 1
  | Noun.cell _ _ => 0

theorem mapInd_cons (x y : Noun) : mapInd (Pi.cons x y) = 0 := by
  unfold Pi.cons; split
  · rfl
  · rfl

/-- The leaves of the cape whose map is not `~`. -/
def mapL : Cape → Noun → Nat
  | Cape.cell l r, m => mapL l (Pi.hed m) + mapL r (Pi.tel m)
  | _, m => if m = A 0 then 0 else 1

/-- The cells of the cape at which the map is a non-zero atom. -/
def mapA : Cape → Noun → Nat
  | Cape.cell l r, m => mapA l (Pi.hed m) + mapA r (Pi.tel m) + mapInd m
  | _, _ => 0

/-- **The order in which the map of a fixed product moves**: fewer leaves of
the product's cape with a map, else fewer cells of it at which the map is an
atom. -/
def MapLt (c : Cape) (m' m : Noun) : Prop :=
  mapL c m' < mapL c m ∨ (mapL c m' = mapL c m ∧ mapA c m' < mapA c m)

theorem map_cell_step (l r : Cape) (rb hs ts : Noun) (hp : PiNorm rb)
    (i1 : hs = Pi.hed rb ∨ MapLt l hs (Pi.hed rb)) (i2 : ts = Pi.tel rb ∨ MapLt r ts (Pi.tel rb)) :
    Pi.cons hs ts = rb ∨ MapLt (Cape.cell l r) (Pi.cons hs ts) rb := by
  have eL : mapL (Cape.cell l r) (Pi.cons hs ts) = mapL l hs + mapL r ts := by
    simp only [mapL, pi_hed_cons, pi_tel_cons]
  have eA : mapA (Cape.cell l r) (Pi.cons hs ts) = mapA l hs + mapA r ts := by
    simp only [mapA, pi_hed_cons, pi_tel_cons, mapInd_cons, Nat.add_zero]
  have oL : mapL (Cape.cell l r) rb = mapL l (Pi.hed rb) + mapL r (Pi.tel rb) := by simp only [mapL]
  have oA : mapA (Cape.cell l r) rb = mapA l (Pi.hed rb) + mapA r (Pi.tel rb) + mapInd rb := by
    simp only [mapA]
  unfold MapLt at i1 i2 ⊢
  rcases i1 with e1 | e1 <;> rcases i2 with e2 | e2
  · subst e1; subst e2
    cases rb with
    | atom p =>
      cases p with
      | zero => left; rfl
      | succ q =>
        right; right
        have : mapInd (Noun.atom (q + 1)) = 1 := rfl
        omega
    | cell x y =>
      left
      show Pi.cons x y = C x y
      unfold Pi.cons
      exact ite_eq_right hp.1
  · right; subst e1; omega
  · right; subst e2; omega
  · right; omega

theorem map_knit_step {h t : Anno} {cb : Cape} {db rb : Noun} (hp : PiNorm rb)
    (e : So.knit h.sock t.sock = Sock.mk cb db)
    (ih1 : h.sock = So.hed (Sock.mk cb db) →
      h.src = Pi.hed rb ∨ MapLt (darkOf (So.hed (Sock.mk cb db))) h.src (Pi.hed rb))
    (ih2 : t.sock = So.tel (Sock.mk cb db) →
      t.src = Pi.tel rb ∨ MapLt (darkOf (So.tel (Sock.mk cb db))) t.src (Pi.tel rb)) :
    Pi.cons h.src t.src = rb ∨ MapLt cb (Pi.cons h.src t.src) rb := by
  rcases knit_cases h.sock t.sock with e' | ⟨l, r, d1, d2, e1, e2, e'⟩
  · rw [e'] at e; cases e
  · rw [e'] at e; simp only [Sock.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact map_cell_step l r rb _ _ hp (ih1 e1) (ih2 e2)

theorem map_knitFold_step {h t : Anno} {cb : Cape} {db rb : Noun} (hp : PiNorm rb)
    (e : So.knitFold h.sock t.sock = Sock.mk cb db) (hcb : cb ≠ Cape.no)
    (ih1 : h.sock = So.hed (Sock.mk cb db) →
      h.src = Pi.hed rb ∨ MapLt (darkOf (So.hed (Sock.mk cb db))) h.src (Pi.hed rb))
    (ih2 : t.sock = So.tel (Sock.mk cb db) →
      t.src = Pi.tel rb ∨ MapLt (darkOf (So.tel (Sock.mk cb db))) t.src (Pi.tel rb)) :
    Pi.cons h.src t.src = rb ∨ MapLt cb (Pi.cons h.src t.src) rb := by
  rcases knitFold_cases h.sock t.sock with e' | e' | ⟨l, r, d1, d2, e1, e2, _, e'⟩
  · rw [e'] at e; cases e
  · rw [e'] at e; simp only [Sock.dunno, Sock.mk.injEq] at e; exact absurd e.1.symm hcb
  · rw [e'] at e; simp only [Sock.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact map_cell_step l r rb _ _ hp (ih1 e1) (ih2 e2)

/-- The step of the map at the cons of a join, sure of the cell or not. -/
theorem map_joinKnit_step (sure : Bool) {h t : Anno} {cb : Cape} {db rb : Noun} (hp : PiNorm rb)
    (e : joinKnit sure h.sock t.sock = Sock.mk cb db) (hcb : cb ≠ Cape.no)
    (ih1 : h.sock = So.hed (Sock.mk cb db) →
      h.src = Pi.hed rb ∨ MapLt (darkOf (So.hed (Sock.mk cb db))) h.src (Pi.hed rb))
    (ih2 : t.sock = So.tel (Sock.mk cb db) →
      t.src = Pi.tel rb ∨ MapLt (darkOf (So.tel (Sock.mk cb db))) t.src (Pi.tel rb)) :
    Pi.cons h.src t.src = rb ∨ MapLt cb (Pi.cons h.src t.src) rb := by
  unfold joinKnit at e; split at e
  · exact map_knit_step hp e ih1 ih2
  · exact map_knitFold_step hp e hcb ih1 ih2

theorem map_dunno_step {cb : Cape} {db rb : Noun} (e : Sock.dunno = Sock.mk cb db) :
    A 0 = rb ∨ MapLt cb (A 0) rb := by
  simp only [Sock.dunno, Sock.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  by_cases h0 : rb = A 0
  · exact Or.inl h0.symm
  · right; left; simp [mapL, h0]

/-- The step of the map where a side of a join knows only cells: a join that
is sure of the cell has no provenance on either side, so the map stays `~`;
a join that is not sure gives the unknown sock. -/
theorem map_joinDark_step {ra rb : Noun} {cb : Cape} {db : Noun}
    (e : (joinDark (sureB ra rb)).sock = Sock.mk cb db) :
    (joinDark (sureB ra rb)).src = rb ∨ MapLt cb (joinDark (sureB ra rb)).src rb := by
  by_cases hs : sureB ra rb = true
  · left
    have h0 : rb = A 0 := by
      simp only [sureB, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2
    unfold joinDark; rw [ite_eq_left hs]; exact h0.symm
  · unfold joinDark at e ⊢
    rw [ite_eq_right hs] at e ⊢
    exact map_dunno_step e

theorem doubleInt_map : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    b.sock ≠ Sock.void → PiNorm b.src → (doubleInt a b).sock = b.sock →
    (doubleInt a b).src = b.src ∨ MapLt (darkOf b.sock) (doubleInt a b).src b.src := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk hb hp he
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact Or.inl rfl
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  simp only at hb hp he hk ⊢
  cases sb with
  | void => exact absurd rfl hb
  | mk cb db =>
  cases sa with
  | void => rw [doubleInt_void_left rfl hab]; exact Or.inl rfl
  | mk ca da =>
    revert he
    apply doubleInt_cases (fun r => r.sock = Sock.mk cb db → r.src = rb ∨ MapLt cb r.src rb) hab
    · exact map_dunno_step
    · intro hs _
      left
      simp only [sureB, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.2.symm
    · intro hno e
      simp only [not_or] at hno
      have h1 := msr_hed_lt hno.1 da; have h2 := msr_hed_lt hno.2 db
      have h3 := msr_tel_lt hno.1 da; have h4 := msr_tel_lt hno.2 db
      exact map_joinKnit_step _ hp e hno.2
        (fun e1 => ih ⟨So.hed (Sock.mk ca da), Pi.hed ra⟩ ⟨So.hed (Sock.mk cb db), Pi.hed rb⟩
          (by simp only; omega) (hed_ne_void (s := Sock.mk cb db) (by intro h; cases h)) (piNorm_hed hp) e1)
        (fun e2 => ih ⟨So.tel (Sock.mk ca da), Pi.tel ra⟩ ⟨So.tel (Sock.mk cb db), Pi.tel rb⟩
          (by simp only; omega) (tel_ne_void (s := Sock.mk cb db) (by intro h; cases h)) (piNorm_tel hp) e2)

theorem msgAnno_map : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    b.sock ≠ Sock.void → PiNorm b.src → (msgAnno a b).sock = b.sock →
    (msgAnno a b).src = b.src ∨ MapLt (darkOf b.sock) (msgAnno a b).src b.src := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk hb hp he
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  simp only at hb hp hk
  revert he
  unfold msgAnno
  split
  · rename_i heq
    simp only [Anno.mk.injEq] at heq
    intro _; exact Or.inl heq.2
  · split
    · intro _; exact Or.inl rfl
    · exfalso
      rename_i hh _
      simp only [Anno.mk.injEq] at hh
      exact hb hh.1
    · rename_i ah aT da ra' bh bT db rb' heq1 heq2
      simp only [Anno.mk.injEq] at heq1 heq2
      obtain ⟨rfl, rfl⟩ := heq1
      obtain ⟨rfl, rfl⟩ := heq2
      have h1 := msr_hed_lt (c := Cape.cell ah aT) (by simp) da
      have h2 := msr_hed_lt (c := Cape.cell bh bT) (by simp) db
      have h3 := msr_tel_lt (c := Cape.cell ah aT) (by simp) da
      have h4 := msr_tel_lt (c := Cape.cell bh bT) (by simp) db
      split
      · exact fun e => map_joinDark_step e
      · intro e
        exact map_joinKnit_step _ hp e (by intro h; cases h)
          (fun e1 => ih ⟨So.hed (Sock.mk (Cape.cell ah aT) da), Pi.hed ra⟩
            ⟨So.hed (Sock.mk (Cape.cell bh bT) db), Pi.hed rb⟩ (by simp only; omega)
            (hed_ne_void (s := Sock.mk (Cape.cell bh bT) db) (by intro h; cases h)) (piNorm_hed hp) e1)
          (fun e2 => ih ⟨So.tel (Sock.mk (Cape.cell ah aT) da), Pi.tel ra⟩
            ⟨So.tel (Sock.mk (Cape.cell bh bT) db), Pi.tel rb⟩ (by simp only; omega)
            (tel_ne_void (s := Sock.mk (Cape.cell bh bT) db) (by intro h; cases h)) (piNorm_tel hp) e2)
    · intro e
      cases sb with
      | void => exact absurd rfl hb
      | mk cb db => exact map_dunno_step e

/-- **Open point (a), for any product**: when the product an entry keeps does
not change, its map stays or moves down in `MapLt` over the product's cape. -/
theorem runDatum_map_step {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    {rd : Datum × Bool × Bool} (hr : runDatum moved bus out gen' old = some rd)
    (hv : old.prod ≠ Sock.void) (hp : PiNorm old.map) (he : rd.1.prod = old.prod) :
    rd.1.map = old.map ∨ MapLt (darkOf old.prod) rd.1.map old.map := by
  have e := (runDatum_parts hr).2.2.1
  have e1 : rd.1.prod = (mergeProd moved out.prod ⟨old.prod, old.map⟩).sock := congrArg Anno.sock e
  have e2 : rd.1.map = (mergeProd moved out.prod ⟨old.prod, old.map⟩).src := congrArg Anno.src e
  rw [e1] at he; rw [e2]
  unfold mergeProd at he ⊢
  split
  · rename_i hm; rw [ite_eq_left hm] at he
    exact msgAnno_map _ out.prod ⟨old.prod, old.map⟩ (Nat.lt_succ_self _) hv hp he
  · rename_i hm; rw [ite_eq_right hm] at he
    exact doubleInt_map _ out.prod ⟨old.prod, old.map⟩ (Nat.lt_succ_self _) hv hp he

/-! ## `indi` and `seek`, and the step of an entry -/

/-- `+msg-ca` only rises in `CapeLe` over its second argument. -/
theorem capeLe_msgCa : ∀ a b : Cape, CapeLe b (msgCa a b)
  | a, b => by
    unfold msgCa
    split
    · rename_i h; subst h; exact capeLe_refl _
    · split
      · rename_i ah aT bh bT _
        exact CapeLe.cell (capeLe_msgCa ah bh) (capeLe_msgCa aT bT)
      · exact CapeLe.yes _

/-- When `less-code`, the product and the map stay, `indi` stays or is merged
by `+msg-ca` with the old one (then `+lack:ca` of `dark`), and when `indi`
stays too, `seek` stays or rises by `+msg-ca` over the old one.  The two
tricks of `+run` compare the products through `+fold-dark`; a product that
stays as it is stays through `+fold-dark` too. -/
theorem runDatum_indi_seek {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    {rd : Datum × Bool × Bool} (hr : runDatum moved bus out gen' old = some rd)
    (hl : rd.1.less = old.less) (hp : rd.1.prod = old.prod) (hm : rd.1.map = old.map) :
    (rd.1.indi = old.indi ∨
      rd.1.indi = Ca.lack (msgCa (Ca.lack gen'.indi (darkOf bus)) old.indi) (darkOf bus)) ∧
    (rd.1.indi = old.indi →
      rd.1.seek = old.seek ∨ (rd.1.seek = msgCa gen'.seek old.seek ∧ CapeLe old.seek rd.1.seek)) := by
  unfold runDatum at hr
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨pmF, hpm, oldF, hold, rfl⟩ := hr
  simp only at hl hp hm ⊢
  have ef : pmF = oldF := by
    rw [hp, hold] at hpm; exact (Option.some.inj hpm).symm
  subst ef
  rw [hl, hm]
  refine ⟨?_, ?_⟩
  · by_cases hi : Ca.lack gen'.indi (darkOf bus) = old.indi
    · left; simp [hi]
    · right; simp [hi]
  · intro hi
    rw [hi]
    by_cases hs : gen'.seek = old.seek
    · left; simp [hs]
    · right; simp; rw [ite_eq_right hs]; exact ⟨fun h => absurd h hs, capeLe_msgCa _ _⟩

end SkaModel
end Formalization
