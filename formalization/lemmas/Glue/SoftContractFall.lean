import lemmas.Glue.SoftContractFw
import lemmas.Ska.BakeImp
import lemmas.Ska.KnowMeets

/-! # The raw leaf of `softPess` at the live falls (track S7, README Gaps 38)

`LinkedLeft.softPess` / `.softHinted` ask `BellContractAt` of the optimized soft straight; S2's
`softPess_of_leaves` reduces it to the RAW leaf `SoftK true` (= `BellContractAt libP N b false s`) of
the straight `s` that `+coerce-soft` ends (a pessimized need `np`, the plain need `np0`).  A subject `x`
of the bell that `s` splits either passes every try of `+coerce-soft` (the plain need splits it: the
run is the plain one, S4 7.2) or fails one (THE FALL).  At the fall:

* `rebuild np k x`: the subject `+soft-cons` (line 5665, `tom = ~`) builds from the entry registers:
  `x` where `np` reads it, the sock's data where it reads nothing.  **`fits_rebuild`**: it fits the
  bell's sock (a theorem).
* **F1 `FallRun`** (kind C, OPEN, EXECUTED on the two live falls of real code, `u4-8` and `u5-41`,
  `Glue/SoftContractFallCheck.lean`): the run of `s` at a failing subject is, under every oracle, the
  oracle's answer to the bell by subject on `rebuild s.need b.less x`.  The model of the run it stands
  for: `monoTry_go` over `req` reaches the fail block at the first failing try; the block's poles are
  `softConsM [] nd 1 b.less` and its end `jumpOpR b rin (some rub) []` (a `%jsp` / `%jsf`).
* **F2 `RebuildMink`** (kind M, OPEN, EXECUTED there at every fuel up to the end of `+mink`):
  need-sufficiency at the rebuild: `+mink` computes on `rebuild np b.less x` what it computes on `x`,
  fuel for fuel.
* **`fallLeaf_of`**: from F1, F2 and the bell known by subject (`N b true`), the two halves of the
  contract at a failing subject, the forward one at slack `1` (S5's `contractFwdAt_of_selfCall` /
  `contractBwd_of_selfCall`).
* **`bellContractAt_of_fall`**: the raw leaf `BellContractAt` from F1, F2, `N b true` and the
  contract at the passing subjects (S4 7.2's forward half; open). -/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

/-- **The subject `+soft-cons` rebuilds** at the fall of `+coerce-soft` (line 5665 with `tom = ~`,
from the axis `1` and the bell's sock `k`): where the need reads (`%this`, `%both`) the subject's own
noun (the entry register holds it), where it reads nothing (`%none`) the sock's data (`[%imm d r]`), a
cell at a pair. -/
def rebuild : NeedOrd → Sock → Noun → Noun
  | NeedOrd.none, Sock.mk _ d, _ => d
  | NeedOrd.none, Sock.void, x => x
  | NeedOrd.this, _, x => x
  | NeedOrd.both _ _, _, x => x
  | NeedOrd.pair p q, k, Noun.cell h t => C (rebuild p (So.hed k) h) (rebuild q (So.tel k) t)
  | NeedOrd.pair _ _, _, x => x

/-- A cape's data fits the cape when some noun does. -/
theorem fitsCape_self : ∀ {c : Cape} {d n : Noun}, FitsCape c d n → FitsCape c d d
  | Cape.yes, _, _, _ => rfl
  | Cape.no, _, _, _ => trivial
  | Cape.cell _ _, _, _, Or.inl h => Or.inl h
  | Cape.cell _ _, _, _, Or.inr ⟨dh, dt, _, _, hd, _, hh, ht⟩ =>
      Or.inr ⟨dh, dt, dh, dt, hd, hd, fitsCape_self hh, fitsCape_self ht⟩

/-- **The rebuilt subject fits the sock** that the subject fits, wherever the need splits it. -/
theorem fits_rebuild : ∀ (np : NeedOrd) (k : Sock) (x : Noun), Fits k x → (split np x).isSome →
    Fits k (rebuild np k x)
  | NeedOrd.none, Sock.mk _ _, _, hx, _ => fitsCape_self hx
  | NeedOrd.none, Sock.void, _, hx, _ => hx
  | NeedOrd.this, _, _, hx, _ => hx
  | NeedOrd.both _ _, _, Noun.cell _ _, hx, _ => hx
  | NeedOrd.both _ _, _, Noun.atom _, _, hs => by simp [split] at hs
  | NeedOrd.pair p q, k, Noun.cell h t, hx, hs => by
      have hp : (split p h).isSome := by
        cases e : split p h <;> simp_all [split]
      have hq : (split q t).isSome := by
        cases e : split q t <;> simp_all [split]
      have ⟨h1, h2⟩ := Bake.parts_fit hx
      exact Bake.fits_join_of_cell hx (fits_rebuild p _ h h1 hp) (fits_rebuild q _ t h2 hq)
  | NeedOrd.pair _ _, _, Noun.atom _, _, hs => by simp [split] at hs

section
variable {Map : Type → Type} [HoonMap Map]

/-- **F1, THE FALL'S RUN** (kind C: a model of the run of the `+coerce-soft` entry; OPEN; EXECUTED on
`u4-8` and `u5-41`, `Glue/SoftContractFallCheck.lean`): at every subject `x` of the bell that the
straight `c` splits and the plain need `np0` does not (it fails a try), the run of `c` is, under every
oracle, the oracle's answer to `b` by subject on `rebuild c.need b.less x`. -/
def FallRun (lib : Lib) (b : Bell) (np0 : NeedOrd) (c : Straight Map) : Prop :=
  ∀ x, Fits b.less x → split np0 x = none → ∀ args, split c.need x = some args →
    ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = O.call st b true [rebuild c.need b.less x] t gul

/-- **THE PASSING SUBJECTS' RUN** (aim 3's map, kind C: a model of the run of the `+coerce-soft` entry;
OPEN; EXECUTED, track S11, `softrun.py --pass`: 0 differences): at every subject of the bell that the plain straight `c0` (the finish at `~`) and
the pessimized straight `c` both split, the run of `c` is the run of `c0`, under every oracle (every try
fits, `tries_go`; the run goes on at the plain code's entry with the plain need's registers). -/
def PassRun (lib : Lib) (b : Bell) (c0 c : Straight Map) : Prop :=
  ∀ x, Fits b.less x → ∀ a0, split c0.need x = some a0 → ∀ args, split c.need x = some args →
    ∀ (σ : Type) (O : Oracle σ) (st : σ) (t : Trace) (gul : Noun),
      execEntry lib O st c args t gul = execEntry lib O st c0 a0 t gul

end

/-- **F2, NEED-SUFFICIENCY AT THE REBUILD** (kind M; OPEN; EXECUTED on `u4-8` and `u5-41` at every fuel
up to the end of `+mink`, `Glue/SoftContractFallCheck.lean`): at every subject `x` of the bell that the
need `np` splits and the plain need `np0` does not, `+mink` computes on `rebuild np b.less x` what it
computes on `x`, fuel for fuel. -/
def RebuildMink (lib : Lib) (b : Bell) (np0 np : NeedOrd) : Prop :=
  ∀ x, Fits b.less x → split np0 x = none → (split np x).isSome → ∀ gul n tm,
    minkF lib gul n tm (rebuild np b.less x) b.fol = minkF lib gul n tm x b.fol

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The contract at a fall** (both halves, the forward one at slack `1`): from F1, F2 and the bell
known by subject. -/
theorem fallLeaf_of {lib : Lib} {N : Needs} {b : Bell} {np0 : NeedOrd} {c : Straight Map} {nd : NeedOrd}
    (F1 : FallRun lib b np0 c) (F2 : RebuildMink lib b np0 c.need) (hN : N b true = some nd)
    {x : Noun} (hx : Fits b.less x) (h0 : split np0 x = none) {args : List Noun}
    (ha : split c.need x = some args) :
    ContractFwdAt lib N 1 x b.fol args c ∧ ContractBwd lib N x b.fol args c := by
  have hs : (split c.need x).isSome := by rw [ha]; rfl
  have hrun := F1 x hx h0 args ha
  have hfit := fits_rebuild c.need b.less x hx hs
  have heq := F2 x hx h0 hs
  exact ⟨contractFwdAt_of_selfCall hrun hfit hN (fun gul n tm r h => by rw [heq]; exact h),
    contractBwd_of_selfCall hrun hfit hN (fun gul tm r ⟨n, h⟩ => ⟨n, by rw [← heq]; exact h⟩)⟩

/-- **THE RAW LEAF OF `softPess` FROM THE FALL** (`BellContractAt` of n-ary code): from F1, F2, the
bell known by subject, and the contract at the subjects that pass every try (`hP`: S4 7.2's forward
half and the backward one; open).  At `libP` and the soft straight it is S2's leaf `SoftK true`. -/
theorem bellContractAt_of_fall {lib : Lib} {N : Needs} {b : Bell} {np0 : NeedOrd} {c : Straight Map}
    {nd : NeedOrd} (F1 : FallRun lib b np0 c) (F2 : RebuildMink lib b np0 c.need)
    (hN : N b true = some nd)
    (hP : ∀ x, Fits b.less x → (split np0 x).isSome → ∀ args, split c.need x = some args →
      ContractFwdAt lib N 1 x b.fol args c ∧ ContractBwd lib N x b.fol args c) :
    BellContractAt lib N b false c := by
  intro x hx args ha
  simp only [Bool.false_eq_true, if_false] at ha
  cases h0 : split np0 x with
  | none => exact fallLeaf_of F1 F2 hN hx h0 ha
  | some _ => exact hP x hx (by rw [h0]; rfl) args ha

end

#check @rebuild
#check @fitsCape_self
#check @fits_rebuild
#check @FallRun
#check @RebuildMink
#check @fallLeaf_of
#check @bellContractAt_of_fall
#print axioms fits_rebuild
#print axioms fallLeaf_of
#print axioms bellContractAt_of_fall

end Glue
end SkaModel
end Formalization
