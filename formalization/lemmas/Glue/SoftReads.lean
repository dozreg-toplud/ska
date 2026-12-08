import lemmas.Glue.SoftRebuild
import lemmas.Ska.SockFacts
import lemmas.Ska.ShapeCol
import lemmas.Ska.ShapeColKept
import lemmas.Ska.SccLoopRanked

/-! # F2 at every pessimized bell with a fall: the reads analysis, or a sock that forces the plain need (track SR2)

F2 `RebuildMink lib b np0 np` (`Glue/SoftContractFall.lean`) asks something only at the subjects of the
bell's sock that the pessimized need `np` splits and the plain need `np0` does not: the subjects that
fail a try of `+coerce-soft`.  Two decidable tests give it:

* `Reads.readsSelf d np b` (track SR1, `Glue/SoftRebuild.lean`): the reads analysis says that `+mink`
  on the bell's formula reads nothing where `np` reads nothing;
* **`forcedS np0 np b.less`** (here): every noun of the sock that `np` splits also splits at `np0` (at
  each pair or `%both` of `np0`, `np` asks a cell there or the sock knows one), so no subject fails a
  try and F2 holds vacuously (`rebuildMink_of_forced`).  This is S5's static test `[%xforced ..]`
  (`softrun.py --falls`) as a Lean Bool.

**`f2Test d np0 np b`** is their disjunction; **`rebuildMink_of_f2Test`** gives F2 from it.

The link to the compiler's need (second half): `NeedCover lib k np0 f` (kind C, OPEN), the plain need
covers what `+mink` reads on EVERY subject of the sock; the pessimized need is the kept join of the plain
one (`finish`, line 3609) and reads at least what it reads (**`coverLe_kept`**, proved), so F2 at the
pessimized need follows from `NeedCover` at the plain need (**`rebuildMink_of_kept`**).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

/-- The need asks a cell here (a pair or a `%both`). -/
def cellN : NeedOrd → Bool
  | NeedOrd.pair _ _ => true
  | NeedOrd.both _ _ => true
  | _ => false

/-- Every noun of the sock is a cell (the cape knows something and the data is a cell). -/
def sockCell : Sock → Bool
  | Sock.mk c (Noun.cell _ _) => !c.isNo
  | _ => false

/-- **Every noun of the sock `k` that `np` splits splits at `np0`** (a sufficient test, S5's
`[%xforced ..]`): at each pair or `%both` of `np0`, `np` asks a cell there or the sock knows one, and
so on in the halves. -/
def forcedS : NeedOrd → NeedOrd → Sock → Bool
  | NeedOrd.pair p0 q0, np, k =>
    (cellN np || sockCell k) && forcedS p0 (Comp.ordHed np) (So.hed k) && forcedS q0 (Comp.ordTel np) (So.tel k)
  | NeedOrd.both p0 q0, np, k =>
    (cellN np || sockCell k) && forcedS p0 (Comp.ordHed np) (So.hed k) && forcedS q0 (Comp.ordTel np) (So.tel k)
  | _, _, _ => true

/-- A subject that a need asking a cell splits is a cell. -/
theorem cell_of_cellN {np : NeedOrd} {x : Noun} (hc : cellN np = true) (hs : (split np x).isSome) :
    ∃ xh xt, x = C xh xt := by
  cases x with
  | cell h t => exact ⟨h, t, rfl⟩
  | atom _ => cases np <;> simp_all [cellN, split]

/-- A noun of a sock that forces a cell is a cell. -/
theorem cell_of_sockCell {k : Sock} {x : Noun} (hc : sockCell k = true) (hx : Fits k x) :
    ∃ xh xt, x = C xh xt := by
  match k, hc with
  | Sock.mk c (Noun.cell dh dt), hc =>
    simp only [sockCell, Bool.not_eq_true'] at hc
    obtain ⟨nh, nt, rfl, -, -⟩ := FitsCape_split hc hx
    exact ⟨nh, nt, rfl⟩

/-- The head of a split subject splits at the head of the need. -/
theorem split_ordHed {np : NeedOrd} {xh xt : Noun} (hs : (split np (C xh xt)).isSome) :
    (split (Comp.ordHed np) xh).isSome := by
  cases np with
  | pair p q | both p q =>
    simp only [split, Comp.ordHed] at hs ⊢
    cases e : split p xh <;> simp_all
  | none | this => simp [Comp.ordHed, split]

/-- The tail of a split subject splits at the tail of the need. -/
theorem split_ordTel {np : NeedOrd} {xh xt : Noun} (hs : (split np (C xh xt)).isSome) :
    (split (Comp.ordTel np) xt).isSome := by
  cases np with
  | pair p q | both p q =>
    simp only [split, Comp.ordTel] at hs ⊢
    cases e : split p xh <;> cases e' : split q xt <;> simp_all
  | none | this => simp [Comp.ordTel, split]

/-- **The forced test is sound**: a subject of the sock that `np` splits splits at `np0`. -/
theorem split_of_forced : ∀ (np0 np : NeedOrd) (k : Sock) (x : Noun), forcedS np0 np k = true →
    Fits k x → (split np x).isSome → (split np0 x).isSome
  | NeedOrd.none, _, _, _, _, _, _ => rfl
  | NeedOrd.this, _, _, _, _, _, _ => rfl
  | NeedOrd.pair p0 q0, np, k, x, hf, hx, hs => by
    simp only [forcedS, Bool.and_eq_true, Bool.or_eq_true] at hf
    obtain ⟨⟨hc, h1⟩, h2⟩ := hf
    obtain ⟨xh, xt, rfl⟩ : ∃ xh xt, x = C xh xt := by
      rcases hc with hc | hc
      · exact cell_of_cellN hc hs
      · exact cell_of_sockCell hc hx
    have hh := split_of_forced p0 _ _ xh h1 (hed_fits hx) (split_ordHed hs)
    have ht := split_of_forced q0 _ _ xt h2 (tel_fits hx) (split_ordTel hs)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
    simp [split, ha, hb]
  | NeedOrd.both p0 q0, np, k, x, hf, hx, hs => by
    simp only [forcedS, Bool.and_eq_true, Bool.or_eq_true] at hf
    obtain ⟨⟨hc, h1⟩, h2⟩ := hf
    obtain ⟨xh, xt, rfl⟩ : ∃ xh xt, x = C xh xt := by
      rcases hc with hc | hc
      · exact cell_of_cellN hc hs
      · exact cell_of_sockCell hc hx
    have hh := split_of_forced p0 _ _ xh h1 (hed_fits hx) (split_ordHed hs)
    have ht := split_of_forced q0 _ _ xt h2 (tel_fits hx) (split_ordTel hs)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
    simp [split, ha, hb]

/-- **F2 at a forced bell**: no subject of the sock that `np` splits fails `np0`, so F2 asks nothing. -/
theorem rebuildMink_of_forced {lib : Lib} {b : Bell} {np0 np : NeedOrd}
    (h : forcedS np0 np b.less = true) : RebuildMink lib b np0 np := by
  intro x hx h0 hs
  have := split_of_forced np0 np b.less x h hx hs
  rw [h0] at this
  exact absurd this (by simp)

/-- **F2's test at a bell**: the sock forces the plain need (cheap, tried first), or the reads analysis
at depth `d`. -/
def f2Test (d : Nat) (np0 np : NeedOrd) (b : Bell) : Bool :=
  forcedS np0 np b.less || Reads.readsSelf d np b

/-- **F2 from its test** (kind M: a decidable test at each depth; EXECUTED at every pessimized bell with
a fall of `pess0`, `pess` and the registered corpus, `Glue/SoftReadsCheck.lean`, `tools/sweeps/`). -/
theorem rebuildMink_of_f2Test {lib : Lib} {b : Bell} {np0 np : NeedOrd} {d : Nat}
    (h : f2Test d np0 np b = true) : RebuildMink lib b np0 np := by
  simp only [f2Test, Bool.or_eq_true] at h
  rcases h with h | h
  · exact rebuildMink_of_forced h
  · exact rebuildMink_of_readsSelf h

/-! ## The link to the compiler's need: the plain need covers what `+mink` reads, on every subject

F2 is need-sufficiency of the PESSIMIZED need at the subjects that fail a try.  What the compiler's
lazy need analysis (`+run`, collapsed to `need-new`, the plain need `np0`) would give is the plain
need's version on EVERY subject of the sock, `NeedCover` (two subjects that differ only where the need
reads nothing; at a pair either the same noun or two cells, so a subject the need does not split is
compared whole there).  The pessimized need only widens the plain one where it reads (`coverLe`,
decidable: wherever `np` reads nothing, `np0` reads nothing), and then F2 follows
(`rebuildMink_of_cover`). -/

/-- **Two subjects differ only where the need reads nothing**: the same noun at a `%this` / `%both`;
at a pair the same noun, or two cells that differ only so in their halves. -/
def Diff : NeedOrd → Noun → Noun → Prop
  | NeedOrd.none, _, _ => True
  | NeedOrd.this, x, y => x = y
  | NeedOrd.both _ _, x, y => x = y
  | NeedOrd.pair p q, x, y =>
    x = y ∨ ∃ x1 x2 y1 y2, x = C x1 x2 ∧ y = C y1 y2 ∧ Diff p x1 y1 ∧ Diff q x2 y2

/-- **THE NEED COVERS WHAT `+mink` READS, ON EVERY SUBJECT OF THE SOCK** (kind C, the soundness of the
compiler's lazy need: NOT proved, NOT executable): `+mink` on `f` gives one result, fuel for fuel, on
two subjects of `k` that differ only where `np` reads nothing.  FALSE in general (track SR3,
`Glue/NeedCover.lean`, `not_needCover_drop`): where `+run-shape` drops a pure call whose product is not
used, `+mink` still runs it, and its depth depends on what the need does not read. -/
def NeedCover (lib : Lib) (k : Sock) (np : NeedOrd) (f : Noun) : Prop :=
  ∀ x y, Fits k x → Fits k y → Diff np x y → ∀ gul n tm, minkF lib gul n tm x f = minkF lib gul n tm y f

/-- **`np0` reads nothing where `np` reads nothing** (a sufficient test: the pessimized need `np` is
the plain need `np0` with some parts taken whole). -/
def coverLe : NeedOrd → NeedOrd → Bool
  | _, NeedOrd.none => true
  | NeedOrd.this, _ => true
  | NeedOrd.both _ _, _ => true
  | NeedOrd.pair p q, NeedOrd.pair p0 q0 => coverLe p p0 && coverLe q q0
  | _, _ => false

theorem diff_refl : ∀ (np : NeedOrd) (x : Noun), Diff np x x
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => rfl
  | NeedOrd.both _ _, _ => rfl
  | NeedOrd.pair _ _, _ => Or.inl rfl

/-- **The rebuilt subject differs from the subject only where the plain need reads nothing.** -/
theorem diff_rebuild : ∀ (np np0 : NeedOrd) (k : Sock) (x : Noun), coverLe np np0 = true → Fits k x →
    (split np x).isSome → Diff np0 (rebuild np k x) x
  | _, NeedOrd.none, _, _, _, _, _ => trivial
  | NeedOrd.this, np0, _, x, _, _, _ => diff_refl np0 x
  | NeedOrd.both _ _, np0, _, x, _, _, _ => diff_refl np0 x
  | NeedOrd.pair p q, NeedOrd.pair p0 q0, k, x, hc, hx, hs => by
    simp only [coverLe, Bool.and_eq_true] at hc
    obtain ⟨xh, xt, rfl⟩ := cell_of_cellN (np := NeedOrd.pair p q) rfl hs
    have hh := split_ordHed hs
    have ht := split_ordTel hs
    simp only [Comp.ordHed, Comp.ordTel] at hh ht
    exact Or.inr ⟨_, _, xh, xt, rfl, rfl, diff_rebuild p p0 _ xh hc.1 (hed_fits hx) hh,
      diff_rebuild q q0 _ xt hc.2 (tel_fits hx) ht⟩
  | NeedOrd.none, NeedOrd.this, _, _, hc, _, _ => by simp [coverLe] at hc
  | NeedOrd.none, NeedOrd.both _ _, _, _, hc, _, _ => by simp [coverLe] at hc
  | NeedOrd.none, NeedOrd.pair _ _, _, _, hc, _, _ => by simp [coverLe] at hc
  | NeedOrd.pair _ _, NeedOrd.this, _, _, hc, _, _ => by simp [coverLe] at hc
  | NeedOrd.pair _ _, NeedOrd.both _ _, _, _, hc, _, _ => by simp [coverLe] at hc

/-- **F2 FROM THE PLAIN NEED'S COVER** (the first step of the link): the pessimized need widens the
plain one only where it reads (`coverLe`, decidable), and the plain need covers what `+mink` reads on
every subject of the sock (`NeedCover`, kind C). -/
theorem rebuildMink_of_cover {lib : Lib} {b : Bell} {np0 np : NeedOrd} (hc : coverLe np np0 = true)
    (hC : NeedCover lib b.less np0 b.fol) : RebuildMink lib b np0 np := fun x hx _ hs gul n tm =>
  hC _ _ (fits_rebuild np b.less x hx hs) hx (diff_rebuild np np0 b.less x hc hx hs) gul n tm

/-! ### The pessimized need is the kept join of the plain one: `coverLe` is a theorem

`finish` gets `need-pessimized = (msg-need-ord-kept need-new need.u.s-previous cape.less.b)` (line
3609), `need-new` is `+bake-need-ord` of the collapsed lazy need, canonical (`canon_bakeNeedOrd`).  The
kept join reads at least what the new shape reads (`coverLe_kept`), so F2 at the pessimized need follows
from `NeedCover` at the plain need (`rebuildMink_of_kept`). -/

theorem coverLe_refl : ∀ (a : NeedOrd), coverLe a a = true
  | NeedOrd.none => rfl
  | NeedOrd.this => rfl
  | NeedOrd.both _ _ => by cases ‹NeedOrd› <;> rfl
  | NeedOrd.pair p q => by simp [coverLe, coverLe_refl p, coverLe_refl q]

theorem coverLe_none_r (a : NeedOrd) : coverLe a NeedOrd.none = true := by
  cases a <;> rfl

theorem eq_none_of_coverLe {a : NeedOrd} (h : coverLe NeedOrd.none a = true) : a = NeedOrd.none := by
  cases a <;> simp_all [coverLe]

/-- A whole need (`%this`, `%both`) reads everything. -/
theorem coverLe_whole {x : NeedOrd} (hx : Comp.ordWhole x = true) (a : NeedOrd) : coverLe x a = true := by
  cases x <;> simp [Comp.ordWhole] at hx <;> cases a <;> rfl

/-- The climb order is finer than `coverLe`. -/
theorem coverLe_of_ordLe : ∀ (a b : NeedOrd), Comp.OrdLe a b → coverLe b a = true
  | NeedOrd.none, b, _ => coverLe_none_r b
  | NeedOrd.this, NeedOrd.this, _ => rfl
  | NeedOrd.pair _ _, NeedOrd.this, _ => rfl
  | NeedOrd.both _ _, NeedOrd.this, _ => rfl
  | NeedOrd.pair p q, NeedOrd.pair p' q', h => by
    simp [coverLe, coverLe_of_ordLe p p' h.1, coverLe_of_ordLe q q' h.2]
  | NeedOrd.pair _ _, NeedOrd.both _ _, _ => rfl
  | NeedOrd.both _ _, NeedOrd.both _ _, _ => rfl
  | NeedOrd.this, NeedOrd.none, h => h.elim
  | NeedOrd.this, NeedOrd.pair _ _, h => h.elim
  | NeedOrd.this, NeedOrd.both _ _, h => h.elim
  | NeedOrd.pair _ _, NeedOrd.none, h => h.elim
  | NeedOrd.both _ _, NeedOrd.none, h => h.elim
  | NeedOrd.both _ _, NeedOrd.pair _ _, h => h.elim

theorem msgCap_whole {r : NeedOrd} (h : Comp.ordWhole r = true) : Comp.ordWhole (Comp.msgCap r) = true := by
  rcases Comp.msgCap_or r with e | e <;> rw [e]
  · rfl
  · exact h

/-- `+msg-need-ord` against a `%this`, or of a `%both`, is whole. -/
theorem msgOne_whole (s d : NeedOrd) (c : Cape) (h : s = NeedOrd.this ∨ (∃ x y, d = NeedOrd.both x y)) :
    Comp.ordWhole (Comp.msgOne s d c) = true := by
  cases c with
  | yes => rfl
  | no => rfl
  | cell a b =>
    simp only [Comp.msgOne]
    apply msgCap_whole
    rcases h with rfl | ⟨x, y, rfl⟩ <;> simp [Comp.ordWhole]

/-- **The kept join reads at least what the new shape reads** (a canonical new shape). -/
theorem coverLe_kept : ∀ (new old : NeedOrd) (less : Cape), Comp.Canon new →
    coverLe (Comp.msgOrdKept new old less) new = true := by
  intro new
  induction new with
  | none => intro old less _; exact coverLe_none_r _
  | this =>
    intro old less _
    unfold Comp.msgOrdKept
    split
    · rfl
    · rename_i hne
      cases old with
      | none => rfl
      | this => rfl
      | pair p q =>
        dsimp only; rw [Comp.msgOrd_this_l _ _ (by simp) (by simp)]
        exact coverLe_whole (msgOne_whole _ _ _ (Or.inl rfl)) _
      | both h t =>
        dsimp only; rw [Comp.msgOrd_this_l _ _ (by simp) (by simp)]
        exact coverLe_whole (msgOne_whole _ _ _ (Or.inl rfl)) _
  | pair p q ihp ihq =>
    intro old less hn
    unfold Comp.msgOrdKept
    split
    · exact coverLe_refl _
    · rename_i hne
      cases old with
      | none =>
        dsimp only; rw [Comp.msgOrd_none_r _ _ (by simp) (by simp)]
        exact coverLe_of_ordLe _ _ (Comp.msgOne_le _ _ _ (Or.inr rfl) hn ⟨by simp, by simp⟩)
      | this => rfl
      | pair p' q' =>
        simp only
        have h1 := ihp p' (Comp.capeHed less) hn.2.1
        have h2 := ihq q' (Comp.capeTel less) hn.2.2
        have hne' : ¬ (Comp.msgOrdKept p p' (Comp.capeHed less) = NeedOrd.none ∧
            Comp.msgOrdKept q q' (Comp.capeTel less) = NeedOrd.none) := by
          rintro ⟨e1, e2⟩
          rw [e1] at h1; rw [e2] at h2
          exact hn.1 ⟨eq_none_of_coverLe h1, eq_none_of_coverLe h2⟩
        rw [Comp.consOrd_pair hne']
        simp [coverLe, h1, h2]
      | both h t => rfl
  | both h t _ _ =>
    intro old less _
    unfold Comp.msgOrdKept
    split
    · exact coverLe_refl _
    · rename_i hne
      cases old with
      | none =>
        dsimp only; rw [Comp.msgOrd_none_r _ _ (by simp) (by simp)]
        exact coverLe_whole (msgOne_whole _ _ _ (Or.inr ⟨h, t, rfl⟩)) _
      | this => rfl
      | pair p q => rfl
      | both h' t' => rfl

/-- **F2 FROM THE COMPILER'S PLAIN NEED** (the first step of the link, proved): at the pessimized need
as `finish` computes it, the kept join of the plain need `need-new = Comp.bakeNeedOrd n b.less` with the
previous entry, F2 follows from `NeedCover` of the plain need (kind C). -/
theorem rebuildMink_of_kept {lib : Lib} {b : Bell} {n old : NeedOrd} {less : Cape}
    (hC : NeedCover lib b.less (Comp.bakeNeedOrd n b.less) b.fol) :
    RebuildMink lib b (Comp.bakeNeedOrd n b.less) (Comp.msgOrdKept (Comp.bakeNeedOrd n b.less) old less) :=
  rebuildMink_of_cover (coverLe_kept _ _ _ (SccLoop.canon_bakeNeedOrd n b.less)) hC

#check @coverLe_kept
#check @rebuildMink_of_kept
#print axioms rebuildMink_of_kept
#check @Diff
#check @NeedCover
#check @coverLe
#check @diff_rebuild
#check @rebuildMink_of_cover
#print axioms rebuildMink_of_cover
#check @cellN
#check @sockCell
#check @forcedS
#check @split_of_forced
#check @rebuildMink_of_forced
#check @f2Test
#check @rebuildMink_of_f2Test
#print axioms rebuildMink_of_forced
#print axioms rebuildMink_of_f2Test

end Glue
end SkaModel
end Formalization
