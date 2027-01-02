import proofs.Sound.Analysis.FolLoopFacts
import proofs.Sound.Analysis.SafeFuel

/-!
# What the soundness of `fol-loop` asks of its table of callees, and shape lemmas

* `TabOK`: a table of callees is right about the calls it answers: the
  code requirement of an answer holds of the call's subjects, the callee's
  bell has code, and the product sock holds of the callee's products.
* `GoSafN`, `folStep_safN`: a property of the runs of `fol-loop` that one level
  (`folStep`) keeps.
* `meanArm_tag`, `meanArm_call`, `meanArm_pull`: what is known when the case of a
  `%mean` hint finds the bell of a trap: the tag is `%mean`, the trap is analysed as
  a call, and the battery of the trap is known.
* `shape_eq` and the other `shape_*` lemmas: a formula and its shape.
* `consProd_unsafe`, `callStep_bare`: the product of a cons with an unsafe tail, and
  the nomm of a call with `bare-call` set.

The soundness of `fol-loop` itself is `folR_rgood` in `FolRel.lean`, from the cases
in `FolLoopRel.lean`.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **What the proofs assume of the table of callees.**  For an answer `d` to
a call of the formula `f` on the subject sock `s`:

* `less`: every subject of `s` fits the code requirement `d.less`;
* `code`: the bell `[d.less f]` has a nomm in the code table;
* `prod`: every product of `f` on a subject of `s` fits `d.prod`. -/
structure TabOK (lib : Lib) (code : Bell → Option Nomm) (tab : Tab) : Prop where
  less : ∀ s f d, tab s f = some d → ∀ y, Fits s y → Fits d.less y
  code : ∀ s f d, tab s f = some d → ∃ nb, code ⟨d.less, f⟩ = some nb
  prod : ∀ s f d, tab s f = some d →
    ∀ y gul p, Fits s y → Mink lib gul [] y f (Tone.zero p) → Fits d.prod p

theorem shape_eq {fol : Noun} {s : Shape} (hs : shape fol = s) (hne : s ≠ Shape.other) :
    fol = s.fol := by
  rcases shape_fol fol with h | h
  · rw [hs] at h; exact absurd h hne
  · rw [hs] at h; exact h.symm

/-! ## Two facts of one level of `fol-loop` that need nothing of the table

The premises of `Annot` about dropped formulas ask two things of the recursion that `Good` does not say:

* (FUEL-SAME) of a `%memo` clue: the scan memoizes only behind `saf`, and a result with `saf` has a
  `+safe-nomm` nomm (`GoSafN`; then `annot_safe_fuel`);
* the cell formula of the bell of a `%mean`: the bell comes from the direct call `[2 [0 1] 0 2]`, whose bell
  `callStep` builds with the formula `[fa fb]`.  `Annot` of that call cannot give it: its facts
  are about the products of the trap formula, and there may be none. -/

/-- A result that the recursion calls safe has a `+safe-nomm` nomm. -/
def GoSafN (go : FolGo) : Prop :=
  ∀ fol sub mk bc df gen out gen', go fol sub mk bc df gen = some (out, gen') → out.saf = true →
    safeNomm out.nomm = true

/-- A call is not safe, and its nomm is an inlined formula or a call. -/
theorem callStep_plain {tab : Tab} {go : FolGo} {mk : Option Noun} {bc df : Bool} {s f : FolOut} {gen gen' : Gen}
    {out : FolOut} (h : callStep tab go mk bc df s f gen = some (out, gen')) :
    out.saf = false ∧ ((∃ q, out.nomm = Nomm.n7 s.nomm q) ∨ (∃ i, out.nomm = Nomm.n2 s.nomm f.nomm i)) := by
  unfold callStep at h
  split at h
  · cases h; exact ⟨rfl, Or.inr ⟨_, rfl⟩⟩
  · split at h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨i, _, h⟩ := h
        cases h; exact ⟨rfl, Or.inl ⟨_, rfl⟩⟩
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨d, _, h⟩ := h
        split at h
        · cases h
        · cases h; exact ⟨rfl, Or.inr ⟨_, rfl⟩⟩
    · cases h; exact ⟨rfl, Or.inr ⟨_, rfl⟩⟩

/-- The bell of a direct call has the formula that the call's formula is known to be. -/
theorem callStep_site {tab : Tab} {go : FolGo} {mk : Option Noun} {bc df : Bool} {s f : FolOut} {gen gen' : Gen}
    {out : FolOut} {p q : Nomm} {b : Bell} {k : Option Noun} {a : SiteK}
    (h : callStep tab go mk bc df s f gen = some (out, gen')) (hn : out.nomm = Nomm.n2 p q (some (b, k, a))) :
    f.prod.sock = Sock.mk Cape.yes b.fol ∧ ∀ r, (distribute Cape.yes f.prod.src).Has r → gen'.want.Has r := by
  unfold callStep at h
  split at h
  · cases h; cases hn
  · split at h
    · rename_i _ fa fb hfs
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨i, _, h⟩ := h
        cases h; cases hn
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨d, _, h⟩ := h
        split at h
        · cases h
        · cases h; cases hn
          refine ⟨hfs, fun r hr => ?_⟩
          show (Ca.uni _ (Ca.uni _ _)).Has r
          rw [uni_has, uni_has]
          exact Or.inr (Or.inl hr)
    · cases h; cases hn

/-- A nomm with the field `e` of its call written is a call with a bell where it was one. -/
theorem setVal_inv {v : EvVal} {n p q : Nomm} {b : Bell} {k : Option Noun} {a : SiteK}
    (h : setVal v n = Nomm.n2 p q (some (b, k, a))) :
    ∃ a', n = Nomm.n2 p q (some (b, k, a')) ∧ a = ⟨a'.sock, some v⟩ := by
  cases n with
  | n2 p' q' i =>
    cases i with
    | none => cases h
    | some i => obtain ⟨b', k', a'⟩ := i; cases h; exact ⟨a', rfl, rfl⟩
  | _ => cases h

/-- One level of `fol-loop` keeps `GoSafN`. -/
theorem folStep_safN {tab : Tab} {go : FolGo} (hgo : GoSafN go) : GoSafN (folStep tab go) := by
  intro fol sub mk bc df gen out gen' h hsaf
  cases hs : shape fol with
  | cons a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨l, g1⟩, h1, ⟨r, g2⟩, h2, rfl, rfl⟩ := h
    by_cases hc : l.saf = true ∧ r.saf = true ∧ l.prod.sock ≠ Sock.void ∧ r.prod.sock ≠ Sock.void
    · simp only [safeNomm, Bool.and_eq_true]
      exact ⟨hgo _ _ _ _ _ _ _ _ h1 hc.1, hgo _ _ _ _ _ _ _ _ h2 hc.2.1⟩
    · simp [consProd, hc] at hsaf
  | op0 p =>
    simp only [folStep, hs, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pr, _, rfl, rfl⟩ := h
    simp at hsaf
  | op1 p =>
    simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | op2 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨s, _, f, _, h⟩ := h
    rcases foldStep_cases h with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, o, _, _, _, _, _, hc, rfl⟩ | h
    · simp only [foldOut, Bool.and_eq_true] at hsaf
      simp only [foldOut, foldNomm, ite_eq_left hsaf, safeNomm]
    · have hc := (callStep_plain hc).1
      simp only [partOut] at hsaf
      rw [hc] at hsaf; cases hsaf
    · rw [(callStep_plain h).1] at hsaf; cases hsaf
  | op3 a b =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p, _, rfl, rfl⟩ := h
    simp at hsaf
  | op4 a b =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p, _, rfl, rfl⟩ := h
    simp at hsaf
  | op5 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p, _, q, _, rfl, rfl⟩ := h
    simp at hsaf
  | op6 a b q r =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p, _, q, _, r, _, rfl, rfl⟩ := h
    simp at hsaf
  | op7 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p, _, q, _, rfl, rfl⟩ := h
    simp at hsaf
  | op8 a b q =>
    simp only [folStep, hs] at h
    exact hgo _ _ _ _ _ _ _ _ h hsaf
  | op9 p a b =>
    simp only [folStep, hs] at h
    exact hgo _ _ _ _ _ _ _ _ h hsaf
  | op10 ax don r1 r2 =>
    simp only [folStep, hs] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at hsaf
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨dn, _, rc, _, s, _, rfl, rfl⟩ := h
      simp at hsaf
  | op11s p a b =>
    simp only [folStep, hs] at h
    split at h
    · exact hgo _ _ _ _ _ _ _ _ h hsaf
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨q, _, rfl, rfl⟩ := h
      simp at hsaf
  | op11d tag h1 h2 f =>
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hh, g1⟩, hh1, h⟩ := h
    split at h
    · exact hgo _ _ _ _ _ _ _ _ h hsaf
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨arm, g2⟩, _, ⟨fr, g3⟩, hf1, rfl, rfl⟩ := h
      simp only [decide_eq_true_eq] at hsaf
      have s1 := hgo _ _ _ _ _ _ _ _ hh1 hsaf.2.1
      have s2 := hgo _ _ _ _ _ _ _ _ hf1 hsaf.2.2
      cases arm with
      | none =>
        simp only [safeNomm, Bool.and_eq_true]
        refine ⟨⟨?_, s1⟩, s2⟩
        rcases hsaf.1 with rfl | rfl <;> rfl
      | some bk =>
        obtain ⟨bl, k⟩ := bk
        simp only [safeNomm, Bool.and_eq_true]
        exact ⟨s1, s2⟩
  | op11c x y h1 h2 f =>
    simp only [folStep, hs] at h
    exact hgo _ _ _ _ _ _ _ _ h hsaf
  | op12 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p, _, q, _, rfl, rfl⟩ := h
    simp at hsaf
  | other =>
    simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hsaf

section Cases

variable {lib : Lib} {code : Bell → Option Nomm} {tab : Tab} {go : FolGo}
  {fol : Noun} {sub : Anno} {mk : Option Noun} {bc df : Bool} {gen gen' : Gen} {out : FolOut}

/-! ## Edits and hints -/

/-- The arm of a `%mean` hint is found only under `%mean`. -/
theorem meanArm_tag {tag : Nat} {h : FolOut} {g : Gen} {arm : Option (Bell × Option Noun)}
    {g' : Gen} (ha : meanArm go tag h mk bc g = some (arm, g')) (hs : arm ≠ none) :
    tag = Tag.mean := by
  unfold meanArm at ha
  split at ha
  · simp only [Option.some.injEq, Prod.mk.injEq] at ha
    exact absurd ha.1.symm hs
  · rename_i hc
    exact (Classical.not_not.mp hc).1

/-- **The arm of a `%mean` is the bell of a direct call**: `meanArm` returns
`some (bl, k)` only from a run of the recursion on `[2 [0 1] 0 2]` whose nomm
is `[%2 p q `[bl k']]`. -/
theorem meanArm_call {tag : Nat} {h : FolOut} {g g' : Gen} {bl : Bell} {k : Option Noun}
    (ha : meanArm go tag h mk bc g = some (some (bl, k), g')) :
    ∃ out p q k', go (n3 (A 2) (slot 1) (slot 2)) h.prod mk bc true g = some (out, g') ∧
      out.nomm = Nomm.n2 p q (some (bl, k')) := by
  unfold meanArm at ha
  split at ha
  · simp at ha
  · simp only [Option.bind_eq_some_iff] at ha
    obtain ⟨bat, -, ha⟩ := ha
    split at ha
    · simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨cg, hcg, ha⟩ := ha
      split at ha
      · rename_i p q b k' e
        simp only [Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, -⟩, rfl⟩ := ha
        exact ⟨cg.1, p, q, k', hcg, e⟩
      · cases ha
    · cases ha

/-- **The arm of a `%mean` is found only where the sock of the trap knows the head**: `+pull:so` at axis 2
of the product sock of the trap formula is a fully known cell. -/
theorem meanArm_pull {tag : Nat} {h : FolOut} {g g' : Gen} {bl : Bell} {k : Option Noun}
    (ha : meanArm go tag h mk bc g = some (some (bl, k), g')) :
    ∃ fa fb, So.pull h.prod.sock 2 = some (Sock.mk Cape.yes (Noun.cell fa fb)) := by
  unfold meanArm at ha
  split at ha
  · simp at ha
  · simp only [Option.bind_eq_some_iff] at ha
    obtain ⟨bat, hb, ha⟩ := ha
    split at ha
    · exact ⟨_, _, hb⟩
    · cases ha

/-! ## The rewritten cases: `%8`, `%9`, `%bare` -/

theorem shape_op7_eq (a b q : Noun) : shape (n3 (A 7) (C a b) q) = Shape.op7 a b q := rfl
theorem shape_cons_eq (a b q : Noun) : shape (C (C a b) q) = Shape.cons a b q := rfl
theorem shape_slot1 : shape (slot 1) = Shape.op0 1 := rfl
theorem shape_self_call (g : Noun) :
    shape (n3 (A 2) (slot 1) (quote g)) = Shape.op2 (A 0) (A 1) (quote g) := rfl
theorem shape_quote (g : Noun) : shape (quote g) = Shape.op1 g := rfl

theorem consProd_unsafe {l r : FolOut} (hr : r.saf = false) :
    consProd l r = (⟨So.knit l.prod.sock r.prod.sock, Pi.cons l.prod.src r.prod.src⟩, false) := by
  unfold consProd
  simp [hr]

/-- A call under `%bare` is indirect. -/
theorem callStep_bare {s f : FolOut} {g : Gen}
    (h : callStep tab go mk true df s f g = some (out, gen')) :
    out.nomm = Nomm.n2 s.nomm f.nomm none := by
  unfold callStep at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  · split at h
    · rename_i hb; cases hb
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]

end Cases

end SkaModel
end Formalization
