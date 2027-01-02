import proofs.Sound.Analysis.EvKnown
import proofs.Link.Analysis.EvState

/-!
# The arms of the door `+ev` that read the call's subject

`StOK` is the invariant of the state of a run, without a word on the subject.  `ShyY` says of a noun `y` that the parts of
it that the run took for cells are cells.  `Cov` says that the pins `W` of the function cover what the run read.  Under
them, on every noun `y` that reaches the call:

* `real_ok`, `flag_ok`, `cell_ok`, `shape_ok`: what the arm says of a value holds of the noun that the value denotes;
* `slot_ok`, `edit_ok`: the arm's value denotes what Nock finds or makes, or both the parts taken for cells are not all
  cells and Nock crashes;
* `firm_ok`: what `+firm:ev` pins makes cells of all of them.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock Compiler

/-! ## The state -/

/-- The pins `W` of the function cover the use `rid` of the call's subject. -/
def Cov (W : Cape) (src : Noun) (rid : Cape) : Prop := ∀ q, (distribute rid src).Has q → W.Has q

/-- What was read of the subject is made of whole parts that the sock knows. -/
def RidOK (suk : Sock) (rid : Cape) : Prop :=
  ∀ q, rid.Has q → ∃ p r c d, q = p ++ r ∧ sockAt suk p = Sock.mk c d ∧ Ca.all c = true ∧ ∀ r', rid.Has (p ++ r')

/-- **The invariant of the state of a run.** -/
structure StOK (D : EvDoor) (st : EvSt FinMap) : Prop where
  norm : NormCape st.rid
  rid : RidOK D.suk st.rid
  shy : ∀ i, Treap.has st.shy i = true → i ≠ 0 ∧ ShyKnown D.suk i
  mem : ∀ k v, Treap.get st.mem k = some v → v.NoAx0

theorem StOK.congr {D : EvDoor} {st st' : EvSt FinMap} (h : StOK D st) (h1 : st'.rid = st.rid) (h2 : st'.shy = st.shy)
    (h3 : st'.mem = st.mem) : StOK D st' := ⟨h1 ▸ h.norm, h1 ▸ h.rid, h2 ▸ h.shy, h3 ▸ h.mem⟩

/-- A later state has read, and has taken for cells, at least as much. -/
structure Ext (st st' : EvSt FinMap) : Prop where
  rid : ∀ q, st.rid.Has q → st'.rid.Has q
  shy : ∀ i, Treap.has st.shy i = true → Treap.has st'.shy i = true

theorem Ext.refl (st : EvSt FinMap) : Ext st st := ⟨fun _ h => h, fun _ h => h⟩
theorem Ext.trans {a b c : EvSt FinMap} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨fun q e => h'.rid q (h.rid q e), fun i e => h'.shy i (h.shy i e)⟩
theorem Ext.of_eq {st st' : EvSt FinMap} (h1 : st'.rid = st.rid) (h2 : st'.shy = st.shy) : Ext st st' :=
  ⟨fun _ h => h1 ▸ h, fun _ h => h2 ▸ h⟩

theorem Ext.cov {st st' : EvSt FinMap} (h : Ext st st') {W : Cape} {src : Noun} (hc : Cov W src st'.rid) :
    Cov W src st.rid := fun q hq => hc q (distribute_mono h.rid src q hq)

/-- The parts of `y` that the run took for cells are cells. -/
def ShyY (y : Noun) (st : EvSt FinMap) : Prop := ∀ i, Treap.has st.shy i = true → IsCellO (slot? i y)

theorem Ext.shyY {st st' : EvSt FinMap} (h : Ext st st') {y : Noun} (hy : ShyY y st') : ShyY y st :=
  fun i hi => hy i (h.shy i hi)

/-- The nouns that reach the call of the door. -/
abbrev EvDoor.At (D : EvDoor) (bus : Sock) (W : Cape) (y : Noun) : Prop := RSub bus W ⟨D.suk, D.src⟩ y

/-- A part that the sock knows whole, and that the pins cover. -/
theorem known_cov {D : EvDoor} {bus : Sock} {W rid : Cape} {y : Noun} (hy : D.At bus W y) (hc : Cov W D.src rid)
    {p : List Bool} {c : Cape} {d : Noun} (hs : sockAt D.suk p = Sock.mk c d) (ha : Ca.all c = true)
    (hr : ∀ r, rid.Has (p ++ r)) : slotAtPath y p = some d := by
  obtain ⟨X', R⟩ := hy
  have := known_all (provO_iff.mpr R.prov) R.stat R.req p (fun q hq => hc q (distribute_part hr q hq)) c d [] ha
    (by simpa using hs)
  simpa [slotO] using this

/-! ## Reads -/

/-- **A read**: the state after it is right, and `T` holds of the noun that `v` denotes. -/
structure Reads (D : EvDoor) (st st' : EvSt FinMap) (v : EvVal) (T : Noun → Prop) : Prop where
  ok : StOK D st'
  ext : Ext st st'
  shy : st'.shy = st.shy
  mem : st'.mem = st.mem
  val : ∀ bus W y n, Cov W D.src st'.rid → D.At bus W y → v.denote y = some n → T n

theorem read_ok {D : EvDoor} {st st' : EvSt FinMap} {a : Nat} {s : Sock} {c : Cape} {d : Noun} (ha : a ≠ 0)
    (hs : So.pull D.suk a = some s) (hsc : s = Sock.mk c d) (hall : Ca.all c = true) (hst : StOK D st)
    (h : st.read a = some st') : Reads D st st' (EvVal.rest a) (· = d) := by
  subst hsc
  obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
  rw [pull_eq_sockAt (by omega) hq, Option.some.injEq] at hs
  unfold EvSt.read at h
  simp only [Ca.pat, ha, ite_false, Option.map_some, Option.some.injEq, reduceCtorEq] at h
  subst h
  have hr : ∀ r, (Ca.uni st.rid (Ca.patLoop Cape.yes a)).Has (q ++ r) := fun r =>
    (uni_has _ _ _).2 (Or.inr ((patLoop_has a _ q (by omega) hq _).2 ⟨r, rfl, trivial⟩))
  refine ⟨⟨?_, ?_, hst.shy, hst.mem⟩, ⟨fun q h => (uni_has _ _ _).2 (Or.inl h), fun _ h => h⟩, rfl, rfl, ?_⟩
  · exact normCape_uni hst.norm (normCape_patLoop Cape.yes (by simp) trivial a).1
  · intro q0 h0
    rcases (uni_has _ _ _).1 h0 with h0 | h0
    · obtain ⟨p, r, c', d', e, h1, h2, h3⟩ := hst.rid q0 h0
      exact ⟨p, r, c', d', e, h1, h2, fun r' => (uni_has _ _ _).2 (Or.inl (h3 r'))⟩
    · obtain ⟨r, e, _⟩ := (patLoop_has a _ q (by omega) hq _).1 h0
      exact ⟨q, r, c, d, e, hs, hall, hr⟩
  · intro bus W y n hc hy hn
    have := known_cov hy hc hs hall hr
    simp only [EvVal.denote, slot?, hq] at hn
    rw [this] at hn
    exact (Option.some.inj hn).symm

/-- **`+real:ev`.** -/
theorem real_ok (D : EvDoor) : ∀ (v : EvVal) (st : EvSt FinMap) (cod : Bool) (z : Noun) (zst : EvSt FinMap),
    v.NoAx0 → StOK D st → D.real v st cod = some (EvRan.ran z zst) → Reads D st zst v (· = z)
  | EvVal.konst n, st, cod, z, zst, _, hst, h => by
    unfold EvDoor.real at h; cases h
    exact ⟨hst, Ext.refl _, rfl, rfl, fun _ _ _ _ _ _ e => (Option.some.inj e).symm⟩
  | EvVal.pair a b, st, cod, z, zst, hv, hst, h => by
    unfold EvDoor.real at h
    split at h
    · cases h
    · rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨x, xst, hx, h⟩
      · cases e
      rcases EvR.andThen_cases h with ⟨_, _, e⟩ | ⟨y, yst, hy, h⟩
      · cases e
      cases h
      have h1 := real_ok D a { st with fel := st.fel - 1 } cod x xst hv.1 (hst.congr rfl rfl rfl) hx
      have h2 := real_ok D b _ cod y _ hv.2 h1.ok hy
      refine ⟨h2.ok, (Ext.of_eq (st := st) (st' := { st with fel := st.fel - 1 }) rfl rfl).trans (h1.ext.trans h2.ext), h2.shy.trans h1.shy, h2.mem.trans h1.mem, ?_⟩
      intro bus W w n hc hw hn
      simp only [EvVal.denote, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
      obtain ⟨p, hp, q, hq, rfl⟩ := hn
      rw [h1.val bus W w p (h2.ext.cov hc) hw hp, h2.val bus W w q hc hw hq]
  | EvVal.rest a, st, cod, z, zst, hv, hst, h => by
    unfold EvDoor.real at h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hall
      obtain ⟨s', hr, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact read_ok hv hs rfl (by simpa using hall) hst hr

/-- **`+flag:ev`.** -/
theorem flag_ok {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {z : Noun} (hv : v.NoAx0) (hst : StOK D st)
    (e : D.flag v st = some (EvRan.ran z zst)) : Reads D st zst v (· = z) := by
  unfold EvDoor.flag at e
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e
    obtain ⟨_, hs, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · split at e
      · rename_i hh
        obtain ⟨_, hs', e⟩ := Option.map_eq_some_iff.1 e
        cases e
        exact read_ok hv hs rfl hh.1 hst hs'
      · cases e
    · cases e
  · cases e; exact real_ok D v st false z zst hv hst hr

theorem built_denote {D : EvDoor} {a : Nat} (ha : a ≠ 0) (h : D.built a = some true) {bus : Sock} {W : Cape}
    {y n : Noun} (hy : D.At bus W y) (hn : (EvVal.rest a).denote y = some n) : isCellN n = true := by
  obtain ⟨q, hq⟩ := axisPath_pos a (by omega)
  obtain ⟨X', R⟩ := hy
  have := built_cell ha hq R.prov R.stat h
  simp only [EvVal.denote, slot?, hq] at hn
  rw [hn] at this
  obtain ⟨_, _, rfl⟩ := isCellO_some this
  rfl

theorem pair_denote {h t : EvVal} {y n : Noun} (hn : (EvVal.pair h t).denote y = some n) : isCellN n = true := by
  simp only [EvVal.denote, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
  obtain ⟨_, _, _, _, rfl⟩ := hn
  rfl

/-- **`+cell:ev`.** -/
theorem cell_ok {D : EvDoor} {v : EvVal} {st zst : EvSt FinMap} {z : Bool} (hv : v.NoAx0) (hst : StOK D st)
    (e : D.cell v st = some (EvRan.ran z zst)) : Reads D st zst v (fun n => isCellN n = z) := by
  unfold EvDoor.cell at e
  split at e
  · cases e; exact ⟨hst, Ext.refl _, rfl, rfl, fun _ _ _ _ _ _ e => by cases e; rfl⟩
  · cases e; exact ⟨hst, Ext.refl _, rfl, rfl, fun _ _ _ _ _ _ e => pair_denote e⟩
  · obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i hb'; subst hb'
      cases e; exact ⟨hst, Ext.refl _, rfl, rfl, fun _ _ _ _ _ hy e => built_denote hv hb hy e⟩
    · obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 e
      split at e
      · cases e
      · cases e
        have h := real_ok D _ st false _ _ hv hst hr
        exact ⟨h.ok, h.ext, h.shy, h.mem, fun bus W y n hc hy hn => by rw [h.val bus W y n hc hy hn]⟩

/-- **`+shape:ev`.** -/
theorem shape_ok {D : EvDoor} {v : EvVal} {z : Bool} (hv : v.NoAx0) (e : D.shape v = some (some z)) {bus : Sock} {W : Cape}
    {y n : Noun} (hy : D.At bus W y) (hn : v.denote y = some n) : isCellN n = z := by
  unfold EvDoor.shape at e
  split at e
  · cases e; cases hn; rfl
  · cases e; exact pair_denote hn
  · obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 e
    split at e
    · rename_i hb'; subst hb'
      cases e; exact built_denote hv hb hy hn
    · cases e

/-! ## Axes -/

theorem slot?_child {a : Nat} (ha : 2 ≤ a) (y : Noun) :
    (IsCellO (slot? (a / 2) y) ∧ ∃ z, slot? a y = some z) ∨ (¬ IsCellO (slot? (a / 2) y) ∧ slot? a y = none) := by
  obtain ⟨q, hq⟩ := axisPath_pos (a / 2) (by omega)
  have hq2 := axisPath_step a ha
  rw [hq, Option.map_some] at hq2
  simp only [slot?, hq, hq2, slotAtPath_app]
  cases slotAtPath y q with
  | none => exact Or.inr ⟨id, rfl⟩
  | some n =>
    cases n with
    | atom _ => exact Or.inr ⟨id, by cases decide (a % 2 = 1) <;> rfl⟩
    | cell l r =>
      refine Or.inl ⟨trivial, ?_⟩
      cases decide (a % 2 = 1)
      · exact ⟨l, by cases l <;> rfl⟩
      · exact ⟨r, by cases r <;> rfl⟩

theorem slot?_peg {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (y : Noun) :
    slot? (peg a b) y = (slot? a y).bind (slot? b) := by
  obtain ⟨p, hp⟩ := axisPath_pos a (by omega)
  obtain ⟨q, hq⟩ := axisPath_pos b (by omega)
  have h := axisPath_pegPath a q p (by omega) hp
  rw [← peg_eq_pegPath b a q (by omega) hq] at h
  simp only [slot?, h, hp, slotAtPath_app, slotO]
  cases slotAtPath y p <;> simp [slot?, hq]

theorem peg_two_le {a b : Nat} (ha : a ≠ 0) (hb : 2 ≤ b) : 2 ≤ peg a b := by
  rw [← Compiler.pegF_eq_peg]
  unfold Hoon.pegF
  have := Hoon.pegF_pos a (by omega) (b / 2) (by omega)
  repeat' split
  all_goals omega

/-- What Nock finds or makes, `o`, against the value `r` of the evaluator in the state `st`. -/
def Hit (y : Noun) (st : EvSt FinMap) (r : EvVal) (o : Option Noun) : Prop :=
  (ShyY y st ∧ ∃ z, r.denote y = some z ∧ o = some z) ∨ (¬ ShyY y st ∧ o = none)

/-- An arm that reads nothing and may take parts for cells. -/
structure Takes (D : EvDoor) (st st' : EvSt FinMap) : Prop where
  ok : StOK D st'
  ext : Ext st st'
  rid : st'.rid = st.rid
  mem : st'.mem = st.mem

theorem Takes.refl {D : EvDoor} {st : EvSt FinMap} (h : StOK D st) : Takes D st st := ⟨h, Ext.refl _, rfl, rfl⟩
theorem Takes.trans {D : EvDoor} {a b c : EvSt FinMap} (h : Takes D a b) (h' : Takes D b c) : Takes D a c :=
  ⟨h'.ok, h.ext.trans h'.ext, h'.rid.trans h.rid, h'.mem.trans h.mem⟩

/-- **The loop of `+slot:ev`.** -/
theorem slotLoop_ok (D : EvDoor) : ∀ (v : EvVal) (b : Nat) (st : EvSt FinMap) (r : EvVal) (rst : EvSt FinMap),
    v.NoAx0 → b ≠ 0 → StOK D st → D.slotLoop v b st = EvRan.ran r rst →
      Takes D st rst ∧ ∀ y n, ShyY y st → v.denote y = some n → Hit y rst r (slot? b n)
  | EvVal.konst n, b, st, r, rst, _, _, hst, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · rename_i hb; subst hb
      cases e; exact ⟨Takes.refl hst, fun y m hy hm => Or.inl ⟨hy, m, hm, by simp⟩⟩
    · split at e
      · cases e
      · rename_i u hu
        cases e; exact ⟨Takes.refl hst, fun y m hy hm => Or.inl ⟨hy, u, rfl, by cases hm; exact hu⟩⟩
  | EvVal.pair h t, b, st, r, rst, hv, hb0, hst, e => by
    unfold EvDoor.slotLoop at e
    split at e
    · rename_i hb; subst hb
      cases e; exact ⟨Takes.refl hst, fun y m hy hm => Or.inl ⟨hy, m, hm, by simp⟩⟩
    · rename_i hb
      have hm := Nat.ne_of_gt (mas_pos b (by omega))
      split at e
      · rename_i hc
        obtain ⟨h1, h2⟩ := slotLoop_ok D h _ st r rst hv.1 hm hst e
        refine ⟨h1, fun y n hy hn => ?_⟩
        simp only [EvVal.denote, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
        obtain ⟨p, hp, q, hq, rfl⟩ := hn
        rw [slot?_cap (by omega)]; simp only [hc, ite_true]
        exact h2 y p hy hp
      · rename_i hc
        obtain ⟨h1, h2⟩ := slotLoop_ok D t _ st r rst hv.2 hm hst e
        refine ⟨h1, fun y n hy hn => ?_⟩
        simp only [EvVal.denote, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
        obtain ⟨p, hp, q, hq, rfl⟩ := hn
        rw [slot?_cap (by omega)]; simp only [hc, ite_false]
        exact h2 y q hy hq
  | EvVal.rest a, b, st, r, rst, hv, hb0, hst, e => by
    have hv : a ≠ 0 := hv
    unfold EvDoor.slotLoop at e
    split at e
    · rename_i hb; subst hb
      cases e; exact ⟨Takes.refl hst, fun y m hy hm => Or.inl ⟨hy, m, hm, by simp⟩⟩
    · dsimp only at e
      split at e
      · rename_i hb hh
        cases e
        have h2 := peg_two_le (a := a) (b := b) hv (by omega)
        refine ⟨⟨⟨hst.norm, hst.rid, fun i hi => ?_, hst.mem⟩, ⟨fun _ h => h, fun i hi => ?_⟩, rfl, rfl⟩, ?_⟩
        · rcases (Treap.has_ins _ _ _).1 hi with rfl | hi
          · exact ⟨by omega, has_parent h2 hh⟩
          · exact hst.shy i hi
        · exact (Treap.has_ins _ _ _).2 (Or.inr hi)
        · intro y n hy hn
          have hs : slot? (peg a b) y = slot? b n := by
            rw [slot?_peg hv hb0, show slot? a y = some n from hn]; rfl
          rcases slot?_child h2 y with ⟨h3, z, h4⟩ | ⟨h3, h4⟩
          · refine Or.inl ⟨fun i hi => ?_, z, h4, hs ▸ h4⟩
            rcases (Treap.has_ins _ _ _).1 hi with rfl | hi
            · exact h3
            · exact hy i hi
          · exact Or.inr ⟨fun h => h3 (h _ ((Treap.has_ins _ _ _).2 (Or.inl rfl))), hs ▸ h4⟩
      · cases e

/-- **`+slot:ev`.** -/
theorem slot_ok {D : EvDoor} {v : EvVal} {b : Nat} {st : EvSt FinMap} {r : EvVal} {rst : EvSt FinMap}
    (hv : v.NoAx0) (hst : StOK D st) (e : D.slot v b st = EvRan.ran r rst) :
    Takes D st rst ∧ ∀ y n, ShyY y st → v.denote y = some n → Hit y rst r (slot? b n) := by
  unfold EvDoor.slot at e
  split at e
  · cases e
  · exact slotLoop_ok D v b st r rst hv (by assumption) hst e

theorem evCons_denote {h t : EvVal} {y a b : Noun} (hh : h.denote y = some a) (ht : t.denote y = some b) :
    (evCons h t).denote y = some (C a b) := by
  unfold evCons
  split
  · cases hh; cases ht; rfl
  · simp [EvVal.denote, hh, ht]

theorem slot?_two (a b : Noun) : slot? 2 (C a b) = some a := by cases a <;> rfl
theorem slot?_three (a b : Noun) : slot? 3 (C a b) = some b := by cases b <;> rfl

/-- **The loop of `+edit:ev`.** -/
theorem editLoop_ok (D : EvDoor) (new : EvVal) : ∀ (b : Nat) (v : EvVal) (st : EvSt FinMap) (r : EvVal)
    (rst : EvSt FinMap), b ≠ 0 → v.NoAx0 → StOK D st → D.editLoop new v b st = EvRan.ran r rst →
      Takes D st rst ∧ ∀ y n x, ShyY y st → v.denote y = some n → new.denote y = some x → Hit y rst r (edit? b x n) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
  intro v st r rst hb hv hst e
  rw [EvDoor.editLoop.eq_def] at e
  split at e
  · have : b = 1 := by omega
    subst this
    cases e; exact ⟨Takes.refl hst, fun y n x hy _ hx => Or.inl ⟨hy, x, hx, by simp⟩⟩
  · rename_i hb2
    have hm := mas_lt b (by omega)
    have hm0 := Nat.ne_of_gt (mas_pos b (by omega))
    split at e
    · cases e
    · rename_i l lst hl
      obtain ⟨t1, h1⟩ := slotLoop_ok D v 2 st l lst hv (by decide) hst hl
      have v1 := EvDoor.slotLoop_noAx0 D v 2 st l lst hv (by decide) hl
      split at e
      · cases e
      · rename_i q qst hq
        obtain ⟨t2, h2⟩ := slotLoop_ok D v 3 lst q qst hv (by decide) t1.ok hq
        have v2 := EvDoor.slotLoop_noAx0 D v 3 lst q qst hv (by decide) hq
        have key : ∀ (rst : EvSt FinMap), Ext qst rst → ∀ y n, ShyY y st → v.denote y = some n →
            (ShyY y qst ∧ ∃ a b, n = C a b ∧ l.denote y = some a ∧ q.denote y = some b) ∨
            (¬ ShyY y rst ∧ ∃ k, n = A k) := by
          intro rst hx y n hy hn
          rcases h1 y n hy hn with ⟨s1, a, d1, e1⟩ | ⟨s1, e1⟩
          · rcases h2 y n s1 hn with ⟨s2, b, d2, e2⟩ | ⟨s2, e2⟩
            · cases n with
              | atom k => simp [slot?_cap (show 2 ≤ 2 from by decide)] at e1
              | cell n1 n2 =>
                rw [slot?_two] at e1
                rw [slot?_three] at e2
                cases e1; cases e2
                exact Or.inl ⟨s2, _, _, rfl, d1, d2⟩
            · cases n with
              | atom k => exact Or.inr ⟨fun h => s2 (hx.shyY h), k, rfl⟩
              | cell n1 n2 => rw [slot?_three] at e2; cases e2
          · cases n with
            | atom k => exact Or.inr ⟨fun h => s1 (t2.ext.shyY (hx.shyY h)), k, rfl⟩
            | cell n1 n2 => rw [slot?_two] at e1; cases e1
        split at e
        · rename_i hc
          split at e
          · cases e
          · rename_i w est he
            cases e
            obtain ⟨t3, h3⟩ := ih _ hm l qst w _ hm0 v1 t2.ok he
            refine ⟨t1.trans (t2.trans t3), fun y n x hy hn hx => ?_⟩
            rw [edit?_cap (by omega)]
            rcases key _ t3.ext y n hy hn with ⟨s2, a, c, rfl, d1, d2⟩ | ⟨s2, k, rfl⟩
            · simp only [hc, ite_true]
              rcases h3 y a x s2 d1 hx with ⟨s3, z, d3, e3⟩ | ⟨s3, e3⟩
              · exact Or.inl ⟨s3, _, evCons_denote d3 d2, by rw [e3]; rfl⟩
              · exact Or.inr ⟨s3, by rw [e3]; rfl⟩
            · exact Or.inr ⟨s2, rfl⟩
        · rename_i hc
          split at e
          · cases e
          · rename_i w est he
            cases e
            obtain ⟨t3, h3⟩ := ih _ hm q qst w _ hm0 v2 t2.ok he
            refine ⟨t1.trans (t2.trans t3), fun y n x hy hn hx => ?_⟩
            rw [edit?_cap (by omega)]
            rcases key _ t3.ext y n hy hn with ⟨s2, a, c, rfl, d1, d2⟩ | ⟨s2, k, rfl⟩
            · simp only [hc, ite_false]
              rcases h3 y c x s2 d2 hx with ⟨s3, z, d3, e3⟩ | ⟨s3, e3⟩
              · exact Or.inl ⟨s3, _, evCons_denote d1 d3, by rw [e3]; rfl⟩
              · exact Or.inr ⟨s3, by rw [e3]; rfl⟩
            · exact Or.inr ⟨s2, rfl⟩

/-- **`+edit:ev`.** -/
theorem edit_ok {D : EvDoor} {v new : EvVal} {b : Nat} {st : EvSt FinMap} {r : EvVal} {rst : EvSt FinMap}
    (hv : v.NoAx0) (hst : StOK D st) (e : D.edit v b new st = EvRan.ran r rst) :
    b ≠ 0 ∧ Takes D st rst ∧
      ∀ y n x, ShyY y st → v.denote y = some n → new.denote y = some x → Hit y rst r (edit? b x n) := by
  unfold EvDoor.edit at e
  split at e
  · cases e
  · rename_i hb
    exact ⟨hb, editLoop_ok D new b v st r rst hb hv hst e⟩

/-! ## `+firm:ev` -/

/-- A normal cape that is not `|` has a path. -/
theorem has_of_ne_no : ∀ {c : Cape}, NormCape c → c ≠ Cape.no → ∃ q, c.Has q
  | Cape.yes, _, _ => ⟨[], trivial⟩
  | Cape.no, _, h => absurd rfl h
  | Cape.cell a b, hn, _ => by
    obtain ⟨h1, h2, h3⟩ := hn
    by_cases ha : a = Cape.no
    · have hb : b ≠ Cape.no := fun hb => by subst ha; subst hb; simp [Cape.isNo] at h1
      obtain ⟨q, hq⟩ := has_of_ne_no h3 hb
      exact ⟨true :: q, hq⟩
    · obtain ⟨q, hq⟩ := has_of_ne_no h2 ha
      exact ⟨false :: q, hq⟩

theorem lotLoop_has : ∀ (a : Nat) (c : Cape) (q r : List Bool), 1 ≤ a → axisPath a = some q → NormCape c →
    NormCape (Ca.lot.lotLoop c a) ∧ ((Ca.lot.lotLoop c a).Has r → c.Has (q ++ r)) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro c q r h1 hq hn
  rw [Ca.lot.lotLoop.eq_def]
  split
  · have : a = 1 := by omega
    subst this
    simp only [axisPath_one, Option.some.injEq] at hq
    subst hq
    exact ⟨hn, fun h => h⟩
  · have h2 : 2 ≤ a := by omega
    rw [axisPath_cap a h2] at hq
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    have hm := mas_pos a h2
    cases c with
    | yes => exact ⟨trivial, fun _ => trivial⟩
    | no => exact ⟨trivial, fun h => h⟩
    | cell ch ct =>
      simp only
      rcases cap_cases a h2 with hc | hc
      · simp only [hc, ite_true]
        exact ih _ (mas_lt a h2) ch q' r hm hq' hn.2.1
      · simp only [hc]
        exact ih _ (mas_lt a h2) ct q' r hm hq' hn.2.2

/-- A part is a cell where something of it, or of a part above or under it, was read. -/
theorem cell_of_rid {D : EvDoor} {bus : Sock} {W rid : Cape} {y : Noun} (hy : D.At bus W y) (hc : Cov W D.src rid)
    (hr : RidOK D.suk rid) {i : Nat} (hi : ShyKnown D.suk i) {r : List Bool} {q : List Bool} (hq : axisPath i = some q)
    (h : rid.Has (q ++ r)) : IsCellO (slot? i y) := by
  obtain ⟨q', c, d1, d2, hq', hs, hne⟩ := hi
  rw [hq] at hq'; cases hq'
  obtain ⟨p, r', c', d, e, h1, h2, h3⟩ := hr _ h
  have hk := known_cov hy hc h1 h2 h3
  simp only [slot?, hq]
  rcases List.append_eq_append_iff.1 e with ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩
  · -- the part that was read is at or under `i`
    cases t with
    | nil =>
      rw [List.append_nil] at h1 hk
      rw [h1] at hs; cases hs
      rw [hk]; exact trivial
    | cons b t => exact isCellO_of_child q (some y) b t d (by simpa [slotO] using hk)
  · -- it is above `i`
    rw [sockAt_app, h1] at hs
    rw [slotAtPath_app, hk]
    show IsCellO (slotAtPath d t)
    rw [data_of_sockAt hne t c' d hs]; exact trivial

/-- The atom that `+last:ev` finds: its axis is at or under the start, and the sock knows it. -/
theorem evLast_path : ∀ (c : Cape) (d : Noun) (a r : Nat) (q : List Bool), 1 ≤ a → axisPath a = some q →
    evLast c d a = some r → ∃ t k, r ≠ 0 ∧ axisPath r = some (q ++ t) ∧ sockAt (Sock.mk c d) t = Sock.mk Cape.yes (A k)
  | Cape.no, _, _, _, _, _, _, h => by simp [evLast] at h
  | Cape.yes, Noun.atom k, a, r, q, ha, hq, h => by
    simp only [evLast, Option.some.injEq] at h; subst h
    exact ⟨[], k, by omega, by simpa using hq, rfl⟩
  | Cape.cell _ _, Noun.atom _, _, _, _, _, _, h => by simp [evLast] at h
  | Cape.yes, Noun.cell x t, a, r, q, ha, hq, h => by
    simp only [evLast] at h
    obtain ⟨t', k, h0, h1, h2⟩ := evLast_path Cape.yes t (peg a 3) r (q ++ [true]) (by simp [peg])
      (by have := axisPath_pegPath a [true] q ha hq; simpa [peg, pegPath] using this) h
    exact ⟨true :: t', k, h0, by simpa using h1, h2⟩
  | Cape.cell ch ct, Noun.cell x t, a, r, q, ha, hq, h => by
    simp only [evLast] at h
    split at h
    · rename_i r' h'
      cases h
      obtain ⟨t', k, h0, h1, h2⟩ := evLast_path ct t (peg a 3) r (q ++ [true]) (by simp [peg])
        (by have := axisPath_pegPath a [true] q ha hq; simpa [peg, pegPath] using this) h'
      exact ⟨true :: t', k, h0, by simpa using h1, h2⟩
    · obtain ⟨t', k, h0, h1, h2⟩ := evLast_path ch x (peg a 2) r (q ++ [false]) (by simp [peg]; omega)
        (by have := axisPath_pegPath a [false] q ha hq; simpa [peg, pegPath] using this) h
      exact ⟨false :: t', k, h0, by simpa using h1, h2⟩

/-- **The loop of `+firm:ev`.** -/
theorem firmLoop_ok {D : EvDoor} {st : EvSt FinMap} (hst : StOK D st) : ∀ (l : List Nat) (pin pin' : Cape),
    (∀ i ∈ l, Treap.has st.shy i = true) → (∀ q, st.rid.Has q → pin.Has q) → D.firmLoop st l pin = some (some pin') →
    (∀ q, pin.Has q → pin'.Has q) ∧ ∀ bus W y, D.At bus W y → Cov W D.src pin' → ∀ i ∈ l, IsCellO (slot? i y)
  | [], pin, pin', _, _, h => by
    simp only [EvDoor.firmLoop, Option.some.injEq] at h; subst h
    exact ⟨fun _ h => h, fun _ _ _ _ _ i hi => by cases hi⟩
  | i :: l, pin, pin', hl, hp, h => by
    obtain ⟨hi0, hik⟩ := hst.shy i (hl i (by simp))
    obtain ⟨q, hq⟩ := axisPath_pos i (by omega)
    have hl' : ∀ i ∈ l, Treap.has st.shy i = true := fun i hi => hl i (by simp [hi])
    unfold EvDoor.firmLoop at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨free, hf, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hfree; subst hfree
      obtain ⟨h1, h2⟩ := firmLoop_ok hst l pin pin' hl' hp h
      refine ⟨h1, fun bus W y hy hc j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · split at hf
        · rename_i hne
          simp only [Ca.lot, hi0, ite_false, Option.some.injEq] at hr
          subst hr
          have hn := (lotLoop_has _ st.rid q [] (by omega) hq hst.norm).1
          obtain ⟨t, ht⟩ := has_of_ne_no hn hne
          exact cell_of_rid (rid := st.rid) hy (fun q hq => hc q (distribute_mono (fun q h => h1 q (hp q h)) _ q hq)) hst.rid hik hq
            ((lotLoop_has _ st.rid q t (by omega) hq hst.norm).2 ht)
        · split at hf
          · rename_i hz
            rw [slot_springAt hi0 hq] at hz
            obtain ⟨X', R⟩ := hy
            obtain ⟨q', c, d1, d2, hq', hs, hne⟩ := hik
            rw [hq] at hq'; cases hq'
            simp only [slot?, hq]
            cases c with
            | no => exact absurd rfl hne
            | yes =>
              have := R.prov.const q hz
              rw [show sockAt (Anno.mk D.suk D.src).sock q = _ from hs] at this
              rw [fitsOpt_yes this]; exact trivial
            | cell _ _ => simpa [slotO] using const_cell (provO_iff.mpr R.prov) hz hs
          · obtain ⟨X', R⟩ := hy
            simp only [slot?, hq]
            exact built_cell hi0 hq R.prov R.stat hf
      · exact h2 bus W y hy hc j hj
    · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · cases h
      · rename_i c d
        split at h
        · cases h
        · rename_i a ha
          obtain ⟨cd, -, h⟩ := Option.bind_eq_some_iff.1 h
          split at h
          · cases h
          obtain ⟨p, hpat, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨t, k, ha0, haq, hat⟩ := evLast_path c d i a q (by omega) hq ha
          rw [pull_eq_sockAt (by omega) hq, Option.some.injEq] at hs
          simp only [Ca.pat, ha0, ite_false, Option.some.injEq, reduceCtorEq] at hpat
          subst hpat
          obtain ⟨h1, h2⟩ := firmLoop_ok hst l _ pin' hl' (fun q h => (uni_has _ _ _).2 (Or.inl (hp q h))) h
          refine ⟨fun q h => h1 q ((uni_has _ _ _).2 (Or.inl h)), fun bus W y hy hc j hj => ?_⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · have hk := known_cov hy hc (p := q ++ t) (c := Cape.yes) (d := A k) (by rw [sockAt_app, hs]; exact hat) rfl
              (fun r => h1 _ ((uni_has _ _ _).2 (Or.inr ((patLoop_has a _ _ (by omega) haq _).2 ⟨r, rfl, trivial⟩))))
            simp only [slot?, hq]
            cases t with
            | nil =>
              obtain ⟨q', c', d1, d2, hq', hs', hne⟩ := hik
              rw [hq] at hq'; cases hq'
              rw [hs] at hs'; cases hs'
              cases hat
            | cons b t => exact isCellO_of_child q (some y) b t _ (by simpa [slotO] using hk)
          · exact h2 bus W y hy hc j hj

/-- **`+firm:ev`.** -/
theorem firm_ok {D : EvDoor} {st : EvSt FinMap} {pin : Cape} (hst : StOK D st) (h : D.firm st = some (some pin)) :
    (∀ q, st.rid.Has q → pin.Has q) ∧ ∀ bus W y, D.At bus W y → Cov W D.src pin → ShyY y st := by
  have hm : ∀ i, i ∈ (Treap.tap st.shy).map Prod.fst ↔ Treap.has st.shy i = true := fun i => by
    rw [Treap.has_iff]
    constructor
    · intro h
      obtain ⟨⟨i, v⟩, hv, rfl⟩ := List.mem_map.1 h
      exact ⟨v, (Treap.mem_tap _ _ _).1 hv⟩
    · rintro ⟨v, hv⟩
      exact List.mem_map.2 ⟨(i, v), (Treap.mem_tap _ _ _).2 hv, rfl⟩
  obtain ⟨h1, h2⟩ := firmLoop_ok hst _ _ pin (fun i hi => (hm i).1 hi) (fun _ h => h) h
  exact ⟨h1, fun bus W y hy hc i hi => h2 bus W y hy hc i ((hm i).2 hi)⟩

end Ana
end SkaModel
end Formalization
