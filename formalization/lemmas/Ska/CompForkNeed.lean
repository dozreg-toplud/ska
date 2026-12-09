import lemmas.Ska.CompSixNextCond

/-!
# `+fork-need` and the join it makes

`+fork-need` makes two needs `n0`, `n1` of the shape of `ned` from fresh
registers (`NCopy`), a join block `barg` whose parameters are the registers
of `ned` and which hops to the goal's block, and the blocks `o0` and `o1`,
which hop to `barg` passing the registers of `n0` and of `n1`
(`forkNeed_spec`).  Every argument is `some r`, so `+eval-pass` poisons
nothing: entering `o0` with `n0` holding a noun enters the goal's block with
`ned` holding it and every other register unchanged (`goJ_fork`).

Track M53: the loop of `+fork-need` is walked once, by `forkNeedGo_run` (the run exists, the state after it is
`{ g with re := g.re + 2 |ned| }`, the two copies, their registers apart in that range); `forkNeedGo_spec`,
`needGo` (`Ska/ForkSpec.lean`), `forkNeedGo_ret` (`Ska/RunTotalSix.lean`) and `kus_forkNeedGo`
(`Ska/RawInvCLKUStepsS.lean`) are read off it.  The fresh ranges `FR` moved here from `Ska/ForkSpec.lean`, and
`distinct_of_nodup` from `Ska/RawInvCLCopyIL.lean`.

Track M58: `+fork-sure` by its exact end state, `forkSure_run` (the run exists; the copies, `FR`; one label taken and,
unless dropping, the join at `g.bo` and the two kids put); `forkSure_spec` here, `fkSureX` (`Ska/ForkSpec.lean`),
`forkSure_other` (`Ska/CompSixNextRun.lean`), `forkSure_tk` (`Ska/RunTotalSix.lean`), `forkSure_frame`
(`Ska/RawInvCLKURunS.lean`), `forkSure_gen` (`Ska/DFEndForkLoop.lean`), `forkSure_rel` (`Ska/CollapseRun.lean`),
`forkSure_inv` (`Compiler/CompSixFork.lean`) and `cs_forkSure` (`Compiler/CompRunAllNormArms.lean`) are read off it.
-/

set_option linter.unusedSectionVars false

namespace Formalization

/-! ## Fresh ranges (moved here from `Ska/ForkSpec.lean`, track M53; there from `Compiler/CompForkKeep.lean`) -/

namespace Compiler

/-- No duplicate, every member in `[lo, hi)`. -/
def FR (lo hi : Nat) (L : List Nat) : Prop := L.Nodup ∧ ∀ y ∈ L, lo ≤ y ∧ y < hi

theorem FR.nil (lo hi : Nat) : FR lo hi [] := ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem FR.app {a b c : Nat} {L M : List Nat} (h1 : FR a b L) (h2 : FR b c M) (hab : a ≤ b) (hbc : b ≤ c) :
    FR a c (L ++ M) := by
  refine ⟨List.nodup_append.2 ⟨h1.1, h2.1, fun x hx y hy e => ?_⟩, fun y hy => ?_⟩
  · have := (h1.2 x hx).2; have := (h2.2 y hy).1; omega
  · rcases List.mem_append.1 hy with hy | hy
    · have := h1.2 y hy; constructor <;> omega
    · have := h2.2 y hy; constructor <;> omega

theorem FR.mono {lo hi lo' hi' : Nat} {L : List Nat} (h : FR lo hi L) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    FR lo' hi' L :=
  ⟨h.1, fun y hy => by have := h.2 y hy; constructor <;> omega⟩

theorem FR.perm {lo hi : Nat} {L M : List Nat} (h : FR lo hi L) (p : L.Perm M) : FR lo hi M :=
  ⟨p.nodup_iff.1 h.1, fun y hy => h.2 y (p.mem_iff.2 hy)⟩

theorem FR.left {lo hi : Nat} {L M : List Nat} (h : FR lo hi (L ++ M)) : FR lo hi L :=
  ⟨(List.nodup_append.1 h.1).1, fun y hy => h.2 y (List.mem_append_left _ hy)⟩

theorem FR.right {lo hi : Nat} {L M : List Nat} (h : FR lo hi (L ++ M)) : FR lo hi M :=
  ⟨(List.nodup_append.1 h.1).2.1, fun y hy => h.2 y (List.mem_append_right _ hy)⟩

theorem perm4 (a b c d : List Nat) : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

theorem perm6 (a b c d e f : List Nat) :
    ((a ++ (b ++ c)) ++ (d ++ (e ++ f))).Perm ((a ++ d) ++ ((b ++ e) ++ (c ++ f))) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

theorem perm10 (a b c d e f g h i j : List Nat) :
    ((a ++ (b ++ (c ++ (d ++ e)))) ++ (f ++ (g ++ (h ++ (i ++ j))))).Perm
      ((a ++ (f ++ (b ++ g))) ++ ((c ++ h) ++ ((d ++ i) ++ (e ++ j)))) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

end Compiler

namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Needs of the same shape -/

/-- `n` has the shape of `ned`, with other registers. -/
def NCopy : Need → Need → Prop
  | Need.none, Need.none => True
  | Need.this _, Need.this _ => True
  | Need.pair p q, Need.pair p' q' => NCopy p p' ∧ NCopy q q'
  | Need.both _ p q, Need.both _ p' q' => NCopy p p' ∧ NCopy q q'
  | _, _ => False

theorem NCopy.length : ∀ {ned n : Need}, NCopy ned n → (flattenNeed n).length = (flattenNeed ned).length
  | Need.none, Need.none, _ => rfl
  | Need.this _, Need.this _, _ => rfl
  | Need.pair _ _, Need.pair _ _, h => by simp [flattenNeed, h.1.length, h.2.length]
  | Need.both _ _ _, Need.both _ _ _, h => by simp [flattenNeed, h.1.length, h.2.length]

theorem NCopy.fits : ∀ {ned n : Need}, NCopy ned n → ∀ v, (Fits n v ↔ Fits ned v)
  | Need.none, Need.none, _, _ => Iff.rfl
  | Need.this _, Need.this _, _, _ => Iff.rfl
  | Need.pair _ _, Need.pair _ _, h, Noun.cell a b => by simp only [Fits, h.1.fits a, h.2.fits b]
  | Need.pair _ _, Need.pair _ _, _, Noun.atom _ => Iff.rfl
  | Need.both _ _ _, Need.both _ _ _, h, Noun.cell a b => by simp only [Fits, h.1.fits a, h.2.fits b]
  | Need.both _ _ _, Need.both _ _ _, _, Noun.atom _ => Iff.rfl

theorem NCopy.clean : ∀ {ned n : Need}, NCopy ned n → Clean ned → Clean n
  | Need.none, Need.none, _, _ => trivial
  | Need.this _, Need.this _, _, _ => trivial
  | Need.pair p q, Need.pair p' q', h, hc => by
    refine ⟨fun ⟨e1, e2⟩ => hc.1 ⟨?_, ?_⟩, h.1.clean hc.2.1, h.2.clean hc.2.2⟩
    · subst e1; cases p <;> simp_all [NCopy]
    · subst e2; cases q <;> simp_all [NCopy]
  | Need.both _ _ _, Need.both _ _ _, h, hc => ⟨h.1.clean hc.1, h.2.clean hc.2⟩

/-! ## The loop of `+fork-need` -/

theorem mem_flatten : ∀ (n : Need) (x : Nat), x ∈ flattenNeed n ↔ NMem n x
  | Need.none, x => by simp [flattenNeed, NMem]
  | Need.this r, x => by simp [flattenNeed, NMem]
  | Need.pair p q, x => by simp [flattenNeed, NMem, mem_flatten p x, mem_flatten q x]
  | Need.both r p q, x => by simp [flattenNeed, NMem, mem_flatten p x, mem_flatten q x]

/-- A need whose flattening has no repetition is `Distinct` (moved here from `Ska/RawInvCLCopyIL.lean`, track M53). -/
theorem distinct_of_nodup : ∀ {n : Need}, (flattenNeed n).Nodup → Distinct n
  | Need.none, _ => trivial
  | Need.this _, _ => trivial
  | Need.pair p q, h => by
    simp only [flattenNeed] at h
    obtain ⟨hp, hq, hd⟩ := List.nodup_append.mp h
    exact ⟨distinct_of_nodup hp, distinct_of_nodup hq, fun x hx hx' =>
      hd x ((mem_flatten p x).mpr hx) x ((mem_flatten q x).mpr hx') rfl⟩
  | Need.both r p q, h => by
    simp only [flattenNeed] at h
    obtain ⟨hr, h⟩ := List.nodup_cons.mp h
    obtain ⟨hp, hq, hd⟩ := List.nodup_append.mp h
    exact ⟨distinct_of_nodup hp, distinct_of_nodup hq, fun x hx hx' =>
      hd x ((mem_flatten p x).mpr hx) x ((mem_flatten q x).mpr hx') rfl,
      fun hm => hr (List.mem_append_left _ ((mem_flatten p r).mpr hm)),
      fun hm => hr (List.mem_append_right _ ((mem_flatten q r).mpr hm))⟩

omit [HoonMapKeys Map] in
open Compiler in
/-- **The loop of `+fork-need` runs** (track M53: its one walk): from any state, two needs of the shape of `ned` on
the `2 |ned|` registers from `g.re` on, all apart (`FR`), and nothing else changes. -/
theorem forkNeedGo_run : ∀ (ned : Need) (g : Gen Map), ∃ n0 n1 : Need,
    (forkNeedGo ned : CM Map (Need × Need)) g =
      some ((n0, n1), { g with re := g.re + 2 * (flattenNeed ned).length }) ∧
    NCopy ned n0 ∧ NCopy ned n1 ∧ FR g.re (g.re + 2 * (flattenNeed ned).length) (flattenNeed n0 ++ flattenNeed n1)
  | Need.none, g => ⟨Need.none, Need.none, rfl, trivial, trivial, FR.nil _ _⟩
  | Need.this _, g => ⟨Need.this g.re, Need.this (g.re + 1), rfl, trivial, trivial, by
      refine ⟨by simp [flattenNeed], fun y hy => ?_⟩; simp [flattenNeed] at hy ⊢; omega⟩
  | Need.pair p q, g => by
    obtain ⟨h0, h1, e1, cp0, cp1, f1⟩ := forkNeedGo_run p g
    obtain ⟨t0, t1, e2, cq0, cq1, f2⟩ := forkNeedGo_run q { g with re := g.re + 2 * (flattenNeed p).length }
    dsimp only at f2
    refine ⟨Need.pair h0 t0, Need.pair h1 t1, ?_, ⟨cp0, cq0⟩, ⟨cp1, cq1⟩, ?_⟩
    · simp only [forkNeedGo, bind_apply, e1, e2, Option.bind_some, pure_apply, flattenNeed, List.length_append]
      congr 3; omega
    · exact ((FR.app f1 f2 (by omega) (by omega)).perm (perm4 _ _ _ _)).mono (Nat.le_refl _)
        (by simp only [flattenNeed, List.length_append]; omega)
  | Need.both _ p q, g => by
    obtain ⟨h0, h1, e1, cp0, cp1, f1⟩ := forkNeedGo_run p { g with re := g.re + 1 + 1 }
    obtain ⟨t0, t1, e2, cq0, cq1, f2⟩ := forkNeedGo_run q { g with re := g.re + 1 + 1 + 2 * (flattenNeed p).length }
    dsimp only at f1 f2
    refine ⟨Need.both g.re h0 t0, Need.both (g.re + 1) h1 t1, ?_, ⟨cp0, cq0⟩, ⟨cp1, cq1⟩, ?_⟩
    · simp only [forkNeedGo, bind_apply, re_apply, e1, e2, Option.bind_some, pure_apply, flattenNeed,
        List.length_append, List.length_cons]
      congr 3; omega
    · have f0 : FR g.re (g.re + 1 + 1) [g.re, g.re + 1] := ⟨by simp, fun y hy => by simp at hy; omega⟩
      exact ((FR.app f0 (FR.app f1 f2 (by omega) (by omega)) (by omega) (by omega)).perm
        (perm6 [g.re] _ _ [g.re + 1] _ _).symm).mono (Nat.le_refl _)
        (by simp only [flattenNeed, List.length_append, List.length_cons]; omega)

/-- **The registers of two copies apart in `[lo, hi)`** (track M58): each copy `Distinct`, the two apart, all in the
range. -/
theorem needs_of_FR {lo hi : Nat} {n0 n1 : Need} (f : Compiler.FR lo hi (flattenNeed n0 ++ flattenNeed n1)) :
    Distinct n0 ∧ Distinct n1 ∧ (∀ x, NMem n0 x → ¬ NMem n1 x) ∧ (∀ x, NMem n0 x ∨ NMem n1 x → lo ≤ x ∧ x < hi) := by
  obtain ⟨d0, d1, j⟩ := List.nodup_append.1 f.1
  exact ⟨distinct_of_nodup d0, distinct_of_nodup d1, fun x a b => j x ((mem_flatten _ _).2 a) x ((mem_flatten _ _).2 b) rfl,
    fun x a => f.2 x (List.mem_append.2 (a.imp (mem_flatten _ _).2 (mem_flatten _ _).2))⟩

omit [HoonMapKeys Map] in
/-- **The loop of `+fork-need`**: two needs of the shape of `ned`, from distinct fresh registers (track M53: read off
`forkNeedGo_run`). -/
theorem forkNeedGo_spec : ∀ (ned : Need) (g g' : Gen Map) (n0 n1 : Need),
    (forkNeedGo ned : CM Map (Need × Need)) g = some ((n0, n1), g') →
    (∃ k, g' = { g with re := g.re + k }) ∧ NCopy ned n0 ∧ NCopy ned n1 ∧
    Distinct n0 ∧ Distinct n1 ∧ (∀ x, NMem n0 x → ¬ NMem n1 x) ∧
    (∀ x, NMem n0 x ∨ NMem n1 x → g.re ≤ x ∧ x < g'.re) := fun ned g g' n0 n1 h => by
  obtain ⟨m0, m1, e, c0, c1, f⟩ := forkNeedGo_run ned g
  rw [e] at h; cases h
  exact ⟨⟨_, rfl⟩, c0, c1, needs_of_FR f⟩

/-! ## `+eval-pass` of a copy -/

theorem evalPassLoop_append : ∀ (a : List (Option Nat)) (p : List Nat) (a' : List (Option Nat)) (p' : List Nat),
    a.length = p.length → ∀ R : Map (Option Noun),
    evalPassLoop (a ++ a') (p ++ p') R = (evalPassLoop a p R).bind (evalPassLoop a' p')
  | [], [], _, _, _, R => by simp [evalPassLoop]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: a, y :: p, a', p', h, R => by
    simp only [List.cons_append, evalPassLoop, Option.bind_assoc]
    congr 1; funext R1
    exact evalPassLoop_append a p a' p' (by simpa using h) R1

/-- **The moves of a join from a copy**: the registers of `ned` get what
those of `n` hold, and no other register changes. -/
theorem evalPassLoop_copy : ∀ (ned n : Need), NCopy ned n → ∀ (R : Map (Option Noun)) (v : Noun), HoldsN n R v →
    Distinct ned → (∀ x, NMem n x → ¬ NMem ned x) →
    ∃ R', evalPassLoop ((flattenNeed n).map some) (flattenNeed ned) R = some R' ∧ HoldsN ned R' v ∧
      ∀ x, ¬ NMem ned x → SkaModel.read x R' = SkaModel.read x R
  | Need.none, Need.none, _, R, _, _, _, _ => ⟨R, by simp [flattenNeed, evalPassLoop], trivial, fun _ _ => rfl⟩
  | Need.this r, Need.this r', _, R, v, hh, _, _ => by
    refine ⟨store r v R, ?_, read_store_eq r v R, fun x hx => read_store_ne hx v R⟩
    simp only [HoldsN] at hh
    simp [flattenNeed, evalPassLoop, move_of_read hh]
  | Need.pair p q, Need.pair p' q', hc, R, Noun.cell a b, hh, hd, hj => by
    obtain ⟨R1, e1, h1, k1⟩ := evalPassLoop_copy p p' hc.1 R a hh.1 hd.1 (fun x hx hn => hj x (Or.inl hx) (Or.inl hn))
    have hq1 : HoldsN q' R1 b := HoldsN.agree q' (fun x hx => k1 x fun hn => hj x (Or.inr hx) (Or.inl hn)) hh.2
    obtain ⟨R2, e2, h2, k2⟩ := evalPassLoop_copy q q' hc.2 R1 b hq1 hd.2.1 (fun x hx hn => hj x (Or.inr hx) (Or.inr hn))
    refine ⟨R2, ?_, ⟨HoldsN.agree p (fun x hx => k2 x (hd.2.2 x hx)) h1, h2⟩, fun x hx => ?_⟩
    · simp only [flattenNeed, List.map_append]
      rw [evalPassLoop_append _ _ _ _ (by simp [hc.1.length]), e1, Option.bind_some, e2]
    · rw [k2 x (fun h => hx (Or.inr h)), k1 x (fun h => hx (Or.inl h))]
  | Need.pair _ _, Need.pair _ _, _, _, Noun.atom _, hh, _, _ => hh.elim
  | Need.both r p q, Need.both r' p' q', hc, R, Noun.cell a b, hh, hd, hj => by
    have hr : ¬ NMem (Need.both r p q) r' := hj r' (Or.inl rfl)
    let R0 := store r (C a b) R
    have k0 : ∀ x, x ≠ r → SkaModel.read x R0 = SkaModel.read x R := fun x hx => read_store_ne hx _ R
    have hp0 : HoldsN p' R0 a := HoldsN.agree p' (fun x hx => k0 x fun e => hj x (Or.inr (Or.inl hx))
      (Or.inl e)) hh.2.1
    obtain ⟨R1, e1, h1, k1⟩ := evalPassLoop_copy p p' hc.1 R0 a hp0 hd.1
      (fun x hx hn => hj x (Or.inr (Or.inl hx)) (Or.inr (Or.inl hn)))
    have hq1 : HoldsN q' R1 b := HoldsN.agree q' (fun x hx => by
      rw [k1 x fun hn => hj x (Or.inr (Or.inr hx)) (Or.inr (Or.inl hn))]
      exact k0 x fun e => hj x (Or.inr (Or.inr hx)) (Or.inl e)) hh.2.2
    obtain ⟨R2, e2, h2, k2⟩ := evalPassLoop_copy q q' hc.2 R1 b hq1 hd.2.1
      (fun x hx hn => hj x (Or.inr (Or.inr hx)) (Or.inr (Or.inr hn)))
    refine ⟨R2, ?_, ⟨?_, HoldsN.agree p (fun x hx => k2 x (hd.2.2.1 x hx)) h1, h2⟩, fun x hx => ?_⟩
    · simp only [flattenNeed, List.map_cons, List.map_append, evalPassLoop]
      rw [move_of_read hh.1]
      simp only [Option.bind_some]
      rw [evalPassLoop_append _ _ _ _ (by simp [hc.1.length]), e1, Option.bind_some, e2]
    · rw [k2 r hd.2.2.2.2, k1 r hd.2.2.2.1]; exact read_store_eq _ _ _
    · simp only [NMem, not_or] at hx
      rw [k2 x hx.2.2, k1 x hx.2.1]; exact k0 x hx.1
  | Need.both _ _ _, Need.both _ _ _, _, _, Noun.atom _, hh, _, _ => hh.elim

/-! ## `+fork-sure` -/

omit [HoonMapKeys Map] in
open Compiler in
/-- **`+fork-sure` runs** (track M58: its exact end state, read off `forkNeedGo_run`): from any state, two copies of
the sure need with its looks, on the `2 |ned|` registers from `g.re` on, apart (`FR`); one label taken, and unless
dropping the join at `g.bo` (the need's registers as parameters, a hop to `o`) and the kids at `o0`, `o1` hopping to
it with the copies' registers.  Nothing else changes. -/
theorem forkSure_run (sur : Sure S) (o o0 o1 : Nat) (g : Gen Map) : ∃ n0 n1 : Need,
    (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some ((⟨n0, sur.lok⟩, ⟨n1, sur.lok⟩),
      { g with re := g.re + 2 * (flattenNeed sur.ned).length, bo := g.bo + 1, blocks := if g.drop then g.blocks else
        HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) o0
          ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩) o1 ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩ }) ∧
    NCopy sur.ned n0 ∧ NCopy sur.ned n1 ∧
    FR g.re (g.re + 2 * (flattenNeed sur.ned).length) (flattenNeed n0 ++ flattenNeed n1) := by
  obtain ⟨n0, n1, e, c0, c1, f⟩ := forkNeedGo_run sur.ned g
  refine ⟨n0, n1, ?_, c0, c1, f⟩
  simp only [forkSure, forkNeed, bind_apply, e, Option.bind_some]
  cases g.drop <;> simp [emit_apply, emir, Gen.emitted, pure_apply]

/-- **`+fork-sure` with three fresh labels**: `o0` and `o1` taken before,
the join at the next label (track M58: read off `forkSure_run`). -/
theorem forkSure_spec {sur : Sure S} {o : Nat} {g g' : Gen Map} {s0 s1 : Sure S}
    (h : forkSure sur o g.bo (g.bo + 1) { g with bo := g.bo + 2 } = some ((s0, s1), g')) (hd : g.drop = false) :
    s0.lok = sur.lok ∧ s1.lok = sur.lok ∧ NCopy sur.ned s0.ned ∧ NCopy sur.ned s1.ned ∧
    Distinct s0.ned ∧ Distinct s1.ned ∧ (∀ x, NMem s0.ned x → ¬ NMem s1.ned x) ∧
    (∀ x, NMem s0.ned x ∨ NMem s1.ned x → g.re ≤ x ∧ x < g'.re) ∧
    g.re ≤ g'.re ∧ g'.bo = g.bo + 3 ∧ g'.drop = g.drop ∧ g'.cond = g.cond ∧ g'.id = g.id ∧
    HoonMap.get g'.blocks g.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed s0.ned).map some, g.bo + 2⟩⟩ ∧
    HoonMap.get g'.blocks (g.bo + 1) = some ⟨[], [], Termin.hop ⟨(flattenNeed s1.ned).map some, g.bo + 2⟩⟩ ∧
    HoonMap.get g'.blocks (g.bo + 2) = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩ ∧
    ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  obtain ⟨n0, n1, e, c0, c1, f⟩ := forkSure_run sur o g.bo (g.bo + 1) { g with bo := g.bo + 2 }
  rw [e] at h; cases h
  obtain ⟨d0, d1, j01, r01⟩ := needs_of_FR f
  refine ⟨rfl, rfl, c0, c1, d0, d1, j01, r01, by simp, by simp, rfl, rfl, rfl, ?_, ?_, ?_, fun k hk => ?_⟩
  all_goals simp [hd, HoonMap.get_put]
  simp [show k ≠ g.bo + 1 by omega, show k ≠ g.bo by omega, show k ≠ g.bo + 2 by omega]

/-! ## The join -/

section Join
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ}

/-- **Entering a fork block with a copy of the need held** enters the
goal's block with the need held and the other registers unchanged. -/
theorem goJ_fork {o0 barg : Nat} {ned n : Need} {th : Jmp} (hth : th.args = [])
    (h0 : HoonMap.get c.blocks o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed n).map some, barg⟩⟩)
    (hb : HoonMap.get c.blocks barg = some ⟨flattenNeed ned, [], Termin.hop (jmp0 th.there)⟩)
    (hc : NCopy ned n) (hd : Distinct ned) (hj : ∀ x, NMem n x → ¬ NMem ned x)
    {R : Map (Option Noun)} {v : Noun} (hh : HoldsN n R v) (t : Trace) :
    ∃ R', HoldsN ned R' v ∧ (∀ x, ¬ NMem ned x → SkaModel.read x R' = SkaModel.read x R) ∧
      goJ lib O c gul st R t (jmp0 o0) = goJ lib O c gul st R' t th := by
  obtain ⟨R', e, h', k⟩ := evalPassLoop_copy ned n hc R v hh hd hj
  rcases th with ⟨targs, there⟩
  simp only at hth
  subst hth
  have ep : evalPass ((flattenNeed n).map some) (flattenNeed ned) R = some R' := by
    unfold evalPass
    rw [if_pos, e]
    simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro x hx
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hm
    exact hj x ((mem_flatten n x).mp hx) ((mem_flatten ned x).mp (by simpa using hm))
  refine ⟨R', h', k, ?_⟩
  rw [goJ_jmp0 _ _ _ _ h0, execBlob_hop]
  simp only [goJ, hb, Option.bind_some]
  rw [execBlob]
  split
  · rw [ep]
    exact execBlob_hop _ _ _
  · rename_i hn
    simp only [ne_eq, not_or, Decidable.not_not] at hn
    rw [hn.1] at ep
    simp only [evalPass, List.all_nil, if_true, evalPassLoop, hn.2] at ep
    cases ep
    rfl

end Join

/-! ## `+sect` when the branches made no proxy -/

/-- `g'` is `g` with the same blocks at every label. -/
def SameBlocks (g g' : Gen Map) : Prop :=
  g'.re = g.re ∧ g'.bo = g.bo ∧ g'.id = g.id ∧ g'.drop = g.drop ∧ g'.tags = g.tags ∧ g'.cond = g.cond ∧
    ∀ k, HoonMap.get g'.blocks k = HoonMap.get g.blocks k

theorem SameBlocks.trans {g0 g1 g2 : Gen Map} (a : SameBlocks g0 g1) (b : SameBlocks g1 g2) : SameBlocks g0 g2 :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,
    fun k => (b.2.2.2.2.2.2 k).trans (a.2.2.2.2.2.2 k)⟩

/-- **The threading of `+sect` puts every block back** when the branches
made no proxy (track M26: from `+sect`'s spec, `SectThr.nil`). -/
theorem sectThread_same {rid o0 o1 : Nat} {cnd : Map (Nat × List Nat)} {g g' : Gen Map} {u : Unit}
    (hc : g.cond = cnd) (h : sectThread rid o0 o1 cnd cnd g = some (u, g')) : SameBlocks g g' := by
  subst hc
  obtain ⟨b0, b1, bt, t0, t1, ths, d⟩ := sectThread_spec h
  obtain ⟨-, r, c, B⟩ := d.nil fun _ _ _ => not_sectSel_self
  exact ⟨r, d.bo, d.id, d.drop, d.tags, c, B⟩

end Comp
end SkaModel
end Formalization
