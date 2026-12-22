import lemmas.Total.GExtReg
import lemmas.Total.GAvStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The flag path of a deferred `%mean`, on block graphs (track TOT, run twenty-five, task 1)

`+soft-emit` of an open call of kind 2 (`softEmitMean`, `softFlag`) changes the view of the state in four steps,
each a `GExt` (`GExt.lean`):

1. `x1` (`joinExt`): the join block `N` behind `plain`;
2. `x2` (`regExt`): the chain of the tries (the labels of `gp` to `gL`) between the head block and the block of
   the bond; the registers of the needs of the tries move from the ops owed at the head to the parameters of the
   merge blocks;
3. `x3` (`regExt`): `last` tests the flag; the cold blocks (`fail0` and the walks, the labels of `gj` to `gW`)
   behind it, which end in the join block;
4. `x4` (`splitExt`): the epilogue tests the flag; its two copies.

The data is `MD` (the view `G0` before, the view `G4` behind, the two regions, the labels and registers); the
views between are `MD.G1`, `MD.G2`, `MD.G3`.  The local facts are `MeanCx D`.  The results: `MeanCx.view` (the
path clauses of `G4`) and `MeanCx.reach` (reach in `G4` between old labels is reach in `G0`).

The reach arguments use no rank: behind the chain the code goes to the block of the bond, `last`, `plain`, the
join block and what is reached from `out`, and none of that is a block of the call (`aft`, RN1's `K2OK.aftN`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Small facts on renamed blocks -/

theorem ren_jmp {u : Nat → Nat} {b0 : Blob} {j : Jmp} (hj : j ∈ getJmps (renBlob u b0).fin) :
    ∃ j0, j0 ∈ getJmps b0.fin ∧ j = renJmp u j0 := by
  have hj : j ∈ getJmps (renFin u b0.fin) := hj
  rw [getJmps_ren] at hj
  obtain ⟨j0, hj0, e⟩ := List.mem_map.1 hj
  exact ⟨j0, hj0, e.symm⟩

theorem ren_arg {u : Nat → Nat} {j0 : Jmp} {r : Nat} (hr : some r ∈ (renJmp u j0).args) :
    ∃ r0, some r0 ∈ j0.args ∧ u r0 = r := by
  have hr : some r ∈ j0.args.map (Option.map u) := hr
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hr
  cases a with
  | none => cases e
  | some r0 => exact ⟨r0, ha, by simpa using e⟩

theorem ren_def {u : Nat → Nat} {b0 : Blob} {r : Nat} (hr : r ∈ blockDefs b0) : u r ∈ blockDefs (renBlob u b0) := by
  rw [blockDefs_ren]
  exact List.mem_map.2 ⟨r, hr, rfl⟩

theorem ren_def_inv {u : Nat → Nat} {b0 : Blob} {r : Nat} (hr : r ∈ blockDefs (renBlob u b0)) :
    ∃ d, d ∈ blockDefs b0 ∧ u d = r := by
  rw [blockDefs_ren] at hr
  exact List.mem_map.1 hr

theorem par_defs {b : Blob} {r : Nat} (h : r ∈ b.par) : r ∈ blockDefs b := by
  show r ∈ b.par ++ b.body.filterMap aliasDst
  exact List.mem_append_left _ h

theorem body_defs {b : Blob} {r : Nat} (h : r ∈ b.body.filterMap aliasDst) : r ∈ blockDefs b := by
  show r ∈ b.par ++ b.body.filterMap aliasDst
  exact List.mem_append_right _ h

theorem arg_read {b : Blob} {j : Jmp} {r : Nat} (hj : j ∈ getJmps b.fin) (hr : some r ∈ j.args) :
    ReadAt b b.body.length r :=
  Or.inr ⟨rfl, jmpRegs_finRegs hj r (List.mem_filterMap.2 ⟨some r, hr, rfl⟩)⟩

theorem imm_reads (a : Noun) (d r : Nat) : r ∉ aliasReads (Pole.imm a d) := by
  simp [aliasReads, aliasDst, poleRegs]

/-! ## The data and the views between -/

/-- **The data of the flag path of a deferred `%mean`** (see the head of the file). -/
structure MD where
  G0 : BG
  G4 : BG
  u : Nat → Nat
  gj : Comp.Gen TM
  gW : Comp.Gen TM
  gp : Comp.Gen TM
  gL : Comp.Gen TM
  lo3 : Nat → Nat
  lo2 : Nat → Nat
  Tm : Nat → Nat → Prop
  B : Nat
  head : Nat
  o : Nat
  last : Nat
  plain : Nat
  out : Nat
  ep : Nat
  N : Nat
  fail : Nat
  first : Nat
  M : Nat
  f : Nat
  rub : Nat
  opsR : List Pole
  XR : List Pole
  boR : List Pole
  ebR : List Pole
  hmp : Pole
  hme : Pole
  hde : Pole
  efin : Termin
  Lt : List (Nat × Nat × Need)
  F : List Nat
  Sx : Nat → Prop
  Sa : Nat → Prop

/-- The view behind the join block. -/
def MD.G1 (D : MD) : BG := fun x => if x = D.plain ∨ x = D.N then D.G4 x else D.G0 x

/-- The view behind the chain of the tries. -/
def MD.G2 (D : MD) : BG := fun x => if x = D.head ∨ (D.gp.bo ≤ x ∧ x < D.gL.bo) then D.G4 x else D.G1 x

/-- The view behind the cold blocks. -/
def MD.G3 (D : MD) : BG := fun x => if x = D.last ∨ (D.gj.bo ≤ x ∧ x < D.gW.bo) then D.G4 x else D.G2 x

/-- The head block before the chain and behind it. -/
def MD.bh (D : MD) : Blob := ⟨[], D.opsR ++ D.XR, Termin.hop ⟨[], D.o⟩⟩
def MD.bh' (D : MD) : Blob := ⟨[], D.opsR ++ [Pole.imm (A 0) D.gW.re], Termin.hop ⟨[], D.first⟩⟩

/-- `last` before the cold blocks and behind them. -/
def MD.bl (D : MD) : Blob := ⟨[], [], Termin.hop ⟨[], D.plain⟩⟩
def MD.bl' (D : MD) : Blob := ⟨[], [], Termin.brz D.f ⟨[], D.plain⟩ ⟨[], D.fail⟩⟩

/-- What is available behind the head block, and at a block of the chain. -/
def MD.AvC2 (D : MD) (r : Nat) : Prop := avOf D.G1 0 D.head r ∨ r ∈ blockDefs D.bh'
def MD.A22 (D : MD) (x r : Nat) : Prop := AvR D.G2 D.gL.bo D.lo2 D.AvC2 x r ∨ D.Tm x r

/-- **The local facts of the flag path** (see the head of the file). -/
structure MeanCx (D : MD) : Prop where
  inv0 : GInv (fun _ => False) D.G0 0
  /-- the labels -/
  pos : D.plain + 2 = D.o ∧ D.last + 1 = D.o ∧ D.head = D.o + 1
  epl : D.ep < D.plain
  hN : D.head < D.N
  hjb : D.gj.bo = D.N + 1
  hpb : D.gp.bo = D.gW.bo
  /-- the view before -/
  h0h : D.G0 D.head = some ⟨[], D.opsR ++ D.XR, Termin.hop ⟨[], D.o⟩⟩
  h0o : D.G0 D.o = some ⟨[], D.boR, Termin.hop ⟨[], D.last⟩⟩
  h0l : D.G0 D.last = some ⟨[], [], Termin.hop ⟨[], D.plain⟩⟩
  h0p : D.G0 D.plain = some ⟨[], [D.hmp], Termin.hop ⟨[], D.out⟩⟩
  h0e : D.G0 D.ep = some ⟨[], D.ebR ++ [D.hme], D.efin⟩
  predO : ∀ x b j, D.G0 x = some b → j ∈ getJmps b.fin → j.there = D.o → x = D.head
  predL : ∀ x b j, D.G0 x = some b → j ∈ getJmps b.fin → j.there = D.last → x = D.o
  predP : ∀ x b j, D.G0 x = some b → j ∈ getJmps b.fin → j.there = D.plain → x = D.last
  closed0 : ∀ x b j, D.G0 x = some b → j ∈ getJmps b.fin → j.there < D.N
  fresh0 : ∀ x, D.N ≤ x → D.G0 x = none
  aft : ∀ x, GFrom D.G0 D.out x → x ≠ D.head ∧ x ≠ D.last ∧ x ≠ D.plain ∧ x ≠ D.o
  dom0 : GDom D.G0 0 D.o D.ep
  reg0 : ∀ k b, D.G0 k = some b → (∀ r ∈ blockDefs b, r < D.B) ∧ ∀ i r, ReadAt b i r → r < D.B
  /-- the view behind -/
  h4p : D.G4 D.plain = some ⟨[], [D.hmp], Termin.hop ⟨[none], D.N⟩⟩
  h4J : D.G4 D.N = some ⟨[D.M], [], Termin.hop ⟨[], D.out⟩⟩
  h4h : D.G4 D.head = some ⟨[], D.opsR ++ [Pole.imm (A 0) D.gW.re], Termin.hop ⟨[], D.first⟩⟩
  h4c : ∀ x, D.gp.bo ≤ x → x < D.gL.bo → D.G4 x = (HoonMap.get D.gL.blocks x).map (renBlob D.u)
  h4l : D.G4 D.last = some ⟨[], [], Termin.brz D.f ⟨[], D.plain⟩ ⟨[], D.fail⟩⟩
  h4w : ∀ x, D.gj.bo ≤ x → x < D.gW.bo → D.G4 x = (HoonMap.get D.gW.blocks x).map (renBlob D.u)
  h4e : D.G4 D.ep = some ⟨[], D.ebR, Termin.brz D.f ⟨[], D.gL.bo⟩ ⟨[], D.gL.bo + 1⟩⟩
  h4a : D.G4 D.gL.bo = some ⟨[], [D.hme], D.efin⟩
  h4b : D.G4 (D.gL.bo + 1) = some ⟨[], [D.hde], D.efin⟩
  h4o : ∀ x, x ≠ D.plain → x ≠ D.N → x ≠ D.head → ¬ (D.gp.bo ≤ x ∧ x < D.gL.bo) → x ≠ D.last →
    ¬ (D.gj.bo ≤ x ∧ x < D.gW.bo) → x ≠ D.ep → x ≠ D.gL.bo → x ≠ D.gL.bo + 1 → D.G4 x = D.G0 x
  /-- the three ops of the deferred frame -/
  hmpD : aliasDst D.hmp = none
  hmeD : aliasDst D.hme = none
  hdeD : aliasDst D.hde = none
  hdeR : ∀ r ∈ aliasReads D.hde, r = D.M
  /-- the registers -/
  hBM : D.B ≤ D.M
  hjre : D.gj.re = D.M + 1
  hF : ∀ x ∈ D.F, D.gW.re < x ∧ x < D.gp.re
  hpre : D.gW.re < D.gp.re
  ufix : ∀ r, D.B ≤ r → D.u r = r
  /-- the tries -/
  hMv : ∀ r, r ∈ D.XR.filterMap aliasDst ↔ ∃ t ∈ D.Lt, r ∈ flattenNeed t.2.2
  mvB : ∀ r ∈ D.XR.filterMap aliasDst, r < D.B ∧ D.u r = r
  ts0 : ∀ t ∈ D.Lt, D.u t.2.1 < D.B ∧
    (GFrom D.G0 0 D.head → avOf D.G0 0 D.head (D.u t.2.1) ∨ D.u t.2.1 ∈ D.opsR.filterMap aliasDst)
  arg0 : ∀ y b j r, D.G0 y = some b → j ∈ getJmps b.fin → some r ∈ j.args → r ∉ D.XR.filterMap aliasDst
  /-- the chain -/
  R2 : Reg 0 D.gp.bo D.gp D.gL D.lo2 (fun t => t = D.o ∨ D.gp.bo ≤ t)
    (fun x r => (∃ t ∈ D.Lt, r = t.2.1) ∨ r = D.gW.re ∨ D.Tm x r) (fun r => r = D.gW.re ∨ r ∈ D.F)
    (fun r => (∃ t ∈ D.Lt, r ∈ flattenNeed t.2.2) ∨ r ∈ D.F ∨ (D.gp.re ≤ r ∧ r < D.gL.re))
  hfirst : D.first + 1 = D.gL.bo ∧ D.gp.bo < D.gL.bo
  e2 : ∃ pn, HoonMap.get D.gL.blocks D.gp.bo = some ⟨pn ++ [D.f], [], Termin.hop (jmp0 D.o)⟩
  fF : D.f ∈ D.F
  e3 : ∀ x b r, D.gp.bo ≤ x → HoonMap.get D.gL.blocks x = some b → r ∈ b.par →
    ((∃ t ∈ D.Lt, r ∈ flattenNeed t.2.2) ∨ r ∈ D.F) ∧ D.lo2 x = D.gp.bo
  e4 : ∀ t ∈ D.Lt, ∀ r ∈ flattenNeed t.2.2,
    ∃ x b, D.gp.bo ≤ x ∧ HoonMap.get D.gL.blocks x = some b ∧ r ∈ b.par ∧ D.lo2 x = D.gp.bo
  e6 : ∀ x b j, D.gp.bo ≤ x → HoonMap.get D.gL.blocks x = some b → j ∈ getJmps b.fin → j.there < D.gp.bo →
    x = D.gp.bo ∧ j.there = D.o
  e7 : ∀ x b j r, D.gp.bo ≤ x → HoonMap.get D.gL.blocks x = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    (D.gp.re ≤ r ∧ r < D.gL.re) ∨ r = D.gW.re ∨
      (r ∈ D.F ∧ ∀ z bz, D.gp.bo ≤ z → HoonMap.get D.gL.blocks z = some bz → r ∈ bz.par → x < z)
  t1 : ∀ x r, D.Tm x r → D.gp.bo ≤ x ∧ x + 1 < D.gL.bo ∧ D.gp.re ≤ r ∧ r < D.gL.re
  t2 : ∀ x b j r, D.gp.bo ≤ x → HoonMap.get D.gL.blocks x = some b → j ∈ getJmps b.fin → D.Tm j.there r →
    r ∈ blockDefs b ∨ ∃ y b', x < y ∧ D.lo2 y ≤ x ∧ HoonMap.get D.gL.blocks y = some b' ∧ r ∈ blockDefs b'
  t3 : ∀ x r, D.Tm x r → ∃ y b', D.gp.bo ≤ y ∧ HoonMap.get D.gL.blocks y = some b' ∧ r ∈ blockDefs b'
  /-- the cold blocks -/
  R3 : Reg D.B (D.N + 1) D.gj D.gW D.lo3 (fun t => D.N ≤ t) (fun _ r => D.Sx r) (fun r => D.Sa r ∨ r = D.rub)
    (fun r => (D.B ≤ r ∧ r < D.M) ∨ (D.gj.re ≤ r ∧ r < D.gW.re))
  hfail : D.fail + 1 = D.gW.bo ∧ D.N + 1 ≤ D.fail
  c3f0 : ∃ kon, HoonMap.get D.gW.blocks (D.N + 1) = some ⟨[], kon, Termin.hop ⟨[some D.rub], D.N⟩⟩
  c3exit : ∀ x b j, D.N + 1 ≤ x → HoonMap.get D.gW.blocks x = some b → j ∈ getJmps b.fin → j.there = D.N →
    x = D.N + 1
  c3arg : ∀ x b j r, D.N + 2 ≤ x → HoonMap.get D.gW.blocks x = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    D.Sa r ∨ (D.B ≤ r ∧ ∃ y b', D.N + 2 ≤ y ∧ HoonMap.get D.gW.blocks y = some b' ∧
      r ∈ b'.body.filterMap aliasDst)
  sx0 : ∀ r, D.Sx r → GFrom D.G0 0 D.last → avOf D.G0 0 D.last (D.u r)
  saB : ∀ r, D.Sa r → D.u r < D.B
  saPar : ∀ r, D.Sa r → ∀ z bz, GFrom D.G0 D.out z → D.G0 z = some bz → D.u r ∉ bz.par
  rubM : D.u D.rub < D.M
  rubPar : ∀ z bz, GFrom D.G0 D.out z → D.G0 z = some bz → D.u D.rub ∉ bz.par

section mean

variable {D : MD}

theorem MD.g1_old {x : Nat} (h1 : x ≠ D.plain) (h2 : x ≠ D.N) : D.G1 x = D.G0 x := by
  show (if x = D.plain ∨ x = D.N then D.G4 x else D.G0 x) = _
  rw [if_neg (fun h => h.elim h1 h2)]

theorem MD.g2_old {x : Nat} (h1 : x ≠ D.head) (h2 : ¬ (D.gp.bo ≤ x ∧ x < D.gL.bo)) : D.G2 x = D.G1 x := by
  show (if x = D.head ∨ (D.gp.bo ≤ x ∧ x < D.gL.bo) then D.G4 x else D.G1 x) = _
  rw [if_neg (fun h => h.elim h1 h2)]

theorem MD.g3_old {x : Nat} (h1 : x ≠ D.last) (h2 : ¬ (D.gj.bo ≤ x ∧ x < D.gW.bo)) : D.G3 x = D.G2 x := by
  show (if x = D.last ∨ (D.gj.bo ≤ x ∧ x < D.gW.bo) then D.G4 x else D.G2 x) = _
  rw [if_neg (fun h => h.elim h1 h2)]

/-- The labels, for `omega`. -/
theorem MeanCx.lbl (C : MeanCx D) : D.plain + 2 = D.o ∧ D.last + 1 = D.o ∧ D.head = D.o + 1 ∧ D.ep < D.plain ∧
    D.head < D.N ∧ D.gj.bo = D.N + 1 ∧ D.gp.bo = D.gW.bo ∧ D.gj.bo ≤ D.gW.bo ∧ D.gp.bo < D.gL.bo ∧
    D.first + 1 = D.gL.bo ∧ D.fail + 1 = D.gW.bo ∧ D.N + 1 ≤ D.fail ∧ D.out < D.N :=
  ⟨C.pos.1, C.pos.2.1, C.pos.2.2, C.epl, C.hN, C.hjb, C.hpb, C.R3.bo, C.hfirst.2, C.hfirst.1, C.hfail.1,
    C.hfail.2, C.closed0 D.plain _ ⟨[], D.out⟩ C.h0p (hop_mem_jmps _)⟩

/-- The registers, for `omega`. -/
theorem MeanCx.rg (C : MeanCx D) : D.B ≤ D.M ∧ D.gj.re = D.M + 1 ∧ D.gj.re ≤ D.gW.re ∧ D.gW.re < D.gp.re ∧
    D.gp.re ≤ D.gL.re :=
  ⟨C.hBM, C.hjre, C.R3.re, C.hpre, C.R2.re⟩

/-! ## Step 1: the join block -/

theorem MeanCx.g1_p (C : MeanCx D) : D.G1 D.plain = some ⟨[], [D.hmp], Termin.hop ⟨[none], D.N⟩⟩ := by
  show (if D.plain = D.plain ∨ D.plain = D.N then D.G4 D.plain else D.G0 D.plain) = _
  rw [if_pos (Or.inl rfl)]
  exact C.h4p

theorem MeanCx.g1_J (C : MeanCx D) : D.G1 D.N = some ⟨[D.M], [], Termin.hop ⟨[], D.out⟩⟩ := by
  show (if D.N = D.plain ∨ D.N = D.N then D.G4 D.N else D.G0 D.N) = _
  rw [if_pos (Or.inr rfl)]
  exact C.h4J

theorem MeanCx.x1 (C : MeanCx D) : GExt D.G0 D.G1 (· = D.N) (homeOf (· = D.N) D.plain)
    (fun _ r => avOf D.G0 0 D.plain r ∨ r ∈ [D.hmp].filterMap aliasDst) (fun _ => False) := by
  obtain ⟨l1, l2, l3, l4, l5, _⟩ := C.lbl
  obtain ⟨r1, r2, r3, _⟩ := C.rg
  refine joinExt C.inv0 C.h0p (C.fresh0 _ (Nat.le_refl _)) (by omega)
    (fun x b j hb hj h => by have := C.closed0 x b j hb hj; omega) ?_ ?_ C.g1_p C.g1_J
    (fun x h1 h2 => MD.g1_old h1 h2)
  · rintro ⟨k, b, hb, hr⟩
    have := (C.reg0 k b hb).1 _ hr
    omega
  · rintro ⟨k, b, i, hb, hr⟩
    have := (C.reg0 k b hb).2 i _ hr
    omega

theorem MeanCx.g1_cases (C : MeanCx D) {x : Nat} {b : Blob} (h : D.G1 x = some b) :
    (x = D.plain ∧ b = ⟨[], [D.hmp], Termin.hop ⟨[none], D.N⟩⟩) ∨
    (x = D.N ∧ b = ⟨[D.M], [], Termin.hop ⟨[], D.out⟩⟩) ∨
    (x ≠ D.plain ∧ x ≠ D.N ∧ D.G0 x = some b) := by
  by_cases h1 : x = D.plain
  · rw [h1, C.g1_p] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · by_cases h2 : x = D.N
    · rw [h2, C.g1_J] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [MD.g1_old h1 h2] at h
      exact Or.inr (Or.inr ⟨h1, h2, h⟩)

/-- The jumps of the view behind the join block. -/
theorem MeanCx.g1_jmp (C : MeanCx D) {x : Nat} {b : Blob} {j : Jmp} (h : D.G1 x = some b)
    (hj : j ∈ getJmps b.fin) :
    (x = D.plain ∧ j = ⟨[none], D.N⟩) ∨ (x = D.N ∧ j = ⟨[], D.out⟩) ∨
      (x ≠ D.plain ∧ x ≠ D.N ∧ D.G0 x = some b) := by
  rcases C.g1_cases h with ⟨c1, c2⟩ | ⟨c1, c2⟩ | c
  · rw [c2] at hj
    exact Or.inl ⟨c1, hop_jmp hj⟩
  · rw [c2] at hj
    exact Or.inr (Or.inl ⟨c1, hop_jmp hj⟩)
  · exact Or.inr (Or.inr c)

/-- The registers of the view behind the join block. -/
theorem MeanCx.g1_reg (C : MeanCx D) {k : Nat} {b : Blob} (h : D.G1 k = some b) :
    (∀ r ∈ blockDefs b, r < D.B ∨ r = D.M) ∧ ∀ i r, ReadAt b i r → r < D.B := by
  rcases C.g1_cases h with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨_, _, c⟩
  · subst c2
    refine ⟨fun r hr => ?_, fun i r hr => (C.reg0 _ _ C.h0p).2 i r (readAt_hopNone hr)⟩
    have hr : r ∈ ([] : List Nat) ++ [D.hmp].filterMap aliasDst := hr
    simp [C.hmpD] at hr
  · subst c2
    refine ⟨fun r hr => ?_, fun i r hr => ?_⟩
    · have hr : r ∈ [D.M] ++ ([] : List Pole).filterMap aliasDst := hr
      simp at hr
      exact Or.inr hr
    · rcases readAt_inv hr with ⟨op, hop, _⟩ | ⟨_, hf⟩
      · simp at hop
      · simp [finRegs, jmpRegs] at hf
  · exact ⟨fun r hr => Or.inl ((C.reg0 k b c).1 r hr), (C.reg0 k b c).2⟩

/-! ## Step 2: the chain of the tries -/

theorem MeanCx.g1_h (C : MeanCx D) : D.G1 D.head = some D.bh := by
  obtain ⟨l1, l2, l3, l4, l5, _⟩ := C.lbl
  rw [MD.g1_old (by omega) (by omega)]
  exact C.h0h

theorem MeanCx.g2_h (C : MeanCx D) : D.G2 D.head = some D.bh' := by
  show (if D.head = D.head ∨ (D.gp.bo ≤ D.head ∧ D.head < D.gL.bo) then D.G4 D.head else D.G1 D.head) = _
  rw [if_pos (Or.inl rfl)]
  exact C.h4h

theorem MeanCx.g2_new (C : MeanCx D) {x : Nat} (h1 : D.gp.bo ≤ x) (h2 : x < D.gL.bo) :
    D.G2 x = (HoonMap.get D.gL.blocks x).map (renBlob D.u) := by
  show (if x = D.head ∨ (D.gp.bo ≤ x ∧ x < D.gL.bo) then D.G4 x else D.G1 x) = _
  rw [if_pos (Or.inr ⟨h1, h2⟩)]
  exact C.h4c x h1 h2

theorem MeanCx.g2_newB (C : MeanCx D) {x : Nat} {b0 : Blob} (h1 : D.gp.bo ≤ x)
    (hb : HoonMap.get D.gL.blocks x = some b0) : D.G2 x = some (renBlob D.u b0) := by
  rw [C.g2_new h1 (C.R2.lab x b0 hb), hb]
  rfl

theorem MeanCx.g2_cases (C : MeanCx D) {x : Nat} {b : Blob} (h : D.G2 x = some b) :
    (x = D.head ∧ b = D.bh') ∨
    ((D.gp.bo ≤ x ∧ x < D.gL.bo) ∧ ∃ b0, HoonMap.get D.gL.blocks x = some b0 ∧ b = renBlob D.u b0) ∨
    (x ≠ D.head ∧ ¬ (D.gp.bo ≤ x ∧ x < D.gL.bo) ∧ D.G1 x = some b) := by
  by_cases h1 : x = D.head
  · rw [h1, C.g2_h] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · by_cases h2 : D.gp.bo ≤ x ∧ x < D.gL.bo
    · rw [C.g2_new h2.1 h2.2] at h
      cases hg : HoonMap.get D.gL.blocks x with
      | none => rw [hg] at h; cases h
      | some b0 =>
        rw [hg] at h
        exact Or.inr (Or.inl ⟨h2, b0, rfl, (Option.some.inj h).symm⟩)
    · rw [MD.g2_old h1 h2] at h
      exact Or.inr (Or.inr ⟨h1, h2, h⟩)

/-- The definitions of the head block before the chain. -/
theorem MD.bh_defs {r : Nat} (h : r ∈ blockDefs D.bh) :
    r ∈ D.opsR.filterMap aliasDst ∨ r ∈ D.XR.filterMap aliasDst := by
  have h : r ∈ ([] : List Nat) ++ (D.opsR ++ D.XR).filterMap aliasDst := h
  rw [List.nil_append, List.filterMap_append] at h
  exact List.mem_append.1 h

theorem MD.bh'_defs {r : Nat} (h : r ∈ blockDefs D.bh') : r ∈ D.opsR.filterMap aliasDst ∨ r = D.gW.re := by
  have h : r ∈ ([] : List Nat) ++ (D.opsR ++ [Pole.imm (A 0) D.gW.re]).filterMap aliasDst := h
  rw [List.nil_append, List.filterMap_append] at h
  rcases List.mem_append.1 h with c | c
  · exact Or.inl c
  · have c : r ∈ [D.gW.re] := c
    exact Or.inr (List.mem_singleton.1 c)

theorem MD.bh'_ops {r : Nat} (h : r ∈ D.opsR.filterMap aliasDst) : r ∈ blockDefs D.bh' := by
  show r ∈ ([] : List Nat) ++ (D.opsR ++ [Pole.imm (A 0) D.gW.re]).filterMap aliasDst
  rw [List.nil_append, List.filterMap_append]
  exact List.mem_append_left _ h

theorem MD.bh'_imm : D.gW.re ∈ blockDefs D.bh' := by
  show D.gW.re ∈ ([] : List Nat) ++ (D.opsR ++ [Pole.imm (A 0) D.gW.re]).filterMap aliasDst
  rw [List.nil_append, List.filterMap_append]
  exact List.mem_append_right _ (by show D.gW.re ∈ [D.gW.re]; exact List.mem_cons_self)

/-- A register of the need of a try is a parameter of a merge block. -/
theorem MeanCx.mv_par (C : MeanCx D) {r : Nat} (h : r ∈ D.XR.filterMap aliasDst) :
    ∃ y b', D.gp.bo ≤ y ∧ HoonMap.get D.gL.blocks y = some b' ∧ r ∈ b'.par ∧ D.lo2 y = D.gp.bo ∧
      D.G2 y = some (renBlob D.u b') ∧ r ∈ blockDefs (renBlob D.u b') := by
  obtain ⟨t, ht, hr⟩ := (C.hMv r).1 h
  obtain ⟨y, b', hy, hb', hp, hlo⟩ := C.e4 t ht r hr
  refine ⟨y, b', hy, hb', hp, hlo, C.g2_newB hy hb', ?_⟩
  have := ren_def (u := D.u) (par_defs hp)
  rw [(C.mvB r h).2] at this
  exact this

/-- A definition before the chain is one behind it. -/
theorem MeanCx.keep2 (C : MeanCx D) {r : Nat} (h : GDefd D.G1 r) : GDefd D.G2 r := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _⟩ := C.lbl
  obtain ⟨k, b, hb, hr⟩ := h
  by_cases hk : k = D.head
  · rw [hk, C.g1_h] at hb
    cases hb
    rcases MD.bh_defs hr with c | c
    · exact ⟨D.head, _, C.g2_h, MD.bh'_ops c⟩
    · obtain ⟨y, b', _, _, _, _, hy, hd⟩ := C.mv_par c
      exact ⟨y, _, hy, hd⟩
  · have hkN : ¬ (D.gp.bo ≤ k ∧ k < D.gL.bo) := by
      intro hkN
      rw [MD.g1_old (by omega) (by omega), C.fresh0 k (by omega)] at hb
      cases hb
    exact ⟨k, b, by rw [MD.g2_old hk hkN]; exact hb, hr⟩

/-- The registers of the chain: a definition, and a read. -/
theorem MeanCx.chain_def (C : MeanCx D) {x : Nat} {b0 : Blob} {d : Nat} (hx : D.gp.bo ≤ x)
    (hb : HoonMap.get D.gL.blocks x = some b0) (hd : d ∈ blockDefs b0) :
    D.u d = d ∧ ((d ∈ D.XR.filterMap aliasDst ∧ d < D.B) ∨ D.gW.re < d) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := C.rg
  rcases C.R2.defs x b0 d hx hb hd with c | c | c
  · have hm := (C.hMv d).2 c
    exact ⟨(C.mvB d hm).2, Or.inl ⟨hm, (C.mvB d hm).1⟩⟩
  · have := (C.hF d c).1
    exact ⟨C.ufix d (by omega), Or.inr this⟩
  · exact ⟨C.ufix d (by omega), Or.inr (by omega)⟩

theorem MeanCx.chain_read (C : MeanCx D) {x : Nat} {b0 : Blob} {i r : Nat} (hx : D.gp.bo ≤ x)
    (hb : HoonMap.get D.gL.blocks x = some b0) (hr : ReadAt (renBlob D.u b0) i r) : r < D.B ∨ D.gW.re ≤ r := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := C.rg
  obtain ⟨r0, hr0, e⟩ := readAt_renU D.u hr
  have dd : ∀ y b', D.gp.bo ≤ y → HoonMap.get D.gL.blocks y = some b' → r0 ∈ blockDefs b' →
      r < D.B ∨ D.gW.re ≤ r := by
    intro y b' hy hb' hd
    obtain ⟨e1, e2⟩ := C.chain_def hy hb' hd
    rw [e, e1]
    rcases e2 with c | c
    · exact Or.inl c.2
    · exact Or.inr (by omega)
  rcases C.R2.read x b0 i r0 hx hb hr0 with c | c | c | ⟨y, b', hy, _, hb', hd⟩
  · exact dd x b0 hx hb (par_defs c)
  · exact dd x b0 hx hb (body_defs (List.mem_filterMap.2 (by
      obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
      exact ⟨op, List.mem_of_mem_take hop, hd⟩)))
  · rcases c with ⟨t, ht, e1⟩ | e1 | e1
    · rw [e, e1]
      exact Or.inl (C.ts0 t ht).1
    · rw [e, e1, C.ufix _ (by omega)]
      exact Or.inr (Nat.le_refl _)
    · have := C.t1 x r0 e1
      rw [e, C.ufix _ (by omega)]
      exact Or.inr (by omega)
  · exact dd y b' (by omega) hb' hd

/-- Behind a block of the chain below `y` the code stays below `y` in the chain, or is at the block of the bond,
`last`, `plain`, the join block, or a block reached from `out` before. -/
def MD.Q2 (D : MD) (y t : Nat) : Prop :=
  (D.gp.bo ≤ t ∧ t < y) ∨ t = D.o ∨ t = D.last ∨ t = D.plain ∨ t = D.N ∨ GFrom D.G0 D.out t

theorem MeanCx.g2_aft (C : MeanCx D) {t : Nat} (h : GFrom D.G0 D.out t) : D.G2 t = D.G0 t := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨a1, a2, a3, a4⟩ := C.aft t h
  have htN : t < D.N := by
    rcases gFrom_last h with c | ⟨y, b, j, _, hb, hj, e⟩
    · omega
    · have := C.closed0 y b j hb hj
      omega
  rw [MD.g2_old a1 (by omega), MD.g1_old a3 (by omega)]

theorem MeanCx.reach2 (C : MeanCx D) {y : Nat} (hy : y ≤ D.gL.bo) {t z : Nat} (h : GFrom D.G2 t z) :
    D.Q2 y t → D.Q2 y z := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  induction h with
  | refl x => exact fun h => h
  | @step x z b j hb hj _ ih =>
    intro hq
    refine ih ?_
    rcases hq with c | c | c | c | c | c
    · rw [C.g2_new c.1 (by omega)] at hb
      cases hg : HoonMap.get D.gL.blocks x with
      | none => rw [hg] at hb; cases hb
      | some b0 =>
        rw [hg] at hb
        cases hb
        obtain ⟨j0, hj0, e⟩ := ren_jmp hj
        subst e
        obtain ⟨j1, j2, _⟩ := C.R2.jmp x b0 j0 c.1 hg hj0
        rcases j2 with j2 | j2
        · exact Or.inr (Or.inl j2)
        · exact Or.inl ⟨j2, by show j0.there < y; omega⟩
    · rw [c, MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega), C.h0o] at hb
      cases hb
      rw [hop_jmp hj]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [c, MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega), C.h0l] at hb
      cases hb
      rw [hop_jmp hj]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [c, MD.g2_old (by omega) (by omega), C.g1_p] at hb
      cases hb
      rw [hop_jmp hj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [c, MD.g2_old (by omega) (by omega), C.g1_J] at hb
      cases hb
      rw [hop_jmp hj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (GFrom.refl _)))))
    · rw [C.g2_aft c] at hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (c.snoc hb hj)))))

set_option maxHeartbeats 1600000 in
theorem MeanCx.x2 (C : MeanCx D) :
    GExt D.G1 D.G2 (fun x => D.gp.bo ≤ x ∧ x < D.gL.bo) (homeOf (fun x => D.gp.bo ≤ x ∧ x < D.gL.bo) D.head)
      D.A22 (fun r => r ∈ D.XR.filterMap aliasDst) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨r1, r2, r3, r4, r5⟩ := C.rg
  have I1 := gInv_ext C.x1 C.inv0
  have AV1 := av_of_first I1.gFirst
  have hN1 : ¬ (D.head = D.N) := by omega
  -- a register above the old ones is fresh before the chain
  have frs : ∀ r, D.gW.re ≤ r → ¬ GDefd D.G1 r ∧ ¬ GRead D.G1 r := by
    intro r hr
    constructor
    · rintro ⟨k, b, hb, hd⟩
      have := (C.g1_reg hb).1 r hd
      omega
    · rintro ⟨k, b, i, hb, hd⟩
      have := (C.g1_reg hb).2 i r hd
      omega
  -- the ops of the head block
  have opL : ∀ i op, D.bh'.body[i]? = some op → (i < D.opsR.length ∧ D.opsR[i]? = some op) ∨
      (i = D.opsR.length ∧ op = Pole.imm (A 0) D.gW.re) := by
    intro i op hop
    have hop : (D.opsR ++ [Pole.imm (A 0) D.gW.re])[i]? = some op := hop
    by_cases hi : i < D.opsR.length
    · rw [List.getElem?_append_left hi] at hop
      exact Or.inl ⟨hi, hop⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hop
      cases hk : i - D.opsR.length with
      | zero =>
        rw [hk] at hop
        exact Or.inr ⟨by omega, (Option.some.inj hop).symm⟩
      | succ k => rw [hk] at hop; cases hop
  have opO : ∀ i op, i < D.opsR.length → D.opsR[i]? = some op → D.bh.body[i]? = some op := by
    intro i op hi hop
    show (D.opsR ++ D.XR)[i]? = some op
    rw [List.getElem?_append_left hi]
    exact hop
  have tk : ∀ i, i ≤ D.opsR.length → D.bh.body.take i = D.bh'.body.take i := by
    intro i hi
    show (D.opsR ++ D.XR).take i = (D.opsR ++ [Pole.imm (A 0) D.gW.re]).take i
    rw [List.take_append_of_le_length hi, List.take_append_of_le_length hi]
  refine regExt (G := D.G1) (G' := D.G2) (c := D.head) (hm := D.head) (bc := D.bh) (bc' := D.bh') (u := D.u)
    (Ex := D.Tm) (AvC := D.AvC2) (Mv := fun r => r ∈ D.XR.filterMap aliasDst)
    C.R2 (fun x h1 h2 => C.g2_new h1 h2) (by omega) ?fresh ?closed (by omega) C.g1_h C.g2_h
    (fun x h1 h2 => MD.g2_old h2 h1) rfl ?cedgeN ?cedgeO ?hT ?cRead ?cDef ?cJ (fun r h _ => h) ?eNO
    (fun x r h => by have := C.t1 x r h; omega) ?hExN ?hDf ?hS
    (fun r hr => C.keep2 ⟨D.head, _, C.g1_h, hr⟩) ?mvDefd ?mvGone ?cFr ?nPar ?nArg
  case fresh =>
    intro x h1 h2
    rw [MD.g1_old (by omega) (by omega)]
    exact C.fresh0 x (by omega)
  case closed =>
    intro x b j hb hj
    rcases C.g1_jmp hb hj with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, c⟩
    · rw [c]; show ¬ (D.gp.bo ≤ D.N ∧ _); omega
    · rw [c]; show ¬ (D.gp.bo ≤ D.out ∧ _); omega
    · have := C.closed0 x b j c hj
      omega
  case cedgeN =>
    intro j hj _
    have := hop_jmp hj
    subst this
    exact ⟨Or.inl rfl, l10⟩
  case cedgeO =>
    intro j hj hn
    have := hop_jmp hj
    subst this
    exact absurd (show D.gp.bo ≤ D.first ∧ D.first < D.gL.bo from ⟨by omega, by omega⟩) hn
  case hT =>
    intro t ht
    rcases ht with c | c
    · exact Or.inr ⟨_, ⟨[], D.o⟩, C.g1_h, hop_mem_jmps _, c.symm⟩
    · exact Or.inl c
  case cRead =>
    intro i r hr
    rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨_, hf⟩
    · rcases opL i op hop with ⟨hi, c⟩ | ⟨_, c⟩
      · refine Or.inr (Or.inr ⟨i, readAt_body (opO i op hi c) hrr, fun d hd => ?_⟩)
        rw [← tk i (Nat.le_of_lt hi)]
        exact hd
      · rw [c] at hrr
        exact absurd hrr (imm_reads _ _ _)
    · have hf : r ∈ finRegs (Termin.hop ⟨[], D.first⟩) := hf
      simp [finRegs, jmpRegs] at hf
  case cDef =>
    intro i op r hop hd
    rcases opL i op hop with ⟨hi, c⟩ | ⟨_, c⟩
    · exact Or.inl (opO i op hi c)
    · rw [c] at hd
      have hd : some D.gW.re = some r := hd
      rw [← Option.some.inj hd]
      exact Or.inr (frs _ (Nat.le_refl _))
  case cJ =>
    intro j r hj hr
    have := hop_jmp hj
    subst this
    cases hr
  case eNO =>
    intro x b j r hx hb hj hjn hh hav
    rw [C.g2_new hx.1 hx.2] at hb
    cases hg : HoonMap.get D.gL.blocks x with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      cases hb
      obtain ⟨j0, hj0, e⟩ := ren_jmp hj
      subst e
      obtain ⟨j1, _, _⟩ := C.R2.jmp x b0 j0 hx.1 hg hj0
      have hjn : ¬ (D.gp.bo ≤ j0.there ∧ j0.there < D.gL.bo) := hjn
      obtain ⟨ex, ej⟩ := C.e6 x b0 j0 hx.1 hg hj0 (by omega)
      have hav : avOf D.G1 0 D.o r := by rw [← ej]; exact hav
      rcases AV1.edge D.head _ ⟨[], D.o⟩ hh C.g1_h (hop_mem_jmps _) r hav with c | c
      · exact Or.inl (Or.inl (Or.inl (Or.inl c)))
      · rcases MD.bh_defs c with c | c
        · exact Or.inl (Or.inl (Or.inl (Or.inr (MD.bh'_ops c))))
        · obtain ⟨y, b', hy, hb', hp, hlo, hG, hd⟩ := C.mv_par c
          by_cases hyx : y = x
          · rw [hyx, hg] at hb'
            cases hb'
            exact Or.inr hd
          · exact Or.inl (Or.inl (Or.inr ⟨y, _, by omega, by omega, C.R2.lab y b' hb', hG, hd⟩))
  case hExN =>
    intro x b j r hx hb hj ht
    rw [C.g2_new hx.1 hx.2] at hb
    cases hg : HoonMap.get D.gL.blocks x with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      cases hb
      obtain ⟨j0, hj0, e⟩ := ren_jmp hj
      subst e
      have ht : D.Tm j0.there r := ht
      have hu : D.u r = r := C.ufix r (by have := C.t1 _ r ht; omega)
      rcases C.t2 x b0 j0 r hx.1 hg hj0 ht with c | ⟨y, b', hy, hly, hb', hd⟩
      · have := ren_def (u := D.u) c
        rw [hu] at this
        exact Or.inr this
      · have := ren_def (u := D.u) hd
        rw [hu] at this
        exact Or.inl (Or.inl (Or.inr ⟨y, _, hy, hly, C.R2.lab y b' hb', C.g2_newB (by omega) hb', this⟩))
  case hDf =>
    intro r hr
    rcases hr with c | c | c
    · have hm := (C.hMv r).2 c
      exact ⟨(C.mvB r hm).2, Or.inl hm⟩
    · have := (C.hF r c).1
      exact ⟨C.ufix r (by omega), Or.inr (frs r (by omega))⟩
    · exact ⟨C.ufix r (by omega), Or.inr (frs r (by omega))⟩
  case hS =>
    intro x r hs hh
    rcases hs with ⟨t, ht, e⟩ | e | e
    · rw [e]
      have h0 : GFrom D.G0 0 D.head := by
        have := C.x1.reach0 hh
        rwa [homeOf_old (N := (· = D.N)) hN1] at this
      rcases (C.ts0 t ht).2 h0 with c | c
      · have c1 : avOf D.G1 0 D.head (D.u t.2.1) := C.x1.av C.inv0 hN1 c
        obtain ⟨o', b', _, hb', hd'⟩ := avOf_def hh c1
        exact ⟨Or.inl (Or.inl c1), C.keep2 ⟨o', b', hb', hd'⟩⟩
      · exact ⟨Or.inl (Or.inr (MD.bh'_ops c)), D.head, _, C.g2_h, MD.bh'_ops c⟩
    · rw [e, C.ufix _ (by omega)]
      exact ⟨Or.inl (Or.inr MD.bh'_imm), D.head, _, C.g2_h, MD.bh'_imm⟩
    · have := C.t1 x r e
      rw [C.ufix r (by omega)]
      obtain ⟨y, b', hy, hb', hd⟩ := C.t3 x r e
      have hd' := ren_def (u := D.u) hd
      rw [C.ufix r (by omega)] at hd'
      exact ⟨Or.inr e, y, _, C.g2_newB hy hb', hd'⟩
  case mvDefd =>
    intro r hr
    refine ⟨D.head, _, C.g1_h, ?_⟩
    show r ∈ ([] : List Nat) ++ (D.opsR ++ D.XR).filterMap aliasDst
    rw [List.nil_append, List.filterMap_append]
    exact List.mem_append_right _ hr
  case mvGone =>
    intro r x k hr hxn hx hh hs hs'
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hr
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hop
    have hs0 : GDefSite D.G1 r (D.head, some (D.opsR.length + i)) := by
      refine ⟨D.bh, op, C.g1_h, ?_, hd⟩
      show (D.opsR ++ D.XR)[D.opsR.length + i]? = some op
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hi, e]
    have e1 := I1.once r (x, k) (D.head, some (D.opsR.length + i)) hx hs hh hs0
    cases e1
    obtain ⟨b, op', hb, hop', hd'⟩ := hs'
    rw [C.g2_h] at hb
    cases hb
    rcases opL _ op' hop' with ⟨c, _⟩ | ⟨_, c⟩
    · omega
    · rw [c] at hd'
      have hd' : some D.gW.re = some r := hd'
      have := (C.mvB r hr).1
      have := Option.some.inj hd'
      omega
  case cFr =>
    intro r k s' hnd hs hs'
    -- a fresh register defined at the head block is the register of the `%imm`, at the last place
    have key : ∀ k, GDefSite D.G2 r (D.head, k) → k = some D.opsR.length ∧ r = D.gW.re := by
      intro k hs
      cases k with
      | none =>
        obtain ⟨b, hb, hp⟩ := hs
        rw [C.g2_h] at hb
        cases hb
        cases hp
      | some i =>
        obtain ⟨b, op, hb, hop, hd⟩ := hs
        rw [C.g2_h] at hb
        cases hb
        rcases opL i op hop with ⟨hi, c⟩ | ⟨hi, c⟩
        · refine absurd ⟨D.head, _, C.g1_h, ?_⟩ hnd
          show r ∈ ([] : List Nat) ++ (D.opsR ++ D.XR).filterMap aliasDst
          rw [List.nil_append, List.filterMap_append]
          exact List.mem_append_left _ (List.mem_filterMap.2 ⟨op, List.mem_of_getElem? c, hd⟩)
        · rw [c] at hd
          have hd : some D.gW.re = some r := hd
          exact ⟨by rw [hi], (Option.some.inj hd).symm⟩
    obtain ⟨ek, er⟩ := key k hs
    obtain ⟨x', k'⟩ := s'
    by_cases hx' : x' = D.head
    · rw [hx'] at hs' ⊢
      rw [ek, (key k' hs').1]
    · exfalso
      obtain ⟨b, hb, hd⟩ := site_defs hs'
      rcases C.g2_cases hb with ⟨c, _⟩ | ⟨c, b0, hb0, e⟩ | ⟨_, _, c⟩
      · exact hx' c
      · rw [e] at hd
        obtain ⟨d, hd0, e2⟩ := ren_def_inv hd
        obtain ⟨e3, e4⟩ := C.chain_def c.1 hb0 hd0
        rw [e3] at e2
        rcases e4 with e4 | e4
        · have := e4.2
          omega
        · omega
      · exact hnd ⟨x', b, c, hd⟩
  case nPar =>
    intro z b0 d hz hb0 hd y b j hb hj ha
    rcases C.g1_jmp hb hj with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, c⟩
    · rw [c] at ha
      simp at ha
    · rw [c] at ha
      cases ha
    · obtain ⟨e3, e4⟩ := C.chain_def hz hb0 (par_defs hd)
      rcases e4 with e4 | e4
      · exact C.arg0 y b j d c hj ha e4.1
      · have := (C.reg0 y b c).2 _ d (arg_read hj ha)
        omega
  case nArg =>
    intro _ y b0 j0 r0 z bz hy hb0 hj0 hr0 hz hbz hm
    have hyL := C.R2.lab y b0 hb0
    obtain ⟨j1, j2, _⟩ := C.R2.jmp y b0 j0 hy hb0 hj0
    have hq : D.Q2 y j0.there := by
      rcases j2 with j2 | j2
      · exact Or.inr (Or.inl j2)
      · exact Or.inl ⟨j2, j1⟩
    have hr0' : D.gW.re ≤ r0 := by
      rcases C.e7 y b0 j0 r0 hy hb0 hj0 hr0 with c | c | ⟨c, _⟩
      · omega
      · omega
      · have := (C.hF r0 c).1
        omega
    have hu : D.u r0 = r0 := C.ufix r0 (by omega)
    rw [hu] at hm
    rcases C.reach2 (Nat.le_of_lt hyL) hz hq with c | c | c | c | c | c
    · rw [C.g2_new c.1 (by omega)] at hbz
      cases hg : HoonMap.get D.gL.blocks z with
      | none => rw [hg] at hbz; cases hbz
      | some bz0 =>
        rw [hg] at hbz
        cases hbz
        obtain ⟨d, hd, e⟩ := List.mem_map.1 (show r0 ∈ bz0.par.map D.u from hm)
        obtain ⟨e3, e4⟩ := C.chain_def c.1 hg (par_defs hd)
        rw [e3] at e
        subst e
        rcases C.e7 y b0 j0 d hy hb0 hj0 hr0 with c1 | c1 | ⟨_, c1⟩
        · rcases (C.e3 z bz0 d c.1 hg hd).1 with c2 | c2
          · have := (C.mvB d ((C.hMv d).2 c2)).1
            omega
          · have := (C.hF d c2).2
            omega
        · rcases (C.e3 z bz0 d c.1 hg hd).1 with c2 | c2
          · have := (C.mvB d ((C.hMv d).2 c2)).1
            omega
          · have := (C.hF d c2).1
            omega
        · have := c1 z bz0 c.1 hg hd
          omega
    · rw [c, MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega), C.h0o] at hbz
      cases hbz
      cases hm
    · rw [c, MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega), C.h0l] at hbz
      cases hbz
      cases hm
    · rw [c, MD.g2_old (by omega) (by omega), C.g1_p] at hbz
      cases hbz
      cases hm
    · rw [c, MD.g2_old (by omega) (by omega), C.g1_J] at hbz
      cases hbz
      have hm : r0 ∈ [D.M] := hm
      have := List.mem_singleton.1 hm
      omega
    · rw [C.g2_aft c] at hbz
      have := (C.reg0 z bz hbz).1 r0 (par_defs hm)
      omega

#print axioms MeanCx.x2

/-! ## Step 3: the cold blocks behind `last` -/

theorem homeOf_self {N : Nat → Prop} {hm a : Nat} (h : hm ≠ a) : ∀ y, homeOf N hm y = a → y = a := by
  intro y hy
  by_cases c : N y
  · rw [homeOf_new c] at hy; exact absurd hy h
  · rwa [homeOf_old c] at hy

/-- The ops of the head block behind the chain. -/
theorem MD.bh'_op {i : Nat} {op : Pole} (hop : D.bh'.body[i]? = some op) :
    (i < D.opsR.length ∧ D.bh.body[i]? = some op) ∨ op = Pole.imm (A 0) D.gW.re := by
  have hop : (D.opsR ++ [Pole.imm (A 0) D.gW.re])[i]? = some op := hop
  by_cases hi : i < D.opsR.length
  · rw [List.getElem?_append_left hi] at hop
    refine Or.inl ⟨hi, ?_⟩
    show (D.opsR ++ D.XR)[i]? = some op
    rw [List.getElem?_append_left hi]
    exact hop
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hop
    cases hk : i - D.opsR.length with
    | zero =>
      rw [hk] at hop
      exact Or.inr (Option.some.inj hop).symm
    | succ k => rw [hk] at hop; cases hop

/-- The jumps of the view behind the chain. -/
theorem MeanCx.g2_jmp (C : MeanCx D) {x : Nat} {b : Blob} {j : Jmp} (h : D.G2 x = some b)
    (hj : j ∈ getJmps b.fin) :
    (x = D.head ∧ j.there = D.first) ∨
    ((D.gp.bo ≤ x ∧ x < D.gL.bo) ∧ j.there < x ∧ ((j.there = D.o ∧ x = D.gp.bo) ∨ D.gp.bo ≤ j.there)) ∨
    (x = D.plain ∧ j.there = D.N) ∨ (x = D.N ∧ j.there = D.out) ∨
    (x ≠ D.head ∧ x ≠ D.plain ∧ x ≠ D.N ∧ ¬ (D.gp.bo ≤ x ∧ x < D.gL.bo) ∧ D.G0 x = some b) := by
  rcases C.g2_cases h with ⟨c1, c2⟩ | ⟨c1, b0, hb0, e⟩ | ⟨c1, c2, c3⟩
  · rw [c2] at hj
    have := hop_jmp hj
    subst this
    exact Or.inl ⟨c1, rfl⟩
  · subst e
    obtain ⟨j0, hj0, e⟩ := ren_jmp hj
    subst e
    obtain ⟨j1, j2, _⟩ := C.R2.jmp x b0 j0 c1.1 hb0 hj0
    refine Or.inr (Or.inl ⟨c1, j1, ?_⟩)
    by_cases hlt : j0.there < D.gp.bo
    · obtain ⟨e1, e2⟩ := C.e6 x b0 j0 c1.1 hb0 hj0 hlt
      exact Or.inl ⟨e2, e1⟩
    · exact Or.inr (Nat.le_of_not_lt hlt)
  · rcases C.g1_jmp c3 hj with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2, d3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d1, by rw [d2]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d1, by rw [d2]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c1, d1, d2, c2, d3⟩)))

theorem MeanCx.pred2O (C : MeanCx D) {x : Nat} {b : Blob} {j : Jmp} (h : D.G2 x = some b)
    (hj : j ∈ getJmps b.fin) (hjo : j.there = D.o) : x = D.gp.bo := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨a1, a2, a3, a4⟩ := C.aft D.out (GFrom.refl _)
  rcases C.g2_jmp h hj with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨c1, _, _, _, c⟩
  · omega
  · rcases c with c | c
    · exact c.2
    · omega
  · omega
  · omega
  · exact absurd (C.predO x b j c hj hjo) c1

theorem MeanCx.pred2L (C : MeanCx D) {x : Nat} {b : Blob} {j : Jmp} (h : D.G2 x = some b)
    (hj : j ∈ getJmps b.fin) (hjo : j.there = D.last) : x = D.o := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨a1, a2, a3, a4⟩ := C.aft D.out (GFrom.refl _)
  rcases C.g2_jmp h hj with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨c1, _, _, _, c⟩
  · omega
  · omega
  · omega
  · omega
  · exact C.predL x b j c hj hjo

theorem MeanCx.pred2P (C : MeanCx D) {x : Nat} {b : Blob} {j : Jmp} (h : D.G2 x = some b)
    (hj : j ∈ getJmps b.fin) (hjo : j.there = D.plain) : x = D.last := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨a1, a2, a3, a4⟩ := C.aft D.out (GFrom.refl _)
  rcases C.g2_jmp h hj with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨c1, _, _, _, c⟩
  · omega
  · omega
  · omega
  · omega
  · exact C.predP x b j c hj hjo

theorem MeanCx.g2_o (C : MeanCx D) : D.G2 D.o = some ⟨[], D.boR, Termin.hop ⟨[], D.last⟩⟩ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rw [MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega)]
  exact C.h0o

theorem MeanCx.g2_l (C : MeanCx D) : D.G2 D.last = some D.bl := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rw [MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega)]
  exact C.h0l

theorem MeanCx.g2_p (C : MeanCx D) : D.G2 D.plain = some ⟨[], [D.hmp], Termin.hop ⟨[none], D.N⟩⟩ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rw [MD.g2_old (by omega) (by omega)]
  exact C.g1_p

theorem MeanCx.g2_J (C : MeanCx D) : D.G2 D.N = some ⟨[D.M], [], Termin.hop ⟨[], D.out⟩⟩ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rw [MD.g2_old (by omega) (by omega)]
  exact C.g1_J

/-- The flag is no proxy: it is above the old registers. -/
theorem MeanCx.uf (C : MeanCx D) : D.u D.f = D.f := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := C.rg
  have := (C.hF D.f C.fF).1
  exact C.ufix D.f (by omega)

/-- The flag is available at the block of the bond behind the chain. -/
theorem MeanCx.av2_of (C : MeanCx D) : avOf D.G2 0 D.o D.f ∧ GDefd D.G2 D.f := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨pn, hW⟩ := C.e2
  have hW2 := C.g2_newB (Nat.le_refl _) hW
  have hd : D.f ∈ blockDefs (renBlob D.u ⟨pn ++ [D.f], [], Termin.hop (jmp0 D.o)⟩) := by
    have := ren_def (u := D.u) (par_defs (b := ⟨pn ++ [D.f], [], Termin.hop (jmp0 D.o)⟩)
      (List.mem_append_right _ List.mem_cons_self))
    rw [C.uf] at this
    exact this
  exact ⟨avOf_one hW2 (fun x bx j hb hj hjo => C.pred2O hb hj hjo) (by omega) (Or.inr hd), _, _, hW2, hd⟩

/-- The registers of the view behind the chain. -/
theorem MeanCx.g2_reg (C : MeanCx D) {k : Nat} {b : Blob} (h : D.G2 k = some b) :
    (∀ r ∈ blockDefs b, r < D.B ∨ r = D.M ∨ D.gW.re ≤ r) ∧ ∀ i r, ReadAt b i r → r < D.B ∨ D.gW.re ≤ r := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := C.rg
  rcases C.g2_cases h with ⟨c1, c2⟩ | ⟨c1, b0, hb0, e⟩ | ⟨c1, c2, c3⟩
  · subst c2
    refine ⟨fun r hr => ?_, fun i r hr => ?_⟩
    · rcases MD.bh'_defs hr with c | c
      · refine Or.inl ((C.reg0 _ _ C.h0h).1 r ?_)
        show r ∈ ([] : List Nat) ++ (D.opsR ++ D.XR).filterMap aliasDst
        rw [List.nil_append, List.filterMap_append]
        exact List.mem_append_left _ c
      · exact Or.inr (Or.inr (by omega))
    · rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨_, hf⟩
      · rcases MD.bh'_op hop with ⟨_, c⟩ | c
        · exact Or.inl ((C.reg0 _ _ C.h0h).2 i r (readAt_body (b := D.bh) c hrr))
        · rw [c] at hrr
          exact absurd hrr (imm_reads _ _ _)
      · have hf : r ∈ finRegs (Termin.hop ⟨[], D.first⟩) := hf
        simp [finRegs, jmpRegs] at hf
  · subst e
    refine ⟨fun r hr => ?_, fun i r hr => C.chain_read c1.1 hb0 hr⟩
    obtain ⟨d, hd, e⟩ := ren_def_inv hr
    obtain ⟨e1, e2⟩ := C.chain_def c1.1 hb0 hd
    rw [← e, e1]
    rcases e2 with c | c
    · exact Or.inl c.2
    · exact Or.inr (Or.inr (by omega))
  · obtain ⟨h1, h2⟩ := C.g1_reg c3
    exact ⟨fun r hr => (h1 r hr).elim Or.inl (fun c => Or.inr (Or.inl c)), fun i r hr => Or.inl (h2 i r hr)⟩

theorem MeanCx.g3_l (C : MeanCx D) : D.G3 D.last = some D.bl' := by
  show (if D.last = D.last ∨ (D.gj.bo ≤ D.last ∧ D.last < D.gW.bo) then D.G4 D.last else D.G2 D.last) = _
  rw [if_pos (Or.inl rfl)]
  exact C.h4l

theorem MeanCx.g3_new (C : MeanCx D) {x : Nat} (h1 : D.gj.bo ≤ x) (h2 : x < D.gW.bo) :
    D.G3 x = (HoonMap.get D.gW.blocks x).map (renBlob D.u) := by
  show (if x = D.last ∨ (D.gj.bo ≤ x ∧ x < D.gW.bo) then D.G4 x else D.G2 x) = _
  rw [if_pos (Or.inr ⟨h1, h2⟩)]
  exact C.h4w x h1 h2

theorem MeanCx.g3_cases (C : MeanCx D) {x : Nat} {b : Blob} (h : D.G3 x = some b) :
    (x = D.last ∧ b = D.bl') ∨
    ((D.gj.bo ≤ x ∧ x < D.gW.bo) ∧ ∃ b0, HoonMap.get D.gW.blocks x = some b0 ∧ b = renBlob D.u b0) ∨
    (x ≠ D.last ∧ ¬ (D.gj.bo ≤ x ∧ x < D.gW.bo) ∧ D.G2 x = some b) := by
  by_cases h1 : x = D.last
  · rw [h1, C.g3_l] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · by_cases h2 : D.gj.bo ≤ x ∧ x < D.gW.bo
    · rw [C.g3_new h2.1 h2.2] at h
      cases hg : HoonMap.get D.gW.blocks x with
      | none => rw [hg] at h; cases h
      | some b0 =>
        rw [hg] at h
        exact Or.inr (Or.inl ⟨h2, b0, rfl, (Option.some.inj h).symm⟩)
    · rw [MD.g3_old h1 h2] at h
      exact Or.inr (Or.inr ⟨h1, h2, h⟩)

theorem MeanCx.g3_J (C : MeanCx D) : D.G3 D.N = some ⟨[D.M], [], Termin.hop ⟨[], D.out⟩⟩ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rw [MD.g3_old (by omega) (by omega)]
  exact C.g2_J

theorem MeanCx.g3_aft (C : MeanCx D) {t : Nat} (h : GFrom D.G0 D.out t) : D.G3 t = D.G0 t := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨a1, a2, a3, a4⟩ := C.aft t h
  have htN : t < D.N := by
    rcases gFrom_last h with c | ⟨y, b, j, _, hb, hj, e⟩
    · omega
    · have := C.closed0 y b j hb hj
      omega
  rw [MD.g3_old a2 (by omega)]
  exact C.g2_aft h

/-- A definition before the cold blocks is one behind them. -/
theorem MeanCx.keep3 (C : MeanCx D) {r : Nat} (h : GDefd D.G2 r) : GDefd D.G3 r := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨k, b, hb, hr⟩ := h
  by_cases hk : k = D.last
  · rw [hk, C.g2_l] at hb
    cases hb
    cases hr
  · have hkN : ¬ (D.gj.bo ≤ k ∧ k < D.gW.bo) := by
      intro hkN
      rw [MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega), C.fresh0 k (by omega)] at hb
      cases hb
    exact ⟨k, b, by rw [MD.g3_old hk hkN]; exact hb, hr⟩

/-- Behind a cold block below `y` the code stays below `y` among the cold blocks, or is at the join block, or at a
block reached from `out` before. -/
def MD.Q3 (D : MD) (y t : Nat) : Prop := (D.gj.bo ≤ t ∧ t < y) ∨ t = D.N ∨ GFrom D.G0 D.out t

theorem MeanCx.reach3 (C : MeanCx D) {y : Nat} (hy : y ≤ D.gW.bo) {t z : Nat} (h : GFrom D.G3 t z) :
    D.Q3 y t → D.Q3 y z := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  induction h with
  | refl x => exact fun h => h
  | @step x z b j hb hj _ ih =>
    intro hq
    refine ih ?_
    rcases hq with c | c | c
    · rw [C.g3_new c.1 (by omega)] at hb
      cases hg : HoonMap.get D.gW.blocks x with
      | none => rw [hg] at hb; cases hb
      | some b0 =>
        rw [hg] at hb
        cases hb
        obtain ⟨j0, hj0, e⟩ := ren_jmp hj
        subst e
        obtain ⟨j1, j2, _⟩ := C.R3.jmp x b0 j0 c.1 hg hj0
        have j2 : D.N ≤ j0.there := j2
        by_cases hN : j0.there = D.N
        · exact Or.inr (Or.inl hN)
        · exact Or.inl ⟨by show D.gj.bo ≤ j0.there; omega, by show j0.there < y; omega⟩
    · rw [c, C.g3_J] at hb
      cases hb
      rw [hop_jmp hj]
      exact Or.inr (Or.inr (GFrom.refl _))
    · rw [C.g3_aft c] at hb
      exact Or.inr (Or.inr (c.snoc hb hj))

set_option maxHeartbeats 1600000 in
theorem MeanCx.x3 (C : MeanCx D) :
    GExt D.G2 D.G3 (fun x => D.gj.bo ≤ x ∧ x < D.gW.bo) (homeOf (fun x => D.gj.bo ≤ x ∧ x < D.gW.bo) D.plain)
      (fun x r => AvR D.G3 D.gW.bo D.lo3 (fun r => avOf D.G2 0 D.last r) x r ∨ False) (fun _ => False) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  obtain ⟨r1, r2, r3, r4, r5⟩ := C.rg
  have I1 := gInv_ext C.x1 C.inv0
  have I2 := gInv_ext C.x2 I1
  have AV2 := av_of_first I2.gFirst
  have nN1 : ¬ (D.last = D.N) := by omega
  have nN2 : ¬ (D.gp.bo ≤ D.last ∧ D.last < D.gL.bo) := by omega
  have noDef : ∀ r, r ∉ blockDefs D.bl := by
    intro r hr
    cases hr
  refine regExt (G := D.G2) (G' := D.G3) (c := D.last) (hm := D.plain) (bc := D.bl) (bc' := D.bl') (u := D.u)
    (Ex := fun _ _ => False) (AvC := fun r => avOf D.G2 0 D.last r) (Mv := fun _ => False)
    C.R3 (fun x h1 h2 => C.g3_new h1 h2) (by omega) ?fresh ?closed (by omega) C.g2_l C.g3_l
    (fun x h1 h2 => MD.g3_old h2 h1) rfl ?cedgeN ?cedgeO ?hT ?cRead ?cDef ?cJ (fun r h _ => Or.inl h) ?eNO
    (fun x r h => h.elim) (fun x b j r _ _ _ h => h.elim) ?hDf ?hS
    (fun r hr => absurd hr (noDef r)) (fun r h => h.elim) (fun r x k h => h.elim) ?cFr ?nPar ?nArg
  case fresh =>
    intro x h1 h2
    rw [MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega)]
    exact C.fresh0 x (by omega)
  case closed =>
    intro x b j hb hj
    obtain ⟨a1, a2, a3, a4⟩ := C.aft D.out (GFrom.refl _)
    rcases C.g2_jmp hb hj with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, _, _, c⟩
    · omega
    · omega
    · omega
    · omega
    · have := C.closed0 x b j c hj
      omega
  case cedgeN =>
    intro j hj hn
    rcases brz_jmps hj with c | c
    · rw [c] at hn
      have hn : D.gj.bo ≤ D.plain ∧ D.plain < D.gW.bo := hn
      omega
    · rw [c]
      exact ⟨Or.inr ⟨⟨[], D.plain⟩, hop_mem_jmps _, rfl⟩, l11⟩
  case cedgeO =>
    intro j hj hn
    rcases brz_jmps hj with c | c
    · rw [c]
      exact ⟨⟨⟨[], D.plain⟩, hop_mem_jmps _, rfl⟩, fun r hr => absurd hr (noDef r)⟩
    · rw [c] at hn
      exact absurd (show D.gj.bo ≤ D.fail ∧ D.fail < D.gW.bo from ⟨by omega, by omega⟩) hn
  case hT =>
    intro t ht
    have ht : D.N ≤ t := ht
    by_cases c : t = D.N
    · exact Or.inr ⟨_, ⟨[none], D.N⟩, C.g2_p, hop_mem_jmps _, c.symm⟩
    · exact Or.inl (by omega)
  case cRead =>
    intro i r hr
    rcases readAt_inv hr with ⟨op, hop, _⟩ | ⟨_, hf⟩
    · have hop : ([] : List Pole)[i]? = some op := hop
      simp at hop
    · have e := brz_regs (f := D.f) (a := D.plain) (b := D.fail) hf
      rw [e]
      refine Or.inr (Or.inl ⟨avOf_one C.g2_o (fun x bx j hb hj hjo => C.pred2L hb hj hjo) (by omega)
        (Or.inl C.av2_of.1), C.keep3 C.av2_of.2⟩)
  case cDef =>
    intro i op r hop _
    have hop : ([] : List Pole)[i]? = some op := hop
    simp at hop
  case cJ =>
    intro j r hj hr
    rcases brz_jmps hj with c | c <;> (rw [c] at hr; cases hr)
  case eNO =>
    intro x b j r hx hb hj hjn hh hav
    rw [C.g3_new hx.1 hx.2] at hb
    cases hg : HoonMap.get D.gW.blocks x with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      cases hb
      obtain ⟨j0, hj0, e⟩ := ren_jmp hj
      subst e
      obtain ⟨j1, j2, _⟩ := C.R3.jmp x b0 j0 hx.1 hg hj0
      have j2 : D.N ≤ j0.there := j2
      have hjn : ¬ (D.gj.bo ≤ j0.there ∧ j0.there < D.gW.bo) := hjn
      have ej : j0.there = D.N := by omega
      have hav : avOf D.G2 0 D.N r := by rw [← ej]; exact hav
      rcases AV2.edge D.plain _ ⟨[none], D.N⟩ hh C.g2_p (hop_mem_jmps _) r hav with c | c
      · have hl : GFrom D.G2 0 D.last :=
          gFrom_pred (fun x bx j hb hj hjo => C.pred2P hb hj hjo) (by omega) hh
        rcases AV2.edge D.last _ ⟨[], D.plain⟩ hl C.g2_l (hop_mem_jmps _) r c with c | c
        · exact Or.inl (Or.inl (Or.inl c))
        · exact absurd c (noDef r)
      · have c : r ∈ ([] : List Nat) ++ [D.hmp].filterMap aliasDst := c
        simp [C.hmpD] at c
  case hDf =>
    intro r hr
    have hr : (D.B ≤ r ∧ r < D.M) ∨ (D.gj.re ≤ r ∧ r < D.gW.re) := hr
    refine ⟨C.ufix r (by omega), Or.inr ⟨?_, ?_⟩⟩
    · rintro ⟨k, b, hb, hd⟩
      have := (C.g2_reg hb).1 r hd
      omega
    · rintro ⟨k, b, i, hb, hd⟩
      have := (C.g2_reg hb).2 i r hd
      omega
  case hS =>
    intro x r hs hh
    have hl : GFrom D.G2 0 D.last := gFrom_pred (fun x bx j hb hj hjo => C.pred2P hb hj hjo) (by omega) hh
    have hl1 : GFrom D.G1 0 D.last := by
      have := C.x2.reach0 hl
      rwa [homeOf_old (N := fun x => D.gp.bo ≤ x ∧ x < D.gL.bo) nN2] at this
    have hl0 : GFrom D.G0 0 D.last := by
      have := C.x1.reach0 hl1
      rwa [homeOf_old (N := (· = D.N)) nN1] at this
    have c2 : avOf D.G2 0 D.last (D.u r) := C.x2.av I1 nN2 (C.x1.av C.inv0 nN1 (C.sx0 r hs hl0))
    obtain ⟨o', b', _, hb', hd'⟩ := avOf_def hl c2
    exact ⟨Or.inl c2, C.keep3 ⟨o', b', hb', hd'⟩⟩
  case cFr =>
    intro r k s' _ hs _
    obtain ⟨b, hb, hd⟩ := site_defs hs
    rw [C.g3_l] at hb
    cases hb
    cases hd
  case nPar =>
    intro z b0 d hz hb0 hd y b j hb hj ha
    have h1 : (D.B ≤ d ∧ d < D.M) ∨ (D.gj.re ≤ d ∧ d < D.gW.re) := C.R3.defs z b0 d hz hb0 (par_defs hd)
    have := (C.g2_reg hb).2 _ d (arg_read hj ha)
    omega
  case nArg =>
    intro _ y b0 j0 r0 z bz hy hb0 hj0 hr0 hz hbz hm
    have hyL := C.R3.lab y b0 hb0
    obtain ⟨j1, j2, _⟩ := C.R3.jmp y b0 j0 hy hb0 hj0
    have j2 : D.N ≤ j0.there := j2
    have hq : D.Q3 y j0.there := by
      by_cases c : j0.there = D.N
      · exact Or.inr (Or.inl c)
      · exact Or.inl ⟨by omega, j1⟩
    -- what the jump passes
    have harg : (y = D.N + 1 ∧ r0 = D.rub) ∨ (D.N + 2 ≤ y ∧ (D.Sa r0 ∨ (D.B ≤ r0 ∧ ∃ y' b', D.N + 2 ≤ y' ∧
        HoonMap.get D.gW.blocks y' = some b' ∧ r0 ∈ b'.body.filterMap aliasDst))) := by
      by_cases hy1 : y = D.N + 1
      · obtain ⟨kon, hk⟩ := C.c3f0
        rw [hy1, hk] at hb0
        cases hb0
        have := hop_jmp hj0
        subst this
        exact Or.inl ⟨hy1, Option.some.inj (List.mem_singleton.1 hr0)⟩
      · exact Or.inr ⟨by omega, C.c3arg y b0 j0 r0 (by omega) hb0 hj0 hr0⟩
    rcases C.reach3 (Nat.le_of_lt hyL) hz hq with c | c | c
    · rw [C.g3_new c.1 (by omega)] at hbz
      cases hg : HoonMap.get D.gW.blocks z with
      | none => rw [hg] at hbz; cases hbz
      | some bz0 =>
        rw [hg] at hbz
        cases hbz
        obtain ⟨d, hd, e⟩ := List.mem_map.1 (show D.u r0 ∈ bz0.par.map D.u from hm)
        have hdB := C.R3.par z bz0 d (by omega) hg hd
        rw [C.ufix d hdB] at e
        rcases harg with ⟨h1, _⟩ | ⟨h1, h2 | ⟨h2, y', b', hy', hb', hd'⟩⟩
        · omega
        · have := C.saB r0 h2
          omega
        · rw [C.ufix r0 h2] at e
          subst e
          have ez := C.R3.ddis z bz0 y' b' d (by omega) (by omega) hg hb' (par_defs hd) (body_defs hd')
          rw [← ez, hg] at hb'
          cases hb'
          have nd : (bz0.par ++ bz0.body.filterMap aliasDst).Nodup := C.R3.dnd z bz0 (by omega) hg
          exact (List.nodup_append.1 nd).2.2 d hd d hd' rfl
    · rw [c, C.g3_J] at hbz
      cases hbz
      have hm : D.u r0 ∈ [D.M] := hm
      have em := List.mem_singleton.1 hm
      rcases harg with ⟨_, h1⟩ | ⟨_, h2 | ⟨h2, y', b', hy', hb', hd'⟩⟩
      · have := C.rubM
        rw [h1] at em
        omega
      · have := C.saB r0 h2
        omega
      · have h3 : (D.B ≤ r0 ∧ r0 < D.M) ∨ (D.gj.re ≤ r0 ∧ r0 < D.gW.re) :=
          C.R3.defs y' b' r0 (by omega) hb' (body_defs hd')
        rw [C.ufix r0 h2] at em
        omega
    · rw [C.g3_aft c] at hbz
      rcases harg with ⟨_, h1⟩ | ⟨_, h2 | ⟨h2, _⟩⟩
      · rw [h1] at hm
        exact C.rubPar z bz c hbz hm
      · exact C.saPar r0 h2 z bz c hbz hm
      · rw [C.ufix r0 h2] at hm
        have := (C.reg0 z bz hbz).1 r0 (par_defs hm)
        omega

#print axioms MeanCx.x3

/-! ## Step 4: the two copies of the epilogue, and the results -/

theorem MeanCx.g3_e (C : MeanCx D) : D.G3 D.ep = some ⟨[], D.ebR ++ [D.hme], D.efin⟩ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rw [MD.g3_old (by omega) (by omega), MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega)]
  exact C.h0e

/-- The jumps of the view behind the cold blocks go below the labels of the two copies. -/
theorem MeanCx.g3_jlt (C : MeanCx D) {x : Nat} {b : Blob} {j : Jmp} (h : D.G3 x = some b)
    (hj : j ∈ getJmps b.fin) : j.there < D.gL.bo := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  rcases C.g3_cases h with ⟨_, c⟩ | ⟨c1, b0, hb0, e⟩ | ⟨_, _, c⟩
  · rw [c] at hj
    rcases brz_jmps hj with c | c
    · rw [c]; show D.plain < D.gL.bo; omega
    · rw [c]; show D.fail < D.gL.bo; omega
  · subst e
    obtain ⟨j0, hj0, e⟩ := ren_jmp hj
    subst e
    obtain ⟨j1, _, _⟩ := C.R3.jmp x b0 j0 c1.1 hb0 hj0
    show j0.there < D.gL.bo
    omega
  · rcases C.g2_jmp c hj with ⟨_, c⟩ | ⟨_, c, _⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, _, _, c⟩
    · omega
    · omega
    · omega
    · omega
    · have := C.closed0 x b j c hj
      omega

set_option maxHeartbeats 1600000 in
theorem MeanCx.x4 (C : MeanCx D) :
    GExt D.G3 D.G4 (fun x => x = D.gL.bo ∨ x = D.gL.bo + 1)
      (homeOf (fun x => x = D.gL.bo ∨ x = D.gL.bo + 1) D.ep)
      (fun _ r => avOf D.G3 0 D.ep r ∨ r ∈ D.ebR.filterMap aliasDst) (fun _ => False) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  have I1 := gInv_ext C.x1 C.inv0
  have I2 := gInv_ext C.x2 I1
  have I3 := gInv_ext C.x3 I2
  have d1 : GDom D.G1 0 D.o D.ep :=
    C.x1.dom (homeOf_self (by omega)) (fun h => by have h : D.ep = D.N := h; omega) C.dom0
  have d2 : GDom D.G2 0 D.o D.ep :=
    C.x2.dom (homeOf_self (by omega)) (fun h => by have h : D.gp.bo ≤ D.ep ∧ D.ep < D.gL.bo := h; omega) d1
  have d2l : GDom D.G2 0 D.last D.ep :=
    gDom_step d2 (fun b j hb hj => by rw [C.g2_o] at hb; cases hb; rw [hop_jmp hj]) (by omega)
  have d2p : GDom D.G2 0 D.plain D.ep :=
    gDom_step d2l (fun b j hb hj => by rw [C.g2_l] at hb; cases hb; rw [hop_jmp hj]) (by omega)
  have d2N : GDom D.G2 0 D.N D.ep :=
    gDom_step d2p (fun b j hb hj => by rw [C.g2_p] at hb; cases hb; rw [hop_jmp hj]) (by omega)
  have hM2 : avOf D.G2 0 D.ep D.M := gDom_def d2N C.g2_J (by show D.M ∈ [D.M] ++ _; simp)
  have hf2 : avOf D.G2 0 D.ep D.f := gDom_av d2 C.av2_of.1
  have epN3 : ¬ (D.gj.bo ≤ D.ep ∧ D.ep < D.gW.bo) := by omega
  have none3 : ∀ x, D.gL.bo ≤ x → D.G3 x = none := by
    intro x hx
    rw [MD.g3_old (by omega) (by omega), MD.g2_old (by omega) (by omega), MD.g1_old (by omega) (by omega)]
    exact C.fresh0 x (by omega)
  refine splitExt I3 C.g3_e C.hmeD C.hdeD (fun r hr => ?_) (C.x3.av I2 epN3 hf2) (C.keep3 C.av2_of.2)
    (none3 _ (Nat.le_refl _)) (none3 _ (by omega)) (by omega) (by omega)
    (fun x b j hb hj => by have := C.g3_jlt hb hj; omega) C.h4e C.h4a C.h4b ?hold
  · rw [C.hdeR r hr]
    exact ⟨C.x3.av I2 epN3 hM2, D.N, _, C.g3_J, by show D.M ∈ [D.M] ++ _; simp⟩
  case hold =>
    intro x h1 h2 h3
    by_cases c3 : x = D.last ∨ (D.gj.bo ≤ x ∧ x < D.gW.bo)
    · show D.G4 x = (if x = D.last ∨ (D.gj.bo ≤ x ∧ x < D.gW.bo) then D.G4 x else D.G2 x)
      rw [if_pos c3]
    · rw [MD.g3_old (fun h => c3 (Or.inl h)) (fun h => c3 (Or.inr h))]
      by_cases c2 : x = D.head ∨ (D.gp.bo ≤ x ∧ x < D.gL.bo)
      · show D.G4 x = (if x = D.head ∨ (D.gp.bo ≤ x ∧ x < D.gL.bo) then D.G4 x else D.G1 x)
        rw [if_pos c2]
      · rw [MD.g2_old (fun h => c2 (Or.inl h)) (fun h => c2 (Or.inr h))]
        by_cases c1 : x = D.plain ∨ x = D.N
        · show D.G4 x = (if x = D.plain ∨ x = D.N then D.G4 x else D.G0 x)
          rw [if_pos c1]
        · rw [MD.g1_old (fun h => c1 (Or.inl h)) (fun h => c1 (Or.inr h))]
          exact C.h4o x (fun h => c1 (Or.inl h)) (fun h => c1 (Or.inr h)) (fun h => c2 (Or.inl h))
            (fun h => c2 (Or.inr h)) (fun h => c3 (Or.inl h)) (fun h => c3 (Or.inr h)) h1 h2 h3

/-- **The path clauses of the view behind the flag path.** -/
theorem MeanCx.view (C : MeanCx D) : GInv (fun _ => False) D.G4 0 :=
  gInv_ext C.x4 (gInv_ext C.x3 (gInv_ext C.x2 (gInv_ext C.x1 C.inv0)))

/-- **Reach behind the flag path, between labels that were there before, is reach before.** -/
theorem MeanCx.reach (C : MeanCx D) {x z : Nat} (hx : x < D.N) (hz : z < D.N) (h : GFrom D.G4 x z) :
    GFrom D.G0 x z := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := C.lbl
  have h3 := C.x4.reach h
  rw [homeOf_old (N := fun x => x = D.gL.bo ∨ x = D.gL.bo + 1) (by omega),
    homeOf_old (N := fun x => x = D.gL.bo ∨ x = D.gL.bo + 1) (by omega)] at h3
  have h2 := C.x3.reach h3
  rw [homeOf_old (N := fun x => D.gj.bo ≤ x ∧ x < D.gW.bo) (by omega),
    homeOf_old (N := fun x => D.gj.bo ≤ x ∧ x < D.gW.bo) (by omega)] at h2
  have h1 := C.x2.reach h2
  rw [homeOf_old (N := fun x => D.gp.bo ≤ x ∧ x < D.gL.bo) (by omega),
    homeOf_old (N := fun x => D.gp.bo ≤ x ∧ x < D.gL.bo) (by omega)] at h1
  have h0 := C.x1.reach h1
  rw [homeOf_old (N := (· = D.N)) (by omega), homeOf_old (N := (· = D.N)) (by omega)] at h0
  exact h0

#print axioms MeanCx.view
#print axioms MeanCx.reach

end mean

end Formalization.SkaModel.Total
