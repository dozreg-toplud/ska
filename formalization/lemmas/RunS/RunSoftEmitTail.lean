import lemmas.RunS.RunSoftEmitFrame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The closed code of a soft call with tries: its new blocks, one at a time (Fable 5.2, 2026-12-17, track RN1)

Item B of the plan, debt D23, twenty-third run.  The blocks that `+soft-emit` makes for a call with tries have no
parameter, no request and no hook; this file runs them as equations of `runSoft`:

1. `runSoft_plain` (such a block is its body and its terminator), `runSoft_hopB` (a body that runs through, then
   a hop), `runSoft_hop_stop` (a body that crashes or exits), `runSoft_brz`, `runSoft_jumpS` (the jump to the
   subject version of a callee).
2. `fit_run` (from `last`, the flag 0: on to where `last` went), `fail_run1` (from `last` of a tail call, the
   flag not 0: `fail` makes the subject, `pes` jumps to the callee with it).
3. `softFlag_static`: `flag` of `+soft-emit` unfolded (the registers of the flags, the loop, the head and `last`
   rewritten), with `reN_spec`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Blocks of the closed code, one at a time -/

/-- A block without parameters, entered by a jump without arguments, with no request at it and hooks that do
nothing there: the body and the terminator. -/
theorem runSoft_plain {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat} {b : Blob}
    (hb : HoonMap.get bl x = some b) (hpar : b.par = []) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    (st : σ) (m : Regs) (tr : Trace) :
    runSoft O bl X rq scry st m tr ⟨[], x⟩ =
      (blockRest O scry b [] st tr m).bind (runCont (runSoft O bl X rq scry)) := by
  have e : stepX O scry X b (rq.filter (·.o == x)) st m tr ⟨[], x⟩ = blockRest O scry b [] st tr m := by
    rw [stepX_inert hX]
    exact (congrArg (fun l => blockStep O scry b l st m tr ⟨[], x⟩) hrq).trans
      (blockStep_nopar O scry b hpar [] st m tr x)
  rw [runSoft_eq]
  change (HoonMap.get bl x).bind _ = _
  rw [hb]
  simp only [Option.bind_some]
  show (stepX O scry X b (rq.filter (·.o == x)) st m tr ⟨[], x⟩).bind _ = _
  rw [e]

/-- A block `[~ body %hop t]` whose body runs through. -/
theorem runSoft_hopB {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat}
    {body : List Pole} {t : Jmp}
    (hb : HoonMap.get bl x = some ⟨[], body, Termin.hop t⟩) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    {st st2 : σ} {m m2 : Regs} {tr tr2 : Trace} {v : Noun}
    (hk : runOps O scry st m tr body = some (Tone.zero v, m2, tr2, st2)) :
    runSoft O bl X rq scry st m tr ⟨[], x⟩ = runSoft O bl X rq scry st2 m2 tr2 t := by
  rw [runSoft_plain hb rfl hX hrq]
  simp [blockRest, hk, finStep, runCont]

/-- A block `[~ body %hop t]` whose body crashes or exits. -/
theorem runSoft_hop_stop {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat}
    {body : List Pole} {t : Jmp}
    (hb : HoonMap.get bl x = some ⟨[], body, Termin.hop t⟩) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    {st st2 : σ} {m m2 : Regs} {tr tr2 : Trace} {ton : Tone}
    (hk : runOps O scry st m tr body = some (ton, m2, tr2, st2)) (hz : ∀ v, ton ≠ Tone.zero v) :
    runSoft O bl X rq scry st m tr ⟨[], x⟩ = some (ton, st2) := by
  rw [runSoft_plain hb rfl hX hrq]
  cases ton with
  | zero v => exact (hz v rfl).elim
  | one v => simp [blockRest, hk, runCont]
  | two v => simp [blockRest, hk, runCont]

/-- A block `[~ ~ %brz f z o]`. -/
theorem runSoft_brz {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x f : Nat}
    {z o : Jmp}
    (hb : HoonMap.get bl x = some ⟨[], [], Termin.brz f z o⟩) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    (st : σ) {m : Regs} (tr : Trace) {v : Noun} (hf : read f m = some v) :
    runSoft O bl X rq scry st m tr ⟨[], x⟩ = runSoft O bl X rq scry st m tr (if v = A 0 then z else o) := by
  rw [runSoft_plain hb rfl hX hrq]
  simp [blockRest, runOps, finStep, hf, runCont]

/-- A block `[~ ~ (jump-op of the subject version)]`: the callee's answer. -/
theorem runSoft_jumpS {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x rub : Nat}
    {b : Bell} {rin : Option Noun}
    (hb : HoonMap.get bl x = some ⟨[], [], jumpOpR b rin (some rub) []⟩) (hX : X.Inert x)
    (hrq : rq.filter (·.o == x) = [])
    (st : σ) {m : Regs} (tr : Trace) {S : Noun} (hr : read rub m = some S) :
    runSoft O bl X rq scry st m tr ⟨[], x⟩ = O.call st b true [S] tr scry := by
  rw [runSoft_plain hb rfl hX hrq]
  cases rin with
  | none =>
    simp [blockRest, runOps, jumpOpR, finStep, hr]
    cases O.call st b true [S] tr scry <;> rfl
  | some w =>
    simp [blockRest, runOps, jumpOpR, finStep, hr]
    cases O.call st b true [S] tr scry <;> rfl

/-! ## 2. The failed try of a tail call -/

/-- **The closed code of a tail call from `last`, a try having failed**: the flag is not 0, so `last` goes to
`fail`, which makes the subject (`kon`, into `rub`) and goes to `pes`, the jump to the subject version of the
callee. -/
theorem fail_run1 {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req}
    {last fail pes f rub : Nat} {lt : Jmp} {kon : List Pole} {b : Bell} {rin : Option Noun}
    (hbL : HoonMap.get bl last = some ⟨[], [], Termin.brz f lt (jmp0 fail)⟩)
    (hbF : HoonMap.get bl fail = some ⟨[], kon, Termin.hop (jmp0 pes)⟩)
    (hbP : HoonMap.get bl pes = some ⟨[], [], jumpOpR b rin (some rub) []⟩)
    (hXL : X.Inert last) (hXF : X.Inert fail) (hXP : X.Inert pes)
    (hrL : rq.filter (·.o == last) = []) (hrF : rq.filter (·.o == fail) = [])
    (hrP : rq.filter (·.o == pes) = [])
    (st : σ) {m m2 : Regs} (tr : Trace) {v S : Noun} (hf : read f m = some v) (hv : v ≠ A 0)
    (hk : runOps O scry st m tr kon = some (Tone.zero (A 0), m2, tr, st)) (hr : read rub m2 = some S) :
    runSoft O bl X rq scry st m tr ⟨[], last⟩ = O.call st b true [S] tr scry := by
  rw [runSoft_brz hbL hXL hrL st tr hf, if_neg hv]
  exact (runSoft_hopB hbF hXF hrF hk).trans (runSoft_jumpS hbP hXP hrP st tr hr)

/-- **The closed code from `last`, no try having failed**: the flag is 0, so `last` goes where it went. -/
theorem fit_run {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req}
    {last f : Nat} {lt fl : Jmp}
    (hbL : HoonMap.get bl last = some ⟨[], [], Termin.brz f lt fl⟩)
    (hXL : X.Inert last) (hrL : rq.filter (·.o == last) = [])
    (st : σ) {m : Regs} (tr : Trace) (hf : read f m = some (A 0)) :
    runSoft O bl X rq scry st m tr ⟨[], last⟩ = runSoft O bl X rq scry st m tr lt := by
  rw [runSoft_brz hbL hXL hrL st tr hf, if_pos rfl]

/-! ## 3. `flag` of `+soft-emit`, unfolded -/

/-- `n` fresh registers: the next `n`, in order. -/
theorem reN_spec : ∀ (n : Nat) (g g' : Gen TM) (l : List Nat), reN n g = some (l, g') →
    g' = { g with re := g.re + n } ∧ l = List.range' g.re n
  | 0, g, g', l, h => by
    have e : some (([] : List Nat), g) = some (l, g') := h
    cases e
    exact ⟨rfl, rfl⟩
  | n + 1, g, g', l, h => by
    rw [reN] at h
    obtain ⟨r, g1, h1, ha⟩ := bindC_some h
    obtain ⟨rest, g2, h2, hb⟩ := bindC_some ha
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h1
    cases e1
    have e : some (g.re :: rest, g2) = some (l, g') := hb
    cases e
    obtain ⟨e2, e3⟩ := reN_spec n _ _ _ h2
    subst e2; subst e3
    refine ⟨?_, by simp [List.range'_succ]⟩
    show ({ g with re := g.re + 1 + n } : Gen TM) = { g with re := g.re + (n + 1) }
    rw [Nat.add_assoc, Nat.add_comm 1 n]

/-- **`flag` of `+soft-emit` (Hoon lines 5504 to 5532), unfolded**: the first flag `f0` is the next register,
the flags of the tries the next `n`, the loop of the tries makes its blocks toward the block of the bond, then
the head gets the ops and `[%imm 0 f0]` and hops to the first try, and `last` tests the last flag. -/
theorem softFlag_static {c : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Jmp}
    {fail f : Nat} {g g' : Gen TM}
    (h : softFlag c ops tries ht lt fail g = some (f, g')) :
    ∃ first gL, softFlagLoop g.re tries.reverse (List.range' (g.re + 1) tries.length).reverse ht.there
        { g with re := g.re + 1 + tries.length } = some ((first, f), gL) ∧
      (gL.drop = false →
        g' = { gL with blocks := HoonMap.put (HoonMap.put gL.blocks c.head (Blob.mk [] (ops ++ [Pole.imm (A 0) g.re]) (Termin.hop (jmp0 first)))) c.last (Blob.mk [] [] (Termin.brz f lt (jmp0 fail))) }) := by
  unfold softFlag at h
  obtain ⟨f0, g1, h1, ha⟩ := bindC_some h
  have e1 : some (g.re, { g with re := g.re + 1 }) = some (f0, g1) := h1
  cases e1
  obtain ⟨fla, g2, h2, hb⟩ := bindC_some ha
  obtain ⟨e2, e3⟩ := reN_spec _ _ _ _ h2
  subst e2; subst e3
  obtain ⟨⟨first, f'⟩, gL, h3, hc⟩ := bindC_some hb
  obtain ⟨u1, g4, h4, hd4⟩ := bindC_some hc
  obtain ⟨u2, g5, h5, he5⟩ := bindC_some hd4
  have e : some (f', g5) = some (f, g') := he5
  cases e
  refine ⟨first, gL, h3, fun hd => ?_⟩
  have h4' : some ((), if gL.drop then gL else { gL with blocks := HoonMap.put gL.blocks c.head (Blob.mk [] (ops ++ [Pole.imm (A 0) g.re]) (Termin.hop (jmp0 first))) }) = some (u1, g4) := h4
  have e4 := (Prod.mk.inj (Option.some.inj h4')).2
  have h5' : some ((), if g4.drop then g4 else { g4 with blocks := HoonMap.put g4.blocks c.last (Blob.mk [] [] (Termin.brz f lt (jmp0 fail))) }) = some (u2, g') := h5
  have e5 := (Prod.mk.inj (Option.some.inj h5')).2
  rw [← e5, ← e4]
  simp [hd]

end Formalization.SkaModel.RunSpec
