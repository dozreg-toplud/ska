import lemmas.Link.Drv.FixNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The gate of the roll of a sweep, on the pill (track DRV, run seven)

Hoon 3731 to 3754 (`desk/lib/nock-compilation.hoon`), the gate of the roll inside the sweep loop of
`+compile-scc-in`:

```hoon
|=  [b=bell st=_st m=_map-local c=_cache]
=/  dirty=?
  ?~  r=(~(get by ran.st) b)  &
  %-  ~(any in (~(get ju kids) b))
  |=(k=bell (gte (~(gut by chg.st) k 0) u.r))
?.  dirty  [st m c]
=/  t=@ud  +(tick.st)
=/  free=?
  ?~  l=(~(get by ran.st) b)  &
  (gte ned.st u.l)
=/  r  (member b %must !free m top c)
=/  nee=?
  ?~  s=(~(get by m) b)  &
  !=(need.u.s need:(~(got by ray.r) b))
:_  [ray cache]:r
:*  &  t
    ?:(nee t ned.st)
    (~(put by ran.st) b t)
    ?:(chg.r (~(put by chg.st) b t) chg.st)
==
```

Its formula is the part `csiSwGate` of `fol3` (358 cells), cut here into literal parts (`csiSwGate_skel`, kernel).
The gate is made INSIDE the loop, so its context is the loop's core `LC = [csiLoopBody counter st top may order
final member done kids map-local F sam outC]`, which holds the turn's `counter`, `st`, `map-local` and `cache`
(the last inside `sam`).

* **`anyInM`**, **`any_in_gate_M`**: `+any:in` with a gate that may crash, on any noun (the twin of
  `roll_gate_M`).  The gate of 3735 closes over the whole core of the roll's gate; with this equation its context
  does not survive the call.
* **`swG`**: the gate as a function of what it READS: the gate `member` (battery `mb`, context `mc`), `kids`,
  `top` and the outer context `outC` (the library).  It is the Nock of `csiSwGate` on the context `swLC` in which
  every other part of `LC` is the atom 0.
* **`swGate_run`**: on `[gb [b acc] LC]`, for EVERY `counter`, `st`, `may`, `order`, `final`, `done`, `map-local`,
  `F`, `sam` of `LC` and every bunt of `member`, the Nock of `csiSwGate` is `swG mb mc kids top outC acc b`.  So
  `N.sw mayN topN` of `ClassN` is a function of `top` alone (and of what the entry fixes), as `finG` is for
  `final`.  Both sides are run by the same rules; nothing of the library is opened (its calls stand as plain
  `nock` on the library's cores on both sides).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-! ## A test of Nock 6 on a noun that is not known -/

/-- The branch of opcode 6 on a test: `0` yes, `1` no, anything else crashes. -/
def cond3 (t : Noun) (yes no : Option Noun) : Option Noun :=
  match t with
  | Noun.atom 0 => yes
  | Noun.atom 1 => no
  | _ => none

theorem pick_bind (t c d : Noun) (k : Noun → Option Noun) :
    (Nock.pick t c d).bind k = cond3 t (k c) (k d) := by
  rcases t with (_ | _ | n) | ⟨x, y⟩ <;> rfl

@[simp] theorem cond3_zero (yes no : Option Noun) : cond3 (A 0) yes no = yes := rfl

@[simp] theorem cond3_one (yes no : Option Noun) : cond3 (A 1) yes no = no := rfl

theorem cond3_eqCode (l r : Noun) (yes no : Option Noun) :
    cond3 (eqCode l r) yes no = if l = r then yes else no := by
  unfold eqCode
  split <;> simp_all

/-! ## `+any:in` with a gate that may crash -/

/-- **`+any:in`** (the loop of the pill's formula `in.any.loop`) on any noun, with a test that may crash: the
empty set is `|`; at a node the test of `n` first, then the left branch, then the right one. -/
def anyInM (g : Noun → Option Noun) : Noun → Option Noun
  | Noun.atom 0 => some (A 1)
  | Noun.atom (_ + 1) => none
  | Noun.cell n (Noun.atom _) => (g n).bind fun t => cond3 t (some (A 0)) none
  | Noun.cell n (Noun.cell l r) =>
    (g n).bind fun t => cond3 t (some (A 0)) ((anyInM g l).bind fun tl =>
      cond3 tl (some (A 0)) ((anyInM g r).bind fun tr => cond3 tr (some (A 0)) (some (A 1))))

/-- The loop of `+any:in` with a gate that may crash. -/
theorem any_in_loop_M (B ctx fp fs fc : Noun) (g : Noun → Option Noun)
    (hg : ∀ x, nock (C fp (C x fc)) fp = g x) :
    ∀ a : Noun, nock (C in.any.loop (C in.any.battery (C (C fp (C fs fc)) (C B (C a ctx))))) in.any.loop
      = anyInM g a := by
  intro a
  fun_induction anyInM g a
  · nock_open in.any.loop
    simp [nock_exec]
  · nock_open in.any.loop
    simp [nock_exec]
  · rename_i n v
    nock_open in.any.loop
    simp [nock_exec, hg, pick_bind, cond3_eqCode]
  · rename_i n l r ihl ihr
    nock_open in.any.loop
    simp [nock_exec, hg, pick_bind, cond3_eqCode, ihl, ihr]

/-- **Slamming the gate of `+any:in` with a gate that may crash**, on any noun. -/
theorem any_in_gate_M (B ctx fp fs fc a : Noun) :
    nock (C in.any.battery (C (C fp (C fs fc)) (C B (C a ctx)))) in.any.battery
      = anyInM (fun x => nock (C fp (C x fc)) fp) a := by
  nock_open in.any.battery
  simp only [nock_exec, any_in_loop_M B ctx fp fs fc (fun x => nock (C fp (C x fc)) fp) (fun _ => rfl) a]

/-- The arm `any` of the door `in` builds its gate. -/
theorem swAny_arm (d : Noun) :
    nock d in.any.arm = some (C in.any.battery (C (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))) d)) := by
  nock_open in.any.arm; simp only [nock_exec]

/-! ## The parts of the gate's formula (written by `S/drv/r5/mk.py`, checked by `csiSwGate_skel`) -/

noncomputable section SwParts

/-- The part at axis 18889465930911374376829 of `fol3`. -/
def csiSwAnyGate : Noun :=
  (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 8111))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 61)))) (C (A 0) (A 2))))))))

/-- The part at axis 147573952585245114111 of `fol3`. -/
def csiSwOutF : Noun :=
  (C (C (C (A 1) (A 0)) (C (C (A 0) (A 30)) (C (C (A 6) (C (C (A 0) (A 2)) (C (C (A 0) (A 30)) (C (A 0) (A 8150))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32686))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1020)) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 0) (A 12)) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 32687))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1020)) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))) (C (A 0) (A 16303))))))))) (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))))

/-- The part at axis 147573952585245114110 of `fol3`. -/
def csiSwNeeF : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 2038))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 10)) (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1020))) (C (A 0) (A 2)))))))) (C (A 0) (A 2)))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))))))))

/-- The part at axis 36893488146311278526 of `fol3`. -/
def csiSwMemF : Noun :=
  (C (A 8) (C (C (A 0) (A 16382)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1953723757)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 0) (A 2)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))))) (C (C (A 0) (A 1014)) (C (C (A 0) (A 2046)) (C (A 0) (A 1015)))))))) (C (A 0) (A 2))))))))

/-- The part at axis 576460752286113726 of `fol3`. -/
def csiSwYes : Noun :=
  (C (A 8) (C (C (A 4) (C (A 0) (A 234))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 4014))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4054)) (C (A 0) (A 13)))) (C (A 0) (A 2))))))))))))) (C (A 8) (C csiSwMemF (C (A 8) (C csiSwNeeF csiSwOutF))))))))

/-- The part at axis 72057594035764214 of `fol3`. -/
def csiSwDirty : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 942))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4294967295)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 4294967295)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 32766))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) csiSwAnyGate) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))))))))

/-- The part at axis 18014398508941053 of `fol3`. -/
def csiSwGateL : Noun :=
  (C (A 8) (C csiSwDirty (C (A 6) (C (C (A 0) (A 2)) (C csiSwYes (C (C (A 0) (A 58)) (C (C (A 0) (A 118)) (C (A 0) (A 119)))))))))


end SwParts

/-- **The formula of the gate of the sweep's roll is its skeleton**: the kernel's check of the nouns above. -/
theorem csiSwGate_skel : csiSwGate = csiSwGateL := by kernel_rfl

/-! ## The gate as a function of what it reads -/

/-- The core of the sweep loop with only what the gate of the sweep's roll reads: `top` (axis 30), the gate
`member` (510; its bunt is not read), `kids` (2046) and the outer context (16383). -/
def swLC (mb mc kdN topN outC : Noun) : Noun :=
  C (A 0) (C (A 0) (C (A 0) (C topN (C (A 0) (C (A 0) (C (A 0) (C (C mb (C (A 0) mc)) (C (A 0) (C kdN (C (A 0)
    (C (A 0) (C (A 0) outC))))))))))))

/-- **The gate of the roll of a sweep** (Hoon 3731 to 3754) as a function of the gate `member` (battery `mb`,
context `mc`), `kids`, `top` and the outer context: on the accumulator `acc = [st m c]` and the bell `b`. -/
noncomputable def swG (mb mc kdN topN outC acc b : Noun) : Option Noun :=
  nock (C (A 0) (C (C b acc) (swLC mb mc kdN topN outC))) csiSwGate

/-- **The gate of the sweep's roll reads of the loop's core only `top`, `member`, `kids` and the library**: on
the loop's core with any `counter`, `st`, `may`, `order`, `final`, `done`, `map-local`, `F`, `sam`. -/
theorem swGate_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (gb lb cnt stT topN mayN ord fin mb mu mc dn kdN ml F sam b acc : Noun) :
    nock (C gb (C (C b acc) (C lb (C cnt (C stT (C topN (C mayN (C ord (C fin (C (C mb (C mu mc)) (C dn (C kdN
      (C ml (C F (C sam outC))))))))))))))) csiSwGate = swG mb mc kdN topN outC acc b := by
  have hl1 : slot? 131071 outC = some layer1 := slot?_right (k := 65535) (x := layer2.battery) hl2
  unfold swG swLC
  rw [csiSwGate_skel]
  unfold csiSwGateL csiSwDirty csiSwYes csiSwMemF csiSwNeeF csiSwOutF
  simp [nock_exec, hl2, hl1, by.arm_at, in.arm_at, ju.arm_at, gte.arm_at, by.get.arm_at, by.gut.arm_at,
    by.put.arm_at, by.got.arm_at, in.any.arm_at, ju.get.arm_at, swAny_arm, any_in_gate_M, pick_bind, cond3_eqCode, nock_ite, Option.bind_assoc,
    csiSwAnyGate]

end Formalization.Link

#print axioms Formalization.Link.any_in_gate_M
#print axioms Formalization.Link.csiSwGate_skel
#print axioms Formalization.Link.swGate_run
