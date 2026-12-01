import lemmas.Compiler.CompSccLoopSoftTryS
import lemmas.Compiler.CompCopyLink
import lemmas.Compiler.OptLinkSwTest
import lemmas.Compiler.CompRunDirectRingM

/-! # The pushes `pes` and `fail` of the try path of `+soft-emit` (README Gaps 21.22)

On the subject after `+soft-cons` (`tzSubj`: `[kon rub]`, `tom`, `flag`, `lat`, `tpS0`), both blocks
are made by `+emit` (`comp_emit`, `CompDoor.lean`: a plain `+oo` label):
* `tz_mean`: `?:  ?=(%mean kin.s)` goes on to `tpYN0` when `kin` is not `%mean`;
* `tz_pes`: `=^  pes  gen` (`tpYN0` to `tpYN3`) is `softPesM`, the ring `rin.s` any (`RinOk`: the
  ops `?~(rin.s [%jsp ..] [%jsf .. u.rin.s])`, `[%cal ..]` / `[%caf ..]`, `[%csl ..]` / `[%csf ..]` are
  `jumpOpR` / `callOpR` of it);
* `tz_fail`: `=^  fail  gen  (emit ~ kon %hop ~ pes)` (`tpYN4` to `tpYN7`).

The `%call` side of `pes` is cut at its pushes by `tools/gen/softtrycut.py` (`tzK0` .. `tzK19`,
`tz_nh1`, `CompSccLoopSoftTryCut.lean`), one lemma per push on `tzC` (the atoms pushed, last
first): `tz_k0`, `tz_k4`, `tz_k8` (`re`), `tz_k12` (`+emit` of the merge block), `tz_k16`
(`+flatten-need`), `tz_k17` (`+emir` of `plain.s`), `tz_k18` (`+emit` of the pessimistic call);
`tz_call_chain` composes them, `tz_pes_tail` is the `%tail` side. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The subject after `+soft-cons`: `[[kon rub] tom flag lat tpS0]`. -/
abbrev tzS (kon : List Pole) (rub : Nat) (TOM FLAG LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall)
    (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) : Noun :=
  C (tpKR kon rub) (C TOM (C FLAG (C LAT (tpS0 HD TR OPS CUT AXS o s g x ctx))))

/-- **`?:  ?=(%mean kin.s)`**: a `%tail` or `%call` goes on to `tpYN0`. -/
theorem tz_mean (kon : List Pole) (rub : Nat) (TOM FLAG LAT HD TR OPS CUT AXS : Noun) (o : Nat)
    (s : SoftCall) (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) (hk : s.kin = 0 ∨ s.kin = 1) :
    nock (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx) tpY6
      = nock (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx) tpYN0 := by
  conv => { lhs; arg 2; unfold tpY6 }
  rcases hk with hk | hk <;>
    simp [nock_exec, tpYT, Compiler.SoftCall.toNoun, hk, eqCode_atom, loob]

/-- **`pes` for a `%tail` call**: `(emit ~ ~ ?~(rin.s [%jsp b.s rub] [%jsf b.s rub u.rin.s]))`, the
model's `jumpOpR` of `rin.s`. -/
theorem tz_pes_tail {ctx : Noun} (hc : CompIn ctx) (kon : List Pole) (rub : Nat)
    (TOM FLAG LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall) (g : Gen (TreapMap mugF)) (x : GenRest)
    (hk : s.kin = 1) (hu : RinOk s.rin) :
    nock (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx) tpYN0
      = (emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩ g).bind fun p =>
          nock (C (A p.1) (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s p.2 x ctx)) tpYN4 := by
  have hD := comp_emit_at
  have hE := comp_emit x hc g ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩
  conv => { lhs; arg 2; unfold tpYN0 tpYN1 tpYN2 tpYN3 tpYNH1 tpYNH2 }
  cases hr : s.rin with
  | none =>
    simp only [hr, jumpOpR, Blob.toNoun, Termin.toNoun, listNoun, List.foldr, Tag.jsp] at hE ⊢
    cases he : emit ⟨[], [], Termin.jsp s.b rub⟩ g with
    | none =>
      rw [he] at hE
      simp only [Option.map_none] at hE
      simp only [tzS, tpS0, seS0, compCore, Option.bind_none] at hE ⊢
      generalize comp.door = Dr at hD hE ⊢
      simp [nock_exec, Compiler.SoftCall.toNoun, hk, hr, eqCode_atom, loob, hD, comp_emit_arm, hE]
    | some p =>
      rw [he] at hE
      simp only [Option.map_some] at hE
      simp only [tzS, tpS0, seS0, compCore, Option.bind_some] at hE ⊢
      generalize comp.door = Dr at hD hE ⊢
      simp [nock_exec, Compiler.SoftCall.toNoun, hk, hr, eqCode_atom, loob, hD, comp_emit_arm, hE]
  | some u =>
    have hu' : (ringOfNoun u).toNoun = u := by rw [hr] at hu; exact hu
    simp only [hr, jumpOpR, Blob.toNoun, Termin.toNoun, listNoun, List.foldr, Tag.jsf, hu'] at hE ⊢
    cases he : emit ⟨[], [], Termin.jsf s.b rub (ringOfNoun u)⟩ g with
    | none =>
      rw [he] at hE
      simp only [Option.map_none] at hE
      simp only [tzS, tpS0, seS0, compCore, Option.bind_none] at hE ⊢
      generalize comp.door = Dr at hD hE ⊢
      simp [nock_exec, Compiler.SoftCall.toNoun, hk, hr, eqCode_atom, loob, hD, comp_emit_arm, hE]
    | some p =>
      rw [he] at hE
      simp only [Option.map_some] at hE
      simp only [tzS, tpS0, seS0, compCore, Option.bind_some] at hE ⊢
      generalize comp.door = Dr at hD hE ⊢
      simp [nock_exec, Compiler.SoftCall.toNoun, hk, hr, eqCode_atom, loob, hD, comp_emit_arm, hE]

/-- **`fail`**: `=^  fail  gen  (emit ~ kon %hop ~ pes)` (`tpYN4` to `tpYN7`). -/
theorem tz_fail {ctx : Noun} (hc : CompIn ctx) (kon : List Pole) (rub PES : Nat)
    (TOM FLAG LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall) (g : Gen (TreapMap mugF)) (x : GenRest) :
    nock (C (A PES) (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx)) tpYN4
      = (emit ⟨[], kon, Termin.hop (jmp0 PES)⟩ g).bind fun p =>
          nock (C (A p.1) (C (A PES) (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s p.2 x ctx))) tpYN8 := by
  have hD := comp_emit_at
  have hE := comp_emit x hc g ⟨[], kon, Termin.hop (jmp0 PES)⟩
  conv => { lhs; arg 2; unfold tpYN4 tpYN5 tpYN6 tpYN7 tpYNH5 tpYNH6 }
  cases he : emit ⟨[], kon, Termin.hop (jmp0 PES)⟩ g with
  | none =>
    rw [he] at hE
    simp only [Blob.toNoun, Termin.toNoun, listNoun, List.foldr, Tag.hop, jmp0, Jmp.toNoun] at hE
    simp only [Option.map_none] at hE
    simp only [tzS, tpKR, tpS0, seS0, compCore, Option.bind_none] at hE ⊢
    generalize comp.door = Dr at hD hE ⊢
    generalize listNoun Pole.toNoun kon = KN at hE ⊢
    simp [nock_exec, hD, comp_emit_arm, hE]
  | some p =>
    rw [he] at hE
    simp only [Blob.toNoun, Termin.toNoun, listNoun, List.foldr, Tag.hop, jmp0, Jmp.toNoun] at hE
    simp only [Option.map_some] at hE
    simp only [tzS, tpKR, tpS0, seS0, compCore, Option.bind_some] at hE ⊢
    generalize comp.door = Dr at hD hE ⊢
    generalize listNoun Pole.toNoun kon = KN at hE ⊢
    simp [nock_exec, hD, comp_emit_arm, hE]

/-! ### The `%call` side of `pes` (`tpYNH1`, cut by `tools/gen/softtrycut.py`) -/

section call

variable {ctx : Noun} (hc : CompIn ctx) (kon : List Pole) (rub : Nat) (TOM FLAG LAT HD TR OPS CUT AXS : Noun)
  (o : Nat) (s : SoftCall) (x : GenRest)

/-- The subject of the `%call` side after the pushes `l` (the last first). -/
abbrev tzC (l : List Nat) (g : Gen (TreapMap mugF)) : Noun :=
  l.foldr (fun a S => C (A a) S) (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx)

include hc in
/-- `=^  pro-opt  gen  re`. -/
theorem tz_k0 (g : Gen (TreapMap mugF)) :
    nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [] g) tzK0
      = nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [g.re] { g with re := g.re + 1 }) tzK4 := by
  have hD := comp_re_at
  have hr := comp_re' ctx x g
  conv => { lhs; arg 2; unfold tzK0 tzK1 tzK2 tzK3 tzKH1 tzKH2 }
  simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore] at hr ⊢
  generalize comp.door = Dr at hD hr ⊢
  simp [nock_exec, hD, hr]

/-- `=^  pro-pes  gen  re`. -/
theorem tz_k4 (r1 : Nat) (g : Gen (TreapMap mugF)) :
    nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [r1] g) tzK4
      = nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [g.re, r1] { g with re := g.re + 1 })
          tzK8 := by
  have hD := comp_re_at
  have hr := comp_re' ctx x g
  conv => { lhs; arg 2; unfold tzK4 tzK5 tzK6 tzK7 tzKH5 tzKH6 }
  simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore] at hr ⊢
  generalize comp.door = Dr at hD hr ⊢
  simp [nock_exec, hD, hr]

/-- `=^  merged  gen  re`. -/
theorem tz_k8 (r1 r2 : Nat) (g : Gen (TreapMap mugF)) :
    nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [r2, r1] g) tzK8
      = nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [g.re, r2, r1]
          { g with re := g.re + 1 }) tzK12 := by
  have hD := comp_re_at
  have hr := comp_re' ctx x g
  conv => { lhs; arg 2; unfold tzK8 tzK9 tzK10 tzK11 tzKH9 tzKH10 }
  simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore] at hr ⊢
  generalize comp.door = Dr at hD hr ⊢
  simp [nock_exec, hD, hr]

include hc in
/-- `=^  merge  gen  (emit ~[merged] [%mov merged pro.s]~ %hop ~ out.s)`. -/
theorem tz_k12 (r1 r2 r3 : Nat) (g : Gen (TreapMap mugF)) :
    nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [r3, r2, r1] g) tzK12
      = (emit ⟨[r3], [Pole.mov r3 s.pro], Termin.hop (jmp0 s.out)⟩ g).bind fun p =>
          nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [p.1, r3, r2, r1] p.2) tzK16 := by
  have hD := comp_emit_at
  have he := comp_emit x hc g ⟨[r3], [Pole.mov r3 s.pro], Termin.hop (jmp0 s.out)⟩
  conv => { lhs; arg 2; unfold tzK12 tzK13 tzK14 tzK15 tzKH13 tzKH14 }
  cases e : emit ⟨[r3], [Pole.mov r3 s.pro], Termin.hop (jmp0 s.out)⟩ g with
  | none => simp [cd_emit_eq] at e
  | some p =>
    rw [e] at he
    simp only [Blob.toNoun, Termin.toNoun, Pole.toNoun, listNoun, List.foldr, Tag.hop, Tag.mov, jmp0, Jmp.toNoun,
      Option.map_some] at he
    simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some, Compiler.SoftCall.toNoun] at he ⊢
    generalize comp.door = Dr at hD he ⊢
    simp [nock_exec, hD, comp_emit_arm, he]

include hc in
/-- `sub-v`: `(flatten-need ned.s)`. -/
theorem tz_k16 (m r1 r2 r3 : Nat) (g : Gen (TreapMap mugF)) :
    nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [m, r3, r2, r1] g) tzK16
      = nock (C (listNoun A (flattenNeed s.ned))
          (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [m, r3, r2, r1] g)) tzK17 := by
  have hD := comp_fn_at
  have hf := comp_flatten_need hc (genNoun g x) s.ned
  conv => { lhs; arg 2; unfold tzK16 tzKH16 }
  simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore, Compiler.SoftCall.toNoun] at hf ⊢
  generalize comp.door = Dr at hD hf ⊢
  simp [nock_exec, hD, comp_fn_arm, hf]

include hc in
/-- `=.  gen  (emir plain.s ~ [?~(rin.s [%cal b.s sub-v pro-opt] [%caf .. u.rin.s])]~ %hop ~[`pro-opt] merge)`. -/
theorem tz_k17 (hu : RinOk s.rin) (m r1 r2 r3 : Nat) (g : Gen (TreapMap mugF)) :
    nock (C (listNoun A (flattenNeed s.ned))
        (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [m, r3, r2, r1] g)) tzK17
      = (emir s.plain ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) r1],
            Termin.hop ⟨[some r1], m⟩⟩ g).bind fun p =>
          nock (C (listNoun A (flattenNeed s.ned))
            (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [m, r3, r2, r1] p.2)) tzK18 := by
  have hD := comp_emir_at
  have he := comp_emir x hc g s.plain ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) r1],
    Termin.hop ⟨[some r1], m⟩⟩
  conv => { lhs; arg 2; unfold tzK17 tzKH17 }
  cases e : emir s.plain ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) r1],
      Termin.hop ⟨[some r1], m⟩⟩ g with
  | none => simp [emir] at e
  | some p =>
    rw [e] at he
    cases hr : s.rin with
    | none =>
      simp only [hr, callOpR, Blob.toNoun, Termin.toNoun, Pole.toNoun, listNoun, List.foldr, Tag.hop, Tag.cal,
        Jmp.toNoun, unitNoun, Option.map_some] at he ⊢
      simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some, Compiler.SoftCall.toNoun, hr] at he ⊢
      generalize comp.door = Dr at hD he ⊢
      generalize listNoun A (flattenNeed s.ned) = SV at he ⊢
      simp [nock_exec, hD, comp_emir_arm, he]
    | some u =>
      have hu' : (ringOfNoun u).toNoun = u := by rw [hr] at hu; exact hu
      simp only [hr, callOpR, Blob.toNoun, Termin.toNoun, Pole.toNoun, listNoun, List.foldr, Tag.hop, Tag.caf,
        Jmp.toNoun, unitNoun, Option.map_some, hu'] at he ⊢
      simp only [tzC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some, Compiler.SoftCall.toNoun, hr] at he ⊢
      generalize comp.door = Dr at hD he ⊢
      generalize listNoun A (flattenNeed s.ned) = SV at he ⊢
      simp [nock_exec, hD, comp_emir_arm, he]

include hc in
/-- The product: `(emit ~ [?~(rin.s [%csl b.s rub pro-pes] [%csf .. u.rin.s])]~ %hop ~[`pro-pes] merge)`. -/
theorem tz_k18 (hu : RinOk s.rin) (SV : Noun) (m r1 r2 r3 : Nat) (g : Gen (TreapMap mugF)) :
    nock (C SV (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [m, r3, r2, r1] g)) tzK18
      = (emit ⟨[], [callOpR s.b s.rin Option.none (some rub) [] r2], Termin.hop ⟨[some r2], m⟩⟩ g).map fun p =>
          C (A p.1) (genNoun p.2 x) := by
  have hD := comp_emit_at
  have hE := comp_emit x hc g ⟨[], [callOpR s.b s.rin Option.none (some rub) [] r2], Termin.hop ⟨[some r2], m⟩⟩
  conv => { lhs; arg 2; unfold tzK18 tzK19 }
  cases hr : s.rin with
  | none =>
    simp only [hr, callOpR, Blob.toNoun, Termin.toNoun, Pole.toNoun, listNoun, List.foldr, Tag.hop, Tag.csl,
      Jmp.toNoun, unitNoun] at hE ⊢
    simp only [tzC, List.foldr, tzS, tpKR, tpS0, seS0, compCore, Compiler.SoftCall.toNoun, hr] at hE ⊢
    generalize comp.door = Dr at hD hE ⊢
    simp [nock_exec, hD, comp_emit_arm, hE]
  | some u =>
    have hu' : (ringOfNoun u).toNoun = u := by rw [hr] at hu; exact hu
    simp only [hr, callOpR, Blob.toNoun, Termin.toNoun, Pole.toNoun, listNoun, List.foldr, Tag.hop, Tag.csf,
      Jmp.toNoun, unitNoun, hu'] at hE ⊢
    simp only [tzC, List.foldr, tzS, tpKR, tpS0, seS0, compCore, Compiler.SoftCall.toNoun, hr] at hE ⊢
    generalize comp.door = Dr at hD hE ⊢
    simp [nock_exec, hD, comp_emit_arm, hE]

include hc in
/-- **The `%call` side of `pes`** is `softPesM` (three `re`, the merge block, `+emir` of `plain.s`,
the pessimistic call by `+emit`), the ring any. -/
theorem tz_call_chain (hk : s.kin = 0) (hu : RinOk s.rin) (g : Gen (TreapMap mugF)) :
    nock (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx) tzK0
      = (softPesM s rub g).map fun p => C (A p.1) (genNoun p.2 x) := by
  show nock (tzC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [] g) tzK0 = _
  rw [tz_k0 hc, tz_k4, tz_k8, tz_k12 hc, cd_emit_eq]
  simp only [Option.bind_some]
  rw [tz_k16 hc, tz_k17 hc _ _ _ _ _ _ _ _ _ _ _ _ _ hu]
  cases hd : g.drop <;>
  · simp only [emir, hd, if_true, if_false, Option.bind_some, Bool.false_eq_true]
    rw [tz_k18 hc _ _ _ _ _ _ _ _ _ _ _ _ _ hu]
    simp [softPesM, hk, bind, StateT.bind, re, pure, StateT.pure, cd_emit_eq, emir, hd]

include hc in
/-- **`pes`** (`tpYN0` to `tpYN3`, line 5433) for a `%tail` or `%call`, the ring any: `softPesM`. -/
theorem tz_pes (hu : RinOk s.rin) (hk : s.kin = 0 ∨ s.kin = 1) (g : Gen (TreapMap mugF)) :
    nock (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx) tpYN0
      = (softPesM s rub g).bind fun p =>
          nock (C (A p.1) (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s p.2 x ctx)) tpYN4 := by
  rcases hk with hk | hk
  · have hcall := tz_call_chain hc kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x hk hu g
    conv => { lhs; arg 2; unfold tpYN0 tpYN1 tpYN2 tpYN3 tpYNH2 }
    rw [tz_nh1]
    cases e : (softPesM s rub g : Option (Nat × Gen (TreapMap mugF))) with
    | none =>
      rw [e] at hcall
      simp only [Option.map_none] at hcall
      simp only [tzS, tpKR, tpS0, seS0, compCore, Option.bind_none, Compiler.SoftCall.toNoun, hk,
        ↓reduceIte, Nat.zero_ne_one] at hcall ⊢
      simp [nock_exec, Compiler.SoftCall.toNoun, hk, eqCode_atom, hcall]
    | some p =>
      rw [e] at hcall
      simp only [Option.map_some] at hcall
      simp only [tzS, tpKR, tpS0, seS0, compCore, Option.bind_some, Compiler.SoftCall.toNoun, hk,
        ↓reduceIte, Nat.zero_ne_one] at hcall ⊢
      simp [nock_exec, Compiler.SoftCall.toNoun, hk, eqCode_atom, hcall]
  · rw [tz_pes_tail hc kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x hk hu]
    simp [softPesM, hk]

end call

end Compiler
end Formalization
