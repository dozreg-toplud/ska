import lemmas.Compiler.CompSccLoopSoftTryPes
import lemmas.Compiler.CompSccLoopSoftTryLat
import lemmas.Compiler.CompSccLoopSoftTryFlagLink

/-! # The `%mean` branch of the try path of `+soft-emit` (README Gaps 21.22)

On the subject after `+soft-cons` (`tzS`), at `kin.s = %mean` (kind 2) the `%6` of `tpY6` takes the
chain `tpYY` (lines 5411 to 5431 of the Hoon, cut by `tools/gen/softtrycut.py`); the pushes, on
`tmC l g` (the nouns pushed, the last first, over `tzS` at the state `g`):
* `tm_aux`: `?>  ?=(^ aux.s)` and `=/  [epil body]  aux.s` (`tpYY0`, `tpYYY0`);
* `tm_k1`: `=^  rum  gen  re`;
* `tm_k5`: `=^  join  gen  (emit ~[rum] ~ %hop ~ out.s)`;
* `tm_k9`: `=^  fail  gen  (emit ~ (snoc kon [%hdp %mean rub body]) [%hop ~[`rub] join])`;
* `tm_k13`, `tm_k14`: `pla`, `(~(got by blocks.gen) plain.s)`, and `?>  ?=([~ * %hop ~ *] pla)`;
* `tm_k15`: `=.  gen  (emir plain.s ~ body.pla %hop ~[~] join)`;
* `tm_k16`: `=^  f  gen  (flag(gen gen) fail)`, the model's `softFlag` (`ty_flag`);
* `tm_k20`, `tm_k21`: `epi`, `(~(got by blocks.gen) epil)`, and `?>  ?=([~ * %hop *] epi)`;
* `tm_k22`: `=^  epa  gen  (emit epi)`;
* `tm_k26`: `=^  epb  gen  (emit ~ [%hde %mean rum body]~ fin.epi)`;
* `tm_k30`: `(emir epil ~ ~ %brz f ~^epa ~^epb)`.
**`tm_mean`** composes them: the pill on `tpY6` at kind 2 is the model's `softEmitMean` with
`flag` the model's `softFlag`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A bind of `CM` whose first step is known. -/
theorem cm_bind_at {α β : Type} {x : CM (TreapMap mugF) α} {f : α → CM (TreapMap mugF) β}
    {g g' : Gen (TreapMap mugF)} {a : α} (hx : x g = some (a, g')) : (x >>= f) g = f a g' := by
  rw [bind_apply, hx]; rfl

/-- A bind of `CM` whose first step crashes. -/
theorem cm_bind_none {α β : Type} {x : CM (TreapMap mugF) α} {f : α → CM (TreapMap mugF) β}
    {g : Gen (TreapMap mugF)} (hx : x g = none) : (x >>= f) g = none := by
  rw [bind_apply, hx]; rfl

/-- `softEmitMean` at an `aux` that is there: its `do` block.  (The steps of `tm_mean` rewrite
this block one bind at a time, `cm_bind_at`: a `simp` that unfolds the binds makes a term the kernel
checks in half a minute.) -/
theorem softEmitMean_some (epil : Nat) (body : Noun) (out plain : Nat) (flag : Nat → CM (TreapMap mugF) Nat)
    (kon : List Pole) (rub : Nat) :
    softEmitMean (some (epil, body)) out plain flag kon rub = (do
      let rum ← re
      let join ← emit ⟨[rum], [], Termin.hop (jmp0 out)⟩
      let fail ← emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
      let pla ← blobAt plain
      if pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some [] then crashM else do
      emir plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
      let f ← flag fail
      let epi ← blobAt epil
      if epi.par ≠ [] ∨ hopJmp epi.fin = Option.none then crashM else do
      let epa ← emit epi
      let epb ← emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
      emir epil ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩) := rfl

section mean

variable {ctx : Noun} (hc : CompIn ctx) (kon : List Pole) (rub : Nat) (TOM FLAG LAT HD TR OPS CUT AXS : Noun)
  (o : Nat) (s : SoftCall) (x : GenRest)

/-- The subject of the `%mean` branch after the pushes `l` (the last first). -/
abbrev tmC (l : List Noun) (g : Gen (TreapMap mugF)) : Noun :=
  l.foldr (fun a S => C a S) (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx)

/-- **`?:  ?=(%mean kin.s)` at a `%mean`**, `?>  ?=(^ aux.s)` and the push of `aux.s`. -/
theorem tm_aux (hk : s.kin = 2) (g : Gen (TreapMap mugF)) :
    nock (tzS kon rub TOM FLAG LAT HD TR OPS CUT AXS o s g x ctx) tpY6
      = (s.aux).bind fun a =>
          nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [C (A a.1) a.2] g) tpYYY1 := by
  conv => { lhs; arg 2; unfold tpY6 tpYY0 tpYYY0 tpYYN0 }
  generalize tpYYY1 = Y
  generalize tpYN0 = N
  cases ha : s.aux with
  | none => simp [nock_exec, tpYT, Compiler.SoftCall.toNoun, hk, ha, auxNoun, eqCode_atom, loob]
  | some a =>
    obtain ⟨e, body⟩ := a
    simp [nock_exec, tpYT, Compiler.SoftCall.toNoun, hk, ha, auxNoun, eqCode_atom, loob]

/-- `=^  rum  gen  re`. -/
theorem tm_k1 (AUX : Noun) (g : Gen (TreapMap mugF)) :
    nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [AUX] g) tpYYY1
      = nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [A g.re, AUX]
          { g with re := g.re + 1 }) tpYYY5 := by
  have hD := comp_re_at
  have hr := comp_re' ctx x g
  conv => { lhs; arg 2; unfold tpYYY1 tpYYY2 tpYYY3 tpYYY4 tpYYYH2 tpYYYH3 }
  simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore] at hr ⊢
  generalize comp.door = Dr at hD hr ⊢
  simp [nock_exec, hD, hr]

include hc in
/-- `=^  join  gen  (emit ~[rum] ~ %hop ~ out.s)`. -/
theorem tm_k5 (rum : Nat) (AUX : Noun) (g : Gen (TreapMap mugF)) :
    nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [A rum, AUX] g) tpYYY5
      = (emit ⟨[rum], [], Termin.hop (jmp0 s.out)⟩ g).bind fun p =>
          nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [A p.1, A rum, AUX] p.2) tpYYY9 := by
  have hD := comp_emit_at
  have he := comp_emit x hc g ⟨[rum], [], Termin.hop (jmp0 s.out)⟩
  conv => { lhs; arg 2; unfold tpYYY5 tpYYY6 tpYYY7 tpYYY8 tpYYYH6 tpYYYH7 }
  cases e : emit ⟨[rum], [], Termin.hop (jmp0 s.out)⟩ g with
  | none => simp [cd_emit_eq] at e
  | some p =>
    rw [e] at he
    simp only [Blob.toNoun, Termin.toNoun, Pole.toNoun, listNoun, List.foldr, Tag.hop, jmp0, Jmp.toNoun,
      Option.map_some] at he
    simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some, Compiler.SoftCall.toNoun] at he ⊢
    generalize comp.door = Dr at hD he ⊢
    simp [nock_exec, hD, comp_emit_arm, he]

include hc in
/-- `=^  fail  gen  (emit ~ (snoc kon [%hdp %mean rub body]) [%hop ~[`rub] join])`. -/
theorem tm_k9 (join rum epil : Nat) (body : Noun) (g : Gen (TreapMap mugF)) :
    nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [A join, A rum, C (A epil) body] g) tpYYY9
      = (emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩ g).bind fun p =>
          nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
            [A p.1, A join, A rum, C (A epil) body] p.2) tpYYY13 := by
  have hD := comp_emit_at
  have he := comp_emit x hc g ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
  have hc' : slot? 262143 ctx = some layer2 := hc
  have hsa := snoc.arm_at
  have hwa : WeldIn layer2 := weld.arm_at
  have hs := snoc_gate layer2 hwa (kon.map Pole.toNoun) (Pole.toNoun (Pole.hdp Tag.mean rub body))
  rw [← List.map_singleton, ← List.map_append, ← cd_listNoun_listN, ← cd_listNoun_listN] at hs
  replace hs : nock (C snoc.battery (C (C (listNoun Pole.toNoun kon)
      (C (A 0x706468) (C (A 0x6e61656d) (C (A rub) body)))) layer2)) snoc.battery
      = some (listNoun Pole.toNoun (kon ++ [Pole.hdp Tag.mean rub body])) := hs
  have hb : Blob.toNoun ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
      = C (A 0) (C (listNoun Pole.toNoun (kon ++ [Pole.hdp Tag.mean rub body]))
          (C (A 0x706f68) (C (C (C (A 0) (A rub)) (A 0)) (A join)))) := rfl
  conv => { lhs; arg 2; unfold tpYYY9 tpYYY10 tpYYY11 tpYYY12 tpYYYH10 tpYYYH11 }
  cases e : emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩ g with
  | none => simp [cd_emit_eq] at e
  | some p =>
    rw [e, hb] at he
    simp only [Option.map_some] at he
    simp only [tmC, List.foldr, tzS, tpKR, tpS0, seS0, compCore, Option.bind_some] at he hs ⊢
    generalize comp.door = Dr at hD he ⊢
    generalize layer2 = L2 at hc' hsa hwa hs
    generalize listNoun Pole.toNoun (kon ++ [Pole.hdp Tag.mean rub body]) = KB at he hs ⊢
    simp [nock_exec, hD, comp_emit_arm, he, hc', hsa, ty_snoc_arm, hs]

include hc in
/-- `pla`: `(~(got by blocks.gen) plain.s)`. -/
theorem tm_k13 (a b c d : Noun) (g : Gen (TreapMap mugF)) :
    nock (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [a, b, c, d] g) tpYYY13
      = (HoonMap.get g.blocks s.plain).bind fun pla =>
          nock (C pla.toNoun (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [a, b, c, d] g))
            tpYYY14 := by
  have hget := getF_hoonMap Blob.toNoun g.blocks s.plain
  have hgc : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  conv => { lhs; arg 2; unfold tpYYY13 }
  simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore]
  generalize tpYYY14 = T1
  generalize comp.door = Dr
  cases e : HoonMap.get g.blocks s.plain with
  | none =>
    rw [e] at hget
    have hgot := got_gate_nil layer2 hgc (A s.plain) _ hget
    simp [tpYYYH13, nock_exec, genNoun, hc, by_arm, by.arm_at, by.got.arm_at, got_arm, hgot,
      Compiler.SoftCall.toNoun]
  | some b =>
    rw [e] at hget
    have hgot := got_gate layer2 hgc (A s.plain) _ _ hget
    simp [tpYYYH13, nock_exec, genNoun, hc, by_arm, by.arm_at, by.got.arm_at, got_arm, hgot,
      Compiler.SoftCall.toNoun]

/-- `?>  ?=([~ * %hop ~ *] pla)`. -/
theorem tm_k14 (pla : Blob) (S : Noun) :
    nock (C pla.toNoun S) tpYYY14
      = if pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some [] then none
        else nock (C pla.toNoun S) tpYYYY0 := by
  obtain ⟨par, body, fin⟩ := pla
  conv => { lhs; arg 2; unfold tpYYY14 }
  generalize tpYYYY0 = Y
  cases par with
  | cons p ps => simp [nock_exec, tpYYYT, seHedT, tpYYYN0, Blob.toNoun, listNoun]
  | nil =>
  cases fin with
  | hop t =>
    obtain ⟨args, there⟩ := t
    cases args with
    | nil => simp [nock_exec, tpYYYT, seHedT, tpYYYN0, Blob.toNoun, listNoun, Termin.toNoun, Jmp.toNoun, Tag.hop, hopJmp]
    | cons a as =>
      simp [nock_exec, tpYYYT, seHedT, tpYYYN0, Blob.toNoun, listNoun, Termin.toNoun, Jmp.toNoun, Tag.hop, hopJmp]
  | _ =>
    simp [nock_exec, tpYYYT, seHedT, tpYYYN0, Blob.toNoun, listNoun, Termin.toNoun, Tag.hop, Tag.clq, Tag.eqq, Tag.brn,
      Tag.brz, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, hopJmp]

include hc in
/-- `=.  gen  (emir plain.s ~ body.pla %hop ~[~] join)`. -/
theorem tm_k15 (pla : Blob) (fail join : Nat) (c d : Noun) (g : Gen (TreapMap mugF)) :
    nock (C pla.toNoun (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx) [A fail, A join, c, d] g))
        tpYYYY0
      = (emir s.plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩ g).bind fun p =>
          nock (C pla.toNoun (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
            [A fail, A join, c, d] p.2)) tpYYYY1 := by
  have hD := comp_emir_at
  have he := comp_emir x hc g s.plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
  have hb : Blob.toNoun ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
      = C (A 0) (C (listNoun Pole.toNoun pla.body) (C (A 0x706f68) (C (C (A 0) (A 0)) (A join)))) := rfl
  conv => { lhs; arg 2; unfold tpYYYY0 tpYYYYH0 }
  cases e : emir s.plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩ g with
  | none => simp [emir] at e
  | some p =>
    rw [e, hb] at he
    simp only [Option.map_some] at he
    simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some, Compiler.SoftCall.toNoun,
      Blob.toNoun] at he ⊢
    generalize comp.door = Dr at hD he ⊢
    generalize listNoun Pole.toNoun pla.body = PB at he ⊢
    simp [nock_exec, hD, comp_emir_arm, he]

include hc in
/-- `epi`: `(~(got by blocks.gen) epil)`. -/
theorem tm_k20 (F PLA a b c : Noun) (epil : Nat) (body : Noun) (g : Gen (TreapMap mugF)) :
    nock (C F (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
        [a, b, c, C (A epil) body] g))) tpYYYY5
      = (HoonMap.get g.blocks epil).bind fun epi =>
          nock (C epi.toNoun (C F (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
            [a, b, c, C (A epil) body] g)))) tpYYYY6 := by
  have hget := getF_hoonMap Blob.toNoun g.blocks epil
  have hgc : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  conv => { lhs; arg 2; unfold tpYYYY5 }
  simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore]
  generalize tpYYYY6 = T1
  generalize comp.door = Dr
  cases e : HoonMap.get g.blocks epil with
  | none =>
    rw [e] at hget
    have hgot := got_gate_nil layer2 hgc (A epil) _ hget
    simp [tpYYYYH5, nock_exec, genNoun, hc, by_arm, by.arm_at, by.got.arm_at, got_arm, hgot]
  | some b =>
    rw [e] at hget
    have hgot := got_gate layer2 hgc (A epil) _ _ hget
    simp [tpYYYYH5, nock_exec, genNoun, hc, by_arm, by.arm_at, by.got.arm_at, got_arm, hgot]

/-- `?>  ?=([~ * %hop *] epi)`. -/
theorem tm_k21 (epi : Blob) (S : Noun) :
    nock (C epi.toNoun S) tpYYYY6
      = if epi.par ≠ [] ∨ hopJmp epi.fin = Option.none then none else nock (C epi.toNoun S) tpYYYYY0 := by
  obtain ⟨par, body, fin⟩ := epi
  conv => { lhs; arg 2; unfold tpYYYY6 }
  generalize tpYYYYY0 = Y
  cases par with
  | cons p ps => simp [nock_exec, tpYYYYT, tpYYYYN0, Blob.toNoun, listNoun]
  | nil =>
  cases fin with
  | hop t => simp [nock_exec, tpYYYYT, tpYYYYN0, Blob.toNoun, listNoun, Termin.toNoun, Jmp.toNoun, Tag.hop, hopJmp]
  | _ =>
    simp [nock_exec, tpYYYYT, tpYYYYN0, Blob.toNoun, listNoun, Termin.toNoun, Tag.hop, Tag.clq, Tag.eqq, Tag.brn,
      Tag.brz, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, hopJmp]

include hc in
/-- `=^  epa  gen  (emit epi)`. -/
theorem tm_k22 (epi : Blob) (F PLA a b c d : Noun) (g : Gen (TreapMap mugF)) :
    nock (C epi.toNoun (C F (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
        [a, b, c, d] g)))) tpYYYYY0
      = (emit epi g).bind fun p =>
          nock (C (A p.1) (C epi.toNoun (C F (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
            [a, b, c, d] p.2))))) tpYYYYY4 := by
  have hD := comp_emit_at
  have he := comp_emit x hc g epi
  conv => { lhs; arg 2; unfold tpYYYYY0 tpYYYYY1 tpYYYYY2 tpYYYYY3 tpYYYYYH1 tpYYYYYH2 }
  cases e : emit epi g with
  | none => simp [cd_emit_eq] at e
  | some p =>
    rw [e] at he
    simp only [Option.map_some] at he
    simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some] at he ⊢
    generalize comp.door = Dr at hD he ⊢
    generalize epi.toNoun = EP at he ⊢
    simp [nock_exec, hD, comp_emit_arm, he]

include hc in
/-- `=^  epb  gen  (emit ~ [%hde %mean rum body]~ fin.epi)`. -/
theorem tm_k26 (epi : Blob) (epa : Nat) (F PLA a b : Noun) (rum epil : Nat) (body : Noun)
    (g : Gen (TreapMap mugF)) :
    nock (C (A epa) (C epi.toNoun (C F (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x (ctx := ctx)
        [a, b, A rum, C (A epil) body] g))))) tpYYYYY4
      = (emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩ g).bind fun p =>
          nock (C (A p.1) (C (A epa) (C epi.toNoun (C F (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x
            (ctx := ctx) [a, b, A rum, C (A epil) body] p.2)))))) tpYYYYY8 := by
  have hD := comp_emit_at
  have he := comp_emit x hc g ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
  have hb : Blob.toNoun ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
      = C (A 0) (C (C (C (A 0x656468) (C (A 0x6e61656d) (C (A rum) body))) (A 0)) epi.fin.toNoun) := rfl
  conv => { lhs; arg 2; unfold tpYYYYY4 tpYYYYY5 tpYYYYY6 tpYYYYY7 tpYYYYYH5 tpYYYYYH6 }
  cases e : emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩ g with
  | none => simp [cd_emit_eq] at e
  | some p =>
    rw [e, hb] at he
    simp only [Option.map_some] at he
    simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore, Option.bind_some, Blob.toNoun] at he ⊢
    generalize comp.door = Dr at hD he ⊢
    generalize epi.fin.toNoun = EF at he ⊢
    generalize listNoun Pole.toNoun epi.body = EB at he ⊢
    simp [nock_exec, hD, comp_emit_arm, he]

include hc in
/-- The product: `(emir epil ~ ~ %brz f ~^epa ~^epb)`. -/
theorem tm_k30 (epb epa : Nat) (EPI : Noun) (f : Nat) (PLA a b c : Noun) (epil : Nat) (body : Noun)
    (g : Gen (TreapMap mugF)) :
    nock (C (A epb) (C (A epa) (C EPI (C (A f) (C PLA (tmC kon rub TOM FLAG LAT HD TR OPS CUT AXS o s x
        (ctx := ctx) [a, b, c, C (A epil) body] g)))))) tpYYYYY8
      = (emir epil ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩ g).map fun p => genNoun p.2 x := by
  have hD := comp_emir_at
  have he := comp_emir x hc g epil ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩
  have hb : Blob.toNoun ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩
      = C (A 0) (C (A 0) (C (A 0x7a7262) (C (A f) (C (C (A 0) (A epa)) (C (A 0) (A epb)))))) := rfl
  conv => { lhs; arg 2; unfold tpYYYYY8 tpYYYYY9 }
  rw [hb] at he
  simp only [tmC, List.foldr, tzS, tpS0, seS0, compCore] at he ⊢
  generalize comp.door = Dr at hD he ⊢
  simp [nock_exec, hD, comp_emir_arm, he]

include hc in
/-- `=^  f  gen  (flag(gen gen) fail)`: the gate `flag` (pushed at an earlier `gen`, `g0`) with the
`gen` of now, slammed on `fail`: the model's `softFlag` (`ty_flag`). -/
theorem tm_k16 (h7 : slot? 7 ctx = some compK) (hed lat : Blob) (ht lt : Jmp) (hhf : hed.fin = Termin.hop ht)
    (hlf : lat.fin = Termin.hop lt) (ops : List Pole) (tries : List (Nat × Nat × Need)) (PLA : Noun)
    (fail : Nat) (b c d : Noun) (g0 g : Gen (TreapMap mugF)) :
    nock (C PLA (tmC kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun (listNoun seTopN tries)
        (listNoun Pole.toNoun ops) CUT AXS o s g0 x ctx))) lat.toNoun hed.toNoun (listNoun seTopN tries)
        (listNoun Pole.toNoun ops) CUT AXS o s x (ctx := ctx) [A fail, b, c, d] g)) tpYYYY1
      = (softFlag s ops tries ht lt fail g).bind fun q =>
          nock (C (A q.1) (C PLA (tmC kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun (listNoun seTopN tries)
            (listNoun Pole.toNoun ops) CUT AXS o s g0 x ctx))) lat.toNoun hed.toNoun (listNoun seTopN tries)
            (listNoun Pole.toNoun ops) CUT AXS o s x (ctx := ctx) [A fail, b, c, d] q.2))) tpYYYY5 := by
  have hF := ty_flag hc h7 x tpYH0Bat fail hed lat ht lt hhf hlf ops tries CUT AXS o s g
  rw [show tyF0 = tpYH0Bat from rfl] at hF
  conv => { lhs; arg 2; unfold tpYYYY1 tpYYYY2 tpYYYY3 tpYYYY4 tpYYYYH2 tpYYYYH3 }
  simp only [tmC, List.foldr, tzS, tpKR, tpFlagN, tpS0, seS0, compCore, tyFS] at hF ⊢
  generalize comp.door = Dr at hF ⊢
  generalize tpYH0Bat = FB at hF ⊢
  cases e : softFlag (Map := TreapMap mugF) s ops tries ht lt fail g with
  | none => rw [e] at hF; simp [nock_exec, hF]
  | some q => rw [e] at hF; simp [nock_exec, hF]

include hc in
/-- **The `%mean` branch of `+soft-emit`** (`tpY6` at kind 2, lines 5411 to 5431) is the model's
`softEmitMean`, its `flag` the model's `softFlag` on the head and last blocks of the bond. -/
theorem tm_mean (h7 : slot? 7 ctx = some compK) (hed lat : Blob) (ht lt : Jmp) (hhf : hed.fin = Termin.hop ht)
    (hlf : lat.fin = Termin.hop lt) (ops : List Pole) (tries : List (Nat × Nat × Need))
    (hk : s.kin = 2) (g0 g : Gen (TreapMap mugF)) :
    nock (tzS kon rub TOM (tpFlagN (C lat.toNoun (tpS0 hed.toNoun (listNoun seTopN tries)
        (listNoun Pole.toNoun ops) CUT AXS o s g0 x ctx))) lat.toNoun hed.toNoun (listNoun seTopN tries)
        (listNoun Pole.toNoun ops) CUT AXS o s g x ctx) tpY6
      = (softEmitMean s.aux s.out s.plain (fun fail => softFlag s ops tries ht lt fail) kon rub g).map
          fun p => genNoun p.2 x := by
  rw [tm_aux kon rub TOM _ _ _ _ _ CUT AXS o s x hk]
  cases ha : s.aux with
  | none => simp [softEmitMean, crashM]
  | some a =>
    obtain ⟨epil, body⟩ := a
    simp only [Option.bind_some]
    have hre : (re : CM (TreapMap mugF) Nat) g = some (g.re, { g with re := g.re + 1 }) := rfl
    rw [tm_k1]
    generalize ({ g with re := g.re + 1 } : Gen (TreapMap mugF)) = g1 at hre ⊢
    rw [tm_k5 hc]
    obtain ⟨⟨join, g2⟩, e2⟩ : ∃ p, emit ⟨[g.re], [], Termin.hop (jmp0 s.out)⟩ g1 = some p := ⟨_, cd_emit_eq _ _⟩
    rw [e2]
    simp only [Option.bind_some]
    rw [tm_k9 hc]
    obtain ⟨⟨fail, g3⟩, e3⟩ : ∃ p, emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body],
        Termin.hop ⟨[some rub], join⟩⟩ g2 = some p := ⟨_, cd_emit_eq _ _⟩
    rw [e3]
    simp only [Option.bind_some]
    rw [softEmitMean_some, cm_bind_at hre, cm_bind_at e2, cm_bind_at e3, tm_k13 hc]
    cases e4 : HoonMap.get g3.blocks s.plain with
    | none =>
      rw [cm_bind_none (show blobAt s.plain g3 = none by simp only [blobAt, e4, Option.map_none])]
      rfl
    | some pla =>
      rw [cm_bind_at (show blobAt s.plain g3 = some (pla, g3) by simp only [blobAt, e4, Option.map_some])]
      simp only [Option.bind_some]
      rw [tm_k14]
      by_cases h5 : pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some []
      · rw [if_pos h5, if_pos h5]; rfl
      · rw [if_neg h5, if_neg h5, tm_k15 hc]
        obtain ⟨⟨u, g4⟩, e6⟩ : ∃ p, emir s.plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩ g3 = some p :=
          ⟨_, rfl⟩
        rw [e6, cm_bind_at e6]
        simp only [Option.bind_some]
        rw [tm_k16 hc kon rub TOM CUT AXS o s x h7 hed lat ht lt hhf hlf ops tries]
        cases e7 : softFlag (Map := TreapMap mugF) s ops tries ht lt fail g4 with
        | none => rw [cm_bind_none e7]; rfl
        | some q =>
          obtain ⟨f, g5⟩ := q
          rw [cm_bind_at e7]
          simp only [Option.bind_some]
          rw [tm_k20 hc]
          cases e8 : HoonMap.get g5.blocks epil with
          | none =>
            rw [cm_bind_none (show blobAt epil g5 = none by simp only [blobAt, e8, Option.map_none])]
            rfl
          | some epi =>
            rw [cm_bind_at (show blobAt epil g5 = some (epi, g5) by simp only [blobAt, e8, Option.map_some])]
            simp only [Option.bind_some]
            rw [tm_k21]
            by_cases h9 : epi.par ≠ [] ∨ hopJmp epi.fin = Option.none
            · rw [if_pos h9, if_pos h9]; rfl
            · rw [if_neg h9, if_neg h9, tm_k22 hc]
              obtain ⟨⟨epa, g6⟩, e10⟩ : ∃ p, emit epi g5 = some p := ⟨_, cd_emit_eq _ _⟩
              rw [e10, cm_bind_at e10]
              simp only [Option.bind_some]
              rw [tm_k26 hc]
              obtain ⟨⟨epb, g7⟩, e11⟩ : ∃ p, emit ⟨[], [Pole.hde Tag.mean g.re body], epi.fin⟩ g6 = some p :=
                ⟨_, cd_emit_eq _ _⟩
              rw [e11, cm_bind_at e11]
              simp only [Option.bind_some]
              rw [tm_k30 hc]

end mean

end Compiler
end Formalization
