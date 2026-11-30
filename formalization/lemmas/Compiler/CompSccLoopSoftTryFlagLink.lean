import lemmas.Compiler.CompSccLoopSoftTryFlag

/-! # The gate `flag` linked: the `|` side of `+soft-free` (README Gaps 21.22)

The battery of `flag` (line 5370, `tpYH0Bat`, cut by `tools/gen/softflag.py` into `tyF0` ..,
its push 5 into `tyX0` .., with the traps `tyNTrap` (`fla`) and `tyLTrap` (the tries)) on the
subject `tyFS`: `[bat [fail [lat tpS0]]]`.
* `ty_count`: the trap of `fla` is `reN` (the flags, front to back);
* `ty_loop`: the trap of the tries is `softFlagLoop` (each try by `+soft-try`, `ty_try`);
* `ty_x`: the head of `=^  [first f]  gen` is `reN` then `softFlagLoop` on the flopped lists;
* **`ty_flag`**: the battery is the model's `softFlag`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The subject of the battery of `flag` (`B` its battery): `[B [fail [lat tpS0]]]`. -/
abbrev tyFS (B : Noun) (FAIL : Nat) (LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall)
    (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) : Noun :=
  C B (C (A FAIL) (C LAT (tpS0 HD TR OPS CUT AXS o s g x ctx)))

/-- The core of the trap of `fla`: `[trap [n [nxt [tops [f0 FS]]]]]`. -/
abbrev tyNS (n nxt f0 : Nat) (B : Noun) (FAIL : Nat) (LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall)
    (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) : Noun :=
  C tyNTrap (C (A n) (C (A nxt) (C TR (C (A f0) (tyFS B FAIL LAT HD TR OPS CUT AXS o s g x ctx)))))

/-- **The trap of `fla`** (`n` registers, front to back): `reN n`. -/
theorem ty_count {ctx : Noun} (hc : CompIn ctx) (x : GenRest) (B : Noun) (FAIL : Nat)
    (LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall) (nxt f0 : Nat) :
    ∀ (n : Nat) (g : Gen (TreapMap mugF)),
    nock (tyNS n nxt f0 B FAIL LAT HD TR OPS CUT AXS o s g x ctx) tyNTrap
      = (reN n g).map fun p => C (listNoun A p.1) (genNoun p.2 x) := by
  intro n
  induction n with
  | zero =>
    intro g
    conv => lhs; arg 2; unfold tyNTrap
    simp [nock_exec, reN, pure, StateT.pure, listNoun]
  | succ n ih =>
    intro g
    have hi := ih { g with re := g.re + 1 }
    have hD := comp_re_at
    have hr := comp_re' ctx x g
    have hc' : slot? 262143 ctx = some layer2 := hc
    have hl1 : slot? 524287 ctx = some layer1 := by
      have h := slot_bit 262143 (by decide) 1 (by decide) ctx
      rw [hc'] at h
      rw [show (524287 : Nat) = 2 * 262143 + 1 from rfl, h]
      exact (slot_three layer2).symm.trans layer2_layer1
    have hda := dec.arm_at
    have hdg := dec_gate layer1 (n + 1) (by omega)
    conv => lhs; arg 2; unfold tyNTrap
    simp only [tyNS, tyFS, tpS0, seS0, compCore] at hi hr ⊢
    generalize comp.door = Dr at hD hr hi ⊢
    generalize tyNTrap = T at hi ⊢
    generalize layer1 = L1 at hl1 hda hdg
    cases e : reN n { g with re := g.re + 1 } with
    | none =>
      rw [e] at hi
      simp [nock_exec, hD, hr, hl1, hda, dec_arm, hdg, hi, reN, e, re, bind, StateT.bind]
    | some p =>
      rw [e] at hi
      simp [nock_exec, hD, hr, hl1, hda, dec_arm, hdg, hi, reN, e, re, bind, StateT.bind, pure, StateT.pure,
        listNoun]

/-- The core of the trap of the tries: `[trap [fla [tops [fla0 [nxt [tops0 [f0 FS]]]]]]]` (`fla` and
`tops` the flopped lists the trap walks, `nxt` the block the next try goes on to). -/
abbrev tyLS (fl : List Nat) (l : List (Nat × Nat × Need)) (nxt : Nat) (FLA0 TOPS0 : Noun) (f0 : Nat) (B : Noun)
    (FAIL : Nat) (LAT HD TR OPS CUT AXS : Noun) (o : Nat) (s : SoftCall) (g : Gen (TreapMap mugF)) (x : GenRest)
    (ctx : Noun) : Noun :=
  C tyLTrap (C (listNoun A fl) (C (listNoun seTopN l) (C FLA0 (C (A nxt) (C TOPS0 (C (A f0)
    (tyFS B FAIL LAT HD TR OPS CUT AXS o s g x ctx)))))))

/-- **The trap of the tries**: `softFlagLoop`, each try by `+soft-try` (`ty_try`); the product
`[[first f] gen]`. -/
theorem ty_loop {ctx : Noun} (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) (x : GenRest)
    (FLA0 TOPS0 : Noun) (f0 : Nat) (B : Noun) (FAIL : Nat) (LAT HD TR OPS CUT AXS : Noun) (o : Nat)
    (s : SoftCall) :
    ∀ (l : List (Nat × Nat × Need)) (fl : List Nat) (nxt : Nat) (g : Gen (TreapMap mugF)),
    nock (tyLS fl l nxt FLA0 TOPS0 f0 B FAIL LAT HD TR OPS CUT AXS o s g x ctx) tyLTrap
      = (softFlagLoop f0 l fl nxt g).map fun p => C (C (A p.1.1) (A p.1.2)) (genNoun p.2 x) := by
  intro l
  induction l with
  | nil =>
    intro fl nxt g
    conv => lhs; arg 2; unfold tyLTrap
    simp [nock_exec, softFlagLoop, listNoun, pure, StateT.pure]
  | cons t l ih =>
    intro fl nxt g
    obtain ⟨q, r, ned⟩ := t
    cases fl with
    | nil =>
      conv => lhs; arg 2; unfold tyLTrap
      simp [nock_exec, softFlagLoop, listNoun, seTopN, crashM]
    | cons fh ft =>
      cases ft with
      | nil =>
        have hD := ty_st_at
        have hy := ty_try x r ned f0 fh nxt hc h7 g
        cases ey : softTry (Map := TreapMap mugF) r ned f0 fh nxt g with
        | none =>
          rw [ey] at hy
          conv => lhs; arg 2; unfold tyLTrap
          simp only [tyLS, tyFS, tpS0, seS0, compCore, tySam] at hy ⊢
          generalize comp.door = Dr at hD hy ⊢
          simp [nock_exec, softFlagLoop, listNoun, seTopN, hD, ty_st_arm, hy, ey, bind, StateT.bind]
        | some p =>
          obtain ⟨n', g'⟩ := p
          rw [ey] at hy
          have hi := ih [] n' g'
          conv => lhs; arg 2; unfold tyLTrap
          simp only [tyLS, tyFS, tpS0, seS0, compCore, tySam, listNoun] at hy hi ⊢
          generalize comp.door = Dr at hD hy hi ⊢
          generalize tyLTrap = T at hi ⊢
          cases e : softFlagLoop (Map := TreapMap mugF) f0 l [] n' g' with
          | none =>
            rw [e] at hi
            simp [nock_exec, softFlagLoop, listNoun, seTopN, hD, ty_st_arm, hy, ey, hi, e, bind, StateT.bind]
          | some p2 =>
            rw [e] at hi
            simp [nock_exec, softFlagLoop, listNoun, seTopN, hD, ty_st_arm, hy, ey, hi, e, bind, StateT.bind,
              pure, StateT.pure]
      | cons pf ps =>
        have hD := ty_st_at
        have hy := ty_try x r ned pf fh nxt hc h7 g
        cases ey : softTry (Map := TreapMap mugF) r ned pf fh nxt g with
        | none =>
          rw [ey] at hy
          conv => lhs; arg 2; unfold tyLTrap
          simp only [tyLS, tyFS, tpS0, seS0, compCore, tySam] at hy ⊢
          generalize comp.door = Dr at hD hy ⊢
          simp [nock_exec, softFlagLoop, listNoun, seTopN, hD, ty_st_arm, hy, ey, bind, StateT.bind]
        | some p =>
          obtain ⟨n', g'⟩ := p
          rw [ey] at hy
          have hi := ih (pf :: ps) n' g'
          conv => lhs; arg 2; unfold tyLTrap
          simp only [tyLS, tyFS, tpS0, seS0, compCore, tySam, listNoun] at hy hi ⊢
          generalize comp.door = Dr at hD hy hi ⊢
          generalize tyLTrap = T at hi ⊢
          cases e : softFlagLoop (Map := TreapMap mugF) f0 l (pf :: ps) n' g' with
          | none =>
            rw [e] at hi
            simp [nock_exec, softFlagLoop, listNoun, seTopN, hD, ty_st_arm, hy, ey, hi, e, bind, StateT.bind]
          | some p2 =>
            rw [e] at hi
            simp [nock_exec, softFlagLoop, listNoun, seTopN, hD, ty_st_arm, hy, ey, hi, e, bind, StateT.bind,
              pure, StateT.pure]

/-- **The head of `=^  [first f]  gen`** (push 5 of `flag`, `tyX0`): `tops` and `nxt`, the flags
`fla` by their trap (`reN`), the two lists flopped, then the trap of the tries (`softFlagLoop`). -/
theorem ty_x {ctx : Noun} (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) (x : GenRest) (B : Noun)
    (FAIL : Nat) (LAT : Noun) (hed : Blob) (ht : Jmp) (hhf : hed.fin = Termin.hop ht)
    (tries : List (Nat × Nat × Need)) (OPS CUT AXS : Noun) (o : Nat) (s : SoftCall) (f0 : Nat)
    (g : Gen (TreapMap mugF)) :
    nock (C (A f0) (tyFS B FAIL LAT hed.toNoun (listNoun seTopN tries) OPS CUT AXS o s g x ctx)) tyX0
      = ((reN tries.length g).bind fun p => softFlagLoop f0 tries.reverse p.1.reverse ht.there p.2).map
          fun p => C (C (A p.1.1) (A p.1.2)) (genNoun p.2 x) := by
  have hcount := ty_count hc x B FAIL LAT hed.toNoun (listNoun seTopN tries) OPS CUT AXS o s ht.there f0
    tries.length g
  obtain ⟨par, body, fin⟩ := hed
  simp only at hhf
  subst hhf
  obtain ⟨args, there⟩ := ht
  have hc' : slot? 262143 ctx = some layer2 := hc
  have hla := lent.arm_at
  have hlg := lent_gate layer2 (tries.map seTopN)
  have hfa := flop.arm_at
  have hho := homoIn_layer2
  have hfg := flop_gate layer2 homoIn_layer2 (tries.map seTopN)
  rw [← cd_listNoun_listN, List.length_map] at hlg
  rw [← cd_listNoun_listN, ← List.map_reverse, ← cd_listNoun_listN] at hfg
  cases e : reN (Map := TreapMap mugF) tries.length g with
  | none =>
    rw [e] at hcount
    conv => lhs; arg 2; unfold tyX0 tyX1 tyX2 tyX3 tyX4 tyXH4 tyNLent
    simp only [tyNS, tyFS, tpS0, seS0, compCore, Blob.toNoun, Termin.toNoun, Jmp.toNoun] at hcount ⊢
    generalize comp.door = Dr at hcount ⊢
    generalize tyNTrap = T at hcount ⊢
    generalize layer2 = L2 at hc' hla hlg hfa hho hfg
    simp [nock_exec, hc', hla, lent_arm, hlg, hcount, e]
  | some p =>
    obtain ⟨fla, g1⟩ := p
    rw [e] at hcount
    have hl := ty_loop hc h7 x (listNoun A fla) (listNoun seTopN tries) f0 B FAIL LAT
      (Blob.toNoun ⟨par, body, Termin.hop ⟨args, there⟩⟩) (listNoun seTopN tries) OPS CUT AXS o s tries.reverse
      fla.reverse there g1
    have hfg2 := flop_gate layer2 homoIn_layer2 (fla.map A)
    rw [← cd_listNoun_listN, ← List.map_reverse, ← cd_listNoun_listN] at hfg2
    conv => lhs; arg 2; unfold tyX0 tyX1 tyX2 tyX3 tyX4 tyXH4 tyNLent tyX5 tyX6 tyX7 tyX8 tyX9 tyXH9
    simp only [tyNS, tyLS, tyFS, tpS0, seS0, compCore, Blob.toNoun, Termin.toNoun, Jmp.toNoun] at hcount hl ⊢
    generalize comp.door = Dr at hcount hl ⊢
    generalize tyNTrap = T at hcount ⊢
    generalize tyLTrap = T' at hl ⊢
    generalize layer2 = L2 at hc' hla hlg hfa hho hfg hfg2
    simp [nock_exec, hc', hla, lent_arm, hlg, hcount, e, hfa, flop_arm, hho, hfg, hfg2, hl]

/-- Push 5 of `flag` is the head cut by `softflag.py`. -/
theorem ty_fh5 : tyFH5 = tyX0 := rfl

/-- **The battery of `flag`** (line 5370) on `fail`, with `hed` and `lat` the head and last blocks of
the bond (`%hop`s to `ht`, `lt`), `tries` and `ops` as `+soft-emit` pushed them: the model's
`softFlag` (the flag `f0`, the flags, the tries first, the head block to the first try, the last
block's `%brz` on the flag); the product `[f gen]`. -/
theorem ty_flag {ctx : Noun} (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) (x : GenRest) (B : Noun)
    (FAIL : Nat) (hed lat : Blob) (ht lt : Jmp) (hhf : hed.fin = Termin.hop ht) (hlf : lat.fin = Termin.hop lt)
    (ops : List Pole) (tries : List (Nat × Nat × Need)) (CUT AXS : Noun) (o : Nat) (s : SoftCall)
    (g : Gen (TreapMap mugF)) :
    nock (tyFS B FAIL lat.toNoun hed.toNoun (listNoun seTopN tries) (listNoun Pole.toNoun ops) CUT AXS o s g x ctx)
        tyF0
      = (softFlag s ops tries ht lt FAIL g).map fun q => C (A q.1) (genNoun q.2 x) := by
  have hD := comp_re_at
  have hr := comp_re' ctx x g
  have hX := ty_x hc h7 x B FAIL lat.toNoun hed ht hhf tries (listNoun Pole.toNoun ops) CUT AXS o s g.re
    { g with re := g.re + 1 }
  have hE := comp_emir_at
  obtain ⟨lpar, lbody, lfin⟩ := lat
  simp only at hlf
  subst hlf
  obtain ⟨largs, lthere⟩ := lt
  have hlt : Termin.toNoun (Termin.hop ⟨largs, lthere⟩)
      = C (A 0x706f68) (C (listNoun (unitNoun A) largs) (A lthere)) := rfl
  cases e0 : reN (Map := TreapMap mugF) tries.length { g with re := g.re + 1 } with
  | none =>
    rw [e0] at hX
    conv => lhs; arg 2; unfold tyF0 tyF1 tyF2 tyF3 tyF4 tyF5 tyFH1 tyFH2; rw [ty_fh5]
    simp only [tyFS, tpS0, seS0, compCore, Blob.toNoun, hlt, Option.bind_none, Option.map_none] at hr hX ⊢
    generalize comp.door = Dr at hD hr hX hE ⊢
    simp [nock_exec, hD, hr, hX, softFlag, e0, re, bind, StateT.bind]
  | some p0 =>
    obtain ⟨fla, g1⟩ := p0
    rw [e0] at hX
    simp only [Option.bind_some] at hX
    cases e : softFlagLoop (Map := TreapMap mugF) g.re tries.reverse fla.reverse ht.there g1 with
    | none =>
      rw [e] at hX
      conv => lhs; arg 2; unfold tyF0 tyF1 tyF2 tyF3 tyF4 tyF5 tyFH1 tyFH2; rw [ty_fh5]
      simp only [tyFS, tpS0, seS0, compCore, Blob.toNoun, hlt, Option.map_none] at hr hX ⊢
      generalize comp.door = Dr at hD hr hX hE ⊢
      simp [nock_exec, hD, hr, hX, softFlag, e0, e, re, bind, StateT.bind]
    | some p =>
      obtain ⟨⟨first, f⟩, g2⟩ := p
      rw [e] at hX
      simp only [Option.map_some] at hX
      have he1 := comp_emir x hc g2 s.head ⟨[], ops ++ [Pole.imm (A 0) g.re], Termin.hop (jmp0 first)⟩
      cases e1 : emir s.head ⟨[], ops ++ [Pole.imm (A 0) g.re], Termin.hop (jmp0 first)⟩ g2 with
      | none => simp [emir] at e1
      | some q1 =>
        obtain ⟨_, g3⟩ := q1
        rw [e1] at he1
        have he2 := comp_emir x hc g3 s.last ⟨[], [], Termin.brz f ⟨largs, lthere⟩ (jmp0 FAIL)⟩
        cases e2 : emir s.last ⟨[], [], Termin.brz f ⟨largs, lthere⟩ (jmp0 FAIL)⟩ g3 with
        | none => simp [emir] at e2
        | some q2 =>
          rw [e2] at he2
          have hc' : slot? 262143 ctx = some layer2 := hc
          have hsa := snoc.arm_at
          have hwa : WeldIn layer2 := weld.arm_at
          have hs := snoc_gate layer2 hwa (ops.map Pole.toNoun) (Pole.toNoun (Pole.imm (A 0) g.re))
          rw [← List.map_singleton, ← List.map_append, ← cd_listNoun_listN, ← cd_listNoun_listN] at hs
          replace hs : nock (C snoc.battery (C (C (listNoun Pole.toNoun ops) (C (A 7171433) (C (A 0) (A g.re))))
              layer2)) snoc.battery = some (listNoun Pole.toNoun (ops ++ [Pole.imm (A 0) g.re])) := hs
          have hh1 : Termin.toNoun (Termin.hop (jmp0 first)) = C (A 0x706f68) (C (A 0) (A first)) := rfl
          have hh2 : Termin.toNoun (Termin.brz f ⟨largs, lthere⟩ (jmp0 FAIL))
              = C (A 0x7a7262) (C (A f) (C (C (listNoun (unitNoun A) largs) (A lthere)) (C (A 0) (A FAIL)))) := rfl
          conv => lhs; arg 2; unfold tyF0 tyF1 tyF2 tyF3 tyF4 tyF5 tyF6 tyF7 tyF8 tyF9 tyFH1 tyFH2 tyFH6 tyFH8; rw [ty_fh5]
          simp only [Blob.toNoun, hh1, hh2, Option.map_some, listNoun] at he1 he2
          simp only [tyFS, tpS0, seS0, compCore, Blob.toNoun, hlt, Option.map_some,
            Compiler.SoftCall.toNoun] at hr hX he1 he2 hs ⊢
          generalize comp.door = Dr at hD hr hX hE he1 he2 ⊢
          generalize layer2 = L2 at hc' hsa hwa hs
          simp [nock_exec, hD, hr, hX, hE, comp_emir_arm, he1, he2, hc', hsa, ty_snoc_arm, hs, softFlag, e0, e,
            e1, e2, re, bind, StateT.bind, pure, StateT.pure, Pole.toNoun]

end Compiler
end Formalization
