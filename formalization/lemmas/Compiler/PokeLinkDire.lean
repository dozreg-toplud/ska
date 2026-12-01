import lemmas.Compiler.PokeLinkFast
import lemmas.Compiler.CompUnaryMiss

/-!
# The `%dire` branch of the pill's `+poke`, by Hoon path (track P, README Gaps 23)

The last case of the dispatch of `+poke` (`s2/poke/$`, `dsB`, 122 cells, cut by
`tools/gen/direcut.py`):

    %dire
      =^  scc  sccs.cache.state  (scc-of b.ovo calls.long-ska.state sccs.cache.state)
      =^  straight  cache.state  ~>  %ska
        ?:  mono.ovo  (compiled-mono b.ovo scc)
        (compiled-nary b.ovo scc)
      =/  out  ~>(%ska (optimize straight))
      [[%ir b.ovo out ~] ..poke]

* `dsB_run`: the branch on a core with the pill's layout is `sccP`, then `cmpP m` (`monoP` at
  `m`, the new `+compiled-nary` callee at `!m`), then `+optimize`;
* `cmpP`: the callee at the flag, `cmpP true = monoP`; `CmpLinkAt` its link at a state
  (`MonoLinkAt` at `m`, the same equation for `compiledNary` at `!m`);
* **`pokeN_dire`**: the pill's `+poke` on a `%dire` whose bell `+validate-bell` keeps is the
  model's `pokeS` (its `compileStep`), from the link of `+scc-of`, `CmpLinkAt` at the state
  `+scc-of` returns, and `+optimize` on what the callee returns; a bell it rejects crashes
  (`pokeDireBad`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

set_option linter.unusedVariables false

-- BEGIN gen direcut
/-- the arm `+compiled-nary`, 117 cells. -/
def nyArm : Noun := armtab.«s3/compiled-nary».arm
/-- the `%dire` branch, 122 cells: axis `4095` of `fsPoke`. -/
def dsB : Noun := (slot? 4095 fsPoke).getD (A 0)
/-- `(scc-of b.ovo calls.long-ska.state sccs.cache.state)`, 19 cells: axis `126` of `dsB`. -/
def dsScc : Noun := (slot? 126 dsB).getD (A 0)
/-- `(compiled-mono b.ovo scc)`, 14 cells: axis `4194174` of `dsB`. -/
def dsMono : Noun := (slot? 4194174 dsB).getD (A 0)
/-- `(compiled-nary b.ovo scc)`, 14 cells: axis `4194175` of `dsB`. -/
def dsNary : Noun := (slot? 4194175 dsB).getD (A 0)
/-- `~>(%ska (optimize straight))`, 14 cells: axis `2097150` of `dsB`. -/
def dsOpt : Noun := (slot? 2097150 dsB).getD (A 0)
/-- `[[%ir b.ovo out ~] ..poke]`, 9 cells: axis `2097151` of `dsB`. -/
def dsOut : Noun := (slot? 2097151 dsB).getD (A 0)
/-- the battery of `+compiled-nary`, 107 cells: axis `29` of `nyArm`. -/
def nyBat : Noun := (slot? 29 nyArm).getD (A 0)
/-- `s=(~(get by nary.cache.state) b)`, 21 cells: axis `6` of `nyBat`. -/
def nyGet : Noun := (slot? 6 nyBat).getD (A 0)
/-- `[u.s cache.state]`, 3 cells: axis `63` of `nyBat`. -/
def nyHit : Noun := (slot? 63 nyBat).getD (A 0)
/-- the miss: `+compile-scc`, the write of `cache.state`, `+got:by`, 71 cells: axis `62` of `nyBat`. -/
def nyMiss : Noun := (slot? 62 nyBat).getD (A 0)
/-- `(compile-scc [scc [code jets calls]:long-ska.state jets-hot.state cache.state])`, 31 cells: axis `30` of `nyMiss`. -/
def nyCsc : Noun := (slot? 30 nyMiss).getD (A 0)
/-- `(~(got by m) b)`, 21 cells: axis `1022` of `nyMiss`. -/
def nyGot : Noun := (slot? 1022 nyMiss).getD (A 0)

theorem nyArm_eq : nyArm = (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) nyBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem dsB_eq : dsB = (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x65726964)) (C (A 0) (A 4))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C dsScc (C (A 7) (C (C (A 10) (C (C (A 0x3fbe) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 11) (C (A 0x616b73) (C (A 6) (C (C (A 0) (A 27)) (C dsMono dsNary))))))) (C (A 7) (C (C (A 10) (C (C (A 4087) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C dsOpt dsOut)))))))))))))))))))) := by kernel_rfl
theorem dsScc_eq : dsScc = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x1777f) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (C (A 0) (A 0x3fae)) (C (A 0) (A 0x3fbe))))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem dsMono_eq : dsMono = (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem dsNary_eq : dsNary = (C (A 8) (C (C (A 9) (C (A 11) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem dsOpt_eq : dsOpt = (C (A 11) (C (A 0x616b73) (C (A 8) (C (C (A 9) (C (A 2941) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem dsOut_eq : dsOut = (C (C (C (A 1) (A 0x7269)) (C (C (A 0) (A 122)) (C (C (A 0) (A 2)) (C (A 1) (A 0))))) (C (A 0) (A 127))) := by kernel_rfl
theorem nyBat_eq : nyBat = (C (A 8) (C nyGet (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C nyMiss nyHit))))) := by kernel_rfl
theorem nyGet_eq : nyGet = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1006))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem nyHit_eq : nyHit = (C (C (A 0) (A 5)) (C (A 0) (A 503))) := by kernel_rfl
theorem nyMiss_eq : nyMiss = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C nyCsc (C (A 7) (C (C (A 10) (C (C (A 1015) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C nyGot (C (A 0) (A 1015))))))))))) := by kernel_rfl
theorem nyCsc_eq : nyCsc = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x1777e) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 29)) (C (C (A 7) (C (C (A 0) (A 250)) (C (C (A 0) (A 14)) (C (C (A 0) (A 2)) (C (A 0) (A 30)))))) (C (C (A 0) (A 502)) (C (A 0) (A 503)))))))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem nyGot_eq : nyGot = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bDire_dsB : bDire = dsB := by kernel_rfl
-- END gen direcut

/-! ## The callee at the flag -/

/-- `(compiled-nary func scc)`: the arm `+compiled-nary` of the core at axis `3` (it holds the
state). -/
def naryRaw (cr func sc : Noun) : Option Noun :=
  (slot? 3 cr).bind fun c => (gateAt c armtab.«s3/compiled-nary».cax).bind fun g => slamG g (C func sc)

/-- **The callee of the `%dire` branch at the flag `m`**: `(compiled-mono func scc)` at `m`,
`(compiled-nary func scc)` at `!m`, the product `[straight cache]` taken apart and the cache
written into the core. -/
def cmpP (m : Bool) (cr func sc : Noun) : Option (Noun × Noun) :=
  (if m then monoRaw cr func sc else naryRaw cr func sc).bind fun r => match r with
    | Noun.cell str K' => (edit? 119 K' cr).map fun c => (str, c)
    | _ => none

theorem cmpP_true : cmpP true = monoP := rfl

variable (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))

/-- **The callee's link at a state**: `cmpP m` is the model's `+compiled-mono` at `m`
(`MonoLinkAt`) and its `+compiled-nary` at `!m`. -/
def CmpLinkAt (m : Bool) (st : PSt) (b : Bell) (sc : FinMap Bell Unit) : Prop :=
  cmpP m (enc fl st) b.toNoun (FinMap.setNoun sc) =
    (if m then compiledMono Ar st b sc else compiledNary Ar st b sc).map fun p =>
      (p.1.toNoun, enc fl { st with cache := p.2 })

theorem cmpLinkAt_true (st : PSt) (b : Bell) (sc : FinMap Bell Unit) :
    CmpLinkAt fl Ar true st b sc ↔ MonoLinkAt fl Ar st b sc := Iff.rfl

/-! ## The branch on a core with the pill's layout -/

/-- The core `[b2 b6 [z L ho na mo sc rest] lib]`: the state `[%0 long-ska jets-hot cache]`
written out over the library. -/
def dcr (b2 b6 z L ho na mo sc rest lib : Noun) : Noun :=
  C b2 (C b6 (C (C z (C L (C ho (C na (C mo (C sc rest)))))) lib))

section Glue
variable (b2 b6 z L ho na mo sc rest lib : Noun)

theorem ds_scc_call (b mf ib ovo : Noun) :
    nock (C (C (A Tag.dire) (C b mf)) (C ib (C ovo (dcr b2 b6 z L ho na mo sc rest lib)))) dsScc =
      sccRaw (dcr b2 b6 z L ho na mo sc rest lib) b := by
  rw [dsScc_eq]
  unfold sccRaw gateAt slamG dcr
  simp only [nock_exec, Option.bind_assoc]

theorem ds_mono_call (q b mf ib ovo : Noun) :
    nock (C q (C (C (A Tag.dire) (C b mf)) (C ib (C ovo (dcr b2 b6 z L ho na mo sc rest lib))))) dsMono =
      monoRaw (dcr b2 b6 z L ho na mo sc rest lib) b q := by
  rw [dsMono_eq]
  unfold monoRaw gateAt slamG dcr
  simp only [nock_exec, Option.bind_assoc]

theorem ds_nary_call (q b mf ib ovo : Noun) :
    nock (C q (C (C (A Tag.dire) (C b mf)) (C ib (C ovo (dcr b2 b6 z L ho na mo sc rest lib))))) dsNary =
      naryRaw (dcr b2 b6 z L ho na mo sc rest lib) b q := by
  rw [dsNary_eq]
  unfold naryRaw gateAt slamG dcr armtab.«s3/compiled-nary».cax
  simp only [nock_exec, Option.bind_assoc]

theorem ds_opt_call (oc str q b mf ib ovo ST : Noun) (hoc : slot? 3 lib = some oc) :
    nock (C str (C q (C (C (A Tag.dire) (C b mf)) (C ib (C ovo (C b2 (C b6 (C ST lib)))))))) dsOpt =
      slamAt oc armtab.«s5/optimize».cax str := by
  rw [dsOpt_eq]
  unfold slamAt
  simp only [nock_exec, Option.bind_assoc, hoc, Option.bind_some]

/-- **The `%dire` branch is `+scc-of`, the callee at the flag, `+optimize`**, on a core with
the pill's layout (the state's parts and the library are variables). -/
theorem dsB_run (oc b ib ovo : Noun) (m : Bool) (hoc : slot? 3 lib = some oc) :
    nock (C (C (A Tag.dire) (C b (flag m))) (C ib (C ovo (dcr b2 b6 z L ho na mo sc rest lib)))) dsB =
      (sccP (dcr b2 b6 z L ho na mo sc rest lib) b).bind fun q => (cmpP m q.2 b q.1).bind fun p =>
        (slamAt oc armtab.«s5/optimize».cax p.1).map fun out => C (C (A Tag.ir) (C b (C out (A 0)))) p.2 := by
  have hS := ds_scc_call b2 b6 z L ho na mo sc rest lib b (flag m) ib ovo
  have hO := fun str q ST => ds_opt_call b2 b6 lib oc str q b (flag m) ib ovo ST hoc
  unfold sccP
  rw [dsB_eq]
  rcases e5 : sccRaw (dcr b2 b6 z L ho na mo sc rest lib) b with _ | _ | ⟨q, sccs'⟩
  · simp only [nock_exec, hS, e5, Option.bind_none]
  · simp only [nock_exec, hS, e5, Option.bind_none, Option.bind_some, Option.bind_fun_none]
  · have hM := ds_mono_call b2 b6 z L ho na mo sccs' rest lib q b (flag m) ib ovo
    have hN := ds_nary_call b2 b6 z L ho na mo sccs' rest lib q b (flag m) ib ovo
    have hE : edit? 958 sccs' (dcr b2 b6 z L ho na mo sc rest lib) = some (dcr b2 b6 z L ho na mo sccs' rest lib) := by
      simp [dcr, nock_exec]
    unfold cmpP
    simp only [hE, Option.map_some, Option.bind_some]
    unfold dcr at hS hM hN e5 ⊢
    cases m with
    | true =>
      simp only [flag, if_true] at hS hM hN hO ⊢
      rcases e6 : monoRaw (C b2 (C b6 (C (C z (C L (C ho (C na (C mo (C sccs' rest)))))) lib))) b q with
        _ | _ | ⟨str, K'⟩
      · simp [nock_exec, hS, e5, hM, e6]
      · simp [nock_exec, hS, e5, hM, e6]
      · cases e7 : slamAt oc armtab.«s5/optimize».cax str <;> simp [nock_exec, hS, e5, hM, e6, hO, e7, dsOut_eq, Tag.ir]
    | false =>
      simp only [flag, Bool.false_eq_true, if_false] at hS hM hN hO ⊢
      rcases e6 : naryRaw (C b2 (C b6 (C (C z (C L (C ho (C na (C mo (C sccs' rest)))))) lib))) b q with
        _ | _ | ⟨str, K'⟩
      · simp [nock_exec, hS, e5, hN, e6]
      · simp [nock_exec, hS, e5, hN, e6]
      · cases e7 : slamAt oc armtab.«s5/optimize».cax str <;> simp [nock_exec, hS, e5, hN, e6, hO, e7, dsOut_eq, Tag.ir]

end Glue

/-! ## The branch on encoded states -/

/-- The validation push of the inner `+poke` on a `%dire`: the ovum with the bell that
`+validate-bell` returns, a crash where it rejects it. -/
theorem ipokeB_dire {cr : Noun} (h15 : slot? 15 cr = some vcore) (bn : Noun) (m : Bool) :
    nock (C ipokeBat (C (C (A Tag.dire) (C bn (flag m))) cr)) ipokeB =
      (Bell.ofNoun? bn).map fun bb => C (A Tag.dire) (C bb.toNoun (flag m)) := by
  unfold ipokeB
  simp only [nock_exec, h15, vcore_ovum, gateArm_run, vovum_dire vcore vcore_cape vcore_bell]

/-- The dispatch sends a `%dire` to the `%dire` branch (the last case, with no test). -/
theorem ipokeR_dire (tl ib ovo cr : Noun) :
    nock (C (C (A Tag.dire) tl) (C ib (C ovo cr))) ipokeR = nock (C (C (A Tag.dire) tl) (C ib (C ovo cr))) bDire := by
  rw [ipokeR_eq]
  simp [nock_exec, pick_eqCode, Tag.jets, Tag.fast, Tag.full, Tag.dire]

theorem enc_dcr (st : PSt) : enc fl st = dcr corB2 corB6 (A 0) (longNoun fl st.jets st.long) st.hot
    (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun)
    (st.cache.sccs.toNoun FinMap.setNoun) (C st.cache.rest.1 st.cache.rest.2) corLib := rfl

/-- **`pokeModel` on a `%dire`**, at a state: the pill's inner `+poke` is
`liftPoke (enc fl) (pokeS Ar)` on a `%dire` whose bell `+validate-bell` keeps, from the link of
`+scc-of` (`SccLink`), the callee's link at the state `+scc-of` returns (`CmpLinkAt`) and the
link of `+optimize` on what the callee returns. -/
theorem pokeN_dire (st : PSt) (b : Bell) (m : Bool) (hb : Bell.ofNoun? b.toNoun = some b)
    (hC : SccLink fl Ar sccP)
    (hM : ∀ q, Ar.sccOf b st.long st.cache.sccs = some q →
      CmpLinkAt fl Ar m { st with cache := { st.cache with sccs := q.2 } } b q.1)
    (hO : ∀ q p, Ar.sccOf b st.long st.cache.sccs = some q →
      (if m then compiledMono Ar { st with cache := { st.cache with sccs := q.2 } } b q.1
        else compiledNary Ar { st with cache := { st.cache with sccs := q.2 } } b q.1) = some p →
      optP p.1.toNoun = some (Ar.optimize p.1).toNoun) :
    pokeN (enc fl st) (Ovum.dire b m).toNoun =
      (liftPoke (enc fl) (pokeS Ar) (enc fl st) (Ovum.dire b m)).map fun r => C r.1.toNoun r.2 := by
  have hov : (Ovum.dire b m).toNoun = C (A Tag.dire) (C b.toNoun (flag m)) := rfl
  rw [hov, pokeN_eq (enc_slot2 fl st), nock_eight ipokeBat_eq, ipokeB_dire (enc_slot15 fl st), hb,
    Option.map_some, Option.bind_some, ipokeR_dire, bDire_dsB, enc_dcr fl st,
    dsB_run _ _ _ _ _ _ _ _ _ _ optC _ _ _ m corLib_opt, ← enc_dcr fl st, liftPoke_enc_fl]
  simp only [pokeS, compileStep]
  rw [hC st b]
  cases e3 : Ar.sccOf b st.long st.cache.sccs with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some]
    have hq := hM q e3
    unfold CmpLinkAt at hq
    rw [hq]
    cases e4 : (if m then compiledMono Ar { st with cache := { st.cache with sccs := q.2 } } b q.1
        else compiledNary Ar { st with cache := { st.cache with sccs := q.2 } } b q.1) with
    | none => rfl
    | some p =>
      have ho : slamAt optC armtab.«s5/optimize».cax p.1.toNoun = optP p.1.toNoun := rfl
      simp only [Option.map_some, Option.bind_some, ho, hO q p e3 e4]
      simp [Prod.toNoun]

end Compiler
end Formalization
