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
/-- the arm `+compile-scc`, 61 cells. -/
def cscArm : Noun := armtab.«s6/compile-scc».arm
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
/-- the battery of the gate `+compile-scc`, 30 cells: axis `109` of `cscArm`. -/
def cscBat : Noun := (slot? 109 cscArm).getD (A 0)

theorem nyArm_eq : nyArm = (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) nyBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem cscArm_eq : cscArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (A 0))) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) (C (C (A 1) cscBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6363732d656c69706d6f63) (C (C (A 0) (A 0x7fff)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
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
theorem cscBat_eq : cscBat = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 2732) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem bDire_dsB : bDire = dsB := by kernel_rfl
theorem compK_cscArm : slot? armtab.«s6/compile-scc».cax compK = some cscArm := by kernel_rfl
theorem corB6_nyArm : slot? armtab.«s3/compiled-nary».cax (C corB6 (A 0)) = some nyArm := by kernel_rfl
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

/-! ## `+compiled-nary` linked -/

/-- The gate of `+compile-scc` slammed on a sample. -/
def cscG (SAM : Noun) : Option Noun := nock (C cscBat (C SAM compK)) cscBat

/-- The sample `[scc [code jets calls]:long-ska jets-hot cache]` of `+compile-scc`. -/
def cscSam (SCC CODE LSR JH CACHE : Noun) : Noun := C SCC (C (C CODE LSR) (C JH CACHE))

/-- The noun of a result of `+compile-scc`: `[(map bell straight) cache]`. -/
noncomputable def cscResNoun (r : FinMap Bell (Straight (TreapMap mugF)) × Cache FinMap (TreapMap mugF) (Noun × Noun)) :
    Noun :=
  C (r.1.toNoun Straight.toNoun) (cacheNoun r.2)

/-- **`+compile-scc` read back** (as `compileUnaryP` reads `+compile-unary`): the model result
whose noun the gate returns on the encoded sample, when there is one. -/
noncomputable def compileSccP (fl : Flags) (sc : FinMap Bell Unit) (L : LongB FinMap) (j h : Noun)
    (c : Cache FinMap (TreapMap mugF) (Noun × Noun)) :
    Option (FinMap Bell (Straight (TreapMap mugF)) × Cache FinMap (TreapMap mugF) (Noun × Noun)) :=
  open Classical in
  if hx : ∃ r, cscG (cscSam (FinMap.setNoun sc) (codeNoun fl L.code) (C j (callsNoun L)) h (cacheNoun c)) =
      some (cscResNoun r) then some (Classical.choose hx) else none

/-- **The image of `+compile-scc` at a state** (open; the analogue of `UnaryImageAt`): the
gate's product on the encoded sample, when it returns, is the noun of a model result. -/
def NaryImageAt (st : PSt) (sc : FinMap Bell Unit) : Prop :=
  ∀ out, cscG (cscSam (FinMap.setNoun sc) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long)) st.hot
    (cacheNoun st.cache)) = some out → ∃ r, out = cscResNoun r

/-- The arm `+compiled-nary` on an encoded state is its battery on `[func sc]`. -/
theorem naryRaw_enc (st : PSt) (func sc : Noun) :
    naryRaw (enc fl st) func sc = nock (C nyBat (C (C func sc) (C corB6 (C (stNoun fl st) corLib)))) nyBat := by
  have ha : slot? armtab.«s3/compiled-nary».cax (C corB6 (C (stNoun fl st) corLib)) = some nyArm := corB6_nyArm
  simp only [naryRaw, enc_slot3, Option.bind_some, gateAt, ha]
  rw [nyArm_eq]
  unfold slamG
  simp [nock_exec]

/-- **The hit**: `nary.cache` has `u` for `func`. -/
theorem naryRaw_hit (st : PSt) (func sc u : Noun)
    (h : getF mugF func (st.cache.nary.toNoun Straight.toNoun) = some (C (A 0) u)) :
    naryRaw (enc fl st) func sc = some (C u (cacheNoun st.cache)) := by
  have hgc : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hg := get_gate layer2 hgc func _ _ h
  have hL := corLib_hoon
  rw [naryRaw_enc, nyBat_eq]
  simp [nock_exec, nyGet_eq, nyHit_eq, stNoun, cacheNoun, by.arm_at, by_arm, by.get.arm_at, get_arm, hg, hL]

/-- **The slam of `+compile-scc`** in the miss, on the subject `[s battery sample core]`. -/
theorem ny_slam (st : PSt) (func sc s : Noun) :
    nock (C s (C nyBat (C (C func sc) (C corB6 (C (stNoun fl st) corLib))))) nyCsc =
      cscG (cscSam sc (codeNoun fl st.long.code) (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) := by
  have hK := corLib_compK
  have ha := compK_cscArm
  rw [cscArm_eq] at ha
  unfold armtab.«s6/compile-scc».cax at ha
  unfold cscG cscSam
  rw [nyCsc_eq]
  generalize cscBat = G at ha ⊢
  generalize compK = KC at hK ha ⊢
  generalize nyBat = NB
  generalize corLib = LIB at hK ⊢
  simp [nock_exec, stNoun, longNoun, callsNoun, hK, ha]

/-- **The miss**: `nary.cache` has nothing for `b`; the arm crashes where `+compile-scc` does,
and where it returns the noun of `r`, it returns the straight `r.1` has for `b` (a crash where
it has none: `+got:by`) with the cache `r.2`. -/
theorem naryRaw_miss (st : PSt) (b : Bell) (sc : Noun)
    (h : getF mugF b.toNoun (st.cache.nary.toNoun Straight.toNoun) = some (A 0)) :
    (cscG (cscSam sc (codeNoun fl st.long.code) (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) = none →
      naryRaw (enc fl st) b.toNoun sc = none) ∧
    ∀ r, cscG (cscSam sc (codeNoun fl st.long.code) (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) =
        some (cscResNoun r) →
      naryRaw (enc fl st) b.toNoun sc = (FinMap.get r.1 b).map fun s => C s.toNoun (cacheNoun r.2) := by
  have hgc : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hg := get_gate layer2 hgc _ _ _ h
  have hL := corLib_hoon
  have hs := ny_slam fl st b.toNoun sc (A 0)
  rw [naryRaw_enc]
  refine ⟨fun hn => ?_, fun r hr => ?_⟩ <;> conv => { lhs; arg 2; rw [nyBat_eq] }
  · rw [hn] at hs
    simp only [stNoun, cacheNoun] at hs
    simp [nock_exec, nyGet_eq, nyMiss_eq, stNoun, cacheNoun, by.arm_at, by_arm, by.get.arm_at, get_arm, hg, hL, hs]
  · rw [hr] at hs
    simp only [stNoun, cacheNoun] at hs
    have hgc2 : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
      ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
    have hgot := FinMap.getF_toNoun Straight.toNoun r.1 b
    cases e : FinMap.get r.1 b with
    | none =>
      rw [e] at hgot
      have hn : nock (C by.got.battery (C b.toNoun (C by.battery (C (r.1.toNoun Straight.toNoun) layer2))))
          by.got.battery = none := got_gate_nil layer2 hgc2 _ _ hgot
      simp [nock_exec, nyGet_eq, nyMiss_eq, nyGot_eq, stNoun, cacheNoun, cscResNoun, by.arm_at, by_arm,
        by.get.arm_at, get_arm, by.got.arm_at, got_arm, hg, hL, hs, hn]
    | some x =>
      rw [e] at hgot
      have hy : nock (C by.got.battery (C b.toNoun (C by.battery (C (r.1.toNoun Straight.toNoun) layer2))))
          by.got.battery = some x.toNoun := got_gate layer2 hgc2 _ _ _ hgot
      simp [nock_exec, nyGet_eq, nyMiss_eq, nyGot_eq, stNoun, cacheNoun, cscResNoun, by.arm_at, by_arm,
        by.get.arm_at, get_arm, by.got.arm_at, got_arm, hg, hL, hs, hy]

/-- **`+compiled-nary` linked at a state** (`CmpLinkAt` at `!m`): for every `Ar` whose
`compileScc` is the pill's read back, from the image of `+compile-scc` there. -/
theorem naryLinkAt_of (hA : Ar.compileScc = compileSccP fl) (st : PSt) (b : Bell) (sc : FinMap Bell Unit)
    (hI : NaryImageAt fl st sc) : CmpLinkAt fl Ar false st b sc := by
  unfold CmpLinkAt cmpP compiledNary
  simp only [Bool.false_eq_true, if_false]
  have hgt := FinMap.getF_toNoun Straight.toNoun st.cache.nary b
  cases e : Treap.get st.cache.nary b with
  | some s =>
    have e' : FinMap.get st.cache.nary b = some s := e
    rw [e'] at hgt
    rw [naryRaw_hit fl st b.toNoun (FinMap.setNoun sc) s.toNoun hgt]
    simp only [Option.bind_some, Option.map_some]
    rw [enc_edit119]
    rfl
  | none =>
    have e' : FinMap.get st.cache.nary b = none := e
    rw [e'] at hgt
    obtain ⟨hN, hS⟩ := naryRaw_miss fl st b (FinMap.setNoun sc) hgt
    rw [hA]
    unfold compileSccP
    by_cases hx : ∃ r, cscG (cscSam (FinMap.setNoun sc) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long))
        st.hot (cacheNoun st.cache)) = some (cscResNoun r)
    · rw [dif_pos hx]
      have hr := Classical.choose_spec hx
      generalize Classical.choose hx = r at hr
      rw [hS r hr]
      simp only [Option.bind_some]
      cases e2 : Treap.get r.1 b with
      | none =>
        have e2' : FinMap.get r.1 b = none := e2
        rw [e2']
        rfl
      | some x =>
        have e2' : FinMap.get r.1 b = some x := e2
        rw [e2']
        simp only [Option.map_some, Option.bind_some]
        rw [enc_edit119]
        rfl
    · rw [dif_neg hx]
      cases hc : cscG (cscSam (FinMap.setNoun sc) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long))
          st.hot (cacheNoun st.cache)) with
      | none => rw [hN hc]; rfl
      | some out =>
        obtain ⟨r, rfl⟩ := hI out hc
        exact absurd ⟨r, hc⟩ hx

/-! ## The image of `+compile-scc` is that of `+compile-scc-in` -/

/-- **`+compile-scc` is `road-pure` of `+compile-scc-in` on its own sample**: the gate returns
`y` exactly when `+compile-scc-in` does (`cu_rp_iff`, `csi_arm`).  The trap of `+compile-unary`
makes the same call on the same sample (`cu_csi_eq`). -/
theorem cscG_iff (SCC CODE LSR JH CACHE y : Noun) :
    cscG (cscSam SCC CODE LSR JH CACHE) = some y ↔
      nock (C csiBody (C (csiSam SCC (C CODE LSR) JH CACHE) compK)) csiBody = some y := by
  have hrp := cu_rp_in_K
  have hI := cu_rp_iff
  have ha := csi_at
  unfold armtab.«s6/compile-scc-in».cax at ha
  unfold cscG cscSam
  conv => { lhs; lhs; arg 2; rw [cscBat_eq] }
  generalize rpBat = RB at hrp hI ⊢
  generalize rpCtx = RC at hrp hI ⊢
  generalize rpSam = RS at hrp
  generalize compK = KC at hrp ha ⊢
  generalize cscBat = G
  simp only [nock_exec, hrp, Option.bind_some]
  rw [hI]
  unfold rpK csiSam
  simp [nock_exec, ha, csi_arm]

/-- **`NaryImageAt` from `+compile-scc-in`** (the way `unaryImageAt_of_gate` reads the gate of
`+compile-unary`): where `+compile-scc-in` returns `[NM CA]` on the state's sample, `NM` the noun
of a map of straights and `CA` the noun of a cache, the image holds. -/
theorem naryImageAt_of_csi {st : PSt} {sc : FinMap Bell Unit} {NM CA : Noun}
    (hcsi : nock (C csiBody (C (csiSam (FinMap.setNoun sc) (C (codeNoun fl st.long.code)
      (C st.jets (callsNoun st.long))) st.hot (cacheNoun st.cache)) compK)) csiBody = some (C NM CA))
    (hNM : ∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun)
    (hCA : ∃ c : Cache FinMap (TreapMap mugF) (Noun × Noun), CA = cacheNoun c) : NaryImageAt fl st sc := by
  intro out ho
  rw [cscG_iff, hcsi] at ho
  obtain rfl := Option.some.inj ho
  obtain ⟨m, rfl⟩ := hNM
  obtain ⟨c, rfl⟩ := hCA
  exact ⟨(m, c), rfl⟩

end Compiler
end Formalization
