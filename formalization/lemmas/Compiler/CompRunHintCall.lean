import lemmas.Compiler.CompRunHintClass
import lemmas.Compiler.CompRunHint12
import lemmas.Compiler.CompRunKeyPlain
import lemmas.Compiler.CompRunTClass
import lemmas.Compiler.CompRunTNGClass

/-!
# The run link with hints inside direct calls: the class `HintOkC` (README Gaps 25)

`HintOkC` is `HintOk` (`CompRunHintClass.lean`) with the parts `p`, `q` of a
direct call `[2 p q [~ b ~]]` in the class themselves, so with hints, in
place of hint-free `DirOk` parts.  `HintCallsC` asks `CallOk` of every direct
call, also those under a hint (`HintCalls` stopped at a direct call with
`DirCalls`, which does not look under a hint), and `HintSoundC` is
`HintSound` with the parts of a direct call; since the same session all
three also take `[12 p q]` (`partH_n12`, `CompRunHint12.lean`).

* `partRTR_of_partH`, `caseDMR_runLCHR`, **`partH_n2_key`** (track K): the direct call at ANY memo
  key with hinted parts, from the ring link generic in the run (`comp_run_n2_directXTTG`,
  `res_n2_directMR`) at `R = runLCHR env snd true msup` (the hinted run through rings,
  `Ska/CompRingRunH.lean`) and `rin = env.ring b`, threaded (any `Y` with `YOk`), `CallOkTG`: the
  call may miss and its callee may have a ring (K13).
* **`comp_run_hintC`**: every member whose direct calls meet `CallOkTG` (at their memo key) and
  whose kept hints meet `SoundAt` is a threaded part (`PartRTR .. (runLCHR env snd true msup)`, any
  `Y` with `YOk`) at `XMo mo E msup`, either `mono` (K18); the structural cases by the threaded copies of
  `CompRunHint*.lean` (`tools/gen/runhintr.py`), the call case by `partH_n2_key`.  The old
  statement (`PartH`, `CallOk`) is the instance `Y = (· = ·)` (`partH_iff`, `callOkT_of`,
  `callOkTG_of_T`).  The keyless call against the no-ring run (`CompRunHintDir.lean`, track Q) is
  gone: it was the `callDM` form, superseded by `partH_n2_key` since K10.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- A `PartH` is a threaded part against `runLCHR env snd true msup` for any reflexive `Y`. -/
theorem partRTR_of_partH {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {msup : Option Nomm}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hY : ∀ x, Y x x) {n : Nomm}
    {region : List Nat} (P : PartH env snd msup ctx X n region) :
    PartRTR env msup ctx X Y n region (runLCHR env snd true msup) :=
  ⟨fun goal g hi => crxt_of_x hY (P.link goal g hi), P.res, P.past⟩

/-- **The hinted run's case `%2` on a direct call is `callDMR`**, at any memo key, ring or not
(the run through rings `runLCHR`). -/
theorem caseDMR_runLCHR (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (p q : Nomm)
    (b : Bell) (key : Option Noun) : CaseDMR env (runLCHR env snd true msup) p q b key := fun goal region => by
  rw [runLCHR, runLCHG, runLCX]; rfl

/-- **The hinted run's case `%2` on a direct call at `mono` `|` is `callLR`** (`CaseDNR`, K18). -/
theorem caseDNR_runLCHR (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (p q : Nomm)
    (b : Bell) (key : Option Noun) : CaseDNR env msup (runLCHR env snd false msup) p q b key := fun goal region => by
  rw [runLCHR, runLCHG, runLCX]; rfl

/-- **The rest predicate of the link at `mono` `mo`** (K18): `XM E msup` at `&`, `XN E msup` at `|`. -/
def XMo (mo : Bool) (E : GenRest → Prop) (msup : Option Nomm) : GenRest → Noun → Noun → Prop :=
  match mo with
  | true => XM E msup
  | false => XN E msup

/-- `XMo` says `E`, the flag `mono` (a loobean) and `sup` the noun of `msup`. -/
theorem xMo_iff {mo : Bool} {E : GenRest → Prop} {msup : Option Nomm} {x : GenRest} {mono sup : Noun} :
    XMo mo E msup x mono sup ↔ E x ∧ mono = loob mo ∧ sup = unitNoun Nomm.toNoun msup := by
  cases mo <;> exact Iff.rfl

/-- The rest predicate of the formula of a `%7`: `XMo` at `some p`. -/
theorem xMo_sup {mo : Bool} {E : GenRest → Prop} {msup : Option Nomm} (p : Nomm) {x : GenRest} {mono sup : Noun}
    (h : XMo mo E msup x mono sup) : XMo mo E (some p) x mono (C (A 0) p.toNoun) :=
  xMo_iff.2 ⟨(xMo_iff.1 h).1, (xMo_iff.1 h).2.1, rfl⟩

/-- At `XMo mo E msup`, `YOk` asks that `E` be closed under `Y` (`yOk_xm`, `yOk_xn`). -/
theorem yOk_xmo {mo : Bool} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} (msup : Option Nomm)
    (hr : ∀ x, Y x x) (ht : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z)
    (hs : ∀ {x y : GenRest}, x.NoSoft → Y x y → y.NoSoft) (hE : ∀ {x y : GenRest}, E x → Y x y → E y) :
    YOk (XMo mo E msup) Y := by
  cases mo
  · exact yOk_xn msup hr ht hs hE
  · exact yOk_xm msup hr ht hs hE

/-- **What one direct call at the memo key `key` takes at `mono` `mo`** (K18): `CallOkTG` at `&`
(a call may miss, the callee may have a ring), `CallOkTNG` at `|` (also: `sof` false or a key). -/
def CallOkMo (mo : Bool) (env : CallEnv) (cod ctx : Noun) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (msup : Option Nomm) (p q : Nomm) (b : Bell) (key : Option Noun) : Prop :=
  match mo with
  | true => CallOkTG env cod ctx E Y msup p q b key
  | false => CallOkTNG env cod ctx E Y msup p q b key

/-- The callee's code entry, from either `CallOk`. -/
theorem callOkMo_code {mo : Bool} {env : CallEnv} {cod : Noun} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop}
    {msup : Option Nomm} {p q : Nomm} {b : Bell} {key : Option Noun} (h : CallOkMo mo env cod ctx E Y msup p q b key) :
    CodePure cod env b ∧ env.cod b = some (env.pure b) := by
  cases mo <;> exact ⟨h.1, h.2.1⟩

/-- **A hint-free member of `DirOk` with no direct call, at either `mono`**: `comp_run_dirTG` at
`&`, `comp_run_dirTNG` at `|`, moved to the hinted run (`partH_of_partR`). -/
theorem partH_dir (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) {mo : Bool} (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (hY : ∀ msup, YOk (XMo mo E msup) Y) (n : Nomm) (hn : DirOk n = true) (hh : n.noHint = true)
    (msup : Option Nomm) (region : List Nat) (hG : DirCallsTG env cod ctx E Y msup n)
    (hN : DirCallsTNG env cod ctx E Y msup n) :
    PartRTR env msup ctx (XMo mo E msup) Y n region (runLCHR env snd mo msup) := by
  cases mo
  · exact partH_of_partR hh (comp_run_dirTNG h7 hcode env E Y hY n hn msup region hN)
  · exact partH_of_partR hh (comp_run_dirTG h7 hcode env E Y hY n hn msup region hG)

/-- **The direct call at any memo key with hinted parts, threaded, through a ring or not, at
either `mono`** (README Gaps 19 (h); K18: one statement over `mo`).  At `&`: the ring link generic
in the run (`comp_run_n2_directXTTG`, `res_n2_directMR`) at `R = runLCHR env snd true msup` and
`rin = env.ring b`, `CallOkTG` (K13: the callee's ring is any ring noun with no hot driver).  At
`|`: `comp_run_n2_directNTTG`, `res_n2_directNR` at `R = runLCHR env snd false msup` with
`CallOkTNG` (`sof` false or a key).  Any `Y` with `YOk` (the call may miss); `p` and `q` as
threaded parts. -/
theorem partH_n2_key {E : GenRest → Prop} (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {msup : Option Nomm}
    {p q : Nomm} {region : List Nat} {b : Bell} {key : Option Noun} {Y : GenRest → GenRest → Prop}
    (hYk : YOk (XMo mo E msup) Y)
    (P : PartRTR env msup ctx (XMo mo E msup) Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx (XMo mo E msup) Y q region (runLCHR env snd mo msup))
    (hok : CallOkMo mo env cod ctx E Y msup p q b key) (hpast : PastAt ctx env.cod (Nomm.n2 p q (some (b, key)))) :
    PartRTR env msup ctx (XMo mo E msup) Y (Nomm.n2 p q (some (b, key))) region (runLCHR env snd mo msup) := by
  cases mo with
  | true =>
    obtain ⟨hcd, -, hro, nb, hnb, hE⟩ := hok
    have hR := caseDMR_runLCHR env snd msup p q b key
    exact ⟨fun goal g hi => comp_run_n2_directXTTG hYk h7 hcode env p q P Q b hcd (env.ring b) rfl hro key hR nb hE hnb
        goal g hi, res_n2_directMR hR P.res Q.res hnb, hpast⟩
  | false =>
    obtain ⟨hcd, -, hro, nb, hnb, hsof, hE⟩ := hok
    have hR := caseDNR_runLCHR env snd msup p q b key
    exact ⟨fun goal g hi => comp_run_n2_directNTTG hYk h7 hcode env p q P Q b hcd (env.ring b) hro key nb hE rfl hnb hsof
        (fun goal hdr => crd_model_n2NR hR nb goal region hdr hnb hsof)
        (fun laz th hpu hne => crd_model_dropNR hR laz th region hpu hne) goal g hi,
      res_n2_directNR P.res Q.res hR hnb hsof, hpast⟩

/-- **The class with hints inside direct calls**: `HintOk` whose direct
calls (at any memo key) have parts in the class. -/
def HintOkC : Nomm → Bool
  | Nomm.cons p q => HintOkC p && HintOkC q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 p q Option.none => HintOkC p && HintOkC q
  | Nomm.n2 p q (some _) => HintOkC p && HintOkC q
  | Nomm.n3 p => HintOkC p
  | Nomm.n4 p => HintOkC p
  | Nomm.n5 p q => HintOkC p && HintOkC q
  | Nomm.n6 p q r => HintOkC p && HintOkC q && HintOkC r
  | Nomm.n7 p q => HintOkC p && HintOkC q
  | Nomm.n10 a v q => (a != 0 && HintOkC v) && HintOkC q
  | Nomm.n11s _ q _ => HintOkC q
  | Nomm.n11d _ h q _ => HintOkC h && HintOkC q
  | Nomm.n12 p q => HintOkC p && HintOkC q
  | _ => false

/-- **`CallOk` of every direct call**, also under a hint, each at the
`msup` its run gets, at `mono` `mo` (`CallOkMo`: `CallOkTG` at `&`, `CallOkTNG` at `|`). -/
def HintCallsC (mo : Bool) (env : CallEnv) (cod ctx : Noun) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) :
    Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n2 p q Option.none => HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n2 p q (some (b, k)) =>
      CallOkMo mo env cod ctx E Y ms p q b k ∧ HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n3 p => HintCallsC mo env cod ctx E Y ms p
  | ms, Nomm.n4 p => HintCallsC mo env cod ctx E Y ms p
  | ms, Nomm.n5 p q => HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n6 p q r =>
      HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y ms q ∧ HintCallsC mo env cod ctx E Y ms r
  | ms, Nomm.n7 p q => HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y (some p) q
  | ms, Nomm.n10 _ v q => HintCallsC mo env cod ctx E Y ms v ∧ HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n11s _ q _ => HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n11d _ h q _ => HintCallsC mo env cod ctx E Y ms h ∧ HintCallsC mo env cod ctx E Y ms q
  | ms, Nomm.n12 p q => HintCallsC mo env cod ctx E Y ms p ∧ HintCallsC mo env cod ctx E Y ms q
  | _, _ => True

/-- **`+sound` returns `snd` on the formula under every kept hint**
(`SoundAt`, read by `+past-if`). -/
def HintSoundC (ctx : Noun) (snd : Nomm → NeedOrd → Bool) : Nomm → Prop
  | Nomm.cons p q => HintSoundC ctx snd p ∧ HintSoundC ctx snd q
  | Nomm.n2 p q _ => HintSoundC ctx snd p ∧ HintSoundC ctx snd q
  | Nomm.n3 p => HintSoundC ctx snd p
  | Nomm.n4 p => HintSoundC ctx snd p
  | Nomm.n5 p q => HintSoundC ctx snd p ∧ HintSoundC ctx snd q
  | Nomm.n6 p q r => HintSoundC ctx snd p ∧ HintSoundC ctx snd q ∧ HintSoundC ctx snd r
  | Nomm.n7 p q => HintSoundC ctx snd p ∧ HintSoundC ctx snd q
  | Nomm.n10 _ v q => HintSoundC ctx snd v ∧ HintSoundC ctx snd q
  | Nomm.n11s tag q _ => (hintStatic tag = true → SoundAt ctx snd q) ∧ HintSoundC ctx snd q
  | Nomm.n11d tag h q _ => (hintDynamic tag = true → SoundAt ctx snd q) ∧ HintSoundC ctx snd h ∧ HintSoundC ctx snd q
  | Nomm.n12 p q => HintSoundC ctx snd p ∧ HintSoundC ctx snd q
  | _ => True

theorem callCode_of_hintC {mo : Bool} {env : CallEnv} {cod : Noun} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} :
    ∀ (n : Nomm), HintOkC n = true → ∀ (ms : Option Nomm), HintCallsC mo env cod ctx E Y ms n → CallCode cod env n
  | Nomm.cons p q, h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callCode_of_hintC p h.1 ms hd.1, callCode_of_hintC q h.2 ms hd.2⟩
  | Nomm.n0 _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _ => trivial
  | Nomm.n2 p q Option.none, h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨trivial, callCode_of_hintC p h.1 ms hd.1, callCode_of_hintC q h.2 ms hd.2⟩
  | Nomm.n2 p q (some (b, _)), h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callOkMo_code hd.1, callCode_of_hintC p h.1 ms hd.2.1, callCode_of_hintC q h.2 ms hd.2.2⟩
  | Nomm.n3 p, h, ms, hd => by
    simp only [HintOkC] at h; simp only [HintCallsC] at hd; simp only [CallCode]; exact callCode_of_hintC p h ms hd
  | Nomm.n4 p, h, ms, hd => by
    simp only [HintOkC] at h; simp only [HintCallsC] at hd; simp only [CallCode]; exact callCode_of_hintC p h ms hd
  | Nomm.n5 p q, h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callCode_of_hintC p h.1 ms hd.1, callCode_of_hintC q h.2 ms hd.2⟩
  | Nomm.n7 p q, h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callCode_of_hintC p h.1 ms hd.1, callCode_of_hintC q h.2 (some p) hd.2⟩
  | Nomm.n10 a v q, h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callCode_of_hintC v h.1.2 ms hd.1, callCode_of_hintC q h.2 ms hd.2⟩
  | Nomm.n6 p q r, h, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callCode_of_hintC p h.1.1 ms hd.1, callCode_of_hintC q h.1.2 ms hd.2.1, callCode_of_hintC r h.2 ms hd.2.2⟩
  | Nomm.n11s _ q _, h, ms, hd => by
    simp only [HintOkC] at h; simp only [HintCallsC] at hd; simp only [CallCode]
    exact callCode_of_hintC q h ms hd
  | Nomm.n11d _ h q _, hn, ms, hd => by
    simp only [HintOkC, Bool.and_eq_true] at hn; simp only [HintCallsC] at hd; simp only [CallCode]
    exact ⟨callCode_of_hintC h hn.1 ms hd.1, callCode_of_hintC q hn.2 ms hd.2⟩
  | Nomm.n12 _ _, _, _, _ => trivial
  | Nomm.mean _ _ _ _ _, h, _, _ => by simp [HintOkC] at h

theorem noAx0_of_hintC : ∀ (n : Nomm), HintOkC n = true → Bake.NoAx0 n
  | Nomm.cons p q, h => by
    simp only [HintOkC, Bool.and_eq_true] at h; exact ⟨noAx0_of_hintC p h.1, noAx0_of_hintC q h.2⟩
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n2 p q Option.none, h => by
    simp only [HintOkC, Bool.and_eq_true] at h; exact ⟨noAx0_of_hintC p h.1, noAx0_of_hintC q h.2⟩
  | Nomm.n2 p q (some _), h => by
    simp only [HintOkC, Bool.and_eq_true] at h; exact ⟨noAx0_of_hintC p h.1, noAx0_of_hintC q h.2⟩
  | Nomm.n3 p, h => by simp only [HintOkC] at h; exact noAx0_of_hintC p h
  | Nomm.n4 p, h => by simp only [HintOkC] at h; exact noAx0_of_hintC p h
  | Nomm.n5 p q, h => by
    simp only [HintOkC, Bool.and_eq_true] at h; exact ⟨noAx0_of_hintC p h.1, noAx0_of_hintC q h.2⟩
  | Nomm.n6 p q r, h => by
    simp only [HintOkC, Bool.and_eq_true] at h
    exact ⟨noAx0_of_hintC p h.1.1, noAx0_of_hintC q h.1.2, noAx0_of_hintC r h.2⟩
  | Nomm.n7 p q, h => by
    simp only [HintOkC, Bool.and_eq_true] at h; exact ⟨noAx0_of_hintC p h.1, noAx0_of_hintC q h.2⟩
  | Nomm.n10 a v q, h => by
    simp only [HintOkC, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨h.1.1, noAx0_of_hintC v h.1.2, noAx0_of_hintC q h.2⟩
  | Nomm.n11s _ q _, h => by
    simp only [HintOkC] at h; exact noAx0_of_hintC q h
  | Nomm.n11d _ h q _, hn => by
    simp only [HintOkC, Bool.and_eq_true] at hn; exact ⟨noAx0_of_hintC h hn.1, noAx0_of_hintC q hn.2⟩
  | Nomm.n12 p q, h => by
    simp only [HintOkC, Bool.and_eq_true] at h; exact ⟨noAx0_of_hintC p h.1, noAx0_of_hintC q h.2⟩
  | Nomm.mean _ _ _ _ _, h => by simp [HintOkC] at h

/-- **The run link with hints inside direct calls, at either `mono`** (K18: one text over `mo`):
every nomm of `HintOkC` whose direct calls meet `CallOkMo mo` (also under hints) and
whose kept hints meet `SoundAt` is a threaded part at `XMo mo E msup` (link against
`runLCHR env snd mo msup` on every goal with `GInv`, result, `+past`),
every `snd`, `msup` and region. -/
theorem comp_run_hintC (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) {mo : Bool} (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (hY : ∀ msup, YOk (XMo mo E msup) Y) :
    ∀ (n : Nomm), HintOkC n = true → ∀ (msup : Option Nomm) (region : List Nat),
      HintCallsC mo env cod ctx E Y msup n → HintSoundC ctx snd n →
      PartRTR env msup ctx (XMo mo E msup) Y n region (runLCHR env snd mo msup)
  | Nomm.cons p q, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h.1 msup region hd.1 hs.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h.2 msup region hd.2 hs.2
    exact ⟨fun goal g hi => comp_run_consLRH (hY msup) h7 hcode env msup p q P Q goal g hi, res_consRH P.res Q.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n0 ax, h, msup, region, hd, hs =>
    partH_dir h7 hcode env snd E Y hY (Nomm.n0 ax) rfl rfl msup region trivial trivial
  | Nomm.n1 k, h, msup, region, hd, hs =>
    partH_dir h7 hcode env snd E Y hY (Nomm.n1 k) rfl rfl msup region trivial trivial
  | Nomm.n2 p q Option.none, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h.1 msup region hd.1 hs.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h.2 msup region hd.2 hs.2
    exact ⟨fun goal g hi => comp_run_n2LRH (hY msup) h7 hcode env msup p q P Q goal g hi, res_n2RH P.res Q.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n2 p q (some (b, k)), h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    exact partH_n2_key h7 hcode (hY msup)
      (comp_run_hintC h7 hcode env snd E Y hY p h.1 msup region hd.2.1 hs.1)
      (comp_run_hintC h7 hcode env snd E Y hY q h.2 msup region hd.2.2 hs.2) hd.1
      (pastAt_code h7 hcode env hc)
  | Nomm.n3 p, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h msup region hd hs
    exact ⟨fun goal g hi => comp_run_n3LRH (hY msup) h7 env msup p goal region g hi P.link, res_n3RH P.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n4 p, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h msup region hd hs
    exact ⟨fun goal g hi => comp_run_n4LRH (hY msup) h7 env msup p goal region g hi P.link, res_n4RH P.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n5 p q, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h.1 msup region hd.1 hs.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h.2 msup region hd.2 hs.2
    exact ⟨fun goal g hi => comp_run_n5LRH (hY msup) h7 hcode env msup p q P Q goal g hi, res_n5RH P.res Q.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n7 p q, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h.1 msup region hd.1 hs.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h.2 (some p) region hd.2 hs.2
    exact ⟨fun goal g hi => comp_run_n7CRH (hY msup) env msup p q goal region g (Q.link goal g hi)
        (fun x mono sup hX => xMo_sup p hX)
        (fun nex g1 e => P.link nex.goal g1 (Q.res goal g g1 nex hi e).2.2.1),
      res_n7RH Q.res P.res, pastAt_code h7 hcode env hc⟩
  | Nomm.n10 a v q, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; simp only [HintCallsC] at hd
    simp only [HintSoundC] at hs
    have V := comp_run_hintC h7 hcode env snd E Y hY v h.1.2 msup region hd.1 hs.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h.2 msup region hd.2 hs.2
    exact ⟨fun goal g hi => comp_run_n10LRH (hY msup) h7 hcode env msup a h.1.1 v q V Q goal g hi,
      res_n10RH h.1.1 V.res Q.res, pastAt_code h7 hcode env hc⟩
  | Nomm.n6 p q r, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    have ha := noAx0_of_hintC _ h
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [Bake.NoAx0] at ha
    have hc' := hc
    simp only [CallCode] at hc'
    simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h.1.1 msup region hd.1 hs.1
    have Q := fun rg => comp_run_hintC h7 hcode env snd E Y hY q h.1.2 msup rg hd.2.1 hs.2.1
    have R := fun rg => comp_run_hintC h7 hcode env snd E Y hY r h.2 msup rg hd.2.2 hs.2.2
    exact ⟨fun goal g hi => comp_run_n6_allRH (hY msup) h7 hcode env msup p q r region (sixRH_of h7 hcode P hc'.1)
        (sixRH_of h7 hcode (Q region) hc'.2.1) (sixRH_of h7 hcode (R region) hc'.2.2)
        (fun rid => sixRH_of h7 hcode (Q (rid :: region)) hc'.2.1)
        (fun rid => sixRH_of h7 hcode (R (rid :: region)) hc'.2.2) ha.2.1 ha.2.2 goal g hi,
      res_n6_allRH P.res (Q region).res (R region).res (fun rid => (Q (rid :: region)).res)
        (fun rid => (R (rid :: region)).res) ha.2.1 ha.2.2,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n11s tag q body, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC] at h; simp only [HintCallsC] at hd; simp only [HintSoundC] at hs
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h msup region hd hs.2
    cases ht : hintStatic tag with
    | false => exact partH_n11s ht body Q (pastAt_code h7 hcode env hc)
    | true => exact partH_n11s_kept h7 (hY msup).refl ht body Q (hs.1 ht) (pastAt_code h7 hcode env hc)
  | Nomm.n11d tag h q body, hn, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ hn msup hd
    simp only [HintOkC, Bool.and_eq_true] at hn; simp only [HintCallsC] at hd; simp only [HintSoundC] at hs
    have H := comp_run_hintC h7 hcode env snd E Y hY h hn.1 msup region hd.1 hs.2.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q hn.2 msup region hd.2 hs.2.2
    cases ht : hintDynamic tag with
    | false => exact partH_n11d_nd h7 (hY msup) ht body Q H (pastAt_code h7 hcode env hc)
    | true => exact partH_n11d_kept h7 (hY msup) ht body Q H (hs.1 ht) (pastAt_code h7 hcode env hc)
  | Nomm.n12 p q, h, msup, region, hd, hs => by
    have hc := callCode_of_hintC (ctx := ctx) _ h msup hd
    simp only [HintOkC, Bool.and_eq_true] at h; simp only [HintCallsC] at hd; simp only [HintSoundC] at hs
    have P := comp_run_hintC h7 hcode env snd E Y hY p h.1 msup region hd.1 hs.1
    have Q := comp_run_hintC h7 hcode env snd E Y hY q h.2 msup region hd.2 hs.2
    exact partH_n12 h7 hcode (hY msup) P Q (pastAt_code h7 hcode env hc)
  | Nomm.mean _ _ _ _ _, h, _, _, _, hs => by simp [HintOkC] at h

end Compiler
end Formalization
