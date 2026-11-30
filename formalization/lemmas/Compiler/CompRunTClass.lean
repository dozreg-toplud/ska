import lemmas.Compiler.CompRunTSixAll
import lemmas.Compiler.CompRunRClass
import lemmas.Compiler.CompRunTCall

/-!
# The threaded run link on the class `DirOk` (README Gaps 19 (g))

* `comp_run_n7T`: `%7`, `q` at the rest `x` giving `x1`, then `p` at `x1`.
* `CallOkT`: what a direct call takes, threaded: at every rest with `E` the
  need step to a rest `x'` with `Y x x'` (`CallNounMT`, a miss compiles the
  callee) where the call reads as a hit (`CallNounM`).
* `comp_run_n2_directXT`: the direct call, dropped or not, its parts linked at
  one rest each (`PartLM`).
* `DirCallsT` (`CallOkT` at every direct call, inside the subject and formula
  of another one too), `callCode_of_dirT`, `dirCallsT_of` (the old `DirCalls`
  is the case with no miss), `sixRT_of`, `dirCallsT_nested` (the shape of a
  miss in the subject of a direct call).
* **`comp_run_dirT`**: every nomm of `DirOk` whose direct calls meet `CallOkT`
  is a `PartRT` at `XM E msup`, for every `Y` with `YOk (XM E msup) Y`;
  **`comp_run_dirXT`**, `res_dirT`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- **The case `%7` of `+run`, threaded**: `q` with `sup` set to `p` at the
rest `x`, giving `x1`, then `p` at `x1` with the goal `q` returned. -/
theorem comp_run_n7T {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOk X Y)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) {Xq : GenRest → Noun → Noun → Prop}
    (hq : CompRunAtXT (runLCM env true (some p)) ctx Xq Y q goal region g)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex g1, runLCM env true (some p) q goal region g = some (nex, g1) →
      CompRunAtXT (runLCM env true msup) ctx X Y p nex.goal region g1) :
    CompRunAtXT (runLCM env true msup) ctx X Y (Nomm.n7 p q) goal region g := by
  intro x mono sup hx hX
  obtain ⟨x1, hy1, h1⟩ := hq x mono (C (A 0) p.toNoun) hx (hXq x mono sup hX)
  simp only [crSubj, compCore] at h1
  simp only [Nomm.toNoun]
  rw [cr_disp_n7]
  cases e : runLCM (S := CSet) (Map := TreapMap mugF) env true (some p) q goal region g with
  | none =>
    rw [e] at h1
    refine ⟨x1, hy1, ?_⟩
    simp only [compCore]
    generalize comp.door = Dr at h1 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, runLCM, e, bind, StateT.bind]
  | some r =>
    obtain ⟨nex, g1⟩ := r
    rw [e] at h1
    obtain ⟨x2, hy2, h2⟩ := hp nex g1 e x1 mono sup (hYk.soft hx hy1) (hYk.pres hX hy1)
    refine ⟨x2, hYk.trans hy1 hy2, ?_⟩
    simp only [crSubj, compCore] at h2 h1
    simp only [compCore]
    generalize comp.door = Dr at h1 h2 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, h2, runLCM, e, bind, StateT.bind]

/-- **What one direct call takes, threaded**: the code entry, no ring,
`env.need b = some nb`, and at every rest `x` with `E` the need step to a rest
`x'` with `Y x x'` (on a miss, the compile of the callee's SCC), after which
the call reads as a hit. -/
def CallOkT (env : CallEnv) (cod ctx : Noun) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (msup : Option Nomm) (p q : Nomm) (b : Bell) : Prop :=
  CodePure cod env b ∧ env.cod b = some (env.pure b) ∧ env.ring b = Option.none ∧
    ∃ nb, env.need b = some nb ∧ ∀ x, x.NoSoft → E x → ∃ x' sur SOF, Y x x' ∧
      CallNounMT msup ctx p q b nb sur x x' (A 0) SOF ∧ CallNounM msup ctx p q b nb sur x' (A 0) SOF

/-- **`CallOkT` of every direct call**, each at the `msup` its run gets,
the subject and formula of a direct call included (a call there may miss
too: the tail of the call is threaded, `comp_run_n2_directXTT`). -/
def DirCallsT (env : CallEnv) (cod ctx : Noun) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) :
    Option Nomm → Nomm → Prop
  | ms, Nomm.cons p q => DirCallsT env cod ctx E Y ms p ∧ DirCallsT env cod ctx E Y ms q
  | ms, Nomm.n2 p q Option.none => DirCallsT env cod ctx E Y ms p ∧ DirCallsT env cod ctx E Y ms q
  | ms, Nomm.n2 p q (some (b, _)) =>
      CallOkT env cod ctx E Y ms p q b ∧ DirCallsT env cod ctx E Y ms p ∧ DirCallsT env cod ctx E Y ms q
  | ms, Nomm.n3 p => DirCallsT env cod ctx E Y ms p
  | ms, Nomm.n4 p => DirCallsT env cod ctx E Y ms p
  | ms, Nomm.n5 p q => DirCallsT env cod ctx E Y ms p ∧ DirCallsT env cod ctx E Y ms q
  | ms, Nomm.n6 p q r =>
      DirCallsT env cod ctx E Y ms p ∧ DirCallsT env cod ctx E Y ms q ∧ DirCallsT env cod ctx E Y ms r
  | ms, Nomm.n7 p q => DirCallsT env cod ctx E Y ms p ∧ DirCallsT env cod ctx E Y (some p) q
  | ms, Nomm.n10 _ v q => DirCallsT env cod ctx E Y ms v ∧ DirCallsT env cod ctx E Y ms q
  | _, _ => True

theorem callCode_of_dirT {env : CallEnv} {cod : Noun} {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} :
    ∀ (n : Nomm), DirOk n = true → ∀ (ms : Option Nomm), DirCallsT env cod ctx E Y ms n → CallCode cod env n
  | Nomm.cons p q, h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨callCode_of_dirT p h.1 ms hd.1, callCode_of_dirT q h.2 ms hd.2⟩
  | Nomm.n0 _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _ => trivial
  | Nomm.n2 p q Option.none, h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨trivial, callCode_of_dirT p h.1 ms hd.1, callCode_of_dirT q h.2 ms hd.2⟩
  | Nomm.n2 p q (some (b, Option.none)), h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨⟨hd.1.1, hd.1.2.1⟩, callCode_of_dirT p h.1 ms hd.2.1, callCode_of_dirT q h.2 ms hd.2.2⟩
  | Nomm.n2 _ _ (some (_, some _)), h, _, _ => by simp [DirOk] at h
  | Nomm.n3 p, h, ms, hd => by
    simp only [DirOk] at h; simp only [DirCallsT] at hd; simp only [CallCode]; exact callCode_of_dirT p h ms hd
  | Nomm.n4 p, h, ms, hd => by
    simp only [DirOk] at h; simp only [DirCallsT] at hd; simp only [CallCode]; exact callCode_of_dirT p h ms hd
  | Nomm.n5 p q, h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨callCode_of_dirT p h.1 ms hd.1, callCode_of_dirT q h.2 ms hd.2⟩
  | Nomm.n7 p q, h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨callCode_of_dirT p h.1 ms hd.1, callCode_of_dirT q h.2 (some p) hd.2⟩
  | Nomm.n10 a v q, h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨callCode_of_dirT v h.1.2 ms hd.1, callCode_of_dirT q h.2 ms hd.2⟩
  | Nomm.n6 p q r, h, ms, hd => by
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [CallCode]
    exact ⟨callCode_of_dirT p h.1.1 ms hd.1, callCode_of_dirT q h.1.2 ms hd.2.1, callCode_of_dirT r h.2 ms hd.2.2⟩
  | Nomm.n11s _ _ _, h, _, _ => by simp [DirOk] at h
  | Nomm.n11d _ _ _ _, h, _, _ => by simp [DirOk] at h
  | Nomm.n12 _ _, h, _, _ => by simp [DirOk] at h
  | Nomm.mean _ _ _ _ _, h, _, _ => by simp [DirOk] at h

theorem sixRT_of (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {msup : Option Nomm} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}
    {n : Nomm} {region : List Nat}
    (N : PartRT env msup ctx X Y n region) (hcc : CallCode cod env n) : SixPartsRT env msup ctx X Y n region :=
  ⟨N.link, N.res, pastForkAt_code h7 hcode env hcc⟩

/-- **The threaded run link at `mono` `&` on the class with direct calls**:
every nomm of `DirOk` whose direct calls meet `CallOkT` is a `PartRT` at
`XM E msup` (link threading the rest, result, `+past`), for every `Y` that is
a preorder keeping `NoSoft` and `E` (`YOk`). -/
theorem comp_run_dirT (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) (hY : ∀ msup, YOk (XM E msup) Y) :
    ∀ (n : Nomm), DirOk n = true → ∀ (msup : Option Nomm) (region : List Nat),
      DirCallsT env cod ctx E Y msup n → PartRT env msup ctx (XM E msup) Y n region
  | Nomm.cons p q, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd
    have P := comp_run_dirT h7 hcode env E Y hY p h.1 msup region hd.1
    have Q := comp_run_dirT h7 hcode env E Y hY q h.2 msup region hd.2
    exact ⟨fun goal g hi => comp_run_consLRT (hY msup) h7 hcode env msup p q P Q goal g hi, res_consR P.res Q.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n0 ax, _, msup, region, _ =>
    ⟨fun goal g hi => crxt_of_x (hY msup).refl
        (crx_of_runLC rfl (crc_of_pure env rfl (comp_run_n0L h7 ax goal region g hi) msup)),
      resR_of_res rfl (res_n0 env msup ax region), pastAt_nd h7 hcode env.cod trivial⟩
  | Nomm.n1 k, _, msup, region, _ =>
    ⟨fun goal g hi => crxt_of_x (hY msup).refl
        (crx_of_runLC rfl (crc_of_pure env rfl (comp_run_n1L h7 k goal region g hi) msup)),
      resR_of_res rfl (res_n1 env msup k region), pastAt_nd h7 hcode env.cod trivial⟩
  | Nomm.n2 p q Option.none, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd
    have P := comp_run_dirT h7 hcode env E Y hY p h.1 msup region hd.1
    have Q := comp_run_dirT h7 hcode env E Y hY q h.2 msup region hd.2
    exact ⟨fun goal g hi => comp_run_n2LRT (hY msup) h7 hcode env msup p q P Q goal g hi, res_n2R P.res Q.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n2 p q (some (b, Option.none)), h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd
    obtain ⟨⟨hcd, -, hri, nb, hnb, hE⟩, hdp, hdq⟩ := hd
    have P := comp_run_dirT h7 hcode env E Y hY p h.1 msup region hdp
    have Q := comp_run_dirT h7 hcode env E Y hY q h.2 msup region hdq
    exact ⟨fun goal g hi => comp_run_n2_directXTT (hY msup) h7 hcode env p q P Q b hcd nb hE hri hnb goal g hi,
      res_n2_directMono P.res Q.res hri hnb, pastAt_code h7 hcode env hc⟩
  | Nomm.n2 _ _ (some (_, some _)), h, _, _, _ => by simp [DirOk] at h
  | Nomm.n3 p, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk] at h; simp only [DirCallsT] at hd
    have P := comp_run_dirT h7 hcode env E Y hY p h msup region hd
    exact ⟨fun goal g hi => comp_run_n3LRT (hY msup) h7 env msup p goal region g hi P.link, res_n3R P.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n4 p, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk] at h; simp only [DirCallsT] at hd
    have P := comp_run_dirT h7 hcode env E Y hY p h msup region hd
    exact ⟨fun goal g hi => comp_run_n4LRT (hY msup) h7 env msup p goal region g hi P.link, res_n4R P.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n5 p q, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd
    have P := comp_run_dirT h7 hcode env E Y hY p h.1 msup region hd.1
    have Q := comp_run_dirT h7 hcode env E Y hY q h.2 msup region hd.2
    exact ⟨fun goal g hi => comp_run_n5LRT (hY msup) h7 hcode env msup p q P Q goal g hi, res_n5R P.res Q.res,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n7 p q, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd
    have P := comp_run_dirT h7 hcode env E Y hY p h.1 msup region hd.1
    have Q := comp_run_dirT h7 hcode env E Y hY q h.2 (some p) region hd.2
    exact ⟨fun goal g hi => comp_run_n7T (hY msup) env msup p q goal region g (Q.link goal g hi)
        (fun x mono sup hX => ⟨hX.1, hX.2.1, rfl⟩)
        (fun nex g1 e => P.link nex.goal g1 (Q.res goal g g1 nex hi e).2.2.1),
      res_n7R Q.res P.res, pastAt_code h7 hcode env hc⟩
  | Nomm.n10 a v q, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    simp only [DirOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; simp only [DirCallsT] at hd
    have V := comp_run_dirT h7 hcode env E Y hY v h.1.2 msup region hd.1
    have Q := comp_run_dirT h7 hcode env E Y hY q h.2 msup region hd.2
    exact ⟨fun goal g hi => comp_run_n10LRT (hY msup) h7 hcode env msup a h.1.1 v q V Q goal g hi,
      res_n10R h.1.1 V.res Q.res, pastAt_code h7 hcode env hc⟩
  | Nomm.n6 p q r, h, msup, region, hd => by
    have hc := callCode_of_dirT (ctx := ctx) _ h msup hd
    have ha := noAx0_of_dir _ h
    simp only [DirOk, Bool.and_eq_true] at h; simp only [DirCallsT] at hd; simp only [Bake.NoAx0] at ha
    have hc' := hc
    simp only [CallCode] at hc'
    have P := comp_run_dirT h7 hcode env E Y hY p h.1.1 msup region hd.1
    have Q := fun rg => comp_run_dirT h7 hcode env E Y hY q h.1.2 msup rg hd.2.1
    have R := fun rg => comp_run_dirT h7 hcode env E Y hY r h.2 msup rg hd.2.2
    exact ⟨fun goal g hi => comp_run_n6_allRT (hY msup) h7 hcode env msup p q r region (sixRT_of h7 hcode P hc'.1)
        (sixRT_of h7 hcode (Q region) hc'.2.1) (sixRT_of h7 hcode (R region) hc'.2.2)
        (fun rid => sixRT_of h7 hcode (Q (rid :: region)) hc'.2.1)
        (fun rid => sixRT_of h7 hcode (R (rid :: region)) hc'.2.2) ha.2.1 ha.2.2 goal g hi,
      res_n6_allR P.res (Q region).res (R region).res (fun rid => (Q (rid :: region)).res)
        (fun rid => (R (rid :: region)).res) ha.2.1 ha.2.2,
      pastAt_code h7 hcode env hc⟩
  | Nomm.n11s _ _ _, h, _, _, _ => by simp [DirOk] at h
  | Nomm.n11d _ _ _ _, h, _, _, _ => by simp [DirOk] at h
  | Nomm.n12 _ _, h, _, _, _ => by simp [DirOk] at h
  | Nomm.mean _ _ _ _ _, h, _, _, _ => by simp [DirOk] at h

/-- **The threaded run link on every goal with `GInv`**. -/
theorem comp_run_dirXT (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) (hY : ∀ msup, YOk (XM E msup) Y)
    (n : Nomm) (hn : DirOk n = true) (msup : Option Nomm) (region : List Nat)
    (hd : DirCallsT env cod ctx E Y msup n) (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hi : GInv g goal) :
    CompRunAtXT (runLCM env true msup) ctx (XM E msup) Y n goal region g :=
  (comp_run_dirT h7 hcode env E Y hY n hn msup region hd).link goal g hi

/-- What a run of the class returns (threaded hypotheses). -/
theorem res_dirT (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop) (hY : ∀ msup, YOk (XM E msup) Y)
    (n : Nomm) (hn : DirOk n = true) (msup : Option Nomm) (region : List Nat)
    (hd : DirCallsT env cod ctx E Y msup n) : ResForR (runLCM env true msup) n region :=
  (comp_run_dirT h7 hcode env E Y hY n hn msup region hd).res

end Compiler
end Formalization
