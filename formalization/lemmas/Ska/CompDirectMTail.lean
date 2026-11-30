import lemmas.Ska.CompDirectMGo
import lemmas.Ska.CompDirectMTop
import lemmas.Ska.CompDirect

/-!
# The direct tail call at the top, on the real whole-subject code

README Gaps 18.9 (track J, 2026-11-27).  The first contract theorem for a
nomm with a direct call.  The nomm is the tail call `[2 [0 1] [1 k] b]`
under `%done`, compiled with `mono` `&` (`runLCM env true`, the run of
`+compile-unary`): the callee's subject (the whole subject) is taken into
the register `sub-pes`, the `+mono-try-call` tree splits it along the
registers `sub` of the callee's need `bNed`, the optimistic block is
`[jmp b subV]`, the pessimistic one `[jsp b sub-pes]`, and `+copy` puts a
hop block in front.

* `nDist_of_distinct`: `NDist` is `Distinct` (so `needOrdAllocRegs_spec`
  gives the `NDist` that `monoTry_go` asks).
* `goJ_jsp`: the block `[jsp b r]`.
* `monoTryLoop_ok`: the tree grows the state as `run` does (`Grow`, every
  jump down), leaves `cond`, and its blocks are fixed by a renaming that
  fixes its registers (so by unproxying, `AgreeUB`).
* `runLCM_tail`: the run, step by step.
* `tail_done`: `DoneOK` (so `RunOKGB` under `%done`) of the run, from any
  state of a compile, with hypotheses only on the needs (`N b false = some
  bNed`, `N b true ≠ none`) and the facts of `Annot.direct`.
* `finishLUCM_contractGB`: `finishLUC_contractGB` for `finishLUCM`.
* `finishLUCM_contractTail`, `finishLUCM_bellContractTail`: both halves of
  the contract of the whole-subject code of the tail call.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]

theorem nDist_of_distinct : ∀ {ned : Need}, Distinct ned → NDist ned
  | Need.none, _ => trivial
  | Need.this _, _ => trivial
  | Need.pair _ _, ⟨a, b, c⟩ => ⟨nDist_of_distinct a, nDist_of_distinct b, c⟩
  | Need.both _ _ _, ⟨a, b, c, d, e⟩ => ⟨nDist_of_distinct a, nDist_of_distinct b, c, d, e⟩

section
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun}

theorem goJ_jsp {o r : Nat} {b : Bell}
    (hb : HoonMap.get c.blocks o = some ⟨[], [], Termin.jsp b r⟩)
    (st : σ) (regs : Map (Option Noun)) (t : Trace) {v : Noun}
    (hv : SkaModel.read r regs = some v) :
    goJ lib O c gul st regs t (jmp0 o) = O.call st b true [v] t gul := by
  rw [goJ_jmp0 _ _ _ _ hb, execBlob]
  simp only [ne_eq, not_true_eq_false, or_self, if_false]
  rw [hv]
  rfl

end

theorem emitted_get_at (g : Gen Map) (b : Blob) (hd : g.drop = false) {k : Nat} (hk : k = g.bo) :
    HoonMap.get (g.emitted b).blocks k = some b := by
  subst hk; exact emitted_get_self g b hd

/-- **The tree of `+mono-try-call` grows the state as `run` does**: every
block it emits jumps down, it leaves `cond`, its result is a label in range,
and a renaming that fixes `r`, the need's registers and the registers it
allocates fixes its blocks. -/
theorem monoTryLoop_ok {fail : Nat} : ∀ (ned : Need) (r o : Nat) (g g' : Gen Map) (o' : Nat),
    monoTryLoop fail ned r o g = some (o', g') → g.drop = false → 1 ≤ fail → fail < g.bo → 1 ≤ o → o < g.bo →
    Grow g g' ∧ g'.cond = g.cond ∧ 1 ≤ o' ∧ o' < g'.bo ∧
      ∀ u : Nat → Nat, u r = r → (∀ x, NMem ned x → u x = x) → (∀ x, g.re ≤ x → x < g'.re → u x = x) →
        ∀ k, g.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (renBlob u) = HoonMap.get g'.blocks k := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' o' h hd f1 f2 o1 o2
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grow.refl g, rfl, o1, o2, fun _ _ _ _ k h1 h2 => by omega⟩
  | this rn =>
    intro r o g g' o' h hd f1 f2 o1 o2
    simp only [monoTryLoop] at h
    split at h
    · exact absurd h (by simp [crashM])
    rw [emit_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨grow_emit (fun j hj => by simp [finJumps, jmp0] at hj; subst hj; exact ⟨o1, o2⟩), rfl,
      by omega, by simp only [emitted_bo]; omega, fun u ur un _ k h1 h2 => ?_⟩
    simp only [emitted_bo] at h2
    have hk : k = g.bo := by omega
    subst hk
    rw [emitted_get_self _ _ hd]
    simp [renBlob, renPole, renFin, renJmp, jmp0, ur, un rn rfl]
  | pair hn tn ihh iht =>
    intro r o g g' o' h hd f1 f2 o1 o2
    simp only [monoTryLoop] at h
    obtain ⟨rt, ga, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rh, gb, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨ot, g1, ht, h⟩ := bind_some h
    obtain ⟨oh, g2, hh, h⟩ := bind_some h
    obtain ⟨os, g3, he, h⟩ := bind_some h
    rw [emit_apply] at he h; simp only [Option.some.injEq, Prod.mk.injEq] at he h
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ ht
    obtain ⟨d2, r2, b2, k2⟩ := monoTryLoop_mono _ _ _ _ _ _ hh
    simp only at d1 r1 b1 k1
    obtain ⟨G1, C1, l1, u1, U1⟩ := iht _ _ _ _ _ ht hd f1 f2 o1 o2
    have hd1 : g1.drop = false := by rw [d1]; exact hd
    obtain ⟨G2, C2, l2, u2, U2⟩ := ihh _ _ _ _ _ hh hd1 f1 (by have := G1.bo; simp only at this; omega) l1 u1
    simp only at G1 C1 U1
    have hd2 : g2.drop = false := by rw [d2]; exact hd1
    refine ⟨(grow_re _).trans ((grow_re _).trans (G1.trans (G2.trans ((grow_emit (fun j hj => by
        simp [finJumps, jmp0] at hj; subst hj; exact ⟨l2, u2⟩)).trans (grow_emit (fun j hj => by
        simp only [finJumps, jmp0, emitted_bo, List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with hj | hj <;> subst hj <;> simp only [jmp0, emitted_bo]
        · exact ⟨by omega, by omega⟩
        · exact ⟨f1, by omega⟩)))))),
      by simp only [emitted_cond, C2, C1], by simp only [emitted_bo]; omega, by simp only [emitted_bo]; omega,
      fun u ur un ua k h1 h2 => ?_⟩
    simp only [emitted_bo, emitted_re] at h2 ua
    have uh : ∀ x, NMem hn x → u x = x := fun x hx => un x (Or.inl hx)
    have ut : ∀ x, NMem tn x → u x = x := fun x hx => un x (Or.inr hx)
    by_cases e1 : k = g2.bo + 1
    · subst e1
      rw [emitted_get_at _ _ (by simp only [emitted_drop, hd2]) (by simp only [emitted_bo])]
      simp [renBlob, renFin, renJmp, jmp0, ur]
    by_cases e2 : k = g2.bo
    · subst e2
      rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_self _ _ hd2]
      simp [renBlob, renPole, renFin, renJmp, jmp0, ur, ua g.re (by omega) (by omega),
        ua (g.re + 1) (by omega) (by omega)]
    rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_ne _ _ (by omega)]
    by_cases e3 : g1.bo ≤ k
    · exact U2 u (ua _ (by omega) (by omega)) uh (fun x a b => ua x (by omega) (by omega)) k e3 (by omega)
    · rw [k2 k (by omega)]
      exact U1 u (ua _ (by omega) (by omega)) ut (fun x a b => ua x (by omega) (by omega)) k h1 (by omega)
  | both rn hn tn ihh iht =>
    intro r o g g' o' h hd f1 f2 o1 o2
    simp only [monoTryLoop] at h
    obtain ⟨rt, ga, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rh, gb, h1, h⟩ := bind_some h
    rw [re_apply] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨ot, g1, ht, h⟩ := bind_some h
    obtain ⟨oh, g2, hh, h⟩ := bind_some h
    split at h
    · exact absurd h (by simp [crashM])
    obtain ⟨os, g3, he, h⟩ := bind_some h
    rw [emit_apply] at he h; simp only [Option.some.injEq, Prod.mk.injEq] at he h
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d1, r1, b1, k1⟩ := monoTryLoop_mono _ _ _ _ _ _ ht
    obtain ⟨d2, r2, b2, k2⟩ := monoTryLoop_mono _ _ _ _ _ _ hh
    simp only at d1 r1 b1 k1
    obtain ⟨G1, C1, l1, u1, U1⟩ := iht _ _ _ _ _ ht hd f1 f2 o1 o2
    have hd1 : g1.drop = false := by rw [d1]; exact hd
    obtain ⟨G2, C2, l2, u2, U2⟩ := ihh _ _ _ _ _ hh hd1 f1 (by have := G1.bo; simp only at this; omega) l1 u1
    simp only at G1 C1 U1
    have hd2 : g2.drop = false := by rw [d2]; exact hd1
    refine ⟨(grow_re _).trans ((grow_re _).trans (G1.trans (G2.trans ((grow_emit (fun j hj => by
        simp [finJumps, jmp0] at hj; subst hj; exact ⟨l2, u2⟩)).trans (grow_emit (fun j hj => by
        simp only [finJumps, jmp0, emitted_bo, List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with hj | hj <;> subst hj <;> simp only [jmp0, emitted_bo]
        · exact ⟨by omega, by omega⟩
        · exact ⟨f1, by omega⟩)))))),
      by simp only [emitted_cond, C2, C1], by simp only [emitted_bo]; omega, by simp only [emitted_bo]; omega,
      fun u ur un ua k h1 h2 => ?_⟩
    simp only [emitted_bo, emitted_re] at h2 ua
    have uh : ∀ x, NMem hn x → u x = x := fun x hx => un x (Or.inr (Or.inl hx))
    have ut : ∀ x, NMem tn x → u x = x := fun x hx => un x (Or.inr (Or.inr hx))
    by_cases e1 : k = g2.bo + 1
    · subst e1
      rw [emitted_get_at _ _ (by simp only [emitted_drop, hd2]) (by simp only [emitted_bo])]
      simp [renBlob, renFin, renJmp, jmp0, ur]
    by_cases e2 : k = g2.bo
    · subst e2
      rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_self _ _ hd2]
      simp [renBlob, renPole, renFin, renJmp, jmp0, ur, ua g.re (by omega) (by omega),
        ua (g.re + 1) (by omega) (by omega), un rn (Or.inl rfl)]
    rw [emitted_get_ne _ _ (by simp only [emitted_bo]; omega), emitted_get_ne _ _ (by omega)]
    by_cases e3 : g1.bo ≤ k
    · exact U2 u (ua _ (by omega) (by omega)) uh (fun x a b => ua x (by omega) (by omega)) k e3 (by omega)
    · rw [k2 k (by omega)]
      exact U1 u (ua _ (by omega) (by omega)) ut (fun x a b => ua x (by omega) (by omega)) k h1 (by omega)

/-! ## The run -/

section Run
variable {S : Type} [HoonSet S] [HoonMapKeys Map]

end Run

/-! ## `+mink` on the tail call -/

/-- The formula of the tail call, `[2 [0 1] [1 k]]`. -/
def tailFol (k : Noun) : Noun := n3 (A 2) (C (A 0) (A 1)) (C (A 1) k)

theorem minkStep_axis1 (lib : Lib) (gul : Noun) (go : Trace → Noun → Noun → Option Tone) (t : Trace) (s : Noun) :
    minkStep lib gul go t s (C (A 0) (A 1)) = some (Tone.zero s) := by
  simp [minkStep, slot?, axisPath, axisPathFuel, slotAtPath]

theorem minkStep_quote (lib : Lib) (gul : Noun) (go : Trace → Noun → Noun → Option Tone) (t : Trace) (s k : Noun) :
    minkStep lib gul go t s (C (A 1) k) = some (Tone.zero k) := by simp [minkStep]

theorem minkStep_two (lib : Lib) (gul : Noun) (go : Trace → Noun → Noun → Option Tone) (t : Trace) (s b c : Noun) :
    minkStep lib gul go t s (C (A 2) (C b c)) = tbind (go t s b) fun s' => tbind (go t s c) fun f' => go t s' f' := by
  simp [minkStep]

theorem minkF_tail_eq (lib : Lib) (gul : Noun) (m : Nat) (tm : Trace) (s k : Noun) :
    minkF lib gul (m + 2) tm s (tailFol k) = minkF lib gul (m + 1) tm s k := by
  rw [minkF_succ_eq]
  simp only [tailFol, n3, minkStep_two, minkF_succ_eq, minkStep_axis1, minkStep_quote, tbind_zero]

theorem minkF_tail {lib : Lib} {gul : Noun} {n : Nat} {tm : Trace} {s k : Noun} {r : Tone}
    (h : minkF lib gul n tm s (tailFol k) = some r) : ∃ j, j < n ∧ minkF lib gul j tm s k = some r := by
  match n, h with
  | m + 2, h => exact ⟨m + 1, by omega, by rw [← minkF_tail_eq]; exact h⟩
  | 0, h => simp [minkF] at h
  | 1, h => exact absurd h (by intro e; cases e)

theorem mink_tail_bwd {lib : Lib} {gul : Noun} {tm : Trace} {s k : Noun} {r : Tone}
    (h : Mink lib gul tm s k r) : Mink lib gul tm s (tailFol k) r := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => simp [minkF] at hm
  | succ m => exact ⟨m + 2, by rw [minkF_tail_eq]; exact hm⟩

theorem Grow.congr_right {g g' g'' : Gen Map} (h : Grow g g') (hb : g''.bo = g'.bo) (hd : g''.drop = g'.drop)
    (hk : ∀ k, HoonMap.get g''.blocks k = HoonMap.get g'.blocks k) : Grow g g'' where
  bo := hb ▸ h.bo
  drop := hd.trans h.drop
  keep := fun k x hk' hx => by rw [hk]; exact h.keep k x hk' hx
  new := fun k x hx => by rw [hk] at hx; rw [hb]; exact h.new k x hx

/-! ## The run meets `DoneOK` -/

section Top
variable {S : Type} [HoonSet S] [HoonMapKeys Map]

/-! ## The top -/

/-- **`finishLUC_contractGB` for `finishLUCM`** (its text, with `runLCM env
true`): the whole-subject code of a nomm whose run for `%done` from
`gen0` meets `RunOKGB` at the needs `N` has the need `this` and meets both
halves of the contract for `N` on the subjects of `P`. -/
theorem finishLUCM_contractGB (lib : Lib) {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} (N : Needs)
    (hR : ∀ {nex : NextL S} {gE : Gen Map}, runLCM env true Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) =
      some (nex, gE) → RunOKGB lib N P f (CGoal.done : CGoal S) gen0 gE nex)
    {c : Straight Map} (h : finishLUCM (S := S) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c := by
  unfold finishLUCM at h
  obtain ⟨⟨nex, gE⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o', sub⟩, g8⟩, hk, hts⟩ := Option.bind_eq_some_iff.mp h
  simp only at hts
  have R : RunOKGB lib N P f (CGoal.done : CGoal S) gen0 gE nex := hR hr
  have T : TopSB gE nex :=
    { ext := R.ext
      grow := R.grow
      cfr := R.cfr
      lo := R.lo
      hi := R.hi
      args := by
        rcases R.ent with ⟨b, _, _, ha⟩ | e
        · exact ha
        · exact e.elim
      regs := fun r hr => by
        rcases R.regs r hr with e | e
        · exact e.elim
        · exact e
      dist := R.dist
      eregs := fun e he => ⟨(R.eregs e he).1, fun r hr => ⟨by
        rcases ((R.eregs e he).2 r hr).1 with a | a
        · exact a.elim
        · exact a, ((R.eregs e he).2 r hr).2⟩⟩
      labs := R.labs
      nodup := R.nodup
      ncond := R.ncond
      econd := R.econd }
  have bad : ∀ {tm : Trace} {r : Tone}, BadC (CGoal.done : CGoal S) tm r → r = Tone.two tm := fun hb => by
    rcases hb with e | ⟨_, _, hp⟩
    · exact e
    · exact hp.elim
  have F := finishTop_genB lib T (fwdPhi lib N P f)
    (fun cf hcf c ned σ O st t gul s ag hned regs hh hn Inv ν n tm r hs hN hS hF hm hI htr => by
      obtain ⟨ton, st', -, -, he, hrel⟩ :=
        R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s s r hI htr hs hm ag hned regs hh hn
      exact ⟨ton, st', he, hrel⟩)
    (fun σ O st t gul s hfs Inv ν n tm r hs _ _ _ hm _ htr =>
      ⟨Tone.two t, st, rfl, by rw [bad ((R.nec s hs hfs).1 gul n tm r hm)]; exact ToneRel.two htr⟩) hk hts
  have B := finishTop_genB lib T (bwdPhi lib N P f)
    (fun cf hcf c ned σ O st t gul s ag hned regs hh hn Inv ν tm hs hN hS hB hI htr ton st'' hx => by
      obtain ⟨r, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s s hI htr hs ag hned regs hh hn _ hx
      obtain ⟨ton', st', -, -, he, hrel⟩ := G
      rw [he] at hx
      cases hx
      exact ⟨r, hm, hrel⟩)
    (fun σ O st t gul s hfs Inv ν tm hs _ _ _ _ htr ton st' hx => by
      cases hx
      obtain ⟨r, hm, hb⟩ := (R.nec s hs hfs).2 gul tm
      rw [bad hb] at hm
      exact ⟨_, hm, ToneRel.two htr⟩) hk hts
  refine ⟨F.1, fun s hs => ⟨fun σ Inv ν O n gul ti tm r hN hS hF hm st hI htr => ?_,
    fun σ Inv ν O gul ti tm hN hS hB st ton st' hI htr hx => ?_⟩⟩
  · exact F.2 σ O st s ti gul Inv ν n tm r hs hN hS hF hm hI htr
  · exact B.2 σ O st s ti gul Inv ν tm hs hN hS hB hI htr ton st' hx

end Top

end Comp
end SkaModel
end Formalization
