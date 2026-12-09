import lemmas.Ska.CompHintRegOps

/-!
# Kept static hints and quiet dynamic tags in `RegGBT` (README Gaps 24.18)

* `RunOKGBT.minkAs`, `RunOKGBT.quietFront`, `RunOKGBT.quietGoal`: the texts
  of `RunOKGB.minkAs` (`CompHintTop.lean`), `RunOKGB.quietFront`,
  `RunOKGB.quietGoal` (`CompHintKeep.lean`) for `RunOKGBT`.
* The quiet kept dynamic tags (`%slog`, `%xray`: not `stopTag`): `+mink`
  of the hint, `FrameOKQ`, `frameOKQ_goes`.  The kept static hint and the
  quiet kept dynamic tag in `RegGBT` (`regGBT_n11sKept`,
  `regGBT_n11dQuiet`) are instances of their `SurGBT` versions
  (CompHintSurKeep.lean).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- (The text of `RunOKGB.minkAs` for `RunOKGBT`.) -/
theorem RunOKGBT.minkAs {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {goal : CGoal S}
    {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAs lib f' f) (R : RunOKGBT lib N P f goal g0 g1 nex) :
    RunOKGBT lib N P f' goal g0 g1 nex where
  ext := R.ext
  grow := R.grow
  cfr := R.cfr
  lo := R.lo
  hi := R.hi
  ent := R.ent
  regs := R.regs
  dist := R.dist
  eregs := R.eregs
  labs := R.labs
  nodup := R.nodup
  nec := fun s hs hfit => by
    obtain ⟨h1, h2⟩ := R.nec s hs hfit
    refine ⟨fun gul n tm r h => ?_, fun gul tm => ?_⟩
    · obtain ⟨n', -, h'⟩ := M.fwd h
      exact h1 gul n' tm r h'
    · obtain ⟨r, hm, hb⟩ := h2 gul tm
      exact ⟨r, M.bwd hm, hb⟩
  ncond := R.ncond
  econd := R.econd
  sem := fun cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI ht hP hm => by
    obtain ⟨n', hn, h'⟩ := M.fwd hm
    exact R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn) st t tm s0 s r hI ht hP h'
  semB := fun cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg => by
    obtain ⟨r, hm, hg'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg
    exact ⟨r, M.bwd hm, hg'⟩

section Blocks
variable {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun}

/-- (The text of `RunOKGB.quietFront` for `RunOKGBT`.) -/
theorem RunOKGBT.quietFront {goal : CGoal S} {g0 g1 : Gen Map} {nex : NextL S}
    (R : RunOKGBT lib N P f goal g0 g1 nex) {p : Pole} (hp : QuietP p) (hta : nex.th.args = [])
    (d1 : g1.drop = false) (u1 : UpBelow g1) :
    RunOKGBT lib N P f goal g0 (g1.emitted ⟨[], [p], Termin.hop nex.th⟩) ⟨nex.laz, jmp0 g1.bo⟩ := by
  have hb := hk_emitted_self d1 (⟨[], [p], Termin.hop nex.th⟩ : Blob)
  have lt1 : ∀ e ∈ entries nex.laz, e.1 < g1.bo := fun e he => (R.labs e he).2.1
  have agr : ∀ {σ : Type} (O : Oracle σ) (c : Straight Map) (gul : Noun) (st : σ) (t : Trace)
      (cf : Map (Nat × List Nat)) (ned : Need) (s0 s : Noun),
      AgreeUB lib O c gul st t cf ned g0 (g1.emitted ⟨[], [p], Termin.hop nex.th⟩) nex.laz s0 s →
      AgreeUB lib O c gul st t cf ned g0 g1 nex.laz s0 s ∧
        HoonMap.get c.blocks g1.bo = some ⟨[], [p], Termin.hop nex.th⟩ := by
    intro σ O c gul st t cf ned s0 s ag
    refine ⟨⟨fun o h0 h1 hn => ?_, fun e he => ?_⟩, ?_⟩
    · rw [ag.1 o h0 (by simp only [Gen.emitted]; omega) hn, hk_emitted_ne _ (by omega)]
    · obtain ⟨A, B, th, h1, h2, h3⟩ := ag.2 e he
      rw [hk_emitted_ne _ (Nat.ne_of_lt (lt1 e he))] at h1
      exact ⟨A, B, th, h1, h2, h3⟩
    · rw [ag.1 g1.bo R.ext.2.1 (by simp only [Gen.emitted]; omega) (fun hm => by
        obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
        have := lt1 e he; omega), hb]
      simp only [Option.map_some, unproxyBlob_quiet hp hta]
  refine ⟨R.ext.trans (ext_emit _ _), R.grow.trans (growU_emit (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj; exact ⟨R.lo, R.hi⟩) u1),
    R.cfr.trans (condFresh_of_eq (Nat.le_refl _) rfl), by have := R.lo; have := R.hi; simp only [jmp0]; omega,
    by simp only [jmp0, Gen.emitted]; omega, Or.inl ⟨_, hb, rfl, rfl⟩, R.regs, R.dist, R.eregs,
    fun e he => ⟨(R.labs e he).1, by have := (R.labs e he).2.1; simp only [Gen.emitted]; omega, by
      rw [hk_emitted_ne _ (Nat.ne_of_lt (lt1 e he))]; exact (R.labs e he).2.2⟩,
    R.nodup, R.nec, R.ncond, R.econd, ?_, ?_⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    have A := fun st' t' => agr O c gul st' t' cf ned s0 s (ag st' t')
    exact goalSemCM_of_goJ (goJ_quiet hp (A st t).2 st regs t)
      (R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm (fun st' t' => (A st' t').1) hned regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    have A := fun st' t' => agr O c gul st' t' cf ned s0 s (ag st' t')
    rw [goJ_quiet hp (A st t).2 st regs t] at hres
    obtain ⟨r, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs (fun st' t' => (A st' t').1)
      hned regs hh hn res hres
    exact ⟨r, hm, goalSemCM_of_goJ (goJ_quiet hp (A st t).2 st regs t) G⟩

/-- (The text of `RunOKGB.quietGoal` for `RunOKGBT`.) -/
theorem RunOKGBT.quietGoal {sur : Sure S} {th : Jmp} {g g' : Gen Map} {nex : NextL S} {p : Pole} (hp : QuietP p)
    (hu : UpBelow g) (d : g.drop = false) (h1 : 1 ≤ th.there) (h2 : th.there < g.bo) (hta : th.args = [])
    (R : RunOKGBT lib N P f (CGoal.next sur (jmp0 g.bo)) (g.emitted ⟨[], [p], Termin.hop th⟩) g' nex) :
    RunOKGBT lib N P f (CGoal.next sur th) g g' nex := by
  have hb' : HoonMap.get g'.blocks g.bo = some ⟨[], [p], Termin.hop th⟩ := by
    rw [R.ext.2.2.2 g.bo (by simp only [Gen.emitted]; omega)]; exact hk_emitted_self d _
  have nlab : ∀ e ∈ entries nex.laz, g.bo < e.1 := fun e he => by
    have := (R.labs e he).1; simp only [Gen.emitted] at this; omega
  have blk : ∀ {σ : Type} (O : Oracle σ) (c : Straight Map) (gul : Noun) (st : σ) (t : Trace)
      (cf : Map (Nat × List Nat)) (ned : Need) (s0 s : Noun),
      AgreeUB lib O c gul st t cf ned g g' nex.laz s0 s →
      HoonMap.get c.blocks g.bo = some ⟨[], [p], Termin.hop th⟩ := by
    intro σ O c gul st t cf ned s0 s ag
    rw [ag.1 _ (Nat.le_refl _) (by have := R.ext.2.1; simp only [Gen.emitted] at this; omega) (fun hm => by
      obtain ⟨e, he, e1⟩ := List.mem_map.mp hm
      have := nlab e he; omega), hb']
    simp only [Option.map_some, unproxyBlob_quiet hp hta]
  have agp : ∀ {σ : Type} (O : Oracle σ) (c : Straight Map) (gul : Noun) (st : σ) (t : Trace)
      (cf : Map (Nat × List Nat)) (ned : Need) (s0 s : Noun),
      AgreeUB lib O c gul st t cf ned g g' nex.laz s0 s →
      AgreeUB lib O c gul st t cf ned (g.emitted ⟨[], [p], Termin.hop th⟩) g' nex.laz s0 s :=
    fun O c gul st t cf ned s0 s ag => ⟨fun o h0' h1 hn => ag.1 o (by simp only [Gen.emitted] at h0'; omega) h1 hn, ag.2⟩
  refine ⟨(ext_emit _ _).trans R.ext, (growU_emit (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj; exact ⟨h1, h2⟩) hu).trans R.grow,
    (condFresh_of_eq (Nat.le_refl _) rfl).trans R.cfr, R.lo, R.hi, ?_, R.regs, R.dist, R.eregs,
    fun e he => ⟨by have := nlab e he; omega, (R.labs e he).2⟩, R.nodup, R.nec, R.ncond, R.econd, ?_, ?_⟩
  · rcases R.ent with fr | e
    · exact Or.inl fr
    · simp only [GoalJ] at e
      rw [e]
      exact Or.inl ⟨_, hb', rfl, rfl⟩
  · intro cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag hned regs hh hn
    exact goalSemCM_next_hop (fun st' regs' => goJ_quiet hp (blk O c gul st t cf ned s0 s (ag st t)) st' regs' t)
      (R.sem cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm
        (fun st' t' => agp O c gul st' t' cf ned s0 s (ag st' t')) hned regs hh hn)
  · intro cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag hned regs hh hn res hres
    obtain ⟨r, hm, G⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs
      (fun st' t' => agp O c gul st' t' cf ned s0 s (ag st' t')) hned regs hh hn res hres
    exact ⟨r, hm, goalSemCM_next_hop
      (fun st' regs' => goJ_quiet hp (blk O c gul st t cf ned s0 s (ag st t)) st' regs' t) G⟩

end Blocks

/-! ## Kept dynamic tags that push nothing (`%slog`, `%xray`: not `stopTag`) -/

section QuietExec
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun}
  {Inv : σ → Prop} {ν : σ → Needs}

theorem minkF_n11d_quiet (lib : Lib) (gul : Noun) (n : Nat) (tm : Trace) (s : Noun) {tag : Nat}
    (hst : stopTag tag = false) (fh f : Noun) :
    minkF lib gul (n + 1) tm s (n3 (A 11) (C (A tag) fh) f) =
      tbind (minkF lib gul n tm s fh) fun _ => minkF lib gul n tm s f := by
  rw [minkF_n11d_any]; simp only [hst, Bool.false_eq_true, if_false, tbind_zero_id]

theorem mink_n11d_quiet {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {tag : Nat} (hst : stopTag tag = false)
    {fh f : Noun} {v : Noun} {r : Tone} (hh : Mink lib gul tm s fh (Tone.zero v))
    (hf : Mink lib gul tm s f r) : Mink lib gul tm s (n3 (A 11) (C (A tag) fh) f) r := by
  obtain ⟨n1, e1⟩ := hh
  obtain ⟨n2, e2⟩ := hf
  refine ⟨max n1 n2 + 1, ?_⟩
  rw [minkF_n11d_quiet lib gul _ tm s hst, minkF_le lib gul (Nat.le_max_left n1 n2) _ _ _ _ e1]
  exact minkF_le lib gul (Nat.le_max_right n1 n2) _ _ _ _ e2

theorem mink_n11d_clueQ {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {tag : Nat} (hst : stopTag tag = false)
    {fh f : Noun} {r : Tone} (hh : Mink lib gul tm s fh r) (hr : ∀ q, r ≠ Tone.zero q) :
    Mink lib gul tm s (n3 (A 11) (C (A tag) fh) f) r := by
  obtain ⟨n1, e1⟩ := hh
  refine ⟨n1 + 1, ?_⟩
  rw [minkF_n11d_quiet lib gul _ tm s hst, e1]
  rcases r with q | b | tr
  · exact absurd rfl (hr q)
  · rfl
  · rfl

/-- The blocks of a kept dynamic tag that is not `stopTag`. -/
def FrameOKQ (c : Straight Map) (tag toke : Nat) (body : Noun) (prol o epil : Nat) (th : Jmp) : Prop :=
  stopTag tag = false ∧
  HoonMap.get c.blocks prol = some ⟨[], [Pole.hdp tag toke body], Termin.hop (jmp0 o)⟩ ∧
  HoonMap.get c.blocks epil = some ⟨[], [Pole.hde tag toke body], Termin.hop th⟩

/-- **The quiet frame**: the prologue and the epilogue are hops at the same
trace (`goJ_hdp_quiet`, `goJ_hde_quiet`). -/
theorem frameOKQ_goes {tag toke : Nat} {body : Noun} {prol o epil : Nat} {th : Jmp}
    (F : FrameOKQ c tag toke body prol o epil th) {sur : Sure S} {K : Nat → Prop} {st : σ}
    {regs : Map (Option Noun)} {t tm : Trace} {r : Tone}
    (G : GoalSemCM lib O c gul Inv ν K st regs t tm (jmp0 o) (CGoal.next sur (jmp0 epil)) r) :
    GoalSemCM lib O c gul Inv ν K st regs t tm (jmp0 prol) (CGoal.next sur th) r :=
  goalSemCM_of_goJ (goJ_hdp_quiet F.1 F.2.1 st regs t)
    (goalSemCM_next_hop (fun st' regs' => goJ_hde_quiet F.1 F.2.2 st' regs' t) G)

end QuietExec

end Comp
end SkaModel
end Formalization
