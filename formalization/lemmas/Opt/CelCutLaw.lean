import lemmas.Total.SoftCutStatic
import lemmas.Opt.CelCut

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The law of `+soft-cut` for the cell guard (track OPT, run one; (CEL), emitter (E2))

`+soft-cut` (Hoon line 5735, model `softCutM`) emits `%cel src` unless the part `[org x]` is in its table `chk`,
and `%hed src` / `%tal src` unless the half is in its table `got`.  `org` is the register of the request seen
through `cond.gen`, so the guard holds on the view through `unproxy` only (rows: the raw form is false at 71 of
2425 member states).  The law is stated for any map `u` of registers that is the identity from `B` up.

* `partReg got e`: the register of the part `e = [org x]`: `org` at `x = 1`, the table's register otherwise.
* `ChkC got chk C`: every part of `chk` has its register in the set `C` of registers known to hold a cell.
* `CutC u org src x C got g ops got' chk' g'`: seen through `u`, the ops pass the checker `SplitsIn` from `C`
  (`spl`); the table behind has its registers in the set behind (`chk`); a register of the set behind is of the
  set in front, the source, a register of the table at a key under `x`, or new (`gro`).
* `cutC_join`: the list step (prefix, `%cel`, `%hed`, the head's ops, `%tal`, the tail's ops).
* `cutGo_cel`: `cutGo` has the law when the walks into the halves have it.
* **`softCut_cel`**: `softCutM` keeps the table (`got` only grows) and has `CutC` from every set `C` that the
  registers of the need are not in, that is below `re-gen`, and that has `ChkC`.
* **`softCuts_cel`**: the loop `softCutsM` over the requests: seen through `unproxy` of `cond.gen`, its ops pass
  the checker.

Hypotheses of `softCut_cel` beside those of the totality track's `softCut_static`: `u` is the identity from `B`
up; the registers of the need are sent below `B` and not to `org`; `org` and the table's registers are below
`re-gen`; the source is the register of its part.  NOT proved here: the hypotheses of `softCuts_cel` at the call
of `softCutsM` in `softEmit`, and the step from the ops to the block they are put into.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-- The register of a part `[org x]`: `org` itself at `x = 1`, the register of the table `got` otherwise. -/
def partReg (got : SoftGot) (e : Nat × Nat) : Option Nat := if e.2 = 1 then Option.some e.1 else got.lookup e

theorem partReg_one (got : SoftGot) (o : Nat) : partReg got (o, 1) = Option.some o := if_pos rfl

theorem partReg_ne (got : SoftGot) (o : Nat) {y : Nat} (h : y ≠ 1) : partReg got (o, y) = got.lookup (o, y) :=
  if_neg h

theorem partReg_mono {got got' : SoftGot}
    (h : ∀ key v, got.lookup key = Option.some v → got'.lookup key = Option.some v) {e : Nat × Nat} {v : Nat}
    (hv : partReg got e = Option.some v) : partReg got' e = Option.some v := by
  unfold partReg at hv ⊢
  by_cases h1 : e.2 = 1
  · rw [if_pos h1] at hv ⊢; exact hv
  · rw [if_neg h1] at hv ⊢; exact h _ _ hv

/-- Every checked part has its register in the set. -/
def ChkC (got : SoftGot) (chk : SoftChk) (C : Nat → Prop) : Prop :=
  ∀ e ∈ chk, ∃ v, partReg got e = Option.some v ∧ C v

/-- **The law of a cut**, seen through `u`. -/
structure CutC (u : Nat → Nat) (org src x : Nat) (C : Nat → Prop) (got : SoftGot) (g : Comp.Gen TM)
    (ops : List Pole) (got' : SoftGot) (chk' : SoftChk) (g' : Comp.Gen TM) : Prop where
  spl : SplitsIn C (ops.map (renPole u))
  chk : ChkC got' chk' (celAfter C (ops.map (renPole u)))
  gro : ∀ v, celAfter C (ops.map (renPole u)) v →
    C v ∨ v = u src ∨ (∃ y, 2 * x ≤ y ∧ got.lookup (org, y) = Option.some v) ∨ (g.re ≤ v ∧ v < g'.re)

theorem cutC_nil {u : Nat → Nat} {org src x : Nat} {C : Nat → Prop} {got : SoftGot} {chk : SoftChk}
    {g : Comp.Gen TM} (h : ChkC got chk C) : CutC u org src x C got g [] got chk g :=
  ⟨trivial, h, fun v hv => Or.inl hv⟩

theorem cutC_mov {u : Nat → Nat} {org src x r : Nat} {C : Nat → Prop} {got : SoftGot} {chk : SoftChk}
    {g : Comp.Gen TM} (hr : ¬ C (u r)) (h : ChkC got chk C) :
    CutC u org src x C got g [Pole.mov src r] got chk g := by
  refine ⟨⟨fun s hs => (by cases hs), trivial⟩, fun e he => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv, hc⟩ := h e he
    refine ⟨v, hv, Or.inr ⟨hc, fun e' => ?_⟩⟩
    have e2 : u r = v := Option.some.inj e'
    exact hr (e2 ▸ hc)
  · rcases hv with e | hc
    · cases e
    · exact Or.inl hc.1

/-! ## The table with the two halves -/

/-- The table `got` behind the two puts of `+soft-cut`. -/
def gotTwo (useH useT : Bool) (org x rh rt : Nat) (got : SoftGot) : SoftGot :=
  if useT then ((org, 2 * x + 1), rt) :: (if useH then ((org, 2 * x), rh) :: got else got)
  else (if useH then ((org, 2 * x), rh) :: got else got)

theorem gotTwo_cases {useH useT : Bool} {org x rh rt : Nat} {got : SoftGot} {key : Nat × Nat} {v : Nat}
    (h : (gotTwo useH useT org x rh rt got).lookup key = Option.some v) :
    (key = (org, 2 * x + 1) ∧ v = rt) ∨ (key = (org, 2 * x) ∧ v = rh) ∨ got.lookup key = Option.some v := by
  unfold gotTwo at h
  rcases lookup_got2 h with ⟨_, a, b⟩ | ⟨_, a, b⟩ | c
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr (Or.inl ⟨a, b⟩)
  · exact Or.inr (Or.inr c)

theorem lookup_cons_keep {got : SoftGot} {k0 : Nat × Nat} {r : Nat}
    (h0 : got.lookup k0 = Option.some r ∨ got.lookup k0 = Option.none) {key : Nat × Nat} {v : Nat}
    (h : got.lookup key = Option.some v) : List.lookup key ((k0, r) :: got) = Option.some v := by
  by_cases e : key = k0
  · subst e
    rcases h0 with c | c
    · rw [c] at h; cases h; simp [List.lookup]
    · rw [c] at h; cases h
  · have hb : (key == k0) = false := by simpa using e
    simpa [List.lookup, hb] using h

theorem gotTwo_mono {useH useT : Bool} {org x rh rt : Nat} {got : SoftGot}
    (hh : got.lookup (org, 2 * x) = Option.some rh ∨ got.lookup (org, 2 * x) = Option.none)
    (ht : got.lookup (org, 2 * x + 1) = Option.some rt ∨ got.lookup (org, 2 * x + 1) = Option.none)
    {key : Nat × Nat} {v : Nat} (h : got.lookup key = Option.some v) :
    (gotTwo useH useT org x rh rt got).lookup key = Option.some v := by
  unfold gotTwo
  have ne : ((org, 2 * x + 1) : Nat × Nat) ≠ (org, 2 * x) := by
    intro e; have := (Prod.mk.inj e).2; omega
  have hb : (((org, 2 * x + 1) : Nat × Nat) == (org, 2 * x)) = false := by simp
  cases useT <;> cases useH
  · exact h
  · exact lookup_cons_keep hh h
  · exact lookup_cons_keep ht h
  · refine lookup_cons_keep ?_ (lookup_cons_keep hh h)
    rcases ht with c | c
    · exact Or.inl (lookup_cons_keep hh c)
    · right
      simpa [List.lookup, hb] using c

theorem gotTwo_h {useT : Bool} {org x rh rt : Nat} {got : SoftGot} :
    (gotTwo true useT org x rh rt got).lookup (org, 2 * x) = Option.some rh := by
  unfold gotTwo
  have ne : ((org, 2 * x) : Nat × Nat) ≠ (org, 2 * x + 1) := by
    intro e; have := (Prod.mk.inj e).2; omega
  have hb : (((org, 2 * x) : Nat × Nat) == (org, 2 * x + 1)) = false := by simp
  cases useT
  · simp
  · simp [List.lookup, hb]

theorem gotTwo_t {useH : Bool} {org x rh rt : Nat} {got : SoftGot} :
    (gotTwo useH true org x rh rt got).lookup (org, 2 * x + 1) = Option.some rt := by
  unfold gotTwo
  simp

/-! ## The list step -/

set_option maxHeartbeats 800000 in
/-- **The list step of a cut.** -/
theorem cutC_join {u : Nat → Nat} {B org src x rh rt : Nat} {C : Nat → Prop}
    {pfx celL hedL talL oa ob : List Pole} {pr Nh Nt : List Nat}
    {got got1 gotA gotZ : SoftGot} {chk chkA chkZ : SoftChk} {g g1 g2 gA gZ : Comp.Gen TM}
    (hu : ∀ v, B ≤ v → u v = v)
    (hpfx : (pfx = [] ∧ pr = []) ∨ ∃ r, pfx = [Pole.mov src r] ∧ pr = [r])
    (hcel : celL = [Pole.cel src] ∨ (celL = [] ∧ (org, x) ∈ chk))
    (hhed : hedL = [] ∨ (hedL = [Pole.hed src rh] ∧ rh = g.re))
    (htal : talL = [] ∨ (talL = [Pole.tal src rt] ∧ rt = g1.re ∧ g1.re < g2.re))
    (hx : 1 ≤ x) (hg : B ≤ g.re) (h01 : g.re ≤ g1.re) (h12 : g1.re ≤ g2.re) (h2A : g2.re ≤ gA.re)
    (hAZ : gA.re ≤ gZ.re)
    (hrhB : B ≤ rh) (hrtB : B ≤ rt) (hrhU : rh < g1.re) (hrtU : rt < g2.re)
    (hRh : got.lookup (org, 2 * x) = Option.some rh ∨ g.re ≤ rh)
    (hRt : got.lookup (org, 2 * x + 1) = Option.some rt ∨ g1.re ≤ rt)
    (hgot : ∀ key v, got.lookup key = Option.some v → B ≤ v)
    (hgotU : ∀ key v, got.lookup key = Option.some v → v < g.re)
    (hNu : ∀ r ∈ pr ++ (Nh ++ Nt), u r < B ∧ u r ≠ org)
    (hNuC : ∀ r ∈ pr ++ (Nh ++ Nt), ¬ C (u r))
    (hC : ∀ v, C v → v < g.re) (horg : org < g.re)
    (hchk : ChkC got chk C) (hS : partReg got (org, x) = Option.some (u src))
    (look2 : ∀ key v, got1.lookup key = Option.some v →
      (key = (org, 2 * x + 1) ∧ v = rt) ∨ (key = (org, 2 * x) ∧ v = rh) ∨ got.lookup key = Option.some v)
    (mon1 : ∀ key v, got.lookup key = Option.some v → got1.lookup key = Option.some v)
    (dstA : ∀ d ∈ oa.filterMap aliasDst, d ∈ Nh ∨ (g2.re ≤ d ∧ d < gA.re))
    (tabA : ∀ key v, gotA.lookup key = Option.some v →
      got1.lookup key = Option.some v ∨ v ∈ oa.filterMap aliasDst)
    (gotBA : ∀ key v, gotA.lookup key = Option.some v → B ≤ v)
    (HA : ∀ C0 : Nat → Prop, (∀ r ∈ Nh, ¬ C0 (u r)) → (∀ v, C0 v → v < g2.re) →
      ChkC got1 ((org, x) :: chk) C0 → CutC u org rh (2 * x) C0 got1 g2 oa gotA chkA gA)
    (HB : ∀ C0 : Nat → Prop, (∀ r ∈ Nt, ¬ C0 (u r)) → (∀ v, C0 v → v < gA.re) →
      ChkC gotA chkA C0 → CutC u org rt (2 * x + 1) C0 gotA gA ob gotZ chkZ gZ) :
    CutC u org src x C got g (pfx ++ celL ++ hedL ++ oa ++ talL ++ ob) gotZ chkZ gZ := by
  -- the source seen through `u`
  have hsrc : u src = org ∨ B ≤ u src := by
    by_cases h1 : x = 1
    · subst h1; rw [partReg_one] at hS; exact Or.inl (Option.some.inj hS).symm
    · rw [partReg_ne _ _ h1] at hS; exact Or.inr (hgot _ _ hS)
  have hsrcU : u src < g.re := by
    by_cases h1 : x = 1
    · subst h1; rw [partReg_one] at hS; rw [← Option.some.inj hS]; exact horg
    · rw [partReg_ne _ _ h1] at hS; exact hgotU _ _ hS
  have hNsrc : ∀ r ∈ pr ++ (Nh ++ Nt), u r ≠ u src := by
    intro r hr e
    obtain ⟨a, b⟩ := hNu r hr
    rcases hsrc with c | c
    · exact b (e.trans c)
    · omega
  have hurh : u rh = rh := hu rh hrhB
  have hurt : u rt = rt := hu rt hrtB
  have hCchk : (org, x) ∈ chk → C (u src) := by
    intro hm
    obtain ⟨w, hw, hc⟩ := hchk _ hm
    rw [hS] at hw
    rw [Option.some.inj hw]; exact hc
  -- the three first pieces
  have K1 : ∀ v, celAfter C (pfx.map (renPole u)) v ↔ C v := by
    intro v
    rcases hpfx with ⟨e, _⟩ | ⟨r, e, er⟩
    · subst e; exact Iff.rfl
    · subst e
      constructor
      · rintro (e | hc)
        · cases e
        · exact hc.1
      · intro hc
        refine Or.inr ⟨hc, fun e' => ?_⟩
        have e2 : u r = v := Option.some.inj e'
        exact hNuC r (by rw [er]; simp) (e2 ▸ hc)
  have S1 : SplitsIn C (pfx.map (renPole u)) := by
    rcases hpfx with ⟨e, _⟩ | ⟨r, e, er⟩
    · subst e; exact trivial
    · subst e; exact ⟨fun s hs => (by cases hs), trivial⟩
  have K2 : ∀ v, celAfter (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)) v ↔ C v ∨ v = u src := by
    intro v
    rcases hcel with e | ⟨e, hm⟩
    · subst e
      constructor
      · rintro (e | hc)
        · exact Or.inr (Pole.cel.inj e).symm
        · exact Or.inl ((K1 v).1 hc.1)
      · rintro (hc | e)
        · exact Or.inr ⟨(K1 v).2 hc, fun e' => by cases e'⟩
        · subst e; exact Or.inl rfl
    · subst e
      constructor
      · intro hc; exact Or.inl ((K1 v).1 hc)
      · rintro (hc | e)
        · exact (K1 v).2 hc
        · subst e; exact (K1 _).2 (hCchk hm)
  have S2 : SplitsIn (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)) := by
    rcases hcel with e | ⟨e, hm⟩
    · subst e; exact ⟨fun s hs => (by cases hs), trivial⟩
    · subst e; exact trivial
  have K3 : ∀ v, celAfter (celAfter (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)))
      (hedL.map (renPole u)) v ↔ C v ∨ v = u src := by
    intro v
    rcases hhed with e | ⟨e, er⟩
    · subst e; exact K2 v
    · subst e
      constructor
      · rintro (e | hc)
        · cases e
        · exact (K2 v).1 hc.1
      · intro hc
        refine Or.inr ⟨(K2 v).2 hc, fun e' => ?_⟩
        have e2 : u rh = v := Option.some.inj e'
        rcases hc with hc | hc
        · have := hC v hc; omega
        · omega
  have S3 : SplitsIn (celAfter (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)))
      (hedL.map (renPole u)) := by
    rcases hhed with e | ⟨e, er⟩
    · subst e; exact trivial
    · subst e
      refine ⟨fun s hs => ?_, trivial⟩
      have e2 : u src = s := Option.some.inj hs
      exact e2 ▸ (K2 _).2 (Or.inr rfl)
  -- the head
  have A := HA _ (fun r hr hc => by
      rcases (K3 _).1 hc with c | c
      · exact hNuC r (List.mem_append_right _ (List.mem_append_left _ hr)) c
      · exact hNsrc r (List.mem_append_right _ (List.mem_append_left _ hr)) c)
    (fun v hv => by
      rcases (K3 v).1 hv with c | c
      · have := hC v c; omega
      · omega)
    (fun e he => by
      rcases List.mem_cons.1 he with e1 | e1
      · subst e1
        exact ⟨u src, partReg_mono mon1 hS, (K3 _).2 (Or.inr rfl)⟩
      · obtain ⟨w, hw, hc⟩ := hchk e e1
        exact ⟨w, partReg_mono mon1 hw, (K3 _).2 (Or.inl hc)⟩)
  have G4 : ∀ v, celAfter (celAfter (celAfter (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)))
      (hedL.map (renPole u))) (oa.map (renPole u)) v →
      (C v ∨ v = u src) ∨ v = rh ∨ (∃ y, 2 * (2 * x) ≤ y ∧ got1.lookup (org, y) = Option.some v) ∨
        (g2.re ≤ v ∧ v < gA.re) := by
    intro v hv
    rcases A.gro v hv with c | c | c | c
    · exact Or.inl ((K3 v).1 c)
    · exact Or.inr (Or.inl (c.trans hurh))
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr c))
  have hC4src : celAfter (celAfter (celAfter (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)))
      (hedL.map (renPole u))) (oa.map (renPole u)) (u src) := by
    refine celAfter_keep ((K3 _).2 (Or.inr rfl)) (fun q hq e' => ?_)
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    rw [aliasDst_ren] at e'
    obtain ⟨d, hd, ed⟩ := Option.map_eq_some_iff.mp e'
    rcases dstA d (List.mem_filterMap.2 ⟨q0, hq0, hd⟩) with c | c
    · exact hNsrc d (List.mem_append_right _ (List.mem_append_left _ c)) ed
    · have := hu d (by omega); omega
  -- a register of the table with the two halves
  have R1 : ∀ y v, 2 * x ≤ y → got1.lookup (org, y) = Option.some v →
      C v ∨ v = u src ∨ (∃ y, 2 * x ≤ y ∧ got.lookup (org, y) = Option.some v) ∨ (g.re ≤ v ∧ v < gZ.re) := by
    intro y v hy hv
    rcases look2 _ _ hv with ⟨_, c⟩ | ⟨_, c⟩ | c
    · subst c
      rcases hRt with d | d
      · exact Or.inr (Or.inr (Or.inl ⟨2 * x + 1, by omega, d⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · subst c
      rcases hRh with d | d
      · exact Or.inr (Or.inr (Or.inl ⟨2 * x, by omega, d⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨y, hy, c⟩))
  have V1 : ∀ key v, got1.lookup key = Option.some v → B ≤ v ∧ v < g2.re := by
    intro key v hv
    rcases look2 _ _ hv with ⟨_, c⟩ | ⟨_, c⟩ | c
    · subst c; exact ⟨hrtB, hrtU⟩
    · subst c; exact ⟨hrhB, by omega⟩
    · have := hgot _ _ c; have := hgotU _ _ c; exact ⟨by omega, by omega⟩
  -- the `%tal`
  have hC4rt : talL ≠ [] → ¬ celAfter (celAfter (celAfter (celAfter C (pfx.map (renPole u)))
      (celL.map (renPole u))) (hedL.map (renPole u))) (oa.map (renPole u)) rt := by
    intro hne hc
    rcases htal with e | ⟨_, er, er2⟩
    · exact hne e
    · rcases G4 rt hc with (c | c) | c | ⟨y, hy, c⟩ | c
      · have := hC rt c; omega
      · omega
      · omega
      · rcases look2 _ _ c with ⟨k1, _⟩ | ⟨k1, _⟩ | c
        · have := (Prod.mk.inj k1).2; omega
        · have := (Prod.mk.inj k1).2; omega
        · have := hgotU _ _ c; omega
      · omega
  have K5 : ∀ v, celAfter (celAfter (celAfter (celAfter (celAfter C (pfx.map (renPole u)))
      (celL.map (renPole u))) (hedL.map (renPole u))) (oa.map (renPole u))) (talL.map (renPole u)) v ↔
      celAfter (celAfter (celAfter (celAfter C (pfx.map (renPole u))) (celL.map (renPole u)))
        (hedL.map (renPole u))) (oa.map (renPole u)) v := by
    intro v
    rcases htal with e | ⟨e, er, er2⟩
    · subst e; exact Iff.rfl
    · have hn := hC4rt (by rw [e]; exact List.cons_ne_nil _ _)
      subst e
      constructor
      · rintro (e | hc)
        · cases e
        · exact hc.1
      · intro hc
        refine Or.inr ⟨hc, fun e' => ?_⟩
        have e2 : u rt = v := Option.some.inj e'
        exact hn (by rw [← hurt, e2]; exact hc)
  have S5 : SplitsIn (celAfter (celAfter (celAfter (celAfter C (pfx.map (renPole u)))
      (celL.map (renPole u))) (hedL.map (renPole u))) (oa.map (renPole u))) (talL.map (renPole u)) := by
    rcases htal with e | ⟨e, er, er2⟩
    · subst e; exact trivial
    · subst e
      refine ⟨fun s hs => ?_, trivial⟩
      have e2 : u src = s := Option.some.inj hs
      exact e2 ▸ hC4src
  -- the tail
  have Bc := HB _ (fun r hr hc => by
      have hr' : r ∈ pr ++ (Nh ++ Nt) := List.mem_append_right _ (List.mem_append_right _ hr)
      obtain ⟨a, b⟩ := hNu r hr'
      rcases G4 _ ((K5 _).1 hc) with (c | c) | c | ⟨y, hy, c⟩ | c
      · exact hNuC r hr' c
      · exact hNsrc r hr' c
      · omega
      · have := (V1 _ _ c).1; omega
      · omega)
    (fun v hv => by
      rcases G4 _ ((K5 _).1 hv) with (c | c) | c | ⟨y, hy, c⟩ | c
      · have := hC v c; omega
      · omega
      · omega
      · have := (V1 _ _ c).2; omega
      · omega)
    (fun e he => by
      obtain ⟨w, hw, hc⟩ := A.chk e he
      exact ⟨w, hw, (K5 _).2 hc⟩)
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_append, splitsIn_append, celAfter_append]
    exact ⟨⟨⟨⟨⟨S1, S2⟩, S3⟩, A.spl⟩, S5⟩, Bc.spl⟩
  · simp only [List.map_append, celAfter_append]
    exact Bc.chk
  · simp only [List.map_append, celAfter_append]
    intro v hv
    rcases Bc.gro v hv with c | c | ⟨y, hy, c⟩ | c
    · rcases G4 _ ((K5 _).1 c) with (c | c) | c | ⟨y, hy, c⟩ | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · subst c
        rcases hRh with d | d
        · exact Or.inr (Or.inr (Or.inl ⟨2 * x, by omega, d⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact R1 y v (by omega) c
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rw [hurt] at c
      subst c
      rcases hRt with d | d
      · exact Or.inr (Or.inr (Or.inl ⟨2 * x + 1, by omega, d⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rcases tabA _ _ c with d | d
      · exact R1 y v (by omega) d
      · rcases dstA v d with d1 | d1
        · have hb := gotBA _ _ c
          have := (hNu v (List.mem_append_right _ (List.mem_append_left _ d1))).1
          have := hu v hb
          omega
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, c.2⟩))

/-! ## `cutGo` and `softCutM` -/

set_option maxHeartbeats 1600000 in
/-- **`cutGo` has the law**, when the walks into the halves have it. -/
theorem cutGo_cel {u : Nat → Nat} {B org : Nat} (hu : ∀ v, B ≤ v → u v = v) {pfx : List Pole} {pr : List Nat}
    {useH useT : Bool} {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM} {Nh Nt : List Nat}
    {src x : Nat} {ph pt : Nat × Nat} {got : SoftGot} {chk : SoftChk} {g g' : Comp.Gen TM} {ops : List Pole}
    {tops : List (Nat × Nat × Need)} {got' : SoftGot} {chk' : SoftChk}
    (hpfx : (pfx = [] ∧ pr = []) ∨ ∃ r, pfx = [Pole.mov src r] ∧ pr = [r])
    (hg : B ≤ g.re) (hx : 1 ≤ x)
    (hgot : ∀ key v, got.lookup key = Option.some v → B ≤ v)
    (hNu : ∀ r ∈ pr ++ (Nh ++ Nt), u r < B ∧ u r ≠ org) (horg : org < g.re)
    (hgotU : ∀ key v, got.lookup key = Option.some v → v < g.re)
    (hS : partReg got (org, x) = Option.some (u src))
    (hH : ∀ (s : Nat) (gt : SoftGot) (c : SoftChk) (g0 : Comp.Gen TM) (oa : List Pole)
      (ta : List (Nat × Nat × Need)) (gt' : SoftGot) (c' : SoftChk) (g1 : Comp.Gen TM) (n p : Nat), B ≤ g0.re →
      B ≤ s → (∀ key v, gt.lookup key = Option.some v → B ≤ v) →
      (∀ key v, gt.lookup key = Option.some v → v < g0.re) → org < g0.re →
      (useH = true → partReg gt (org, 2 * x) = Option.some (u s)) →
      fh s (2 * x) n p gt c g0 = some ((oa, ta, gt', c'), g1) →
      CutS B org s (2 * x) Nh gt g0 oa ta gt' g1 ∧
      (∀ key v, gt.lookup key = Option.some v → gt'.lookup key = Option.some v) ∧
      ∀ C0 : Nat → Prop, (∀ r ∈ Nh, ¬ C0 (u r)) → (∀ v, C0 v → v < g0.re) → ChkC gt c C0 →
        CutC u org s (2 * x) C0 gt g0 oa gt' c' g1)
    (hT : ∀ (s : Nat) (gt : SoftGot) (c : SoftChk) (g0 : Comp.Gen TM) (oa : List Pole)
      (ta : List (Nat × Nat × Need)) (gt' : SoftGot) (c' : SoftChk) (g1 : Comp.Gen TM) (n p : Nat), B ≤ g0.re →
      B ≤ s → (∀ key v, gt.lookup key = Option.some v → B ≤ v) →
      (∀ key v, gt.lookup key = Option.some v → v < g0.re) → org < g0.re →
      (useT = true → partReg gt (org, 2 * x + 1) = Option.some (u s)) →
      ft s (2 * x + 1) n p gt c g0 = some ((oa, ta, gt', c'), g1) →
      CutS B org s (2 * x + 1) Nt gt g0 oa ta gt' g1 ∧
      (∀ key v, gt.lookup key = Option.some v → gt'.lookup key = Option.some v) ∧
      ∀ C0 : Nat → Prop, (∀ r ∈ Nt, ¬ C0 (u r)) → (∀ v, C0 v → v < g0.re) → ChkC gt c C0 →
        CutC u org s (2 * x + 1) C0 gt g0 oa gt' c' g1)
    (hk : cutGo org pfx useH useT fh ft src x ph pt got chk g = some ((ops, tops, got', chk'), g')) :
    (∀ key v, got.lookup key = Option.some v → got'.lookup key = Option.some v) ∧
    ∀ C : Nat → Prop, (∀ r ∈ pr ++ (Nh ++ Nt), ¬ C (u r)) → (∀ v, C v → v < g.re) → ChkC got chk C →
      CutC u org src x C got g ops got' chk' g' := by
  unfold cutGo at hk
  simp only [pegF_2, pegF_3] at hk
  obtain ⟨rh, g1, e1, hk⟩ := bindC_some hk
  obtain ⟨rt, g2, e2, hk⟩ := bindC_some hk
  obtain ⟨⟨oa, ta, got3, chk2⟩, g3, eh, hk⟩ := bindC_some hk
  obtain ⟨⟨ob, tb, gotZ, chkZ⟩, gZ, et, hk⟩ := bindC_some hk
  have hk' := Option.some.inj hk
  cases hk'
  have c1 := gotReg_cases _ g g1 rh e1
  have c2 := gotReg_cases _ g1 g2 rt e2
  have hRh : (got.lookup (org, 2 * x) = some rh ∧ g1.re = g.re) ∨
      (got.lookup (org, 2 * x) = none ∧ rh = g.re ∧ g1.re = g.re + 1) := by
    rcases c1 with ⟨e, e'⟩ | ⟨e, e', ex⟩
    · exact Or.inl ⟨e, by rw [e']⟩
    · exact Or.inr ⟨e, e', by rw [ex]⟩
  have hRt : (got.lookup (org, 2 * x + 1) = some rt ∧ g2.re = g1.re) ∨
      (got.lookup (org, 2 * x + 1) = none ∧ rt = g1.re ∧ g2.re = g1.re + 1) := by
    rcases c2 with ⟨e, e'⟩ | ⟨e, e', ex⟩
    · exact Or.inl ⟨e, by rw [e']⟩
    · exact Or.inr ⟨e, e', by rw [ex]⟩
  have h01 : g.re ≤ g1.re := by rcases hRh with ⟨_, c⟩ | ⟨_, _, c⟩ <;> omega
  have h12 : g1.re ≤ g2.re := by rcases hRt with ⟨_, c⟩ | ⟨_, _, c⟩ <;> omega
  have hrhB : B ≤ rh := by
    rcases hRh with ⟨c, _⟩ | ⟨_, c, _⟩
    · exact hgot _ _ c
    · omega
  have hrtB : B ≤ rt := by
    rcases hRt with ⟨c, _⟩ | ⟨_, c, _⟩
    · exact hgot _ _ c
    · omega
  have hrhU : rh < g1.re := by
    rcases hRh with ⟨c, c'⟩ | ⟨_, c, c'⟩
    · have := hgotU _ _ c; omega
    · omega
  have hrtU : rt < g2.re := by
    rcases hRt with ⟨c, c'⟩ | ⟨_, c, c'⟩
    · have := hgotU _ _ c; omega
    · omega
  have hh0 : got.lookup (org, 2 * x) = some rh ∨ got.lookup (org, 2 * x) = none := by
    rcases hRh with ⟨c, _⟩ | ⟨c, _⟩
    · exact Or.inl c
    · exact Or.inr c
  have ht0 : got.lookup (org, 2 * x + 1) = some rt ∨ got.lookup (org, 2 * x + 1) = none := by
    rcases hRt with ⟨c, _⟩ | ⟨c, _⟩
    · exact Or.inl c
    · exact Or.inr c
  have mon1 : ∀ key v, got.lookup key = some v → (gotTwo useH useT org x rh rt got).lookup key = some v :=
    fun key v h => gotTwo_mono hh0 ht0 h
  have V1 : ∀ key v, (gotTwo useH useT org x rh rt got).lookup key = some v → B ≤ v ∧ v < g2.re := by
    intro key v hv
    rcases gotTwo_cases hv with ⟨_, c⟩ | ⟨_, c⟩ | c
    · subst c; exact ⟨hrtB, hrtU⟩
    · subst c; exact ⟨hrhB, by omega⟩
    · have := hgot _ _ c; have := hgotU _ _ c; exact ⟨by omega, by omega⟩
  have hSh : useH = true → partReg (gotTwo useH useT org x rh rt got) (org, 2 * x) = some (u rh) := by
    intro hU
    rw [hU, partReg_ne _ _ (by omega), hu rh hrhB]; exact gotTwo_h
  obtain ⟨SH, mA, HA⟩ := hH rh (gotTwo useH useT org x rh rt got) _ g2 oa ta got3 chk2 g3 ph.1 ph.2 (by omega)
    hrhB (fun key v h => (V1 key v h).1) (fun key v h => (V1 key v h).2) (by omega) hSh eh
  have h2A := SH.le
  have V3 : ∀ key v, got3.lookup key = some v → v < g3.re := by
    intro key v hv
    rcases SH.tab key v hv with c | c
    · have := (V1 key v c).2; omega
    · rcases SH.dst v c with d | d
      · have hb := SH.gotB key v hv
        have := (hNu v (List.mem_append_right _ (List.mem_append_left _ d))).1
        have := hu v hb
        omega
      · exact d.2
  have hSt : useT = true → partReg got3 (org, 2 * x + 1) = some (u rt) := by
    intro hU
    rw [partReg_ne _ _ (by omega), hu rt hrtB]
    refine mA _ _ ?_
    rw [hU]; exact gotTwo_t
  obtain ⟨ST, mB, HB⟩ := hT rt got3 chk2 g3 ob tb _ _ _ pt.1 pt.2 (by omega) hrtB SH.gotB V3 (by omega) hSt et
  refine ⟨fun key v h => mB _ _ (mA _ _ (mon1 key v h)), fun C hNuC hC hchk => ?_⟩
  refine cutC_join (g := g) (g1 := g1) (g2 := g2) (gA := g3) (rh := rh) (rt := rt)
    (got1 := gotTwo useH useT org x rh rt got) hu hpfx ?_ ?_ ?_ hx hg h01 h12 h2A ST.le hrhB hrtB hrhU hrtU ?_ ?_
    hgot hgotU hNu hNuC hC horg hchk hS (fun key v h => gotTwo_cases h) mon1 SH.dst SH.tab SH.gotB HA HB
  · by_cases hc : chk.contains (org, x) = true
    · right; exact ⟨if_pos hc, by simpa using hc⟩
    · left; exact if_neg hc
  · rcases hRh with ⟨c, _⟩ | ⟨c, c1', _⟩
    · left; rw [c]; cases useH <;> rfl
    · cases useH with
      | false => left; rfl
      | true => right; rw [c]; exact ⟨rfl, c1'⟩
  · rcases hRt with ⟨c, _⟩ | ⟨c, c1', c2'⟩
    · left; rw [c]; cases useT <;> rfl
    · cases useT with
      | false => left; rfl
      | true => right; rw [c]; exact ⟨rfl, c1', by omega⟩
  · rcases hRh with ⟨c, _⟩ | ⟨_, c, _⟩
    · exact Or.inl c
    · exact Or.inr (by omega)
  · rcases hRt with ⟨c, _⟩ | ⟨_, c, _⟩
    · exact Or.inl c
    · exact Or.inr (by omega)

set_option maxHeartbeats 1600000 in
/-- **`softCutM` has the law.**  The table only grows, and from every set `C` of registers known to hold a cell
that the registers of the need are not in (seen through `u`), that is below `re-gen` and holds the registers of
the checked parts, the ops pass the checker and the set behind holds the registers of the parts checked behind. -/
theorem softCut_cel (u : Nat → Nat) (B : Nat) (hu : ∀ v, B ≤ v → u v = v) (sur : NeedOrd) (k : Sock) (org : Nat) :
    ∀ (ned : Need) (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Comp.Gen TM) (ops : List Pole)
      (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk),
    (flattenNeed ned).Nodup → (∀ r ∈ flattenNeed ned, r < B) → B ≤ g.re → src ∉ flattenNeed ned → 1 ≤ x →
    (∀ key v, got.lookup key = Option.some v → B ≤ v) →
    (∀ r ∈ flattenNeed ned, u r < B ∧ u r ≠ org) → org < g.re →
    (∀ key v, got.lookup key = Option.some v → v < g.re) →
    (ned ≠ Need.none → partReg got (org, x) = Option.some (u src)) →
    softCutM sur k org src ned x node pre got chk g = some ((ops, tops, got', chk'), g') →
    (∀ key v, got.lookup key = Option.some v → got'.lookup key = Option.some v) ∧
    ∀ C : Nat → Prop, (∀ r ∈ flattenNeed ned, ¬ C (u r)) → (∀ v, C v → v < g.re) → ChkC got chk C →
      CutC u org src x C got g ops got' chk' g'
  | Need.none, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', _, _, _, _, _, _, _, _, _, _, hk => by
    have hk' := Option.some.inj hk
    cases hk'
    exact ⟨fun _ _ h => h, fun C _ _ hc => cutC_nil hc⟩
  | Need.lax _ _ _ _, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', _, _, _, _, _, _, _, _, _, _,
      hk => by
    simp [softCutM, crashM] at hk
  | Need.this r, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', hN, hB, hg, hsrc, hx, hgot, hNu, horg,
      hgotU, hS, hk => by
    rw [softCutM] at hk
    split at hk
    · have hk' := Option.some.inj hk
      cases hk'
      exact ⟨fun _ _ h => h, fun C _ _ hc => cutC_nil hc⟩
    · have hne : src ≠ r := fun e => hsrc (by rw [e]; exact List.mem_singleton.2 rfl)
      rw [if_neg hne] at hk
      have hk' := Option.some.inj hk
      cases hk'
      exact ⟨fun _ _ h => h, fun C hr _ hc => cutC_mov (hr r (List.mem_singleton.2 rfl)) hc⟩
  | Need.pair h t, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', hN, hB, hg, hsrc, hx, hgot, hNu, horg,
      hgotU, hS, hk => by
    rw [softCutM_pair] at hk
    have hS' := hS (fun e => by cases e)
    have hN' : (([] : List Nat) ++ (flattenNeed h ++ flattenNeed t)).Nodup := hN
    have hB' : ∀ r' ∈ ([] : List Nat) ++ (flattenNeed h ++ flattenNeed t), r' < B := hB
    have hNu' : ∀ r' ∈ ([] : List Nat) ++ (flattenNeed h ++ flattenNeed t), u r' < B ∧ u r' ≠ org := hNu
    have hNht : (flattenNeed h ++ flattenNeed t).Nodup := (List.nodup_append.1 hN').2.1
    have go : cutGoH sur k org [] h t src x node pre got chk g = some ((ops, tops, got', chk'), g') →
        (∀ key v, got.lookup key = Option.some v → got'.lookup key = Option.some v) ∧
        ∀ C : Nat → Prop, (∀ r ∈ ([] : List Nat) ++ (flattenNeed h ++ flattenNeed t), ¬ C (u r)) → (∀ v, C v → v < g.re) →
          ChkC got chk C → CutC u org src x C got g ops got' chk' g' := by
      intro hk
      unfold cutGoH at hk
      cases hh : softHalves node pre with
      | none => rw [hh] at hk; simp [crashM] at hk
      | some p =>
        obtain ⟨ph, pt⟩ := p
        rw [hh] at hk
        exact cutGo_cel hu (pr := ([] : List Nat)) (Nh := flattenNeed h) (Nt := flattenNeed t)
          (Or.inl ⟨rfl, rfl⟩) hg hx hgot hNu' horg
          hgotU hS'
          (fun s gt c g0 oa ta gt' c' g1 n p hg0 hs hgt hgtU ho hp e => by
            have hNn : (flattenNeed h).Nodup := (List.nodup_append.1 hNht).1
            have hBn : ∀ r' ∈ flattenNeed h, r' < B := fun r' hr => hB' r' (List.mem_append_right _ (List.mem_append_left _ hr))
            have hsn : s ∉ flattenNeed h := fun hm => by have := hBn s hm; omega
            have R := softCut_static B sur k org h s (2 * x) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt e
            have R2 := softCut_cel u B hu sur k org h s (2 * x) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt (fun r' hr => hNu' r' (List.mem_append_right _ (List.mem_append_left _ hr))) ho hgtU
              (fun hn => hp (decide_eq_true hn)) e
            exact ⟨R.1, R2.1, R2.2⟩)
          (fun s gt c g0 oa ta gt' c' g1 n p hg0 hs hgt hgtU ho hp e => by
            have hNn : (flattenNeed t).Nodup := (List.nodup_append.1 hNht).2.1
            have hBn : ∀ r' ∈ flattenNeed t, r' < B := fun r' hr => hB' r' (List.mem_append_right _ (List.mem_append_right _ hr))
            have hsn : s ∉ flattenNeed t := fun hm => by have := hBn s hm; omega
            have R := softCut_static B sur k org t s (2 * x + 1) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt e
            have R2 := softCut_cel u B hu sur k org t s (2 * x + 1) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt (fun r' hr => hNu' r' (List.mem_append_right _ (List.mem_append_right _ hr))) ho hgtU
              (fun hn => hp (decide_eq_true hn)) e
            exact ⟨R.1, R2.1, R2.2⟩)
          hk
    split at hk
    · split at hk
      · simp [crashM] at hk
      · have hk' := Option.some.inj hk
        cases hk'
        exact ⟨fun _ _ h => h, fun C _ _ hc => cutC_nil hc⟩
      · exact go hk
    · exact go hk
  | Need.both r h t, src, x, node, pre, got, chk, g, g', ops, tops, got', chk', hN, hB, hg, hsrc, hx, hgot, hNu, horg,
      hgotU, hS, hk => by
    rw [softCutM_both] at hk
    have hne : src ≠ r := fun e => hsrc (by rw [e]; exact List.mem_cons_self)
    simp only [if_neg hne] at hk
    have hS' := hS (fun e => by cases e)
    have hN' : ([r] ++ (flattenNeed h ++ flattenNeed t)).Nodup := hN
    have hB' : ∀ r' ∈ [r] ++ (flattenNeed h ++ flattenNeed t), r' < B := hB
    have hNu' : ∀ r' ∈ [r] ++ (flattenNeed h ++ flattenNeed t), u r' < B ∧ u r' ≠ org := hNu
    have hNht : (flattenNeed h ++ flattenNeed t).Nodup := (List.nodup_append.1 hN').2.1
    have go : cutGoH sur k org [Pole.mov src r] h t src x node pre got chk g = some ((ops, tops, got', chk'), g') →
        (∀ key v, got.lookup key = Option.some v → got'.lookup key = Option.some v) ∧
        ∀ C : Nat → Prop, (∀ r' ∈ [r] ++ (flattenNeed h ++ flattenNeed t), ¬ C (u r')) → (∀ v, C v → v < g.re) →
          ChkC got chk C → CutC u org src x C got g ops got' chk' g' := by
      intro hk
      unfold cutGoH at hk
      cases hh : softHalves node pre with
      | none => rw [hh] at hk; simp [crashM] at hk
      | some p =>
        obtain ⟨ph, pt⟩ := p
        rw [hh] at hk
        exact cutGo_cel hu (pr := [r]) (Nh := flattenNeed h) (Nt := flattenNeed t)
          (Or.inr ⟨r, rfl, rfl⟩) hg hx hgot hNu' horg
          hgotU hS'
          (fun s gt c g0 oa ta gt' c' g1 n p hg0 hs hgt hgtU ho hp e => by
            have hNn : (flattenNeed h).Nodup := (List.nodup_append.1 hNht).1
            have hBn : ∀ r' ∈ flattenNeed h, r' < B := fun r' hr => hB' r' (List.mem_append_right _ (List.mem_append_left _ hr))
            have hsn : s ∉ flattenNeed h := fun hm => by have := hBn s hm; omega
            have R := softCut_static B sur k org h s (2 * x) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt e
            have R2 := softCut_cel u B hu sur k org h s (2 * x) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt (fun r' hr => hNu' r' (List.mem_append_right _ (List.mem_append_left _ hr))) ho hgtU
              (fun hn => hp (decide_eq_true hn)) e
            exact ⟨R.1, R2.1, R2.2⟩)
          (fun s gt c g0 oa ta gt' c' g1 n p hg0 hs hgt hgtU ho hp e => by
            have hNn : (flattenNeed t).Nodup := (List.nodup_append.1 hNht).2.1
            have hBn : ∀ r' ∈ flattenNeed t, r' < B := fun r' hr => hB' r' (List.mem_append_right _ (List.mem_append_right _ hr))
            have hsn : s ∉ flattenNeed t := fun hm => by have := hBn s hm; omega
            have R := softCut_static B sur k org t s (2 * x + 1) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt e
            have R2 := softCut_cel u B hu sur k org t s (2 * x + 1) n p gt c g0 g1 oa ta gt' c' hNn hBn hg0 hsn
              (by omega) hgt (fun r' hr => hNu' r' (List.mem_append_right _ (List.mem_append_right _ hr))) ho hgtU
              (fun hn => hp (decide_eq_true hn)) e
            exact ⟨R.1, R2.1, R2.2⟩)
          hk
    split at hk
    · split at hk
      · simp [crashM] at hk
      · have hk' := Option.some.inj hk
        cases hk'
        exact ⟨fun _ _ h => h, fun C _ _ hc => cutC_nil hc⟩
      · exact go hk
    · exact go hk

/-! ## The loop over the requests -/

theorem condOrg_unproxy (cond : TM (Nat × List Nat)) (x : Nat) : condOrg cond x = unproxy cond x := by
  unfold condOrg unproxy; cases HoonMap.get cond x <;> rfl

set_option maxHeartbeats 1600000 in
/-- **The loop of `+soft-emit` over the requests has the law**: seen through `unproxy` of `cond.gen`, the ops of
the cuts pass the checker, from the set `C0` in front of the ops so far.  The registers of the needs are distinct
per need, below `B`, sent below `B` and to no source of a request, and not in the set so far; the sources are sent
below `B`; the registers of the table are from `B` up and below `re-gen`, as is the set so far. -/
theorem softCuts_cel {cond0 : TM (Nat × List Nat)} {B : Nat} (hu : ∀ v, B ≤ v → unproxy cond0 v = v)
    (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) (C0 : Nat → Prop) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g : Comp.Gen TM)
      (r : (List Pole × List (Nat × Nat × Need)) × Comp.Gen TM),
    g.cond = cond0 → B ≤ g.re →
    (∀ q ∈ reqs, (flattenNeed q.2.1).Nodup ∧ q.1 ∉ flattenNeed q.2.1 ∧ unproxy cond0 q.1 < B ∧
      ∀ x ∈ flattenNeed q.2.1, x < B ∧ unproxy cond0 x < B ∧
        ¬ celAfter C0 (acc.1.map (renPole (unproxy cond0))) (unproxy cond0 x)) →
    (∀ q ∈ reqs, ∀ q' ∈ reqs, ∀ x ∈ flattenNeed q.2.1, unproxy cond0 x ≠ unproxy cond0 q'.1) →
    (∀ key v, got.lookup key = Option.some v → B ≤ v ∧ v < g.re) →
    (∀ v, celAfter C0 (acc.1.map (renPole (unproxy cond0))) v → v < g.re) →
    ChkC got chk (celAfter C0 (acc.1.map (renPole (unproxy cond0)))) →
    SplitsIn C0 (acc.1.map (renPole (unproxy cond0))) →
    softCutsM axs sur k reqs got chk acc g = some r →
    SplitsIn C0 (r.1.1.map (renPole (unproxy cond0))) := by
  intro reqs
  induction reqs with
  | nil =>
    intro got chk acc g r _ _ _ _ _ _ _ hs h
    have h' : some (acc, g) = some r := h
    cases h'
    exact hs
  | cons q rest ih =>
    obtain ⟨src, ned, node, pre⟩ := q
    intro got chk acc g r hc hg hQ hX hgot hC hchk hs h
    obtain ⟨o, t, got1, chk1, g1, e1, h⟩ := softCutsM_cons h
    rw [condOrg_unproxy, hc] at e1
    have m0 : (src, ned, node, pre) ∈ (src, ned, node, pre) :: rest := List.mem_cons_self
    obtain ⟨hN, hsrc, hsB, hreg⟩ := hQ _ m0
    have S := (softCut_static B sur k _ ned src 1 node pre got chk g g1 o t got1 chk1 hN
      (fun x hx => (hreg x hx).1) hg hsrc (Nat.le_refl 1) (fun key v hv => (hgot key v hv).1) e1).1
    obtain ⟨mon, L⟩ := softCut_cel (unproxy cond0) B hu sur k _ ned src 1 node pre got chk g g1 o t got1 chk1 hN
      (fun x hx => (hreg x hx).1) hg hsrc (Nat.le_refl 1) (fun key v hv => (hgot key v hv).1)
      (fun x hx => ⟨(hreg x hx).2.1, hX _ m0 _ m0 x hx⟩) (by omega) (fun key v hv => (hgot key v hv).2)
      (fun _ => partReg_one _ _) e1
    have Lc := L _ (fun x hx => (hreg x hx).2.2) hC hchk
    have hle := S.le
    have eC : celAfter C0 ((acc.1 ++ o).map (renPole (unproxy cond0))) =
        celAfter (celAfter C0 (acc.1.map (renPole (unproxy cond0)))) (o.map (renPole (unproxy cond0))) := by
      rw [List.map_append, celAfter_append]
    have gro : ∀ v, celAfter C0 ((acc.1 ++ o).map (renPole (unproxy cond0))) v →
        celAfter C0 (acc.1.map (renPole (unproxy cond0))) v ∨ v = unproxy cond0 src ∨
          (B ≤ v ∧ v < g1.re) := by
      intro v hv
      rw [eC] at hv
      rcases Lc.gro v hv with c1 | c1 | ⟨y, _, c1⟩ | c1
      · exact Or.inl c1
      · exact Or.inr (Or.inl c1)
      · have := hgot _ _ c1; exact Or.inr (Or.inr ⟨this.1, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, c1.2⟩)
    have c1' : g1.cond = cond0 := by rw [S.gen]; exact hc
    have hQ' : ∀ q ∈ rest, (flattenNeed q.2.1).Nodup ∧ q.1 ∉ flattenNeed q.2.1 ∧ unproxy cond0 q.1 < B ∧
        ∀ x ∈ flattenNeed q.2.1, x < B ∧ unproxy cond0 x < B ∧
          ¬ celAfter C0 ((acc.1 ++ o).map (renPole (unproxy cond0))) (unproxy cond0 x) := by
      intro q' hq'
      obtain ⟨a, b, c, d⟩ := hQ q' (List.mem_cons_of_mem _ hq')
      refine ⟨a, b, c, fun x hx => ⟨(d x hx).1, (d x hx).2.1, fun hv => ?_⟩⟩
      rcases gro _ hv with c1 | c1 | c1
      · exact (d x hx).2.2 c1
      · exact hX q' (List.mem_cons_of_mem _ hq') _ m0 x hx c1
      · have := (d x hx).2.1; omega
    have hgot' : ∀ key v, got1.lookup key = Option.some v → B ≤ v ∧ v < g1.re := by
      intro key v hv
      refine ⟨S.gotB key v hv, ?_⟩
      rcases S.tab key v hv with c | c
      · have := (hgot key v c).2; omega
      · rcases S.dst v c with d | d
        · have := (hreg v d).1; have := S.gotB key v hv; omega
        · exact d.2
    have hC' : ∀ v, celAfter C0 ((acc.1 ++ o).map (renPole (unproxy cond0))) v → v < g1.re := by
      intro v hv
      have hsB' : unproxy cond0 src < B := hsB
      rcases gro v hv with c1 | c1 | c1
      · have := hC v c1; omega
      · omega
      · exact c1.2
    have hchk' : ChkC got1 chk1 (celAfter C0 ((acc.1 ++ o).map (renPole (unproxy cond0)))) := by
      rw [eC]; exact Lc.chk
    have hs' : SplitsIn C0 ((acc.1 ++ o).map (renPole (unproxy cond0))) := by
      rw [List.map_append, splitsIn_append]; exact ⟨hs, Lc.spl⟩
    exact ih got1 chk1 (acc.1 ++ o, acc.2 ++ t) g1 r c1' (by omega) hQ'
      (fun q hq q' hq' => hX q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq')) hgot' hC' hchk' hs' h

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.softCut_cel
#print axioms Formalization.SkaModel.Opt.cutC_join
#print axioms Formalization.SkaModel.Opt.cutGo_cel
#print axioms Formalization.SkaModel.Opt.softCut_cel
#check @Formalization.SkaModel.Opt.softCuts_cel
#print axioms Formalization.SkaModel.Opt.softCuts_cel
