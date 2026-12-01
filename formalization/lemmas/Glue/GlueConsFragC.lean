import lemmas.Glue.RefSideH
import lemmas.Ska.CompGenAnnot0

/-!
# Glue: the unary contract of track C's one induction, in the glue's form

README Gaps 12.39, item 12.  `ContractConsFrag`: the unary contract under
`%done` (`finishLUC`) of every nomm of `ConsFrag` (`[0 a]` with `a ≥ 1`,
`[1 k]`, the cons, `[7 p q]`) at ITS OWN formula, on every subject: the form
`finishLUC_contractGD` gives (track C, `CompGenClassM.lean`).  Here it is
turned into the glue's raw whole-subject contract `RawMonoD`:

* `rawMonoD_consFragB`: `RawMonoD` on the class `ConsFragB` (the bell's
  formula is the nomm's own formula), from `ContractConsFrag`.  The raw
  contract asks the contract at `bl.fol` with `Annot … bl.fol nm`; on
  `ConsFragB` the two formulas are the same.
* `rawMonoD_consFragM`: `RawMonoD` on `liftMC (ConsFragM S)` (any formula the
  nomm annotates) holds ALREADY, with no premise, from `rawMonoM_fragX`:
  `ConsFrag ⊆ FragX` (`consFrag_fragX`, by `FragX.frag`: `Frag` holds of
  every nomm of `ConsFrag` at every goal), with no `%6`.

* `rawMonoD_ofOwn`: the step shared by both, for any class read at the
  bell's formula (`F bl.fol nm`) on `noDirect` nomms.
* `Frag0B`, `rawMonoD_frag0B`, `rawMonoH_frag0B`: the class of the `pure` nomms of `shapeOK` (C14), once `Frag0` at the
  bell's formula (a `%6` on its `%done` spine included), with no
  premise, from `contract_frag0_of6` (`CompGenFour0.lean`).  Unlike `ConsFrag` it is not
  inside `FragX` (`[7 p q]` with a `%6` in `q`, and no bound on the `%6`
  count), so it widens the class `FM15` of `gap17_plainH` (`Assemble15.lean`).

So on `ConsFrag` the new contract replaces no glue class: its fragment lies in
`FragX`, on which `classLeaves_fragX` proves every field.  Why
`ContractConsFrag` does not give `liftMC (ConsFragM S)` by itself:
`ContractFwd` is indexed by `+mink`'s fuel with `OracleFwd` at the SAME fuel,
and the nomm's own formula may need more fuel than the bell's formula it
annotates (`Annot.n8g` with `[0 1]` folded to a literal `v`: `[8 b c]`
annotates `[7 [p [1 v]] q]`, whose formula `[7 [fb [1 v]] fc]` runs `fb` one
level deeper), so the forward half does not move from one formula to the
other.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

variable {S : Type} [Comp.HoonSet S] {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]

/-- **The unary contract on `ConsFrag`, at the nomm's own formula** (the
form of `finishLUC_contractGD` with `P` true). -/
def ContractConsFrag (S : Type) [Comp.HoonSet S] (Map : Type → Type) [HoonMap Map] [Comp.HoonMapKeys Map]
    (lib : Lib) : Prop :=
  ∀ (env : Comp.CallEnv) (N : Needs) {f : Noun} {nm : Nomm}, Comp.ConsFrag f nm → ∀ {c : Straight Map},
    Comp.finishLUC (S := S) (Map := Map) env nm = some c →
    c.need = NeedOrd.this ∧ ∀ s, ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c

/-- **The nomms of `ConsFrag`**, read as a class of nomms (any formula). -/
def ConsFragM (S : Type) [Comp.HoonSet S] (nm : Nomm) : Prop := ∃ f, Comp.ConsFrag f nm

/-- **The nomms of `ConsFrag` at the bell's formula**: a class that sees the
bell. -/
def ConsFragB : MonoClass := fun _ _ bl nm => Comp.ConsFrag bl.fol nm

theorem cn2_frag {f : Noun} {nm : Nomm} (h : Comp.ConsFrag f nm) : ∀ goal : Comp.CGoal S, Comp.Frag nm goal := by
  induction h with
  | n0 _ => intro goal; simp only [Comp.Frag]
  | n1 _ => intro goal; simp only [Comp.Frag]
  | cons _ _ ihp ihq => intro goal; exact ⟨fun _ _ => ihp _, fun _ _ => ihq _⟩
  | n7 _ _ ihp ihq => intro goal; exact ⟨ihq goal, fun _ _ => ihp _⟩

theorem cn2_sixCount {f : Noun} {nm : Nomm} (h : Comp.ConsFrag f nm) : Comp.sixCount nm = 0 := by
  induction h with
  | n0 _ => rfl
  | n1 _ => rfl
  | cons _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]
  | n7 _ _ ihp ihq => simp only [Comp.sixCount, ihp, ihq]

/-- **`ConsFrag` lies in `FragX`** (`FragX.frag`). -/
theorem consFrag_fragX {f : Noun} {nm : Nomm} (h : Comp.ConsFrag f nm) : Comp.FragX (S := S) nm :=
  Comp.FragX.frag (cn2_frag h)

theorem consFragM_fragXM {nm : Nomm} (h : ConsFragM S nm) : FragXM S nm :=
  let ⟨_, hf⟩ := h
  ⟨consFrag_fragX hf, by rw [cn2_sixCount hf]; omega⟩

/-- `ConsFragB` is inside the glue's `FragX` class. -/
theorem consFragB_sub {env : Comp.CallEnv} {N : Needs} {bl : Bell} {nm : Nomm} (h : ConsFragB env N bl nm) :
    liftMC (FragXM S) env N bl nm :=
  consFragM_fragXM ⟨bl.fol, h⟩

/-- **The raw contract on a class read at the bell's formula**, from the unary
contract under `%done` at the nomm's own formula, on `noDirect` nomms
(`finishLUCM_eq`). -/
theorem rawMonoD_ofOwn (lib : Lib) (F : Noun → Nomm → Prop) (hd : ∀ {f nm}, F f nm → nm.noDirect = true)
    (H : ∀ (env : Comp.CallEnv) (N : Needs) {f : Noun} {nm : Nomm}, F f nm → ∀ {c : Straight Map},
      Comp.finishLUC (S := S) (Map := Map) env nm = some c → ∀ s, ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c) :
    RawMonoD S Map lib (fun _ _ bl nm => F bl.fol nm) := by
  intro code bl nm env s N hok hA hf hc hs
  rw [Comp.finishLUCM_eq env (hd hf)] at hs
  have H2 := H env N hf hs
  intro x hx args hargs
  simp only [if_true, Option.some.injEq] at hargs
  subst hargs
  exact H2 x

/-- **The raw contract on `ConsFragB` from track C's unary contract.** -/
theorem rawMonoD_consFragB (lib : Lib) (H : ContractConsFrag S Map lib) : RawMonoD S Map lib ConsFragB :=
  rawMonoD_ofOwn lib Comp.ConsFrag (fun hf => Comp.noDirect_of_fragX (consFrag_fragX (S := S) hf))
    (fun env N _ _ hf _ hs => (H env N hf hs).2)

/-- **The raw contract on `ConsFragM`, any annotated formula, with no
premise**: `ConsFrag ⊆ FragX` and `rawMonoM_fragX`. -/
theorem rawMonoD_consFragM [Opt.MapKeys Map] (lib : Lib) : RawMonoD S Map lib (liftMC (ConsFragM S)) :=
  rawMonoD_of_M fun code bl nm env s N hok hA hf hc hs =>
    rawMonoM_fragX lib code bl nm env s N hok hA (consFragM_fragXM hf) hc hs

/-- **`ContractConsFrag` holds**: track C's `contract_consFrag`
(`CompGenClassM.lean`). -/
theorem contractConsFrag_holds (lib : Lib) : ContractConsFrag S Map lib :=
  fun env N _ _ hf _ h => Comp.contract_consFrag lib env N hf h

/-- **`RawMonoD` of `ConsFragB` through the new relation**, no premise. -/
theorem rawMonoD_consFragB_new (lib : Lib) : RawMonoD S Map lib ConsFragB :=
  rawMonoD_consFragB lib (contractConsFrag_holds lib)

/-! ## `Frag0` at the bell's formula -/

/-- A pure nomm has no hint. -/
theorem noHint_of_pure : ∀ {nm : Nomm}, nm.pure = true → nm.noHint = true
  | Nomm.cons p q, h | Nomm.n5 p q, h | Nomm.n7 p q, h | Nomm.n10 _ p q, h => by
    simp only [Nomm.pure, Bool.and_eq_true] at h
    simp only [Nomm.noHint, noHint_of_pure h.1, noHint_of_pure h.2, Bool.and_self]
  | Nomm.n3 p, h | Nomm.n4 p, h => by
    simp only [Nomm.pure] at h
    simp only [Nomm.noHint, noHint_of_pure h]
  | Nomm.n6 p q r, h => by
    simp only [Nomm.pure, Bool.and_eq_true] at h
    simp only [Nomm.noHint, noHint_of_pure h.1.1, noHint_of_pure h.1.2, noHint_of_pure h.2, Bool.and_self]
  | Nomm.n0 _, _ | Nomm.n1 _, _ => rfl
  | Nomm.n2 _ _ _, h | Nomm.n11s _ _ _, h | Nomm.n11d _ _ _ _, h | Nomm.n12 _ _, h | Nomm.mean _ _ _ _ _, h => by
    simp only [Nomm.pure] at h; cases h

/-- **The class of every hint-free, call-free nomm of the shape `shapeOK`**
(since C14 a property of the NOMM alone: `Comp.frag0_of_annot` puts it in
`Comp.Frag0` with the bell's formula, on the subjects that fit the bell,
from the annotation that `RawMonoD` hands; before it was `Comp.Frag0` at the
bell's formula, structurally).  `shapeOK` (`CompGenAnnot0.lean`): a `[7 p
q]` has `p` built of `[0 a]`, `[1 k]`, cons and `%7`, or `q` without `%6`
(the one clause since C15: a `%10` may hold a `%6`). -/
def Frag0B : MonoClass := fun _ _ _ nm => nm.pure = true ∧ Comp.shapeOK nm = true

/-- **The raw contract on `Frag0B`, no premise** (`frag0_of_annot`,
`contract_frag0_of6`). -/
theorem rawMonoD_frag0B (lib : Lib) : RawMonoD S Map lib Frag0B := by
  intro code bl nm env s N hok hA hf hc hs
  rw [Comp.finishLUCM_eq env (Nomm.noDirect_of_noCall nm (Nomm.noCall_of_pure nm hf.1))] at hs
  have H := (Comp.contract_frag0_of6 lib env N (Comp.frag0_of_annot hok hA hf.1 hf.2) hs).2
  intro x hx args hargs
  simp only [if_true, Option.some.injEq] at hargs
  subst hargs
  exact H x hx

/-- **The raw contract on `Frag0B` at `finishLUCH`** (its nomms are hint-free). -/
theorem rawMonoH_frag0B (lib : Lib) (snd : SndT) : RawMonoH S Map lib snd Frag0B :=
  fun code bl nm env s N hok hA hf hc hs =>
    rawMonoH_of_D snd (rawMonoD_frag0B lib) code bl nm env s N hok hA ⟨hf, noHint_of_pure hf.1⟩ hc hs

/-- **The three model facts of `HintLeaves` are closed under union.** -/
theorem HintLeaves.or {lib : Lib} {HC HD : SndT → Lib → MonoClass} (h : HintLeaves S lib HC)
    (g : HintLeaves S lib HD) : HintLeaves S lib (fun snd lib => orM (HC snd lib) (HD snd lib)) where
  optIn := fun snd env N bl nm s hf hs =>
    hf.elim (fun hf => h.optIn snd env N bl nm s hf hs) (fun hf => g.optIn snd env N bl nm s hf hs)
  entry := fun snd env N bl nm s hf hs =>
    hf.elim (fun hf => h.entry snd env N bl nm s hf hs) (fun hf => g.entry snd env N bl nm s hf hs)
  total := fun snd env N bl nm c hf hs =>
    hf.elim (fun hf => h.total snd env N bl nm c hf hs) (fun hf => g.total snd env N bl nm c hf hs)

end Glue
end SkaModel
end Formalization
