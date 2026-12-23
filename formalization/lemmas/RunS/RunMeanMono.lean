import lemmas.RunS.RunHintDyn
import lemmas.RunS.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%mean p b q body k]` at `mono` `&` without a constant

Track RN1, round of 2026-12-16 (Fable).  Sub-form 1 of SPEC-CASES 6.9, Hoon line 4310: when the callee of the
trap is being compiled at `mono` `&` and `+mean-konst` gives no constant, `+run` compiles the nomm as the
dynamic hint `[%11 [%mean p] q]`: the trap formula `p` is run into a register, `%hdp %mean` pushes its
product, `%hde %mean` pops it.  The plain interpreter of the model does the same at `Nomm.mean`: it runs `p`
and pushes `[%mean product]`.  So the nomm has the law of `Nomm.n11d Tag.mean p q body` (`law_hintDyn_H`), by
`LawA.sameAs`.

The two other sub-forms (a constant; the deferred trap at `mono` `|`, a soft call of kind `%mean`) are not
proved.

Contents: `annot_mean`, `Fits.meanDyn`, `runH_meanMono`, `law_meanMono_H`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- The annotation of a `%mean` nomm is an annotation of the dynamic hint with the tag `%mean` over the same
two nomms and the same body. -/
theorem annot_mean {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} (h : Annot libT code P f nm) :
    nm = Nomm.mean p b q body k → ∃ g, Annot libT code P g (Nomm.n11d Tag.mean p q body) := by
  induction h with
  | mean hp hq _ => intro e; cases e; exact ⟨_, Annot.n11d hp hq⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of a `%mean` nomm gives `Fits` of the dynamic hint with the tag `%mean`, on the same subject. -/
theorem Fits.meanDyn {code : Bell → Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}
    {subj : Noun} (h : Fits (gul := gul) code (Nomm.mean p b q body k) subj) :
    Fits (gul := gul) code (Nomm.n11d Tag.mean p q body) subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨g, hA'⟩ := annot_mean hA rfl
  have hF' : FolAt (gul := gul) code (Nomm.n11d Tag.mean p q body) subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, g, hA', hP⟩, hF'⟩

/-- The four facts that `Annot.mean` carries: the bell has code, every product of the trap formula fits the
sock of the bell and is a cell with the formula of the bell at its head, and the formula of the bell is a cell. -/
theorem annot_meanTrap {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} (h : Annot libT code P f nm) :
    nm = Nomm.mean p b q body k → ∃ hh, Annot libT code P hh p ∧ (∃ nb, code b = some nb) ∧
      (∀ x gul y, P x → Mink libT gul [] x hh (Tone.zero y) → SkaModel.Fits b.less y) ∧
      (∀ x gul y, P x → Mink libT gul [] x hh (Tone.zero y) → ∃ t, y = C b.fol t) ∧ (∃ a c, b.fol = C a c) := by
  induction h with
  | mean hp hq hnb hfit hhead hcell => intro e; cases e; exact ⟨_, hp, hnb, hfit, hhead, hcell⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- **The trap of a `%mean` nomm, under `nommF`**: the bell has code, and every product of the trap formula on a
subject that fits fits the sock of the bell and has the formula of the bell at its head.  What the node facts of
the class (`MeanFrames`) take. -/
theorem Fits.meanTrap {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {subj : Noun} (h : Fits (gul := gul) code (Nomm.mean p b q body k) subj) :
    (∃ nb, code b = some nb) ∧ (∃ a c, b.fol = C a c) ∧
      ∀ m t c, nommF libT gul code m t subj p = some (Tone.zero c) →
        SkaModel.Fits b.less c ∧ ∃ t', c = C b.fol t' := by
  obtain ⟨⟨P, f, hA, hP⟩, _⟩ := h
  obtain ⟨hh, hAp, hnb, hfit, hhead, hcell⟩ := annot_meanTrap hA rfl
  refine ⟨hnb, hcell, fun m t c hv => ?_⟩
  obtain ⟨x, g, hx, hm⟩ := img_nomm hc hAp hP hv
  exact ⟨hfit x g c hx hm, hhead x g c hx hm⟩

/-- The same at a product of the reference over answers. -/
theorem Fits.meanTrapA {σ : Type} {O : Oracle σ} {env : CallEnv} {n0 k0 : Nat} {code : Bell → Option Nomm}
    (hc : CodeOK libT code) (hO : OracleAtA O ans gul code env n0 k0) {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {subj : Noun} (h : Fits (gul := gul) code (Nomm.mean p b q body k) subj) {m : Nat} {t : Trace}
    {c : Noun} (hv : nommA libT gul ans m t subj p = some (Tone.zero c)) :
    (∃ nb, code b = some nb) ∧ SkaModel.Fits b.less c ∧ (∃ t', c = C b.fol t') ∧ (∃ a c, b.fol = C a c) := by
  obtain ⟨m', hm'⟩ := nommA_prod hO hv
  obtain ⟨hnb, hcell, hrest⟩ := h.meanTrap hc
  exact ⟨hnb, (hrest m' t c hm').1, (hrest m' t c hm').2, hcell⟩

/-- The model of `$` at `[%mean p b q body k]`, `mono` `&`, no constant: the run of the dynamic hint. -/
theorem runH_meanMono (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm) (b : Bell)
    (q : Nomm) (body : Noun) (k : Option Noun) (hk : meanKonst env b = none) :
    runH env snd sup (Nomm.mean p b q body k) = runH env snd sup (Nomm.n11d Tag.mean p q body) := by
  rw [runH_hintDyn env snd sup Tag.mean p q body rfl]
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, hk]
  rfl

/-- **The law of `[%mean p b q body k]` at `mono` `&` when `+mean-konst` gives no constant** (sub-form 1 of
SPEC-CASES 6.9), from a state with no soft call open, in every class of needs given entry by entry: from the
laws of `p` and `q` and (SOUND) of `EnvOK`. -/
theorem law_meanMono_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hk : meanKonst env b = none)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.mean p b q body k)) env code sup
      (Nomm.mean p b q body k) := by
  rw [runH_meanMono env snd sup p b q body k hk]
  refine LawA.sameAs (gul := gul) (fun subj h => h.meanDyn) (fun h => by simp [hinted] at h)
    (fun O n _ hO t s _ => ⟨n, Nat.le_refl n, ?_⟩)
    (law_hintDyn_H env snd code hen sup Tag.mean p q body hE rfl hp hq)
  cases n with
  | zero => rfl
  | succ n =>
    show RunSpec.blur (tbind (nommA libT gul ans n t s p) fun c =>
        tbind (nommA libT gul ans n ((Tag.mean, c) :: t) s q) fun x => some (Tone.zero x)) =
      RunSpec.blur (tbind (nommA libT gul ans n t s p) fun trap =>
        tbind (nommA libT gul ans n (ans.frm b k trap :: t) s q) fun x => some (Tone.zero x))
    exact blur_tbind rfl fun c => blur_tbind
      (nommA_blur_top hO n t s q _ _ (hO.frm b k c).symm) fun _ => rfl

end Formalization.SkaModel.RunSpec
