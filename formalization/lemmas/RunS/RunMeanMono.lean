import lemmas.RunS.RunHintDyn
import lemmas.RunS.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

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
  | memo _ _ ih => exact ih
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of a `%mean` nomm gives `Fits` of the dynamic hint with the tag `%mean`, on the same subject. -/
theorem Fits.meanDyn {code : Bell → Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}
    {subj : Noun} (h : Fits (gul := gul) code (Nomm.mean p b q body k) subj) :
    Fits (gul := gul) code (Nomm.n11d Tag.mean p q body) subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨g, hA'⟩ := annot_mean hA rfl
  have hF' : FolAt (gul := gul) code (Nomm.n11d Tag.mean p q body) subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, g, hA', hP⟩, hF'⟩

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
