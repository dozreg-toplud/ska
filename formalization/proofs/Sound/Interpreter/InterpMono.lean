import proofs.Sound.Interpreter.Interp

/-!
# The interpreter with more levels of calls answers what it answered

`interp lib poke k` (`proofs/Sound/Interpreter/Interp.lean`) is the interpreter's own oracle with `k` levels of calls.  What it
answers with `k` levels it answers with more (`interp_mono`), because a function runs alike under an oracle that
answers more (`execBlob_sub`, by fixpoint induction on `execBlob`), and `+mink` with more fuel returns what it
returned (`minkF_le`).  With it the rendering of a trace with fuel `k` is the rendering with more
(`evalRend_mono`, `evalMookLoop_mono`).

Used by `proofs/Sound/Interpreter/Statements.lean`: the fuel that `+mack` needs on a trap that the code REBUILT
(`FrameRel.mear`) is not bounded by the fuel `+mack` needs on the trap of `+mink`, and `RunI` runs the code, the
oracle of `+eval-mook` and the renderer on one fuel; so the run is raised to the fuel of the renderer.
-/

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- `O'` answers every call that `O` answers, with the same answer, and reads the same shapes. -/
structure OracleSub (O O' : Oracle σ) : Prop where
  call : ∀ st a m vals t gul r, O.call st a m vals t gul = some r → O'.call st a m vals t gul = some r
  nok : ∀ st u f gul r, O.nok st u f gul = some r → O'.nok st u f gul = some r
  rets : O.rets = O'.rets

theorem OracleSub.refl (O : Oracle σ) : OracleSub O O := ⟨fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, rfl⟩

theorem OracleSub.trans {O O' O'' : Oracle σ} (h : OracleSub O O') (h' : OracleSub O' O'') : OracleSub O O'' :=
  ⟨fun st a m vals t gul r e => h'.call st a m vals t gul r (h.call st a m vals t gul r e),
   fun st u f gul r e => h'.nok st u f gul r (h.nok st u f gul r e), h.rets.trans h'.rets⟩

private theorem bind_le {α β : Type} {o o' : Option α} {k : α → Option β} {x : β}
    (ho : ∀ r, o = some r → o' = some r) (h : o.bind k = some x) : o'.bind k = some x := by
  cases o with
  | none => cases h
  | some r => rw [ho r rfl]; exact h

private theorem bind_k {α β : Type} {o : Option α} {k k' : α → Option β} {x : β}
    (hk : ∀ r, k r = some x → k' r = some x) (h : o.bind k = some x) : o.bind k' = some x := by
  cases o with
  | none => cases h
  | some r => exact hk r h

variable {O O' : Oracle σ}

/-- One op under an oracle that answers more. -/
theorem execPole_sub (hle : OracleSub O O') (lib : Lib) (scry : Noun) (st : σ) (p : Pole)
    (regs : Map (Option Noun)) (tr : Trace) (x : Tone × Map (Option Noun) × Trace × σ)
    (h : execPole lib O scry st p regs tr = some x) : execPole lib O' scry st p regs tr = some x := by
  cases p with
  | nok u f d =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vu => bind_k (fun vf => bind_le (hle.nok st vu vf scry))) h
  | cal a v d =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a false vs tr scry)) h
  | caf a v d n =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a false vs tr scry)) h
  | cam a v d k =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a false vs tr scry)) h
  | csl a s d =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a true [vs] tr scry)) h
  | csf a s d n =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a true [vs] tr scry)) h
  | csm a s d k =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a true [vs] tr scry)) h
  | _ => exact h

variable {lib : Lib} {s : Straight Map} {scry : Noun}

private theorem hop_sub
    (f : σ → Map (Option Noun) → Trace → Blob → List (Option Nat) → Option (Tone × σ))
    (hf : ∀ st regs t b params r, f st regs t b params = some r →
      execBlob lib O' s scry st regs t b params = some r)
    (st : σ) (regs : Map (Option Noun)) (t : Trace) (j : Jmp) (r : Tone × σ)
    (h : (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args) = some r) :
    (HoonMap.get s.blocks j.there >>= fun b' => execBlob lib O' s scry st regs t b' j.args) = some r := by
  cases e : HoonMap.get s.blocks j.there with
  | none => rw [e] at h; cases h
  | some b' =>
    rw [e] at h
    exact hf st regs t b' j.args r h

/-- **What a block returns under `O` it returns under an oracle that answers more.** -/
theorem execBlob_sub (hle : OracleSub O O') :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (r : Tone × σ),
      execBlob lib O s scry st regs t b params = some r →
      execBlob lib O' s scry st regs t b params = some r := by
  refine execBlob.fixpoint_induct lib O s scry
    (fun f => ∀ st regs t b params r, f st regs t b params = some r →
      execBlob lib O' s scry st regs t b params = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi _ fun r =>
        Option.admissible_eq_some _ r
  · intro f hf st regs t b params r hr
    obtain ⟨par, body, fin⟩ := b
    rw [execBlob]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] r hr
    · simp only [hp, ite_false] at hr ⊢
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e : execPole lib O scry st p regs t with
        | none => rw [e] at hr; cases hr
        | some x =>
          rw [e] at hr
          rw [execPole_sub hle lib scry st p regs t x e]
          obtain ⟨ton, regs', t', st'⟩ := x
          cases ton with
          | zero _ =>
            have hr' : (takeParts (O.rets st') p regs' rest).bind
                (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ []) = some r := hr
            show (takeParts (O'.rets st') p regs' rest).bind
                (fun y => execBlob lib O' s scry st' y.1 t' ⟨par, y.2, fin⟩ []) = some r
            rw [← hle.rets]
            exact bind_k (fun y hy => hf st' y.1 t' ⟨par, y.2, fin⟩ [] r hy) hr'
          | one _ => exact hr
          | two _ => exact hr
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop_sub f hf st regs t _ r hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop_sub f hf st regs t _ r hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop_sub f hf st regs t _ r hr
        | brn x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            show (if v = A 0 then _ else if v = A 1 then _ else _) = some r
            have hr' : (if v = A 0 then (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args)
                else if v = A 1 then (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args)
                else some (Tone.two t, st)) = some r := hr
            by_cases c0 : v = A 0
            · rw [ite_eq_left c0] at hr' ⊢
              exact hop_sub f hf st regs t z r hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop_sub f hf st regs t o r hr'
              · rw [ite_eq_right c1] at hr' ⊢
                exact hr'
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop_sub f hf st regs t _ r hr
        | hop j => exact hop_sub f hf st regs t j r hr
        | jmp a v =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
          obtain ⟨vs, hvs, hc⟩ := hr
          exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
        | jmf a v x =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
          obtain ⟨vs, hvs, hc⟩ := hr
          exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
        | jsp a x =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
          obtain ⟨vs, hvs, hc⟩ := hr
          exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
        | jsf a x y =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
          obtain ⟨vs, hvs, hc⟩ := hr
          exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
        | don x => exact hr
        | dox v n => exact hr
        | bom x => exact hr

/-- Entering a function under an oracle that answers more. -/
theorem execEntry_sub (hle : OracleSub O O') (st : σ) (c : Straight Map) (vals : List Noun) (t : Trace)
    (gul : Noun) (r : Tone × σ) (h : execEntry lib O st c vals t gul = some r) :
    execEntry lib O' st c vals t gul = some r := by
  simp only [execEntry, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, execBlob_sub hle _ _ _ _ _ _ h⟩

/-- **One more level of calls.** -/
theorem interp_succ (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets) :
    ∀ k, OracleSub (interp lib poke rets k) (interp lib poke rets (k + 1))
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [interp] at h, fun _ _ _ _ _ h => by simp [interp] at h, rfl⟩
  | k + 1 => by
    have ih := interp_succ lib poke rets k
    refine ⟨?_, ?_, rfl⟩
    · intro st a m vals t gul r h
      have h1 : callBody lib poke (interp lib poke rets k) st a m vals t gul = some r := h
      show callBody lib poke (interp lib poke rets (k + 1)) st a m vals t gul = some r
      simp only [callBody, Option.bind_eq_some_iff] at h1 ⊢
      obtain ⟨⟨p, st'⟩, hp, h1⟩ := h1
      refine ⟨(p, st'), hp, ?_⟩
      cases p with
      | ir b c n => exact execEntry_sub ih _ _ _ _ _ _ h1
      | _ => cases h1
    · intro st u f gul r h
      have h1 : topBody lib poke (interp lib poke rets k) k st u f gul = some r := h
      show topBody lib poke (interp lib poke rets (k + 1)) (k + 1) st u f gul = some r
      unfold topBody at h1 ⊢
      cases f with
      | atom a => exact h1
      | cell fh ft =>
        simp only at h1 ⊢
        by_cases hb : isBare (Noun.cell fh ft) = true
        · rw [ite_eq_left hb] at h1 ⊢
          obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.mp h1
          rw [minkF_le lib gul (Nat.le_succ k) [] u (Noun.cell fh ft) r0 hr0]
          rfl
        · rw [ite_eq_right hb] at h1 ⊢
          simp only [Option.bind_eq_some_iff] at h1 ⊢
          obtain ⟨⟨p, st'⟩, hp, h1⟩ := h1
          refine ⟨(p, st'), hp, ?_⟩
          cases p with
          | ir b c n =>
            simp only at h1 ⊢
            by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
            · rw [ite_eq_left hn] at h1 ⊢
              simp only [Option.bind_eq_some_iff] at h1 ⊢
              obtain ⟨b0, hb0, h1⟩ := h1
              refine ⟨b0, hb0, ?_⟩
              by_cases hpar : b0.par = []
              · rw [ite_eq_left hpar] at h1 ⊢
                exact execBlob_sub ih _ _ _ _ _ _ h1
              · rw [ite_eq_right hpar] at h1
                cases h1
            · rw [ite_eq_right hn] at h1
              cases h1
          | _ => cases h1

/-- **What the interpreter answers with `k` levels of calls it answers with more.** -/
theorem interp_mono (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    {k k' : Nat} (h : k ≤ k') : OracleSub (interp lib poke rets k) (interp lib poke rets k') := by
  induction h with
  | refl => exact OracleSub.refl _
  | step _ ih => exact ih.trans (interp_succ lib poke rets _)

/-- `+eval-rend` under an oracle that answers more, with more fuel for `+mack`. -/
theorem evalRend_mono (lib : Lib) (hle : OracleSub O O') {k k' : Nat} (hk : k ≤ k') {st : σ} {fr : Frame}
    {r : Noun × σ} (h : evalRend lib O k st fr = some r) : evalRend lib O' k' st fr = some r := by
  unfold evalRend at h ⊢
  by_cases h1 : fr.1 = Tag.meac
  · rw [ite_eq_left h1] at h ⊢
    exact h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : fr.1 = Tag.meaf
    · rw [ite_eq_left h2] at h ⊢
      cases hd : fr.2 with
      | atom a => rw [hd] at h; cases h
      | cell hh tl =>
        rw [hd] at h
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, a, ha, ⟨ton, st'⟩, hc, h⟩ := h
        exact ⟨vs, hvs, a, ha, (ton, st'), hle.call _ _ _ _ _ _ _ hc, h⟩
    · rw [ite_eq_right h2] at h ⊢
      obtain ⟨tank, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [rendF_le lib hk fr tank ht]
      rfl

/-- The loop of `+eval-mook` under an oracle that answers more, with more fuel. -/
theorem evalMookLoop_mono (lib : Lib) (hle : OracleSub O O') {k k' : Nat} (hk : k ≤ k') :
    ∀ (frs : List Frame) (st : σ) (out : List Noun) (r : List Noun × σ),
      evalMookLoop lib O k st frs out = some r → evalMookLoop lib O' k' st frs out = some r
  | [], st, out, r, h => h
  | fr :: rest, st, out, r, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨tank, st'⟩, hr, h⟩ := h
    exact ⟨(tank, st'), evalRend_mono lib hle hk hr, evalMookLoop_mono lib hle hk rest st' _ r h⟩

end

end SkaModel
end Formalization
