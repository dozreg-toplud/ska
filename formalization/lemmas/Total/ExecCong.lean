import lemmas.Fin.FinProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The execution of a straight reads the oracle only at the calls of its blocks (track TOT, run twenty-two, task 2)

The cut of the model's driver (`pruneC`, `Demand.lean`) takes straights out of `nary.cache`.  The contract of an
entry that stays must not depend on what was taken out.  This file has the congruence of the EXECUTION:

* `poleCall`, `finCall`: the bell and the mode of a call op, of a call end (the ops that reach `O.call`:
  `%cal %caf %cam %jmp %jmf` by arguments, `%csl %csf %csm %jsp %jsf` by subject);
* `OAgree C O O'`: two oracles with the same `nok` that answer alike every call of `C`;
* `execBlob_agree`, `execEntry_agree`: a straight whose blocks call only in `C` runs alike under two such oracles
  (fixpoint induction on `execBlob`);
* `progO_agree`: the oracles of two compiled programs `P`, `Q` are alike on a set of calls `C` at which the two
  have the same entries and that the entries of `P` do not leave;
* `prog_cut_args`, `prog_cut_subj`: **(PROG) of a table `Q` gives (PROG) of a table `P` cut out of it**, when the
  straights of `P` call by arguments only bells that `P` has (F2) and the tables by subject are the same.

No file of `lemmas/Fin` is changed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lean.Order

variable {σ : Type}

/-! ## The calls of a block -/

/-- The bell and the mode (`true`: by subject) of an op that calls the oracle. -/
def poleCall : Pole → Option (Bell × Bool)
  | Pole.cal a _ _ => some (a, false)
  | Pole.caf a _ _ _ => some (a, false)
  | Pole.cam a _ _ _ => some (a, false)
  | Pole.csl a _ _ => some (a, true)
  | Pole.csf a _ _ _ => some (a, true)
  | Pole.csm a _ _ _ => some (a, true)
  | _ => Option.none

/-- The bell and the mode of an end that calls the oracle. -/
def finCall : Termin → Option (Bell × Bool)
  | Termin.jmp a _ => some (a, false)
  | Termin.jmf a _ _ => some (a, false)
  | Termin.jsp a _ => some (a, true)
  | Termin.jsf a _ _ => some (a, true)
  | _ => Option.none

/-- Every call of the block is in `C`. -/
def BlobCalls (C : Bell → Bool → Prop) (b : Blob) : Prop :=
  (∀ p ∈ b.body, ∀ c, poleCall p = some c → C c.1 c.2) ∧ ∀ c, finCall b.fin = some c → C c.1 c.2

/-- Every call of the straight is in `C`. -/
def StrCalls (C : Bell → Bool → Prop) (s : Straight TM) : Prop :=
  ∀ k b, HoonMap.get s.blocks k = some b → BlobCalls C b

/-- Two oracles with the same `nok` that answer alike the calls of `C`. -/
def OAgree (C : Bell → Bool → Prop) (O O' : Oracle σ) : Prop :=
  (∀ st u f gul, O.nok st u f gul = O'.nok st u f gul) ∧
    ∀ st a m vals t gul, C a m → O.call st a m vals t gul = O'.call st a m vals t gul

theorem OAgree.symm {C : Bell → Bool → Prop} {O O' : Oracle σ} (h : OAgree C O O') : OAgree C O' O :=
  ⟨fun st u f gul => (h.1 st u f gul).symm, fun st a m vals t gul hc => (h.2 st a m vals t gul hc).symm⟩

/-! ## One op -/

theorem execPole_agree {C : Bell → Bool → Prop} {O O' : Oracle σ} (h : OAgree C O O') (lib : Lib) (scry : Noun)
    (st : σ) (p : Pole) (regs : TM (Option Noun)) (trace : Trace)
    (hp : ∀ c, poleCall p = some c → C c.1 c.2) :
    execPole lib O scry st p regs trace = execPole lib O' scry st p regs trace := by
  cases p with
  | nok u f d => simp only [execPole, h.1]
  | cal a v d =>
    have e := fun vs => h.2 st a false vs trace scry (hp (a, false) rfl)
    simp only [execPole, e]
  | caf a v d x =>
    have e := fun vs => h.2 st a false vs trace scry (hp (a, false) rfl)
    simp only [execPole, e]
  | cam a v d x =>
    have e := fun vs => h.2 st a false vs trace scry (hp (a, false) rfl)
    simp only [execPole, e]
  | csl a s d =>
    have e := fun vs => h.2 st a true vs trace scry (hp (a, true) rfl)
    simp only [execPole, e]
  | csf a s d x =>
    have e := fun vs => h.2 st a true vs trace scry (hp (a, true) rfl)
    simp only [execPole, e]
  | csm a s d x =>
    have e := fun vs => h.2 st a true vs trace scry (hp (a, true) rfl)
    simp only [execPole, e]
  | _ => rfl

/-! ## A block, by fixpoint induction -/

section
variable {C : Bell → Bool → Prop} {O O' : Oracle σ} {lib : Lib} {s : Straight TM} {scry : Noun}

private theorem hop_agree (hs : StrCalls C s)
    (f : σ → TM (Option Noun) → Trace → Blob → List (Option Nat) → Option (Tone × σ))
    (hf : ∀ st regs t b params r, f st regs t b params = some r → BlobCalls C b →
      execBlob lib O' s scry st regs t b params = some r)
    (st : σ) (regs : TM (Option Noun)) (t : Trace) (j : Jmp) (r : Tone × σ)
    (h : (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args) = some r) :
    (HoonMap.get s.blocks j.there >>= fun b' => execBlob lib O' s scry st regs t b' j.args) = some r := by
  cases e : HoonMap.get s.blocks j.there with
  | none => rw [e] at h; cases h
  | some b' =>
    rw [e] at h
    exact hf st regs t b' j.args r h (hs _ b' e)

/-- **What a block returns under `O` it returns under `O'`**, when the two agree on the calls of the straight. -/
theorem execBlob_agree (h : OAgree C O O') (hs : StrCalls C s) :
    ∀ (st : σ) (regs : TM (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (r : Tone × σ),
      execBlob lib O s scry st regs t b params = some r → BlobCalls C b →
      execBlob lib O' s scry st regs t b params = some r := by
  refine execBlob.fixpoint_induct lib O s scry
    (fun f => ∀ st regs t b params r, f st regs t b params = some r → BlobCalls C b →
      execBlob lib O' s scry st regs t b params = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi _ fun r =>
        Option.admissible_eq_some _ r
  · intro f hf st regs t b params r hr hb
    obtain ⟨par, body, fin⟩ := b
    rw [execBlob]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, if_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] r hr hb
    · simp only [hp, if_false] at hr ⊢
      cases body with
      | cons p rest =>
        have hp1 : ∀ c, poleCall p = some c → C c.1 c.2 := hb.1 p (List.mem_cons.mpr (Or.inl rfl))
        have hb' : BlobCalls C ⟨par, rest, fin⟩ := ⟨fun q hq => hb.1 q (List.mem_cons.mpr (Or.inr hq)), hb.2⟩
        simp only at hr ⊢
        rw [← execPole_agree h lib scry st p regs t hp1]
        cases e : execPole lib O scry st p regs t with
        | none => rw [e] at hr; cases hr
        | some x =>
          rw [e] at hr
          obtain ⟨ton, regs', t', st'⟩ := x
          cases ton with
          | zero _ => exact hf st' regs' t' ⟨par, rest, fin⟩ [] r hr hb'
          | one _ => exact hr
          | two _ => exact hr
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop_agree hs f hf st regs t _ r hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop_agree hs f hf st regs t _ r hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop_agree hs f hf st regs t _ r hr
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
            · rw [if_pos c0] at hr' ⊢
              exact hop_agree hs f hf st regs t z r hr'
            · rw [if_neg c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [if_pos c1] at hr' ⊢
                exact hop_agree hs f hf st regs t o r hr'
              · rw [if_neg c1] at hr' ⊢
                exact hr'
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop_agree hs f hf st regs t _ r hr
        | hop j => exact hop_agree hs f hf st regs t j r hr
        | jmp a v =>
          have e := fun vs => h.2 st a false vs t scry (hb.2 (a, false) rfl)
          simp only [e] at hr
          exact hr
        | jmf a v x =>
          have e := fun vs => h.2 st a false vs t scry (hb.2 (a, false) rfl)
          simp only [e] at hr
          exact hr
        | jsp a x =>
          have e := fun vs => h.2 st a true vs t scry (hb.2 (a, true) rfl)
          simp only [e] at hr
          exact hr
        | jsf a x y =>
          have e := fun vs => h.2 st a true vs t scry (hb.2 (a, true) rfl)
          simp only [e] at hr
          exact hr
        | don x => exact hr
        | bom x => exact hr

/-- **A block runs alike under two oracles that agree on the calls of the straight.** -/
theorem execBlob_agree_eq (h : OAgree C O O') (hs : StrCalls C s) (st : σ) (regs : TM (Option Noun)) (t : Trace)
    (b : Blob) (params : List (Option Nat)) (hb : BlobCalls C b) :
    execBlob lib O s scry st regs t b params = execBlob lib O' s scry st regs t b params := by
  cases e : execBlob lib O s scry st regs t b params with
  | some r => exact (execBlob_agree h hs st regs t b params r e hb).symm
  | none =>
    cases e' : execBlob lib O' s scry st regs t b params with
    | none => rfl
    | some r =>
      have e2 := execBlob_agree h.symm hs st regs t b params r e' hb
      rw [e] at e2
      cases e2

/-- **A straight entered at block 0 runs alike under two oracles that agree on its calls.** -/
theorem execEntry_agree (h : OAgree C O O') (hs : StrCalls C s) (st : σ) (vals : List Noun) (t : Trace) :
    execEntry lib O st s vals t scry = execEntry lib O' st s vals t scry := by
  unfold execEntry
  cases e : HoonMap.get s.blocks 0 with
  | none => rfl
  | some b => exact execBlob_agree_eq h hs st (regsOf vals) t b [] (hs 0 b e)

end

/-! ## The compiled program and a table cut out of it -/

section
variable {nk : Noun → Noun → Noun → Option Tone}

/-- **The oracles of two compiled programs agree on a set of calls** at which the two have the same entries and
that the entries of the first do not leave. -/
theorem progO_agree {P Q : Prog} {C : Bell → Bool → Prop}
    (hsame : ∀ a m, C a m → Q.pick a m = P.pick a m)
    (hcl : ∀ a m c, C a m → P.pick a m = some c → StrCalls C c) :
    ∀ d, OAgree C (progO P nk d) (progO Q nk d)
  | 0 => ⟨fun st u f gul => rfl, fun st a m vals t gul _ => rfl⟩
  | d + 1 => by
    refine ⟨fun st u f gul => rfl, fun st a m vals t gul hc => ?_⟩
    rw [progO_call, progO_call, hsame a m hc]
    cases e : P.pick a m with
    | none => rfl
    | some c => exact execEntry_agree (progO_agree hsame hcl d) (hcl a m c hc e) st vals t

/-- The calls that a table `P` answers as a table `Q` that holds it does: by arguments, the bells that `P` has;
by subject, every bell (the two have the same code by subject). -/
def CutCalls (P : Prog) : Bell → Bool → Prop := fun a m => m = false → (P.nary a).isSome = true

/-- **A table cut out of another.**  `P` has the code by subject of `Q` and some of its code by arguments, and
the straights of `P` call by arguments only bells that `P` has (F2). -/
structure CutOf (P Q : Prog) : Prop where
  mono : ∀ a, P.mono a = Q.mono a
  nary : ∀ a c, P.nary a = some c → Q.nary a = some c
  closed : ∀ a m c, P.pick a m = some c → StrCalls (CutCalls P) c

theorem CutOf.agree {P Q : Prog} (h : CutOf P Q) (d : Nat) : OAgree (CutCalls P) (progO P nk d) (progO Q nk d) := by
  refine progO_agree (fun a m hc => ?_) (fun a m c _ e => h.closed a m c e) d
  cases m with
  | true => exact (h.mono a).symm
  | false =>
    have hs : (P.nary a).isSome = true := hc rfl
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hs
    show Q.nary a = P.nary a
    rw [hc', h.nary a c hc']

/-- **An entry of the cut table runs under the oracle of the cut table as under the oracle of the whole one.** -/
theorem CutOf.exec {P Q : Prog} (h : CutOf P Q) {a : Bell} {m : Bool} {c : Straight TM} (hc : P.pick a m = some c)
    (d : Nat) (vals : List Noun) (t : Trace) (gul : Noun) :
    execEntry libT (progO P nk d) () c vals t gul = execEntry libT (progO Q nk d) () c vals t gul :=
  execEntry_agree (h.agree d) (h.closed a m c hc) () vals t

/-- **(PROG) by arguments at a table cut out of a table whose every entry is the model's compile.**  The
premises are those of `prog_top_args` at the whole table `Q`; the conclusion is about the oracle of `P`. -/
theorem prog_cut_args {code : Bell → Option Nomm} {P Q : Prog} (hcut : CutOf P Q) {N : Nat}
    (hc : CodeOK libT code) (hfol : FolOK code) (hdet : NeedDet code Q.need) (hcl : Q.Closed)
    (hNa : ∀ b nm str, code b = some nm → Q.nary b = some str → NaryOK Q.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → Q.mono b = some str → MonoOK Q.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals) (hr : nommF libT (A 0) code m t x nm = some r)
    (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str vals t (A 0)).map (·.1)) = blur (some r) := by
  rw [hcut.exec (m := false) hs d vals t (A 0)]
  exact prog_top_args hc hfol hdet hcl hNa hMo hnk hb (hcut.nary b str hs) hx hv hr hm hd

/-- **(PROG) by subject at a table cut out of a table whose every entry is the model's compile.** -/
theorem prog_cut_subj {code : Bell → Option Nomm} {P Q : Prog} (hcut : CutOf P Q) {N : Nat}
    (hc : CodeOK libT code) (hfol : FolOK code) (hdet : NeedDet code Q.need) (hcl : Q.Closed)
    (hNa : ∀ b nm str, code b = some nm → Q.nary b = some str → NaryOK Q.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → Q.mono b = some str → MonoOK Q.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT (A 0) code m t x nm = some r) (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str [x] t (A 0)).map (·.1)) = blur (some r) := by
  rw [hcut.exec (m := true) hs d [x] t (A 0)]
  exact prog_top_subj hc hfol hdet hcl hNa hMo hnk hb (by rw [← hcut.mono b]; exact hs) hx hr hm hd

end

end Formalization.SkaModel.Total
