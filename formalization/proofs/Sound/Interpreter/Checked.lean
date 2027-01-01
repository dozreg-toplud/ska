import proofs.Sound.Interpreter.InterpMono

/-!
# The interpreter with its assertions

`+eval-blob` of `nock-compilation.hoon` asserts what the runtime takes for
granted of the code it runs.  The model `execBlob` of
`proofs/Sound/Interpreter/Interp.lean` is the interpreter without the
assertions, and every theorem about the meaning of the code is about it.
Here is the interpreter as the pill has it:

* `evalPair` is `+eval-pair`: the hints open in an activation after an op.
  An epilogue closes the innermost open hint, of its kind and its tag, and the
  clue register of `%hdp` and of `%hde` is read.
* `execBlobH` is the loop of `+eval-blob`: `execBlob` with the list of the
  open hints, stepped by `evalPair` at each op and empty where the activation
  ends (`%don`, `%jmp`, `%jsp`).
* `execBlobC` is the gate `+eval-blob`: the check of the whole function
  (`+eval-sane`), then the loop with no hint open.  The check is a parameter
  `sane` here; its definition on the pill's maps is `evalSane` of
  `proofs/Link/Interpreter/EvalSane.lean`.
* `callBodyH` is a call as the pill makes it: the callee must take as many
  arguments as the call passes, and then its entry runs with the assertions.
  The `%meaf` frame of `+eval-rend` is such a call (`evalRend` asks its oracle),
  so the count of a frame's arguments is asserted by the same line.
* `interpH`, `EvalTopH`, `RunIH` are `interp`, `EvalTop`, `RunI` with
  `execBlobC` for `execBlob` and `callBodyH` for `callBody`.

What is proved here needs nothing of the code:

* `interpH_le`: what the interpreter with the assertions answers, the one
  without them answers (`execBlobH_le`).  So `evalTopH_evalTop` and
  `runIH_runI`.
* `interpH_mono`: with more levels of calls it answers what it answered.

The converse, that an assertion never fires on the code of the compiler, is
`ChecksPass`; it is a premise of the assembly (`proofs/Top/Assembly.lean`), and
`pillChecksPass` (`proofs/Top/Full.lean`) proves it for the pill.
-/

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- An open hint: its kind (`%s` static, `%d` dynamic with a token, `%t` a frame of
the trace) and its tag (`0` for the last). -/
abbrev Hin := Nat × Nat

def Hin.s : Nat := 0x73
def Hin.d : Nat := 0x64
def Hin.t : Nat := 0x74

def Hin.toNoun (h : Hin) : Noun := C (A h.1) (A h.2)

/-- The innermost open hint is of kind `k` and, with `tag`, of that tag:
what is open without it. -/
def closeHin (k : Nat) (tag : Option Nat) : List Hin → Option (List Hin)
  | [] => none
  | h :: t =>
    if h.1 = k then
      match tag with
      | none => some t
      | some n => if n = h.2 then some t else none
    else none

/-- `+eval-pair`: the hints open after the op `op`, of those open before it. -/
def evalPair (op : Pole) (hin : List Hin) (regs : Map (Option Noun)) : Option (List Hin) :=
  match op with
  | Pole.hsp n _ => some ((Hin.s, n) :: hin)
  | Pole.hdp n p _ => (read p regs).map fun _ => (Hin.d, n) :: hin
  | Pole.htp _ p _ => (read p regs).map fun _ => (Hin.t, 0) :: hin
  | Pole.hmp _ _ _ => some ((Hin.t, 0) :: hin)
  | Pole.hcp _ _ => some ((Hin.t, 0) :: hin)
  | Pole.hse n _ => closeHin Hin.s (some n) hin
  | Pole.hte => closeHin Hin.t none hin
  | Pole.hde n p _ => (read p regs).bind fun _ => closeHin Hin.d (some n) hin
  | _ => some hin

/-- The loop of `+eval-blob`: `execBlob` with the hints that are open. -/
def execBlobH (lib : Lib) (O : Oracle σ) (s : Straight Map) (scry : Noun)
    (st : σ) (regs : Map (Option Noun)) (trace : Trace) (b : Blob) (params : List (Option Nat))
    (hin : List Hin) : Option (Tone × σ) :=
  if params ≠ [] ∨ b.par ≠ [] then
    (evalPass params b.par regs) >>= fun regs' =>
      execBlobH lib O s scry st regs' trace { b with par := [] } [] hin
  else
  match b.body with
  | p :: rest =>
      (evalPair p hin regs) >>= fun hin' =>
      (execPole lib O scry st p regs trace) >>= fun (ton, regs', trace', st') =>
        match ton with
        | Tone.zero _ => execBlobH lib O s scry st' regs' trace' { b with body := rest } [] hin'
        | _ => some (ton, st')
  | [] =>
    match b.fin with
    | Termin.lti n r z o => (read r regs) >>= fun v =>
        let j := if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib O s scry st regs trace b' j.args hin
    | Termin.clq r z o => (read r regs) >>= fun v =>
        let j := match v with | Noun.cell _ _ => z | Noun.atom _ => o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib O s scry st regs trace b' j.args hin
    | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
        let j := if x = y then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib O s scry st regs trace b' j.args hin
    | Termin.brn r z o => (read r regs) >>= fun v =>
        if v = A 0 then
          (HoonMap.get s.blocks z.there) >>= fun b' => execBlobH lib O s scry st regs trace b' z.args hin
        else if v = A 1 then
          (HoonMap.get s.blocks o.there) >>= fun b' => execBlobH lib O s scry st regs trace b' o.args hin
        else some (Tone.two trace, st)
    | Termin.brz r z o => (read r regs) >>= fun v =>
        let j := if v = A 0 then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib O s scry st regs trace b' j.args hin
    | Termin.hop t =>
        (HoonMap.get s.blocks t.there) >>= fun b' => execBlobH lib O s scry st regs trace b' t.args hin
    | Termin.jmp a v =>
        if hin = [] then (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry else none
    | Termin.jmf a v _ =>
        if hin = [] then (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry else none
    | Termin.jsp a r =>
        if hin = [] then (read r regs) >>= fun v => O.call st a true [v] trace scry else none
    | Termin.jsf a r _ =>
        if hin = [] then (read r regs) >>= fun v => O.call st a true [v] trace scry else none
    | Termin.don r => if hin = [] then (read r regs) >>= fun v => some (Tone.zero v, st) else none
    | Termin.bom _ => some (Tone.two trace, st)
partial_fixpoint

/-- The gate `+eval-blob`: the function is checked (`sane`), then its block
runs with no hint open. -/
def execBlobC (lib : Lib) (sane : Straight Map → Bool) (O : Oracle σ) (s : Straight Map) (scry : Noun)
    (st : σ) (regs : Map (Option Noun)) (trace : Trace) (b : Blob) (params : List (Option Nat)) :
    Option (Tone × σ) :=
  if sane s then execBlobH lib O s scry st regs trace b params [] else none

/-- `execEntry` with the assertions. -/
def execEntryH (lib : Lib) (sane : Straight Map → Bool) (O : Oracle σ) (st : σ) (c : Straight Map)
    (vals : List Noun) (trace : Trace) (scry : Noun) : Option (Tone × σ) :=
  (HoonMap.get c.blocks 0).bind fun b => execBlobC lib sane O c scry st (regsOf vals) trace b []

/-- `callBody` with the assertions: the callee takes as many arguments as the call passes (the Hoon
asserts it at every call of a block, `%cal` and `%jmp` and their kin, at the calls of a whole subject, `%csl`
and `%jsp` and their kin, where the count is one, and at the `%meaf` frame of `+eval-rend`), and then its
entry runs with the assertions. -/
def callBodyH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    (O : Oracle σ) (st : σ) (a : Bell) (mono : Bool) (vals : List Noun) (trace : Trace) (scry : Noun) :
    Option (Tone × σ) :=
  (poke st (Ovum.dire a mono)).bind fun (p, st') =>
    match p with
    | Prod.ir _ c _ => if c.nargs = vals.length then execEntryH lib sane O st' c vals trace scry else none
    | _ => none

/-- `topBody` with the assertions. -/
def topBodyH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    (O : Oracle σ) (k : Nat) (st : σ) (s f scry : Noun) : Option (Tone × σ) :=
  match f with
  | Noun.atom _ => some (Tone.two [], st)
  | Noun.cell _ _ =>
    if isBare f then (minkF lib scry k [] s f).map fun r => (r, st) else
    (poke st (Ovum.full s f)).bind fun (p, st') =>
      match p with
      | Prod.ir _ c _ =>
        if c.nargs = 1 ∧ c.need = NeedOrd.this then
          (HoonMap.get c.blocks 0).bind fun b =>
            if b.par = [] then execBlobC lib sane O c scry st' (regsOf [s]) [] b [] else none
        else none
      | _ => none

/-- The interpreter's own oracle with the assertions, with `k` levels of calls. -/
def interpH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool) :
    Nat → Oracle σ
  | 0 => ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none⟩
  | k + 1 => ⟨callBodyH lib poke sane (interpH lib poke sane k),
      topBodyH lib poke sane (interpH lib poke sane k) k⟩

/-- `EvalTop` with the assertions: what the pill's `+eval-top` returns. -/
def EvalTopH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    (st : σ) (s f gul : Noun) (ton : Tone) (st' : σ) : Prop :=
  ∃ k, (interpH lib poke sane k).nok st s f gul = some (ton, st')

/-- `RunI` with the assertions. -/
def RunIH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    (st : σ) (s f gul : Noun) (toon : Toon) (st'' : σ) : Prop :=
  ∃ k ton st', (interpH lib poke sane k).nok st s f gul = some (ton, st') ∧
    evalMook lib (interpH lib poke sane k) k st' ton = some (toon, st'')

/-! ## The two orders -/

variable {lib : Lib} {s : Straight Map} {scry : Noun} {O O' : Oracle σ}

private theorem hopSubH
    (f : σ → Map (Option Noun) → Trace → Blob → List (Option Nat) → List Hin → Option (Tone × σ))
    (g : σ → Map (Option Noun) → Trace → Blob → List (Option Nat) → List Hin → Option (Tone × σ))
    (hf : ∀ st regs t b params hin r, f st regs t b params hin = some r → g st regs t b params hin = some r)
    (st : σ) (regs : Map (Option Noun)) (t : Trace) (j : Jmp) (hin : List Hin) (r : Tone × σ)
    (h : (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args hin) = some r) :
    (HoonMap.get s.blocks j.there >>= fun b' => g st regs t b' j.args hin) = some r := by
  cases e : HoonMap.get s.blocks j.there with
  | none => rw [e] at h; cases h
  | some b' =>
    rw [e] at h
    exact hf st regs t b' j.args hin r h

/-- **What a block returns with the assertions under `O`, it returns under an
oracle that answers more.** -/
theorem execBlobH_sub (hle : OracleSub O O') :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat))
      (hin : List Hin) (r : Tone × σ),
      execBlobH lib O s scry st regs t b params hin = some r →
      execBlobH lib O' s scry st regs t b params hin = some r := by
  refine execBlobH.fixpoint_induct lib O s scry
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r →
      execBlobH lib O' s scry st regs t b params hin = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr
    have hop := hopSubH (s := s) f (execBlobH lib O' s scry) hf st regs t
    obtain ⟨par, body, fin⟩ := b
    rw [execBlobH]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr
    · simp only [hp, ite_false] at hr ⊢
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e0 : evalPair p hin regs with
        | none => rw [e0] at hr; cases hr
        | some hin' =>
          rw [e0] at hr
          cases e : execPole lib O scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            rw [execPole_sub hle lib scry st p regs t x e]
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ => exact hf st' regs' t' ⟨par, rest, fin⟩ [] hin' r hr
            | one _ => exact hr
            | two _ => exact hr
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop _ hin r hr
        | brn x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            show (if v = A 0 then _ else if v = A 1 then _ else _) = some r
            have hr' : (if v = A 0 then (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
                else some (Tone.two t, st)) = some r := hr
            by_cases c0 : v = A 0
            · rw [ite_eq_left c0] at hr' ⊢
              exact hop z hin r hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop o hin r hr'
              · rw [ite_eq_right c1] at hr' ⊢
                exact hr'
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | hop j => exact hop j hin r hr
        | jmp a v =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsf a x y =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hle.call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | don x => exact hr
        | bom x => exact hr

/-- **What a block returns with the assertions, it returns without them.** -/
theorem execBlobH_le :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat))
      (hin : List Hin) (r : Tone × σ),
      execBlobH lib O s scry st regs t b params hin = some r →
      execBlob lib O s scry st regs t b params = some r := by
  refine execBlobH.fixpoint_induct lib O s scry
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r →
      execBlob lib O s scry st regs t b params = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr
    have hop := hopSubH (s := s) f (fun st regs t b params _ => execBlob lib O s scry st regs t b params) hf
      st regs t
    obtain ⟨par, body, fin⟩ := b
    rw [execBlob]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr
    · simp only [hp, ite_false] at hr ⊢
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e0 : evalPair p hin regs with
        | none => rw [e0] at hr; cases hr
        | some hin' =>
          rw [e0] at hr
          cases e : execPole lib O scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ => exact hf st' regs' t' ⟨par, rest, fin⟩ [] hin' r hr
            | one _ => exact hr
            | two _ => exact hr
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop _ hin r hr
        | brn x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            show (if v = A 0 then _ else if v = A 1 then _ else _) = some r
            have hr' : (if v = A 0 then (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
                else some (Tone.two t, st)) = some r := hr
            by_cases c0 : v = A 0
            · rw [ite_eq_left c0] at hr' ⊢
              exact hop z hin r hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop o hin r hr'
              · rw [ite_eq_right c1] at hr' ⊢
                exact hr'
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | hop j => exact hop j hin r hr
        | jmp a v =>
          by_cases hh : hin = []
          · simp only [hh, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | jsf a x y =>
          by_cases hh : hin = []
          · simp only [hh, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | don x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | bom x => exact hr

variable {sane : Straight Map → Bool}

theorem execBlobC_sub (hle : OracleSub O O') {st : σ} {regs : Map (Option Noun)} {t : Trace} {b : Blob}
    {params : List (Option Nat)} {r : Tone × σ}
    (h : execBlobC lib sane O s scry st regs t b params = some r) :
    execBlobC lib sane O' s scry st regs t b params = some r := by
  unfold execBlobC at h ⊢
  by_cases hs : sane s = true
  · rw [ite_eq_left hs] at h ⊢; exact execBlobH_sub hle _ _ _ _ _ _ _ h
  · rw [ite_eq_right hs] at h; cases h

theorem execBlobC_le {st : σ} {regs : Map (Option Noun)} {t : Trace} {b : Blob}
    {params : List (Option Nat)} {r : Tone × σ}
    (h : execBlobC lib sane O s scry st regs t b params = some r) :
    execBlob lib O s scry st regs t b params = some r := by
  unfold execBlobC at h
  by_cases hs : sane s = true
  · rw [ite_eq_left hs] at h; exact execBlobH_le _ _ _ _ _ _ _ h
  · rw [ite_eq_right hs] at h; cases h

theorem execEntryH_sub (hle : OracleSub O O') (st : σ) (c : Straight Map) (vals : List Noun) (t : Trace)
    (gul : Noun) (r : Tone × σ) (h : execEntryH lib sane O st c vals t gul = some r) :
    execEntryH lib sane O' st c vals t gul = some r := by
  simp only [execEntryH, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, execBlobC_sub hle h⟩

theorem execEntryH_le (st : σ) (c : Straight Map) (vals : List Noun) (t : Trace)
    (gul : Noun) (r : Tone × σ) (h : execEntryH lib sane O st c vals t gul = some r) :
    execEntry lib O st c vals t gul = some r := by
  simp only [execEntryH, execEntry, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, execBlobC_le h⟩

/-- A call and `+eval-top` under an oracle that answers more, with more fuel
for `+mink`, to bodies `cb` and `tb` that take what `callBodyH` and `topBodyH`
return from the runs of their blocks. -/
theorem callBodyH_sub (poke : σ → Ovum → Option (Prod Map × σ)) (hle : OracleSub O O') {st : σ} {a : Bell}
    {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {r : Tone × σ}
    (h : callBodyH lib poke sane O st a m vals t gul = some r) :
    callBodyH lib poke sane O' st a m vals t gul = some r := by
  simp only [callBodyH, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st'⟩, hp, h1⟩ := h
  refine ⟨(p, st'), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only at h1 ⊢
    by_cases hn : c.nargs = vals.length
    · rw [ite_eq_left hn] at h1 ⊢; exact execEntryH_sub hle _ _ _ _ _ _ h1
    · rw [ite_eq_right hn] at h1; cases h1
  | _ => cases h1

theorem callBodyH_le (poke : σ → Ovum → Option (Prod Map × σ)) (hle : OracleSub O O') {st : σ} {a : Bell}
    {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {r : Tone × σ}
    (h : callBodyH lib poke sane O st a m vals t gul = some r) :
    callBody lib poke O' st a m vals t gul = some r := by
  simp only [callBodyH, callBody, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st'⟩, hp, h1⟩ := h
  refine ⟨(p, st'), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only at h1 ⊢
    by_cases hn : c.nargs = vals.length
    · rw [ite_eq_left hn] at h1; exact execEntry_sub hle _ _ _ _ _ _ (execEntryH_le _ _ _ _ _ _ h1)
    · rw [ite_eq_right hn] at h1; cases h1
  | _ => cases h1

theorem topBodyH_sub (poke : σ → Ovum → Option (Prod Map × σ)) (hle : OracleSub O O') {k k' : Nat}
    (hk : k ≤ k') {st : σ} {u f gul : Noun} {r : Tone × σ}
    (h1 : topBodyH lib poke sane O k st u f gul = some r) :
    topBodyH lib poke sane O' k' st u f gul = some r := by
  unfold topBodyH at h1 ⊢
  cases f with
  | atom a => exact h1
  | cell fh ft =>
    simp only at h1 ⊢
    by_cases hb : isBare (Noun.cell fh ft) = true
    · rw [ite_eq_left hb] at h1 ⊢
      obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [minkF_le lib gul hk [] u (Noun.cell fh ft) r0 hr0]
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
            exact execBlobC_sub hle h1
          · rw [ite_eq_right hpar] at h1
            cases h1
        · rw [ite_eq_right hn] at h1
          cases h1
      | _ => cases h1

theorem topBodyH_le (poke : σ → Ovum → Option (Prod Map × σ)) (hle : OracleSub O O') {k : Nat}
    {st : σ} {u f gul : Noun} {r : Tone × σ}
    (h1 : topBodyH lib poke sane O k st u f gul = some r) :
    topBody lib poke O' k st u f gul = some r := by
  unfold topBodyH at h1
  unfold topBody
  cases f with
  | atom a => exact h1
  | cell fh ft =>
    simp only at h1 ⊢
    by_cases hb : isBare (Noun.cell fh ft) = true
    · rw [ite_eq_left hb] at h1 ⊢
      exact h1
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
            exact execBlob_sub hle _ _ _ _ _ _ (execBlobC_le h1)
          · rw [ite_eq_right hpar] at h1
            cases h1
        · rw [ite_eq_right hn] at h1
          cases h1
      | _ => cases h1

/-- **One more level of calls.** -/
theorem interpH_succ (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool) :
    ∀ k, OracleSub (interpH lib poke sane k) (interpH lib poke sane (k + 1))
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [interpH] at h, fun _ _ _ _ _ h => by simp [interpH] at h⟩
  | k + 1 => by
    have ih := interpH_succ lib poke sane k
    exact ⟨fun st a m vals t gul r h => callBodyH_sub poke ih h,
      fun st u f gul r h => topBodyH_sub poke ih (Nat.le_succ k) h⟩

/-- **What the interpreter answers with `k` levels of calls it answers with more.** -/
theorem interpH_mono (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    {k k' : Nat} (h : k ≤ k') : OracleSub (interpH lib poke sane k) (interpH lib poke sane k') := by
  induction h with
  | refl => exact OracleSub.refl _
  | step _ ih => exact ih.trans (interpH_succ lib poke sane _)

/-- **What the interpreter with the assertions answers, the interpreter
without them answers**, at every level of calls. -/
theorem interpH_le (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool) :
    ∀ k, OracleSub (interpH lib poke sane k) (interp lib poke k)
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [interpH] at h, fun _ _ _ _ _ h => by simp [interpH] at h⟩
  | k + 1 => by
    have ih := interpH_le lib poke sane k
    exact ⟨fun st a m vals t gul r h => callBodyH_le poke ih h,
      fun st u f gul r h => topBodyH_le poke ih h⟩

theorem evalTopH_evalTop {poke : σ → Ovum → Option (Prod Map × σ)} {st : σ} {u f gul : Noun} {ton : Tone}
    {st' : σ} (h : EvalTopH lib poke sane st u f gul ton st') : EvalTop lib poke st u f gul ton st' :=
  let ⟨k, hk⟩ := h; ⟨k, (interpH_le lib poke sane k).nok _ _ _ _ _ hk⟩

/-- What `+eval-mook` returns over the interpreter with the assertions, it returns over the one without. -/
theorem evalMookH_evalMook {poke : σ → Ovum → Option (Prod Map × σ)} {k : Nat} {st : σ} {ton : Tone}
    {r : Toon × σ} (h : evalMook lib (interpH lib poke sane k) k st ton = some r) :
    evalMook lib (interp lib poke k) k st ton = some r := by
  cases ton with
  | zero p => exact h
  | one p => exact h
  | two tr =>
    simp only [evalMook, Option.map_eq_some_iff] at h ⊢
    obtain ⟨⟨out, st2⟩, h3, h4⟩ := h
    exact ⟨(out, st2), evalMookLoop_mono lib (interpH_le lib poke sane k) (Nat.le_refl k) _ _ _ _ h3, h4⟩

theorem runIH_runI {poke : σ → Ovum → Option (Prod Map × σ)} {st : σ} {u f gul : Noun} {toon : Toon}
    {st'' : σ} (h : RunIH lib poke sane st u f gul toon st'') : RunI lib poke st u f gul toon st'' := by
  obtain ⟨k, ton, st', h1, h2⟩ := h
  exact ⟨k, ton, st', (interpH_le lib poke sane k).nok _ _ _ _ _ h1, evalMookH_evalMook h2⟩

/-! ## The converse, a premise of the assembly -/

/-- **No assertion fires on the code of the compiler**, on the states `R` (those the pill's core reaches):
what `+eval-top` returns without the assertions it returns with them, and the same for the run that
renders the trace.  The assertions are of two kinds.  `sane` is about the whole function that a poke
answers: its blocks have no cycle and write each register once, the arguments never.  `evalPair` is about
the path that runs: the hints pair up, and the clue registers of the dynamic hints hold values.  `callBodyH`
is about a call and its callee: the counts of arguments agree, at a call of the code and at a `%meaf` frame. -/
structure ChecksPass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    (R : σ → Prop) : Prop where
  top : ∀ st u f gul ton st', R st → EvalTop lib poke st u f gul ton st' →
    EvalTopH lib poke sane st u f gul ton st'
  run : ∀ st u f gul toon st'', R st → RunI lib poke st u f gul toon st'' →
    RunIH lib poke sane st u f gul toon st''

end

end SkaModel
end Formalization
