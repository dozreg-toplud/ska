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
  ends (`%don`, `%dox`, `%jmp`, `%jsp`), and with the shape `ret` that the
  caller of the activation takes its product in: `%don` and `%jsp` assert that
  it is one noun, `%dox` that it is the shape of its own parts, `%jmp` hands it
  to the callee.
* `execBlobC` is the gate `+eval-blob`: the check of the whole function
  (`+eval-sane`), then the loop with no hint open.  The check is a parameter
  `sane` here; its definition on the pill's maps is `evalSane` of
  `proofs/Link/Interpreter/EvalSane.lean`.
* `callBodyH` is a call with the shape the callee is to return in, by a mode
  (`RetMode`).  `own`, the calls of `+eval-pole`: the shape that `rets.cache`
  has for the bell behind the poke, one noun for a call by the whole subject;
  and behind a call by arguments that returned, the cache must have that shape
  still, since `+eval-blob` splits the product by it.  `answer`, the call of
  `+eval-rend`: the shape of the bell that the poke answered.  `caller r`, a
  tail call: the shape `r` of the caller.  In every mode the callee must take
  as many arguments as the call passes; the `%meaf` frame of `+eval-rend` is
  such a call (`evalRend` asks its oracle), so the count of a frame's
  arguments is asserted by the same line.
* `interpH`, `EvalTopH`, `RunIH` are `interp`, `EvalTop`, `RunI` with
  `execBlobC` for `execBlob`; the oracle is a family over the modes.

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

/-- Whose shape the product of a callee returns in. -/
inductive RetMode where
  /-- A call of `+eval-pole`: the shape `rets.cache` has for the bell, one noun for a call by the whole
  subject. -/
  | own : RetMode
  /-- The call of `+eval-rend`: the shape `rets.cache` has for the bell that the poke answered. -/
  | answer : RetMode
  /-- A tail call: the shape that the caller of the activation takes. -/
  | caller (r : Rets) : RetMode

/-- The loop of `+eval-blob`: `execBlob` with the hints that are open and the shape `ret` that the caller
takes the product in.  `OR` is the oracle for each mode of a call. -/
def execBlobH (lib : Lib) (OR : RetMode → Oracle σ) (s : Straight Map) (scry : Noun) (ret : Rets)
    (st : σ) (regs : Map (Option Noun)) (trace : Trace) (b : Blob) (params : List (Option Nat))
    (hin : List Hin) : Option (Tone × σ) :=
  if params ≠ [] ∨ b.par ≠ [] then
    (evalPass params b.par regs) >>= fun regs' =>
      execBlobH lib OR s scry ret st regs' trace { b with par := [] } [] hin
  else
  match b.body with
  | p :: rest =>
      (evalPair p hin regs) >>= fun hin' =>
      (execPole lib (OR RetMode.own) scry st p regs trace) >>= fun (ton, regs', trace', st') =>
        match ton with
        | Tone.zero _ => (takeParts ((OR RetMode.own).rets st') p regs' rest) >>= fun y =>
            execBlobH lib OR s scry ret st' y.1 trace' { b with body := y.2 } [] hin'
        | _ => some (ton, st')
  | [] =>
    match b.fin with
    | Termin.lti n r z o => (read r regs) >>= fun v =>
        let j := if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' j.args hin
    | Termin.clq r z o => (read r regs) >>= fun v =>
        let j := match v with | Noun.cell _ _ => z | Noun.atom _ => o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' j.args hin
    | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
        let j := if x = y then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' j.args hin
    | Termin.brn r z o => (read r regs) >>= fun v =>
        if v = A 0 then
          (HoonMap.get s.blocks z.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' z.args hin
        else if v = A 1 then
          (HoonMap.get s.blocks o.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' o.args hin
        else some (Tone.two trace, st)
    | Termin.brz r z o => (read r regs) >>= fun v =>
        let j := if v = A 0 then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' j.args hin
    | Termin.hop t =>
        (HoonMap.get s.blocks t.there) >>= fun b' => execBlobH lib OR s scry ret st regs trace b' t.args hin
    | Termin.jmp a v =>
        if hin = [] then
          (v.mapM (read · regs)) >>= fun vs => (OR (RetMode.caller ret)).call st a false vs trace scry
        else none
    | Termin.jmf a v _ =>
        if hin = [] then
          (v.mapM (read · regs)) >>= fun vs => (OR (RetMode.caller ret)).call st a false vs trace scry
        else none
    | Termin.jsp a r =>
        if hin = [] ∧ ret = Rets.one then
          (read r regs) >>= fun v => (OR RetMode.own).call st a true [v] trace scry
        else none
    | Termin.jsf a r _ =>
        if hin = [] ∧ ret = Rets.one then
          (read r regs) >>= fun v => (OR RetMode.own).call st a true [v] trace scry
        else none
    | Termin.don r =>
        if hin = [] ∧ ret = Rets.one then (read r regs) >>= fun v => some (Tone.zero v, st) else none
    | Termin.dox v n =>
        if hin = [] ∧ n = ret then
          (v.mapM (read · regs)) >>= fun vs => (n.box vs) >>= fun w => some (Tone.zero w, st)
        else none
    | Termin.bom _ => some (Tone.two trace, st)
partial_fixpoint

/-- The gate `+eval-blob`: the function is checked (`sane`), then its block
runs with no hint open. -/
def execBlobC (lib : Lib) (sane : Straight Map → Bool) (OR : RetMode → Oracle σ) (s : Straight Map)
    (scry : Noun) (ret : Rets) (st : σ) (regs : Map (Option Noun)) (trace : Trace) (b : Blob)
    (params : List (Option Nat)) : Option (Tone × σ) :=
  if sane s then execBlobH lib OR s scry ret st regs trace b params [] else none

/-- `execEntry` with the assertions. -/
def execEntryH (lib : Lib) (sane : Straight Map → Bool) (OR : RetMode → Oracle σ) (st : σ)
    (c : Straight Map) (vals : List Noun) (trace : Trace) (scry : Noun) (ret : Rets) : Option (Tone × σ) :=
  (HoonMap.get c.blocks 0).bind fun b => execBlobC lib sane OR c scry ret st (regsOf vals) trace b []

/-- The shape a callee returns in: by the mode, at the state `st1` behind the poke that answered the bell
`b` for the request of `a`. -/
def retOf (rets : σ → Bell → Option Rets) (m : RetMode) (mono : Bool) (a b : Bell) (st1 : σ) : Rets :=
  match m with
  | RetMode.caller r => r
  | RetMode.own => if mono then Rets.one else (rets st1 a).getD Rets.one
  | RetMode.answer => (rets st1 b).getD Rets.one

/-- Behind a call by arguments of `+eval-pole` that returned, `rets.cache` has for the callee the shape
it was run with. -/
def retStable (rets : σ → Bell → Option Rets) (m : RetMode) (mono : Bool) (a : Bell) (ret : Rets)
    (x : Tone × σ) : Bool :=
  match m, mono, x.1 with
  | RetMode.own, false, Tone.zero _ => decide ((rets x.2 a).getD Rets.one = ret)
  | _, _, _ => true

/-- `callBody` with the assertions, in the mode `m`: the callee takes as many arguments as the call passes
(the Hoon asserts it at every call of a block, `%cal` and `%jmp` and their kin, at the calls of a whole
subject, `%csl` and `%jsp` and their kin, where the count is one, and at the `%meaf` frame of `+eval-rend`),
and then its entry runs with the assertions. -/
def callBodyH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) (OR : RetMode → Oracle σ) (m : RetMode)
    (st : σ) (a : Bell) (mono : Bool) (vals : List Noun) (trace : Trace) (scry : Noun) :
    Option (Tone × σ) :=
  (poke st (Ovum.dire a mono)).bind fun (p, st') =>
    match p with
    | Prod.ir b c _ =>
      if c.nargs = vals.length then
        (execEntryH lib sane OR st' c vals trace scry (retOf rets m mono a b st')).bind fun x =>
          if retStable rets m mono a (retOf rets m mono a b st') x then some x else none
      else none
    | _ => none

/-- `topBody` with the assertions: an entry program returns one noun. -/
def topBodyH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool)
    (OR : RetMode → Oracle σ) (k : Nat) (st : σ) (s f scry : Noun) : Option (Tone × σ) :=
  match f with
  | Noun.atom _ => some (Tone.two [], st)
  | Noun.cell _ _ =>
    if isBare f then (minkF lib scry k [] s f).map fun r => (r, st) else
    (poke st (Ovum.full s f)).bind fun (p, st') =>
      match p with
      | Prod.ir _ c _ =>
        if c.nargs = 1 ∧ c.need = NeedOrd.this then
          (HoonMap.get c.blocks 0).bind fun b =>
            if b.par = [] then execBlobC lib sane OR c scry Rets.one st' (regsOf [s]) [] b [] else none
        else none
      | _ => none

/-- The interpreter's own oracle with the assertions, with `k` levels of calls, for each mode of a call. -/
def interpH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) : Nat → RetMode → Oracle σ
  | 0, _ => ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none, rets⟩
  | k + 1, m => ⟨callBodyH lib poke rets sane (interpH lib poke rets sane k) m,
      topBodyH lib poke sane (interpH lib poke rets sane k) k, rets⟩

/-- `EvalTop` with the assertions: what the pill's `+eval-top` returns. -/
def EvalTopH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) (st : σ) (s f gul : Noun) (ton : Tone) (st' : σ) : Prop :=
  ∃ k, (interpH lib poke rets sane k RetMode.own).nok st s f gul = some (ton, st')

/-- `RunI` with the assertions. -/
def RunIH (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) (st : σ) (s f gul : Noun) (toon : Toon) (st'' : σ) : Prop :=
  ∃ k ton st', (interpH lib poke rets sane k RetMode.own).nok st s f gul = some (ton, st') ∧
    evalMook lib (interpH lib poke rets sane k RetMode.answer) k st' ton = some (toon, st'')

/-! ## The shape by the mode -/

@[simp] theorem retOf_caller (rets : σ → Bell → Option Rets) (r : Rets) (mono : Bool) (a b : Bell) (st1 : σ) :
    retOf rets (RetMode.caller r) mono a b st1 = r := rfl

@[simp] theorem retOf_own_mono (rets : σ → Bell → Option Rets) (a b : Bell) (st1 : σ) :
    retOf rets RetMode.own true a b st1 = Rets.one := rfl

@[simp] theorem retOf_own (rets : σ → Bell → Option Rets) (a b : Bell) (st1 : σ) :
    retOf rets RetMode.own false a b st1 = (rets st1 a).getD Rets.one := rfl

@[simp] theorem retOf_answer (rets : σ → Bell → Option Rets) (mono : Bool) (a b : Bell) (st1 : σ) :
    retOf rets RetMode.answer mono a b st1 = (rets st1 b).getD Rets.one := rfl

@[simp] theorem retStable_caller (rets : σ → Bell → Option Rets) (r : Rets) (mono : Bool) (a : Bell) (ret : Rets)
    (x : Tone × σ) : retStable rets (RetMode.caller r) mono a ret x = true := by
  unfold retStable; split <;> simp_all

@[simp] theorem retStable_answer (rets : σ → Bell → Option Rets) (mono : Bool) (a : Bell) (ret : Rets)
    (x : Tone × σ) : retStable rets RetMode.answer mono a ret x = true := by
  unfold retStable; split <;> simp_all

@[simp] theorem retStable_mono (rets : σ → Bell → Option Rets) (m : RetMode) (a : Bell) (ret : Rets)
    (x : Tone × σ) : retStable rets m true a ret x = true := by
  unfold retStable; split <;> simp_all

@[simp] theorem retStable_zero (rets : σ → Bell → Option Rets) (a : Bell) (ret : Rets) (q : Noun) (st : σ) :
    retStable rets RetMode.own false a ret (Tone.zero q, st) = decide ((rets st a).getD Rets.one = ret) := rfl

@[simp] theorem retStable_one (rets : σ → Bell → Option Rets) (a : Bell) (ret : Rets) (q : Noun) (st : σ) :
    retStable rets RetMode.own false a ret (Tone.one q, st) = true := rfl

@[simp] theorem retStable_two (rets : σ → Bell → Option Rets) (a : Bell) (ret : Rets) (q : Trace) (st : σ) :
    retStable rets RetMode.own false a ret (Tone.two q, st) = true := rfl

/-- The nouns of two shapes are equal only for equal shapes. -/
theorem Rets.noun_inj : ∀ {a b : Rets}, a.toNoun = b.toNoun → a = b
  | Rets.one, Rets.one, _ => rfl
  | Rets.one, Rets.pair _ _, h => by simp [Rets.toNoun] at h
  | Rets.pair _ _, Rets.one, h => by simp [Rets.toNoun] at h
  | Rets.pair p q, Rets.pair p' q', h => by
    simp only [Rets.toNoun, Noun.cell.injEq] at h
    rw [Rets.noun_inj h.2.1, Rets.noun_inj h.2.2]

/-! ## The two orders -/

variable {lib : Lib} {s : Straight Map} {scry : Noun} {OR OR' : RetMode → Oracle σ} {O : Oracle σ}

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

private theorem bind_kH {α β : Type} {o : Option α} {k k' : α → Option β} {x : β}
    (hk : ∀ r, k r = some x → k' r = some x) (h : o.bind k = some x) : o.bind k' = some x := by
  cases o with
  | none => cases h
  | some r => exact hk r h

/-- **What a block returns with the assertions under `OR`, it returns under oracles that answer more.** -/
theorem execBlobH_sub (hle : ∀ m, OracleSub (OR m) (OR' m)) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat))
      (hin : List Hin) (r : Tone × σ),
      execBlobH lib OR s scry ret st regs t b params hin = some r →
      execBlobH lib OR' s scry ret st regs t b params hin = some r := by
  refine execBlobH.fixpoint_induct lib OR s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r →
      execBlobH lib OR' s scry ret st regs t b params hin = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr
    have hop := hopSubH (s := s) f (execBlobH lib OR' s scry ret) hf st regs t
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
          cases e : execPole lib (OR RetMode.own) scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            rw [execPole_sub (hle RetMode.own) lib scry st p regs t x e]
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ =>
              have hr' : (takeParts ((OR RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r := hr
              show (takeParts ((OR' RetMode.own).rets st') p regs' rest).bind
                  (fun y => execBlobH lib OR' s scry ret st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r
              rw [← (hle RetMode.own).rets]
              exact bind_kH (fun y hy => hf st' y.1 t' ⟨par, y.2, fin⟩ [] hin' r hy) hr'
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
            have hr' : (if v = A 0 then
                  (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then
                  (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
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
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsf a x y =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | don x => exact hr
        | dox v n => exact hr
        | bom x => exact hr

/-- **What a block returns with the assertions, it returns without them**, under an oracle that answers what
every mode answers. -/
theorem execBlobH_le (hle : ∀ m, OracleSub (OR m) O) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat))
      (hin : List Hin) (r : Tone × σ),
      execBlobH lib OR s scry ret st regs t b params hin = some r →
      execBlob lib O s scry st regs t b params = some r := by
  refine execBlobH.fixpoint_induct lib OR s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r →
      execBlob lib O s scry st regs t b params = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr
    have hop := hopSubH (s := s) f (fun st regs t b params _ => execBlob lib O s scry st regs t b params) hf st regs t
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
          cases e : execPole lib (OR RetMode.own) scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            rw [execPole_sub (hle RetMode.own) lib scry st p regs t x e]
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ =>
              have hr' : (takeParts ((OR RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r := hr
              show (takeParts (O.rets st') p regs' rest).bind
                  (fun y => execBlob lib O s scry st' y.1 t' ⟨par, y.2, fin⟩ []) = some r
              rw [← (hle RetMode.own).rets]
              exact bind_kH (fun y hy => hf st' y.1 t' ⟨par, y.2, fin⟩ [] hin' r hy) hr'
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
            have hr' : (if v = A 0 then
                  (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then
                  (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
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
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsf a x y =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | don x =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | dox v n =>
          by_cases hh : hin = [] ∧ n = ret
          · obtain ⟨h1, h2⟩ := hh
            subst h2
            simp only [h1, and_self, ite_true] at hr; exact hr
          · simp only [hh, ite_false] at hr; cases hr
        | bom x => exact hr

variable {sane : Straight Map → Bool}

theorem execBlobC_sub (hle : ∀ m, OracleSub (OR m) (OR' m)) {st : σ} {regs : Map (Option Noun)} {t : Trace}
    {b : Blob} {params : List (Option Nat)} {ret : Rets} {r : Tone × σ}
    (h : execBlobC lib sane OR s scry ret st regs t b params = some r) :
    execBlobC lib sane OR' s scry ret st regs t b params = some r := by
  unfold execBlobC at h ⊢
  by_cases hs : sane s = true
  · rw [ite_eq_left hs] at h ⊢; exact execBlobH_sub hle _ _ _ _ _ _ _ _ h
  · rw [ite_eq_right hs] at h; cases h

theorem execBlobC_le (hle : ∀ m, OracleSub (OR m) O) {st : σ} {regs : Map (Option Noun)} {t : Trace}
    {b : Blob} {params : List (Option Nat)} {ret : Rets} {r : Tone × σ}
    (h : execBlobC lib sane OR s scry ret st regs t b params = some r) :
    execBlob lib O s scry st regs t b params = some r := by
  unfold execBlobC at h
  by_cases hs : sane s = true
  · rw [ite_eq_left hs] at h; exact execBlobH_le hle _ _ _ _ _ _ _ _ h
  · rw [ite_eq_right hs] at h; cases h

theorem execEntryH_sub (hle : ∀ m, OracleSub (OR m) (OR' m)) (st : σ) (c : Straight Map) (vals : List Noun)
    (t : Trace) (gul : Noun) (ret : Rets) (r : Tone × σ)
    (h : execEntryH lib sane OR st c vals t gul ret = some r) :
    execEntryH lib sane OR' st c vals t gul ret = some r := by
  simp only [execEntryH, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, execBlobC_sub hle h⟩

theorem execEntryH_le (hle : ∀ m, OracleSub (OR m) O) (st : σ) (c : Straight Map) (vals : List Noun)
    (t : Trace) (gul : Noun) (ret : Rets) (r : Tone × σ)
    (h : execEntryH lib sane OR st c vals t gul ret = some r) :
    execEntry lib O st c vals t gul = some r := by
  simp only [execEntryH, execEntry, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, execBlobC_le hle h⟩

theorem callBodyH_sub (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (hle : ∀ m, OracleSub (OR m) (OR' m)) {md : RetMode} {st : σ} {a : Bell}
    {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {r : Tone × σ}
    (h : callBodyH lib poke rets sane OR md st a m vals t gul = some r) :
    callBodyH lib poke rets sane OR' md st a m vals t gul = some r := by
  simp only [callBodyH, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st'⟩, hp, h1⟩ := h
  refine ⟨(p, st'), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only at h1 ⊢
    by_cases hn : c.nargs = vals.length
    · rw [ite_eq_left hn] at h1 ⊢
      simp only [Option.bind_eq_some_iff] at h1 ⊢
      obtain ⟨x, hx, h2⟩ := h1
      exact ⟨x, execEntryH_sub hle _ _ _ _ _ _ _ hx, h2⟩
    · rw [ite_eq_right hn] at h1
      cases h1
  | _ => cases h1

theorem callBodyH_le (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (hle : ∀ m, OracleSub (OR m) O) {md : RetMode} {st : σ} {a : Bell}
    {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {r : Tone × σ}
    (h : callBodyH lib poke rets sane OR md st a m vals t gul = some r) :
    callBody lib poke O st a m vals t gul = some r := by
  simp only [callBodyH, callBody, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st'⟩, hp, h1⟩ := h
  refine ⟨(p, st'), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only at h1
    by_cases hn : c.nargs = vals.length
    · rw [ite_eq_left hn] at h1
      simp only [Option.bind_eq_some_iff] at h1
      obtain ⟨x, hx, h2⟩ := h1
      have hx' := execEntryH_le hle _ _ _ _ _ _ _ hx
      by_cases hc : retStable rets md m a (retOf rets md m a b st') x = true
      · rw [ite_eq_left hc, Option.some.injEq] at h2; subst h2; exact hx'
      · rw [ite_eq_right hc] at h2; cases h2
    · rw [ite_eq_right hn] at h1
      cases h1
  | _ => cases h1

theorem topBodyH_sub (poke : σ → Ovum → Option (Prod Map × σ)) (hle : ∀ m, OracleSub (OR m) (OR' m))
    {k k' : Nat} (hk : k ≤ k') {st : σ} {u f gul : Noun} {r : Tone × σ}
    (h1 : topBodyH lib poke sane OR k st u f gul = some r) :
    topBodyH lib poke sane OR' k' st u f gul = some r := by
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

theorem topBodyH_le (poke : σ → Ovum → Option (Prod Map × σ)) (hle : ∀ m, OracleSub (OR m) O) {k : Nat}
    {st : σ} {u f gul : Noun} {r : Tone × σ}
    (h1 : topBodyH lib poke sane OR k st u f gul = some r) :
    topBody lib poke O k st u f gul = some r := by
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
            exact execBlobC_le hle h1
          · rw [ite_eq_right hpar] at h1
            cases h1
        · rw [ite_eq_right hn] at h1
          cases h1
      | _ => cases h1

/-- **One more level of calls.** -/
theorem interpH_succ (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) :
    ∀ k m, OracleSub (interpH lib poke rets sane k m) (interpH lib poke rets sane (k + 1) m)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ h => by simp [interpH] at h, fun _ _ _ _ _ h => by simp [interpH] at h, rfl⟩
  | k + 1, _ => by
    have ih := interpH_succ lib poke rets sane k
    exact ⟨fun st a m vals t gul r h => callBodyH_sub poke rets ih h,
      fun st u f gul r h => topBodyH_sub poke ih (Nat.le_succ k) h, rfl⟩

/-- **What the interpreter answers with `k` levels of calls it answers with more.** -/
theorem interpH_mono (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) {k k' : Nat} (h : k ≤ k') (m : RetMode) :
    OracleSub (interpH lib poke rets sane k m) (interpH lib poke rets sane k' m) := by
  induction h with
  | refl => exact OracleSub.refl _
  | step _ ih => exact ih.trans (interpH_succ lib poke rets sane _ m)

/-- **What the interpreter with the assertions answers, the interpreter
without them answers**, at every level of calls and in every mode. -/
theorem interpH_le (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) :
    ∀ k m, OracleSub (interpH lib poke rets sane k m) (interp lib poke rets k)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ h => by simp [interpH] at h, fun _ _ _ _ _ h => by simp [interpH] at h, rfl⟩
  | k + 1, _ => by
    have ih := interpH_le lib poke rets sane k
    exact ⟨fun st a m vals t gul r h => callBodyH_le poke rets ih h,
      fun st u f gul r h => topBodyH_le poke ih h, rfl⟩

theorem evalTopH_evalTop {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {st : σ}
    {u f gul : Noun} {ton : Tone} {st' : σ} (h : EvalTopH lib poke rets sane st u f gul ton st') :
    EvalTop lib poke rets st u f gul ton st' :=
  let ⟨k, hk⟩ := h; ⟨k, (interpH_le lib poke rets sane k _).nok _ _ _ _ _ hk⟩

/-- What `+eval-mook` returns over the interpreter with the assertions, it returns over the one without. -/
theorem evalMookH_evalMook {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets}
    {k : Nat} {st : σ} {ton : Tone} {r : Toon × σ}
    (h : evalMook lib (interpH lib poke rets sane k RetMode.answer) k st ton = some r) :
    evalMook lib (interp lib poke rets k) k st ton = some r := by
  cases ton with
  | zero p => exact h
  | one p => exact h
  | two tr =>
    simp only [evalMook, Option.map_eq_some_iff] at h ⊢
    obtain ⟨⟨out, st2⟩, h3, h4⟩ := h
    exact ⟨(out, st2), evalMookLoop_mono lib (interpH_le lib poke rets sane k _) (Nat.le_refl k) _ _ _ _ h3, h4⟩

theorem runIH_runI {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {st : σ}
    {u f gul : Noun} {toon : Toon} {st'' : σ} (h : RunIH lib poke rets sane st u f gul toon st'') :
    RunI lib poke rets st u f gul toon st'' := by
  obtain ⟨k, ton, st', h1, h2⟩ := h
  exact ⟨k, ton, st', (interpH_le lib poke rets sane k _).nok _ _ _ _ _ h1, evalMookH_evalMook h2⟩

/-! ## The converse, a premise of the assembly -/

/-- **No assertion fires on the code of the compiler**, on the states `R` (those the pill's core reaches):
what `+eval-top` returns without the assertions it returns with them, and the same for the run that
renders the trace.  The assertions are of four kinds.  `sane` is about the whole function that a poke
answers: its blocks have no cycle and write each register once, the arguments never.  `evalPair` is about
the path that runs: the hints pair up, and the clue registers of the dynamic hints hold values.  The shape
`ret` is about a caller and what returns to it: `%don` and a call by the whole subject return one noun,
`%dox` returns the parts its caller takes, through every chain of tail calls, and `rets.cache` keeps the
shape of a callee over its run.  `callBodyH` is about a call and its callee: the counts of arguments agree,
at a call of the code and at a `%meaf` frame. -/
structure ChecksPass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) (R : σ → Prop) : Prop where
  top : ∀ st u f gul ton st', R st → EvalTop lib poke rets st u f gul ton st' →
    EvalTopH lib poke rets sane st u f gul ton st'
  run : ∀ st u f gul toon st'', R st → RunI lib poke rets st u f gul toon st'' →
    RunIH lib poke rets sane st u f gul toon st''

end

end SkaModel
end Formalization
