import proofs.Sound.Interpreter.Checked
import proofs.Total.InterpKeeps

/-!
# The parts of `ChecksPass`

`ChecksPass` (`Checked.lean`) says that no assertion of the interpreter fires on the code of the compiler.  Here
it is cut into parts, one for each kind of assertion, so that each can be proved by itself:

* **`PairPass`** (hint pairing): what the interpreter without assertions returns, the interpreter returns that
  steps the open hints by `evalPairN` (`evalPair` without the reads of the clue registers) and asks for none open
  where an activation ends.  That interpreter is `interpG` at `evalPairN`, without the checks of the shape.
* **`CluePass`** (clue registers): what that interpreter returns, the interpreter returns that also reads the clue
  register of each `%hdp` and `%hde`: `interpG` at `evalPair`, without the checks of the shape.
* **`RetPass`** (the shape of a product): what that interpreter returns, the interpreter returns that also checks
  the shape a product comes in: `interpF`, which is `interpH` with no count of the arguments of a call, here with
  no check of the function.
* **`ArityPass`** (call-site arity): what that interpreter returns, the interpreter returns in which every call
  that the code makes passes as many arguments as its callee takes: `interpM`.  The one call that `interpM` does
  not count is the one that enters it from outside the code, which is the `%meaf` frame of `+eval-rend`.
* **`FramePass`** (frame count): what that interpreter returns, the interpreter returns that counts the arguments
  of a `%meaf` frame too: `interpH` with no check of the function.
* **`SaneCode`** (sane code): the code that a `%dire` or a `%full` poke answers with, at a state with `K`, passes
  the check `sane` of the whole function.  This part says nothing of a run.

**`checksPass_of_parts`**: the six give `ChecksPass`, where the two pokes keep `K` and the states `R` have it.
The step from `SaneCode` is `sanePass`: the check passes at every activation of a run from a state with `K`,
because every state of the run has `K` (`execBlobH_guard`: a run from a state with `K` asks its oracles at states
with `K` only).

`interpG` is `interpH` with the step of the hints as a parameter, a switch `rc` for the checks of the shape, no
check of the function and no count of the arguments; `interpF` and `interpM` are `interpH` with no count at any
call and at the entering call.  They are defined apart from `interpH` so that the links of the pill's Nock
(`proofs/Link/Interpreter`), which are about `interpH`, stay as they are; nothing is proved about them, since
they only name the middle of the chain.
-/

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- `+eval-pair` without the reads of the clue registers: the pairing alone. -/
def evalPairN (op : Pole) (hin : List Hin) : Option (List Hin) :=
  match op with
  | Pole.hsp n _ => some ((Hin.s, n) :: hin)
  | Pole.hdp n _ _ => some ((Hin.d, n) :: hin)
  | Pole.htp _ _ _ => some ((Hin.t, 0) :: hin)
  | Pole.hmp _ _ _ => some ((Hin.t, 0) :: hin)
  | Pole.hcp _ _ => some ((Hin.t, 0) :: hin)
  | Pole.hse n _ => closeHin Hin.s (some n) hin
  | Pole.hte => closeHin Hin.t none hin
  | Pole.hde n _ _ => closeHin Hin.d (some n) hin
  | _ => some hin

/-- The loop of `+eval-blob` with the step `pr` of the open hints and, where `rc` holds, the checks of the shape:
`execBlobH` is this at `evalPair` and `true`. -/
def execBlobG (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib) (OR : RetMode → Oracle σ) (s : Straight Map) (scry : Noun) (ret : Rets)
    (st : σ) (regs : Map (Option Noun)) (trace : Trace) (b : Blob) (params : List (Option Nat))
    (hin : List Hin) : Option (Tone × σ) :=
  if params ≠ [] ∨ b.par ≠ [] then
    (evalPass params b.par regs) >>= fun regs' =>
      execBlobG pr rc lib OR s scry ret st regs' trace { b with par := [] } [] hin
  else
  match b.body with
  | p :: rest =>
      (pr p hin regs) >>= fun hin' =>
      (execPole lib (OR RetMode.own) scry st p regs trace) >>= fun (ton, regs', trace', st') =>
        match ton with
        | Tone.zero _ => (takeParts ((OR RetMode.own).rets st') p regs' rest) >>= fun y =>
            execBlobG pr rc lib OR s scry ret st' y.1 trace' { b with body := y.2 } [] hin'
        | _ => some (ton, st')
  | [] =>
    match b.fin with
    | Termin.lti n r z o => (read r regs) >>= fun v =>
        let j := if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' j.args hin
    | Termin.clq r z o => (read r regs) >>= fun v =>
        let j := match v with | Noun.cell _ _ => z | Noun.atom _ => o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' j.args hin
    | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
        let j := if x = y then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' j.args hin
    | Termin.brn r z o => (read r regs) >>= fun v =>
        if v = A 0 then
          (HoonMap.get s.blocks z.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' z.args hin
        else if v = A 1 then
          (HoonMap.get s.blocks o.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' o.args hin
        else some (Tone.two trace, st)
    | Termin.brz r z o => (read r regs) >>= fun v =>
        let j := if v = A 0 then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' j.args hin
    | Termin.hop t =>
        (HoonMap.get s.blocks t.there) >>= fun b' => execBlobG pr rc lib OR s scry ret st regs trace b' t.args hin
    | Termin.jmp a v =>
        if hin = [] then
          (v.mapM (read · regs)) >>= fun vs => (OR (RetMode.caller ret)).call st a false vs trace scry
        else none
    | Termin.jmf a v _ =>
        if hin = [] then
          (v.mapM (read · regs)) >>= fun vs => (OR (RetMode.caller ret)).call st a false vs trace scry
        else none
    | Termin.jsp a r =>
        if hin = [] ∧ (rc = false ∨ ret = Rets.one) then
          (read r regs) >>= fun v => (OR RetMode.own).call st a true [v] trace scry
        else none
    | Termin.jsf a r _ =>
        if hin = [] ∧ (rc = false ∨ ret = Rets.one) then
          (read r regs) >>= fun v => (OR RetMode.own).call st a true [v] trace scry
        else none
    | Termin.don r =>
        if hin = [] ∧ (rc = false ∨ ret = Rets.one) then (read r regs) >>= fun v => some (Tone.zero v, st) else none
    | Termin.dox v n =>
        if hin = [] ∧ (rc = false ∨ n = ret) then
          (v.mapM (read · regs)) >>= fun vs => (n.box vs) >>= fun w => some (Tone.zero w, st)
        else none
    | Termin.bom _ => some (Tone.two trace, st)
partial_fixpoint

/-- `execEntryH` at the step `pr` and the switch `rc`, with no check of the function. -/
def execEntryG (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib)
    (OR : RetMode → Oracle σ) (st : σ)
    (c : Straight Map) (vals : List Noun) (trace : Trace) (scry : Noun) (ret : Rets) : Option (Tone × σ) :=
  (HoonMap.get c.blocks 0).bind fun b => execBlobG pr rc lib OR c scry ret st (regsOf vals) trace b [] []

/-- `callBodyH` at the step `pr` and the switch `rc`, with no check of the function. -/
def callBodyG (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (OR : RetMode → Oracle σ) (m : RetMode)
    (st : σ) (a : Bell) (mono : Bool) (vals : List Noun) (trace : Trace) (scry : Noun) :
    Option (Tone × σ) :=
  (poke st (Ovum.dire a mono)).bind fun (p, st') =>
    match p with
    | Prod.ir b c _ =>
      (execEntryG pr rc lib OR st' c vals trace scry (retOf rets m mono a b st')).bind fun x =>
        if rc = false ∨ retStable rets m mono a (retOf rets m mono a b st') x = true then some x else none
    | _ => none

/-- `topBodyH` at the step `pr` and the switch `rc`, with no check of the function. -/
def topBodyG (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) 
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
            if b.par = [] then execBlobG pr rc lib OR c scry Rets.one st' (regsOf [s]) [] b [] [] else none
        else none
      | _ => none

/-- The interpreter's own oracles at the step `pr` of the open hints and the switch `rc` of the checks of the
shape, with no check of the function. -/
def interpG (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    : Nat → RetMode → Oracle σ
  | 0, _ => ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none, rets⟩
  | k + 1, m => ⟨callBodyG pr rc lib poke rets (interpG pr rc lib poke rets k) m,
      topBodyG pr rc lib poke (interpG pr rc lib poke rets k) k, rets⟩

/-- `callBodyH` with no count of the arguments. -/
def callBodyF (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) (OR : RetMode → Oracle σ) (m : RetMode)
    (st : σ) (a : Bell) (mono : Bool) (vals : List Noun) (trace : Trace) (scry : Noun) :
    Option (Tone × σ) :=
  (poke st (Ovum.dire a mono)).bind fun (p, st') =>
    match p with
    | Prod.ir b c _ =>
      (execEntryH lib sane OR st' c vals trace scry (retOf rets m mono a b st')).bind fun x =>
        if retStable rets m mono a (retOf rets m mono a b st') x then some x else none
    | _ => none

/-- `interpH` with no count of the arguments at any call. -/
def interpF (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) : Nat → RetMode → Oracle σ
  | 0, _ => ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none, rets⟩
  | k + 1, m => ⟨callBodyF lib poke rets sane (interpF lib poke rets sane k) m,
      topBodyH lib poke sane (interpF lib poke rets sane k) k, rets⟩

/-- `interpH` with no count of the arguments at the call that enters it: the calls that the code makes, which
are asked of `interpH`, are counted.  `+eval-mook` enters by a call, for a `%meaf` frame; `+eval-top` enters by
`nok`, which is that of `interpH`. -/
def interpM (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) : Nat → RetMode → Oracle σ
  | 0, _ => ⟨fun _ _ _ _ _ _ => none, fun _ _ _ _ => none, rets⟩
  | k + 1, m => ⟨callBodyF lib poke rets sane (interpH lib poke rets sane k) m,
      topBodyH lib poke sane (interpH lib poke rets sane k) k, rets⟩

/-! ## A step of the chain -/

/-- What `+eval-top` returns over the oracles `I`. -/
def TopOf (I : Nat → RetMode → Oracle σ) (st : σ) (s f gul : Noun) (ton : Tone) (st' : σ) : Prop :=
  ∃ k, (I k RetMode.own).nok st s f gul = some (ton, st')

/-- What `+eval-top` and then `+eval-mook` return over the oracles `I`. -/
def RunOf (lib : Lib) (I : Nat → RetMode → Oracle σ) (st : σ) (s f gul : Noun) (toon : Toon) (st'' : σ) : Prop :=
  ∃ k ton st', (I k RetMode.own).nok st s f gul = some (ton, st') ∧
    evalMook lib (I k RetMode.answer) k st' ton = some (toon, st'')

/-- **From the states `R`, what the interpreter over `I` returns, the interpreter over `J` returns.** -/
structure Pass (lib : Lib) (R : σ → Prop) (I J : Nat → RetMode → Oracle σ) : Prop where
  top : ∀ st u f gul ton st', R st → TopOf I st u f gul ton st' → TopOf J st u f gul ton st'
  run : ∀ st u f gul toon st'', R st → RunOf lib I st u f gul toon st'' → RunOf lib J st u f gul toon st''

theorem Pass.trans {lib : Lib} {R : σ → Prop} {I J L : Nat → RetMode → Oracle σ} (h1 : Pass lib R I J)
    (h2 : Pass lib R J L) : Pass lib R I L :=
  ⟨fun st u f gul ton st' hR h => h2.top st u f gul ton st' hR (h1.top st u f gul ton st' hR h),
   fun st u f gul toon st'' hR h => h2.run st u f gul toon st'' hR (h1.run st u f gul toon st'' hR h)⟩

/-- **Hint pairing**: on the path that runs, every epilogue closes the innermost open prologue of its kind and
tag, and no hint is open where an activation ends. -/
def PairPass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (R : σ → Prop) : Prop :=
  Pass lib R (fun k _ => interp lib poke rets k)
    (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets)

/-- **Clue registers**: on the path that runs, the clue register of each `%hdp`, `%hde` and `%htp` holds a
value. -/
def CluePass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (R : σ → Prop) : Prop :=
  Pass lib R (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets)
    (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets)

/-- **The shape of a product**: on the path that runs, `%don` and a call by the whole subject return one noun,
`%dox` returns the parts its caller takes, through every chain of tail calls, and `rets.cache` keeps the shape of
a callee over its run. -/
def RetPass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (R : σ → Prop) : Prop :=
  Pass lib R (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets)
    (interpF lib poke rets (fun _ => true))

/-- **Call-site arity**: on the path that runs, every call of the code (`%cal`, `%jmp`, `%csl`, `%jsp` and their
kin) passes as many arguments as the code of its callee takes. -/
def ArityPass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (R : σ → Prop) : Prop :=
  Pass lib R (interpF lib poke rets (fun _ => true)) (interpM lib poke rets (fun _ => true))

/-- **Frame count**: a `%meaf` frame of a trace that `+eval-mook` renders holds as many arguments as the code of
its bell takes. -/
def FramePass (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (R : σ → Prop) : Prop :=
  Pass lib R (interpM lib poke rets (fun _ => true)) (interpH lib poke rets (fun _ => true))

/-- **Sane code**: the code that a `%dire` or a `%full` poke answers with, at a state with `K`, passes the check
`sane` of the whole function. -/
structure SaneCode (poke : σ → Ovum → Option (Prod Map × σ)) (sane : Straight Map → Bool) (K : σ → Prop) :
    Prop where
  dire : ∀ st a m b c n st', K st → poke st (Ovum.dire a m) = some (Prod.ir b c n, st') → sane c = true
  full : ∀ st s f b c n st', K st → poke st (Ovum.full s f) = some (Prod.ir b c n, st') → sane c = true

/-! ## A run from a state with `K` asks its oracles at states with `K` -/

open Classical in
/-- The oracle `O`, answering at the states with `K` only. -/
noncomputable def guardO (K : σ → Prop) (O : Oracle σ) : Oracle σ :=
  ⟨fun st a m vals t gul => if K st then O.call st a m vals t gul else none,
   fun st u f gul => if K st then O.nok st u f gul else none, O.rets⟩

/-- The oracles `OR`, each answering at the states with `K` only. -/
noncomputable def guardF (K : σ → Prop) (OR : RetMode → Oracle σ) : RetMode → Oracle σ :=
  fun m => guardO K (OR m)

variable {K : σ → Prop} {O : Oracle σ}

theorem guardO_call {st : σ} (hK : K st) (a : Bell) (m : Bool) (vals : List Noun) (t : Trace) (gul : Noun) :
    (guardO K O).call st a m vals t gul = O.call st a m vals t gul :=
  ite_eq_left hK

theorem guardO_nok {st : σ} (hK : K st) (u f gul : Noun) : (guardO K O).nok st u f gul = O.nok st u f gul :=
  ite_eq_left hK

private theorem bind_le' {α β : Type} {o o' : Option α} {k : α → Option β} {x : β}
    (ho : ∀ r, o = some r → o' = some r) (h : o.bind k = some x) : o'.bind k = some x := by
  cases o with
  | none => cases h
  | some r => rw [ho r rfl]; exact h

private theorem bind_k' {α β : Type} {o : Option α} {k k' : α → Option β} {x : β}
    (hk : ∀ r, k r = some x → k' r = some x) (h : o.bind k = some x) : o.bind k' = some x := by
  cases o with
  | none => cases h
  | some r => exact hk r h

/-- One op under an oracle that answers what `O` answers at the state of the op. -/
theorem execPole_at {O' : Oracle σ} (lib : Lib) (scry : Noun) (st : σ)
    (hc : ∀ a m vals t r, O.call st a m vals t scry = some r → O'.call st a m vals t scry = some r)
    (hn : ∀ u f r, O.nok st u f scry = some r → O'.nok st u f scry = some r) (p : Pole)
    (regs : Map (Option Noun)) (tr : Trace) (x : Tone × Map (Option Noun) × Trace × σ)
    (h : execPole lib O scry st p regs tr = some x) : execPole lib O' scry st p regs tr = some x := by
  cases p with
  | nok u f d =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vu => bind_k' (fun vf => bind_le' (hn vu vf))) h
  | cal a v d =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vs => bind_le' (hc a false vs tr)) h
  | caf a v d n =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vs => bind_le' (hc a false vs tr)) h
  | cam a v d k =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vs => bind_le' (hc a false vs tr)) h
  | csl a s d =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vs => bind_le' (hc a true [vs] tr)) h
  | csf a s d n =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vs => bind_le' (hc a true [vs] tr)) h
  | csm a s d k =>
    simp only [execPole] at h ⊢
    exact bind_k' (fun vs => bind_le' (hc a true [vs] tr)) h
  | _ => exact h

variable {lib : Lib} {s : Straight Map} {scry : Noun} {OR : RetMode → Oracle σ}

/-- **A block that runs from a state with `K`, under oracles that keep `K`, asks them at states with `K`
only**: it returns the same under the oracles that answer at those states only. -/
theorem execBlobH_guard (hO : ∀ m, OracleKeeps K (OR m)) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat))
      (hin : List Hin) (r : Tone × σ),
      execBlobH lib OR s scry ret st regs t b params hin = some r → K st →
      execBlobH lib (guardF K OR) s scry ret st regs t b params hin = some r := by
  refine execBlobH.fixpoint_induct lib OR s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r → K st →
      execBlobH lib (guardF K OR) s scry ret st regs t b params hin = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr hK
    have hop : ∀ (j : Jmp),
        (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args hin) = some r →
        (HoonMap.get s.blocks j.there >>= fun b' =>
          execBlobH lib (guardF K OR) s scry ret st regs t b' j.args hin) = some r := by
      intro j h
      cases e : HoonMap.get s.blocks j.there with
      | none => rw [e] at h; cases h
      | some b' =>
        rw [e] at h
        exact hf st regs t b' j.args hin r h hK
    obtain ⟨par, body, fin⟩ := b
    rw [execBlobH]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr hK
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
            rw [show execPole lib (guardF K OR RetMode.own) scry st p regs t = some x from
              execPole_at lib scry st (fun a m vals t r h => (guardO_call hK a m vals t scry).trans h)
                (fun u f r h => (guardO_nok hK u f scry).trans h) p regs t x e]
            have hK' : K x.2.2.2 := execPole_state K hK
              (fun a m vs t ton st' h => (hO RetMode.own).call _ _ _ _ _ _ _ _ hK h)
              (fun u f ton st' h => (hO RetMode.own).nok _ _ _ _ _ _ hK h) e
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ =>
              have hr' : (takeParts ((OR RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r := hr
              show (takeParts ((OR RetMode.own).rets st') p regs' rest).bind
                  (fun y => execBlobH lib (guardF K OR) s scry ret st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r
              exact bind_k' (fun y hy => hf st' y.1 t' ⟨par, y.2, fin⟩ [] hin' r hy hK') hr'
            | one _ => exact hr
            | two _ => exact hr
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop _ hr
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
              exact hop z hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop o hr'
              · rw [ite_eq_right c1] at hr' ⊢
                exact hr'
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hr
        | hop j => exact hop j hr
        | jmp a v =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (guardO_call hK _ _ _ _ _).trans hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (guardO_call hK _ _ _ _ _).trans hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (guardO_call hK _ _ _ _ _).trans hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsf a x y =>
          by_cases hh : hin = [] ∧ ret = Rets.one
          · simp only [hh, and_self, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (guardO_call hK _ _ _ _ _).trans hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | don x => exact hr
        | dox v n => exact hr
        | bom x => exact hr

/-- One frame of `+eval-mook` from a state with `K`: the same under the oracle that answers at such states only,
and the state it leaves has `K`. -/
theorem evalRend_guard (lib : Lib) (hO : OracleKeeps K O) {k : Nat} {st : σ} {fr : Frame} {r : Noun × σ}
    (hK : K st) (h : evalRend lib O k st fr = some r) : evalRend lib (guardO K O) k st fr = some r ∧ K r.2 := by
  unfold evalRend at h ⊢
  by_cases h1 : fr.1 = Tag.meac
  · rw [ite_eq_left h1] at h ⊢
    cases h
    exact ⟨rfl, hK⟩
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : fr.1 = Tag.meaf
    · rw [ite_eq_left h2] at h ⊢
      cases hd : fr.2 with
      | atom a => rw [hd] at h; cases h
      | cell hh tl =>
        rw [hd] at h
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, a, ha, ⟨ton, st'⟩, hc, h⟩ := h
        have hK' : K st' := hO.call _ _ _ _ _ _ _ _ hK hc
        refine ⟨⟨vs, hvs, a, ha, (ton, st'), by rw [guardO_call hK]; exact hc, h⟩, ?_⟩
        cases ton <;> simp only [Option.some.injEq] at h <;> subst h <;> exact hK'
    · rw [ite_eq_right h2] at h ⊢
      obtain ⟨tank, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by rw [ht]; rfl, hK⟩

/-- The loop of `+eval-mook` from a state with `K`: the same under the oracle that answers at such states
only. -/
theorem evalMookLoop_guard (lib : Lib) (hO : OracleKeeps K O) {k : Nat} :
    ∀ (frs : List Frame) (st : σ) (out : List Noun) (r : List Noun × σ), K st →
      evalMookLoop lib O k st frs out = some r → evalMookLoop lib (guardO K O) k st frs out = some r
  | [], _, _, _, _, h => h
  | fr :: rest, st, out, r, hK, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨tank, st'⟩, hr, h⟩ := h
    obtain ⟨h1, h2⟩ := evalRend_guard lib hO hK hr
    exact ⟨(tank, st'), h1, evalMookLoop_guard lib hO rest st' _ r h2 h⟩

/-! ## From `SaneCode` to a step of the chain -/

variable {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {sane : Straight Map → Bool}

/-- The interpreter with assertions keeps what its two pokes keep. -/
theorem interpH_keepsK (lib : Lib) (hP : PokeKeeps poke K) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) (k : Nat) (m : RetMode) : OracleKeeps K (interpH lib poke rets sane k m) :=
  ⟨fun _ _ _ _ _ _ _ _ hI h => (interp_keeps lib hP k).call _ _ _ _ _ _ _ _ hI
      ((interpH_le lib poke rets sane k m).call _ _ _ _ _ _ _ h),
   fun _ _ _ _ _ _ hI h => (interp_keeps lib hP k).nok _ _ _ _ _ _ hI
      ((interpH_le lib poke rets sane k m).nok _ _ _ _ _ h)⟩

/-- **The check of the function passes at every activation of a run from a state with `K`**: what the
interpreter without that check answers at such a state, the interpreter with it answers. -/
theorem sane_sub (lib : Lib) (hP : PokeKeeps poke K) (hs : SaneCode poke sane K) :
    ∀ k m, OracleSub (guardF K (interpH lib poke rets (fun _ => true) k) m) (interpH lib poke rets sane k m)
  | 0, _ => ⟨fun st a m vals t gul r h => by
            by_cases hK : K st
            · rw [show (guardF K (interpH lib poke rets (fun _ => true) 0) _).call st a m vals t gul = _ from
                guardO_call hK a m vals t gul] at h
              simp [interpH] at h
            · simp [guardF, guardO, hK] at h,
          fun st u f gul r h => by
            by_cases hK : K st
            · rw [show (guardF K (interpH lib poke rets (fun _ => true) 0) _).nok st u f gul = _ from
                guardO_nok hK u f gul] at h
              simp [interpH] at h
            · simp [guardF, guardO, hK] at h, rfl⟩
  | k + 1, md => by
    have ih := sane_sub lib hP hs k
    have hO := interpH_keepsK lib hP rets (fun _ => true) k
    have blob : ∀ (c : Straight Map) (scry : Noun) (ret : Rets) (st : σ) (regs : Map (Option Noun)) (t : Trace)
        (b : Blob) (r : Tone × σ), K st → sane c = true →
        execBlobC lib (fun _ => true) (interpH lib poke rets (fun _ => true) k) c scry ret st regs t b [] = some r →
        execBlobC lib sane (interpH lib poke rets sane k) c scry ret st regs t b [] = some r := by
      intro c scry ret st regs t b r hK hc h
      simp only [execBlobC, ite_true] at h
      simp only [execBlobC, hc, ite_true]
      exact execBlobH_sub ih ret _ _ _ _ _ _ _ (execBlobH_guard hO ret _ _ _ _ _ _ _ h hK)
    refine ⟨fun st a m vals t gul r h => ?_, fun st u f gul r h => ?_, rfl⟩
    · by_cases hK : K st
      · rw [show (guardF K (interpH lib poke rets (fun _ => true) (k + 1)) md).call st a m vals t gul = _ from
          guardO_call hK a m vals t gul] at h
        simp only [interpH, callBodyH, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨⟨p, st1⟩, hp, h⟩ := h
        refine ⟨(p, st1), hp, ?_⟩
        cases p with
        | ir b c n =>
          simp only at h ⊢
          by_cases hn : c.nargs = vals.length
          · rw [ite_eq_left hn] at h ⊢
            simp only [Option.bind_eq_some_iff] at h ⊢
            obtain ⟨x, hx, h2⟩ := h
            refine ⟨x, ?_, h2⟩
            simp only [execEntryH, Option.bind_eq_some_iff] at hx ⊢
            obtain ⟨b0, hb0, hx⟩ := hx
            exact ⟨b0, hb0, blob c gul _ st1 _ _ b0 x (hP.dire _ _ _ _ _ hK hp) (hs.dire _ _ _ _ _ _ _ hK hp) hx⟩
          · rw [ite_eq_right hn] at h
            cases h
        | _ => exact h
      · simp [guardF, guardO, hK] at h
    · by_cases hK : K st
      · rw [show (guardF K (interpH lib poke rets (fun _ => true) (k + 1)) md).nok st u f gul = _ from
          guardO_nok hK u f gul] at h
        simp only [interpH, topBodyH] at h ⊢
        cases f with
        | atom a => exact h
        | cell f1 f2 =>
          simp only at h ⊢
          by_cases hb : isBare (Noun.cell f1 f2)
          · rw [ite_eq_left hb] at h ⊢
            exact h
          · rw [ite_eq_right hb] at h ⊢
            simp only [Option.bind_eq_some_iff] at h ⊢
            obtain ⟨⟨p, st1⟩, hp, h⟩ := h
            refine ⟨(p, st1), hp, ?_⟩
            cases p with
            | ir b c n =>
              simp only at h ⊢
              by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
              · rw [ite_eq_left hn] at h ⊢
                simp only [Option.bind_eq_some_iff] at h ⊢
                obtain ⟨b0, hb0, h⟩ := h
                refine ⟨b0, hb0, ?_⟩
                by_cases hq : b0.par = []
                · rw [ite_eq_left hq] at h ⊢
                  exact blob c gul _ st1 _ _ b0 r (hP.full _ _ _ _ _ hK hp) (hs.full _ _ _ _ _ _ _ hK hp) h
                · rw [ite_eq_right hq] at h
                  cases h
              · rw [ite_eq_right hn] at h
                cases h
            | _ => exact h
      · simp [guardF, guardO, hK] at h

/-- **Sane code as a step of the chain.** -/
theorem sanePass (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hs : SaneCode poke sane K) :
    Pass lib R (interpH lib poke rets (fun _ => true)) (interpH lib poke rets sane) := by
  refine ⟨fun st u f gul ton st' hr ⟨k, hk⟩ => ⟨k, ?_⟩, fun st u f gul toon st'' hr ⟨k, ton, st', h1, h2⟩ => ?_⟩
  · exact (sane_sub lib hP hs k _).nok _ _ _ _ _ ((guardO_nok (hR st hr) _ _ _).trans hk)
  · have hO := interpH_keepsK lib hP rets (fun _ => true) k
    have hK' : K st' := (hO _).nok _ _ _ _ _ _ (hR st hr) h1
    refine ⟨k, ton, st', (sane_sub lib hP hs k _).nok _ _ _ _ _ ((guardO_nok (hR st hr) _ _ _).trans h1), ?_⟩
    cases ton with
    | zero p => exact h2
    | one p => exact h2
    | two tr =>
      simp only [evalMook, Option.map_eq_some_iff] at h2 ⊢
      obtain ⟨⟨out, st2⟩, h3, h4⟩ := h2
      exact ⟨(out, st2), evalMookLoop_mono lib (sane_sub lib hP hs k RetMode.answer) (Nat.le_refl k) _ _ _ _
        (evalMookLoop_guard lib (hO _) _ _ _ _ hK' h3), h4⟩

/-- **Every state that the model reaches has the invariant that the pokes keep.** -/
theorem reachI_keeps (lib : Lib) (hP : PokeKeeps poke K)
    (hfast : ∀ st r q p st', K st → poke st (Ovum.fast r q) = some (p, st') → K st') {st0 : σ} (h0 : K st0) :
    ∀ st, ReachI lib poke rets st0 st → K st := by
  intro st h
  induction h with
  | start => exact h0
  | full _ e ih => exact hP.full _ _ _ _ _ ih e
  | fast _ e ih => exact hfast _ _ _ _ _ ih e
  | top _ e ih =>
    obtain ⟨k, hk⟩ := e
    exact (interp_keeps lib hP k).nok _ _ _ _ _ _ ih hk
  | mook _ e ih => exact evalMook_keeps lib hP ih e

/-- **`ChecksPass` from its parts**: hint pairing, clue registers, the shape of a product, call-site arity,
frame count, sane code. -/
theorem checksPass_of_parts (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hp : PairPass lib poke rets R) (hc : CluePass lib poke rets R) (hr : RetPass lib poke rets R)
    (ha : ArityPass lib poke rets R) (hf : FramePass lib poke rets R)
    (hs : SaneCode poke sane K) : ChecksPass lib poke rets sane R :=
  let h := ((((Pass.trans hp hc).trans hr).trans ha).trans hf).trans (sanePass lib hP hR hs)
  ⟨fun st u f gul ton st' hr e => h.top st u f gul ton st' hr e,
   fun st u f gul toon st'' hr e => h.run st u f gul toon st'' hr e⟩

end

end SkaModel
end Formalization
