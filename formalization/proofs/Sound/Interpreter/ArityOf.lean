import proofs.Sound.Interpreter.ChecksParts
import proofs.Sound.Interpreter.Parts

/-!
# Call-site arity, from a statement about the code of the pokes

`ArityPass` (`ChecksParts.lean`) is about a run: the interpreter that counts the arguments at every call of the
code returns what the interpreter without the counts returns.  This file proves it from `ArityCode`, a statement
about the code that the pokes answer with, with no run in it.

`ArityCode poke K Fit Cnt`, for a predicate `K` of the states that the pokes keep, a predicate `Fit st c`, "at the
state `st` every call by arguments of the code `c` passes as many registers as its callee takes", and a predicate
`Cnt st a n`, "at the state `st` the code of the bell `a` by arguments takes `n` arguments":

* `fit`, `cnt`: the two pokes keep `Fit st c` and `Cnt st a n`;
* `ask`: at a state with `Cnt st a n` the code that `%dire a |` answers with takes `n` arguments;
* `site`: in a block of code with `Fit st c`, every op that passes a list of registers to a bell (`%cal`, `%caf`,
  `%cam`, and `%hmp`, whose frame `+eval-rend` calls) and every tail call by arguments (`%jmp`, `%jmf`) has `Cnt`
  of its bell at the length of the list;
* `nary`, `mono`, `full`: the code that the pokes answer with has `Fit` behind the poke, and the code that
  `%dire a &` answers with takes one argument.

**`arityPass_of_code`**: `ArityCode` gives `ArityPass`.  The induction is on the levels of calls (`aritySim`) and,
inside one activation, on the loop of `+eval-blob` (`execBlobH_arity`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- **What an op that passes a list of registers to a bell needs**: `P` of the bell and the length of the list. -/
def PoleCnt (P : Bell → Nat → Prop) : Pole → Prop
  | Pole.hmp a v _ => P a v.length
  | Pole.cal a v _ => P a v.length
  | Pole.caf a v _ _ => P a v.length
  | Pole.cam a v _ _ => P a v.length
  | _ => True

/-- **What a tail call by arguments needs**: `P` of the bell and the length of the list. -/
def FinCnt (P : Bell → Nat → Prop) : Termin → Prop
  | Termin.jmp a v => P a v.length
  | Termin.jmf a v _ => P a v.length
  | _ => True

/-- **Every call of the code that the pokes answer with passes as many arguments as its callee takes**, as a
statement with no run in it. -/
structure ArityCode (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) (Fit : σ → Straight Map → Prop)
    (Cnt : σ → Bell → Nat → Prop) : Prop where
  fit : ∀ c, PokeKeeps poke (fun st => K st ∧ Fit st c)
  cnt : ∀ a n, PokeKeeps poke (fun st => K st ∧ Cnt st a n)
  ask : ∀ st a n b c m st', K st → Cnt st a n → poke st (Ovum.dire a false) = some (Prod.ir b c m, st') →
    c.nargs = n
  site : ∀ st c o b, K st → Fit st c → HoonMap.get c.blocks o = some b →
    (∀ p, p ∈ b.body → PoleCnt (Cnt st) p) ∧ FinCnt (Cnt st) b.fin
  nary : ∀ st a b c n st', K st → poke st (Ovum.dire a false) = some (Prod.ir b c n, st') → Fit st' c
  mono : ∀ st a b c n st', K st → poke st (Ovum.dire a true) = some (Prod.ir b c n, st') →
    c.nargs = 1 ∧ Fit st' c
  full : ∀ st s f b c n st', K st → poke st (Ovum.full s f) = some (Prod.ir b c n, st') → Fit st' c

/-- The code that `%dire a mono` answers with at the state `st` takes `n` arguments. -/
def CountAt (poke : σ → Ovum → Option (Prod Map × σ)) (st : σ) (a : Bell) (mono : Bool) (n : Nat) : Prop :=
  ∀ b c m st', poke st (Ovum.dire a mono) = some (Prod.ir b c m, st') → c.nargs = n

/-- A list of registers that is read whole gives as many nouns. -/
theorem mapM_some_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some b =>
      rw [hfa] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h
        cases h
        simp [mapM_some_length hl]

variable {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {K : σ → Prop}
  {Fit : σ → Straight Map → Prop} {Cnt : σ → Bell → Nat → Prop} {lib : Lib} {sane : Straight Map → Bool}

/-! ## The interpreters without the count keep what the pokes keep -/

/-- A call without the count of the arguments is a call of the plain interpreter. -/
theorem callBodyF_le {OR : RetMode → Oracle σ} {O : Oracle σ} (poke : σ → Ovum → Option (Prod Map × σ))
    (rets : σ → Bell → Option Rets) (hle : ∀ m, OracleSub (OR m) O) {md : RetMode} {st : σ} {a : Bell}
    {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {r : Tone × σ}
    (h : callBodyF lib poke rets sane OR md st a m vals t gul = some r) :
    callBody lib poke O st a m vals t gul = some r := by
  simp only [callBodyF, callBody, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st'⟩, hp, h1⟩ := h
  refine ⟨(p, st'), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only [Option.bind_eq_some_iff] at h1
    obtain ⟨x, hx, h2⟩ := h1
    have hx' := execEntryH_le hle _ _ _ _ _ _ _ hx
    by_cases hc : retStable rets md m a (retOf rets md m a b st') x = true
    · rw [ite_eq_left hc, Option.some.injEq] at h2; subst h2; exact hx'
    · rw [ite_eq_right hc] at h2; cases h2
  | _ => cases h1

/-- What the interpreter without the counts answers, the plain interpreter answers. -/
theorem interpF_le (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) :
    ∀ k m, OracleSub (interpF lib poke rets sane k m) (interp lib poke rets k)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ h => by simp [interpF] at h, fun _ _ _ _ _ h => by simp [interpF] at h, rfl⟩
  | k + 1, _ => by
    have ih := interpF_le lib poke rets sane k
    exact ⟨fun st a m vals t gul r h => callBodyF_le poke rets ih h,
      fun st u f gul r h => topBodyH_le poke ih h, rfl⟩

/-- What the interpreter without the count at the call that enters it answers, the plain interpreter answers. -/
theorem interpM_le (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (sane : Straight Map → Bool) :
    ∀ k m, OracleSub (interpM lib poke rets sane k m) (interp lib poke rets k)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ h => by simp [interpM] at h, fun _ _ _ _ _ h => by simp [interpM] at h, rfl⟩
  | k + 1, _ => by
    have ih := interpH_le lib poke rets sane k
    exact ⟨fun st a m vals t gul r h => callBodyF_le poke rets ih h,
      fun st u f gul r h => topBodyH_le poke ih h, rfl⟩

/-- An oracle under the plain interpreter keeps what the two pokes keep. -/
theorem oracleKeeps_of_le {O : Oracle σ} {k : Nat} (lib : Lib) (hP : PokeKeeps poke K)
    (hle : OracleSub O (interp lib poke rets k)) : OracleKeeps K O :=
  ⟨fun _ _ _ _ _ _ _ _ hI h => (interp_keeps lib hP k).call _ _ _ _ _ _ _ _ hI (hle.call _ _ _ _ _ _ _ h),
   fun _ _ _ _ _ _ hI h => (interp_keeps lib hP k).nok _ _ _ _ _ _ hI (hle.nok _ _ _ _ _ h)⟩

/-! ## One activation -/

/-- A call that passes the count of its callee: the call with the count returns what the call without it
returns. -/
theorem callBodyH_of_F {OR : RetMode → Oracle σ} {m : RetMode} {st : σ} {a : Bell} {mono : Bool}
    {vals : List Noun} {t : Trace} {gul : Noun} {x : Tone × σ} (hc : CountAt poke st a mono vals.length)
    (h : callBodyF lib poke rets sane OR m st a mono vals t gul = some x) :
    callBodyH lib poke rets sane OR m st a mono vals t gul = some x := by
  simp only [callBodyF, callBodyH, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st1⟩, hp, h⟩ := h
  refine ⟨(p, st1), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only at h ⊢
    rw [ite_eq_left (hc b c n st1 hp)]
    exact h
  | _ => cases h

/-- What the oracles `G` answer from a state with `K` at a call that passes the count of its callee, the oracles
`F` answer. -/
structure ArSim (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) (G F : RetMode → Oracle σ) : Prop where
  call : ∀ m st a mono vals t gul x, K st → CountAt poke st a mono vals.length →
    (G m).call st a mono vals t gul = some x → (F m).call st a mono vals t gul = some x
  nok : ∀ m st u f gul x, K st → (G m).nok st u f gul = some x → (F m).nok st u f gul = some x

/-- **One op**, which passes the count of its callee if it is a call. -/
theorem execPole_arity (hC : ArityCode poke K Fit Cnt) {G F : RetMode → Oracle σ} (hS : ArSim poke K G F)
    {scry : Noun} {st : σ} {p : Pole} {regs : Map (Option Noun)} {t : Trace}
    {x : Tone × Map (Option Noun) × Trace × σ} (hK : K st) (hp : PoleCnt (Cnt st) p)
    (h : execPole lib (G RetMode.own) scry st p regs t = some x) :
    execPole lib (F RetMode.own) scry st p regs t = some x := by
  have hm : ∀ a, CountAt poke st a true 1 := fun a b c n st' e => (hC.mono st a b c n st' hK e).1
  cases p with
  | nok u f d =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vu, hu, vf, hf, y, hn, h⟩ := h
    exact ⟨vu, hu, vf, hf, y, hS.nok RetMode.own st vu vf scry y hK hn, h⟩
  | cal a v d =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, y, hc, h⟩ := h
    exact ⟨vs, hvs, y, hS.call RetMode.own st a false vs t scry y hK
      (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hp e) hc, h⟩
  | caf a v d n =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, y, hc, h⟩ := h
    exact ⟨vs, hvs, y, hS.call RetMode.own st a false vs t scry y hK
      (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hp e) hc, h⟩
  | cam a v d k =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, y, hc, h⟩ := h
    exact ⟨vs, hvs, y, hS.call RetMode.own st a false vs t scry y hK
      (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hp e) hc, h⟩
  | csl a s d =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, y, hc, h⟩ := h
    exact ⟨vs, hvs, y, hS.call RetMode.own st a true [vs] t scry y hK (hm a) hc, h⟩
  | csf a s d n =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, y, hc, h⟩ := h
    exact ⟨vs, hvs, y, hS.call RetMode.own st a true [vs] t scry y hK (hm a) hc, h⟩
  | csm a s d k =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, y, hc, h⟩ := h
    exact ⟨vs, hvs, y, hS.call RetMode.own st a true [vs] t scry y hK (hm a) hc, h⟩
  | _ => exact h

/-- **One activation**: the loop of `+eval-blob` under oracles without the counts, from a state with `K` on code
with `Fit`, returns what the loop under the oracles with the counts returns.  The block that runs has the
terminator of a block of the code and ops of its body. -/
theorem execBlobH_arity (hC : ArityCode poke K Fit Cnt) {G F : RetMode → Oracle σ} (hS : ArSim poke K G F)
    (hFK : ∀ c, OracleKeeps (fun st => K st ∧ Fit st c) (F RetMode.own))
    (hrG : (G RetMode.own).rets = (F RetMode.own).rets) (s : Straight Map) (scry : Noun) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (hin : List Hin)
      (r : Tone × σ),
      execBlobH lib G s scry ret st regs t b params hin = some r → K st → Fit st s →
      (∃ o b0, HoonMap.get s.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      execBlobH lib F s scry ret st regs t b params hin = some r := by
  refine execBlobH.fixpoint_induct lib G s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r → K st → Fit st s →
      (∃ o b0, HoonMap.get s.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      execBlobH lib F s scry ret st regs t b params hin = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr hK hF hb
    have hm : ∀ a, CountAt poke st a true 1 := fun a b c n st' e => (hC.mono st a b c n st' hK e).1
    have hop : ∀ (j : Jmp),
        (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args hin) = some r →
        (HoonMap.get s.blocks j.there >>= fun b' => execBlobH lib F s scry ret st regs t b' j.args hin) =
          some r := by
      intro j h
      cases e : HoonMap.get s.blocks j.there with
      | none => rw [e] at h; cases h
      | some b' =>
        rw [e] at h
        exact hf st regs t b' j.args hin r h hK hF ⟨_, b', e, rfl, fun _ h => h⟩
    obtain ⟨par, body, fin⟩ := b
    rw [execBlobH]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr hK hF hb
    · simp only [hp, ite_false] at hr ⊢
      obtain ⟨o0, b0, hb0, hfin, hbody⟩ := hb
      have hsite := hC.site st s o0 b0 hK hF hb0
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e0 : evalPair p hin regs with
        | none => rw [e0] at hr; cases hr
        | some hin' =>
          rw [e0] at hr
          cases e : execPole lib (G RetMode.own) scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            have eF : execPole lib (F RetMode.own) scry st p regs t = some x :=
              execPole_arity hC hS hK (hsite.1 p (hbody p (List.mem_cons_self ..))) e
            rw [eF]
            have hk : K x.2.2.2 ∧ Fit x.2.2.2 s :=
              execPole_state (fun s' => K s' ∧ Fit s' s) ⟨hK, hF⟩
                (fun a m vs t ton st' h => (hFK s).call _ _ _ _ _ _ _ _ ⟨hK, hF⟩ h)
                (fun u f ton st' h => (hFK s).nok _ _ _ _ _ _ ⟨hK, hF⟩ h) eF
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ =>
              have hr' : (takeParts ((G RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r := hr
              rw [hrG] at hr'
              show (takeParts ((F RetMode.own).rets st') p regs' rest).bind
                  (fun y => execBlobH lib F s scry ret st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r
              cases ey : takeParts ((F RetMode.own).rets st') p regs' rest with
              | none => rw [ey] at hr'; cases hr'
              | some y =>
                rw [ey] at hr'
                exact hf st' y.1 t' ⟨par, y.2, fin⟩ [] hin' r hr' hk.1 hk.2
                  ⟨o0, b0, hb0, hfin,
                    fun q hq => hbody q (List.mem_cons_of_mem _ ((takeParts_suffix ey).subset hq))⟩
            | one v => exact hr
            | two v => exact hr
      | nil =>
        simp only at hr ⊢
        have hff := hsite.2
        rw [show b0.fin = fin from hfin] at hff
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
            exact ⟨vs, hvs, hS.call (RetMode.caller ret) st a false vs t scry r hK
              (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hff e) hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hS.call (RetMode.caller ret) st a false vs t scry r hK
              (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hff e) hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left hc0]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hS.call RetMode.own st a true [vs] t scry r hK (hm a) hc⟩
          · cases hr
        | jsf a x y =>
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left hc0]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, hS.call RetMode.own st a true [vs] t scry r hK (hm a) hc⟩
          · cases hr
        | don x => exact hr
        | dox v n => exact hr
        | bom x => exact hr

/-! ## The levels of calls -/

/-- A call without the count, over oracles of which one activation is proved: the same call over the oracles with
the counts. -/
theorem callBodyF_arity (hP : PokeKeeps poke K) (hC : ArityCode poke K Fit Cnt) {G F : RetMode → Oracle σ}
    (blob : ∀ (c : Straight Map) (scry : Noun) (ret : Rets) (st : σ) (regs : Map (Option Noun)) (t : Trace)
      (b : Blob) (r : Tone × σ), execBlobH lib G c scry ret st regs t b [] [] = some r → K st → Fit st c →
      (∃ o b0, HoonMap.get c.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      execBlobH lib F c scry ret st regs t b [] [] = some r)
    {m : RetMode} {st : σ} {a : Bell} {mono : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {x : Tone × σ}
    (hK : K st) (h : callBodyF lib poke rets (fun _ => true) G m st a mono vals t gul = some x) :
    callBodyF lib poke rets (fun _ => true) F m st a mono vals t gul = some x := by
  simp only [callBodyF, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st1⟩, hp, h⟩ := h
  refine ⟨(p, st1), hp, ?_⟩
  have hK1 : K st1 := hP.dire _ _ _ _ _ hK hp
  cases p with
  | ir b c n =>
    simp only [Option.bind_eq_some_iff] at h ⊢
    obtain ⟨y, hy, h2⟩ := h
    refine ⟨y, ?_, h2⟩
    simp only [execEntryH, Option.bind_eq_some_iff] at hy ⊢
    obtain ⟨b0, hb0, hy⟩ := hy
    refine ⟨b0, hb0, ?_⟩
    simp only [execBlobC, ite_true] at hy ⊢
    have hfit : Fit st1 c := by
      cases mono with
      | true => exact (hC.mono _ _ _ _ _ _ hK hp).2
      | false => exact hC.nary _ _ _ _ _ _ hK hp
    exact blob c gul _ st1 _ _ b0 y hy hK1 hfit ⟨0, b0, hb0, rfl, fun _ h => h⟩
  | _ => cases h

/-- `+eval-top` over oracles of which one activation is proved: the same over the oracles with the counts. -/
theorem topBodyH_arity (hP : PokeKeeps poke K) (hC : ArityCode poke K Fit Cnt) {G F : RetMode → Oracle σ}
    (blob : ∀ (c : Straight Map) (scry : Noun) (ret : Rets) (st : σ) (regs : Map (Option Noun)) (t : Trace)
      (b : Blob) (r : Tone × σ), execBlobH lib G c scry ret st regs t b [] [] = some r → K st → Fit st c →
      (∃ o b0, HoonMap.get c.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      execBlobH lib F c scry ret st regs t b [] [] = some r)
    {k : Nat} {st : σ} {u f gul : Noun} {x : Tone × σ} (hK : K st)
    (h : topBodyH lib poke (fun _ => true) G k st u f gul = some x) :
    topBodyH lib poke (fun _ => true) F k st u f gul = some x := by
  simp only [topBodyH] at h ⊢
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
            simp only [execBlobC, ite_true] at h ⊢
            exact blob c gul _ st1 _ _ b0 x h (hP.full _ _ _ _ _ hK hp) (hC.full _ _ _ _ _ _ _ hK hp)
              ⟨0, b0, hb0, rfl, fun _ h => h⟩
          · rw [ite_eq_right hq] at h
            cases h
        · rw [ite_eq_right hn] at h
          cases h
      | _ => exact h

/-- **The levels of calls**: what the interpreter without the counts answers from a state with `K`, at a call
that passes the count of its callee, the interpreter with the counts answers. -/
theorem aritySim (lib : Lib) (hP : PokeKeeps poke K) (hC : ArityCode poke K Fit Cnt) :
    ∀ k, ArSim poke K (interpF lib poke rets (fun _ => true) k) (interpH lib poke rets (fun _ => true) k)
  | 0 => ⟨fun m st a mono vals t gul x hK hc h => by simp [interpF] at h,
      fun m st u f gul x hK h => by simp [interpF] at h⟩
  | k + 1 => by
    have ih := aritySim lib hP hC k
    have hrets : (interpF lib poke rets (fun _ => true) k RetMode.own).rets =
        (interpH lib poke rets (fun _ => true) k RetMode.own).rets := by cases k <;> rfl
    have blob := fun c scry ret st regs t b r =>
      execBlobH_arity (lib := lib) hC ih
        (fun c' => interpH_keepsK lib (hC.fit c') rets (fun _ => true) k RetMode.own) hrets c scry ret
        st regs t b [] [] r
    exact ⟨fun m st a mono vals t gul x hK hc h => callBodyH_of_F hc (callBodyF_arity hP hC blob hK h),
      fun m st u f gul x hK h => topBodyH_arity hP hC blob hK h⟩

/-- **From a state with `K`, what the interpreter without the counts answers, the interpreter that counts at
every call but the one that enters it answers.** -/
theorem arity_sub (lib : Lib) (hP : PokeKeeps poke K) (hC : ArityCode poke K Fit Cnt) :
    ∀ k m, OracleSub (guardO K (interpF lib poke rets (fun _ => true) k m))
      (interpM lib poke rets (fun _ => true) k m)
  | 0, _ => ⟨fun st a m vals t gul r h => by
            by_cases hK : K st
            · rw [show (guardO K (interpF lib poke rets (fun _ => true) 0 _)).call st a m vals t gul = _ from
                guardO_call hK a m vals t gul] at h
              simp [interpF] at h
            · simp [guardO, hK] at h,
          fun st u f gul r h => by
            by_cases hK : K st
            · rw [show (guardO K (interpF lib poke rets (fun _ => true) 0 _)).nok st u f gul = _ from
                guardO_nok hK u f gul] at h
              simp [interpF] at h
            · simp [guardO, hK] at h, rfl⟩
  | k + 1, md => by
    have ih := aritySim (rets := rets) lib hP hC k
    have hrets : (interpF lib poke rets (fun _ => true) k RetMode.own).rets =
        (interpH lib poke rets (fun _ => true) k RetMode.own).rets := by cases k <;> rfl
    have blob := fun c scry ret st regs t b r =>
      execBlobH_arity (lib := lib) hC ih
        (fun c' => interpH_keepsK lib (hC.fit c') rets (fun _ => true) k RetMode.own) hrets c scry ret
        st regs t b [] [] r
    refine ⟨fun st a m vals t gul r h => ?_, fun st u f gul r h => ?_, rfl⟩
    · by_cases hK : K st
      · rw [show (guardO K (interpF lib poke rets (fun _ => true) (k + 1) md)).call st a m vals t gul = _ from
          guardO_call hK a m vals t gul] at h
        exact callBodyF_arity hP hC blob hK h
      · simp [guardO, hK] at h
    · by_cases hK : K st
      · rw [show (guardO K (interpF lib poke rets (fun _ => true) (k + 1) md)).nok st u f gul = _ from
          guardO_nok hK u f gul] at h
        exact topBodyH_arity hP hC blob hK h
      · simp [guardO, hK] at h

/-- **Call-site arity, from the statement about the code.** -/
theorem arityPass_of_code (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hC : ArityCode poke K Fit Cnt) : ArityPass lib poke rets R := by
  unfold ArityPass
  have hO := fun k m => oracleKeeps_of_le (K := K) lib hP (interpF_le lib poke rets (fun _ => true) k m)
  refine ⟨fun st u f gul ton st' hr ⟨k, hk⟩ => ⟨k, ?_⟩, fun st u f gul toon st'' hr ⟨k, ton, st', h1, h2⟩ => ?_⟩
  · exact (arity_sub lib hP hC k _).nok _ _ _ _ _ ((guardO_nok (hR st hr) _ _ _).trans hk)
  · have hK' : K st' := (hO k _).nok _ _ _ _ _ _ (hR st hr) h1
    refine ⟨k, ton, st', (arity_sub lib hP hC k _).nok _ _ _ _ _ ((guardO_nok (hR st hr) _ _ _).trans h1), ?_⟩
    cases ton with
    | zero p => exact h2
    | one p => exact h2
    | two tr =>
      simp only [evalMook, Option.map_eq_some_iff] at h2 ⊢
      obtain ⟨⟨out, st2⟩, h3, h4⟩ := h2
      exact ⟨(out, st2), evalMookLoop_mono lib (arity_sub lib hP hC k RetMode.answer) (Nat.le_refl k) _ _ _ _
        (evalMookLoop_guard lib (hO k _) _ _ _ _ hK' h3), h4⟩

end

end SkaModel
end Formalization
