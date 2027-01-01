import proofs.Sound.Interpreter.RetOf
import proofs.Sound.Interpreter.Parts
import proofs.Model.Ska.Opt

/-!
# Hint pairing, from a static bracket of the code of the pokes

`PairPass` (`ChecksParts.lean`) is about a run: whatever the plain interpreter returns, the interpreter returns
that steps the stack of the open hints by `evalPairN` and asks for an empty stack where an activation ends
(`%don`, `%dox` and the four tail calls).  This file proves it from a statement about the code that the pokes
answer with, which has no run in it.

* `stepHin ops h`: the stack behind the ops of a body, from the stack `h` in front of them.
* **`Safe bl o h`**, the static bracket at a block: the block `o` exists; its ops step the stack `h` to some
  `h'`; `h'` is empty if the terminator ends an activation; and every block that the terminator may jump to is
  `Safe` at `h'`.  It is an inductive predicate and not a table of stacks by block, because a block that ends
  in `%bom` is safe at every stack: the stack of a block is not a function of the block.
* `PairCode poke K`: block `0` of every code that a `%dire` or `%full` poke answers with, at a state with `K`,
  is `Safe` at the empty stack.

**`pairPass_of_code`**: `PairCode` gives `PairPass`.  The induction is on the levels of calls (`pairSim`) and,
inside one activation, on the loop of `+eval-blob` (`execBlob_pair`), which carries that what is left of the
current block is safe at the current stack (`MidSafe`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- The stack of open hints behind the ops of a body. -/
def stepHin : List Pole → List Hin → Option (List Hin)
  | [], h => some h
  | p :: rest, h => (evalPairN p h).bind (stepHin rest)

/-- The terminators at which `+eval-blob` asks for no open hint: the activation ends there. -/
def endsAct : Termin → Bool
  | Termin.jmp _ _ => true
  | Termin.jmf _ _ _ => true
  | Termin.jsp _ _ => true
  | Termin.jsf _ _ _ => true
  | Termin.don _ => true
  | Termin.dox _ _ => true
  | _ => false

/-- **The static bracket at a block.** -/
inductive Safe (bl : Map Blob) : Nat → List Hin → Prop
  | mk {o : Nat} {b : Blob} {h h' : List Hin} : HoonMap.get bl o = some b → stepHin b.body h = some h' →
      (endsAct b.fin = true → h' = []) → (∀ j, j ∈ Opt.getJmps b.fin → Safe bl j.there h') → Safe bl o h

/-- What is left of a block is safe at the stack `h`. -/
def MidSafe (bl : Map Blob) (b : Blob) (h : List Hin) : Prop :=
  ∃ h', stepHin b.body h = some h' ∧ (endsAct b.fin = true → h' = []) ∧
    ∀ j, j ∈ Opt.getJmps b.fin → Safe bl j.there h'

theorem Safe.mid {bl : Map Blob} {o : Nat} {h : List Hin} (hs : Safe bl o h) :
    ∃ b, HoonMap.get bl o = some b ∧ MidSafe bl b h := by
  cases hs with
  | mk hb h1 h2 h3 => exact ⟨_, hb, _, h1, h2, h3⟩

theorem MidSafe.safe {bl : Map Blob} {o : Nat} {b : Blob} {h : List Hin} (hb : HoonMap.get bl o = some b)
    (hm : MidSafe bl b h) : Safe bl o h := by
  obtain ⟨h', h1, h2, h3⟩ := hm
  exact Safe.mk hb h1 h2 h3

/-- A `%rtl` op does not touch the stack, so the ops that the loop of the parts takes away do not either. -/
theorem rtlLoop_stepHin (parts : List Noun) : ∀ (bod : List Pole) (regs : Map (Option Noun))
    (y : Map (Option Noun) × List Pole) (h0 : List Hin), rtlLoop parts regs bod = some y →
    stepHin y.2 h0 = stepHin bod h0
  | [], regs, y, h0, h => by simp only [rtlLoop_nil, Option.some.injEq] at h; subst h; rfl
  | p :: bod, regs, y, h0, h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      simp only [rtlLoop_rtl, Option.bind_eq_some_iff] at h
      obtain ⟨v, _, h⟩ := h
      rw [rtlLoop_stepHin parts bod _ y h0 h]
      rfl
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts regs h1] at h
      simp only [Option.some.injEq] at h; subst h; rfl

/-- The ops that `takeParts` takes away do not touch the stack. -/
theorem takeParts_stepHin {R : Bell → Option Rets} {p : Pole} {regs : Map (Option Noun)} {bod : List Pole}
    {y : Map (Option Noun) × List Pole} (h : takeParts R p regs bod = some y) (h0 : List Hin) :
    stepHin y.2 h0 = stepHin bod h0 := by
  rw [takeParts_eq] at h
  cases hp : p.partsOf with
  | none => rw [hp] at h; simp only [Option.some.injEq] at h; subst h; rfl
  | some x =>
    rw [hp] at h
    simp only at h
    generalize (R x.1).getD Rets.one = sap at h
    cases sap with
    | one => simp only [takeCall_one, Option.some.injEq] at h; subst h; rfl
    | pair a b =>
      simp only [takeCall, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      exact rtlLoop_stepHin _ _ _ _ _ h

/-- **Block `0` of the code that the pokes answer with is safe at the empty stack.** -/
structure PairCode (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) : Prop where
  dire : ∀ st a mono b c n st', K st → poke st (Ovum.dire a mono) = some (Prod.ir b c n, st') →
    Safe c.blocks 0 []
  full : ∀ st s f b c n st', K st → poke st (Ovum.full s f) = some (Prod.ir b c n, st') → Safe c.blocks 0 []

variable {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {K : σ → Prop} {lib : Lib}

/-- What the oracle `O` answers from a state with `K`, the oracles `G` answer in every mode, and the state
behind has whatever the pokes keep. -/
structure PrSim (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) (O : Oracle σ)
    (G : RetMode → Oracle σ) : Prop where
  call : ∀ m st a mono vals t gul x, K st → O.call st a mono vals t gul = some x →
    (G m).call st a mono vals t gul = some x ∧ Kept poke st x.2
  nok : ∀ m st u f gul x, K st → O.nok st u f gul = some x →
    (G m).nok st u f gul = some x ∧ Kept poke st x.2

private theorem mem_ite {c : Prop} [Decidable c] {z o : Jmp} : (if c then z else o) ∈ [z, o] := by
  split <;> simp

/-- **One activation**: what the plain loop of `+eval-blob` returns from a state with `K`, where what is left of
the block is safe at the stack `hin`, the loop returns that steps the stack. -/
theorem execBlob_pair (hP : PokeKeeps poke K) {O : Oracle σ} {G : RetMode → Oracle σ} (hS : PrSim poke K O G)
    (hrG : O.rets = (G RetMode.own).rets) (s : Straight Map) (scry : Noun) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (r : Tone × σ),
      execBlob lib O s scry st regs t b params = some r →
      ∀ hin, K st → MidSafe s.blocks b hin →
      execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G s scry ret st regs t b
        params hin = some r ∧ Kept poke st r.2 := by
  intro st regs t b params r h
  refine execBlob.partial_correctness lib O s scry
    (fun st regs t b params r => ∀ hin, K st → MidSafe s.blocks b hin →
      execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G s scry ret st regs t b
        params hin = some r ∧ Kept poke st r.2) ?_ st regs t b params r h
  intro rec ih st regs t b params r hr hin hK hM
  obtain ⟨par, body, fin⟩ := b
  rw [execBlobG]
  by_cases hp : params ≠ [] ∨ par ≠ []
  · simp only [hp, ite_true] at hr ⊢
    cases e : evalPass params par regs with
    | none => rw [e] at hr; cases hr
    | some regs' =>
      rw [e] at hr
      exact ih st regs' t _ [] r hr hin hK hM
  · simp only [hp, ite_false] at hr ⊢
    obtain ⟨h', hstep, hend, hj⟩ := hM
    cases body with
    | cons p rest =>
      simp only at hr ⊢
      obtain ⟨hin', e0, hrest⟩ : ∃ hin', evalPairN p hin = some hin' ∧ stepHin rest hin' = some h' :=
        Option.bind_eq_some_iff.mp hstep
      rw [e0]
      cases e : execPole lib O scry st p regs t with
      | none => rw [e] at hr; cases hr
      | some x =>
        rw [e] at hr
        have eG : execPole lib (G RetMode.own) scry st p regs t = some x :=
          execPole_at lib scry st
            (fun a m vals t r h => (hS.call RetMode.own st a m vals t scry r hK h).1)
            (fun u f r h => (hS.nok RetMode.own st u f scry r hK h).1) p regs t x e
        have hk : Kept poke st x.2.2.2 := execPole_state (fun s' => Kept poke st s') (Kept.refl _ _)
          (fun a m vs t ton st' h => (hS.call RetMode.own st a m vs t scry (ton, st') hK h).2)
          (fun u f ton st' h => (hS.nok RetMode.own st u f scry (ton, st') hK h).2) e
        rw [eG]
        obtain ⟨ton, regs', t', st'⟩ := x
        have hk' : Kept poke st st' := hk
        cases ton with
        | zero n0 =>
          have hK' : K st' := hk' K hP hK
          have hr' : (takeParts (O.rets st') p regs' rest).bind
              (fun y => rec st' y.1 t' ⟨par, y.2, fin⟩ []) = some r := hr
          show (takeParts ((G RetMode.own).rets st') p regs' rest).bind
              (fun y => execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G s scry ret
                st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r ∧ Kept poke st r.2
          rw [← hrG]
          cases ey : takeParts (O.rets st') p regs' rest with
          | none => rw [ey] at hr'; cases hr'
          | some y =>
            rw [ey] at hr'
            obtain ⟨h1, h2⟩ := ih st' y.1 t' ⟨par, y.2, fin⟩ [] r hr' hin' hK'
              ⟨h', by rw [takeParts_stepHin ey hin']; exact hrest, hend, hj⟩
            exact ⟨h1, hk'.trans h2⟩
        | one v =>
          have hr2 : some (Tone.one v, st') = some r := hr
          cases hr2
          exact ⟨rfl, hk'⟩
        | two v =>
          have hr2 : some (Tone.two v, st') = some r := hr
          cases hr2
          exact ⟨rfl, hk'⟩
    | nil =>
      simp only at hr ⊢
      have hh : h' = hin := (Option.some.inj hstep).symm
      subst hh
      have hop : ∀ (j : Jmp), j ∈ Opt.getJmps fin →
          (HoonMap.get s.blocks j.there >>= fun b' => rec st regs t b' j.args) = some r →
          (HoonMap.get s.blocks j.there >>= fun b' =>
            execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G s scry ret st regs t
              b' j.args h') = some r ∧ Kept poke st r.2 := by
        intro j hjm h
        cases e : HoonMap.get s.blocks j.there with
        | none => rw [e] at h; cases h
        | some b' =>
          rw [e] at h
          obtain ⟨b2, hb2, hm2⟩ := (hj j hjm).mid
          rw [e] at hb2
          cases hb2
          exact ih st regs t b' j.args r h h' hK hm2
      cases fin with
      | lti n x z o =>
        simp only at hr ⊢
        cases e : SkaModel.read x regs with
        | none => rw [e] at hr; cases hr
        | some v => rw [e] at hr; exact hop _ mem_ite hr
      | clq x z o =>
        simp only at hr ⊢
        cases e : SkaModel.read x regs with
        | none => rw [e] at hr; cases hr
        | some v => rw [e] at hr; exact hop _ (by cases v <;> simp [Opt.getJmps]) hr
      | eqq l x z o =>
        simp only at hr ⊢
        cases e : SkaModel.read l regs with
        | none => rw [e] at hr; cases hr
        | some v =>
          rw [e] at hr
          cases e2 : SkaModel.read x regs with
          | none => rw [e2] at hr; cases hr
          | some w => rw [e2] at hr; exact hop _ mem_ite hr
      | brn x z o =>
        simp only at hr ⊢
        cases e : SkaModel.read x regs with
        | none => rw [e] at hr; cases hr
        | some v =>
          rw [e] at hr
          show (if v = A 0 then _ else if v = A 1 then _ else _) = some r ∧ Kept poke st r.2
          have hr' : (if v = A 0 then
                (HoonMap.get s.blocks z.there >>= fun b' => rec st regs t b' z.args)
              else if v = A 1 then
                (HoonMap.get s.blocks o.there >>= fun b' => rec st regs t b' o.args)
              else some (Tone.two t, st)) = some r := hr
          by_cases c0 : v = A 0
          · rw [ite_eq_left c0] at hr' ⊢
            exact hop z (by simp [Opt.getJmps]) hr'
          · rw [ite_eq_right c0] at hr' ⊢
            by_cases c1 : v = A 1
            · rw [ite_eq_left c1] at hr' ⊢
              exact hop o (by simp [Opt.getJmps]) hr'
            · rw [ite_eq_right c1] at hr' ⊢
              cases hr'
              exact ⟨rfl, Kept.refl _ _⟩
      | brz x z o =>
        simp only at hr ⊢
        cases e : SkaModel.read x regs with
        | none => rw [e] at hr; cases hr
        | some v => rw [e] at hr; exact hop _ mem_ite hr
      | hop j => exact hop j (by simp [Opt.getJmps]) hr
      | jmp a v =>
        have hin0 : h' = [] := hend rfl
        subst hin0
        simp only [ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
        obtain ⟨vs, hvs, hc⟩ := hr
        obtain ⟨h1, h2⟩ := hS.call (RetMode.caller ret) st a false vs t scry r hK hc
        exact ⟨⟨vs, hvs, h1⟩, h2⟩
      | jmf a v x =>
        have hin0 : h' = [] := hend rfl
        subst hin0
        simp only [ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
        obtain ⟨vs, hvs, hc⟩ := hr
        obtain ⟨h1, h2⟩ := hS.call (RetMode.caller ret) st a false vs t scry r hK hc
        exact ⟨⟨vs, hvs, h1⟩, h2⟩
      | jsp a x =>
        have hin0 : h' = [] := hend rfl
        subst hin0
        simp only at hr ⊢
        rw [if_pos (And.intro trivial (Or.inl trivial))]
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
        obtain ⟨vs, hvs, hc⟩ := hr
        obtain ⟨h1, h2⟩ := hS.call RetMode.own st a true [vs] t scry r hK hc
        exact ⟨⟨vs, hvs, h1⟩, h2⟩
      | jsf a x y =>
        have hin0 : h' = [] := hend rfl
        subst hin0
        simp only at hr ⊢
        rw [if_pos (And.intro trivial (Or.inl trivial))]
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
        obtain ⟨vs, hvs, hc⟩ := hr
        obtain ⟨h1, h2⟩ := hS.call RetMode.own st a true [vs] t scry r hK hc
        exact ⟨⟨vs, hvs, h1⟩, h2⟩
      | don x =>
        have hin0 : h' = [] := hend rfl
        subst hin0
        simp only at hr ⊢
        rw [if_pos (And.intro trivial (Or.inl trivial))]
        refine ⟨hr, ?_⟩
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
        obtain ⟨v, -, rfl⟩ := hr
        exact Kept.refl _ _
      | dox v n =>
        have hin0 : h' = [] := hend rfl
        subst hin0
        simp only at hr ⊢
        rw [if_pos (And.intro trivial (Or.inl trivial))]
        refine ⟨hr, ?_⟩
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
        obtain ⟨vs, -, w, -, rfl⟩ := hr
        exact Kept.refl _ _
      | bom x =>
        have hr2 : some (Tone.two t, st) = some r := hr
        cases hr2
        exact ⟨rfl, Kept.refl _ _⟩

/-! ## The levels of calls -/

/-- The shapes that the interpreter with a step of the hints knows are the ones it was given.  (Stated for one
step: an equation between the interpreters of two steps makes the kernel compare the two loops.) -/
theorem interpG_rets (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib)
    (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets) (k : Nat) (m : RetMode) :
    (interpG pr rc lib poke rets k m).rets = rets := by
  cases k <;> rfl

/-- **The levels of calls**: what the plain interpreter answers from a state with `K`, the interpreter answers
that steps the stack of the open hints. -/
theorem pairSim (lib : Lib) (hP : PokeKeeps poke K) (hC : PairCode poke K) :
    ∀ k, PrSim poke K (interp lib poke rets k)
      (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k)
  | 0 => ⟨fun m st a mono vals t gul x hK h => by simp [interp] at h,
      fun m st u f gul x hK h => by simp [interp] at h⟩
  | k + 1 => by
    have ih := pairSim lib hP hC k
    have hrets : (interp lib poke rets k).rets =
        (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k
          RetMode.own).rets :=
      (interp_rets lib poke rets k).trans (interpG_rets _ false lib poke rets k _).symm
    have blob := fun c scry ret => execBlob_pair (lib := lib) hP ih hrets c scry ret
    refine ⟨fun m st a mono vals t gul x hK h => ?_, fun m st u f gul x hK h => ?_⟩
    · have hG : callBody lib poke (interp lib poke rets k) st a mono vals t gul = some x := h
      show callBodyG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets
          (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k) m st a mono
          vals t gul = some x ∧ Kept poke st x.2
      unfold callBody at hG
      unfold callBodyG
      obtain ⟨⟨p, st1⟩, hp, hG⟩ := Option.bind_eq_some_iff.mp hG
      have hK1 : K st1 := hP.dire _ _ _ _ _ hK hp
      have hk1 : Kept poke st st1 := fun P hPP h0 => hPP.dire _ _ _ _ _ h0 hp
      cases p with
      | ir b c n =>
        have hy : execEntry lib (interp lib poke rets k) st1 c vals t gul = some x := hG
        unfold execEntry at hy
        obtain ⟨b0, hb0, hy⟩ := Option.bind_eq_some_iff.mp hy
        obtain ⟨b1, hb1, hm⟩ := (hC.dire st a mono b c n st1 hK hp).mid
        rw [hb0] at hb1
        cases hb1
        obtain ⟨h1, h3⟩ := blob c gul (retOf rets m mono a b st1) st1 _ _ b0 [] x hy [] hK1 hm
        refine ⟨?_, hk1.trans h3⟩
        refine Option.bind_eq_some_iff.mpr ⟨(Prod.ir b c n, st1), hp, ?_⟩
        show (execEntryG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
            (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k) st1 c vals
            t gul (retOf rets m mono a b st1)).bind
          (fun y => if false = false ∨ retStable rets m mono a (retOf rets m mono a b st1) y = true then some y
            else none) = some x
        refine Option.bind_eq_some_iff.mpr ⟨x, ?_, ?_⟩
        · unfold execEntryG
          exact Option.bind_eq_some_iff.mpr ⟨b0, hb0, h1⟩
        · rw [ite_eq_left (Or.inl rfl)]
      | _ => simp at hG
    · have hG : topBody lib poke (interp lib poke rets k) k st u f gul = some x := h
      show topBodyG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke
          (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k) k st u f gul =
          some x ∧ Kept poke st x.2
      unfold topBody at hG
      unfold topBodyG
      cases f with
      | atom a0 =>
        have hG' : some (Tone.two [], st) = some x := hG
        cases hG'
        exact ⟨rfl, Kept.refl _ _⟩
      | cell f1 f2 =>
        simp only at hG ⊢
        by_cases hb : isBare (Noun.cell f1 f2)
        · rw [ite_eq_left hb] at hG ⊢
          refine ⟨hG, ?_⟩
          obtain ⟨r0, -, rfl⟩ := Option.map_eq_some_iff.mp hG
          exact Kept.refl _ _
        · rw [ite_eq_right hb] at hG ⊢
          obtain ⟨⟨p, st1⟩, hp, hG⟩ := Option.bind_eq_some_iff.mp hG
          have hK1 : K st1 := hP.full _ _ _ _ _ hK hp
          have hk1 : Kept poke st st1 := fun P hPP h0 => hPP.full _ _ _ _ _ h0 hp
          cases p with
          | ir b c n =>
            have hG1 : (if c.nargs = 1 ∧ c.need = NeedOrd.this then
                (HoonMap.get c.blocks 0).bind fun b0 =>
                  if b0.par = [] then
                    execBlob lib (interp lib poke rets k) c gul st1 (regsOf [u]) [] b0 []
                  else none
              else none) = some x := hG
            by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
            · rw [ite_eq_left hn] at hG1
              obtain ⟨b0, hb0, hG2⟩ := Option.bind_eq_some_iff.mp hG1
              by_cases hq : b0.par = []
              · have hG3 : execBlob lib (interp lib poke rets k) c gul st1 (regsOf [u]) [] b0 [] = some x := by
                  have hG2' : (if b0.par = [] then
                      execBlob lib (interp lib poke rets k) c gul st1 (regsOf [u]) [] b0 []
                    else none) = some x := hG2
                  rw [ite_eq_left hq] at hG2'
                  exact hG2'
                obtain ⟨b1, hb1, hm⟩ := (hC.full st u (Noun.cell f1 f2) b c n st1 hK hp).mid
                rw [hb0] at hb1
                cases hb1
                obtain ⟨h1, h2⟩ := blob c gul Rets.one st1 _ _ b0 [] x hG3 [] hK1 hm
                refine ⟨?_, hk1.trans h2⟩
                refine Option.bind_eq_some_iff.mpr ⟨(Prod.ir b c n, st1), hp, ?_⟩
                show (if c.nargs = 1 ∧ c.need = NeedOrd.this then
                    (HoonMap.get c.blocks 0).bind fun b0 =>
                      if b0.par = [] then
                        execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
                          (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets
                            k) c gul Rets.one st1 (regsOf [u]) [] b0 [] []
                      else none
                  else none) = some x
                rw [ite_eq_left hn]
                refine Option.bind_eq_some_iff.mpr ⟨b0, hb0, ?_⟩
                show (if b0.par = [] then
                    execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
                      (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k) c
                      gul Rets.one st1 (regsOf [u]) [] b0 [] []
                  else none) = some x
                rw [ite_eq_left hq]
                exact h1
              · have hG2' : (if b0.par = [] then
                    execBlob lib (interp lib poke rets k) c gul st1 (regsOf [u]) [] b0 []
                  else none) = some x := hG2
                rw [ite_eq_right hq] at hG2'
                cases hG2'
            · rw [ite_eq_right hn] at hG1
              cases hG1
          | _ => simp at hG

/-! ## The frames of `+eval-mook` -/

/-- **One frame of `+eval-mook`**, from a state with `K`. -/
theorem evalRend_pair (lib : Lib) (hP : PokeKeeps poke K) (hC : PairCode poke K) {k j : Nat} {st : σ} {fr : Frame}
    {r : Noun × σ} (hK : K st) (h : evalRend lib (interp lib poke rets k) j st fr = some r) :
    evalRend lib (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k
      RetMode.answer) j st fr = some r ∧ Kept poke st r.2 := by
  unfold evalRend at h ⊢
  by_cases h1 : fr.1 = Tag.meac
  · rw [ite_eq_left h1] at h ⊢
    cases h
    exact ⟨rfl, Kept.refl _ _⟩
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : fr.1 = Tag.meaf
    · rw [ite_eq_left h2] at h ⊢
      cases hd : fr.2 with
      | atom a => rw [hd] at h; cases h
      | cell hh tl =>
        rw [hd] at h
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, a, ha, ⟨ton, st'⟩, hc, h⟩ := h
        obtain ⟨c1, c2⟩ := (pairSim (rets := rets) lib hP hC k).call RetMode.answer st a false vs [] (A 0)
          (ton, st') hK hc
        refine ⟨⟨vs, hvs, a, ha, (ton, st'), c1, h⟩, ?_⟩
        cases ton <;> simp only [Option.some.injEq] at h <;> subst h <;> exact c2
    · rw [ite_eq_right h2] at h ⊢
      obtain ⟨tank, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by rw [ht]; rfl, Kept.refl _ _⟩

/-- The loop of `+eval-mook`. -/
theorem evalMookLoop_pair (lib : Lib) (hP : PokeKeeps poke K) (hC : PairCode poke K) {k j : Nat} :
    ∀ (frs : List Frame) (st : σ) (out : List Noun) (r : List Noun × σ), K st →
      evalMookLoop lib (interp lib poke rets k) j st frs out = some r →
      evalMookLoop lib (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k
        RetMode.answer) j st frs out = some r
  | [], _, _, _, _, h => h
  | fr :: rest, st, out, r, hK, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨tank, st'⟩, hr, h⟩ := h
    obtain ⟨h1, h2⟩ := evalRend_pair lib hP hC hK hr
    exact ⟨(tank, st'), h1, evalMookLoop_pair lib hP hC rest st' _ r (h2 K hP hK) h⟩

/-- **Hint pairing, from the static bracket of the code.** -/
theorem pairPass_of_code (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hC : PairCode poke K) : PairPass lib poke rets R := by
  unfold PairPass
  refine ⟨fun st u f gul ton st' hr ⟨k, hk⟩ => ⟨k, ?_⟩, fun st u f gul toon st'' hr ⟨k, ton, st', h1, h2⟩ => ?_⟩
  · exact ((pairSim lib hP hC k).nok _ _ _ _ _ _ (hR st hr) hk).1
  · obtain ⟨a1, a2⟩ := (pairSim (rets := rets) lib hP hC k).nok RetMode.own _ _ _ _ _ (hR st hr) h1
    refine ⟨k, ton, st', a1, ?_⟩
    have hK' : K st' := a2 K hP (hR st hr)
    cases ton with
    | zero p => exact h2
    | one p => exact h2
    | two tr =>
      simp only [evalMook, Option.map_eq_some_iff] at h2 ⊢
      obtain ⟨⟨out, st2⟩, h3, h4⟩ := h2
      exact ⟨(out, st2), evalMookLoop_pair lib hP hC _ _ _ _ hK' h3, h4⟩

end

end SkaModel
end Formalization
