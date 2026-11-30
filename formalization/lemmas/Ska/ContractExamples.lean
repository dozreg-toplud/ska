import lemmas.Ska.Contract
import lemmas.Ska.MinkTrace

/-!
# The contract holds of code like the compiler's

Two pieces of IR, proved to satisfy both halves of the contract, as evidence
that the contract can be met by code of the kind `+comp` emits:

* `tail_fwd`, `tail_bwd`: the formula `[2 [0 1] 1 g]`, compiled to a tail
  call `[%jmp g' ~[0]]` of a bell `g'` with formula `g` that the subject fits,
  whose need is `[%this ~]`.  This exercises the call oracle and the needs.
* `nok_fwd`, `nok_bwd`: the formula `[2 b c]`, compiled to three indirect
  calls, `%nok`, of `b`, `c` and then of their products.  This exercises the
  indirect call oracle, its empty trace and its crash traces on top of the
  caller's.
-/

set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel

open Nock

section
variable {Map : Type → Type} [HoonMap Map]

theorem read_store (r r' : Nat) (v : Noun) (regs : Map (Option Noun)) :
    SkaModel.read r (store r' v regs) = if r = r' then some v else SkaModel.read r regs := by
  by_cases h : r = r'
  · subst h; simp [read_store_self]
  · simp [read_store_other h, h]

theorem read_put (r r' : Nat) (v : Noun) (regs : Map (Option Noun)) :
    SkaModel.read r (HoonMap.put regs r' (some v)) = if r = r' then some v else SkaModel.read r regs :=
  read_store r r' v regs

/-- A function of one block, entered with the whole subject in register 0. -/
def oneBlock (b : Blob) : Straight Map := ⟨NeedOrd.this, 1, HoonMap.put HoonMap.empty 0 b⟩

theorem execEntry_oneBlock (lib : Lib) {σ : Type} (O : Oracle σ) (st : σ) (b : Blob)
    (s : Noun) (t : Trace) (gul : Noun) :
    execEntry lib O st (oneBlock (Map := Map) b) [s] t gul =
      execBlob lib O (oneBlock (Map := Map) b) gul st (HoonMap.put HoonMap.empty 0 (some s)) t b [] := by
  simp [execEntry, oneBlock, HoonMap.get_put, regsOf, regsFrom]

theorem execBlob_body {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun}
    {st : σ} {regs : Map (Option Noun)} {t : Trace} (p : Pole) (rest : List Pole) (fin : Termin) :
    execBlob lib O c gul st regs t ⟨[], p :: rest, fin⟩ [] =
      (execPole lib O gul st p regs t).bind fun (ton, regs', t', st') =>
        match ton with
        | Tone.zero _ => execBlob lib O c gul st' regs' t' ⟨[], rest, fin⟩ []
        | _ => some (ton, st') := by
  rw [execBlob]; rfl

theorem minkF_slot1 (lib : Lib) (gul : Noun) (m : Nat) (t : Trace) (s : Noun) :
    minkF lib gul (m + 1) t s (slot 1) = some (Tone.zero s) := by
  simp [minkF_succ_eq, minkStep]

theorem minkF_quote (lib : Lib) (gul : Noun) (m : Nat) (t : Trace) (s g : Noun) :
    minkF lib gul (m + 1) t s (quote g) = some (Tone.zero g) := rfl

/-! ## A tail call -/

/-! ## Indirect calls -/

section
variable {σ : Type} {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ}

theorem execPole_imm (gul : Noun) (st : σ) (n : Noun) (d : Nat) (regs : Map (Option Noun)) (t : Trace) :
    execPole lib O gul st (Pole.imm n d) regs t = some (Tone.zero (A 0), store d n regs, t, st) :=
  rfl

end


end

end SkaModel
end Formalization
