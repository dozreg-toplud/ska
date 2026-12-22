import lemmas.Total.OptCarry.OptAliasKeeps

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasBack.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The simulation of `+alias`, backward

The normal form (`ANorm`, `AliasN`): `AliasI` where the code before stands at
a pending pass, at an op the walk keeps (and no dead fill), at the end of a
live block, or at the end of a dead block.  **`alias_norm`**: the code before
reaches the normal form by running the ops the walk drops (`alive_drop_exec`)
and the `%imm` ops of the dead mode.  **`alias_bwd_step`**: out of the normal
form, a step of the code after is matched by a step of the code before (the
pass before goes on by `ArgsOK` and the check of `PassOK`, `apass_some`; a
kept op before runs as the op after, `XRel`; the end before takes a jump when
the end after does, `afn_jump_back`).  **`alias_bwd`**: on paths.  At the
normal form, an end after is an end before (`alias_bwd_end`), a real read
after reads a value (`alias_reads`, through `aop_rename`: a kept op reads the
renamed registers of the op before), an op that `+get-reg-safe-assignment`
names goes on (`alias_local`), and a pending argument after is present
(`alias_args`).
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock

set_option linter.unusedSectionVars false

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-! ## The ops the walk keeps -/

/-- An op with the registers it reads renamed by `f`. -/
def renameP (f : Nat → Nat) : Pole → Pole
  | Pole.imm n d => Pole.imm n d
  | Pole.mov s d => Pole.mov (f s) d
  | Pole.inc s d => Pole.inc (f s) d
  | Pole.con h t d => Pole.con (f h) (f t) d
  | Pole.hed s d => Pole.hed (f s) d
  | Pole.tal s d => Pole.tal (f s) d
  | Pole.cel p => Pole.cel (f p)
  | Pole.lob p => Pole.lob (f p)
  | Pole.equ l r => Pole.equ (f l) (f r)
  | Pole.hsp n g => Pole.hsp n g
  | Pole.hse n g => Pole.hse n g
  | Pole.hdp n p g => Pole.hdp n (f p) g
  | Pole.hde n p g => Pole.hde n (f p) g
  | Pole.hmp a v g => Pole.hmp a (v.map f) g
  | Pole.hme a v g => Pole.hme a (v.map f) g
  | Pole.hcp n g => Pole.hcp n g
  | Pole.hce n g => Pole.hce n g
  | Pole.spy e p d => Pole.spy (f e) (f p) d
  | Pole.nok u g d => Pole.nok (f u) (f g) d
  | Pole.cal a v d => Pole.cal a (v.map f) d
  | Pole.caf a v d n => Pole.caf a (v.map f) d n
  | Pole.cam a v d k => Pole.cam a (v.map f) d k
  | Pole.csl a s d => Pole.csl a (f s) d
  | Pole.csf a s d n => Pole.csf a (f s) d n
  | Pole.csm a s d k => Pole.csm a (f s) d k

/-- **An op the walk keeps is the op before with its reads renamed by
`old`.** -/
theorem aop_rename {pick : List Nat → Nat} {st st2 : ABody} {op op' : Pole}
    (h : aliasOp pick st op = some (some op', st2)) : op' = renameP st.old op := by
  cases op with
  | imm n d =>
    simp only [aliasOp] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | mov s d => simp [aliasOp] at h
  | inc s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨loc, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | con h0 t0 d =>
    simp only [aliasOp] at h
    obtain ⟨hi, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ti, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨l1, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l2, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hed s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨loc, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | tal s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨loc, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | cel p =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨loc, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | lob p =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨loc, -, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | equ l r =>
    simp only [aliasOp] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hsp => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hse => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hdp => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hde => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hmp => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hme => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hcp => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | hce => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | spy => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | nok => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | cal => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | caf => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | cam => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | csl => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | csf => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | csm => simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl

/-! ## The end after jumps only where the end before jumps -/

/-! ## The pass before goes on -/

/-! ## The normal form -/

section
variable {σ : Type} {lib : Lib} {O : Oracle σ} {c c' : Straight Map} {gul : Noun}
  {pick : List Nat → Nat} {nargs : Nat} {topo : List Nat} {rev : Map (List Nat)} {g : AGen Map}
  {S0 : σ} {V0 : List Noun} {T0 : Trace}

/-! ## Backward -/

/-! ## At the normal form -/

end

end Opt
end TotOpt
end SkaModel
end Formalization
