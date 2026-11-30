import lemmas.Compiler.CompRunAll
import lemmas.Ska.CompRunLCEq
import lemmas.Compiler.CompKerfLink
import lemmas.Ska.CompIndirectOut

/-!
# The case `%2` of `+run`: the indirect call

## The Hoon (`desk/lib/nock-compilation.hoon`, lines 3900 to 3924)

The case `[%2 *]` of `+run` first tests `?~  info.nomm` (the `info` of the
nomm `[%2 p q info]` at axis `58` of the `$` arm's subject is at `471`).  On
`~` (the indirect call, the branch linked here), in this order:

1. `=^  nex  gen  simple-next`: the goal itself under `%next laz th`; under
   `%done` a fresh register `r` and a block `[~ ~ %don r]`; under `%pick z
   o` a fresh `r` and `[~ ~ %brn r z o]`; the need is `[[%this r] ~] ~ ~]`.
2. `=^  [out pro]  gen  (kerf nex)`: `+kerf` emits `[~ ~ %hop then.nex]` as
   block `out` and runs `+kern` there on `laz.nex`: a fresh register `pro`
   (the call's product), and the ops of `+kern-need` that take `pro` apart
   into the registers of the need, added to `out`.  Under `%done` and
   `%pick` the need is `[%this r]` and `+kern-need` is one `%mov`.
3. `=^  r-sub  gen  re`, `=^  r-fol  gen  re`: two fresh registers.
4. `=^  o  gen  (emit ~ [%nok r-sub r-fol pro]~ %hop ~ out)`: the call block.
   It is never a tail call (`%nok` and `%hop`, not a jump).
5. `$(nomm q.nomm, goal [%next (lazy-from-need this+r-fol) ~ o])`: the
   formula for the goal "the whole product in `r-fol`, then block `o`".
6. `(past nex-fol p.nomm region)`: `+past` over the subject's nomm `p`.
7. `$(nomm p.nomm, goal [%next (lazy-from-need this+r-sub) then.nex-fol])`:
   the subject for "the whole product in `r-sub`", then the formula's code.
8. `(copy nex-sub laz.nex-fol)`.

The goal of each part: `q` runs for `[%next [[%this r-fol] ~] ~ ~] ~ o]`,
`p` for `[%next [[%this r-sub] ~] ~ ~] then.nex-fol]`; both are fork-free
(`CGoal.toL (CGoal.next (lazyReg r) j)`), whatever the goal of the call.
The goal of the call itself reaches only `+simple-next` and `+kerf`.

The model is `callL` of `Ska/CompCall.lean` with `info = none`, the case
`%2` of `runLC env sup` (`Ska/CompRunLC.lean`); `runL` is `none` on `%2`,
so the link is stated against `runLC` (`CompRunAtR`, `CompRunAtC` below).
The two agree step by step: `simpleNextL`, `kerf`, `re`, `re`, `emit` of
`⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩`, the run of `q` for
`CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)`, `pastL env.cod`, the run of
`p`, `copyL` (`cr2_model`).  No departure.

What the indirect branch reads of the state that the pure cases never read:
* `soft`, through `+kern` (the test `(~(has by soft.gen) o-laz)`, then
  `+soft-ask`): only at the block `out` it has just emitted, which is no key
  of `soft` when `soft` is empty (`GenRest.NoSoft`, as in `CompRunAt`).
* `code.long-ska` (axis `52` of the context), through `+hinted` in `+past`:
  `+hinted` reads it only at a `%2` with a callee, and the link takes `p`
  pure, where `+hinted` is `|` and `+past` returns its argument.
* `cond`: `+kern` writes it only through `+proxy`, at a lazy block other
  than `out`; a fork-free need has none, so `cond` is unchanged.
* Nothing else: not `mono` nor `sup` (read only by the direct branch),
  not `jets`, `cache`, `calls`, `sofs`, `map-local`, `top`, `scc`.

The direct branch (`info` not `~`: `+callee-need`, `+callee-sure`,
`call.cole` of `jets`, `jets-hot`, `cache` through `+callee-compiled`,
`+sound` of `+made` with `sup`, `+need-soft`, `+soft-new`,
`+mono-try-call` with `mono`, `+soft-bond` reading `soft`) is not linked;
its Nock stays `cr2Dir`, read from the pill.

## Where bonds come from

`+past` parks a need that asks something behind a `%hop` block, as a bond,
when its nomm is hinted, and every nomm with an indirect call is hinted
(`hinted` is `&` on `[%2 p q ~]`).  So a cons, `%5`, `%10` or `%2` whose
part that runs first in Nock order calls returns a lazy need with a bond,
and the head of a cons whose tail calls runs for a goal with a bond.  The
links of `+from`, `+mede`, `+collapse-lazy-atom`, `+split`, `+into`,
`+copy` and `+kern` are on fork-free needs (`[sure ~ ~]`) only, so the
fragment of `CompRunCall.lean` is the one where no bond arises: the parts
that run first are pure (`indOk`).

## What is here

* `CompRunAtR R`: `CompRunAt` against any model `R` of `run`
  (`CompRunAt` is `CompRunAtR runL`, `cra_runL`); `CompRunAtC env`: against
  `runLC env msup` for every `msup` (the Hoon's `sup` noun is quantified as
  before); from `CompRunAt` on a pure nomm (`crc_of_pure`, by `runLC_eq`).
* `CrOut`, `CrRes`: what a run returns (fork-free, its need below the
  counter, made of the goal's registers and fresh ones, distinct, no look
  at `0`), and the copy facts `crf_copy_ok`, `crf_copy_out`.
* The Nock of the case (`tools/gen/runtwo.py`): `cr2_eq`, the dispatch
  `cr_disp_n2`, the test `cr2_ind`.
* `cr2_tail`: from the call block on, and `comp_run_n2`: **the case `%2`
  for an indirect call, on every fork-free goal, `p` pure** (with no `%6`),
  given the link of `q` and its result's shape for the goals of the parts.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-! ## The predicates -/

/-- **`CompRunAt` against a model `R` of `run`**: the `$` arm of `+run` on
the noun of a nomm and a goal is `R`, for every `mono`, `sup` and rest of
the state with an empty `soft`. -/
def CompRunAtR (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (ctx : Noun)
    (n : Nomm) (goal : CGoalL CSet) (region : List Nat) (g : Gen (TreapMap mugF)) : Prop :=
  ∀ (x : GenRest) (mono sup : Noun), x.NoSoft →
    nock (crSubj mono n.toNoun goal.toNoun (listNoun A region) sup (compCore g x ctx)) crDol
      = (R n goal region g).map fun p => C p.1.goal.toNoun (genNoun p.2 x)

/-- **The run link with calls**: against `runLC env msup`, for every `msup`
(the model's `sup`; the Hoon's `sup` noun is quantified in `CompRunAtR`). -/
def CompRunAtC (env : CallEnv) (ctx : Noun) (n : Nomm) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) : Prop :=
  ∀ msup : Option Nomm, CompRunAtR (runLC env msup) ctx n goal region g

/-- On a pure nomm `runLC` is `runL`, so `CompRunAt` gives `CompRunAtC`. -/
theorem crc_of_pure (env : CallEnv) {n : Nomm} (hn : n.pure = true) {goal : CGoalL CSet}
    {region : List Nat} {g : Gen (TreapMap mugF)} (h : CompRunAt ctx n goal region g) :
    CompRunAtC env ctx n goal region g := by
  intro msup x mono sup hx
  rw [h x mono sup hx, runLC_eq env n (Nomm.noCall_of_pure n hn)]

/-! ## What a run returns -/

/-- **What a run returns from a goal with the invariant**: the counter
grows, the mode stays, the result is below the new counter, its need is made
of fresh registers and those of the goal's need, has no register twice, and
looks at no axis `0`. -/
def CrOut (g : Gen (TreapMap mugF)) (gl : CGoal CSet) (g' : Gen (TreapMap mugF)) (nex : Next CSet) : Prop :=
  g.re ≤ g'.re ∧ g'.drop = false ∧ NextIn g'.re nex ∧ (∀ y, NMem nex.laz.ned y → g.re ≤ y ∨ GMem gl y) ∧
    Distinct nex.laz.ned ∧ CrLok nex.laz

/-- The same of a `NextL`, which is fork-free. -/
def CrRes (g : Gen (TreapMap mugF)) (gl : CGoal CSet) (g' : Gen (TreapMap mugF)) (nex : NextL CSet) : Prop :=
  ∃ n : Next CSet, nex = Next.toL n ∧ CrOut g gl g' n

/-! ## The `+copy` of two runs -/

/-! ## The Nock of the case (`tools/gen/runtwo.py`)

`cr2Head` is `[6 [5 [1 0] [0 471]] cr2Ind cr2Dir]`: the test `?~  info.nomm`,
the indirect call `cr2Ind` and the direct call `cr2Dir` (read from the
pill).  `cr2Ind` pushes the `next` of `+simple-next` and goes on with
`cr2Kf`: `+kerf` (arm `0xabb4` of the door's core, door arm `27572`), the two
`+re`, `+emit` of the call block, then `cr2Tail`: the run of `q` (`$` of the
`|^` core with `nomm` and `goal` edited), `cr2T2`: `+past` (door arm `7166`),
`cr2T3`: the run of `p` and `+copy` (door arm `220590`). -/

def cr2T3 : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 8) (C (C (A 9) (C (A 94) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 62)))))) (C (A 0) (A 2)))))))) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 0x7fea))) (C (A 0) (A 255)))))))))) (C (A 7) (C (C (A 10) (C (C (A 0x3ffe) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 0x55dae) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))))))))

def cr2T2 : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x2bfe) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 0x7fea)) (C (A 0) (A 0x7fee))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr2T3))))))))

def cr2Tail : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 0x7478656e)) (C (C (A 8) (C (C (A 9) (C (A 94) (C (A 0) (A 0x3fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 6)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))) (C (A 10) (C (C (A 58) (C (A 0) (A 0x3fd6))) (C (A 0) (A 63)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr2T2))))))))

def cr2Kf : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xabb4) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0xaaaa) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x6b6f6e)) (C (C (A 0) (A 6)) (C (C (A 0) (A 2)) (C (A 0) (A 29))))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x706f68)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 60))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr2Tail))))))))))))))))))))))))))))))))

def cr2Ind : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cr2Kf))))))))

def cr2Dir : Noun := (slot? 68709908471 comp.door).getD (A 0)

def cr2Head : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 471)))) (C cr2Ind cr2Dir))

theorem cr2_eq : crK2 = cr2Head := by kernel_rfl

theorem cr_disp_n2 (t mono goal region sup D : Noun) :
    nock (crSubj mono (C (A 2) t) goal region sup D) crDol
      = nock (crSubj mono (C (A 2) t) goal region sup D) crK2 := by
  nock_open crDol
  simp [nock_exec, crSubj, crTc, crT]

/-- The noun of an indirect call. -/
theorem cr2_noun (p q : Nomm) : (Nomm.n2 p q Option.none).toNoun = C (A 2) (C p.toNoun (C q.toNoun (A 0))) := rfl

/-- The test `?~  info.nomm` sends an indirect call to `cr2Ind`. -/
theorem cr2_ind (P Q mono goal region sup D : Noun) :
    nock (crSubj mono (C (A 2) (C P (C Q (A 0)))) goal region sup D) crK2
      = nock (crSubj mono (C (A 2) (C P (C Q (A 0)))) goal region sup D) cr2Ind := by
  rw [cr2_eq]
  unfold cr2Head
  simp [nock_exec, crSubj]

/-! ## From the call block on -/

/-! ## From `+kerf` on, and the whole case -/

/-- The call block `[~ [%nok s f p]~ %hop ~ t]`. -/
theorem cr_blob_nok_hop (s f d t : Nat) : Blob.toNoun ⟨[], [Pole.nok s f d], Termin.hop (jmp0 t)⟩
    = C (A 0) (C (C (C (A 0x6b6f6e) (C (A s) (C (A f) (A d)))) (A 0)) (C (A 0x706f68) (C (A 0) (A t)))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.nok, Jmp.toNoun, jmp0]

/-- The model of the indirect call, from `+kerf` on. -/
noncomputable def cr2KfM (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (region : List Nat) (nex : NextL CSet) :
    CM (TreapMap mugF) (NextL CSet) := do
  let (out, pro) ← kerf nex
  let rSub ← re
  let rFol ← re
  let o ← emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩
  let nexF ← runLC env msup q (CGoal.toL (CGoal.next (lazyReg rFol) (jmp0 o))) region
  let nexF ← pastL env.cod nexF p region
  let nexS ← runLC env msup p (CGoal.toL (CGoal.next (lazyReg rSub) nexF.th)) region
  copyL nexS nexF.laz

/-- **The model of the indirect call** (`callL` with `info = none`):
`+simple-next`, then `cr2KfM`. -/
theorem cr2_model (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet) (region : List Nat) :
    (runLC env msup (Nomm.n2 p q Option.none) goal region : CM (TreapMap mugF) (NextL CSet)) =
      simpleNextL goal >>= cr2KfM env msup p q region := rfl

/-- The hypotheses on the parts, as the case takes them: the link of `q`
and the shape of its result on every goal with the invariant, and the link
of `p` on every such goal. -/
structure Cr2Parts (env : CallEnv) (msup : Option Nomm) (ctx : Noun) (p q : Nomm) (region : List Nat) : Prop where
  runQ : ∀ s th g1, CrInv g1 (CGoal.next s th) → CompRunAtR (runLC env msup) ctx q (CGoal.toL (CGoal.next s th)) region g1
  resQ : ∀ s th g1 nex g2, CrInv g1 (CGoal.next s th) →
    runLC env msup q (CGoal.toL (CGoal.next s th)) region g1 = some (nex, g2) → CrRes g1 (CGoal.next s th) g2 nex
  runP : ∀ s th g1, CrInv g1 (CGoal.next s th) → CompRunAt ctx p (CGoal.toL (CGoal.next s th)) region g1

end Compiler
end Formalization
