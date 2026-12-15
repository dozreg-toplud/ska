import lemmas.Ska.CompSimOps
import lemmas.Ska.SockFacts
import lemmas.Hoon.Axis
import lemmas.Hoon.Bits
import lemmas.Run.Model.Ska.CompModel

/-!
# A model of `+comp` for nomm without calls, hints and forks

The arms of the door `+comp` of `desk/lib/nock-compilation.hoon` that the
cases `[^ *]`, `%0`, `%1`, `%3`, `%4`, `%5`, `%7` and `%10` of `run` reach, each
as one Lean function with the arm's name, its case order and its order of
allocations, so that the registers and the block labels it hands out are
the Hoon's.

The fragment.  A nomm of these cases has no `%6`, so no lazy need ever has a
fork, and no hint, so none has a bond: every `need-lazy` here is
`[sure ~ ~]`, and the model of `need-lazy` is its `sure`.  Every arm that
tests `&(?=(~ fork.laz) ?=(~ bond.laz))` takes the branch that test selects,
and that branch is what is modelled.  Without calls the state's `soft` map
stays empty, so its tests (`(~(has by soft.gen) o)`) are false; `cache`
and `sofs` are neither read nor written, and are left out of `Gen`.  `tags`
and `cond` are in `Gen` for the arms that walk forks (`CompLazyArms.lean`);
the arms of this file leave them alone.  `+past` is modelled with `+hinted`; its branch for a hinted nomm
makes a bond and is not modelled.  It returns its `next` unchanged on every
pure nomm (`past_pure`), and wherever it returns at all (`past_some`).

What `none` means.  A model returns `none` where the Hoon crashes: a failed
`?>` or `?<`, `!!`, `got` on a missing key; and on the cases of `run` and
the branch of `+past` that are not modelled, so that no theorem about a
result of the model says anything about them.

Sets.  A `(set @)` is a treap; its noun depends only on its elements, but
`~(rep in s)` folds in the treap's order, and the registers that
`+sure-require-look` allocates follow that order.  `HoonSet` abstracts the
treap as `HoonMap` does the maps: `toList` is the order of `rep`, and the
laws are about membership only, so the theorems hold for the real treap.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-! ## Sets -/


variable {S : Type} [HoonSet S]



/-! ## Needs

    +$  need
      $~  [%none ~]
      $^  [p=need q=need]
      $%  [%both r=@uvre h=need t=need]
          [%this r=@uvre]
          [%none ~]
      ==
    +$  sure  [ned=need lok=(set @)]
-/


def Need.toNoun : Need → Noun
  | pair p q => C p.toNoun q.toNoun
  | both r h t => C (A Tag.both) (C (A r) (C h.toNoun t.toNoun))
  | lax g r h t => C (A Tag.lax) (C (A g) (C (A r) (C h.toNoun t.toNoun)))
  | this r => C (A Tag.this) (A r)
  | none => C (A Tag.none) (A 0)


def Sure.toNoun (s : Sure S) : Noun := C s.ned.toNoun (HoonSet.toNoun s.lok)


/-- A fork-free `need-lazy`, `[sure ~ ~]`. -/
def lazyNoun (s : Sure S) : Noun := C s.toNoun (C (A 0) (A 0))



/-- `+none-equivalent` on a fork-free lazy need. -/
def noneEquivalent (s : Sure S) : Bool :=
  decide (s.ned = Need.none) && HoonSet.small s.lok

/-! ## Goals and `next`

    +$  goal
      $%  [%pick z=jmp o=jmp]
          [%done ~]
          [%next laz=need-lazy then=jmp]
      ==
-/

inductive CGoal (S : Type) where
  | pick (z o : Jmp)
  | done
  | next (laz : Sure S) (th : Jmp)

def CGoal.toNoun : CGoal S → Noun
  | pick z o => C (A 0x6b636970) (C z.toNoun o.toNoun)
  | done => C (A 0x656e6f64) (A 0)
  | next laz th => C (A 0x7478656e) (C (lazyNoun laz) th.toNoun)

/-- `$next`: `[%next laz then]`. -/
structure Next (S : Type) where
  laz : Sure S
  /-- `then`. -/
  th : Jmp

def Next.goal (n : Next S) : CGoal S := CGoal.next n.laz n.th


/-! ## The state

    +$  line-short
      $:  re-gen=@uvre  bo-gen=_`@uwoo`1  id-gen=@uxid  mode=?(%drop %run)
          blocks=(map @uwoo blob)  tags=...  =cond  cache=...  soft=...  sofs=...
      ==
-/


variable {Map : Type → Type} [HoonMap Map]




/-- `+id`: a fresh region identifier (named so as not to hide `id`). -/
def freshId : CM Map Nat := fun g => some (g.id, { g with id := g.id + 1 })






/-- `+bomb`. -/
def bomb (miss : Option Nat) : CM Map (Next S) := do
  let o ← emit ⟨[], [], Termin.bom miss⟩
  pure ⟨Sure.bunt, jmp0 o⟩

/-- `+simple-next` (an arm of the `|^` of `run`, reading its goal). -/
def simpleNext (goal : CGoal S) : CM Map (Next S) :=
  match goal with
  | CGoal.next laz th => pure ⟨laz, th⟩
  | CGoal.done => do
      let r ← re
      let o ← emit ⟨[], [], Termin.don r⟩
      pure ⟨⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩
  | CGoal.pick z o => do
      let r ← re
      let o' ← emit ⟨[], [], Termin.brn r z o⟩
      pure ⟨⟨Need.this r, HoonSet.empty⟩, jmp0 o'⟩

/-! ## `+from` -/



/-- `+from` on a fork-free lazy need. -/
def «from» (axe : Nat) (laz : Sure S) : Option (Sure S) := fromSure axe laz

/-! ## `+split` -/





/-- `+split` on a fork-free lazy need. -/
def split (nex : Next S) : CM Map (Sure S × Sure S × Nat) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  let (h, t) ← splitSure nex.laz o
  pure (h, t, o)

/-! ## `+into`

`+into` is the `+split` of Nock 10: the need of the edited noun, as the need
of the donor (the noun put at the axis) and the need of the recipient (the
noun it is put into). -/









/-- `+into` on a fork-free lazy need. -/
def into (nex : Next S) (axe : Nat) : CM Map (Sure S × Sure S × Nat) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  let (d, r) ← intoSure axe nex.laz o
  pure (d, r, o)

/-! ## `+copy` -/


/-- `+copy-lazy` on fork-free lazy needs. -/
def copyLazy (o : Nat) (first second : Sure S) : CM Map (Sure S) := do
  let (ned, ops) ← copyNeed first.ned second.ned []
  addOps o ops
  pure ⟨ned, HoonSet.uni first.lok second.lok⟩

/-- `+copy`. -/
def copy (first : Next S) (second : Sure S) : CM Map (Next S) := do
  let o ← emit ⟨[], [], Termin.hop first.th⟩
  let laz ← copyLazy o first.laz second
  pure ⟨laz, jmp0 o⟩

/-! ## Looks, constants and atoms -/







/-- `+mede` on a fork-free lazy need (`+walk-lazy` calls its gate once). -/
def mede (th : Jmp) (som : Noun) (laz : Sure S) : CM Map Nat := do
  let o ← emit ⟨[], [], Termin.hop th⟩
  let g ← get
  if g.drop then pure o else do
    let ned ← sureRequireLook laz
    medeLoop o som ned
    pure o

/-- `+collapse-lazy-atom` on a fork-free lazy need. -/
def collapseLazyAtom (nex : Next S) : CM Map (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalent nex.laz then pure Option.none else do
  let nedSure ← sureRequireLook nex.laz
  let (r, there) ← (match nedSure with
    | Need.this r => pure (r, nex.th.there)
    | Need.none => do let r ← re; pure (r, nex.th.there)
    | Need.pair _ _ => do
        let r ← re
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o)
    | Need.both r _ _ => do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o) : CM Map (Nat × Nat))
  let g ← get
  if g.drop then pure (some (r, there)) else do
    let ned' ← sureRequireLook ⟨Need.this r, nex.laz.lok⟩
    match ned' with
    | Need.none => pure (some (r, there))
    | Need.this r' =>
        if r = r' then pure (some (r, there)) else do
          addOps there [Pole.mov r r']
          pure (some (r, there))
    | _ => do
        crashNeed there (Sum.inr r) ned'
        pure (some (r, there))


/-! ## `+hinted` and `+past` -/

/-! The cords of the hint tags `+hinted` tests. -/
namespace HintTag
end HintTag





/-- `+past` on a fork-free lazy need.  When the need asks something and
`nom` is hinted, the Hoon parks the need in a bond behind a new block; a
fork-free need has no bond, so that branch is not modelled (`none`, as the
cases of `run` that are not modelled).  Every other branch returns `nex`. -/
def past (cod : Bell → Option Bool) (nex : Next S) (nom : Nomm) : CM Map (Next S) :=
  if nex.laz.ned = Need.none ∧ HoonSet.small nex.laz.lok = true then pure nex else
  match hinted cod nom with
  | some false => pure nex
  | _ => fun _ => Option.none

/-- The code table the model of `run` hands `+past`.  `+hinted` reads the
table only at a `%2` with a callee, which no nomm the model compiles has
(`run` is `none` on `%2`); on the others the answer does not depend on the
table (`hinted_pure`). -/
def noCode : Bell → Option Bool := fun _ => Option.none

/-! ## `run` -/


/-- `run` of `+comp`, for the cases `[^ *]`, `%0`, `%1`, `%3`, `%4`, `%5`,
`%7`, `%10` (the parameters `mono`, `region`, `sup` are read by no case of the
fragment).  The case `%10` follows f6a76c2: the recipient `q` is computed
first and the donor `v` second, as in `+mink`.  `none` on the other cases: they are not modelled. -/
def run : Nomm → CGoal S → CM Map (Next S)
  | Nomm.cons p q, goal => do
      let goal ← (match goal with
        | CGoal.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoal.next (lazyReg r) (jmp0 o))
        | g => pure g : CM Map (CGoal S))
      match goal with
      | CGoal.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← run q (CGoal.next Sure.bunt (jmp0 o))
          let nex2 ← past noCode nex2 p
          let nex1 ← run p (CGoal.next Sure.bunt nex2.th)
          copy nex1 nex2.laz
      | CGoal.next laz th => do
          let (hed, tel, o) ← split ⟨laz, th⟩
          let nexh ← past noCode ⟨hed, jmp0 o⟩ q
          let nex2 ← run q (CGoal.next tel nexh.th)
          let nex2 ← past noCode nex2 p
          let nex1 ← run p (CGoal.next nexh.laz nex2.th)
          copy nex1 nex2.laz
      | CGoal.done => fun _ => Option.none
  | Nomm.n0 ax, goal =>
      if ax = 0 then bomb (match goal with | CGoal.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNext goal
        if ax = 1 then pure nex else
        match «from» ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | Nomm.n1 k, goal =>
      match goal with
      | CGoal.done => do
          let r ← re
          let o ← emit ⟨[], [Pole.imm k r], Termin.don r⟩
          pure ⟨Sure.bunt, jmp0 o⟩
      | CGoal.pick z o =>
          if k = A 0 then pure ⟨Sure.bunt, z⟩
          else if k = A 1 then pure ⟨Sure.bunt, o⟩
          else bomb Option.none
      | CGoal.next laz th => do
          let o ← mede th k laz
          pure ⟨Sure.bunt, jmp0 o⟩
  | Nomm.n3 p, goal =>
      match goal with
      | CGoal.next laz th =>
          if noneEquivalent laz then run p (CGoal.next laz th) else do
            let a ← collapseLazyAtom ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                run p (CGoal.next (lazyReg r') (jmp0 oc))
      | CGoal.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          run p (CGoal.next (lazyReg r) (jmp0 oc))
      | CGoal.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          run p (CGoal.next (lazyReg r) (jmp0 oc))
  | Nomm.n4 p, goal =>
      match goal with
      | CGoal.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          run p (CGoal.next (lazyReg arg) (jmp0 o))
      | CGoal.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          run p (CGoal.next (lazyReg arg) (jmp0 o'))
      | CGoal.next laz th => do
          let a ← collapseLazyAtom ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          run p (CGoal.next (lazyReg arg) (jmp0 o))
  | Nomm.n5 p q, goal => do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoal.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | CGoal.done => do
            let (o0, o1) ← doneBlocks
            emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
        | CGoal.next laz th => do
            let a ← collapseLazyAtom ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
      let nexq ← run q (CGoal.next (lazyReg rq) (jmp0 o))
      let nexq ← past noCode nexq p
      let nexp ← run p (CGoal.next (lazyReg rp) nexq.th)
      copy nexp nexq.laz
  | Nomm.n7 p q, goal => do
      let nex ← run q goal
      run p nex.goal
  | Nomm.n10 a v q, goal => do
      let next ← simpleNext goal
      let (don, rec, o) ← into next a
      let nexR ← past noCode ⟨rec, jmp0 o⟩ v
      let nexDon ← run v (CGoal.next don nexR.th)
      let nexDon ← past noCode nexDon q
      let nexRec ← run q (CGoal.next nexR.laz nexDon.th)
      copy nexRec nexDon.laz
  | _, _ => fun _ => Option.none

end Comp
end SkaModel
end Formalization
