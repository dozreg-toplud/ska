import lemmas.Ska.Types
import lemmas.Run.Model.Ska.CompStraightMap

/-! # `+to-straight` with `+chase` (track MOD, 2026-12-17)

The model of the arm `+to-straight` (Hoon line 6959 of `desk/lib/nock-compilation.hoon`) with the arms of its core:
`+bypassable` (7034), `+chase` (7043), `+chase-fin` (7055), `+rer` (7079), `+rewrite-input` (7089), `+rewrite-par`,
`+rewrite-body`, `+rewrite-op`, `+rewrite-fin`, `+rewrite-jump`, `+rewrite-hop`, `+rewrite-args` (to 7328), and
`+count-args` (7416).  `toStraightF` is the whole arm: the renaming path when the inputs are a run of registers and
there is no proxy register (`+map-regs` with `ren`, the terminator by `+chase-fin`), else the map path, which numbers
the registers afresh in the order `~(rep by blocks)` meets them.  The text was `lemmas/Ska/CompTop.lean` and
`lemmas/Ska/CompStraightMap.lean` (behind the old chain, which does not build); it was read against the Hoon again.

`+chase` is the one loop of the finish that is not structural: it follows hops through bypassable blocks.  It is a
`partial_fixpoint` in `Option`, as the loops of `lemmas/Run/Run.lean` are: `none` is a crash or a cycle of empty hops
(on which the Hoon does not return).  `chase.eq_1` unfolds it.

Crash sites (each is `none` here, at the same place):
* `+to-straight`: `(~(got by blocks) then.nex)` (6991).
* `+chase`: `(~(got by blocks) there.j)` (7047); `?>  ?=(~ args.j)` (7050).
* `+rewrite-input`: `?>  =(0 re-gen.gen)` (7092); `%lax-in-a-shape` (7098).
* `+count-args`: `%lax-in-a-shape` (7424).
* A terminator `%lti` is not in the `termin` of `+comp` (it is of `termin-out`): `none` in `chaseFin` and `rewriteFin`.

A CHANGE against the old text: `countArgs` gives `none` on a `%lax` (it gave the sum of the parts, and its callers
tested `ordHasLax` first).  `+to-straight` reads it on the product of `+rewrite-input`, which holds no `%lax`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## `+bypassable`, `+chase`, `+chase-fin` -/

/-- `+bypassable`. -/
def bypassable (branch : Bool) (b : Blob) : Bool :=
  match b.par, b.body, b.fin with
  | [], [], Termin.hop t => !branch || t.args.isEmpty
  | _, _, _ => false

/-- `+chase`: a jump past the bypassable blocks. -/
def chase (bs : Map Blob) (branch : Bool) (j : Jmp) : Option Jmp :=
  (HoonMap.get bs j.there) >>= fun b =>
    match b.fin with
    | Termin.hop t =>
        if bypassable branch b then (if j.args = [] then chase bs branch t else Option.none)
        else some j
    | _ => some j
partial_fixpoint

/-- The renaming of `+to-straight` on a run `[r0, r0+n)` of inputs. -/
def renReg (r0 n r : Nat) : Nat := if r < r0 then r + n else if r < r0 + n then r - r0 else r



/-- `+chase-fin`.  A block of `+comp` has no `%lti` (that is `termin-out`). -/
def chaseFin (bs : Map Blob) (ren : Nat → Nat) : Termin → Option Termin
  | Termin.clq s z o => (chase bs true z).bind fun z' => (chase bs true o).bind fun o' =>
      some (Termin.clq (ren s) (renJmp ren z') (renJmp ren o'))
  | Termin.eqq l r z o => (chase bs true z).bind fun z' => (chase bs true o).bind fun o' =>
      some (Termin.eqq (ren l) (ren r) (renJmp ren z') (renJmp ren o'))
  | Termin.brn s z o => (chase bs true z).bind fun z' => (chase bs true o).bind fun o' =>
      some (Termin.brn (ren s) (renJmp ren z') (renJmp ren o'))
  | Termin.brz s z o => (chase bs true z).bind fun z' => (chase bs true o).bind fun o' =>
      some (Termin.brz (ren s) (renJmp ren z') (renJmp ren o'))
  | Termin.hop t => (chase bs false t).bind fun t' => some (Termin.hop (renJmp ren t'))
  | Termin.jmp a v => some (Termin.jmp a (v.map ren))
  | Termin.jmf a v n => some (Termin.jmf a (v.map ren) n)
  | Termin.jsp a s => some (Termin.jsp a (ren s))
  | Termin.jsf a s n => some (Termin.jsf a (ren s) n)
  | Termin.don s => some (Termin.don (ren s))
  | Termin.bom Option.none => some (Termin.bom Option.none)
  | Termin.bom (some x) => (chase bs true ⟨[], x⟩).bind fun j => some (Termin.bom (some j.there))
  | Termin.lti _ _ _ _ => Option.none

/-- `+count-args` (Hoon line 7416).  `none` is the crash `%lax-in-a-shape`. -/
def countArgs : NeedOrd → Option Nat
  | NeedOrd.none => some 0
  | NeedOrd.this => some 1
  | NeedOrd.pair p q => (countArgs p).bind fun a => (countArgs q).map fun b => a + b
  | NeedOrd.both h t => (countArgs h).bind fun a => (countArgs t).map fun b => a + b + 1
  | NeedOrd.lax _ _ => Option.none

/-- Whether the registers are the run `r0, r0+1, ..` (the loop `run` of
`+to-straight`). -/
def isRun : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | r :: rs, r0, i => r == r0 + i && isRun rs r0 (i + 1)

/-- One kept block, renamed, with its terminator chased. -/
def keepBlock (bs : Map Blob) (ren : Nat → Nat) (k : Nat) (b : Blob) : Option (Option Blob) :=
  if k ≠ 0 ∧ bypassable true b then some Option.none else
  (chaseFin bs ren b.fin).map fun fin => some ⟨b.par.map ren, b.body.map (renPole ren), fin⟩

/-- The fold `~(rep by blocks)` of the renaming path. -/
def renameBlocks [HoonMapKeys Map] (bs : Map Blob) (ren : Nat → Nat) : Option (Map Blob) :=
  (HoonMapKeys.keys bs).foldl (fun acc k => acc.bind fun new =>
    (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
      match kb with
      | Option.none => new
      | some b1 => HoonMap.put new k b1) (some HoonMap.empty)

/-! ## The map path -/

/-- The state of the map path: `re-gen` and the map `m` from old registers
to new ones. -/
abbrev RM (Map : Type → Type) := StateT (Nat × Map Nat) Option

/-- An `Option` as a step of `RM`. -/
def liftR {α : Type} (x : Option α) : RM Map α := fun st => x.map fun a => (a, st)


/-- `+rer`: the new name of a register, unproxied first when there are
proxies; by `ren` when the inputs are a run, else through `m`, allocating
the next number at the first meeting. -/
def rer (cond : Map (Nat × List Nat)) (proxies run : Bool) (ren : Nat → Nat) (r : Nat) : RM Map Nat :=
  fun st =>
    let r := if proxies then unproxy cond r else r
    if run then some (ren r, st) else
    match HoonMap.get st.2 r with
    | some r1 => some (r1, st)
    | Option.none => some (st.1, (st.1 + 1, HoonMap.put st.2 r st.1))

section Rewrite
variable (rr : Nat → RM Map Nat)

/-- The loop of `+rewrite-input`. -/
def rewriteInputGo : Need → RM Map NeedOrd
  | Need.none => pure NeedOrd.none
  | Need.lax _ _ _ _ => fun _ => Option.none
  | Need.this r => do
    let _ ← rr r
    pure NeedOrd.this
  | Need.pair p q => do
    let l ← rewriteInputGo p
    let r ← rewriteInputGo q
    pure (NeedOrd.pair l r)
  | Need.both r h t => do
    let _ ← rr r
    let h' ← rewriteInputGo h
    let t' ← rewriteInputGo t
    pure (NeedOrd.both h' t')

/-- `+rewrite-input`, with its assertion that nothing was numbered yet. -/
def rewriteInput (ned : Need) : RM Map NeedOrd := fun st =>
  if st.1 = 0 then rewriteInputGo rr ned st else Option.none

/-- `+rewrite-par`: `?:  =(~ par)  [~ gen]` and a `spin` from the left,
which is `mapM`. -/
def rewritePar (par : List Nat) : RM Map (List Nat) := par.mapM rr

/-- `+rewrite-op`, the fields in the Hoon's order. -/
def rewriteOp : Pole → RM Map Pole
  | Pole.imm n d => do let d1 ← rr d; pure (Pole.imm n d1)
  | Pole.mov s d => do let s1 ← rr s; let d1 ← rr d; pure (Pole.mov s1 d1)
  | Pole.inc s d => do let s1 ← rr s; let d1 ← rr d; pure (Pole.inc s1 d1)
  | Pole.con h t d => do let h1 ← rr h; let t1 ← rr t; let d1 ← rr d; pure (Pole.con h1 t1 d1)
  | Pole.hed s d => do let s1 ← rr s; let d1 ← rr d; pure (Pole.hed s1 d1)
  | Pole.tal s d => do let s1 ← rr s; let d1 ← rr d; pure (Pole.tal s1 d1)
  | Pole.cel p => do let p1 ← rr p; pure (Pole.cel p1)
  | Pole.lob p => do let p1 ← rr p; pure (Pole.lob p1)
  | Pole.equ l r => do let l1 ← rr l; let r1 ← rr r; pure (Pole.equ l1 r1)
  | Pole.hsp n f => pure (Pole.hsp n f)
  | Pole.hse n f => pure (Pole.hse n f)
  | Pole.hdp n p f => do let p1 ← rr p; pure (Pole.hdp n p1 f)
  | Pole.hde n p f => do let p1 ← rr p; pure (Pole.hde n p1 f)
  | Pole.hmp a v f => do let v1 ← rewritePar rr v; pure (Pole.hmp a v1 f)
  | Pole.hme a v f => do let v1 ← rewritePar rr v; pure (Pole.hme a v1 f)
  | Pole.hcp n f => pure (Pole.hcp n f)
  | Pole.hce n f => pure (Pole.hce n f)
  | Pole.spy e p d => do let e1 ← rr e; let p1 ← rr p; let d1 ← rr d; pure (Pole.spy e1 p1 d1)
  | Pole.nok u f d => do let u1 ← rr u; let f1 ← rr f; let d1 ← rr d; pure (Pole.nok u1 f1 d1)
  | Pole.cal a v d => do let v1 ← rewritePar rr v; let d1 ← rr d; pure (Pole.cal a v1 d1)
  | Pole.caf a v d n => do let v1 ← rewritePar rr v; let d1 ← rr d; pure (Pole.caf a v1 d1 n)
  | Pole.cam a v d k => do let v1 ← rewritePar rr v; let d1 ← rr d; pure (Pole.cam a v1 d1 k)
  | Pole.csl a s d => do let s1 ← rr s; let d1 ← rr d; pure (Pole.csl a s1 d1)
  | Pole.csf a s d n => do let s1 ← rr s; let d1 ← rr d; pure (Pole.csf a s1 d1 n)
  | Pole.csm a s d k => do let s1 ← rr s; let d1 ← rr d; pure (Pole.csm a s1 d1 k)

/-- `+rewrite-body`. -/
def rewriteBody (bod : List Pole) : RM Map (List Pole) := bod.mapM (rewriteOp rr)

/-- `+rewrite-args`. -/
def rewriteArgs (j : Jmp) : RM Map Jmp :=
  if j.args = [] then pure j else do
    let args1 ← j.args.mapM fun a => match a with
      | Option.none => pure Option.none
      | some r => do let r1 ← rr r; pure (some r1)
    pure ⟨args1, j.there⟩

variable (bs : Map Blob)

/-- `+rewrite-jump`: a branch edge, chased, then its arguments renamed. -/
def rewriteJump (j : Jmp) : RM Map Jmp := do
  let j ← liftR (chase bs true j)
  rewriteArgs rr j

/-- `+rewrite-hop`: a hop edge. -/
def rewriteHop (j : Jmp) : RM Map Jmp := do
  let j ← liftR (chase bs false j)
  rewriteArgs rr j

/-- `+rewrite-fin`.  A block of `+comp` has no `%lti`. -/
def rewriteFin : Termin → RM Map Termin
  | Termin.clq s z o => do
    let s1 ← rr s; let z1 ← rewriteJump rr bs z; let o1 ← rewriteJump rr bs o
    pure (Termin.clq s1 z1 o1)
  | Termin.eqq l r z o => do
    let l1 ← rr l; let r1 ← rr r; let z1 ← rewriteJump rr bs z; let o1 ← rewriteJump rr bs o
    pure (Termin.eqq l1 r1 z1 o1)
  | Termin.brn s z o => do
    let s1 ← rr s; let z1 ← rewriteJump rr bs z; let o1 ← rewriteJump rr bs o
    pure (Termin.brn s1 z1 o1)
  | Termin.brz s z o => do
    let s1 ← rr s; let z1 ← rewriteJump rr bs z; let o1 ← rewriteJump rr bs o
    pure (Termin.brz s1 z1 o1)
  | Termin.hop t => do let t1 ← rewriteHop rr bs t; pure (Termin.hop t1)
  | Termin.jmp a v => do let v1 ← rewritePar rr v; pure (Termin.jmp a v1)
  | Termin.jmf a v n => do let v1 ← rewritePar rr v; pure (Termin.jmf a v1 n)
  | Termin.jsp a s => do let s1 ← rr s; pure (Termin.jsp a s1)
  | Termin.jsf a s n => do let s1 ← rr s; pure (Termin.jsf a s1 n)
  | Termin.don s => do let s1 ← rr s; pure (Termin.don s1)
  | Termin.bom Option.none => pure (Termin.bom Option.none)
  | Termin.bom (some x) => do
    let j ← liftR (chase bs true ⟨[], x⟩)
    pure (Termin.bom (some j.there))
  | Termin.lti _ _ _ _ => fun _ => Option.none

/-- One block of the map path: parameters, body, terminator. -/
def rewriteBlob (b : Blob) : RM Map Blob := do
  let par1 ← rewritePar rr b.par
  let body1 ← rewriteBody rr b.body
  let fin1 ← rewriteFin rr bs b.fin
  pure ⟨par1, body1, fin1⟩

/-- The fold `~(rep by blocks)` of the map path, from the state `st0`
that `+rewrite-input` left. -/
def mapBlocks [HoonMapKeys Map] (st0 : Nat × Map Nat) : Option (Map Blob) :=
  ((HoonMapKeys.keys bs).foldl (fun acc k => acc.bind fun (new, st) =>
    (HoonMap.get bs k).bind fun b =>
      if k ≠ 0 ∧ bypassable true b then some (new, st) else
      (rewriteBlob rr bs b st).map fun (b1, st1) => (HoonMap.put new k b1, st1))
    (some (HoonMap.empty, st0))).map Prod.fst

end Rewrite

/-- `!=(~ cond.gen)`: some proxy register exists. -/
def hasProxies [HoonMapKeys Map] (cond : Map (Nat × List Nat)) : Bool :=
  !(HoonMapKeys.keys cond).isEmpty

/-- **`+to-straight`** of `[%next [[ned ~] ~ ~] ~ o]` with the proxy map
`cond`: the renaming path when the inputs are a run and there is no proxy,
the map path otherwise. -/
def toStraightF [HoonMapKeys Map] (cond : Map (Nat × List Nat)) (blocks : Map Blob) (ned : Need) (o : Nat) :
    Option (Straight Map) :=
  let ins := flattenNeed ned
  let r0 := ins.headD 0
  let n := ins.length
  let run := isRun ins r0 0
  let proxies := hasProxies cond
  (HoonMap.get blocks o).bind fun start =>
    let bs := HoonMap.put (HoonMap.del blocks o) 0 start
    let rr := rer cond proxies run (renReg r0 n)
    (rewriteInput rr ned (0, HoonMap.empty)).bind fun (input, st) =>
      (countArgs input).bind fun nargs =>
      if run && !proxies then
        (renameBlocks bs (renReg r0 n)).map fun new => ⟨input, nargs, new⟩
      else
        (mapBlocks rr bs st).map fun new => ⟨input, nargs, new⟩

end Comp
end SkaModel
end Formalization
