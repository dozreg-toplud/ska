import lemmas.Ska.CompFrag
import lemmas.Run.Model.Ska.CompTop

/-!
# A model of the end of `+comp`: the subject's code and the renumbering

The arms that the final pass of `+compile-scc-in` (the gate `member` with
`done` set, its `finish` with no pessimized shape) runs after `run`, for a
fork-free lazy need and an empty `soft` map:

* `+collapse-shape`: `?>  =(~ args.then.nex)`, then `+need-ord-alloc-regs`
  of the shape that `+shape-collapse` gives.  `+shape-collapse` is not
  modelled: its product is the parameter `ord`, so that what is proved holds
  for every shape.
* `+bake-need` is not modelled.  The model of `finish` takes it as a
  parameter `bake`, and the theorems take the case where it bakes nothing
  (`bake ned = (ned, [])`) as an explicit hypothesis.
* `+coerce-lazy` with `+kern-need`, `+axe-in-less-cape`, `+axe-in-need`.
  With no fork and no bond its last two rolls do nothing; with `soft` empty
  the test `(~(has by soft.gen) o)` is false.  `+soft-done` folds over the
  empty `soft` and is the identity.
* `+to-straight` on its pure-renaming path (the input registers a run
  `[r0, r0+n)` and no proxies): the parameters and the body of each kept
  block through `+map-regs`, its terminator by `+chase-fin`.  `cond` is not
  modelled (it is empty on the fragment), so `proxies` is false.  On the
  other path (the inputs not such a run) the model returns `none`; the
  theorems prove that with nothing baked the inputs are always a run.

`~(rep by blocks)` folds in the treap's order; `HoonMapKeys` gives the keys
of a map in some order with membership as its only law, as `HoonSet` does
for sets, so the theorems hold for the real treap.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]


/-! ## `+need-ord-alloc-regs` -/


/-! ## `+axe-in-less-cape`, `+axe-in-need` -/

/-- The loop of `+axe-in-less-cape`. -/
def axeInCape (axe : Nat) (less : Cape) : Bool :=
  if _h : axe ≤ 1 then true else
  match less with
  | Cape.cell h t => if cap axe = 2 then axeInCape (mas axe) h else axeInCape (mas axe) t
  | _ => false
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+axe-in-less-cape`: `?<  =(0 axe)`. -/
def axeInLessCape (axe : Nat) (less : Cape) : Option Bool :=
  if axe = 0 then Option.none else some (axeInCape axe less)

/-- The loop of `+axe-in-need` (Hoon line 7879).  `none` is the crash `%lax-in-a-shape`: the need a function
is entered with holds no `%lax`. -/
def axeInNeedL (axe : Nat) (ned : Need) : Option Bool :=
  if _h : axe ≤ 1 then some true else
  match ned with
  | Need.lax _ _ _ _ => Option.none
  | Need.pair p q => if cap axe = 2 then axeInNeedL (mas axe) p else axeInNeedL (mas axe) q
  | Need.both _ h t => if cap axe = 2 then axeInNeedL (mas axe) h else axeInNeedL (mas axe) t
  | Need.none => some false
  | Need.this _ => some false
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-! ## `+kern-need` -/




/-! ## `+coerce-lazy` -/

/-- The looks of `+coerce-sure` (Hoon line 6803): those not known to be there from the
bell's cape, nor from the input need. -/
def coerceLok (lok : S) (less : Cape) (ned : Need) : Option S :=
  (HoonSet.toList lok).foldl (fun acc axe => acc.bind fun s =>
    (axeInLessCape axe less).bind fun inLess =>
      if inLess then some s else
      if axe = 0 then Option.none else
      (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe) (some HoonSet.empty)

/-- `down` of `sure-loop`: `.up` one level down, into the head (`a = 2`) or
the tail (`a = 3`). -/
def upDown (up : Option (Nat × Nat)) (a : Nat) : Option (Nat × Nat) :=
  up.map fun u => (u.1, Hoon.pegF u.2 a)

/-- `sure-loop` at a `%none` part of the input need, in a block that is no soft label: `gen` on a `%none`
target, else the target wrapped at the axis of `.up` (`ned-up`, the loop of
`+from-sure`) is kerned from the register of `.up`. -/
def sureNone (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) : CM Map Unit :=
  if tgt = Need.none then pure () else
  match up with
  | Option.none => crashM
  | some (r, a) => do let ops ← kernNeed r (fromPath tgt a); addOps o ops

/-- The loop `sure-loop` of `+coerce-sure` (Hoon line 6821) in a block that is no soft label: the input need
`ned` against the need `tgt` the code wants, ops into block `o`.  `up` is `.up`: the register
of the nearest `%both` above and the axis of `ned` in it.  A `%lax` in the input need is the crash
`%lax-in-a-shape`; a `%lax` target is met with the parts where the input has parts, with the noun where it
has it whole. -/
def sureLoop (o : Nat) : Option (Nat × Nat) → Need → Need → CM Map Unit
  | up, Need.none, tgt => sureNone o up tgt
  | _, Need.lax _ _ _ _, _ => crashM
  | _, Need.this r, tgt => do let ops ← kernNeed r tgt; addOps o ops
  | up, Need.pair p q, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.lax g r th tt => do
          addOps o (laxPartsOps g r)
          sureLoop o (upDown up 2) p th
          sureLoop o (upDown up 3) q tt
      | Need.pair tp tq => do sureLoop o (upDown up 2) p tp; sureLoop o (upDown up 3) q tq
      | _ => sureNone o up tgt
  | _, Need.both r h t, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.this d => if r = d then crashM else addOps o [Pole.mov r d]
      | Need.lax g d th tt => addOps o (laxWholeOps r g d th tt)
      | Need.pair tp tq => do sureLoop o (some (r, 2)) h tp; sureLoop o (some (r, 3)) t tq
      | Need.both d th tt =>
          if r = d then crashM else do
            addOps o [Pole.mov r d]
            sureLoop o (some (r, 2)) h th
            sureLoop o (some (r, 3)) t tt

/-- `+coerce-sure` (Hoon line 6789) in a block that is no soft label: the sure need `laz` of the subject in
block `o`, met from the registers `ned` that the function is entered with. -/
def coerceLazy (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) : CM Map Unit := do
  let lok ← (fun g => (coerceLok laz.lok less ned).map fun l => (l, g) : CM Map S)
  let (tgt, lop) ← sureRequireLook ⟨laz.ned, lok⟩
  addOps o lop
  sureLoop o Option.none ned tgt

/-! ## `+to-straight` -/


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


/-- `+count-args`. -/
def countArgs : NeedOrd → Nat
  | NeedOrd.none => 0
  -- on a `%lax` the Hoon crashes (`%lax-in-a-shape`): the callers test `ordHasLax` before
  | NeedOrd.lax h t => countArgs h + countArgs t
  | NeedOrd.this => 1
  | NeedOrd.pair p q => countArgs p + countArgs q
  | NeedOrd.both h t => countArgs h + countArgs t + 1

/-- The shape holds a `%lax`: where `+count-args`, `+rewrite-input` and the other readers of the shape of a
function crash (`%lax-in-a-shape`). -/
def ordHasLax : NeedOrd → Bool
  | NeedOrd.none => false
  | NeedOrd.this => false
  | NeedOrd.pair p q => ordHasLax p || ordHasLax q
  | NeedOrd.both h t => ordHasLax h || ordHasLax t
  | NeedOrd.lax _ _ => true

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

/-- `+to-straight` of `[%next [[ned ~] ~ ~] ~ o]`, on its pure-renaming path;
`none` on the other path. -/
def toStraight [HoonMapKeys Map] (blocks : Map Blob) (ned : Need) (o : Nat) : Option (Straight Map) :=
  let ins := flattenNeed ned
  let r0 := ins.headD 0
  let n := ins.length
  if isRun ins r0 0 = false then Option.none else
  if ordHasLax (needToOrd ned) then Option.none else
  (HoonMap.get blocks o).bind fun start =>
    let bs := HoonMap.put (HoonMap.del blocks o) 0 start
    (renameBlocks bs (renReg r0 n)).map fun new =>
      ⟨needToOrd ned, countArgs (needToOrd ned), new⟩

/-! ## The final pass -/


/-- The final pass of `member` in `+compile-scc-in` for a function alone in
its SCC, on the nomm `nm`: `run` for `%done`, `+collapse-shape` with the
shape `ord`, `bake` (a parameter for `+bake-need`), `+coerce-lazy`,
`+soft-done` (the identity), the baked immediates into block `o`, and
`+to-straight`. -/
def finish [HoonMapKeys Map] (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (Straight Map) :=
  (run nm (CGoal.done : CGoal S) gen0).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    (needOrdAllocRegs ord g1).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazy nedFinal nex.th.there nex.laz less g2).bind fun (_, g3) =>
        (addOps nex.th.there (bak.2.map fun (r, v) => Pole.imm v r) g3).bind fun (_, g4) =>
          toStraight g4.blocks bak.1 nex.th.there

end Comp
end SkaModel
end Formalization
