import proofs.Model.Ska.CoerceLazy
import proofs.Model.Ska.CoerceSoft

/-! Entry coercion for a split worker. Until a whole register is available,
each target may force reconstruction. Once the source is a %both, the
ordinary loop has an ancestor for every pair it visits below that register. -/
namespace Formalization.SkaModel.Comp
open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

def rebuildS (o blk : Nat) (sof : Option SoftPart) (x : Nat) (p q tgt : Need) : CMS Map Unit := do
  let (wal, ops, r) ← liftS (softConsM [] (.pair p q) 1 Sock.dunno)
  if !wal.isEmpty then crashS else do
    sureLoopS o blk sof none x (.both r p q) tgt
    liftS (addOps blk ops)

def workerLoopS (o blk : Nat) (sof : Option SoftPart) : Nat → Need → Need → CMS Map Unit
  | x, .pair p q, tgt =>
    match tgt with
    | .none => pure ()
    | .lax i j u v => do
      liftS (addOps blk (laxPartsOps i j))
      workerLoopS o blk sof (xDown sof x 2) p u
      workerLoopS o blk sof (xDown sof x 3) q v
    | .pair u v => do
      workerLoopS o blk sof (xDown sof x 2) p u
      workerLoopS o blk sof (xDown sof x 3) q v
    | _ => rebuildS o blk sof x p q tgt
  | x, n, t => sureLoopS o blk sof none x n t

def workerSureS (ned : Need) (o : Nat) (sur : Sure S) (less : Cape) : CMS Map Unit := do
  let sof ← sofpGet o
  let sane ← (match sof with
    | Option.none => pure true
    | some _ => softSane o sur : CMS Map Bool)
  if !sane then crashS else do
  let blk := match sof with
    | Option.none => o
    | some p => p.o
  let lok ← liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM Map S)
  let (opn, pre) := laxOpen ned sur.ned (looks lok)
  let (tgt, lop) ← liftS (sureRequireLook ⟨opn, lok⟩)
  let lop := pre ++ lop
  if sof.isSome && !lop.isEmpty then crashS else do
  liftS (addOps blk lop)
  workerLoopS o blk sof 1 ned tgt

/-- **`+coerce-lazy`** reading `sofp.gen`: the sure need at the block of the `next`, then
each entry at its block, in the order of the list. -/
def workerLazyS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) : CMS Map Unit := do
  workerSureS ned o laz.sure less
  walkEntsS (fun o s => workerSureS ned o s less) laz.ents

end Formalization.SkaModel.Comp
