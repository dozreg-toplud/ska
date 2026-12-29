import proofs.Sound.Compile.FinCoWalk
import proofs.Sound.Workers.RebuildOps

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

def rebuildG (o x : Nat) (p q tgt : Need) : CM TM Unit := do
  let (wal, ops, r) ← softConsM [] (.pair p q) 1 Sock.dunno
  if !wal.isEmpty then crashM else do
    sureLoopG o none x (.both r p q) tgt
    addOps o ops

def workerLoopG (o : Nat) : Nat → Need → Need → CM TM Unit
  | x, .pair p q, tgt =>
    match tgt with
    | .none => pure ()
    | .lax i j u v => do
      addOps o (laxPartsOps i j)
      workerLoopG o 1 p u
      workerLoopG o 1 q v
    | .pair u v => do
      workerLoopG o 1 p u
      workerLoopG o 1 q v
    | _ => rebuildG o x p q tgt
  | x, n, t => sureLoopG o none x n t

theorem rebuildS_block (o x : Nat) (p q tgt : Need) :
    rebuildS o o none x p q tgt = (liftS (rebuildG o x p q tgt) : CMS TM Unit) := by
  unfold rebuildS rebuildG
  rw [liftS_bind]
  congr 1
  funext a
  obtain ⟨wal,ops,r⟩ := a
  dsimp only
  split
  · exact liftS_crash'.symm
  · rw [liftS_bind, sureLoopS_block]

theorem workerLoopS_block (o : Nat) (x : Nat) (nd tgt : Need) :
    workerLoopS o o none x nd tgt = (liftS (workerLoopG o x nd tgt) : CMS TM Unit) := by
  induction nd generalizing x tgt with
  | pair p q ih jh =>
    cases tgt with
    | none => exact (liftS_pure' ()).symm
    | pair | lax => simp only [workerLoopS, workerLoopG, liftS_bind, xDown, ih, jh]
    | this | both =>
      simp only [workerLoopS, workerLoopG]
      exact rebuildS_block o x p q _
  | _ =>
    simp only [workerLoopS,workerLoopG]
    exact sureLoopS_block o _ _ _ _

/-- For form selection, a reconstructed parent behaves as an available
whole register. Its index is irrelevant to the choice of flags. -/
def formSource : Need → Need → Need
  | .pair p q, .both _ _ _ => .both 0 p q
  | .pair p q, .pair a b | .pair p q, .lax _ _ a b => .pair (formSource p a) (formSource q b)
  | n,_ => n

def workerGate (ned : Need) (less : Cape) (o : Nat) (sur : Sure LS) : CM TM Unit := do
  let lok ← (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS)
  let (opn, pre) := laxOpen ned sur.ned (looks lok)
  let (tgt, lop) ← sureRequireLook ⟨opn, lok⟩
  addOps o (pre ++ lop)
  workerLoopG o 1 ned tgt

theorem workerSureS_block {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    (hp : HoonMap.get s.sofp o = none) (h : workerSureS ned o sur less s = some ((), s')) :
    ∃ g', workerGate ned less o sur s.g = some ((), g') ∧ s' = ⟨g', s.soft, s.sofp⟩ := by
  unfold workerSureS at h
  obtain ⟨sof, s0, h0, ha⟩ := bindS_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := h0
  rw [hp] at h0'
  cases h0'
  obtain ⟨sane, s1, h1, hb⟩ := bindS_some ha
  have hs := pureS_some h1
  rw [hs.1, hs.2] at hb
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hb
  obtain ⟨lok, s2, h2, hc⟩ := bindS_some hb
  obtain ⟨g2, h2', e2⟩ := liftS_some h2
  rw [e2] at hc
  cases hop : laxOpen ned sur.ned (looks lok) with
  | mk opn pre =>
  rw [hop] at hc
  dsimp only at hc
  obtain ⟨⟨tgt, lop⟩, s3, h3, hd⟩ := bindS_some hc
  obtain ⟨g3, h3', e3⟩ := liftS_some h3
  rw [e3] at hd
  dsimp only at hd
  rw [ite_eq_right (by simp)] at hd
  obtain ⟨u4, s4, h4, he⟩ := bindS_some hd
  obtain ⟨g4, h4', e4⟩ := liftS_some h4
  rw [e4, workerLoopS_block] at he
  obtain ⟨g5, h5, e5⟩ := liftS_some he
  refine ⟨g5, bindC_mk h2' ?_, e5⟩
  show (match laxOpen ned sur.ned (looks lok) with
    | (opn, pre) => (do
      let (tgt, lop) ← sureRequireLook ⟨opn, lok⟩
      addOps o (pre ++ lop)
      workerLoopG o 1 ned tgt : CM TM Unit)) g2 = some ((), g5)
  rw [hop]
  exact bindC_mk h3' (bindC_mk h4' h5)

end Formalization.SkaModel.RunSpec
