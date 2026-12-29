import proofs.Link.Workers.Cell
import proofs.Sound.Workers.EntryClass

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 180000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {b : Bell}
    {mode : Bool} {n : Nomm} {t : NeedOrd} {nx : NextL LS} {s : GenSf TM}

theorem env_tree (L j b t) (h : (env L j).need b = some t) : Tree t := by
  simp only [env,bakedFor,planFor,Option.bind_eq_some_iff] at h
  obtain ⟨a,⟨m,_,hp⟩,ha⟩ := h
  have hc : Complete a := by
    unfold inputPlan at hp
    obtain ⟨⟨v,u⟩,_,hp⟩ := Option.bind_eq_some_iff.mp hp
    cases hp
    exact plan_tree (useVal v u) 1 0 (by decide)
  obtain ⟨_,he,T⟩ := hc.tree.baked b.less
  rw [ha] at he
  cases he
  exact T

theorem born (L j) : BornIn (env L j).need (WorkerE (env L j).need) :=
  BornIn.worker (env_tree L j)

theorem Generated.final (hL : Valid L) (h : Generated L j b mode n t nx s)
    (hP : Post start s .done [] nx) (hE : Ents (WorkerE (env L j).need) s nx.laz)
    (hs : EnvIf True (env L j).need s) :
    ∃ y, Final b t s mode nx y := by
  let w : WorkerWalk (env L j).need s nx := ⟨hP,hE.workerPiece,hs trivial⟩
  cases mode
  · obtain ⟨y,hy,_⟩ := h.split hL (known_of_model h.inlined) w hE.workerTree (h.cell w)
    exact ⟨y,hy⟩
  · obtain ⟨y,hy,_⟩ := h.unary hL w
    exact ⟨y,hy⟩

end
end Formalization.Link.Workers.Run
