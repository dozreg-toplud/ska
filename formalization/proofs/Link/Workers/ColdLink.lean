import proofs.Link.Workers.ColdGate
import proofs.Link.Compile.Context

namespace Formalization.Link.Workers.Cold
open Nock Pill SkaModel Compiler Gate SkaModel.Total SkaModel.Ana SkaModel.Bake
open Hoon SkaModel.Raw.RawStGenCheck SkaModel.Glue SkaModel.Comp SkaModel.Frame Gen.Inlined

variable (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun)

theorem query_correct (hin : CallsIn L.code) :
    Correct libP compileSccContext (callsNoun L) (query L) := by
  have e : formula4 = Gen.CompileScc.store.env Gen.CompileScc.«s6/scc-of/$».row.f := by kernel_rfl
  unfold Correct
  rw [e]
  intro b s r h
  exact sccOf_link_compileSccContext libP compileSccContext_dso_fits b L s r hin h

theorem run_link (hin : CallsIn L.code) (k : Nat) (b : Bell) (c : CacheX) (r : Nomm × CacheX)
    (h : run L k b c = some r) (gul : Noun) (tr : Trace) :
    minkR libP gul tr (C formula7 (C (C b.toNoun (C (Body.args L j pend) (C (A 0) (cacheNoun c))))
      compileSccContext)) formula7 = some (Tone.zero (C r.1.toNoun (cacheNoun r.2))) := by
  induction k generalizing b c r gul tr with
  | zero => simp [run] at h
  | succ k ih =>
    exact step_link libP Body.inline_fits L (query L) j.cole (run L k) b c Body.lower_at Body.layer_at
      (jetsN := jetsNoun j pend) (by simp only [WorkerAxis.jetsCole,jetsNoun,slotLit]) (FinMap.toNoun_empty _).symm
      (query_correct L hin) ih r h gul tr

theorem link (hin : CallsIn L.code) {k : Nat} {b : Bell} {c d : CacheX} {n : Nomm}
    (h : run L k b c = some (n,d)) :
    returns Body.inlFol (C b.toNoun (C (Body.args L j pend) (C (A 0) (cacheNoun c)))) compileSccContext
      (C n.toNoun (cacheNoun d)) := by
  rw [Body.inline_eq]
  exact nock_of_minkR (run_link L j pend hin k b c (n,d) h (A 0) [])

end Formalization.Link.Workers.Cold
