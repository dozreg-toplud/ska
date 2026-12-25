import proofs.Sound.Analysis.RunStep
import proofs.Sound.Analysis.FolRel

/-!
# Agreement with `+mink` when the answers change during a run

Each entry's last run is a run whose answers come from the call graph, and
the same call can be answered differently within the run.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **The entry written by the last run on its identity**, a run with
answers in `P`: its nomm and code requirement are the run's, and its product
is the merge of the run's with some older one. -/
def RunEntryR (P : Sock → Noun → TabEntry → Prop) (e : Entry) : Prop :=
  ∃ n out gen' moved old, FolTopR P n e.more e.fol out gen' ∧
    e.d.nomm = out.nomm ∧ (∃ w, e.d.less = Ca.app (Ca.uni gen'.want w) e.more) ∧
    (⟨e.d.prod, e.d.map⟩ : Anno) = mergeProd moved out.prod old

/-- **What the final graph gives**, with runs whose answers change: every
entry of `G` was written by a run whose every answer comes from `G`
(`Answers G`: an entry of `G`, a hit of one patched for the call, or a
generalization of the call's subject sock by `+msg-sock`, against any sock:
the partner of a `%he` generalization is a function on the stack, which a
later `+cull` can drop while the caller stays). -/
def ConvergedGraphR (G : Entry → Prop) : Prop :=
  ∀ e, G e → ∃ P : Sock → Noun → TabEntry → Prop, (∀ s f a, P s f a → Answers G s f a) ∧ RunEntryR P e

/-! ## The writes, with runs whose answers change -/

/-- The writes of the analysis to the graph, with the run of `+run` in `FolR P`, for answers `P` with
well-formed products at well-formed subject socks. -/
inductive GStepR : Graph → Graph → Prop where
  | start {g : Graph} {i : Sock × Noun} : WellFormed i.1 → GStepR g (g.put i Datum.bunt)
  | run {g : Graph} {i : Sock × Noun} {P : Sock → Noun → TabEntry → Prop} {n : Nat} {out : FolOut}
      {gen' : Gen} {moved : Bool} {old : Datum} :
      (∀ tab, TabIn P tab → TabWF tab) → FolTopR P n i.1 i.2 out gen' → g i = some old →
      GStepR g (g.put i (runDatum moved i.1 out gen' old).1)
  | pop {g : Graph} {i : Sock × Noun} {d : Datum} : g i = some d →
      GStepR g (g.put i (if d.prod = Sock.void then { d with prod := Sock.dunno } else d))
  | cull {g : Graph} {i : Sock × Noun} : GStepR g (g.del i)
  | memo {g : Graph} {i : Sock × Noun} {d : Datum} : WellFormed i.1 → WellFormed d.prod →
      GStepR g (g.put i (patchDatum d i.1))

/-- **Every write keeps the construction invariant.** -/
theorem GStepR.wf {g g' : Graph} (hs : GStepR g g') (hg : GraphWF g) : GraphWF g' := by
  cases hs with
  | start hi => exact graphWF_put hg hi wf_void
  | run htab h ho =>
    obtain ⟨hi, hd⟩ := hg _ _ ho
    exact graphWF_put hg hi (runDatum_wf (folTopR_wf htab hi h) hd)
  | pop ho =>
    obtain ⟨hi, hd⟩ := hg _ _ ho
    refine graphWF_put hg hi ?_
    split
    · exact wf_dunno
    · exact hd
  | cull =>
    intro j e hj
    unfold Graph.del at hj
    split at hj
    · cases hj
    · exact hg j e hj
  | memo hi hd => exact graphWF_put hg hi (wf_patchDatum hd hi)

/-- A sequence of writes. -/
inductive GStepsR : Graph → Graph → Prop where
  | refl (g : Graph) : GStepsR g g
  | tail {g g' g'' : Graph} : GStepsR g g' → GStepR g' g'' → GStepsR g g''

theorem graphWF_stepsR {g g' : Graph} (hs : GStepsR g g') (hg : GraphWF g) : GraphWF g' := by
  induction hs with
  | refl => exact hg
  | tail _ h ih => exact h.wf ih

/-! ## The entry after `+pop` -/

theorem msgAnno_ne_void' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    a.sock ≠ Sock.void → (msgAnno a b).sock ≠ Sock.void := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk ha
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  unfold msgAnno
  split
  · exact ha
  · split
    · rename_i heq; simp only [Anno.mk.injEq] at heq; exact absurd heq.1 ha
    · exact ha
    · rename_i ah aT da ra' bh bT db rb' heq1 heq2
      simp only [Anno.mk.injEq] at heq1 heq2
      obtain ⟨rfl, rfl⟩ := heq1
      obtain ⟨rfl, rfl⟩ := heq2
      simp only at hk
      exact knit_ne_void
        (ih _ _ (by have := msr_hed_lt (c := Cape.cell ah aT) (by simp) da
                    have := msr_hed_lt (c := Cape.cell bh bT) (by simp) db; simp only at hk ⊢; omega)
          (hed_ne_void (s := Sock.mk (Cape.cell ah aT) da) (by simp)))
        (ih _ _ (by have := msr_tel_lt (c := Cape.cell ah aT) (by simp) da
                    have := msr_tel_lt (c := Cape.cell bh bT) (by simp) db; simp only at hk ⊢; omega)
          (tel_ne_void (s := Sock.mk (Cape.cell ah aT) da) (by simp)))
    · simp [Anno.dunno, Sock.dunno]

theorem doubleInt_ne_void' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    a.sock ≠ Sock.void → (doubleInt a b).sock ≠ Sock.void := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk ha
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact ha
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  cases sa with
  | void => exact absurd rfl ha
  | mk ca da =>
  cases sb with
  | void => rw [doubleInt_void_right rfl ha hab]; exact ha
  | mk cb db =>
  rw [doubleInt_mk hab]
  split
  · simp [Anno.dunno, Sock.dunno]
  · rename_i hc
    split
    · simp [Anno.dunno, Sock.dunno]
    · simp only [not_or] at hc
      simp only at hk
      exact knit_ne_void
        (ih _ _ (by have := msr_hed_lt hc.1 da; have := msr_hed_lt hc.2 db; simp only at hk ⊢; omega)
          (hed_ne_void (s := Sock.mk ca da) (by simp)))
        (ih _ _ (by have := msr_tel_lt hc.1 da; have := msr_tel_lt hc.2 db; simp only at hk ⊢; omega)
          (tel_ne_void (s := Sock.mk ca da) (by simp)))

/-- A merge is `%void` only if the run's product is. -/
theorem mergeProd_void {moved : Bool} {a b : Anno} (h : (mergeProd moved a b).sock = Sock.void) :
    a.sock = Sock.void := by
  apply Classical.byContradiction
  intro ha
  unfold mergeProd at h
  split at h
  · exact msgAnno_ne_void' _ a b (Nat.lt_succ_self _) ha h
  · exact doubleInt_ne_void' _ a b (Nat.lt_succ_self _) ha h

/-- **The entry after `+pop`**: an entry written by a run, whose product is
`%void`, with `|+~` in its place (and the same provenance), is still the
merge of the run's product with an older one.  So `RunEntryR` holds of both
versions of a member of a component, the one its callers in the component
read in their last runs and the one the final graph keeps. -/
theorem RunEntryR.pop {P : Sock → Noun → TabEntry → Prop} {e : Entry} (h : RunEntryR P e)
    (hv : e.d.prod = Sock.void) : RunEntryR P ⟨e.more, e.fol, { e.d with prod := Sock.dunno }⟩ := by
  obtain ⟨n, out, gen', moved, old, hr, hn, hl, hpm⟩ := h
  have hov : out.prod.sock = Sock.void := by
    apply mergeProd_void (moved := moved) (b := old)
    rw [← hpm]; exact hv
  refine ⟨n, out, gen', true, ⟨Sock.dunno, e.d.map⟩, hr, hn, hl, ?_⟩
  show (⟨Sock.dunno, e.d.map⟩ : Anno) = msgAnno out.prod ⟨Sock.dunno, e.d.map⟩
  have key : ∀ (a : Anno), a.sock = Sock.void → (⟨Sock.dunno, e.d.map⟩ : Anno) = msgAnno a ⟨Sock.dunno, e.d.map⟩ := by
    intro a ha
    obtain ⟨os, osrc⟩ := a
    simp only at ha
    subst ha
    unfold msgAnno
    simp [Sock.dunno]
  exact key _ hov

end SkaModel
end Formalization
