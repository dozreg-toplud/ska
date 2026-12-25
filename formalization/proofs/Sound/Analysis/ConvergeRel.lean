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

/-! ## The datum at the end of `+run`, where it returns -/

/-- **The end of `+run` returns when the run's product and the old product are
well formed**: its two calls of `+fold-dark` (on the merged product and on the
old product) are on well-formed socks (`foldDark_some`). -/
theorem runDatum_some (moved : Bool) (bus : Sock) {out : FolOut} (gen' : Gen) {old : Datum}
    (ho : WellFormed out.prod.sock) (hd : WellFormed old.prod) :
    ∃ rd, runDatum moved bus out gen' old = some rd := by
  obtain ⟨pmF, hp⟩ := foldDark_some (wf_mergeProd moved (b := ⟨old.prod, old.map⟩) ho hd)
  obtain ⟨oldF, hf⟩ := foldDark_some hd
  unfold runDatum
  simp only [hp, hf, Option.bind_some, Option.map_some]
  exact ⟨_, rfl⟩

/-- What the datum of the end of `+run` is made of, where it returns: the nomm
of the run, the code requirement masked with the subject sock, the merge of
the run's product with the old one, and `changed`, which compares the new
entry with the old as they are (not through `+fold-dark`). -/
theorem runDatum_parts {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    {rd : Datum × Bool × Bool} (h : runDatum moved bus out gen' old = some rd) :
    rd.1.nomm = out.nomm ∧ rd.1.less = Ca.app (Ca.uni gen'.want (darkOf old.less)) bus ∧
    (⟨rd.1.prod, rd.1.map⟩ : Anno) = mergeProd moved out.prod ⟨old.prod, old.map⟩ ∧
    rd.2.2 = decide ((rd.1.less, rd.1.prod, rd.1.map, rd.1.indi, rd.1.seek) ≠
      (old.less, old.prod, old.map, old.indi, old.seek)) := by
  unfold runDatum at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨pmF, -, oldF, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The writes of the analysis to the graph, with the run of `+run` in `FolR P`, for answers `P` with
well-formed products at well-formed subject socks.  The write of a run is the datum that the end of `+run`
makes (`runDatum`), where it returns: it compares the products through `+fold-dark`, which crashes on a sock
that is not well formed. -/
inductive GStepR : Graph → Graph → Prop where
  | start {g : Graph} {i : Sock × Noun} : WellFormed i.1 → GStepR g (g.put i Datum.bunt)
  | run {g : Graph} {i : Sock × Noun} {P : Sock → Noun → TabEntry → Prop} {n : Nat} {out : FolOut}
      {gen' : Gen} {moved : Bool} {old : Datum} {rd : Datum × Bool × Bool} :
      (∀ tab, TabIn P tab → TabWF tab) → FolTopR P n i.1 i.2 out gen' → g i = some old →
      runDatum moved i.1 out gen' old = some rd → GStepR g (g.put i rd.1)
  | pop {g : Graph} {i : Sock × Noun} {d : Datum} : g i = some d →
      GStepR g (g.put i (if d.prod = Sock.void then { d with prod := Sock.dunno } else d))
  | cull {g : Graph} {i : Sock × Noun} : GStepR g (g.del i)
  | memo {g : Graph} {i : Sock × Noun} {d : Datum} : WellFormed i.1 → WellFormed d.prod →
      GStepR g (g.put i (patchDatum d i.1))

/-- **Every write keeps the construction invariant.** -/
theorem GStepR.wf {g g' : Graph} (hs : GStepR g g') (hg : GraphWF g) : GraphWF g' := by
  cases hs with
  | start hi => exact graphWF_put hg hi wf_void
  | run htab h ho hrd =>
    obtain ⟨hi, hd⟩ := hg _ _ ho
    exact graphWF_put hg hi (runDatum_wf (folTopR_wf htab hi h) hd hrd)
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

/-- The cons of a join of two socks that are not `%void` is not `%void`. -/
theorem joinKnit_nonvoid {sure : Bool} {h t : Sock} (h1 : h ≠ Sock.void) (h2 : t ≠ Sock.void) :
    joinKnit sure h t ≠ Sock.void := by
  rcases joinKnit_eq sure h t with e | ⟨-, e, -⟩
  · rw [e]; exact knit_ne_void h1 h2
  · rw [e]; simp [Sock.dunno]

theorem joinDark_nonvoid (sure : Bool) : (joinDark sure).sock ≠ Sock.void := by
  unfold joinDark; split <;> simp [Anno.dunno, Sock.dunno, Sock.darkCell]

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
      have m1 := msr_hed_lt (c := Cape.cell ah aT) (by simp) da
      have m2 := msr_hed_lt (c := Cape.cell bh bT) (by simp) db
      have m3 := msr_tel_lt (c := Cape.cell ah aT) (by simp) da
      have m4 := msr_tel_lt (c := Cape.cell bh bT) (by simp) db
      split
      · exact joinDark_nonvoid _
      · exact joinKnit_nonvoid
          (ih ⟨So.hed (Sock.mk (Cape.cell ah aT) da), Pi.hed ra⟩ ⟨So.hed (Sock.mk (Cape.cell bh bT) db), Pi.hed rb⟩
            (by simp only; omega)
            (hed_ne_void (s := Sock.mk (Cape.cell ah aT) da) (by simp)))
          (ih ⟨So.tel (Sock.mk (Cape.cell ah aT) da), Pi.tel ra⟩ ⟨So.tel (Sock.mk (Cape.cell bh bT) db), Pi.tel rb⟩
            (by simp only; omega)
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
  apply doubleInt_cases (fun r => r.sock ≠ Sock.void) hab (by simp [Anno.dunno, Sock.dunno])
    (fun _ => by simp [Sock.darkCell])
  intro hc
  simp only [not_or] at hc
  simp only at hk
  have m1 := msr_hed_lt hc.1 da
  have m2 := msr_hed_lt hc.2 db
  have m3 := msr_tel_lt hc.1 da
  have m4 := msr_tel_lt hc.2 db
  exact joinKnit_nonvoid
    (ih ⟨So.hed (Sock.mk ca da), Pi.hed ra⟩ ⟨So.hed (Sock.mk cb db), Pi.hed rb⟩
      (by simp only; omega) (hed_ne_void (s := Sock.mk ca da) (by simp)))
    (ih ⟨So.tel (Sock.mk ca da), Pi.tel ra⟩ ⟨So.tel (Sock.mk cb db), Pi.tel rb⟩
      (by simp only; omega) (tel_ne_void (s := Sock.mk ca da) (by simp)))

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
