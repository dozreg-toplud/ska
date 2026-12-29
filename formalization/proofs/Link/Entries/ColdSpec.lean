import proofs.Link.Entries.ColdWalk
import proofs.Link.Entries.ColdLink

namespace Formalization.Link.Entries.Cold
open Nock SkaModel SkaModel.Comp Compiler SkaModel.Total SkaModel.Ana SkaModel.Bake
open SkaModel.Raw SkaModel.Raw.RawStGenCheck SkaModel.RunSpec SkaModel.PokeM Tarjan Hoon
noncomputable section

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d base : CacheX} {b : Bell} {m : Nomm}

def classes (L : LongB FinMap) := sccRead sccFuelX L Treap.empty
def order (L : LongB FinMap) (j : JX FinMap Total.Regs) := sccOrd (tab0X L j) (classes L)
def depth (L : LongB FinMap) := (Treap.tap L.code).length + 1
def model (L : LongB FinMap) (j : JX FinMap Total.Regs) :=
  inlinedM (tab0X L j) (order L j) (depth L)

theorem classes_ok (hin : CallsIn L.code) : SccT L.code (classes L) := by
  intro x
  obtain ⟨q,hq⟩ := sccFuelX_ok x L Treap.empty
  exact ⟨q.1, by simp [classes,sccRead,hq],
    (sccArmF_miss (sccsOK_empty L.code).closed hin (Treap.get_empty _) hq).1⟩

structure Valid (L : LongB FinMap) (j : JX FinMap Total.Regs) (base c : CacheX) : Prop where
  components : SccsOK L.code c.sccs
  formulas : InlInv L j c.rest.inl
  mono : c.mono = base.mono
  nary : c.nary = base.nary
  sure : c.rest.sure = base.rest.sure
  live : c.rest.live = base.rest.live
  shapes : c.rest.shapes = base.rest.shapes

theorem Valid.query (hin : CallsIn L.code) (h : Valid L j base c)
    (hb : ∃ n, realOf L.code b = some n) :
    ∃ s w, Cold.query L b c.sccs = some (s,w) ∧ (order L j b).1 = tapKeys s ∧ Valid L j base (update c w) := by
  obtain ⟨⟨s,w⟩,hs⟩ := sccFuelX_ok b L c.sccs
  obtain ⟨hw,he,-⟩ := sccArmF_keeps h.components hin
    (Option.isSome_iff_exists.mp (realOf_some_iff.mp (Option.isSome_iff_exists.mpr hb))) hs
  obtain ⟨t,ht,he'⟩ := classes_ok hin b
  have e : t = s := set_ext fun x => (he' x).trans (he x).symm
  exact ⟨s,w,hs,e ▸ ht,hw,h.formulas,h.mono,h.nary,h.sure,h.live,h.shapes⟩

theorem Valid.put (hin : CallsIn L.code) (h : Valid L j base c) (hm : model L j b = some m) :
    Valid L j base (setInl c (Treap.put c.rest.inl b m)) := by
  refine ⟨h.components,?_,h.mono,h.nary,h.sure,h.live,h.shapes⟩
  intro sc hsc x n hg
  rw [setInl_inl,Treap.get_put] at hg
  split at hg
  · subst x
    cases hg
    rw [sccT_unique hsc (classes_ok hin)]
    exact hm
  · exact h.formulas sc hsc x n hg

theorem model_total {lib : Lib} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hb : ∃ n, realOf L.code b = some n) (j : JX FinMap Total.Regs) :
    ∃ r, model L j b = some r ∧ Axis10 r ∧ ∀ k, k ∈ callB r → ∃ m', realOf L.code k = some m' := by
  have hs := sccT_is (classes_ok hin)
  exact inlinedM_ret (T := tab0X L j) (S := order L j) (rk := rkOf L.code)
    (scan_a10 hI) (sccIs_self hs) (downU_scan hcov hs _ _) (inlOK_scan hI hcov hs _ _)
    (depth L) b hb (Nat.lt_succ_of_le (rkOf_le L.code b))

theorem run_spec {lib : Lib} (hI : InvB lib L) (hin : CallsIn L.code)
    {k : Nat} (hk : k ≤ depth L) (hc : Valid L j base c)
    (hm : inlinedM (tab0X L j) (order L j) k b = some m) :
    ∃ d, run L k b c = some (m,d) ∧ Valid L j base d ∧ Treap.get d.rest.inl b = some m := by
  induction k generalizing c b m with
  | zero => cases hm
  | succ k ih =>
    have hv : model L j b = some m := by
      unfold model
      have h := inlinedM_mono _ _ _ (depth L - (k+1)) _ _ hm
      rwa [Nat.add_sub_of_le hk] at h
    rw [run,coldStep]
    cases hg : Treap.get c.rest.inl b with
    | some v =>
      have hv' := hc.formulas _ (classes_ok hin) b v hg
      have e : v = m := Option.some.inj (hv'.symm.trans hv)
      subst v
      exact ⟨c,rfl,hc,hg⟩
    | none =>
      rw [inlinedM] at hm
      obtain ⟨n,hn,hw⟩ := Option.bind_eq_some_iff.mp hm
      change realOf L.code b = some n at hn
      have hcl := fun x hx => scan_closed hI b n hn x (infoB_sub_callB n x hx)
      obtain ⟨d,hd,hd'⟩ := walk_spec (K := fun x => ∃ n, realOf L.code x = some n)
        (find := query L) (hot := fun _ => false) (calls := inlCallsF L.code (fun e => e.calls))
        (rec := run L k) (fun _ => rfl) (fun _ => rfl)
        (fun _ hx _ h => h.query hin hx)
        (fun _ _ _ _ h h' => by
          obtain ⟨d,hd,hd',-⟩ := ih (Nat.le_of_succ_le hk) h h'
          exact ⟨d,hd,hd'⟩) n m c hcl hc hw
      refine ⟨_,?_,hd'.put hin hv,?_⟩
      · simp only [hn,Option.bind_some,hd,Option.map_some]
      · simp only [setInl_inl,Treap.get_put,ite_true]

end
end Formalization.Link.Entries.Cold
