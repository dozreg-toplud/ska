import proofs.Link.Entries.ColdSpec
import proofs.Top.EntryState

namespace Formalization.Link.Entries.Cold
open Nock SkaModel SkaModel.Comp Compiler SkaModel.Total SkaModel.Ana SkaModel.Bake
open SkaModel.Raw SkaModel.Raw.RawStGenCheck SkaModel.RunSpec SkaModel.PokeM Tarjan Hoon
open SkaModel.Nary SkaModel.Frame SkaModel.Glue Gate
noncomputable section

variable {L L' : LongB FinMap} {j j' : JX FinMap Total.Regs} {c d base : CacheX}
  {b : Bell} {m : Nomm} {t : NeedOrd} {lib : Lib}

theorem model_scan (hB : InvB lib L) (hin : CallsIn L.code)
    (hB' : InvB lib L') (hcov' : CallsCover L'.code) (hin' : CallsIn L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (hm : model L j b = some m) (j' : JX FinMap Total.Regs) :
    model L' j' b = some m := by
  have h : InlInv L j (Treap.put Treap.empty b m) := by
    intro sc hsc x n hg
    rw [Treap.get_put] at hg
    split at hg
    · subst x
      cases hg
      rw [sccT_unique hsc (classes_ok hin)]
      exact hm
    · simp [Treap.get_empty] at hg
  exact inlInv_scan (j' := j') hB hin hB' hcov' hold h _ (classes_ok hin') b m
    (by simp [Treap.get_put])

structure Facts (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) : Prop where
  components : SccsOK L.code c.sccs
  formulas : InlInv L j c.rest.inl
  shapes : ∀ b t, Treap.get c.rest.shapes b = some t →
    ∃ n, model L j b = some n ∧ inputShape b n = some t

theorem Facts.empty : Facts (emptyN () : SX).long (emptyN () : SX).jets (emptyN () : SX).cache :=
  ⟨sccsOK_empty _,inlInv_empty _ _,fun b _ h => by simp [emptyN,Treap.get_empty] at h⟩

theorem Facts.drop (h : Facts L j c) (j' : JX FinMap Total.Regs) : Facts L j' (dropCache c) :=
  ⟨h.components,inlInv_empty _ _,fun b _ he => by simp [dropCache,Treap.get_empty] at he⟩

theorem Facts.scan (h : Facts L j c) (hB : InvB lib L) (hin : CallsIn L.code)
    (hB' : InvB lib L') (hcov' : CallsCover L'.code) (hin' : CallsIn L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (j' : JX FinMap Total.Regs) : Facts L' j' c := by
  refine ⟨sccsOK_scan h.components hold,inlInv_scan hB hin hB' hcov' hold h.formulas,?_⟩
  intro b t he
  obtain ⟨n,hm,ht⟩ := h.shapes b t he
  exact ⟨n,model_scan hB hin hB' hcov' hin' hold hm j',ht⟩

theorem Facts.valid (h : Facts L j c) : Valid L j c c :=
  ⟨h.components,h.formulas,rfl,rfl,rfl,rfl,rfl⟩

theorem Facts.after (h : Facts L j base) (hv : Valid L j base d) : Facts L j d :=
  ⟨hv.components,hv.formulas,by rw [hv.shapes]; exact h.shapes⟩

theorem Facts.unique (h : Facts L j c) (hm : model L j b = some m) (ht : inputShape b m = some t) :
    ∀ t', Treap.get c.rest.shapes b = some t' → t' = t := by
  intro t' he
  obtain ⟨n,hn,ht'⟩ := h.shapes b t' he
  obtain rfl := Option.some.inj (hn.symm.trans hm)
  exact Option.some.inj (ht'.symm.trans ht)

theorem Facts.write (h : Facts L j c) (hm : model L j b = some m) (ht : inputShape b m = some t) :
    Facts L j (Body.remember c b t) := by
  unfold Body.remember
  split
  · exact h
  refine ⟨h.components,h.formulas,?_⟩
  intro x v he
  simp only [Body.cacheShape,Treap.get_put] at he
  split at he
  · subst x
    cases he
    exact ⟨_,hm,ht⟩
  · exact h.shapes _ _ he

structure Prepared (L : LongB FinMap) (j : JX FinMap Total.Regs) (b : Bell) (c d : CacheX)
    (n : Nomm) (t : NeedOrd) : Prop where
  formula : model L j b = some n
  axes : Axis10 n
  closed : ∀ k, k ∈ callB n → ∃ m', realOf L.code k = some m'
  shape : inputShape b n = some t
  whole : Complete t
  valid : Valid L j c d
  cached : Treap.get d.rest.inl b = some n
  read : ∀ pend, returns Body.inlFol (C b.toNoun (C (Body.args L j pend) (C (A 0) (cacheNoun c))))
    compileSccContext (C n.toNoun (cacheNoun d))

theorem prepare (hB : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Facts L j c) (hb : ∃ m, realOf L.code b = some m) :
    ∃ d n t, Prepared L j b c d n t := by
  obtain ⟨n,hn,ha,hcl⟩ := model_total hB hcov hin hb j
  obtain ⟨t,ht,hw⟩ := shape_total b ha
  obtain ⟨d,hd,hv,hg⟩ := run_spec hB hin (Nat.le_refl _) hc.valid hn
  exact ⟨d,n,t,hn,ha,hcl,ht,hw,hv,hg,fun pend => link _ _ pend hin hd⟩

theorem Prepared.shape_read (h : Prepared L j b c d m t) (hc : Facts L j c)
    (pend caller : Noun) (g : GenSf TM) :
    returns Body.shapeFol b.toNoun (Coerce.door g (cacheNoun d) (Body.args L j pend) caller)
      (C t.toNoun (Coerce.state g (cacheNoun (Body.remember d b t)))) :=
  Body.shape_after_inline _ _ _ _ _ _ _ h.cached h.shape ((hc.after h.valid).unique h.formula h.shape)

theorem Prepared.cache (h : Prepared L j b c d m t) (hc : Facts L j c) :
    Facts L j (Body.remember d b t) :=
  (hc.after h.valid).write h.formula h.shape

theorem Prepared.compile (h : Prepared L j b c d m t) (hc : Facts L j c)
    (pend out : Noun) {mode : Bool} {g : GenSf TM} {nex : NextL LS} {y : Straight TM}
    (hr : returns Body.runFol (Body.runSample mode m.toNoun t)
      (Coerce.door Body.start (cacheNoun (Body.remember d b t)) (Body.args L j pend) b.toNoun)
      (C (nextNoun nex) (Coerce.state g out))) (hd : g.g.drop = false)
    (hf : Body.Final b t g mode nex y) :
    returns compileFol (Body.sam (Body.args L j pend) b.toNoun (cacheNoun c) mode)
      compileSccContext (C y.toNoun out) :=
  Body.compile _ _ _ _ _ _ (h.read pend) (h.shape_read hc pend _ _) hr hd hf

end
end Formalization.Link.Entries.Cold
