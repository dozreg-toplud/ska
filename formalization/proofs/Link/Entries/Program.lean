import proofs.Link.Entries.Stable
namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
open Work
variable {c d : CacheX} {m : Bool} {y : Straight TM} {r : Product}
    {L' : LongB FinMap} {j' : JX FinMap Total.Regs}

def program (L : LongB FinMap) (j : JX FinMap Total.Regs) : Program where
  L := L
  j := j
  code := (Treap.tap (keySet L.code)).map Prod.fst
  net := network L j
  body b := (build L j b false).out
  summaries := Memo L j

theorem mem_code : b ∈ (program L j).code ↔ Has L b :=
  (mem_tap_keys _ _).trans ((has_keySet _ _).trans has_iff.symm)

theorem Built.kids (h : Built L j b m r) : destinations r.out ⊆ (program L j).code :=
  fun a ha => mem_code.mpr (h.closed a ((destinations_spec r.out r.order.reverse a).mp ha))

theorem locality (L j) : (program L j).Local := by
  intro c d hm hs hi hu hp
  change Memo L j c at hm
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [hs]; exact hm.shapes.components
  · rw [hi]; exact hm.shapes.formulas
  · rw [hp]; exact hm.shapes.shapes
  · unfold SureCache
    rw [hu]; exact hm.sure

theorem builds (stat : StaticCode L) (hL : Valid L) (j pend) :
    (program L j).Builds pend := by
  intro c hc b hb _
  have hk := mem_code.mp hb
  have a := built stat hL hk j false
  obtain ⟨n,t,nx,s,hg,hf⟩ := a.gen
  obtain ⟨d,hd,keep,he⟩ := hg.compile hL hc hk pend
  exact ⟨_,_,d,he _ hf,a.opt,a.tree,a.cert.count,⟨stat,hL,hk⟩,rfl,a.kids,
    keep.mono,keep.nary,keep.live,locality L j d _ hd rfl rfl rfl rfl⟩

theorem cached_has (hv : (program L j).Valid c) (hb : present c b) : Has L b := by
  apply Classical.byContradiction
  intro hn
  have he : Trim.masks c.rest.live b = (network L j).live b := hv.cached.correct b hb
  rw [(network L j).outside b (fun h => hn h.2.2)] at he
  obtain ⟨set,hs⟩ := (Bake.has_iff c.rest.live b).mp hb
  simp only [Trim.masks,hs] at he
  let xs := HoonSet.toList set
  have hm : xs.sum + 1 ∈ xs := of_decide_eq_true (congrFun he (xs.sum + 1))
  exact Nat.not_succ_le_self _ (axis_le hm)

theorem stored_iff (stat : StaticCode L) (hL : Valid L) (hb : Has L b) :
    (program L j).Stored b y ↔ Trimmed (network L j).live (build L j b false) false y := by
  have a := built stat hL hb j false
  have src : Source (build L j b false).out (build L j b false).raw :=
    ⟨_,_,a.opt,a.tree,a.cert.count,rfl⟩
  exact ⟨fun h => h.2,fun h => ⟨src,h⟩⟩

structure CacheOK (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) : Prop where
  compileNary : (program L j).Valid c
  mono : ∀ b y, Treap.get c.mono b = some y →
    Has L b ∧ Trimmed (network L j).live (build L j b true) true y


theorem CacheOK.empty (L j) : CacheOK L j (emptyN () : SX).cache := by
  have no : ∀ b, ¬ present (emptyN () : SX).cache b := by
    simp [present,emptyN,Treap.has,Treap.get_empty]
  exact ⟨⟨memoEmpty L j,⟨fun b hb => (no b hb).elim,fun b hb => (no b hb).elim⟩,
    fun b hb => (no b hb).elim⟩,fun _ _ he => by simp [emptyN,Treap.get_empty] at he⟩

theorem CacheOK.drop (h : CacheOK L j c) (j' : JX FinMap Total.Regs) :
    CacheOK L j' (dropCache c) := by
  have no : ∀ b, ¬ present (dropCache c) b := by
    simp [present,dropCache,Treap.has,Treap.get_empty]
  have hm : Memo L j c := h.compileNary.summaries
  exact ⟨⟨⟨hm.shapes.drop j',fun _ _ he => by simp [dropCache,Treap.get_empty] at he⟩,
    ⟨fun b hb => (no b hb).elim,fun b hb => (no b hb).elim⟩,fun b hb => (no b hb).elim⟩,
    fun _ _ he => by simp [dropCache,Treap.get_empty] at he⟩

theorem CacheOK.scan (h : CacheOK L j c) (stat : StaticCode L) (stat' : StaticCode L')
    (e : Extension L j L' j') : CacheOK L' j' c := by
  refine ⟨⟨e.memo h.compileNary.summaries,⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun b hb => (h.compileNary.cached.correct b hb).trans
      (e.live stat stat' (cached_has h.compileNary hb))
  · intro b hb _ a ha
    have hk := cached_has h.compileNary hb
    change (build L' j' b false).raw.Calls a at ha
    rw [← e.same hk] at ha
    exact h.compileNary.cached.closed b hb ⟨stat,e.old,hk⟩ a ha
  · intro b hb
    obtain ⟨y,hg,hy⟩ := h.compileNary.stored b hb
    have hk := cached_has h.compileNary hb
    exact ⟨y,hg,(stored_iff stat' e.new (e.has hk)).mpr
      (e.trimmed stat stat' hk ((stored_iff stat e.old hk).mp hy))⟩
  · intro b y hy
    obtain ⟨hk,ht⟩ := h.mono b y hy
    exact ⟨e.has hk,e.trimmed stat stat' hk ht⟩

theorem CacheOK.keep (h : CacheOK L j c) (hm : Memo L j d) (hk : Keeps c d) :
    CacheOK L j d := by
  have he : present d = present c := by unfold present;rw [hk.live]
  refine ⟨⟨hm,?_,?_⟩,?_⟩
  · rw [he,hk.live]; exact h.compileNary.cached
  · rw [he,hk.nary]; exact h.compileNary.stored
  · rw [hk.mono]; exact h.mono

theorem CacheOK.put (h : CacheOK L j c) (hb : Has L b)
    (hy : Trimmed (network L j).live (build L j b true) true y) :
    CacheOK L j {c with mono := Treap.put c.mono b y} := by
  refine ⟨⟨locality L j c _ h.compileNary.summaries rfl rfl rfl rfl,h.compileNary.cached,h.compileNary.stored⟩,?_⟩
  intro a x hx
  simp only [Treap.get_put] at hx
  split at hx
  · subst a; cases hx; exact ⟨hb,hy⟩
  · exact h.mono a x hx

end
end Formalization.Link.Entries.Run
