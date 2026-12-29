import proofs.Link.Workers.Discovery
import proofs.Sound.Workers.Canonical

/-! The cache invariant of the first loop. A discovered worker is
inserted into the live map with no arguments before visiting its children. -/
namespace Formalization.Link.Workers.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Worker Trim SkaModel.Total SkaModel.Opt
noncomputable section

open SkaModel.Bake

def present (c : CacheX) (b : Bell) := Treap.has c.rest.live b = true

/-- Information independent of the order of calls to +compile-body. -/
structure Program where
  L : LongB FinMap
  j : JX FinMap Total.Regs
  code : List Bell
  net : Network TM
  body : Bell → Straight TM
  summaries : CacheX → Prop

namespace Program
variable (p : Program)

def long (pend : Noun) := longNoun p.L p.j pend

def compiled (pend : Noun) (b : Bell) (c c' : CacheX) (orig : Straight TM) : Prop :=
  returns compileFol
    (C b.toNoun (C (C (codeNoun p.L.code) (C (jetsNoun p.j pend) (callsNoun p.L)))
      (C (A 0) (C (cacheNoun c) (A 1))))) compileSccContext (C orig.toNoun (cacheNoun c'))

def Builds (pend : Noun) : Prop :=
  ∀ c, p.summaries c → ∀ b ∈ p.code, ¬ present c b →
    ∃ orig ks c', p.compiled pend b c c' orig ∧ Optimized orig (p.body b) ks ∧
      Tree (p.body b).need ∧ countArgs (p.body b).need = some (p.body b).nargs ∧
      p.net.active b ∧ p.net.raw b = ⟨(p.body b).blocks, ks.reverse, (p.body b).nargs⟩ ∧
      destinations (p.body b) ⊆ p.code ∧
      c'.mono = c.mono ∧ c'.nary = c.nary ∧ c'.rest.live = c.rest.live ∧
      p.summaries (mark c' b Treap.empty)

structure Found (init c : CacheX) (raw : Bodies) (rev : Rev) (order : List Bell) : Prop where
  valid : p.summaries c
  mono : c.mono = init.mono
  nary : c.nary = init.nary
  nodup : order.Nodup
  inside : order ⊆ p.code
  fresh : ∀ b ∈ order, ¬ present init b
  live : ∀ b, Treap.get c.rest.live b =
    if b ∈ order then some Treap.empty else Treap.get init.rest.live b
  active : ∀ b ∈ order, p.net.active b
  body : ∀ b ∈ order, Treap.get raw b = some (p.body b)
  sources : Sources raw order p.net.raw
  reverse : Reverse rev order p.net.raw

variable {p} {init c c' : CacheX} {raw : Bodies} {rev : Rev} {order : List Bell} {b : Bell}

theorem initial (h : p.summaries init) : p.Found init init Treap.empty Treap.empty [] where
  valid := h
  mono := rfl
  nary := rfl
  nodup := .nil
  inside := List.nil_subset _
  fresh := by simp
  live := by simp
  active := by simp
  body := by simp
  sources := by simp [Sources]
  reverse := by simp [Reverse,getJuB,Treap.has,Treap.get_empty]

theorem Found.covered (h : p.Found init c raw rev order) (b : Bell) :
    present c b ↔ present init b ∨ b ∈ order := by
  by_cases hb : b ∈ order <;> simp [present,Treap.has,h.live,hb]

theorem Found.start (h : p.Found init c raw rev order) :
    masks c.rest.live = (batch order p.net.raw h.sources.ok).start (masks init.rest.live) := by
  funext b
  change masks c.rest.live b = if b ∈ order then fun _ => false else masks init.rest.live b
  rw [masks,h.live]
  by_cases hb : b ∈ order <;> simp only [hb,↓reduceIte]
  · funext i
    have ht := cs_has (Treap.empty : SetN) (A i)
    change Has (FinMap.setNoun (Treap.empty : SetN)) (A i) ↔ _ at ht
    rw [State.setNoun_empty] at ht
    simp [Has,A] at ht
    simp [mask]
    intro hi
    cases ht.mpr hi
  · rfl

theorem Found.add (h : p.Found init c raw rev order) (hb : b ∈ p.code) (hn : ¬ present c b)
    (ha : p.net.active b) (hs : Source (p.body b) (p.net.raw b))
    (hm : c'.mono = c.mono) (hy : c'.nary = c.nary) (hl : c'.rest.live = c.rest.live)
    (hv : p.summaries (mark c' b Treap.empty)) :
    p.Found init (mark c' b Treap.empty) (Treap.put raw b (p.body b))
      (record rev b (destinations (p.body b))) (b :: order) := by
  rw [h.covered,not_or] at hn
  refine ⟨hv,hm.trans h.mono,hy.trans h.nary,List.nodup_cons.mpr ⟨hn.2,h.nodup⟩,
    List.cons_subset.mpr ⟨hb,h.inside⟩,?_,?_,?_,?_,?_,?_⟩
  · intro a hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hn.1
    · exact h.fresh a hi
  · intro a
    by_cases e : a = b <;> simp [mark,hl,Treap.get_put,e,h.live]
  · intro a hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact h.active a hi
  · intro a hi
    by_cases e : a = b
    · simp [Treap.get_put,e]
    · simpa [Treap.get_put,e] using h.body a ((List.mem_cons.mp hi).resolve_left e)
  · intro a hi
    by_cases e : a = b
    · subst a; exact ⟨_,by simp [Treap.get_put],hs⟩
    · simpa [Treap.get_put,e] using h.sources a ((List.mem_cons.mp hi).resolve_left e)
  · intro k a
    rw [record_spec,h.reverse,List.mem_cons]
    by_cases e : a = b
    · subst a
      obtain ⟨_,ks,_,_,_,he⟩ := hs
      simp [hn.2,he,destinations_spec (p.body b) ks.reverse]
    · simp [e]

theorem discover {pend : Noun} (build : p.Builds pend) {c : CacheX} {raw : Bodies} {rev : Rev} {order : List Bell} (q : List Bell) (hq : q ⊆ p.code)
    (h : p.Found init c raw rev order) :
    ∃ out r v os, p.Found init out r v os ∧ order ⊆ os ∧
      (∀ a ∈ q, present out a) ∧
      (∀ a ∈ os, a ∉ order → ∀ k, (p.net.raw a).Calls k → present out k) ∧
      discoverRun (p.long pend) c raw rev order q = queueRun (p.long pend) out r v os os := by
  cases q with
  | nil =>
    exact ⟨c,raw,rev,order,h,List.Subset.refl _,by simp,fun _ ha hn => False.elim (hn ha),
      discover_nil _ _ _ _ _⟩
  | cons b q =>
    have tail : q ⊆ p.code := fun _ ha => hq (.tail _ ha)
    have hb : b ∈ p.code := hq List.mem_cons_self
    by_cases hn : present c b
    · obtain ⟨out,r,v,os,f,sub,done,closed,run⟩ := discover build q tail h
      refine ⟨out,r,v,os,f,sub,?_,closed,
        (discover_skip _ _ _ _ _ b q hn).trans run⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (f.covered _).mpr (((h.covered _).mp hn).imp_right (fun ha => sub ha))
      · exact done a ha
    · obtain ⟨orig,ks,c',hc,opt,tree,width,ha,he,kids,hm,hy,hl,hv⟩ := build c h.valid b hb hn
      have next := h.add hb hn ha ⟨orig,ks,opt,tree,width,he⟩ hm hy hl hv
      have more : destinations (p.body b) ++ q ⊆ p.code :=
        fun _ hx => (List.mem_append.mp hx).elim (@kids _) (@tail _)
      obtain ⟨out,r,v,os,f,sub,done,closed,run⟩ := discover build _ more next
      refine ⟨out,r,v,os,f,fun _ hx => sub (.tail _ hx),?_,?_,?_⟩
      · intro a hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact (f.covered _).mpr (.inr (sub List.mem_cons_self))
        · exact done a (List.mem_append.mpr (.inr hi))
      · intro a hi old k edge
        by_cases e : a = b
        · subst a
          rw [he] at edge
          exact done k (List.mem_append.mpr (.inl
            ((destinations_spec (p.body b) ks.reverse k).mpr edge)))
        · exact closed a hi (by simp [e,old]) k edge
      · have miss : Treap.has c.rest.live b = false := Bool.eq_false_iff.mpr hn
        exact (discover_fresh c raw rev order p.L p.j pend b q miss orig _ c' ks hc opt).trans run
termination_by (p.code.length - order.length,q.length)
decreasing_by
  · subst_vars; exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have len := List.Nodup.length_le_of_subset next.nodup next.inside
    simp only [List.length_cons] at len ⊢
    omega

end Program
end
end Formalization.Link.Workers.Work
