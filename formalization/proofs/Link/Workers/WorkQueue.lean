import proofs.Link.Workers.WorkSet

/-! The worker cache after each iteration of the second worklist.
A visit always stores the new body, even if no live input changes. -/
namespace Formalization.Link.Workers.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Worker Trim SkaModel.Total SkaModel.Opt
noncomputable section


def Source (s : Straight TM) (x : Worker.Raw TM) : Prop :=
  ∃ orig ks, Optimized orig s ks ∧ Tree s.need ∧ countArgs s.need = some s.nargs ∧
    x = ⟨s.blocks, ks.reverse, s.nargs⟩

def Sources (raw : Bodies) (order : List Bell) (xs : Bell → Worker.Raw TM) : Prop :=
  ∀ b ∈ order, ∃ s, Treap.get raw b = some s ∧ Source s (xs b)

def Reverse (rev : Rev) (order : List Bell) (xs : Bell → Worker.Raw TM) : Prop :=
  ∀ b a, Treap.has (getJuB rev b) a = true ↔ a ∈ order ∧ (xs a).Calls b

variable {raw : Bodies} {order : List Bell} {xs : Bell → Worker.Raw TM}
    {rev : Rev} {init c : CacheX} {l : Masks} {d : Scans TM} {b : Bell}

theorem Sources.ok (h : Sources raw order xs) (b : Bell) (hb : b ∈ order) :
    WalkOK (xs b).bl (xs b).revTopo := by
  obtain ⟨s,_,_,ks,opt,_,_,he⟩ := h b hb
  rw [he]
  exact opt.walkOK

theorem Reverse.requeue (h : Reverse rev order xs) (b : Bell) (q : List Bell) (a : Bell) :
    a ∈ more rev b q ↔ a ∈ order ∧ (xs a).Calls b ∧ a ∉ q := by
  rw [more_spec, h, and_assoc]

def Result (s out : Straight TM) (bl : TM Blob) (seen : List Nat) : Prop :=
  ∃ cut, cutInput (observed seen) s.need 0 = some cut ∧ out = renamed cut bl ∧
    NoLti out.blocks ∧ ∀ sub args, SkaModel.split (guardInput (observed seen) s.need 0) sub = some args →
      SkaModel.split out.need sub = some args ∧ out.nargs = args.length

structure Snapshot (init : CacheX) (raw : Bodies) (order : List Bell) (c : CacheX)
    (l : Masks) (d : Scans TM) : Prop where
  fixed : c.mono = init.mono ∧ c.sccs = init.sccs ∧ c.rest.inl = init.rest.inl ∧
    c.rest.sure = init.rest.sure ∧ c.rest.plans = init.rest.plans
  outside : ∀ a, a ∉ order → Treap.get c.nary a = Treap.get init.nary a ∧
    Treap.get c.rest.live a = Treap.get init.rest.live a
  live : masks c.rest.live = l
  known : ∀ a ∈ order, ∃ old, Treap.get c.rest.live a = some old
  saved : ∀ a ∈ order, ∀ bl seen, d a = some (bl,seen) →
    ∃ s out, Treap.get raw a = some s ∧ Treap.get c.nary a = some out ∧ Result s out bl seen

theorem Snapshot.save_body (h : Snapshot init raw order c l d) (hb : b ∈ order)
    {s out : Straight TM} (hs : Treap.get raw b = some s) {bl seen}
    (hw : (xs b).scans l = some (bl,seen)) (hr : Result s out bl seen) :
    Snapshot init raw order (save c b out) l (store xs l d b) where
  fixed := h.fixed
  outside := by
    intro a ha
    have ne : a ≠ b := by rintro rfl; exact ha hb
    simpa [save,Treap.get_put,ne] using h.outside a ha
  live := h.live
  known := h.known
  saved := by
    intro a ha y t hy
    by_cases e : a = b
    · subst a
      simp [Worker.store,hw] at hy
      obtain ⟨rfl,rfl⟩ := hy
      exact ⟨s,out,hs,by simp [save,Treap.get_put],hr⟩
    · simpa [save,Treap.get_put,e] using h.saved a ha y t (by simpa [Worker.store,e] using hy)

theorem Snapshot.update (h : Snapshot init raw order c l d) (hb : b ∈ order)
    {g : Worker.Graph} {v : SetN} (hv : mask v = g.step l b) :
    Snapshot init raw order (mark c b v) (g.write l b) d where
  fixed := h.fixed
  outside := by
    intro a ha
    have ne : a ≠ b := by rintro rfl; exact ha hb
    simpa [mark,Treap.get_put,ne] using h.outside a ha
  live := by
    funext a
    rw [mark_masks,h.live,hv]
    rfl
  known := by
    intro a ha
    by_cases e : a = b
    · exact ⟨v,by simp [mark,Treap.get_put,e]⟩
    · simpa [mark,Treap.get_put,e] using h.known a ha
  saved := h.saved

open Classical in
theorem visit (hs : Sources raw order xs) (h : Snapshot init raw order c l d)
    (hb : b ∈ order) (q : List Bell) (hn : (b :: q).Nodup) (rev : Rev) :
    ∃ out v, Snapshot init raw order (save c b out) l (Worker.store xs l d b) ∧
      mask v = (xs b).reads l ∧
      ∀ long, queueRun long c raw rev order (b :: q) =
        if (xs b).reads l = l b then queueRun long (save c b out) raw rev order q
        else queueRun long (mark (save c b out) b v) raw rev order (more rev b q ++ q) := by
  obtain ⟨s,hr,orig,ks,opt,tree,width,hx⟩ := hs b hb
  obtain ⟨old,ho⟩ := h.known b hb
  obtain ⟨bl,t,hw⟩ := (xs b).valid (hs.ok b hb) l
  have hw' := hw
  rw [hx, ← h.live] at hw'
  obtain ⟨cut,hcut,_,hm,hp,ht,hargs⟩ := split_run opt c.rest.live tree width hw'
  have he : mask (used cut) = (xs b).reads l := by
    rw [Worker.Raw.reads,hw]
    simp only [hx]
    exact hm
  have he' : mask old = l b := by rw [← h.live,masks,ho]
  refine ⟨renamed cut bl,used cut,h.save_body hb hr hw ⟨cut,hcut,rfl,hp,hargs⟩,he,?_⟩
  intro long
  rw [queue_step long c raw rev order b q hn _ _ _ _ hr ho ht]
  simp only [mask_eq,he,he']

theorem queue_writes (hs : Sources raw order xs) (hr : Reverse rev order xs)
    {q : List Bell} {z : Masks} {f : Scans TM}
    (run : Writes (batch order xs hs.ok) xs (more rev) l q d z f)
    (hq : q ⊆ order) (hn : q.Nodup) (h : Snapshot init raw order c l d) :
    ∃ c', (∀ long, queueRun long c raw rev order q = some (cacheNoun c')) ∧ Snapshot init raw order c' z f := by
  induction run generalizing c with
  | stop => exact ⟨c,fun _ => queue_nil _ _ _ _ _,h⟩
  | @same l z b q d f he _ ih =>
    have hb := hq (List.mem_cons_self (a := b))
    obtain ⟨out,v,hs',_,eq⟩ := visit hs h hb q hn rev
    change (xs b).reads l = l b at he
    obtain ⟨y,hy,sy⟩ := ih (fun _ ha => hq (.tail _ ha)) (List.nodup_cons.mp hn).2 hs'
    exact ⟨y,fun long => by rw [eq long,ite_eq_left he,hy long],sy⟩
  | @grow l z b q d f he _ ih =>
    have hb := hq (List.mem_cons_self (a := b))
    obtain ⟨out,v,hs',hv,eq⟩ := visit hs h hb q hn rev
    change (xs b).reads l ≠ l b at he
    have sub : more rev b q ++ q ⊆ order := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ((hr.requeue b q a).mp ha).1
      · exact hq (.tail _ ha)
    obtain ⟨y,hy,sy⟩ := ih sub (more_nodup rev b q (List.nodup_cons.mp hn).2) (hs'.update hb hv)
    exact ⟨y,fun long => by rw [eq long,ite_eq_right he,hy long],sy⟩

/-- Each returned worker is the trim of the original SSA with *final*
callee masks, including when the last visit only changed its body. -/
theorem queue (hs : Sources raw order xs) (hr : Reverse rev order xs)
    (hn : order.Nodup) (base : Masks)
    (h0 : masks c.rest.live = (batch order xs hs.ok).start base)
    (hk : ∀ a ∈ order, ∃ old, Treap.get c.rest.live a = some old) :
    ∃ out z d, (∀ long, queueRun long c raw rev order order = some (cacheNoun out)) ∧
      Snapshot c raw order out z d ∧
      (∀ a ∈ order, ∃ s y bl seen,
        Treap.get raw a = some s ∧ Treap.get out.nary a = some y ∧
        (xs a).scans z = some (bl,seen) ∧ z a = demand (xs a).width seen ∧ Result s y bl seen) ∧
      (∀ a, a ∉ order → z a = base a) ∧
      ∀ m, (batch order xs hs.ok).Solution base m → Extends z m := by
  obtain ⟨z,d,run,hfix,hoff,hmin⟩ :=
    batch_cached order xs hs.ok base (fun _ => none) (more rev) hr.requeue
  have snap : Snapshot c raw order c ((batch order xs hs.ok).start base) (fun _ => none) :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,h0,hk,by simp⟩
  obtain ⟨out,hout,hf⟩ := queue_writes hs hr run (List.Subset.refl _) hn snap
  refine ⟨out,z,d,hout,hf,?_,fun a ha => (hoff a ha).1,hmin⟩
  intro a ha
  obtain ⟨bl,seen,hd,hw,hz⟩ := hfix a ha
  obtain ⟨s,y,hs,hy,he⟩ := hf.saved a ha bl seen hd
  exact ⟨s,y,bl,seen,hs,hy,hw,hz,he⟩

end
end Formalization.Link.Workers.Work
