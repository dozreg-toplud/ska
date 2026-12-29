import proofs.Link.Entries.Found

/-! The concrete +compile-nary gate. The two worklists compute the same
layouts for all invocation orders and all pending registrations. -/
namespace Formalization.Link.Entries.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Nary Trim SkaModel.Total SkaModel.Opt
noncomputable section

namespace Program

variable (p : Program)

def Stored (b : Bell) (y : Straight TM) : Prop :=
  Source (p.body b) (p.net.raw b) ∧ ∃ bl seen,
    (p.net.raw b).scans p.net.live = some (bl,seen) ∧ Result (p.body b) y bl seen

structure Valid (c : CacheX) : Prop where
  summaries : p.summaries c
  cached : p.net.Cached (present c) (masks c.rest.live)
  stored : ∀ b, present c b → ∃ y, Treap.get c.nary b = some y ∧ p.Stored b y

def Local : Prop :=
  ∀ c c' : CacheX, p.summaries c → c'.sccs = c.sccs → c'.rest.inl = c.rest.inl →
    c'.rest.sure = c.rest.sure → c'.rest.shapes = c.rest.shapes → p.summaries c'

variable {p} {init c out : CacheX} {raw : Bodies} {rev : Rev} {order roots : List Bell}
    {b : Bell} {y : Straight TM} {z : Masks} {d : Scans TM}

theorem Stored.ready (h : p.Stored b y) : Prepared y := by
  obtain ⟨⟨_,_,opt,_,_,he⟩,_,_,hs,cut,_,rfl,_⟩ := h
  rw [he] at hs
  exact (prepared opt hs).2 cut

theorem after (f : p.Found init c raw rev order) (s : Snapshot c raw order out z d)
    (a : Bell) : present out a ↔ present init a ∨ a ∈ order := by
  by_cases h : a ∈ order
  · obtain ⟨u,hu⟩ := s.known a h
    simp [present,Treap.has,hu,h]
  · rw [← f.covered]
    simp only [present,Treap.has,(s.outside a h).2]

theorem compileNary {pend : Noun} (build : p.Builds pend) (locality : p.Local) (valid : p.Valid init) (hr : roots ⊆ p.code) :
    ∃ out, (returns compileNaryFol (listNoun Bell.toNoun roots)
      (compilerCtx (p.long pend) init) (cacheNoun out)) ∧
      p.Valid out ∧ out.mono = init.mono ∧ (∀ a ∈ roots, present out a) ∧
      ∀ a, present init a → present out a ∧ Treap.get out.nary a = Treap.get init.nary a := by
  obtain ⟨c,raw,rev,order,f,_,covered,close,gate⟩ :=
    discover build roots hr (initial valid.summaries)
  have known : ∀ a ∈ order, ∃ old, Treap.get c.rest.live a = some old := by
    intro a ha
    exact ⟨Treap.empty,by rw [f.live,ite_eq_left ha]⟩
  obtain ⟨out,z,d,run,s,hfix,hoff,hmin⟩ :=
    queue f.sources f.reverse f.nodup _ f.start known
  have sol : (batch order p.net.raw f.sources.ok).Solution (masks init.rest.live) z := by
    refine ⟨?_,hoff⟩
    intro a ha
    obtain ⟨_,_,_,_,_,_,hw,hz,_⟩ := hfix a ha
    change z a = (p.net.raw a).reads z
    rw [Nary.Raw.reads,hw]
    exact hz
  have hc := valid.cached.extend f.fresh (fun a ha => ⟨f.active a ha,rfl⟩)
    (fun a ha k edge => (f.covered k).mp (close a ha (by simp) k edge)) sol hmin
  have cached : p.net.Cached (present out) (masks out.rest.live) := by
    rw [s.live,show present out = _ from funext fun a => propext (after f s a)]
    exact hc
  obtain ⟨hm,hs,hi,hu,hp⟩ := s.fixed
  refine ⟨out,driver _ _ _ _ (gate.trans (run _)),
    ⟨locality _ _ f.valid hs hi hu hp,cached,?_⟩,hm.trans f.mono,?_,?_⟩
  · intro a ha
    by_cases h : a ∈ order
    · obtain ⟨x,y,bl,t,hx,hy,hw,_,he⟩ := hfix a h
      obtain ⟨w,hw',src⟩ := f.sources a h
      rw [f.body a h] at hx hw'
      cases hx
      cases hw'
      rw [hc.scans (.inr h) (f.active a h)] at hw
      exact ⟨y,hy,src,bl,t,hw,he⟩
    · have hold := ((after f s a).mp ha).resolve_right h
      rw [(s.outside a h).1,f.nary]
      exact valid.stored a hold
  · intro a ha
    exact (after f s a).mpr ((f.covered a).mp (covered a ha))
  · intro a ha
    exact ⟨(after f s a).mpr (.inl ha),by rw [(s.outside a (fun h => f.fresh a h ha)).1,f.nary]⟩

theorem nary {pend : Noun} (build : p.Builds pend) (locality : p.Local) {s : SX}
    (hl : s.long = p.L) (hj : s.jets = p.j) (valid : p.Valid s.cache) (hb : b ∈ p.code) :
    ∃ out x, (Entry s pend b false x out) ∧ p.Valid out ∧ p.Stored b x := by
  obtain ⟨out,gate,hv,_,roots,_⟩ := compileNary build locality valid (roots := [b]) (by simp [hb])
  obtain ⟨x,hx,hs⟩ := hv.stored b (roots b List.mem_cons_self)
  refine ⟨out,x,.nary ?_ hx,hv,hs⟩
  rw [hl,hj]
  exact gate

end Program
end
end Formalization.Link.Entries.Work
