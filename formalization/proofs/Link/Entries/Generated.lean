import proofs.Link.Entries.WalkRun

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {b : Bell}
    {mode : Bool} {n : Nomm} {t : NeedOrd} {nx : NextL LS} {s : GenSf TM}

def bodyRun (L j mode n t) :=
  run L j mode (Total.nsz n) (input mode t) n .done [] start

structure Generated (L : LongB FinMap) (j : JX FinMap Total.Regs) (b : Bell)
    (mode : Bool) (n : Nomm) (t : NeedOrd) (nx : NextL LS) (s : GenSf TM) : Prop where
  inlined : Cold.model L j b = some n
  axes : Axis10 n
  closed : Closed L n
  shape : inputShape b n = some t
  complete : Complete t
  built : bodyRun L j mode n t = some (nx,s)
  post : RunPost start .done nx s
  entry : EntG start .done nx s

theorem generate (hL : Valid L) (hc : Memo L j c) (hb : ∃ m, realOf L.code b = some m)
    (mode : Bool) : ∃ n t nx s, Generated L j b mode n t nx s := by
  obtain ⟨n,hn,ha,cl⟩ := Cold.model_total hL.inv hL.cover hL.inside hb j
  obtain ⟨t,ht,hc'⟩ := shape_total b ha
  obtain ⟨nx,s,he,hp,hen⟩ := total hL hc mode n ha cl _ (Nat.le_refl _) (input mode t)
    (Closed.hint cl) .done [] start fresh_gen0 trivial
  exact ⟨n,t,nx,s,hn,ha,cl,ht,hc',he,hp,hen⟩

theorem Generated.unique {n' t' nx' s'} (h : Generated L j b mode n t nx s)
    (h' : Generated L j b mode n' t' nx' s') : n = n' ∧ t = t' ∧ nx = nx' ∧ s = s' := by
  have hn := Option.some.inj (h.inlined.symm.trans h'.inlined)
  subst n'
  have ht := Option.some.inj (h.shape.symm.trans h'.shape)
  subst t'
  exact ⟨rfl,rfl,Prod.mk.inj (Option.some.inj (h.built.symm.trans h'.built))⟩

theorem Generated.drop (h : Generated L j b mode n t nx s) : s.g.drop = false :=
  h.post.keeps.g.keep.drop

theorem after_prepare (hc : Memo L j c) (h : Cold.Prepared L j b c d n t) :
    Memo L j (remember d b t) ∧ Keeps c (remember d b t) := by
  refine ⟨⟨h.cache hc.shapes,?_⟩,?_⟩
  · intro x r he
    apply hc.sure
    rw [← h.valid.sure]
    unfold remember at he
    split at he <;> exact he
  · have hk : Keeps c d := ⟨h.valid.mono,h.valid.nary,h.valid.live⟩
    unfold remember
    split
    · exact hk
    · exact ⟨hk.mono,hk.nary,hk.live⟩

theorem Generated.compile (hL : Valid L) (hc : Memo L j c) (hb : ∃ m, realOf L.code b = some m)
    (h : Generated L j b mode n t nx s) (pend : Noun) :
    ∃ e, Memo L j e ∧ Keeps c e ∧ ∀ y, Final b t s mode nx y →
      returns compileFol (sam (args L j pend) b.toNoun (cacheNoun c) mode)
        compileSccContext (C y.toNoun (cacheNoun e)) := by
  obtain ⟨d,n',t',hp⟩ := Cold.prepare hL.inv hL.cover hL.inside hc.shapes hb
  obtain rfl := Option.some.inj (hp.formula.symm.trans h.inlined)
  obtain rfl := Option.some.inj (hp.shape.symm.trans h.shape)
  obtain ⟨hm,hk⟩ := after_prepare hc hp
  obtain ⟨e,he,hk',hr⟩ := linked hL j mode n' h.axes h.closed _ (Nat.le_refl _) (input mode t')
    .done [] (g := start) hm rfl h.built pend b.toNoun
  exact ⟨e,he,hk.trans hk',fun _ hf => hp.compile hc.shapes pend _
    (start_run mode n' t' _ _ hr) h.drop hf⟩

end
end Formalization.Link.Entries.Run
