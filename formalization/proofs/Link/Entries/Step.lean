import proofs.Link.Entries.Finish
import proofs.Link.Entries.Edges

/-! Link the compile step to the body generation and nary discovery. A mono
cache hit skips the entire optimization loop. Both kinds of entry go
through the final switch conversion, which is never written to cache. -/

namespace Formalization.Link.Entries
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Bake SkaModel.Nary

/-- A derivation of the result before switch conversion. -/
inductive Entry (s : SX) (pend : Noun) (b : Bell) : Bool → Straight TM → CacheX → Prop where
  | hit {out} (hit : Treap.get s.cache.mono b = some out) : Entry s pend b true out s.cache
  | nary {c out}
      (hw : returns compileNaryFol (C b.toNoun (A 0))
        (compilerCtx (longNoun s.long s.jets pend) s.cache) (cacheNoun c))
      (get : Treap.get c.nary b = some out) : Entry s pend b false out c
  | miss {raw opt : Straight TM} {c₁ c₂ : CacheX} {ks seen : List Nat} {bl : TM Blob}
      (miss : Treap.get s.cache.mono b = none)
      (compile : returns compileFol
        (C b.toNoun (C (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
          (C (A 0) (C (cacheNoun s.cache) (A 0))))) compileSccContext (C raw.toNoun (cacheNoun c₁)))
      (loop : Optimized raw opt ks)
      (compileNary : returns compileNaryFol (listNoun Bell.toNoun (destinations opt))
        (compilerCtx (longNoun s.long s.jets pend) c₁) (cacheNoun c₂))
      (scan : walk (Trim.masks c₂.rest.live) opt.blocks ks.reverse HoonMap.empty [] = some (bl,seen)) :
      Entry s pend b true {opt with blocks := bl}
        { c₂ with mono := Treap.put c₂.mono b {opt with blocks := bl} }

theorem Entry.run {s : SX} {pend : Noun} {b : Bell} {m : Bool} {x : Straight TM} {c : CacheX}
    (h : Entry s pend b m x c) :
    returns (bif m then monoFol else naryFol) b.toNoun
      (C corB6 (C (stNoun s pend) corLib)) (C x.toNoun (cacheNoun c)) := by
  cases h with
  | hit hh => exact mono_hit _ _ _ _ hh
  | nary hw hg => exact nary_run _ _ _ _ _ hw hg
  | @miss raw opt c₁ c₂ ks seen bl hm hc hl hw hs =>
    obtain ⟨v,_,he⟩ := Trim.scan hl c₂.rest.live (A 0) hs
    exact mono_miss (jetsNoun s.jets pend) (memoNoun s.long.memo) (codeNoun s.long.code)
      (callsNoun s.long) (C (FinMap.toNoun FinMap.setNoun s.long.vars)
        (FinMap.toNoun (fun (e : VarEntry FinMap) => e.seek.toNoun) s.long.code))
      _ _ _ _ _ _ _ _ _ hm hc hl.gate (edges_run opt) hw
      (he.trans (Trim.walk_mono_exit opt _ bl v))

def Step (s : SX) (pend : Noun) (b : Bell) (m : Bool) (p : Straight TM × SX) : Prop :=
  ∃ (x : Straight TM) (c : CacheX) (sfuel : Nat), p.2 = {s with cache := c} ∧
    Entry s pend b m x c ∧ Opt.NoLti x.blocks ∧ finishG (Total.passesH sfuel).switch x = some p.1

theorem Step.run {s : SX} {pend : Noun} {b : Bell} {m : Bool} {p : Straight TM × SX}
    (h : Step s pend b m p) :
    ∃ (x : Straight TM) (c : CacheX), p.2 = {s with cache := c} ∧
      returns (bif m then monoFol else naryFol) b.toNoun (C corB6 (C (stNoun s pend) corLib))
        (C x.toNoun (cacheNoun c)) ∧
      returns optFol x.toNoun optimizeContext p.1.toNoun := by
  obtain ⟨x,c,sfuel,hp,he,hb,hf⟩ := h
  exact ⟨x,c,hp,he.run,finish_ssa_link sfuel _ _ hb hf⟩

/-- Evidence retained with a cached body. Neither compilation mode
requires a bound on the original formula or on the number of registers. -/
def Prepared (x : Straight TM) : Prop :=
  Opt.NoLti x.blocks ∧ ∃ raw opt ks, Optimized raw opt ks ∧ Trim.Shape opt.blocks x.blocks ks

theorem prepared {raw opt : Straight TM} {ks : List Nat} (ho : Optimized raw opt ks)
    {l : Masks} {bl : TM Blob} {seen : List Nat}
    (hw : walk l opt.blocks ks.reverse HoonMap.empty [] = some (bl,seen)) :
    Prepared {opt with blocks := bl} ∧ ∀ cut, Prepared (Trim.renamed cut bl) := by
  have nl := Trim.walk_plain ho.plain (by intro _ _ h; rw [HoonMap.get_empty] at h; cases h) hw
  have hs := Trim.shape hw
  exact ⟨⟨nl,raw,opt,ks,ho,hs⟩,fun cut => ⟨Trim.renamed_plain cut nl,raw,opt,ks,ho,hs.renamed cut⟩⟩

theorem Prepared.step {s : SX} {b : Bell} {m : Bool} {x : Straight TM} {c : CacheX}
    (h : Prepared x) (entry : ∀ pend, Entry s pend b m x c) :
    ∃ y : Straight TM, y.need = x.need ∧ y.nargs = x.nargs ∧
      ∀ pend, Step s pend b m (y,{s with cache := c}) := by
  obtain ⟨hn,raw,opt,ks,ho,hb⟩ := h
  obtain ⟨fuel,y,hy,_,he⟩ := Trim.finish (x := x) ho hb hn
  exact ⟨y,he.1,he.2,fun pend => ⟨x,c,fuel,rfl,entry pend,hn,hy⟩⟩

end Formalization.Link.Entries
