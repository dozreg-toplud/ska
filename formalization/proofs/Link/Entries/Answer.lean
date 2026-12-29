import proofs.Link.Entries.Program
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
variable {s : SX}

theorem run_compileNary (stat : StaticCode L) (hL : Valid L) (hc : CacheOK L j c)
    (pend : Noun) {roots : List Bell} (hr : roots ⊆ (program L j).code) :
    ∃ out, returns compileNaryFol (listNoun Bell.toNoun roots)
      (compilerCtx (longNoun L j pend) c) (cacheNoun out) ∧ CacheOK L j out ∧
      ∀ a ∈ roots, present out a := by
  obtain ⟨out,hg,hv,hm,hs,_⟩ := Program.compileNary (builds stat hL j pend) (locality L j) hc.compileNary hr
  exact ⟨out,hg,⟨hv,by rw [hm]; exact hc.mono⟩,hs⟩

theorem entry (stat : StaticCode s.long) (hL : Valid s.long) (hc : CacheOK s.long s.jets s.cache)
    (hb : Has s.long b) (m : Bool) (pend : Noun) :
    ∃ y d, Entries.Entry s pend b m y d ∧ CacheOK s.long s.jets d ∧
      Trimmed (network s.long s.jets).live (build s.long s.jets b m) m y := by
  cases m with
  | false =>
    obtain ⟨out,hg,hv,hs⟩ := run_compileNary stat hL hc pend (roots := [b]) (by simp [mem_code,hb])
    obtain ⟨y,hy,ht⟩ := hv.compileNary.stored b (hs b List.mem_cons_self)
    exact ⟨y,out,.nary hg hy,hv,(stored_iff stat hL hb).mp ht⟩
  | true =>
    cases he : Treap.get s.cache.mono b with
    | some y => exact ⟨y,s.cache,.hit he,hc,(hc.mono b y he).2⟩
    | none =>
      have a := built stat hL hb s.jets true
      obtain ⟨n,t,nx,g,hgen,hf⟩ := a.gen
      obtain ⟨d,hd,hk,hcomp⟩ := hgen.compile hL hc.compileNary.summaries hb pend
      obtain ⟨out,hg,hv,hs⟩ := run_compileNary stat hL (hc.keep hd hk) pend a.kids
      obtain ⟨bl,seen,hw⟩ := a.opt.scan (Trim.masks out.rest.live)
      let z := build s.long s.jets b true
      have ht : Trimmed (network s.long s.jets).live z true {z.out with blocks := bl} := by
        have eq := z.raw.scans_congr (l := Trim.masks out.rest.live) (l' := (network s.long s.jets).live)
          (fun k h => hv.compileNary.cached.correct k (hs k ((destinations_spec _ z.order.reverse k).mpr h)))
        exact ⟨bl,seen,eq.symm.trans hw,rfl⟩
      exact ⟨_,_,.miss he (hcomp _ hf) a.opt hg hw,hv.put hb ht,ht⟩

theorem answer (stat : StaticCode s.long) (hL : Valid s.long) (hc : CacheOK s.long s.jets s.cache)
    (hb : Has s.long b) (m : Bool) (pend : Noun) :
    ∃ z d, Entries.Step s pend b m (z,{s with cache := d}) ∧ CacheOK s.long s.jets d ∧
      (m = true → z.nargs = 1 ∧ z.need = .this) ∧
      StraightDire (Has s.long) z ∧
      BellContractAt libP (after s.long s.jets) b m {z with need := shape s.long s.jets b m} := by
  obtain ⟨y,d,he,hv,ht⟩ := entry stat hL hc hb m pend
  have a := built stat hL hb s.jets m
  obtain ⟨k,z,hz,hu,law⟩ := ht.finish stat hL hb
  exact ⟨z,d,⟨y,d,k,rfl,he,(ht.ready a).1,hz⟩,hv,hu,
    dire_of_closed (switch_closed (ht.bells a) hz),law⟩

end
end Formalization.Link.Entries.Run
