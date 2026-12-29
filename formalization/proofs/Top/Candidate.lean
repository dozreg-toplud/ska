import proofs.Top.EntryCompiler
import proofs.Link.Entries.Answer

/-! Instantiate the compiler obligations with the bodies and cache produced
by the entry gates in this pill. -/
namespace Formalization.Top.Entries
open SkaModel SkaModel.Frame Link Link.Entries.Run
set_option autoImplicit false

noncomputable def candidate : Layout := ⟨logical,CacheOK⟩

theorem Analysis.valid {s : SX} (h : Analysis s) : Valid s.long :=
  ⟨h.bake,h.cover,h.closed⟩

theorem correct : candidate.Correct where
  empty := CacheOK.empty _ _
  drop s hi j := CacheOK.drop hi.2 j
  extend := by
    intro s t hi ht g
    have e : Extension s.long s.jets t.long t.jets := ⟨hi.1.valid,ht.valid,g⟩
    exact ⟨CacheOK.scan hi.2 hi.1.static ht.static e,
      fun b hb => (e.layout hi.1.static ht.static (has_iff.mpr hb)).symm⟩
  compile := by
    intro s hi b hb m pend
    obtain ⟨z,d,hg,hc,hu,hk,hl⟩ := answer (s := s) (b := b)
      hi.1.static hi.1.valid hi.2 (has_iff.mpr hb) m pend
    exact ⟨z,d,hg,hc,hu,hk.mono (fun _ h => has_iff.mp h),hl⟩

end Formalization.Top.Entries
