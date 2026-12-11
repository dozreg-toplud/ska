import lemmas.Run.RunKernS

/-! # The shape of the code after `+copy` (track RN1, 2026-12-11)

`RunCopyLaw.lean` says what the code after `+copy` computes.  Here: what `+copy` makes of a segment whose head
has the two needs pending (`StructP.copy`), and that it keeps `StatOK` (`StatOK.copy`).  The step is one new
block in front of the segment (`StructP.head`): the block of `+copy`, with the ops of `+copy-need-make-ops`,
which define every register of the two sure needs that the merged need does not name (`CopyOut.cov`).

1. `StOK.rebump`, `copy_shape`: the state after `+copy`, block by block.
2. `StructP.copy`, `StatOK.copy`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The state after `+copy` -/

/-- A greater counter of registers. -/
theorem StOK.rebump {s : GenSf TM} (h : StOK s) (n : Nat) (hn : s.g.re ≤ n) :
    StOK ⟨{ s.g with re := n }, s.soft⟩ :=
  ⟨h.nodrop, h.lab, h.acyc, fun o b hb x hx => Nat.lt_of_lt_of_le (h.defs o b hb x hx) hn,
    fun k e hk => ⟨Nat.lt_of_lt_of_le (h.cond k e hk).1 hn, Nat.lt_of_lt_of_le (h.cond k e hk).2 hn⟩,
    fun o b hb x hx => Nat.lt_of_lt_of_le (h.uses o b hb x hx) hn⟩

/-- **The state after `+copy`**, where no block holds an entry of both needs: the state before with a greater
counter of registers and one new block, the ops `K` of `+copy-need-make-ops` and a hop to the `then` of the
`next`. -/
theorem copy_shape {s : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} {g' : Gen TM}
    (h : copyL first second s.g = some (nex, g')) (hok : StOK s) (C : CopyPre s first second) :
    ∃ n K, nex = ⟨copyLaz n first.laz second, jmp0 s.g.bo⟩ ∧ s.g.re ≤ g'.re ∧
      (∀ x ∈ flattenNeed n, x ∈ flattenNeed first.laz.sure.ned ∨ x ∈ flattenNeed second.sure.ned ∨ s.g.re ≤ x) ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed first.laz.sure.ned ∨ x ∈ flattenNeed second.sure.ned ∨
        s.g.re ≤ x) ∧
      (∀ x, x ∈ flattenNeed first.laz.sure.ned ∨ x ∈ flattenNeed second.sure.ned →
        x ∈ flattenNeed n ∨ x ∈ K.filterMap Opt.aliasDst) ∧
      g'.bo = s.g.bo + 1 ∧ g'.id = s.g.id ∧ g'.cond = s.g.cond ∧ g'.tags = s.g.tags ∧
      ∀ x, HoonMap.get g'.blocks x =
        HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], K, Termin.hop first.th⟩) x := by
  obtain ⟨n, K, ga, rfl, CO, hre2, P⟩ := copy_steps h hok C
  have hre1 : s.g.re ≤ ga.re := CO.re_le
  refine ⟨n, K, rfl, Nat.le_trans hre1 hre2, fun x hx => ?_, fun p hp x hx => ?_, CO.cov,
    (congrArg Gen.bo P.rest).trans rfl, (congrArg Gen.id P.rest).trans rfl,
    (congrArg Gen.cond P.rest).trans rfl, (congrArg Gen.tags P.rest).trans rfl, fun x => ?_⟩
  · rcases CO.regs x hx with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1.1)
  · rcases CO.kregs p hp x hx with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1.1)
  · rw [P.blocks x]
    show (HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop first.th⟩) x).map _ = _
    rw [HoonMap.get_put, HoonMap.get_put]
    by_cases hx : x = s.g.bo
    · rw [if_pos hx, if_pos hx]
      show some (⟨[], at1 s.g.bo K x ++ [], Termin.hop first.th⟩ : Blob) = _
      rw [show at1 s.g.bo K x = K from if_pos hx, List.append_nil]
    · rw [if_neg hx, if_neg hx, show at1 s.g.bo K x = [] from if_neg hx]
      cases HoonMap.get s.g.blocks x <;> rfl

/-! ## 2. `+copy` after a segment -/

/-- **`+copy` after a segment whose head is the `then` of the `next`, with both needs pending there.**  The new
block of `+copy` is the head, and the need handed back is pending at it.  The registers of the two needs are
allowed for the step (`hregs`); when a register is accounted for, the old head is no target (`hdrop`). -/
theorem StructP.copy {sa sb : GenSf TM} {gc : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat}
    {O : Nat → Prop} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} (hokb : StOK sb)
    (hstb : StatOK sb.g)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region (· = first.th.there)
      (fun x d => ReqAt first x d ∨
        ∃ q ∈ about (A 0) first.th.there second, q.o = x ∧ d ∈ flattenNeed q.sur.ned) O)
    (h : copyL first second sb.g = some (nex, gc)) (C : CopyPre sb first second)
    (htgt : ∀ t, tgt t → t < sa.g.bo)
    (hregs : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → sa.g.re ≤ x ∨ Reg x)
    (hdrop : ∀ d, O d → ¬ tgt first.th.there) :
    StructP sa.g gc Ent Reg Sur tgt region (· = nex.th.there) (ReqAt nex) O := by
  obtain ⟨n, K, rfl, hre, hnr, hkr, hcov, hbo, hid, hco, htg, hbl⟩ := copy_shape h hokb C
  have hsare := S1.loc.re_le
  -- the registers of the block
  have hK : ∀ r ∈ blobRegs (⟨[], K, Termin.hop first.th⟩ : Blob),
      r ∈ flattenNeed first.laz.sure.ned ∨ r ∈ flattenNeed second.sure.ned ∨ sb.g.re ≤ r := by
    intro r hr
    simp only [blobRegs, List.nil_append, List.mem_append, List.mem_flatMap] at hr
    rcases hr with ⟨p, hp, hr⟩ | hr
    · exact hkr p hp r hr
    · simp [Opt.finRegs, Opt.jmpRegs, C.goal.th_args] at hr
  have H := StructP.head (sb := ⟨{ sb.g with re := gc.re }, sb.soft⟩) (Hd := (· = sb.g.bo))
    (R := ReqAt ⟨copyLaz n first.laz second, jmp0 sb.g.bo⟩) (hokb.rebump gc.re hre) (hstb.rebump gc.re)
    (S1.rebump gc.re hre) ⟨[], K, Termin.hop first.th⟩ htgt
    (fun t ht => by simpa [finTargets] using ht) (fun h hh => Or.inl hh)
    (fun r hr => by
      rcases hK r hr with h1 | h1 | h1
      · exact hregs r (Or.inl (mem_lazyRegs.2 (Or.inl h1)))
      · exact hregs r (Or.inr (mem_lazyRegs.2 (Or.inl h1)))
      · exact Or.inl (Nat.le_trans hsare h1))
    (fun r hr => by
      show HoonMap.get sb.g.cond r = none
      rcases hK r hr with h1 | h1 | h1
      · exact C.goal.ncond r (mem_lazyRegs.2 (Or.inl h1))
      · exact C.ncond r (mem_lazyRegs.2 (Or.inl h1))
      · exact cond_none_of_ge hokb h1)
    (fun x d _ hr => by
      have hat : ∀ q : Req, (q ∈ entries (A 0) first.laz ∨ q ∈ entries (A 0) second) →
          q ∈ about (A 0) sb.g.bo (copyLaz n first.laz second) := by
        intro q hq
        rw [about_eq, entries_copyLaz]
        refine List.mem_cons_of_mem _ ?_
        simp only [entries, List.mem_append] at hq ⊢
        rcases hq with (hq | hq) | (hq | hq)
        · exact Or.inl (Or.inl hq)
        · exact Or.inr (Or.inl hq)
        · exact Or.inl (Or.inr hq)
        · exact Or.inr (Or.inr hq)
      have hsure : d ∈ flattenNeed first.laz.sure.ned ∨ d ∈ flattenNeed second.sure.ned →
          d ∈ Opt.blockDefs (⟨[], K, Termin.hop first.th⟩ : Blob) ∨
            ReqAt ⟨copyLaz n first.laz second, jmp0 sb.g.bo⟩ sb.g.bo d := by
        intro hd
        rcases hcov d hd with h1 | h1
        · exact Or.inr ⟨⟨sb.g.bo, (copyLaz n first.laz second).sure, A 0⟩, about_o, rfl, h1⟩
        · exact Or.inl h1
      rcases hr with ⟨q, hq, hqo, hdq⟩ | ⟨q, hq, hqo, hdq⟩
      · rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inr (hsure (Or.inl hdq))
        · exact Or.inl ⟨q, hat q (Or.inl hq), hqo, hdq⟩
      · rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inr (hsure (Or.inr hdq))
        · exact Or.inl ⟨q, hat q (Or.inr hq), hqo, hdq⟩)
    (fun h hh hne => (hne hh).elim)
    (fun x d _ hr => by
      obtain ⟨q, hq, hqo, hdq⟩ := hr
      have hq' : q ∈ about (A 0) sb.g.bo (copyLaz n first.laz second) := hq
      rw [about_eq] at hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact Or.inr hqo.symm
      · rcases mem_entries_copyLaz hq' with h1 | h1
        · exact Or.inl (Or.inl ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ h1, hqo, hdq⟩)
        · exact Or.inl (Or.inr ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ h1, hqo, hdq⟩))
    (fun d hd h _ hh ht => (hdrop d hd (hh ▸ ht)).elim)
  exact H.of_eq hbo rfl hid hbl (fun k => by rw [hco]; rfl) (fun x => by rw [htg]; rfl)

/-- **`+copy` keeps the static part of a well formed state.** -/
theorem StatOK.copy {sb : GenSf TM} {gc : Gen TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (hokb : StOK sb) (hstb : StatOK sb.g) (h : copyL first second sb.g = some (nex, gc))
    (C : CopyPre sb first second) : StatOK gc := by
  obtain ⟨n, K, rfl, hre, hnr, hkr, hcov, hbo, hid, hco, htg, hbl⟩ := copy_shape h hokb C
  have E := (hstb.rebump gc.re).emit (s := ⟨{ sb.g with re := gc.re }, sb.soft⟩) ⟨[], K, Termin.hop first.th⟩
    (fun r hr => by
      show HoonMap.get sb.g.cond r = none
      simp only [Opt.blockDefs, List.nil_append, Opt.getJmps, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hr
      rcases hr with hr | hr
      · obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hr
        rcases hkr p hp r (aliasDst_mem hpd) with h1 | h1 | h1
        · exact C.goal.ncond r (mem_lazyRegs.2 (Or.inl h1))
        · exact C.ncond r (mem_lazyRegs.2 (Or.inl h1))
        · exact cond_none_of_ge hokb h1
      · simp [Opt.jmpRegs, C.goal.th_args] at hr)
  exact E.of_eq hbo hid hbl (fun k => by rw [hco]; rfl) (fun x => by rw [htg]; rfl)

end Formalization.SkaModel.RunSpec
