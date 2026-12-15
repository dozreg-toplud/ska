import lemmas.Run.RunKernS

/-! # The shape of the code after `+copy` (track RN1, 2026-12-11; the merging `+copy-lazy` 2026-12-13)

`RunCopyLaw.lean` says what the code after `+copy` computes.  Here: what `+copy` makes of a segment whose head
has the two needs pending (`StructP.copy`), and that it keeps `StatOK` (`StatOK.copy`).  The step is one new
block in front of the segment (`StructP.head`), the block of `+copy`, and then the ops of the merges in front of
that block and of the blocks that hold an entry of each need (`StructP.prep`): they define every register of the
needs that the merged needs do not name (`CopyOut.cov`).

1. `StOK.rebump`, `copy_shape`, `copy_cond`: the state after `+copy`.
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
    StOK ⟨{ s.g with re := n }, s.soft, s.sofp⟩ :=
  ⟨h.nodrop, h.lab, h.acyc, fun o b hb x hx => Nat.lt_of_lt_of_le (h.defs o b hb x hx) hn,
    fun k e hk => ⟨Nat.lt_of_lt_of_le (h.cond k e hk).1 hn, Nat.lt_of_lt_of_le (h.cond k e hk).2 hn⟩,
    fun o b hb x hx => Nat.lt_of_lt_of_le (h.uses o b hb x hx) hn⟩

/-- **The state after `+copy`**: the state before with one new block, a hop to the `then` of the `next`, and the
ops of the merges `T` in front of their blocks.  The merged needs and the ops name new registers and registers
of the needs they merge; every register of those is named by the merged need or defined by an op. -/
theorem copy_shape {s : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} {g' : Gen TM}
    (h : copyL first second s.g = some (nex, g')) (hok : StOK s) (C : CopyPre s first second) :
    ∃ T U, CopyMer s first second nex g' T U ∧ StOK (hopS s first.th) ∧ Prep (triK T) (hopS s first.th).g g' ∧
      (∀ t ∈ T, ∀ x ∈ t.regs, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second) ∧
      (∀ t ∈ T, ∀ x ∈ flattenNeed t.n, s.g.re ≤ x ∨ x ∈ t.regs) ∧
      (∀ t ∈ T, ∀ p ∈ t.K, ∀ x ∈ Opt.poleRegs p, s.g.re ≤ x ∨ x ∈ t.regs) ∧
      (∀ t ∈ T, ∀ x ∈ t.regs, x ∈ flattenNeed t.n ∨ x ∈ t.K.filterMap Opt.aliasDst) := by
  obtain ⟨T, U, X⟩ := copy_mer h hok C
  obtain ⟨hok1, hndTU, hmem⟩ := X.pre hok C
  obtain ⟨ndT, _, _⟩ := List.nodup_append.1 hndTU
  have hin : ∀ x ∈ T.flatMap Tri.regs, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second := fun x hx =>
    (hmem x).1 (List.mem_append_left _ hx)
  obtain ⟨_, P, _, _, rN, rK, cov, _⟩ := mer_law T (s := hopS s first.th) X.mer hok1 ndT
    (fun x hx => (hin x hx).elim (C.goal.regs x) (C.regs x))
    (fun x hx => (hin x hx).elim (C.goal.ncond x) (C.ncond x))
  exact ⟨T, U, X, hok1, P, fun t ht x hx => hin x (List.mem_flatMap.2 ⟨t, ht, hx⟩),
    fun t ht x hx => (rN t ht x hx).2, fun t ht p hp x hx => (rK t ht p hp x hx).2, cov⟩

/-- `+copy` makes no proxy. -/
theorem copy_cond {s : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} {g' : Gen TM}
    (h : copyL first second s.g = some (nex, g')) (hok : StOK s) (C : CopyPre s first second) :
    g'.cond = s.g.cond := by
  obtain ⟨T, U, _, _, P, _⟩ := copy_shape h hok C
  have := congrArg Gen.cond P.rest; exact this

/-! ## 2. `+copy` after a segment -/

set_option maxHeartbeats 800000 in
/-- **`+copy` after a segment whose head is the `then` of the `next`, with both needs pending there.**  The new
block of `+copy` is the head, and the need handed back is pending at it.  The registers of the two needs are
allowed for the step (`hregs`); when a register is accounted for, the old head is no target (`hdrop`) and the
register is below `re-gen` (`hO`); the entries of the second need are in new blocks or in blocks the step may
change (`hent`: `+copy-lazy` puts ops in front of the blocks that hold an entry of each need). -/
theorem StructP.copy {sa sb : GenSf TM} {gc : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat}
    {O : Nat → Prop} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} (hokb : StOK sb)
    (hstb : StatOK sb.g)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region (· = first.th.there)
      (fun x d => ReqAt first x d ∨
        ∃ q ∈ about (A 0) first.th.there second, q.o = x ∧ d ∈ flattenNeed q.sur.ned) O)
    (h : copyL first second sb.g = some (nex, gc)) (C : CopyPre sb first second)
    (htgt : ∀ t, tgt t → t < sa.g.bo)
    (hregs : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → sa.g.re ≤ x ∨ Reg x)
    (hdrop : ∀ d, O d → ¬ tgt first.th.there)
    (hent : ∀ q ∈ entries (A 0) second, sa.g.bo ≤ q.o ∨ Ent q.o)
    (hO : ∀ d, O d → d < sb.g.re) :
    StructP sa.g gc Ent Reg Sur tgt region (· = nex.th.there) (ReqAt nex) O := by
  obtain ⟨T, U, X, hok1, P, hin, rN, rK, cov⟩ := copy_shape h hokb C
  have hsabo := S1.loc.bo_le
  have hsare := S1.loc.re_le
  have hbR : ∀ r, r ∉ blobRegs (⟨[], [], Termin.hop first.th⟩ : Blob) := fun r hr => by
    simp [blobRegs, Opt.finRegs, Opt.jmpRegs, C.goal.th_args] at hr
  -- a request at the old head or at an entry, against the same at the new block
  have mv : ∀ (l : Lazy LS) (q : Req), q ∈ about (A 0) first.th.there l →
      q ∈ entries (A 0) l ∨ q = ⟨first.th.there, l.sure, A 0⟩ := fun l q hq => by
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  have ent_in : ∀ (l : Lazy LS) (q : Req), q ∈ entries (A 0) l → q ∈ about (A 0) sb.g.bo l := fun l q hq => by
    rw [about_eq]; exact List.mem_cons_of_mem _ hq
  -- the hop block: the requests at the old head are now at the block
  have H1 := StructP.head (Hd := (· = sb.g.bo))
    (R := fun x d => ∃ q ∈ about (A 0) sb.g.bo first.laz ++ about (A 0) sb.g.bo second,
      q.o = x ∧ d ∈ flattenNeed q.sur.ned) hokb hstb S1 ⟨[], [], Termin.hop first.th⟩ htgt
    (fun t ht => by simpa [finTargets] using ht) (fun h hh => Or.inl hh)
    (fun r hr => (hbR r hr).elim) (fun r hr => (hbR r hr).elim)
    (fun x d _ hr => by
      rcases hr with ⟨q, hq, hqo, hdq⟩ | ⟨q, hq, hqo, hdq⟩
      · rcases mv first.laz q hq with h1 | rfl
        · exact Or.inl ⟨q, List.mem_append_left _ (ent_in _ q h1), hqo, hdq⟩
        · exact Or.inr (Or.inr ⟨_, List.mem_append_left _ about_o, rfl, hdq⟩)
      · rcases mv second q hq with h1 | rfl
        · exact Or.inl ⟨q, List.mem_append_right _ (ent_in _ q h1), hqo, hdq⟩
        · exact Or.inr (Or.inr ⟨_, List.mem_append_right _ about_o, rfl, hdq⟩))
    (fun h hh hne => (hne hh).elim)
    (fun x d _ hr => by
      obtain ⟨q, hq, hqo, hdq⟩ := hr
      rcases List.mem_append.1 hq with hq | hq
      · rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inr hqo.symm
        · exact Or.inl (Or.inl ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ hq, hqo, hdq⟩)
      · rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inr hqo.symm
        · exact Or.inl (Or.inr ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ hq, hqo, hdq⟩))
    (fun d hd h _ hh ht => (hdrop d hd (hh ▸ ht)).elim)
  -- the merges
  have hTx : ∀ x, triK T x ≠ [] → ∃ t ∈ T, t.o = x := fun x hx =>
    Classical.byContradiction (fun hne => hx (triK_nil_of (fun t ht e => hne ⟨t, ht, e⟩)))
  have hOld : ∀ t ∈ T, ∀ d ∈ t.regs, ∃ q ∈ about (A 0) sb.g.bo first.laz ++ about (A 0) sb.g.bo second,
      q.o = t.o ∧ d ∈ flattenNeed q.sur.ned := fun t ht d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact ⟨t.oldL (A 0), X.olds.mem_iff.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)),
        rfl, hd⟩
    · exact ⟨t.oldR (A 0), X.olds.mem_iff.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)),
        rfl, hd⟩
  rw [show nex = ⟨nex.laz, jmp0 sb.g.bo⟩ from by rw [← X.th]]
  refine StructP.prep (sa := sa) (sb := hopS sb first.th) hok1 H1 P ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := hTx x hx
    rcases X.blk t ht with h1 | ⟨_, h1⟩
    · exact Or.inl (by omega)
    · exact hent _ h1
  · intro x p hp k hk
    obtain ⟨t, ht, _, hpt⟩ := mem_triK.1 hp
    show HoonMap.get sb.g.cond k = none ∧ _
    rcases rK t ht p hpt k hk with h1 | h1
    · exact ⟨cond_none_of_ge hokb h1, Or.inl (by omega)⟩
    · have h2 := hin t ht k h1
      exact ⟨h2.elim (C.goal.ncond k) (C.ncond k), hregs k h2⟩
  · intro x d hd hOd
    obtain ⟨p, hp, hpd⟩ := mem_dst.1 hd
    obtain ⟨t, ht, rfl, hpt⟩ := mem_triK.1 hp
    rcases rK t ht p hpt d (aliasDst_mem hpd) with h1 | h1
    · have := hO d hOd; omega
    · exact hOld t ht d h1
  · intro x d hOd hr
    obtain ⟨q, hq, hqo, hdq⟩ := hr
    rcases List.mem_append.1 (X.olds.mem_iff.1 hq) with h1 | h1
    · obtain ⟨t, ht, hqt⟩ := List.mem_flatMap.1 h1
      have hdt : d ∈ t.regs ∧ t.o = x := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqt
        rcases hqt with rfl | rfl
        · exact ⟨List.mem_append_left _ hdq, hqo⟩
        · exact ⟨List.mem_append_right _ hdq, hqo⟩
      rcases cov t ht d hdt.1 with h2 | h2
      · exact Or.inl ⟨t.new (A 0), X.news.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem ht)),
          hdt.2, h2⟩
      · obtain ⟨p, hp, hpd⟩ := mem_dst.1 h2
        exact Or.inr (mem_dst.2 ⟨p, mem_triK.2 ⟨t, ht, hdt.2, hp⟩, hpd⟩)
    · exact Or.inl ⟨q, X.news.mem_iff.2 (List.mem_append_right _ h1), hqo, hdq⟩
  · intro x d hOd hr
    obtain ⟨q, hq, hqo, hdq⟩ := hr
    have hq' : q ∈ about (A 0) sb.g.bo nex.laz := hq
    rcases List.mem_append.1 (X.news.mem_iff.1 hq') with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
      rcases rN t ht d hdq with h2 | h2
      · have := hO d hOd; omega
      · obtain ⟨q2, hq2, hqo2, hdq2⟩ := hOld t ht d h2
        exact ⟨q2, hq2, hqo2.trans hqo, hdq2⟩
    · exact ⟨q, X.olds.mem_iff.2 (List.mem_append_right _ h1), hqo, hdq⟩
  · intro d _ h hh ht
    have h1 := htgt h ht
    have h2 : h = sb.g.bo := hh
    omega

/-- **`+copy` keeps the static part of a well formed state.** -/
theorem StatOK.copy {sb : GenSf TM} {gc : Gen TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (hokb : StOK sb) (hstb : StatOK sb.g) (h : copyL first second sb.g = some (nex, gc))
    (C : CopyPre sb first second) : StatOK gc := by
  obtain ⟨T, U, X, hok1, P, hin, rN, rK, cov⟩ := copy_shape h hokb C
  have hst1 : StatOK (hopS sb first.th).g := hstb.emit _ (fun r hr => by
    simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, C.goal.th_args] at hr)
  refine hst1.prep P (fun x d hd => ?_)
  obtain ⟨p, hp, hpd⟩ := mem_dst.1 hd
  obtain ⟨t, ht, _, hpt⟩ := mem_triK.1 hp
  show HoonMap.get sb.g.cond d = none
  rcases rK t ht p hpt d (aliasDst_mem hpd) with h1 | h1
  · exact cond_none_of_ge hokb h1
  · exact (hin t ht d h1).elim (C.goal.ncond d) (C.ncond d)

end Formalization.SkaModel.RunSpec
