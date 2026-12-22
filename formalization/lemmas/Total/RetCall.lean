import lemmas.Total.RetHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+need-ord-alloc-regs`, `+soft-new`, `+soft-bond` and the case `%mean` at mono `|` (track TOT, run five)

* `ShapeOK ord`: a shape that `+need-ord-alloc-regs` (Hoon 6744) takes and that a soft entry may have: no cell of
  two `%none` (the normalization of `$need`, Hoon 2828 to 2830: `[[%none ~] [%none ~]] --> [%none ~]`,
  `[%both x [%none ~] [%none ~]] --> [%this x]`; the arm asserts it, `?<  &(?=(%none -.hed) ?=(%none -.tel))`),
  and no `%lax` (a shape of a function has none: `~|(%lax-in-a-shape !!)`, Hoon 3791 on).  It is a STATIC
  hypothesis on the need of a callee, like (HINTED): row `totNeedDef` (runs T15, T16).
* `allocRegs_ret`: the arm returns on such a shape; its registers are new, each once; the need has the shape.
* `softBond_keeps`: `+soft-bond` (Hoon 5258) returns where the block of the call has its entry in `soft.gen`
  and the need asks something; the need it hands back is one entry at a new soft label, with `GoalOK`.
* `runKeeps_mean`: the case `%mean`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## `+need-ord-alloc-regs` -/

/-- A normalized shape with no `%lax`. -/
def ShapeOK : NeedOrd → Prop
  | NeedOrd.pair p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ ShapeOK p ∧ ShapeOK q
  | NeedOrd.both p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ ShapeOK p ∧ ShapeOK q
  | NeedOrd.lax _ _ => False
  | _ => True

/-- **`+need-ord-alloc-regs` returns** on a normalized shape with no `%lax`. -/
theorem allocRegs_ret : ∀ (ord : NeedOrd) (g : Gen TM), ShapeOK ord →
    Ret (needOrdAllocRegs ord : CM TM Need) g (fun ned g' => OnlyRe g g' ∧ (flattenNeed ned).Nodup ∧
      (∀ x ∈ flattenNeed ned, g.re ≤ x ∧ x < g'.re) ∧ NoPNN ned ∧ noLax ned = true ∧ needToOrd ned = ord) := by
  intro ord
  induction ord with
  | none =>
    intro g _
    exact Ret.pure ⟨OnlyRe.refl g, List.nodup_nil, fun x hx => (by cases hx), trivial, rfl, rfl⟩
  | this =>
    intro g _
    refine Ret.bind (re_retR g) fun r g1 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    exact Ret.pure ⟨OnlyRe.step g, by simp [flattenNeed], fun x hx => (by
      have : x = g.re := by simpa [flattenNeed] using hx
      subst this; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), trivial, rfl, rfl⟩
  | pair p q ihp ihq =>
    intro g hsh
    obtain ⟨hnn, hp, hq⟩ := hsh
    simp only [needOrdAllocRegs]
    refine Ret.bind (ihp g hp) fun h g1 h1 => ?_
    obtain ⟨o1, n1, r1, p1, l1, e1⟩ := h1
    refine Ret.bind (ihq g1 hq) fun t g2 h2 => ?_
    obtain ⟨o2, n2, r2, p2, l2, e2⟩ := h2
    have hne : ¬(h = Need.none ∧ t = Need.none) :=
      fun hh => hnn ⟨by rw [← e1, hh.1]; rfl, by rw [← e2, hh.2]; rfl⟩
    rw [if_neg hne]
    have le1 := o1.le
    have le2 := o2.le
    refine Ret.pure ⟨o1.trans o2, ?_, ?_, ⟨hne, p1, p2⟩, by simp [noLax, l1, l2], by simp [needToOrd, e1, e2]⟩
    · simp only [flattenNeed]
      refine List.nodup_append.2 ⟨n1, n2, fun a ha b hb => ?_⟩
      have := (r1 a ha).2; have := (r2 b hb).1; omega
    · intro x hx
      simp only [flattenNeed, List.mem_append] at hx
      rcases hx with hx | hx
      · have := r1 x hx; omega
      · have := r2 x hx; omega
  | both p q ihp ihq =>
    intro g hsh
    obtain ⟨hnn, hp, hq⟩ := hsh
    simp only [needOrdAllocRegs]
    refine Ret.bind (re_retR g) fun r g0 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (ihp _ hp) fun h g1 h1 => ?_
    obtain ⟨o1, n1, r1, p1, l1, e1⟩ := h1
    refine Ret.bind (ihq g1 hq) fun t g2 h2 => ?_
    obtain ⟨o2, n2, r2, p2, l2, e2⟩ := h2
    have hne : ¬(h = Need.none ∧ t = Need.none) :=
      fun hh => hnn ⟨by rw [← e1, hh.1]; rfl, by rw [← e2, hh.2]; rfl⟩
    rw [if_neg hne]
    have le1 := o1.le
    have le2 := o2.le
    have le1' : g.re + 1 ≤ g1.re := le1
    have r1' : ∀ x ∈ flattenNeed h, g.re + 1 ≤ x ∧ x < g1.re := r1
    refine Ret.pure ⟨((OnlyRe.step g).trans o1).trans o2, ?_, ?_, ⟨p1, p2⟩, by simp [noLax, l1, l2],
      by simp [needToOrd, e1, e2]⟩
    · simp only [flattenNeed]
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨n1, n2, fun a ha b hb => ?_⟩⟩
      · rcases List.mem_append.1 hm with hx | hx
        · have := r1' _ hx; omega
        · have := r2 _ hx; omega
      · have := (r1' a ha).2; have := (r2 b hb).1; omega
    · intro x hx
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · omega
      · have := r1' x hx; omega
      · have := r2 x hx; omega
  | lax p q _ _ => intro g hsh; exact hsh.elim

/-! ## `+soft-bond` -/

theorem liftO_some_ret {α : Type} (x : α) (s : GenSf TM) :
    Ret (Comp.liftS (liftO (some x)) : CMS TM α) s (fun a s' => a = x ∧ s' = s) := ⟨x, s, rfl, rfl, rfl⟩

/-- `+emit` in `CMS`, with `soft.gen` and `sofp.gen` as they were. -/
theorem emitS_retE (b : Blob) (s : GenSf TM) (hf : FinB s.g b) :
    Ret (Comp.liftS (emit b) : CMS TM Nat) s (fun o s' => o = s.g.bo ∧ KeepsR s.g s'.g ∧ Blk s'.g s.g.bo ∧
      s'.g.re = s.g.re ∧ s'.g.bo = s.g.bo + 1 ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp) := by
  refine (Ret.liftS (emit_retT b s.g hf)).mono fun o s' h => ?_
  obtain ⟨⟨k, ho, hb, hre, hbo⟩, hsoft, hsofp⟩ := h
  exact ⟨ho, k, ho ▸ hb, hre, hbo, hsoft, hsofp⟩

/-- `+emit` where the state does not drop code: the block map and the tags afterwards. -/
theorem emit_eqB {b : Blob} {g g' : Gen TM} {o : Nat} (h : (emit b : CM TM Nat) g = some (o, g'))
    (hd : g.drop = false) : g'.blocks = HoonMap.put g.blocks g.bo b ∧ g'.tags = g.tags := by
  have e : (emit b : CM TM Nat) g = some (g.bo, { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) := by
    simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure]
  rw [e] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- `emitS_retE` with the block map and the tags (run thirteen). -/
theorem emitS_retX (b : Blob) (s : GenSf TM) (hf : FinB s.g b) :
    Ret (Comp.liftS (emit b) : CMS TM Nat) s (fun o s' => o = s.g.bo ∧ KeepsR s.g s'.g ∧ Blk s'.g s.g.bo ∧
      s'.g.re = s.g.re ∧ s'.g.bo = s.g.bo + 1 ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp ∧
      (s.g.drop = false → s'.g.blocks = HoonMap.put s.g.blocks s.g.bo b ∧ s'.g.tags = s.g.tags)) :=
  (emitS_retE b s hf).eqn.mono fun o s' h => by
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, e⟩ := h
    obtain ⟨g', eg, rfl⟩ := liftS_law e
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun hd => emit_eqB eg hd⟩

/-- **(SOFT-BLK) where the block of a soft call is made**: at a state with (TERM), the block just made at
`bo-gen`, with no parameter and a hop to `out`, is `plain` and `last` of the entry. -/
theorem SoftBlk.fresh {g g' : Gen TM} {b : Blob} {t : Jmp} {c : SoftCall} (hT : TermOK g)
    (hb : g'.blocks = HoonMap.put g.blocks g.bo b) (ht : g'.tags = g.tags) (hbo : g'.bo = g.bo + 1)
    (htag : HoonMap.get g.tags g.bo = none) (hp : b.par = []) (hf : b.fin = Termin.hop t)
    (ho : t.there = c.out) (hpl : c.plain = g.bo) (hl : c.last = g.bo) : SoftBlk g' c := by
  refine ⟨⟨b, t, by rw [hpl, hb, HoonMap.get_put, if_pos rfl], hp, hf, ho⟩, by rw [hpl, hbo]; exact Nat.lt_succ_self _,
    by rw [hpl, ht]; exact htag, fun hj => ?_, Or.inl (hl.trans hpl.symm)⟩
  obtain ⟨k, bk, tk, hk, hbk, hfk, etk, -⟩ := hj
  rw [hpl] at hk etk
  rw [hb, HoonMap.get_put, if_neg (Nat.ne_of_lt hk)] at hbk
  have h1 := (hT.loc.fin k bk hbk).tgt tk.there (by rw [hfk]; simp [finTargets])
  rw [etk, hT.fresh (Nat.le_refl _)] at h1
  cases h1

theorem softLook_empty (p : SoftPart) : softLook p (HoonSet.empty : LS) = some true := by
  have e : HoonSet.toList (HoonSet.empty : LS) = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun x => HoonSet.mem_empty x
  unfold softLook
  split
  · rfl
  · rw [e]; rfl

/-- **`+soft-bond` returns and keeps the clauses**: from a state with `Fresh` where the block `call` (below
`bo-gen`) has its entry in `soft.gen`, at a need that asks something, with no `%lax`.  The need handed back is
one entry at the new soft label `bo-gen + 3`; `sofp.gen` is the same at every other label; `soft.gen` is the
same but at `call` and at the block of the bond. -/
theorem softBond_keeps {s : GenSf TM} {call : Nat} {ned : Need} {c : SoftCall} (region : List Nat)
    (hf : Fresh s) (hc : HoonMap.get s.soft call = some c) (hcl : call < s.g.bo) (hcb : Blk s.g call)
    (hreg : NeedOK s.g.re ned)
    (hne : ned ≠ Need.none) (hnp : NoPNN ned) (hnl : noLax ned = true)
    (hE : SoftBlkP s.g c) (hpc : c.kin ≠ 1 → c.plain = call) :
    Ret (softBond ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 call⟩ region : CMS TM (NextL LS)) s (fun r s' =>
      KeepsR s.g s'.g ∧ Fresh s' ∧ GoalOK s' r.laz ∧ ThOK s' r.th ∧
      r.laz = ⟨Sure.bunt, [⟨s.g.bo + 3, [], ⟨ned, HoonSet.empty⟩⟩]⟩ ∧
      (∀ l, l ≠ s.g.bo + 3 → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (∀ l, l ≠ call → l ≠ s.g.bo + 1 → HoonMap.get s'.soft l = HoonMap.get s.soft l) ∧
      HoonMap.get s'.soft call = none ∧
      ∃ c' : SoftCall, HoonMap.get s'.soft (s.g.bo + 1) = some c' ∧ SoftBlkP s'.g c') := by
  unfold softBond
  dsimp only
  refine Ret.bind (emitS_retX _ s (FinB.hop0 hcb)) fun l s1 h => ?_
  obtain ⟨rfl, k1, hb1, hre1, hbo1, hsoft1, hsofp1, hx1⟩ := h
  refine Ret.bind (emitS_retX _ s1 (FinB.hop0 hb1)) fun o s2 h => ?_
  obtain ⟨rfl, k2, hb2, hre2, hbo2, hsoft2, hsofp2, hx2⟩ := h
  refine Ret.bind (emitS_retX _ s2 (FinB.hop0 hb2)) fun h s3 hh => ?_
  obtain ⟨rfl, k3, hb3, hre3, hbo3, hsoft3, hsofp3, hx3⟩ := hh
  refine Ret.bind (Ret.liftS (setTag_retT ((k1.trans k2).trans k3) s1.g.bo region k1.keep.bo (by omega))).eqn
    fun _ s4 hh => ?_
  obtain ⟨⟨⟨kR, htag, hbo4, hre4, hbk4, -⟩, hsoft4, hsofp4⟩, eq4⟩ := hh
  have hx4 : s.g.drop = false → HoonMap.get s4.g.blocks s.g.bo = some ⟨[], [], Termin.hop (jmp0 call)⟩ ∧
      HoonMap.get s4.g.tags s.g.bo = none := fun hd => by
    have d1 : s1.g.drop = false := k1.keep.drop.trans hd
    have d2 : s2.g.drop = false := k2.keep.drop.trans d1
    have d3 : s3.g.drop = false := k3.keep.drop.trans d2
    obtain ⟨g4, e4, rfl⟩ := liftS_law eq4
    have e4' : some ((), if s3.g.drop = true then s3.g else { s3.g with tags := HoonMap.put s3.g.tags s1.g.bo region }) =
        some ((), g4) := e4
    rw [if_neg (by rw [d3]; simp)] at e4'
    cases e4'
    refine ⟨?_, ?_⟩
    · show HoonMap.get s3.g.blocks s.g.bo = _
      rw [(hx3 d2).1, HoonMap.get_put, if_neg (by omega), (hx2 d1).1, HoonMap.get_put, if_neg (by omega),
        (hx1 hd).1, HoonMap.get_put, if_pos rfl]
    · show HoonMap.get (HoonMap.put s3.g.tags s1.g.bo region) s.g.bo = none
      rw [HoonMap.get_put, if_neg (by omega), (hx3 d2).2, (hx2 d1).2, (hx1 hd).2]
      exact (hf _ (Nat.le_refl _)).2.2.1
  have hc4 : HoonMap.get s4.soft call = some c := by rw [hsoft4, hsoft3, hsoft2, hsoft1]; exact hc
  have es4 : s4.soft = s.soft := by rw [hsoft4, hsoft3, hsoft2, hsoft1]
  have ep4 : s4.sofp = s.sofp := by rw [hsofp4, hsofp3, hsofp2, hsofp1]
  have hbo4' : s4.g.bo = s.g.bo + 3 := by omega
  refine Ret.bind (P := fun _ s5 => s5 = { s4 with soft := HoonMap.put (HoonMap.del s4.soft call) s1.g.bo ({ c with head := s2.g.bo, last := s.g.bo } : SoftCall) }) ⟨(), _, by simp [jmp0, hc4], rfl⟩ fun _ s5 h5 => ?_
  subst h5
  refine Ret.bind (softName_ret _ _) fun n s6 h6 => ?_
  obtain ⟨rfl, rfl⟩ := h6
  have hse : sureEmpty (⟨ned, HoonSet.empty⟩ : Sure LS) = false := by simp [sureEmpty, hne]
  refine Ret.bind (P := fun e s' => e = (⟨s4.g.bo, [], ⟨ned, HoonSet.empty⟩⟩ : LazyEnt LS) ∧
      s' = ({ g := { s4.g with bo := s4.g.bo + 1 },
              soft := HoonMap.put (HoonMap.del s4.soft call) s1.g.bo ({ c with head := s2.g.bo, last := s.g.bo } : SoftCall),
              sofp := HoonMap.put s4.sofp s4.g.bo ⟨s1.g.bo, 1, 1⟩ } : GenSf TM))
    ⟨_, _, by simp [Comp.liftS, liftO, entNe, ofSure, hse], rfl, rfl⟩ fun e s7 h7 => ?_
  obtain ⟨rfl, rfl⟩ := h7
  have hsp : HoonMap.get (HoonMap.put s4.sofp s4.g.bo (⟨s1.g.bo, 1, 1⟩ : SoftPart)) s4.g.bo =
      some ⟨s1.g.bo, 1, 1⟩ := by rw [HoonMap.get_put, if_pos rfl]
  have blkO : Blk s4.g s1.g.bo := hbk4 _ (hb2.keep k3.keep)
  have blkH : Blk s4.g s2.g.bo := hbk4 _ hb3
  refine Ret.pure ⟨⟨kR.keep.trans (Keeps.same rfl rfl rfl (Nat.le_succ _)), kR.re⟩,
    fun l hl => ?fr, ?goal, ⟨rfl, blkH, ?plain, ?old⟩, by rw [hbo4'], fun l hl => ?sofp, fun l hl hl' => ?soft,
    ?gone, ⟨({ c with head := s2.g.bo, last := s.g.bo } : SoftCall), ?there, ?ent⟩⟩
  case gone =>
    show HoonMap.get (HoonMap.put (HoonMap.del s4.soft call) s1.g.bo _) call = none
    rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_del, if_pos rfl]
  case there =>
    show HoonMap.get (HoonMap.put (HoonMap.del s4.soft call) s1.g.bo _) (s.g.bo + 1) = _
    rw [HoonMap.get_put, if_pos hbo1.symm]
  case ent =>
    intro hd' hk
    have K : Keeps s.g ({ s4.g with bo := s4.g.bo + 1 } : Gen TM) :=
      kR.keep.trans (Keeps.same rfl rfl rfl (Nat.le_succ _))
    have hd : s.g.drop = false := by rw [← K.drop]; exact hd'
    have E := (hE hd hk).keep K
    obtain ⟨hbl, htl⟩ := hx4 hd
    exact ⟨E.plain, E.plt, E.ptag, E.nj, Or.inr ⟨(by show s.g.bo < s4.g.bo + 1; omega), htl,
      ⟨[], [], Termin.hop (jmp0 call)⟩, jmp0 call, hbl, rfl, (hpc hk).symm⟩⟩
  case fr =>
    have hl' : s4.g.bo + 1 ≤ l := hl
    refine ⟨?_, ?_, ?_⟩
    · show HoonMap.get (HoonMap.put s4.sofp s4.g.bo _) l = none
      rw [HoonMap.get_put, if_neg (by omega), ep4]; exact (hf l (by omega)).1
    · show HoonMap.get (HoonMap.put (HoonMap.del s4.soft call) s1.g.bo _) l = none
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_del, if_neg (by omega), es4]
      exact (hf l (by omega)).2.1
    · exact ⟨kR.keep.untag l (Or.inr (by omega)) (hf l (by omega)).2.2.1,
        (kR.keep.term hf.term).le (Nat.le_succ s4.g.bo)⟩
  case plain =>
    show HoonMap.get (HoonMap.put s4.sofp s4.g.bo _) s2.g.bo = none
    rw [HoonMap.get_put, if_neg (by omega), ep4]; exact (hf _ (by omega)).1
  case old => show s2.g.bo < s4.g.bo + 1; omega
  case sofp =>
    show HoonMap.get (HoonMap.put s4.sofp s4.g.bo _) l = HoonMap.get s.sofp l
    rw [HoonMap.get_put, if_neg (by omega), ep4]
  case soft =>
    show HoonMap.get (HoonMap.put (HoonMap.del s4.soft call) s1.g.bo _) l = HoonMap.get s.soft l
    rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_del, if_neg hl, es4]
  case goal =>
    have gate : GateOK ({ g := { s4.g with bo := s4.g.bo + 1 }, soft := HoonMap.put (HoonMap.del s4.soft call) s1.g.bo ({ c with head := s2.g.bo, last := s.g.bo } : SoftCall), sofp := HoonMap.put s4.sofp s4.g.bo ⟨s1.g.bo, 1, 1⟩ } : GenSf TM) s4.g.bo ⟨ned, HoonSet.empty⟩ := by
      refine ⟨fun h0 => HoonSet.mem_empty 0 h0, hreg.le kR.re, ⟨fun hn => ?_, fun sp hs => ?_⟩, fun sp hs => ?_⟩
      · rw [hsp] at hn; cases hn
      · rw [hsp] at hs; cases hs
        exact ⟨({ c with head := s2.g.bo, last := s.g.bo } : SoftCall), (by
          show HoonMap.get (HoonMap.put _ s1.g.bo _) s1.g.bo = _
          rw [HoonMap.get_put, if_pos rfl]), blkH, Or.inr Nat.one_ne_zero⟩
      · rw [hsp] at hs; cases hs
        exact ⟨softLook_empty _, hnl, blkO⟩
    refine ⟨fun h0 => HoonSet.mem_empty 0 h0,
      ⟨by simp [Sure.bunt, flattenNeed], fun x hx => by simp [Sure.bunt, flattenNeed] at hx⟩,
      ⟨fun e he => ?_, List.pairwise_singleton _ _⟩, fun e he => ?_, fun e he => ?_,
      ⟨by simp, by simpa [lazRegs, regsE, Sure.bunt, flattenNeed] using hreg.1, fun e he => ?_, trivial,
        fun e he => ?_⟩⟩
    · rw [List.mem_singleton.1 he]; exact gate
    · rw [List.mem_singleton.1 he]; exact Nat.lt_succ_self _
    · rw [List.mem_singleton.1 he]
      exact ⟨fun hn => (by rw [hsp] at hn; cases hn), fun p hp => (by
        rw [hsp] at hp; cases hp; exact htag)⟩
    · rw [List.mem_singleton.1 he]; exact hse
    · rw [List.mem_singleton.1 he]; exact hnp

/-! ## The need of the argument -/

theorem softNew_ret (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun)) (key : Option Noun) (s : GenSf TM) :
    Ret (softNew o kin b rin ned sur pro out aux key : CMS TM Unit) s (fun _ s' =>
      s' = { s with soft := HoonMap.put s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩ }) :=
  ⟨(), _, rfl, rfl⟩

/-- What the need of the argument of a call or of a trap is, with `+soft-new` and `+soft-bond` or without:
`KeepsF`, `Fresh`, `GoalOK`, (TH); every entry is new, every register is a register of the callee's need, and
no label is retired. -/
structure ArgPost (s s' : GenSf TM) (ned : Need) (r : NextL LS) : Prop where
  keeps : KeepsF s s'
  fresh : Fresh s'
  need : GoalOK s' r.laz
  th : ThOK s' r.th
  ents : ∀ e ∈ r.laz.ents, s.g.bo ≤ e.o
  regs : ∀ x ∈ lazRegs r.laz, x ∈ flattenNeed ned
  stay : ∀ l p, HoonMap.get s.sofp l = some p → HoonMap.get s'.sofp l = some p

/-- The need of the argument where the call is not soft. -/
theorem ArgPost.plain {s : GenSf TM} {ned : Need} {o : Nat} (hf : Fresh s) (hreg : NeedOK s.g.re ned)
    (hnp : NoPNN ned) (ht : ThOK s (jmp0 o)) : ArgPost s s ned ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 o⟩ :=
  ⟨KeepsF.refl s, hf, GoalOK.of_sure (fun h => HoonSet.mem_empty 0 h) hreg hnp, ht, fun e he => (by cases he),
    fun x hx => (by simpa [lazRegs, regsE, ofSure] using hx), fun _ _ h => h⟩

/-- **`+soft-bond` after `+soft-new`**: from the state `s0` with `Fresh` where the block `call` had no entry in
`soft.gen`, with the entry put there. -/
theorem softBond_arg {s0 s : GenSf TM} {call : Nat} {ned : Need} {c : SoftCall} (region : List Nat)
    (hf0 : Fresh s0) (h0c : HoonMap.get s0.soft call = none) (hcl : call < s0.g.bo) (hcb : Blk s0.g call)
    (es : s = { s0 with soft := HoonMap.put s0.soft call c })
    (hreg : NeedOK s0.g.re ned) (hne : ned ≠ Need.none) (hnp : NoPNN ned) (hnl : noLax ned = true)
    (hE : SoftBlkP s0.g c) (hpc : c.kin ≠ 1 → c.plain = call) :
    Ret (softBond ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 call⟩ region : CMS TM (NextL LS)) s
      (fun r s' => ArgPost s0 s' ned r) := by
  subst es
  have hf : Fresh ({ s0 with soft := HoonMap.put s0.soft call c } : GenSf TM) := fun l hl =>
    ⟨(hf0 l hl).1, by
      show HoonMap.get (HoonMap.put s0.soft call c) l = none
      have hl' : s0.g.bo ≤ l := hl
      rw [HoonMap.get_put, if_neg (by omega)]; exact (hf0 l hl).2.1, (hf0 l hl).2.2⟩
  have hbo0 : ({ s0 with soft := HoonMap.put s0.soft call c } : GenSf TM).g.bo = s0.g.bo := rfl
  have hc : HoonMap.get ({ s0 with soft := HoonMap.put s0.soft call c } : GenSf TM).soft call = some c := by
    show HoonMap.get (HoonMap.put s0.soft call c) call = some c
    rw [HoonMap.get_put, if_pos rfl]
  refine (softBond_keeps region hf hc hcl hcb hreg hne hnp hnl hE hpc).mono fun r s' h => ?_
  obtain ⟨kR, hf', hg, ht, el, hsofp, hsoft, hgone, c', hc', hE'⟩ := h
  refine ⟨⟨kR, fun l hl p hp => ?_, ⟨fun l c0 hc0 => ?_, fun l hl _ => (hf' l hl).2.1, fun l c1 hc1 => ?new⟩⟩, hf', hg, ht,
    fun e he => ?_, fun x hx => ?_, fun l p hp => ?_⟩
  case new =>
    by_cases hlo : l = s0.g.bo + 1
    · rw [hlo] at hc1
      have hc'' : HoonMap.get s'.soft (s0.g.bo + 1) = some c' := hc'
      rw [hc''] at hc1
      cases hc1
      exact Or.inr hE'
    · have hlc : l ≠ call := fun e => by rw [e, hgone] at hc1; cases hc1
      rw [hsoft l hlc hlo] at hc1
      have hc1' : HoonMap.get (HoonMap.put s0.soft call c) l = some c1 := hc1
      rw [HoonMap.get_put, if_neg hlc] at hc1'
      exact Or.inl ⟨l, c1, hc1', SameBlk.refl c1⟩
  · have hl' : l < s0.g.bo := hl
    have := hsofp l (by show l ≠ s0.g.bo + 3; omega)
    rw [this] at hp; exact hp
  · have hlc : l ≠ call := fun e => by rw [e, h0c] at hc0; cases hc0
    have hlo : l ≠ s0.g.bo + 1 := fun e => by rw [e, (hf0 _ (by omega)).2.1] at hc0; cases hc0
    refine ⟨c0, ?_, rfl⟩
    rw [hsoft l hlc hlo]
    show HoonMap.get (HoonMap.put s0.soft call c) l = some c0
    rw [HoonMap.get_put, if_neg hlc]; exact hc0
  · rw [el] at he
    rw [List.mem_singleton.1 he]; show s0.g.bo ≤ s0.g.bo + 3; omega
  · rw [el] at hx
    simpa [lazRegs, regsE, Sure.bunt, flattenNeed] using hx
  · have hlt : l < s0.g.bo := Nat.lt_of_not_le fun hle => by rw [(hf0 l hle).1] at hp; cases hp
    rw [hsofp l (by show l ≠ s0.g.bo + 3; omega)]; exact hp

/-- **The sub-run toward the need of the argument while the need `w` of a case waits, then `+copy`.** -/
theorem arg_copy {env : CallEnv} {R : RunFn} {p : Nomm} (hp : RunKeepsR env R p)
    (hhp : Hinted env.cod p) (sup : Option Nomm) (region : List Nat) {s s6 s7 : GenSf TM} {goal : CGoalL LS}
    {w nexArg : NextL LS} {ned : Need} (hf : Fresh s) (P6 : RunPost s goal w s6) (A : ArgPost s6 s7 ned nexArg)
    (hnew : ∀ x ∈ flattenNeed ned, s.g.re ≤ x) (hap : ∀ x ∈ lazRegs w.laz, x ∉ flattenNeed ned) :
    Ret (do
        let nexTrap ← R sup p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap w.laz : CMS TM (NextL LS)) s7 (fun r s' => RunPost s goal r s' ∧ EntN s r s') := by
  have b67 : s6.g.bo ≤ s7.g.bo := A.keeps.g.keep.bo
  have hW : GoalOK s7 w.laz := P6.need.keepF A.keeps fun e he p hp => A.stay _ p hp
  have hs : SoftApart s7 w.laz.ents nexArg.laz.ents := fun e he g hg eq => by
    exfalso; have := P6.need.old e he; have := A.ents g hg; omega
  have ha : ApartT w.laz nexArg.laz := ⟨fun e he x hx eq => (by
    exfalso; have := P6.need.old e he; have := A.ents x hx; omega), fun x hx hx' => hap x hx (A.regs x hx')⟩
  refine (run_copy hp hhp sup region nexArg.th A.fresh A.need hW A.th hs ha).mono fun r s8 C => ?_
  refine ⟨C.seq hf (P6.keeps.trans A.keeps) (fun l p hl => ?_) (fun e' he' hs' => ?_) (fun e' he' => ?_)
    (fun e he => ?_) (fun x hx => ?_), C.ent.mono (P6.keeps.trans A.keeps).g.keep.bo⟩
  · exact (P6.retire l p hl).imp (fun h => A.stay l p h) id
  · rcases List.mem_append.1 he' with h | h
    · exact Or.inl (Nat.le_trans P6.keeps.g.keep.bo (A.ents e' h))
    · obtain ⟨p, hp'⟩ := hs'
      exact P6.origin e' h ⟨p, A.keeps.sofp e'.o (P6.need.old e' h) p hp'⟩
  · rcases List.mem_append.1 he' with h | h
    · exact Or.inl (Nat.le_trans P6.keeps.g.keep.bo (A.ents e' h))
    · exact P6.originW e' h
  · rcases List.mem_append.1 he with h | h
    · exact A.need.old e h
    · exact Nat.lt_of_lt_of_le (P6.need.old e h) b67
  · rcases hx with h | h
    · exact Or.inl (hnew x (A.regs x h))
    · exact P6.regOrigin x h

/-! ## The case `%mean` -/

theorem GoalPre.keepL {s s' : GenSf TM} {goal : CGoalL LS} (h : GoalPre s goal) (k : KeepsL s s') :
    GoalPre s' goal := by
  cases goal with
  | next laz th => exact ⟨h.1.keepL k, h.2.keepF k.keepsM.keepsF⟩
  | pick z o => exact ⟨h.1.keepF k.keepsM.keepsF, h.2.keepF k.keepsM.keepsF⟩
  | done => exact trivial

theorem goalRegs_lt {s : GenSf TM} {goal : CGoalL LS} (h : GoalPre s goal) : ∀ x ∈ goalRegs goal, x < s.g.re := by
  cases goal with
  | next laz th => exact h.1.regsLt
  | pick z o => intro x hx; cases hx
  | done => intro x hx; cases hx

/-- The case `%mean` past the need of the trap's arm, with the two ops of the hint as functions of that need. -/
theorem mean_core {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q)
    (sup : Option Nomm) (region : List Nat) (b : Bell) (body : Noun) {bNed : NeedOrd} (hsh : ShapeOK bNed)
    (ep pp : Need → Pole) {goal : CGoalL LS} {s : GenSf TM} (hf : Fresh s) (h0 : GoalPre s goal) :
    Ret (do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let nex ← liftS (simpleNextL goal)
        let nex ← liftS (pastIfL snd nex q region)
        let epil ← liftS (emit ⟨[], [ep subNed], Termin.hop nex.th⟩)
        let nexFol1 ← R sup q (CGoalL.next nex.laz (jmp0 epil)) region
        let nexFol2 ← liftS (lazyBound nexFol1 region)
        let prol ← liftS (emit ⟨[], [pp subNed], Termin.hop nexFol2.th⟩)
        let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
        let nexArg ← (if snd p bNed then pure nexArg0 else do
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          softBond nexArg0 region : CMS TM (NextL LS))
        let nexTrap ← R sup p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap nexFol2.laz : CMS TM (NextL LS)) s (fun r s' => RunPost s goal r s' ∧ EntN s r s') := by
  refine Ret.bind (Ret.liftS (allocRegs_ret bNed s.g hsh)) fun subNed sA hA => ?_
  obtain ⟨⟨hor, hnd, hrg, hnp, hnl, hto⟩, hsoftA, hsofpA⟩ := hA
  have kA : KeepsL s sA := ⟨hor.keepsR, hsofpA, SoftHeads.of_eq hsoftA⟩
  have hfA : Fresh sA := hf.keepM kA.keepsM
  refine Ret.bind (simpleNextS_keeps hfA (h0.keepL kA)) fun nex s1 h1 => ?_
  obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
  refine Ret.bind (pastIfL_keeps hs q region (hfA.keepM k1.keepsM) hg1 ht1) fun nex' s2 L2 => ?_
  have hf2 : Fresh s2 := (hfA.keepM k1.keepsM).keepM L2.keeps.keepsM
  refine Ret.bind (emitS_ret _ s2 L2.th.hop) fun epil s3 h => ?_
  obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
  refine Ret.bind (hq hhq sup _ region s3 (hf2.keepM k3.keepsM)
    (GoalPre.next (L2.need.keepL k3) (ThOK.fresh hf2 k3 hb3 (by omega)))) fun nexFol s4 P4 => ?_
  refine Ret.bind (lazyBound_keeps region P4.fresh P4.need P4.th) fun nexFol2 s5 L5 => ?_
  have hf5 : Fresh s5 := P4.fresh.keepM L5.keeps.keepsM
  refine Ret.bind (emitS_retX _ s5 L5.th.hop) fun prol s6 h => ?_
  obtain ⟨rfl, kr6, hb6, hre6, hbo6, hsoft6, hsofp6, hx6⟩ := h
  have k6 : KeepsL s5 s6 := ⟨kr6, hsofp6, SoftHeads.of_eq hsoft6⟩
  have hf6 : Fresh s6 := hf5.keepM k6.keepsM
  have ht6 : ThOK s6 (jmp0 s5.g.bo) := ThOK.fresh hf5 k6 hb6 (by omega)
  have rA : s.g.re ≤ sA.g.re := kA.g.re
  have r1 : sA.g.re ≤ s1.g.re := k1.g.re
  have r2 : s1.g.re ≤ s2.g.re := L2.keeps.g.re
  have r4 : s3.g.re ≤ s4.g.re := P4.keeps.g.re
  have r5 : s4.g.re ≤ s5.g.re := L5.keeps.g.re
  have hrA : sA.g.re = s.g.re ∨ True := Or.inr trivial
  have hrg' : ∀ x ∈ flattenNeed subNed, s.g.re ≤ x ∧ x < sA.g.re := hrg
  have P6 : RunPost s goal ⟨nexFol2.laz, jmp0 s5.g.bo⟩ s6 :=
    RunPost.hint hf (kA.trans k1) L2 he1 (fun x hx => (hr1 x hx).imp (fun h => Nat.le_trans rA h) id) k3 P4 L5
      k6 ht6
  have hregs6 : NeedOK s6.g.re subNed := ⟨hnd, fun x hx => by have := (hrg' x hx).2; omega⟩
  have hapart : ∀ x ∈ lazRegs nexFol2.laz, x ∉ flattenNeed subNed := fun x hx hx' => by
    have hxr := hrg' x hx'
    rcases P4.regOrigin x (L5.regs x hx) with lo | hm
    · omega
    · rcases hr1 x (L2.regs x hm) with lo | hg
      · omega
      · have := goalRegs_lt h0 x hg; omega
  refine Ret.bind (P := fun nexArg s7 => ArgPost s6 s7 subNed nexArg) ?_ fun nexArg s7 A =>
    arg_copy (w := ⟨nexFol2.laz, jmp0 s5.g.bo⟩) hp hhp sup region hf P6 A (fun x hx => (hrg' x hx).1) hapart
  by_cases hsn : snd p bNed = true
  · rw [if_pos hsn]
    exact Ret.pure (ArgPost.plain hf6 hregs6 hnp ht6)
  · rw [if_neg hsn]
    have hne : subNed ≠ Need.none := fun e => hsn (by rw [← hto, e]; exact (hs p).1)
    refine Ret.bind (softNew_ret _ _ _ _ _ _ _ _ _ _ s6) fun _ s6a h6a => ?_
    exact softBond_arg region hf6 (by rw [hsoft6]; exact (hf5 _ (Nat.le_refl _)).2.1) (by omega) ht6.blk h6a hregs6 hne
      hnp hnl (fun hd _ => by
        have hd5 : s5.g.drop = false := by rw [← kr6.keep.drop]; exact hd
        exact SoftBlk.fresh hf5.term (hx6 hd5).1 (hx6 hd5).2 hbo6 (hf5 _ (Nat.le_refl _)).2.2.1 rfl rfl rfl rfl rfl)
      (fun _ => rfl)

/-- **`[%mean p b q]`**, the deferred trap, where the need of the arm is defined and is a shape with `ShapeOK`
(a static hypothesis: row `totNeedDef`) and under (SND). -/
theorem runKeepsE_mean {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun}
    (hb : meanKonst env b = Option.none → ∃ n, env.need b = some n ∧ ShapeOK n)
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeepsE env snd R (Nomm.mean p b q body k) := by
  intro hh sup goal region s hf h0
  obtain ⟨hhp, hhq⟩ := hh
  simp only [stepS]
  cases hk : meanKonst env b with
  | some x =>
    dsimp only
    exact (mean_core hs hp hq hhp hhq sup region b body (bNed := NeedOrd.none) trivial
      (fun _ => Pole.hce x body) (fun _ => Pole.hcp x body) hf h0).mono fun _ _ P => ⟨P.1, P.2.ent⟩
  | none =>
    obtain ⟨n, hn, hsh⟩ := hb hk
    dsimp only
    rw [hn]
    dsimp only
    exact (mean_core hs hp hq hhp hhq sup region b body hsh
      (fun sub => Pole.hme b (flattenNeed sub) body) (fun sub => Pole.hmp b (flattenNeed sub) body) hf h0).mono
        fun _ _ P => ⟨P.1, P.2.ent⟩

/-- **`[%mean p b q]`**. -/
theorem runKeeps_mean {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun}
    (hb : meanKonst env b = Option.none → ∃ n, env.need b = some n ∧ ShapeOK n)
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeeps env snd R (Nomm.mean p b q body k) :=
  (runKeepsE_mean hs hb hp hq).toR

/-! ## The case `%2` -/

/-- (SOF): the test `sof` of a direct call holds only where `+sound` fails (Hoon 4020: `?&  !(sound ..)  ..`).
A hypothesis on the parameter `CallEnv.sof`, proved of the instance `sofTest` (`sofOK_sofTest`). -/
def SofOK (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ m p q b nd, env.sof m p q b nd = true → snd m nd = false

theorem sofOK_sofTest {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod : Bell → Option Bool}
    {sure : Bell → NeedOrd} (h : env.sof = sofTest snd cod sure) : SofOK env snd := by
  intro m p q b nd hh
  rw [h] at hh
  simp only [sofTest, Bool.and_eq_true, Bool.not_eq_true'] at hh
  exact hh.1

/-- What the block of a direct call leaves: the state `s0` past the `+emit` of the block `cb`, and the state
with the entry of `+soft-new` where `sof` holds. -/
def CallBlk (sof : Bool) (sA : GenSf TM) (goal : CGoalL LS) (cb : Nat) (s6 : GenSf TM) : Prop :=
  ∃ s0, KeepsM sA s0 ∧ Fresh s0 ∧ cb < s0.g.bo ∧ ThOK s0 (jmp0 cb) ∧ Retire sA s0 (goalEnts goal) ∧
    HoonMap.get s0.soft cb = none ∧
    ((sof = false ∧ s6 = s0) ∨ (sof = true ∧ ∃ c : SoftCall, s6 = { s0 with soft := HoonMap.put s0.soft cb c } ∧
      SoftBlkP s0.g c ∧ (c.kin ≠ 1 → c.plain = cb)))

/-- `if sof then +soft-new`, after the block of the call. -/
theorem softIf_ret (sof : Bool) (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    (pro out : Nat) (key : Option Noun) (s0 : GenSf TM) :
    Ret (do
        if sof then softNew o kin b rin ned sur pro out Option.none key
        pure o : CMS TM Nat) s0 (fun cb s6 => cb = o ∧
      ((sof = false ∧ s6 = s0) ∨
        (sof = true ∧ s6 = { s0 with soft := (HoonMap.put s0.soft o
          (⟨kin, b, rin, ned, sur, o, o, o, pro, out, Option.none, key, []⟩ : SoftCall)) }))) := by
  cases sof with
  | false => exact ⟨o, s0, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | true => exact ⟨o, _, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- The terminator of a tail call has no jump and no label. -/
theorem FinB.jumpOp {g : Gen TM} {par : List Nat} {body : List Pole} (b : Bell) (rin : Option Noun)
    (pes : Option Nat) (subV : List Nat) : FinB g ⟨par, body, jumpOpR b rin pes subV⟩ := by
  cases rin <;> cases pes <;> exact FinB.leaf rfl rfl

/-- The block of a tail call. -/
theorem jumpBlock_ret (blob : Blob) (sof : Bool) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    {sA : GenSf TM} (hfA : Fresh sA) (hfb : FinB sA.g blob) :
    Ret (do
        let o ← liftS (emit blob)
        if sof then softNew o 1 b rin ned sur 0 0 Option.none Option.none
        pure o : CMS TM Nat) sA (CallBlk sof sA CGoalL.done) := by
  refine Ret.bind (emitS_retE _ sA hfb) fun o s0 h => ?_
  obtain ⟨rfl, kr, hb, hre, hbo, hsoft, hsofp⟩ := h
  have k : KeepsL sA s0 := ⟨kr, hsofp, SoftHeads.of_eq hsoft⟩
  refine (softIf_ret sof sA.g.bo 1 b rin ned sur 0 0 Option.none s0).mono fun cb s6 h6 => ?_
  obtain ⟨rfl, h6⟩ := h6
  exact ⟨s0, k.keepsM, hfA.keepM k.keepsM, by omega, ThOK.fresh hfA k hb (by omega), Retire.ofL k _,
    by rw [hsoft]; exact (hfA _ (Nat.le_refl _)).2.1,
    h6.imp id fun ⟨h1, h2⟩ => ⟨h1, (⟨1, b, rin, ned, sur, sA.g.bo, sA.g.bo, sA.g.bo, 0, 0, Option.none,
      Option.none, []⟩ : SoftCall), h2, fun _ hk => absurd rfl hk, fun hk => absurd rfl hk⟩⟩

/-- The block of a call that returns: `+simple-next`, `+kerf`, the block. -/
theorem kerfBlock_ret (mkB : Nat → Nat → Blob) (sof : Bool) (b : Bell) (rin : Option Noun) (ned : Need)
    (sur : NeedOrd) (key : Option Noun) {goal : CGoalL LS} {sA : GenSf TM} (hfA : Fresh sA)
    (h0 : GoalPre sA goal) (hmk : ∀ (g : Gen TM) (out pro : Nat), Blk g out → FinB g (mkB out pro))
    (hmk2 : ∀ out pro, (mkB out pro).par = [] ∧ (mkB out pro).fin = Termin.hop (jmp0 out)) :
    Ret (do
        let nex ← liftS (simpleNextL goal)
        let (out, pro) ← kerfS nex
        let o ← liftS (emit (mkB out pro))
        if sof then softNew o 0 b rin ned sur pro out Option.none key
        pure o : CMS TM Nat) sA (CallBlk sof sA goal) := by
  refine Ret.bind (simpleNextS_keeps hfA h0) fun nex s1 h1 => ?_
  obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
  have hf1 : Fresh s1 := hfA.keepM k1.keepsM
  refine Ret.bind (kerfS_keeps hf1 hg1 ht1) fun x s2 h2 => ?_
  obtain ⟨out, pro⟩ := x
  obtain ⟨km, hsame, hbo⟩ := h2
  dsimp only at hbo ⊢
  have hf2 : Fresh s2 := hf1.keepM km
  refine Ret.bind (emitS_retX _ s2 (hmk _ _ _ hbo)) fun o s0 h => ?_
  obtain ⟨rfl, kr, hb, hre, hbo, hsoft, hsofp, hx⟩ := h
  have k : KeepsL s2 s0 := ⟨kr, hsofp, SoftHeads.of_eq hsoft⟩
  refine (softIf_ret sof s2.g.bo 0 b rin ned sur pro out key s0).mono fun cb s6 h6 => ?_
  obtain ⟨rfl, h6⟩ := h6
  refine ⟨s0, k1.keepsM.trans (km.trans k.keepsM), hf2.keepM k.keepsM, by omega, ThOK.fresh hf2 k hb (by omega),
    fun l p' hp' => ?_, by rw [hsoft]; exact (hf2 _ (Nat.le_refl _)).2.1,
    h6.imp id fun ⟨h1, h2⟩ => ⟨h1, (⟨0, b, rin, ned, sur, s2.g.bo, s2.g.bo, s2.g.bo, pro, out, Option.none,
      key, []⟩ : SoftCall), h2, fun hd _ => (by
      have hd2 : s2.g.drop = false := by rw [← kr.keep.drop]; exact hd
      exact SoftBlk.fresh hf2.term (hx hd2).1 (hx hd2).2 hbo (hf2 _ (Nat.le_refl _)).2.2.1 (hmk2 out pro).1
        (hmk2 out pro).2 rfl rfl rfl), fun _ => rfl⟩⟩
  rcases (Retire.of_same hsame) l p' (by rw [k1.sofp]; exact hp') with h | ⟨e, he, eo⟩
  · exact Or.inl (by rw [hsofp]; exact h)
  · exact Or.inr ⟨e, he1 e he, eo⟩

/-- **The formula of the formula, `+past`, the argument toward its need, `+copy`**: the end of a direct call,
from the need of the argument. -/
theorem call_tail {env : CallEnv} {R : RunFn} {p q : Nomm} (hp : RunKeepsR env R p)
    (hq : RunKeepsR env R q) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q) (sup : Option Nomm)
    (region : List Nat) {s s6 s7 : GenSf TM} {goal : CGoalL LS} {nexArg : NextL LS} {ned : Need} (hf : Fresh s)
    (K : KeepsF s s6) (hret : Retire s s6 (goalEnts goal)) (A : ArgPost s6 s7 ned nexArg)
    (hnew : ∀ x ∈ flattenNeed ned, s.g.re ≤ x) :
    Ret (do
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else R sup q (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← R sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz : CMS TM (NextL LS)) s7 (fun r s' => RunPost s goal r s' ∧ EntN s r s') := by
  have b06 : s.g.bo ≤ s6.g.bo := K.g.keep.bo
  have hret7 : Retire s s7 (goalEnts goal) := fun l p' hl => (hret l p' hl).imp (fun h => A.stay l p' h) id
  by_cases hsafe : safeFolFol q = true
  · rw [if_pos hsafe]
    refine Ret.bind (P := fun r s' => r = (⟨ofSure Sure.bunt, nexArg.th⟩ : NextL LS) ∧ s7 = s')
      (Ret.pure ⟨rfl, rfl⟩) fun r s' h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (pastL_keeps (Hinted.some hhp) region A.fresh (GoalOK.bunt s7) A.th) fun nexFol s8 h8 => ?_
    obtain ⟨k8, hg8, hpast⟩ := h8
    have L8 : PastLike s7 s8 ⟨ofSure Sure.bunt, nexArg.th⟩ nexFol := PastLike.of_past A.fresh A.th k8 hg8 hpast
    have hWe : ∀ e ∈ nexFol.laz.ents, e.o = s7.g.bo := fun e he =>
      (L8.ents e he).elim (fun h => h.1) fun h => (by cases h)
    have hWr : ∀ x ∈ lazRegs nexFol.laz, False := fun x hx => by
      have := L8.regs x hx
      rw [lazRegs_bunt] at this; cases this
    refine (run_copy hp hhp sup region nexFol.th (A.fresh.keepM k8.keepsM) (A.need.keepL k8) hg8 L8.th
      (fun e he g hg eq => by rw [hWe e he, k8.sofp]; exact (A.fresh _ (Nat.le_refl _)).1)
      ⟨fun e he x hx eq => (by
        exfalso; have := hWe e he; have := A.need.old x hx; omega), fun x hx _ => hWr x hx⟩).mono
      fun r s9 C => ?_
    refine ⟨C.seq hf ((K.trans A.keeps).trans k8.keepsM.keepsF) (hret7.thenL k8) (fun e' he' _ => ?_)
      (fun e' he' => ?_) (fun e he => ?_) (fun x hx => ?_),
      C.ent.mono ((K.trans A.keeps).trans k8.keepsM.keepsF).g.keep.bo⟩
    · rcases List.mem_append.1 he' with h | h
      · exact Or.inl (Nat.le_trans b06 (A.ents e' h))
      · exact Or.inl (by have := hWe e' h; have := A.keeps.g.keep.bo; omega)
    · rcases List.mem_append.1 he' with h | h
      · exact Or.inl (Nat.le_trans b06 (A.ents e' h))
      · exact Or.inl (by have := hWe e' h; have := A.keeps.g.keep.bo; omega)
    · rcases List.mem_append.1 he with h | h
      · exact Nat.lt_of_lt_of_le (A.need.old e h) k8.g.keep.bo
      · exact hg8.old e h
    · rcases hx with h | h
      · exact Or.inl (hnew x (A.regs x h))
      · exact (hWr x h).elim
  · rw [if_neg hsafe]
    refine (cons_core hp hq hhp hhq sup region nexArg.th A.fresh A.need (GoalOK.bunt s7) A.th
      (fun e he g hg => by cases hg)
      ⟨fun e he x hx => (by cases hx), fun x hx hx' => (by rw [lazRegs_bunt] at hx'; cases hx')⟩).mono
      fun r s9 C => ?_
    refine ⟨C.seq hf (K.trans A.keeps) hret7 (fun e' he' _ => ?_) (fun e' he' => ?_) (fun e he => ?_)
      (fun x hx => ?_), C.ent.mono (K.trans A.keeps).g.keep.bo⟩
    · rcases List.mem_append.1 he' with h | h
      · exact Or.inl (Nat.le_trans b06 (A.ents e' h))
      · cases h
    · rcases List.mem_append.1 he' with h | h
      · exact Or.inl (Nat.le_trans b06 (A.ents e' h))
      · cases h
    · rcases List.mem_append.1 he with h | h
      · exact A.need.old e h
      · cases h
    · rcases hx with h | h
      · exact Or.inl (hnew x (A.regs x h))
      · rw [lazRegs_bunt] at h; cases h

/-- **A direct call past its block**: `+soft-bond` where the block is in `soft.gen`, then `call_tail`. -/
theorem call_rest {env : CallEnv} {R : RunFn} {p q : Nomm} (hp : RunKeepsR env R p)
    (hq : RunKeepsR env R q) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q) (sup : Option Nomm)
    (region : List Nat) {s sA s6 : GenSf TM} {goal : CGoalL LS} {cb : Nat} {sof : Bool} {ned : Need}
    (hf : Fresh s) (kA : KeepsL s sA) (hcb : CallBlk sof sA goal cb s6) (hsof : sof = true → ned ≠ Need.none)
    (hnd : (flattenNeed ned).Nodup) (hrg : ∀ x ∈ flattenNeed ned, s.g.re ≤ x ∧ x < sA.g.re) (hnp : NoPNN ned)
    (hnl : noLax ned = true) :
    Ret (do
        let nexArg ← withSoft fun sf => if sf cb then softBond ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 cb⟩ region
          else pure ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 cb⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else R sup q (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← R sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz : CMS TM (NextL LS)) s6 (fun r s' => RunPost s goal r s' ∧ EntN s r s') := by
  obtain ⟨s0, km, hf0, hcl, ht0, hret0, hnone, hcase⟩ := hcb
  have hreg0 : NeedOK s0.g.re ned := ⟨hnd, fun x hx => Nat.lt_of_lt_of_le (hrg x hx).2 km.g.re⟩
  have K : KeepsF s s0 := kA.keepsM.keepsF.trans km.keepsF
  have hret : Retire s s0 (goalEnts goal) := fun l p' hl => hret0 l p' (by rw [kA.sofp]; exact hl)
  refine Ret.bind (P := fun nexArg s7 => ArgPost s0 s7 ned nexArg) ?_ fun nexArg s7 A =>
    call_tail hp hq hhp hhq sup region hf K hret A (fun x hx => (hrg x hx).1)
  show Ret (if s6.isSoft cb then softBond ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 cb⟩ region
    else pure ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 cb⟩) s6 _
  rcases hcase with ⟨_, rfl⟩ | ⟨hs1, c, es, hE, hpc⟩
  · have : s6.isSoft cb = false := by simp [GenSf.isSoft, hnone]
    rw [this]
    exact Ret.pure (ArgPost.plain hf0 hreg0 hnp ht0)
  · have : s6.isSoft cb = true := by
      rw [es]; show (HoonMap.get (HoonMap.put s0.soft cb c) cb).isSome = true
      rw [HoonMap.get_put, if_pos rfl]; rfl
    rw [this]
    exact softBond_arg region hf0 hnone hcl ht0.blk es hreg0 (hsof hs1) hnp hnl hE hpc

/-- **`[%2 p q]` with no bell**, the indirect call: no hypothesis on the tables. -/
theorem runKeepsE_n2i {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeepsE env snd R (Nomm.n2 p q Option.none) := by
  intro hh sup goal region s hf h0
  obtain ⟨-, hhp, hhq⟩ := hh
  simp only [stepS, callLS]
  refine Ret.bind (simpleNextS_keeps hf h0) fun nex s1 h1 => ?_
  obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
  have hf1 : Fresh s1 := hf.keepM k1.keepsM
  refine Ret.bind (kerfS_keeps hf1 hg1 ht1) fun x s2 h2 => ?_
  obtain ⟨out, pro⟩ := x
  obtain ⟨km, hsame, hbo⟩ := h2
  dsimp only at hbo ⊢
  have hf2 : Fresh s2 := hf1.keepM km
  refine Ret.bind (reS_ret s2) fun rSub s3 h => ?_
  obtain ⟨rfl, k3, hre3, hbo3⟩ := h
  refine Ret.bind (reS_ret s3) fun rFol s4 h => ?_
  obtain ⟨rfl, k4, hre4, hbo4⟩ := h
  refine Ret.bind (emitS_ret _ s4 (FinB.hop0 (hbo.keep (k3.trans k4).g.keep))) fun o s5 h => ?_
  obtain ⟨rfl, k5, hb5, hre5, hbo5⟩ := h
  have k35 : KeepsL s2 s5 := (k3.trans k4).trans k5
  have hf5 : Fresh s5 := hf2.keepM k35.keepsM
  have hH : GoalOK s5 (ofSure (lazyReg s2.g.re)) := GoalOK.reg (by omega)
  have hT : GoalOK s5 (ofSure (lazyReg s3.g.re)) := GoalOK.reg (by omega)
  have hsa : SoftApart s5 (ofSure (lazyReg s2.g.re) : Lazy LS).ents (ofSure (lazyReg s3.g.re) : Lazy LS).ents :=
    fun e he => by cases he
  have hap : ApartT (ofSure (lazyReg s2.g.re) : Lazy LS) (ofSure (lazyReg s3.g.re)) :=
    ⟨fun e he => (by cases he), fun x hx hx' => (by
      rw [lazRegs_reg] at hx hx'
      have a : x = s2.g.re := by simpa using hx
      have b : x = s3.g.re := by simpa using hx'
      omega)⟩
  refine (cons_core hp hq hhp hhq sup region (jmp0 s4.g.bo) hf5 hH hT
    (ThOK.fresh (hf2.keepM (k3.trans k4).keepsM) k5 hb5 (by omega)) hsa hap).mono fun r s6 C => ?_
  have hre01 : s.g.re ≤ s1.g.re := k1.g.re
  have hre12 : s1.g.re ≤ s2.g.re := km.g.re
  refine ⟨C.toRun (k1.keepsM.keepsF.trans (km.keepsF.trans k35.keepsM.keepsF)) (fun l p' hp' => ?_) rfl rfl
    fun x hx => ?_, (C.ent.mono (k1.keepsM.keepsF.trans (km.keepsF.trans k35.keepsM.keepsF)).g.keep.bo).ent⟩
  · rcases (Retire.of_same hsame) l p' (by rw [k1.sofp]; exact hp') with h | ⟨e, he, eo⟩
    · exact Or.inl (by rw [k35.sofp]; exact h)
    · exact Or.inr ⟨e, he1 e he, eo⟩
  · rcases hx with hx | hx
    · rw [lazRegs_reg] at hx
      have a : x = s2.g.re := by simpa using hx
      omega
    · rw [lazRegs_reg] at hx
      have a : x = s3.g.re := by simpa using hx
      omega

/-- **`[%2 p q]` with no bell**. -/
theorem runKeeps_n2i {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeeps env snd R (Nomm.n2 p q Option.none) :=
  (runKeepsE_n2i (snd := snd) hp hq).toR

/-- **`[%2 p q]`**, where the need of a direct callee is defined and is a shape with `ShapeOK` (a static
hypothesis: row `totNeedDef`), under (SND) and (SOF). -/
theorem runKeepsE_n2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) (hso : SofOK env snd)
    {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hb : ∀ b key, info = some (b, key) → ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n)
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeepsE env snd R (Nomm.n2 p q info) := by
  cases info with
  | none => exact runKeepsE_n2i hp hq
  | some bk =>
    obtain ⟨b, key⟩ := bk
    intro hh sup goal region s hf h0
    obtain ⟨-, hhp, hhq⟩ := hh
    simp only [stepS, callLS]
    obtain ⟨bNed, hbn, hsh⟩ := hb b key rfl
    -- the call that is dropped
    by_cases hdrop : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
    · obtain ⟨laz, th, rfl, hd⟩ := hdrop
      simp only [hd, if_true]
      have A : ArgPost s s Need.none ⟨ofSure Sure.bunt, th⟩ :=
        ⟨KeepsF.refl s, hf, GoalOK.bunt s, h0.2, fun e he => (by cases he),
          fun x hx => (by rw [lazRegs_bunt] at hx; cases hx), fun _ _ h => h⟩
      exact (call_tail hp hq hhp hhq sup region hf (KeepsF.refl s) (Retire.ofL (KeepsL.refl s) _) A
        (fun x hx => by cases hx)).mono fun _ _ P => ⟨P.1, P.2.ent⟩
    · split
      · rename_i th heq
        exfalso
        cases goal with
        | next laz th' =>
          have hnd' : ¬ (env.pure b && noneEquivalentL laz) = true := fun h => hdrop ⟨laz, th', rfl, h⟩
          simp [hnd'] at heq
        | pick z o => simp at heq
        | done => simp at heq
      · have hsofne : ∀ {m : Nomm} {subNed : Need}, needToOrd subNed = bNed →
            env.sof m p q b bNed = true → subNed ≠ Need.none := fun {m subNed} hto h e => by
          have h1 := hso m p q b bNed h
          rw [← hto, e] at h1
          have h2 := (hs m).1
          rw [show needToOrd Need.none = NeedOrd.none from rfl] at h1
          rw [h1] at h2; cases h2
        cases key with
        | none =>
          have hbn' : env.need b = some bNed := hbn
          rw [hbn']
          dsimp only
          refine Ret.bind (Ret.liftS (allocRegs_ret bNed s.g hsh)) fun subNed sA hA => ?_
          obtain ⟨⟨hor, hnd', hrg, hnp, hnl, hto⟩, hsoftA, hsofpA⟩ := hA
          have kA : KeepsL s sA := ⟨hor.keepsR, hsofpA, SoftHeads.of_eq hsoftA⟩
          have hfA : Fresh sA := hf.keepM kA.keepsM
          refine Ret.bind (P := CallBlk (env.sof (made p sup) p q b bNed) sA goal) ?_ fun cb s6 hcb =>
            (call_rest hp hq hhp hhq sup region hf kA hcb (hsofne hto) hnd' hrg hnp hnl).mono
              fun _ _ P => ⟨P.1, P.2.ent⟩
          cases goal with
          | done => exact jumpBlock_ret _ _ b (env.ring b) subNed (env.sure b) hfA (FinB.jumpOp _ _ _ _)
          | next laz th =>
            exact kerfBlock_ret (fun out pro => ⟨[], [callOpR b (env.ring b) Option.none Option.none
              (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩) _ b (env.ring b) subNed (env.sure b) Option.none
              hfA (h0.keepL kA) (fun _ _ _ h => FinB.hop0 h) (fun _ _ => ⟨rfl, rfl⟩)
          | pick z o =>
            exact kerfBlock_ret (fun out pro => ⟨[], [callOpR b (env.ring b) Option.none Option.none
              (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩) _ b (env.ring b) subNed (env.sure b) Option.none
              hfA (h0.keepL kA) (fun _ _ _ h => FinB.hop0 h) (fun _ _ => ⟨rfl, rfl⟩)
        | some k =>
          dsimp only
          rw [hbn]
          dsimp only
          refine Ret.bind (Ret.liftS (allocRegs_ret bNed s.g hsh)) fun subNed sA hA => ?_
          obtain ⟨⟨hor, hnd', hrg, hnp, hnl, hto⟩, hsoftA, hsofpA⟩ := hA
          have kA : KeepsL s sA := ⟨hor.keepsR, hsofpA, SoftHeads.of_eq hsoftA⟩
          have hfA : Fresh sA := hf.keepM kA.keepsM
          refine Ret.bind (P := CallBlk (env.sof (made p sup) p q b bNed) sA goal) ?_ fun cb s6 hcb =>
            (call_rest hp hq hhp hhq sup region hf kA hcb (hsofne hto) hnd' hrg hnp hnl).mono
              fun _ _ P => ⟨P.1, P.2.ent⟩
          unfold keyBlockS
          exact kerfBlock_ret (fun out pro => ⟨[], [callOp b (some k) Option.none (flattenNeed subNed) pro],
            Termin.hop (jmp0 out)⟩) _ b (env.ring b) subNed (env.sure b) (some k) hfA (h0.keepL kA)
            (fun _ _ _ h => FinB.hop0 h) (fun _ _ => ⟨rfl, rfl⟩)

/-- **`[%2 p q]`**. -/
theorem runKeeps_n2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) (hso : SofOK env snd)
    {p q : Nomm} {info : Option (Bell × Option Noun)}
    (hb : ∀ b key, info = some (b, key) → ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n)
    (hp : RunKeepsR env R p) (hq : RunKeepsR env R q) : StepKeeps env snd R (Nomm.n2 p q info) :=
  (runKeepsE_n2 hs hso hb hp hq).toR

end Formalization.SkaModel.Total
