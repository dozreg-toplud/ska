import lemmas.Total.RetHint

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
theorem emitS_retE (b : Blob) (s : GenSf TM) :
    Ret (Comp.liftS (emit b) : CMS TM Nat) s (fun o s' => o = s.g.bo ∧ KeepsR s.g s'.g ∧ Blk s'.g s.g.bo ∧
      s'.g.re = s.g.re ∧ s'.g.bo = s.g.bo + 1 ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp) := by
  refine (Ret.liftS (emit_retT b s.g)).mono fun o s' h => ?_
  obtain ⟨⟨k, ho, hb, hre, hbo⟩, hsoft, hsofp⟩ := h
  exact ⟨ho, k, ho ▸ hb, hre, hbo, hsoft, hsofp⟩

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
    (hf : Fresh s) (hc : HoonMap.get s.soft call = some c) (hcl : call < s.g.bo) (hreg : NeedOK s.g.re ned)
    (hne : ned ≠ Need.none) (hnp : NoPNN ned) (hnl : noLax ned = true) :
    Ret (softBond ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 call⟩ region : CMS TM (NextL LS)) s (fun r s' =>
      KeepsR s.g s'.g ∧ Fresh s' ∧ GoalOK s' r.laz ∧ ThOK s' r.th ∧
      r.laz = ⟨Sure.bunt, [⟨s.g.bo + 3, [], ⟨ned, HoonSet.empty⟩⟩]⟩ ∧
      (∀ l, l ≠ s.g.bo + 3 → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (∀ l, l ≠ call → l ≠ s.g.bo + 1 → HoonMap.get s'.soft l = HoonMap.get s.soft l)) := by
  unfold softBond
  dsimp only
  refine Ret.bind (emitS_retE _ s) fun l s1 h => ?_
  obtain ⟨rfl, k1, hb1, hre1, hbo1, hsoft1, hsofp1⟩ := h
  refine Ret.bind (emitS_retE _ s1) fun o s2 h => ?_
  obtain ⟨rfl, k2, hb2, hre2, hbo2, hsoft2, hsofp2⟩ := h
  refine Ret.bind (emitS_retE _ s2) fun h s3 hh => ?_
  obtain ⟨rfl, k3, hb3, hre3, hbo3, hsoft3, hsofp3⟩ := hh
  refine Ret.bind (Ret.liftS (setTag_retT s1.g.bo region s3.g)) fun _ s4 hh => ?_
  obtain ⟨⟨k4, htag, hbo4⟩, hsoft4, hsofp4⟩ := hh
  have hc4 : HoonMap.get s4.soft call = some c := by rw [hsoft4, hsoft3, hsoft2, hsoft1]; exact hc
  have es4 : s4.soft = s.soft := by rw [hsoft4, hsoft3, hsoft2, hsoft1]
  have ep4 : s4.sofp = s.sofp := by rw [hsofp4, hsofp3, hsofp2, hsofp1]
  have hbo4' : s4.g.bo = s.g.bo + 3 := by omega
  have kR : KeepsR s.g s4.g := ((k1.trans k2).trans k3).trans k4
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
  have blkO : Blk s4.g s1.g.bo := ((hb2.keep k3.keep).keep k4.keep)
  have blkH : Blk s4.g s2.g.bo := hb3.keep k4.keep
  refine Ret.pure ⟨⟨⟨kR.keep.drop, kR.keep.blk, kR.keep.tag, Nat.le_succ_of_le kR.keep.bo⟩, kR.re⟩,
    fun l hl => ?fr, ?goal, ⟨rfl, blkH, ?plain, ?old⟩, by rw [hbo4'], fun l hl => ?sofp, fun l hl hl' => ?soft⟩
  case fr =>
    have hl' : s4.g.bo + 1 ≤ l := hl
    refine ⟨?_, ?_⟩
    · show HoonMap.get (HoonMap.put s4.sofp s4.g.bo _) l = none
      rw [HoonMap.get_put, if_neg (by omega), ep4]; exact (hf l (by omega)).1
    · show HoonMap.get (HoonMap.put (HoonMap.del s4.soft call) s1.g.bo _) l = none
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_del, if_neg (by omega), es4]
      exact (hf l (by omega)).2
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
      ∃ c : SoftCall, s' = { s with soft := HoonMap.put s.soft o c }) := ⟨(), _, rfl, _, rfl⟩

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
    (hf0 : Fresh s0) (h0c : HoonMap.get s0.soft call = none) (hcl : call < s0.g.bo)
    (es : s = { s0 with soft := HoonMap.put s0.soft call c })
    (hreg : NeedOK s0.g.re ned) (hne : ned ≠ Need.none) (hnp : NoPNN ned) (hnl : noLax ned = true) :
    Ret (softBond ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 call⟩ region : CMS TM (NextL LS)) s
      (fun r s' => ArgPost s0 s' ned r) := by
  subst es
  have hf : Fresh ({ s0 with soft := HoonMap.put s0.soft call c } : GenSf TM) := fun l hl =>
    ⟨(hf0 l hl).1, by
      show HoonMap.get (HoonMap.put s0.soft call c) l = none
      have hl' : s0.g.bo ≤ l := hl
      rw [HoonMap.get_put, if_neg (by omega)]; exact (hf0 l hl).2⟩
  have hc : HoonMap.get ({ s0 with soft := HoonMap.put s0.soft call c } : GenSf TM).soft call = some c := by
    show HoonMap.get (HoonMap.put s0.soft call c) call = some c
    rw [HoonMap.get_put, if_pos rfl]
  refine (softBond_keeps region hf hc hcl hreg hne hnp hnl).mono fun r s' h => ?_
  obtain ⟨kR, hf', hg, ht, el, hsofp, hsoft⟩ := h
  refine ⟨⟨kR, fun l hl p hp => ?_, ⟨fun l c0 hc0 => ?_, fun l hl _ => (hf' l hl).2⟩⟩, hf', hg, ht,
    fun e he => ?_, fun x hx => ?_, fun l p hp => ?_⟩
  · have hl' : l < s0.g.bo := hl
    have := hsofp l (by show l ≠ s0.g.bo + 3; omega)
    rw [this] at hp; exact hp
  · have hlc : l ≠ call := fun e => by rw [e, h0c] at hc0; cases hc0
    have hlo : l ≠ s0.g.bo + 1 := fun e => by rw [e, (hf0 _ (by omega)).2] at hc0; cases hc0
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
theorem arg_copy {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p : Nomm} (hp : RunKeeps env snd p)
    (hhp : Hinted env.cod p) (sup : Option Nomm) (region : List Nat) {s s6 s7 : GenSf TM} {goal : CGoalL LS}
    {w nexArg : NextL LS} {ned : Need} (hf : Fresh s) (P6 : RunPost s goal w s6) (A : ArgPost s6 s7 ned nexArg)
    (hnew : ∀ x ∈ flattenNeed ned, s.g.re ≤ x) (hap : ∀ x ∈ lazRegs w.laz, x ∉ flattenNeed ned) :
    Ret (do
        let nexTrap ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap w.laz : CMS TM (NextL LS)) s7 (RunPost s goal) := by
  have b67 : s6.g.bo ≤ s7.g.bo := A.keeps.g.keep.bo
  have hW : GoalOK s7 w.laz := P6.need.keepF A.keeps fun e he p hp => A.stay _ p hp
  have hs : SoftApart s7 w.laz.ents nexArg.laz.ents := fun e he g hg eq => by
    exfalso; have := P6.need.old e he; have := A.ents g hg; omega
  have ha : ApartT w.laz nexArg.laz := ⟨fun e he x hx eq => (by
    exfalso; have := P6.need.old e he; have := A.ents x hx; omega), fun x hx hx' => hap x hx (A.regs x hx')⟩
  refine (run_copy hp hhp sup region nexArg.th A.fresh A.need hW A.th hs ha).mono fun r s8 C => ?_
  refine C.seq hf (P6.keeps.trans A.keeps) (fun l p hl => ?_) (fun e' he' hs' => ?_) (fun e' he' => ?_)
    (fun e he => ?_) (fun x hx => ?_)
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
theorem mean_core {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) {p q : Nomm}
    (hp : RunKeeps env snd p) (hq : RunKeeps env snd q) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q)
    (sup : Option Nomm) (region : List Nat) (b : Bell) (body : Noun) {bNed : NeedOrd} (hsh : ShapeOK bNed)
    (ep pp : Need → Pole) {goal : CGoalL LS} {s : GenSf TM} (hf : Fresh s) (h0 : GoalPre s goal) :
    Ret (do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let nex ← liftS (simpleNextL goal)
        let nex ← liftS (pastIfL snd nex q region)
        let epil ← liftS (emit ⟨[], [ep subNed], Termin.hop nex.th⟩)
        let nexFol1 ← runLCS2 env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
        let nexFol2 ← liftS (lazyBound nexFol1 region)
        let prol ← liftS (emit ⟨[], [pp subNed], Termin.hop nexFol2.th⟩)
        let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
        let nexArg ← (if snd p bNed then pure nexArg0 else do
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          softBond nexArg0 region : CMS TM (NextL LS))
        let nexTrap ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap nexFol2.laz : CMS TM (NextL LS)) s (RunPost s goal) := by
  refine Ret.bind (Ret.liftS (allocRegs_ret bNed s.g hsh)) fun subNed sA hA => ?_
  obtain ⟨⟨hor, hnd, hrg, hnp, hnl, hto⟩, hsoftA, hsofpA⟩ := hA
  have kA : KeepsL s sA := ⟨hor.keepsR, hsofpA, SoftHeads.of_eq hsoftA⟩
  have hfA : Fresh sA := hf.keepM kA.keepsM
  refine Ret.bind (simpleNextS_keeps hfA (h0.keepL kA)) fun nex s1 h1 => ?_
  obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
  refine Ret.bind (pastIfL_keeps hs q region (hfA.keepM k1.keepsM) hg1 ht1) fun nex' s2 L2 => ?_
  have hf2 : Fresh s2 := (hfA.keepM k1.keepsM).keepM L2.keeps.keepsM
  refine Ret.bind (emitS_ret _ s2) fun epil s3 h => ?_
  obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
  refine Ret.bind (hq hhq sup _ region s3 (hf2.keepM k3.keepsM)
    (GoalPre.next (L2.need.keepL k3) (ThOK.fresh hf2 k3 hb3 (by omega)))) fun nexFol s4 P4 => ?_
  refine Ret.bind (lazyBound_keeps region P4.fresh P4.need P4.th) fun nexFol2 s5 L5 => ?_
  have hf5 : Fresh s5 := P4.fresh.keepM L5.keeps.keepsM
  refine Ret.bind (emitS_retE _ s5) fun prol s6 h => ?_
  obtain ⟨rfl, kr6, hb6, hre6, hbo6, hsoft6, hsofp6⟩ := h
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
    obtain ⟨c, es⟩ := h6a
    exact softBond_arg region hf6 (by rw [hsoft6]; exact (hf5 _ (Nat.le_refl _)).2) (by omega) es hregs6 hne
      hnp hnl

/-- **`[%mean p b q]`**, the deferred trap, where the need of the arm is defined and is a shape with `ShapeOK`
(a static hypothesis: row `totNeedDef`) and under (SND). -/
theorem runKeeps_mean {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) {p q : Nomm} {b : Bell}
    {body : Noun} {k : Option Noun}
    (hb : meanKonst env b k = Option.none → ∃ n, env.need b = some n ∧ ShapeOK n)
    (hp : RunKeeps env snd p) (hq : RunKeeps env snd q) : RunKeeps env snd (Nomm.mean p b q body k) := by
  intro hh sup goal region s hf h0
  obtain ⟨hhp, hhq⟩ := hh
  simp only [runLCS2]
  cases hk : meanKonst env b k with
  | some x =>
    dsimp only
    exact mean_core hs hp hq hhp hhq sup region b body (bNed := NeedOrd.none) trivial
      (fun _ => Pole.hce x body) (fun _ => Pole.hcp x body) hf h0
  | none =>
    obtain ⟨n, hn, hsh⟩ := hb hk
    dsimp only
    rw [hn]
    dsimp only
    exact mean_core hs hp hq hhp hhq sup region b body hsh
      (fun sub => Pole.hme b (flattenNeed sub) body) (fun sub => Pole.hmp b (flattenNeed sub) body) hf h0

end Formalization.SkaModel.Total
