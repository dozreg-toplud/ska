import proofs.Total.RetHint

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The case `%6` toward `%done` and `%pick` at mono `|`

The two branches run toward the goal, `r` first; the need of `r` waits while `q` is compiled (the goal has no
entry, so the two needs share no label and no register: every entry and register of each is new in its own
sub-run).  Then two blocks with tags, and the need of the fork: `+side` of both, which is the sure
part of a branch as the entry of its block and the entries of the branch with the side in front of each way.
The clauses of a need do not read a way, so `GoalOK` of `+side` is `GoalOK` of the need bound at a new block
(`GoalOK.bound`, the need that `+lazy-bound` makes) under a map that keeps label and need (`GoalOK.remap`);
the two sides together are `GoalOK.merge`.  Then the test toward `%pick` while that need waits, and `+copy`.

`runKeeps_n6_of`: the case `%6` from the statement `SixNext` of its goal `%next` (`sixNextLCS`: `+lerf`,
`+fork-sure`, `+sect`), which `sixNext_of` proves (`RetFork.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {mine : Rets} {lay : Nomm → Lay → Option Lay}

/-! ## Entries under a map, bound at a block, put together -/

theorem regsE_append (a b : List (LazyEnt LS)) : regsE (a ++ b) = regsE a ++ regsE b := by simp [regsE]

theorem lazRegs_bunt_ents (es : List (LazyEnt LS)) : lazRegs (⟨Sure.bunt, es⟩ : Lazy LS) = regsE es := by
  simp [lazRegs, Sure.bunt, flattenNeed]

theorem regsE_remap (f : LazyEnt LS → LazyEnt LS) (hf : ∀ e, (f e).o = e.o ∧ (f e).sure = e.sure) :
    ∀ ents : List (LazyEnt LS), regsE (ents.map f) = regsE ents := by
  intro ents
  induction ents with
  | nil => rfl
  | cons e rest ih =>
    simp only [regsE, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [(hf e).2, ih]

/-- The clauses of a need do not read the ways of its entries. -/
theorem GoalOK.remap {s : GenSf TM} {S : Sure LS} {ents : List (LazyEnt LS)} (f : LazyEnt LS → LazyEnt LS)
    (hf : ∀ e, (f e).o = e.o ∧ (f e).sure = e.sure) (h : GoalOK s ⟨S, ents⟩) : GoalOK s ⟨S, ents.map f⟩ := by
  have ho : (ents.map f).map (fun e => e.o) = ents.map (fun e => e.o) := by
    rw [List.map_map]; exact List.map_congr_left fun e _ => (hf e).1
  refine ⟨h.look, h.regs, ⟨fun e' he' => ?_, ?_⟩, fun e' he' => ?_, fun e' he' => ?_,
    ⟨?_, ?_, fun e' he' => ?_, h.tidy.norm.1, fun e' he' => ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [(hf e).1, (hf e).2]; exact h.ents.1 e he
  · refine List.pairwise_map.2 (h.ents.2.imp fun {a b} hab eq => ?_)
    rw [(hf a).1]; exact hab (by rw [← (hf a).1, ← (hf b).1]; exact eq)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [(hf e).1]; exact h.old e he
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have := h.tag e he
    unfold EntTag at this ⊢
    rw [(hf e).1]; exact this
  · show ((ents.map f).map fun e => e.o).Nodup
    rw [ho]; exact h.tidy.keys
  · show (flattenNeed S.ned ++ regsE (ents.map f)).Nodup
    rw [regsE_remap f hf]; exact h.tidy.regs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [(hf e).2]; exact h.tidy.ne e he
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [(hf e).2]; exact h.tidy.norm.2 e he

/-- **A need bound at a new block**: its sure part, where it asks something, is the entry of the block. -/
theorem GoalOK.bound {s : GenSf TM} {laz : Lazy LS} {o : Nat} (h : GoalOK s laz)
    (hn : HoonMap.get s.sofp o = none) (hb : Blk s.g o) (ht : PlainOK s.g o) (hlt : o < s.g.bo)
    (hnew : ∀ e ∈ laz.ents, e.o < o) : GoalOK s ⟨Sure.bunt, entIf o [] laz.sure ++ laz.ents⟩ := by
  cases he : sureEmpty laz.sure with
  | true =>
    have hnn : laz.sure.ned = Need.none := by
      simp only [sureEmpty, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1
    have e : entIf o [] laz.sure ++ laz.ents = laz.ents := by simp [entIf, he]
    rw [e]; exact h.dropSure hnn
  | false =>
    have e : entIf o [] laz.sure ++ laz.ents = ⟨o, [], laz.sure⟩ :: laz.ents := by simp [entIf, he]
    rw [e]
    refine ⟨fun h0 => HoonSet.mem_empty 0 h0,
      ⟨by simp [Sure.bunt, flattenNeed], fun x hx => by simp [Sure.bunt, flattenNeed] at hx⟩,
      ⟨fun e he' => ?_, ?_⟩, fun e he' => ?_, fun e he' => ?_, h.tidy.past he hnew⟩
    · rcases List.mem_cons.1 he' with he' | he'
      · rw [he']
        exact ⟨h.look, h.regs, ⟨fun _ => hb, fun sp hsp => by rw [hn] at hsp; cases hsp⟩,
          fun sp hsp => by rw [hn] at hsp; cases hsp⟩
      · exact h.ents.1 e he'
    · exact List.pairwise_cons.2 ⟨fun e2 _ _ => hn, h.ents.2⟩
    · rcases List.mem_cons.1 he' with he' | he'
      · rw [he']; exact hlt
      · exact h.old e he'
    · rcases List.mem_cons.1 he' with he' | he'
      · rw [he']
        exact ⟨fun _ => ht, fun p hp => by rw [hn] at hp; cases hp⟩
      · exact h.tag e he'

/-- The side put in front of the way of an entry. -/
def sideWay (f : Nat) (y : Bool) (e : LazyEnt LS) : LazyEnt LS := { e with way := (f, y) :: e.way }

theorem side_eq (f : Nat) (y : Bool) (o : Nat) (laz : Lazy LS) :
    side f y o laz = (entIf o [] laz.sure ++ laz.ents).map (sideWay f y) := by
  cases h : sureEmpty laz.sure <;> simp [Lazy.side, entIf, sideWay, h]

/-- **`+side` of a need bound at a new block has the clauses.** -/
theorem GoalOK.side {s : GenSf TM} {laz : Lazy LS} {o : Nat} (f : Nat) (y : Bool) (h : GoalOK s laz)
    (hn : HoonMap.get s.sofp o = none) (hb : Blk s.g o) (ht : PlainOK s.g o) (hlt : o < s.g.bo)
    (hnew : ∀ e ∈ laz.ents, e.o < o) : GoalOK s ⟨Sure.bunt, Lazy.side f y o laz⟩ := by
  rw [side_eq]; exact (h.bound hn hb ht hlt hnew).remap (sideWay f y) (fun _ => ⟨rfl, rfl⟩)

theorem side_o {f : Nat} {y : Bool} {o : Nat} {laz : Lazy LS} :
    ∀ e ∈ Lazy.side f y o laz, e.o = o ∨ ∃ e0 ∈ laz.ents, e0.o = e.o := by
  intro e he
  rw [side_eq] at he
  obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he
  rcases List.mem_append.1 he1 with h | h
  · left
    unfold entIf at h; split at h
    · cases h
    · rw [List.mem_singleton.1 h]; rfl
  · exact Or.inr ⟨e1, h, rfl⟩

theorem side_regs {f : Nat} {y : Bool} {o : Nat} {laz : Lazy LS} :
    ∀ x ∈ regsE (Lazy.side f y o laz), x ∈ lazRegs laz := by
  intro x hx
  rw [side_eq, regsE_remap (sideWay f y) (fun _ => ⟨rfl, rfl⟩), regsE_append] at hx
  rcases List.mem_append.1 hx with h | h
  · unfold entIf at h; split at h
    · simp [regsE] at h
    · exact List.mem_append_left _ (by simpa [regsE] using h)
  · exact List.mem_append_right _ h

/-- **Two needs with no sure part, no label and no register in common, as one.** -/
theorem GoalOK.merge {s : GenSf TM} {A B : List (LazyEnt LS)} (hA : GoalOK s ⟨Sure.bunt, A⟩)
    (hB : GoalOK s ⟨Sure.bunt, B⟩) (hl : ∀ a ∈ A, ∀ b ∈ B, a.o ≠ b.o) (hr : ∀ x ∈ regsE A, x ∉ regsE B) :
    GoalOK s ⟨Sure.bunt, A ++ B⟩ := by
  refine ⟨hA.look, hA.regs, ⟨fun e he => ?_, ?_⟩, fun e he => ?_, fun e he => ?_,
    ⟨?_, ?_, fun e he => ?_, trivial, fun e he => ?_⟩⟩
  · exact (List.mem_append.1 he).elim (hA.ents.1 e) (hB.ents.1 e)
  · exact List.pairwise_append.2 ⟨hA.ents.2, hB.ents.2, fun a ha b hb eq => absurd eq (hl a ha b hb)⟩
  · exact (List.mem_append.1 he).elim (hA.old e) (hB.old e)
  · exact (List.mem_append.1 he).elim (hA.tag e) (hB.tag e)
  · show ((A ++ B).map fun e => e.o).Nodup
    rw [List.map_append]
    refine List.nodup_append.2 ⟨hA.tidy.keys, hB.tidy.keys, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact hl a ha b hb
  · show (lazRegs ⟨Sure.bunt, A ++ B⟩).Nodup
    rw [lazRegs_bunt_ents, regsE_append]
    have nA := hA.tidy.regs
    have nB := hB.tidy.regs
    rw [lazRegs_bunt_ents] at nA nB
    exact List.nodup_append.2 ⟨nA, nB, fun x hx y hy e => by rw [e] at hx; exact hr y hx hy⟩
  · exact (List.mem_append.1 he).elim (hA.tidy.ne e) (hB.tidy.ne e)
  · exact (List.mem_append.1 he).elim (hA.tidy.norm.2 e) (hB.tidy.norm.2 e)

/-! ## The case -/

/-- **`[%6 p q r]` toward a goal with no need** (`%done`, `%pick`). -/
theorem six_np {env : CallEnv} {R : RunFn} {p q r : Nomm} (hp : RunKeepsR env mine R p)
    (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) (hhp : Hinted env.cod p) (hhq : Hinted env.cod q)
    (hhr : Hinted env.cod r) (region : List Nat) {goal : CGoalL LS}
    (hge : goalEnts goal = []) (hgr : goalRegs goal = []) {s : GenSf TM} (hf : Fresh s) (h0 : GoalPre s goal)
    (h01 : ∀ s', KeepsF s s' → GoalPre s' goal) (hdq : goal = CGoalL.done → DoneFit mine q)
    (hdr : goal = CGoalL.done → DoneFit mine r) :
    Ret (do
        let nex1 ← R r goal region
        let nex0 ← R q goal region
        let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
        let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
        liftS (setTag yes region)
        liftS (setTag nuh region)
        if nex0.th.args ≠ [] then fun _ => Option.none else
        if nex1.th.args ≠ [] then fun _ => Option.none else
        let lazy : Lazy LS := ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩
        let nexCond ← R p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
        copyLS nexCond lazy : CMS TM (NextL LS)) s (fun r s' => RunPost s goal r s' ∧ EntN s r s') := by
  have noG : ∀ e, e ∈ goalEnts goal → False := fun e he => by rw [hge] at he; cases he
  have noR : ∀ x, x ∈ goalRegs goal → False := fun x hx => by rw [hgr] at hx; cases hx
  refine Ret.bind (hr hhr goal region s hf h0 hdr) fun nex1 s1 P1 => ?_
  refine Ret.bind (hq hhq goal region s1 P1.fresh (h01 s1 P1.keeps) hdq) fun nex0 s2 P2 => ?_
  have hN1 : GoalOK s2 nex1.laz := P1.need.across P2.keeps P2.retire (fun e he g hg => (noG g hg).elim)
  refine Ret.bind (emitS_ret _ s2 P2.th.hop).eqn fun yes s3 h => ?_
  obtain ⟨⟨rfl, k3, hb3, hre3, hbo3⟩, q3⟩ := h
  refine Ret.bind (emitS_ret _ s3 ((P1.th.keepF P2.keeps).keepF k3.keepsM.keepsF).hop).eqn fun nuh s4 h => ?_
  obtain ⟨⟨rfl, k4, hb4, hre4, hbo4⟩, q4⟩ := h
  have hbo3' : s3.g.bo = s2.g.bo + 1 := hbo3
  have hbo4' : s4.g.bo = s3.g.bo + 1 := hbo4
  refine Ret.bind (Ret.liftS (setTag_retT (k3.trans k4).g s2.g.bo region (Nat.le_refl _) (by omega))).eqn
    fun _ s5 h => ?_
  obtain ⟨⟨⟨kr5, htag5, hbo5, -, hbk5, -⟩, hsoft5, hsofp5⟩, q5⟩ := h
  refine Ret.bind (Ret.liftS (setTag_retT kr5 s3.g.bo region (by omega) (by omega))).eqn fun _ s6 h => ?_
  obtain ⟨⟨⟨kr6, htag6, hbo6, -, hbk6, htg6⟩, hsoft6, hsofp6⟩, q6⟩ := h
  have PL : PlainOK s6.g s2.g.bo ∧ PlainOK s6.g (s2.g.bo + 1) := by
    obtain ⟨g3, e3, rfl⟩ := liftS_law q3
    obtain ⟨g4, e4, rfl⟩ := liftS_law q4
    obtain ⟨g5, e5, rfl⟩ := liftS_law q5
    obtain ⟨g6, e6, rfl⟩ := liftS_law q6
    exact plainOK_lazy2 e3 e4 e5 e6 rfl rfl rfl rfl
  rw [ite_eq_right (fun h => h P2.th.args), ite_eq_right (fun h => h (P1.th.keepF P2.keeps).args)]
  have k26 : KeepsL s2 s6 := ⟨kr6, by rw [hsofp6, hsofp5, k4.sofp, k3.sofp],
    SoftHeads.of_eq (by
      obtain ⟨g3, -, e3⟩ := liftS_law q3
      obtain ⟨g4, -, e4⟩ := liftS_law q4
      rw [hsoft6, hsoft5, e4, e3])⟩
  have hf2 : Fresh s2 := P2.fresh
  have hf6 : Fresh s6 := hf2.keepM k26.keepsM
  have hbo5' : s5.g.bo = s4.g.bo := hbo5
  have hbo6' : s6.g.bo = s5.g.bo := hbo6
  have b01 : s.g.bo ≤ s1.g.bo := P1.keeps.g.keep.bo
  have b12 : s1.g.bo ≤ s2.g.bo := P2.keeps.g.keep.bo
  have r01 : s.g.re ≤ s1.g.re := P1.keeps.g.re
  have blkY : Blk s6.g s2.g.bo := hbk6 _ (hbk5 _ (hb3.keep k4.g.keep))
  have blkN : Blk s6.g s3.g.bo := hbk6 _ (hbk5 _ hb4)
  have tagY : PlainOK s6.g s2.g.bo := PL.1
  have tagN : PlainOK s6.g s3.g.bo := by rw [hbo3']; exact PL.2
  have npY : HoonMap.get s6.sofp s2.g.bo = none := by rw [k26.sofp]; exact (hf2 _ (Nat.le_refl _)).1
  have npN : HoonMap.get s6.sofp s3.g.bo = none := by rw [k26.sofp]; exact (hf2 _ (by omega)).1
  have g0 : GoalOK s6 ⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz⟩ :=
    (P2.need.keepL k26).side _ _ npY blkY tagY (by omega) (fun e he => P2.need.old e he)
  have g1 : GoalOK s6 ⟨Sure.bunt, Lazy.side s2.g.bo false s3.g.bo nex1.laz⟩ :=
    (hN1.keepL k26).side _ _ npN blkN tagN (by omega) (fun e he => by have := hN1.old e he; omega)
  have o0 : ∀ e ∈ nex0.laz.ents, s1.g.bo ≤ e.o := fun e he =>
    (P2.originW e he).elim id fun ⟨e0, h0', _⟩ => (noG e0 h0').elim
  have o1 : ∀ e ∈ nex1.laz.ents, s.g.bo ≤ e.o ∧ e.o < s1.g.bo := fun e he =>
    ⟨(P1.originW e he).elim id fun ⟨e0, h0', _⟩ => (noG e0 h0').elim, P1.need.old e he⟩
  have r0 : ∀ x ∈ lazRegs nex0.laz, s1.g.re ≤ x := fun x hx =>
    (P2.regOrigin x hx).elim id fun h => (noR x h).elim
  have r1 : ∀ x ∈ lazRegs nex1.laz, s.g.re ≤ x ∧ x < s1.g.re := fun x hx =>
    ⟨(P1.regOrigin x hx).elim id fun h => (noR x h).elim, P1.need.regsLt x hx⟩
  have hW : GoalOK s6 ⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false s3.g.bo nex1.laz⟩ :=
    g0.merge g1 (fun a ha b hb eq => by
      rcases side_o a ha with ea | ⟨a0, ha0, ea⟩ <;> rcases side_o b hb with eb | ⟨b0, hb0, eb⟩
      · omega
      · have := (o1 b0 hb0).2; omega
      · have := P2.need.old a0 ha0; omega
      · have := o0 a0 ha0; have := (o1 b0 hb0).2; omega)
      (fun x hx hx' => by have := r0 x (side_regs x hx); have := (r1 x (side_regs x hx')).2; omega)
  have hWo : ∀ e ∈ Lazy.side s2.g.bo true s2.g.bo nex0.laz ++ Lazy.side s2.g.bo false s3.g.bo nex1.laz,
      s.g.bo ≤ e.o := fun e he => by
    rcases List.mem_append.1 he with h | h
    · rcases side_o e h with eo | ⟨e0, he0, eo⟩
      · omega
      · have := o0 e0 he0; omega
    · rcases side_o e h with eo | ⟨e0, he0, eo⟩
      · omega
      · have := (o1 e0 he0).1; omega
  have hWr : ∀ x ∈ lazRegs (⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false s3.g.bo nex1.laz⟩ : Lazy LS), s.g.re ≤ x := fun x hx => by
    rw [lazRegs_bunt_ents, regsE_append] at hx
    rcases List.mem_append.1 hx with h | h
    · have := r0 x (side_regs x h); omega
    · exact (r1 x (side_regs x h)).1
  refine Ret.bind (hp hhp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 s3.g.bo)) region s6 hf6
    (GoalPre.pick ⟨rfl, blkY, npY, by show s2.g.bo < s6.g.bo; omega⟩
      ⟨rfl, blkN, npN, by show s3.g.bo < s6.g.bo; omega⟩) (fun e => nomatch e)) fun nexCond s7 P7 => ?_
  have hW7 := hW.across P7.keeps P7.retire (fun e he g hg => by cases hg)
  have hs7 := SoftApart.post (es := (⟨Sure.bunt, Lazy.side s2.g.bo true s2.g.bo nex0.laz ++
      Lazy.side s2.g.bo false s3.g.bo nex1.laz⟩ : Lazy LS).ents) (fun e he g hg => by cases hg) hW.old
    P7.keeps P7.origin
  have ha7 := ApartT.post (g := ofSure Sure.bunt)
    ⟨fun e he x hx => (by cases hx), fun x hx hx' => (by rw [lazRegs_bunt] at hx'; cases hx')⟩ hW P7.originW
    (fun x hx => (P7.regOrigin x hx).imp id fun h => by cases h)
  refine (copyLS_keepsH P7.fresh P7.need hW7 hs7.symm ha7.symm P7.th).mono fun rr s8 P8 => ?_
  obtain ⟨⟨k8, hg8, horg8, hreg8, ht8⟩, hd8⟩ := P8
  have r26 : s2.g.re ≤ s6.g.re := k26.g.re
  have r12 : s1.g.re ≤ s2.g.re := P2.keeps.g.re
  have r67 : s6.g.re ≤ s7.g.re := P7.keeps.g.re
  have b67 : s6.g.bo ≤ s7.g.bo := P7.keeps.g.keep.bo
  have entsLo : ∀ e' ∈ rr.laz.ents, s.g.bo ≤ e'.o := fun e' he' => by
    obtain ⟨e, he, eo, _⟩ := horg8 e' he'
    rw [← eo]
    rcases he with he | he
    · rcases P7.originW e he with lo | ⟨e0, h0', _⟩
      · omega
      · cases h0'
    · exact hWo e he
  refine ⟨⟨P1.keeps.trans (P2.keeps.trans (k26.keepsM.keepsF.trans (P7.keeps.trans k8.keepsM.keepsF))),
    P7.fresh.keepM k8.keepsM, hg8, fun l p' hl => ?_, fun e' he' _ => Or.inl (entsLo e' he'),
    fun e' he' => Or.inl (entsLo e' he'), fun x hx => ?_, ht8⟩,
    ⟨by rw [hd8.1]; exact (P1.keeps.trans (P2.keeps.trans (k26.keepsM.keepsF.trans P7.keeps))).g.keep.bo, hd8.2⟩⟩
  · left
    have h1 := (P1.retire l p' hl).resolve_right fun ⟨e, he, _⟩ => noG e he
    have h2 := (P2.retire l p' h1).resolve_right fun ⟨e, he, _⟩ => noG e he
    have h6 : HoonMap.get s6.sofp l = some p' := by rw [k26.sofp]; exact h2
    have h7 := (P7.retire l p' h6).resolve_right fun ⟨e, he, _⟩ => by cases he
    rw [k8.sofp]; exact h7
  · left
    rcases hreg8 x hx with lo | h | h
    · omega
    · rcases P7.regOrigin x h with lo | h'
      · omega
      · cases h'
    · exact hWr x h

/-- The goal `%next` of the case `%6` (proved by `sixNext_of`, `RetFork.lean`; `sixNextLCS`: `+lerf` or `+kerf`, then
`+fork-sure`, the
two branches in a region of their own, `+sect`, the test, `+copy`). -/
def SixNext (env : CallEnv) (lay : Nomm → Lay → Option Lay) (R : RunFn) (p q r : Nomm) : Prop :=
  Hinted env.cod p → Hinted env.cod q → Hinted env.cod r → ∀ (laz : Lazy LS) (th : Jmp)
    (region : List Nat) (s : GenSf TM), Fresh s → GoalPre s (CGoalL.next laz th) →
    Ret (sixNextLCS (R p) (R q) (R r) q r laz th region lay) s
      (fun x s' => RunPost s (CGoalL.next laz th) x s' ∧ EntN s x s')

/-- **`[%6 p q r]`**, from the statement of its goal `%next`. -/
theorem runKeepsE_n6_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q r : Nomm}
    (hnext : RunKeepsR env mine R p → RunKeepsR env mine R q → RunKeepsR env mine R r → SixNext env lay R p q r)
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) :
    StepKeepsE env snd mine lay R (Nomm.n6 p q r) := by
  intro hh goal region s hf h0 hd
  obtain ⟨-, hhp, hhq, hhr⟩ := hh
  simp only [stepS]
  cases goal with
  | next laz th =>
    exact (hnext hp hq hr hhp hhq hhr laz th region s hf h0).mono fun _ _ P => ⟨P.1, P.2.ent⟩
  | done =>
    exact (six_np hp hq hr hhp hhq hhr region rfl rfl hf h0 (fun _ _ => trivial) (fun e => (hd e).1)
      (fun e => (hd e).2)).mono
      fun _ _ P => ⟨P.1, P.2.ent⟩
  | pick z o =>
    exact (six_np hp hq hr hhp hhq hhr region rfl rfl hf h0
      (fun s' k => ⟨h0.1.keepF k, h0.2.keepF k⟩) (fun e => nomatch e) (fun e => nomatch e)).mono
      fun _ _ P => ⟨P.1, P.2.ent⟩

/-- **`[%6 p q r]`**, from the statement of its goal `%next`. -/
theorem runKeeps_n6_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q r : Nomm}
    (hnext : RunKeepsR env mine R p → RunKeepsR env mine R q → RunKeepsR env mine R r → SixNext env lay R p q r)
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) (hr : RunKeepsR env mine R r) :
    StepKeeps env snd mine lay R (Nomm.n6 p q r) :=
  (runKeepsE_n6_of (snd := snd) hnext hp hq hr).toR

end Formalization.SkaModel.Total
