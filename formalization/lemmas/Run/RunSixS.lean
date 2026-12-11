import lemmas.Run.RunCopyS

/-! # The shape of the code of `[%6 p q r]`, produced (track RN1, 2026-12-11)

`RunSixFork.lean` proves (RUN) of the case on the path of `+fork` from `Struct` of the calls of q and r, taken as
hypotheses.  Here the same facts are PRODUCED: the law `StatLaw` says that a call of `$` leaves `Struct` and
`StatOK`, and the case `[%6 p q r]` has it when p, q and r have it.

1. `GoalTgt`, `GoalW`, `StatPre`, `StatLaw`: the law.
2. Small steps: a hop block in front of a segment (`StructP.hop`), a goal without a need (`Struct.flat`,
   `StructP.to_flat`).
3. `StructP.last`: the last step of the case (`sixLast`: `+copy`, or a hop block, `+kern` at it, `+copy`).
4. `six_tail_stat`: the rest of the case after its two branches (the blocks `yes` and `nuh`, the test, the last
   step), for the two paths that have it (goals without a need, and the goal `%next` without lazy needs).
5. `stat_six_main`, `stat_six_flat`, `stat_six_flat_H`: the law for the case toward goals without a need.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The law -/

/-- The targets of a goal. -/
def GoalTgt : CGoalL LS → Nat → Prop
  | CGoalL.next _ th, t => t = th.there
  | CGoalL.pick z o, t => t = z.there ∨ t = o.there
  | CGoalL.done, _ => False

/-- What a call of `$` may assume of its goal: `GoalN` for a goal with a need, `GoalOK` for the others. -/
def GoalW (s : GenSf TM) : CGoalL LS → Prop
  | CGoalL.next laz th => GoalN s laz th
  | goal => GoalOK s goal

/-- What a call of `$` in the region `region` may assume of the static part of the state: `StatOK`, the ids of
the region are below `id-gen`, and no block defines a register of the goal's need. -/
structure StatPre (s : GenSf TM) (goal : CGoalL LS) (region : List Nat) : Prop where
  st : StatOK s.g
  rid : ∀ i ∈ region, i < s.g.id
  undef : ∀ d, RegOf (goalNeeds goal) d → Undef s.g d

/-- **The static law of a run**: a call that leaves no soft call open, from a well formed state toward a well
formed goal, leaves the shape `Struct` (for the needs and the targets of the goal) and keeps `StatOK`. -/
def StatLaw (run : CGoalL LS → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → softFree sb = true → StOK sa → GoalW sa goal → StatPre sa goal region →
    Struct sa.g sb.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK sb.g

/-- The targets of a goal are blocks. -/
theorem goalTgt_lt {s : GenSf TM} {goal : CGoalL LS} (hok : StOK s) (hG : GoalW s goal) {t : Nat}
    (ht : GoalTgt goal t) : t < s.g.bo := by
  cases goal with
  | next laz th =>
    obtain ⟨b, hb, _⟩ := GoalN.th_blk hG
    have ht' : t = th.there := ht
    rw [ht']; exact unpM_lt hok (by rw [hb]; rfl)
  | pick z o => exact GoalOK.pickT_lt hok (show GoalOK s (CGoalL.pick z o) from hG) ht
  | done => exact ht.elim

/-! ## 2. Small steps -/

theorem blobRegs_hop {th : Jmp} (ha : th.args = []) : blobRegs (⟨[], [], Termin.hop th⟩ : Blob) = [] := by
  simp [blobRegs, Opt.finRegs, Opt.jmpRegs, ha]

theorem defs_hop {th : Jmp} (ha : th.args = []) :
    Opt.blockDefs (⟨[], [], Termin.hop th⟩ : Blob) ++ (Opt.getJmps (Termin.hop th)).flatMap Opt.jmpRegs = [] := by
  simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, ha]

theorem StOK_hop {s : GenSf TM} (hok : StOK s) {th : Jmp} (ha : th.args = []) (ht : th.there < s.g.bo) :
    StOK (hopS s th) :=
  StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs]) (by simp [Opt.finRegs, Opt.jmpRegs, ha])

/-- A head of a segment is a block. -/
theorem StructP.hd_lt {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O)
    (htgt : ∀ t, tgt t → t < ga.bo) {h : Nat} (hh : Hd h) : h < gb.bo := by
  obtain ⟨M, G⟩ := S.spine
  rcases G.hd h hh with h' | h'
  · exact (G.new h h').2
  · have := htgt h h'
    have := S.loc.bo_le
    omega

/-- **A hop block in front of a segment** with no request that matters: the block is a new head. -/
theorem StructP.hop {sa sb : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd1 Hd : Nat → Prop}
    {O : Nat → Prop} (hokb : StOK sb) (hstb : StatOK sb.g)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region Hd1 (fun _ _ => False) O) (th : Jmp) (ha : th.args = [])
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hfin : Hd1 th.there) (hHd : ∀ h, Hd h → h = sb.g.bo ∨ Hd1 h) :
    StructP sa.g (hopS sb th).g Ent Reg Sur tgt region Hd (fun _ _ => False) O :=
  StructP.head hokb hstb S1 ⟨[], [], Termin.hop th⟩ htgt
    (fun t ht => by
      have : t = th.there := by simpa [finTargets] using ht
      rw [this]; exact hfin)
    hHd (fun r hr => by rw [blobRegs_hop ha] at hr; cases hr) (fun r hr => by rw [blobRegs_hop ha] at hr; cases hr)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)

/-- The shape that a call toward a goal without a need leaves, with no entry block and no old register. -/
theorem Struct.flat {ga gb : Gen TM} {tgt : Nat → Prop} {region : List Nat} {nex : NextL LS}
    (S : Struct ga gb [] tgt region nex) :
    StructP ga gb (fun _ => False) (fun _ => False) (fun _ => False) tgt region (· = nex.th.there) (ReqAt nex)
      (OutDf ga gb region) :=
  (StructP.congr S (fun _ => ⟨fun ⟨_, hl, _⟩ => (List.not_mem_nil hl).elim, False.elim⟩) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ ⟨_, hl, _⟩ => (List.not_mem_nil hl).elim)
    (fun _ ⟨_, hl, _⟩ => (List.not_mem_nil hl).elim)).congrR (fun _ hd => Or.inl hd) (fun _ _ _ => Iff.rfl)

/-- A shape without entry blocks and with nothing to account for is the shape of a call toward a goal without a
need: every proxy it made has a tag that ends in the region. -/
theorem StructP.to_flat {ga gb : Gen TM} {tgt : Nat → Prop} {region : List Nat} {nex : NextL LS}
    (S : StructP ga gb (EntOf []) (RegOf []) (SurOf []) tgt region (· = nex.th.there) (ReqAt nex)
      (fun _ => False)) : Struct ga gb [] tgt region nex :=
  S.congrR (fun d hd => by
    rcases hd with ⟨k, tag, h1, h2, h3⟩ | ⟨l, hl, _⟩
    · rcases S.ctag k (d, tag) h1 h2 with h | ⟨x, ⟨l, hl, _⟩, _⟩
      · exact h3 h
      · exact (List.not_mem_nil hl).elim
    · exact (List.not_mem_nil hl).elim) (fun _ _ _ => Iff.rfl)

/-! ## 3. The last step of the case -/

/-- `d` is the `def` of a proxy made from `ga` to `gb`. -/
def NewDf (ga gb : Gen TM) (d : Nat) : Prop :=
  ∃ k tag, HoonMap.get gb.cond k = some (d, tag) ∧ HoonMap.get ga.cond k = none

set_option maxHeartbeats 1600000 in
/-- **The last step of the case `%6` after a segment** whose head is the `then` of the `next` of the test, with
the need of the test and the need of the branches pending there.  The head after is the `then` of the `next`
handed back, with its need pending; the registers to account for are those of before and the `def`s of the
proxies that the step makes (the register of `+kern`, in the branch of `+lazy-shut`).

`hth`: the old head is a new block; `hregs`: the registers of the two needs are allowed for the step; `hent`,
`htag`: the entries of the need of the branches are in new blocks or in blocks the step may change, and the tag
of such a block ends in the region or is the tag of a block the step may change. -/
theorem StructP.last {sa sb sc : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {O : Nat → Prop}
    {first : NextL LS} {second : Lazy LS} {nex : NextL LS} (hoka : StOK sa) (hokb : StOK sb)
    (hstb : StatOK sb.g) (hsf : softFree sb = true)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region (· = first.th.there)
      (fun x d => ReqAt first x d ∨
        ∃ q ∈ about (A 0) first.th.there second, q.o = x ∧ d ∈ flattenNeed q.sur.ned) O)
    (h : liftS (sixLast first second) sb = some (nex, sc)) (C : CopyPre sb first second)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hth : sa.g.bo ≤ first.th.there)
    (hregs : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → sa.g.re ≤ x ∨ Reg x)
    (hent : ∀ q ∈ entries (A 0) second, sa.g.bo ≤ q.o ∨ Ent q.o)
    (htag : ∀ q ∈ entries (A 0) second, ∀ t, HoonMap.get sb.g.tags q.o = some t →
      region <:+ t ∨ ∃ x, Ent x ∧ HoonMap.get sa.g.tags x = some t)
    (hO : ∀ d, O d → d < sb.g.re) :
    StructP sa.g sc.g Ent Reg Sur tgt region (· = nex.th.there) (ReqAt nex)
      (fun d => O d ∨ NewDf sb.g sc.g d) ∧ StatOK sc.g := by
  have hnt : ¬ tgt first.th.there := fun ht => by have := htgt _ ht; omega
  have hle := S1.loc.bo_le
  have hre := S1.loc.re_le
  rcases last_steps h hsf hokb C with h | ⟨r, gb1, hk, KF, C2, h⟩
  · -- `+copy`
    obtain ⟨gc, hc, rfl⟩ := liftS_some h
    obtain ⟨n, K, _, _, _, _, _, _, _, hco, _, _⟩ := copy_shape hc hokb C
    refine ⟨(StructP.copy hokb hstb S1 hc C htgt hregs (fun _ _ => hnt)).congrR ?_ (fun _ _ _ => Iff.rfl),
      StatOK.copy hokb hstb hc C⟩
    rintro d (hd | ⟨k, tag, h1, h2⟩)
    · exact hd
    · have h1' : HoonMap.get gc.cond k = some (d, tag) := h1
      rw [hco, h2] at h1'; cases h1'
  · -- the hop block, `+kern` at it, `+copy`
    obtain ⟨gc, hc, rfl⟩ := liftS_some h
    obtain ⟨bt, hbt, _⟩ := C.goal.th_blk
    have ht : first.th.there < sb.g.bo := unpM_lt hokb (by rw [hbt]; rfl)
    have hok1 : StOK (hopS sb first.th) := StOK_hop hokb C.goal.th_args ht
    have hst1 : StatOK (hopS sb first.th).g :=
      hstb.emit _ (fun r hr => by rw [defs_hop C.goal.th_args] at hr; cases hr)
    have hbR : ∀ r, r ∉ blobRegs (⟨[], [], Termin.hop first.th⟩ : Blob) := fun r hr => by
      rw [blobRegs_hop C.goal.th_args] at hr; cases hr
    -- the hop block: the requests at the old head are now at the block
    have H1 := StructP.head (Hd := (· = sb.g.bo))
      (R := fun x d => (∃ q ∈ about (A 0) sb.g.bo second, q.o = x ∧ d ∈ flattenNeed q.sur.ned) ∨
        ReqAt ⟨first.laz, jmp0 sb.g.bo⟩ x d) hokb hstb S1 ⟨[], [], Termin.hop first.th⟩ htgt
      (fun t ht => by simpa [finTargets] using ht) (fun h hh => Or.inl hh)
      (fun r hr => (hbR r hr).elim) (fun r hr => (hbR r hr).elim)
      (fun x d _ hr => by
        rcases hr with ⟨q, hq, hqo, hdq⟩ | ⟨q, hq, hqo, hdq⟩
        · rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inr (Or.inr (Or.inr ⟨_, about_o, rfl, hdq⟩))
          · exact Or.inl (Or.inr ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ hq, hqo, hdq⟩)
        · rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inr (Or.inr (Or.inl ⟨_, about_o, rfl, hdq⟩))
          · exact Or.inl (Or.inl ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ hq, hqo, hdq⟩))
      (fun h hh hne => (hne hh).elim)
      (fun x d _ hr => by
        rcases hr with ⟨q, hq, hqo, hdq⟩ | ⟨q, hq, hqo, hdq⟩
        · rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inr hqo.symm
          · exact Or.inl (Or.inr ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ hq, hqo, hdq⟩)
        · have hq' : q ∈ about (A 0) sb.g.bo first.laz := hq
          rw [about_eq] at hq'
          rcases List.mem_cons.1 hq' with rfl | hq'
          · exact Or.inr hqo.symm
          · exact Or.inl (Or.inl ⟨q, by rw [about_eq]; exact List.mem_cons_of_mem _ hq', hqo, hdq⟩))
      (fun d _ h _ hh ht => (hnt (hh ▸ ht)).elim)
    -- `+kern` at the hop block
    obtain ⟨hr, K1⟩ := StructP.kern (Rr := ReqAt ⟨first.laz, jmp0 sb.g.bo⟩) hoka hok1 H1 hk hle htgt hent
      (fun x hx => ⟨C.regs x hx, hregs x (Or.inr hx)⟩) C.ncond htag hO
      (fun x d ⟨q, hq, _, hdq⟩ => C.goal.regs d (about_regs hq d hdq))
    have hr' : r = sb.g.re := hr
    have hstk : StatOK gb1 := StatOK.kern hok1 hst1 hk C.ncond C.regs
    have K1' : StructP sa.g gb1 Ent Reg Sur tgt region (· = sb.g.bo)
        (fun x d => ReqAt ⟨first.laz, jmp0 sb.g.bo⟩ x d ∨
          ∃ q ∈ about (A 0) sb.g.bo (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)),
            q.o = x ∧ d ∈ flattenNeed q.sur.ned) (fun d => O d ∨ d = r) :=
      K1.congrR (fun d hd => hd) (fun x d _ => by
        constructor
        · rintro (⟨hx, hd⟩ | h)
          · refine Or.inr ⟨_, about_o, hx.symm, ?_⟩
            show d ∈ flattenNeed (Need.this r)
            rw [hd]; simp [flattenNeed]
          · exact Or.inl h
        · rintro (h | ⟨q, hq, hqo, hdq⟩)
          · exact Or.inr h
          · rw [about_eq, entries_ofSure] at hq
            have hq' := List.mem_singleton.1 hq
            subst hq'
            have hdq' : d ∈ flattenNeed (Need.this r) := hdq
            exact Or.inl ⟨hqo.symm, by simpa [flattenNeed] using hdq'⟩)
    -- `+copy` of the one register
    have K2 := StructP.copy (sa := sa) (sb := ⟨gb1, sb.soft⟩) (first := ⟨first.laz, jmp0 sb.g.bo⟩)
      (second := ofSure ⟨Need.this r, HoonSet.empty⟩) KF.ok hstk K1' hc C2 htgt
      (fun x hx => by
        rcases hx with hx | hx
        · exact hregs x (Or.inl hx)
        · have := mem_regs_this hx
          exact Or.inl (by omega))
      (fun d _ ht => by have : sb.g.bo < sa.g.bo := htgt _ ht; omega)
    refine ⟨K2.congrR ?_ (fun _ _ _ => Iff.rfl), StatOK.copy KF.ok hstk hc C2⟩
    rintro d (hd | ⟨k, tag, h1, h2⟩)
    · exact Or.inl hd
    · -- a proxy made by `+kern` has the `def` `r`
      obtain ⟨n, K, _, _, _, _, _, _, _, hco, _, _⟩ := copy_shape hc KF.ok C2
      obtain ⟨hr2, Kk, w⟩ := kern_stat hk hok1.nodrop (fun k e h => (hok1.cond k e h).1)
      have hco' : gc.cond = gb1.cond := hco
      have h1' : HoonMap.get gc.cond k = some (d, tag) := h1
      rw [hco'] at h1'
      rcases w.pnew k _ h1' with h3 | ⟨_, _, h3, _⟩
      · have h3' : HoonMap.get sb.g.cond k = some (d, tag) := h3
        rw [h2] at h3'; cases h3'
      · exact Or.inr (h3.trans hr2.symm)

/-! ## 4. The rest of the case after its two branches -/

set_option maxHeartbeats 1600000 in
/-- **The rest of the case after its two branches, statically**: the blocks `yes` and `nuh` with their tags, the
test `p` toward `[%pick yes nuh]`, the last step.  `S2` is the shape of the code up to the state after the
branches, with the `then`s of the two branches as heads and no request that names a register to account for
(`hO`: such a register is old, and the needs of the branches name new registers only).  The tags of the entry
blocks of the needs of the branches end in the region (`htg0`, `htg1`). -/
theorem six_tail_stat (env : CallEnv) (code : Bell → Option Nomm) (rp : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p : Nomm) (hp : RunLawG rp env code p) (Sp : StatLaw rp) (region rb : List Nat) {s0 s2 : GenSf TM}
    (hok0 : StOK s0) {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1) (hst2 : StatOK s2.g)
    (hid : ∀ i ∈ rb, i < s2.g.id) (hrb : region <:+ rb) {Ent Reg Sur tgt O : Nat → Prop}
    (S2 : StructP s0.g s2.g Ent Reg Sur tgt region (fun h => h = nex0.th.there ∨ h = nex1.th.there)
      (fun _ _ => False) O)
    (htgt : ∀ t, tgt t → t < s0.g.bo) (hO : ∀ d, O d → d < s0.g.re)
    (htg0 : ∀ q ∈ entries (A 0) nex0.laz, ∀ t, HoonMap.get s2.g.tags q.o = some t → region <:+ t)
    (htg1 : ∀ q ∈ entries (A 0) nex1.laz, ∀ t, HoonMap.get s2.g.tags q.o = some t → region <:+ t)
    {s5 : GenSf TM} {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (hs5 : s5 = sixMid s2 nex0.th nex1.th rb)
    (hl : pastFork env.cod (mk Sure.bunt [((s2.g.bo, nex0.laz), (s2.g.bo + 1, nex1.laz))] []) p = some lazy)
    (hc : rp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region s5 = some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (sixLast nexCond lazy) s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) :
    StructP s0.g s7.g Ent Reg Sur tgt region (· = nex.th.there) (ReqAt nex) O ∧ StatOK s7.g := by
  subst hs5
  obtain ⟨e2, rfl, BF⟩ := pastFork_branch env.cod _ _ _ _ p lazy hl
  obtain ⟨bk0, hbk0, _⟩ := B.b0
  obtain ⟨bk1, hbk1, _⟩ := B.b1
  have ht0 : nex0.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk0]; rfl)
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk1]; rfl)
  have hle02 := B.bo_le
  have hre02 := B.re_le
  have hok5 : StOK (sixMid s2 nex0.th nex1.th rb) := sixMid_ok B.ok _ _ rb ht0 ht1 B.a0 B.a1
  have hG5 := sixMid_goal s2 nex0.th nex1.th rb
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  obtain ⟨_, hpm⟩ := hp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region _ s6 nexCond hc trivial
  obtain ⟨PC, -⟩ := hpm hsf6 hok5 hG5
  have CP : CopyPre s6 nexCond (mk Sure.bunt [e2] []) := tail_copyPre B rfl hok5 BF PC
  have T5 := sixMid_tags s2 nex0.th nex1.th rb
  -- the blocks `yes` and `nuh`
  have Hy := StructP.hop (Hd := fun h => h = s2.g.bo ∨ h = nex1.th.there) B.ok hst2 S2 nex0.th B.a0 htgt
    (Or.inl rfl) (fun h hh => hh.imp id Or.inr)
  have hoky : StOK (hopS s2 nex0.th) := StOK_hop B.ok B.a0 ht0
  have hsty : StatOK (hopS s2 nex0.th).g := hst2.emit _ (fun r hr => by rw [defs_hop B.a0] at hr; cases hr)
  have Hn := StructP.hop (Hd := fun h => h = s2.g.bo ∨ h = s2.g.bo + 1) hoky hsty Hy nex1.th B.a1 htgt
    (Or.inr rfl) (fun h hh => hh.elim (fun h => Or.inr (Or.inl h)) Or.inl)
  have hokn : StOK (hopS (hopS s2 nex0.th) nex1.th) := StOK_hop hoky B.a1 (Nat.lt_succ_of_lt ht1)
  have hstn : StatOK (hopS (hopS s2 nex0.th) nex1.th).g :=
    hsty.emit _ (fun r hr => by rw [defs_hop B.a1] at hr; cases hr)
  -- their tags
  have H5 : StructP s0.g (sixMid s2 nex0.th nex1.th rb).g Ent Reg Sur tgt region
      (fun h => h = s2.g.bo ∨ h = s2.g.bo + 1) (fun _ _ => False) O :=
    Hn.retag (sixMid s2 nex0.th nex1.th rb).g.tags
      (fun x hx => by rw [T5, if_neg (by omega), if_neg (by omega)]; rfl)
      (fun x t hx ht => by
        rw [T5] at ht
        split at ht
        · cases ht; exact Or.inr hrb
        · split at ht
          · cases ht; exact Or.inr hrb
          · exact Or.inl ht)
  have hst5 : StatOK (sixMid s2 nex0.th nex1.th rb).g :=
    (hstn.tag s2.g.bo rb (by show s2.g.bo < s2.g.bo + 1 + 1; omega) hid).tag (s2.g.bo + 1) rb
      (by show s2.g.bo + 1 < s2.g.bo + 1 + 1; omega) hid
  -- the test
  obtain ⟨SP, hst6⟩ := Sp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region _ s6 nexCond hc hsf6 hok5 hG5
    ⟨hst5, fun i hi => hid i (hrb.subset hi), fun d hd => by
      obtain ⟨l, hl, _⟩ := hd
      exact (List.not_mem_nil hl).elim⟩
  have hrP : ∀ x, x ∈ lazyRegs (mk Sure.bunt [e2] []) → s0.g.re ≤ x := fun x hx => by
    rcases BF.regs x hx with h | h
    · exact (B.r0 x h).1
    · exact (B.r1 x h).1
  have hrC : ∀ x, x ∈ lazyRegs nexCond.laz → s0.g.re ≤ x := fun x hx => by
    have : s2.g.re ≤ x := (PC.regs x hx).1
    omega
  have H6 := StructP.seq0 (Hd := (· = nexCond.th.there))
    (R := fun x d => ReqAt nexCond x d ∨
      ∃ q ∈ about (A 0) nexCond.th.there (mk Sure.bunt [e2] []), q.o = x ∧ d ∈ flattenNeed q.sur.ned) (O := O)
    hok0 hok5 PC.ok H5 SP.flat htgt (fun t ht => ht) (fun h hh => hh) (fun h hh => Or.inl hh)
    (fun r hr => hr.elim) (fun d _ hr => hr.elim) (fun d hd => hd.elim)
    (fun d hd => Or.inr ⟨hd, by have := hO d hd; show d < s2.g.re; omega⟩)
    (fun x d hd hr => by
      exfalso
      have hlt := hO d hd
      rcases hr with ⟨q, hq, _, hdq⟩ | ⟨q, hq, _, hdq⟩
      · have := hrC d (about_regs hq d hdq); omega
      · have := hrP d (about_regs hq d hdq); omega)
    (fun x d _ _ hr => Or.inl hr) (fun x d _ hr => hr.elim) (fun h hh hn => (hn hh).elim)
    (fun d _ h hr => hr.elim)
  -- the last step
  have hth : s0.g.bo ≤ nexCond.th.there := by
    rcases PC.th_new with h | h | h
    · have : s2.g.bo + 2 ≤ nexCond.th.there := h
      omega
    · rw [h]; show s0.g.bo ≤ s2.g.bo; omega
    · rw [h]; show s0.g.bo ≤ s2.g.bo + 1; omega
  have hblk : ∀ q ∈ entries (A 0) (mk Sure.bunt [e2] []),
      q.o = s2.g.bo ∨ q.o = s2.g.bo + 1 ∨ q ∈ entries (A 0) nex0.laz ∨ q ∈ entries (A 0) nex1.laz :=
    fun q hq => BF.blocks (A 0) q (by simpa [entries, Lazy.fork, Lazy.bond, aboutBonds] using hq)
  have hre26 : s2.g.re ≤ s6.g.re := PC.re_le
  obtain ⟨S7, hst7⟩ := StructP.last hok0 PC.ok hst6 hsf6 H6 hlast CP htgt hth
    (fun x hx => Or.inl (hx.elim (hrC x) (hrP x)))
    (fun q hq => by
      rcases hblk q hq with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (B.e0 q h).1
      · exact Or.inl (B.e1 q h).1)
    (fun q hq t ht => by
      have hlt : q.o < s2.g.bo + 2 := by
        rcases hblk q hq with h | h | h | h
        · omega
        · omega
        · have := unpM_lt B.ok (B.e0 q h).2; omega
        · have := unpM_lt B.ok (B.e1 q h).2; omega
      rw [SP.loc.tags q.o hlt, T5] at ht
      rcases hblk q hq with h | h | h | h
      · rw [if_neg (by omega), if_pos h] at ht; cases ht; exact Or.inl hrb
      · rw [if_pos h] at ht; cases ht; exact Or.inl hrb
      · have := unpM_lt B.ok (B.e0 q h).2
        rw [if_neg (by omega), if_neg (by omega)] at ht
        exact Or.inl (htg0 q h t ht)
      · have := unpM_lt B.ok (B.e1 q h).2
        rw [if_neg (by omega), if_neg (by omega)] at ht
        exact Or.inl (htg1 q h t ht))
    (fun d hd => by have := hO d hd; omega)
  exact ⟨S7.congrR (fun d hd => Or.inl hd) (fun _ _ _ => Iff.rfl), hst7⟩

/-! ## 5. The case toward goals without a need -/

set_option maxHeartbeats 800000 in
/-- **The static law of `[%6 p q r]` toward a goal without a need, after its steps**: `Struct` and `StatOK` of
the case from (RUN) and the static law of the three runs of its parts.  The two branches are two calls toward
the targets of the goal; the rest is `six_tail_stat`.  Nothing is accounted for: every proxy has a tag that ends
in the region. -/
theorem stat_six_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawG rq env code q) (hr : RunLawG rr env code r) (Sp : StatLaw rp) (Sq : StatLaw rq)
    (Sr : StatLaw rr) (goal : CGoalL LS) (region : List Nat) (s0 : GenSf TM) (hflat : Flat goal)
    (hok0 : StOK s0) (hG : GoalW s0 goal) (hpre : StatPre s0 goal region) {nex1 : NextL LS} {s1 : GenSf TM}
    {nex0 : NextL LS} {s2 s5 : GenSf TM} {lazy : Lazy LS} {yes nuh : Nat} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps env.cod rp rq rr p goal region s0 nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (sixLast nexCond lazy) s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) :
    Struct s0.g s7.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK s7.g := by
  have hN : goalNeeds goal = [] := by cases goal <;> first | rfl | cases hflat
  have hGK : GoalOK s0 goal := by cases goal <;> first | exact hG | cases hflat
  obtain ⟨h1, h0, hmid, ha0, ha1, hl, hc⟩ := st
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hsf2 : softFree s2 = true := by
    rw [← softFree_congr hmid.soft]; exact (hp _ _ _ _ _ hc trivial).1 hsf6
  obtain ⟨soft0, hqm⟩ := hq goal region s1 s2 nex0 h0 hflat
  have hsf1 : softFree s1 = true := soft0 hsf2
  obtain ⟨_, hrm⟩ := hr goal region s0 s1 nex1 h1 hflat
  obtain ⟨P1, -⟩ := hrm hsf1 hok0 hGK
  have hG1 : GoalOK s1 goal := GoalOK.frame hok0 hGK P1.frame
  obtain ⟨P0, -⟩ := hqm hsf2 P1.ok hG1
  obtain ⟨hy, hn, hs5⟩ := hmid.eval P0.ok.nodrop
  subst hy hn
  have B := branches_flat hok0 hGK P1 P0
  -- the shape of the two branches
  have hGW1 : GoalW s1 goal := by cases goal <;> first | exact hG1 | cases hflat
  obtain ⟨S1, hst1⟩ := Sr goal region s0 s1 nex1 h1 hsf1 hok0 hG hpre
  have hnil : ∀ d, ¬ RegOf (goalNeeds goal) d := fun d hd => by
    rw [hN] at hd
    obtain ⟨l, hl, _⟩ := hd
    exact (List.not_mem_nil hl).elim
  obtain ⟨S0, hst2⟩ := Sq goal region s1 s2 nex0 h0 hsf2 P1.ok hGW1
    ⟨hst1, fun i hi => Nat.lt_of_lt_of_le (hpre.rid i hi) S1.loc.id_le, fun d hd => (hnil d hd).elim⟩
  have hid2 : ∀ i ∈ region, i < s2.g.id := fun i hi =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hpre.rid i hi) S1.loc.id_le) S0.loc.id_le
  rw [hN] at S1 S0 ⊢
  have htgt : ∀ t, GoalTgt goal t → t < s0.g.bo := fun t ht => goalTgt_lt hok0 hG ht
  have A1 := StructP.seq0 (Hd := fun h => h = nex1.th.there ∨ GoalTgt goal h) (R := fun _ _ => False)
    (O := fun _ => False) hok0 hok0 P1.ok
    (StructP.nil hok0 (EntOf []) (RegOf []) (SurOf []) (GoalTgt goal) region (fun _ _ => False)) S1.flat htgt
    (fun t ht => ht) (fun h hh => Or.inl hh) (fun h hh => hh) (fun r hr => hr.elim) (fun d hd => hd.elim)
    (fun d hd => hd.elim) (fun d hd => hd.elim) (fun x d hd => hd.elim) (fun x d hd => hd.elim)
    (fun x d hd => hd.elim) (fun h hh hn d hd => hd.elim) (fun d hd => hd.elim)
  have A2 := StructP.seq0 (Hd := fun h => h = nex0.th.there ∨ h = nex1.th.there) (R := fun _ _ => False)
    (O := fun _ => False) hok0 P1.ok P0.ok A1 S0.flat htgt
    (fun t ht => Or.inr ht) (fun h hh => Or.inl hh) (fun h hh => hh.imp id Or.inl) (fun r hr => hr.elim)
    (fun d hd => hd.elim) (fun d hd => hd.elim) (fun d hd => hd.elim) (fun x d hd => hd.elim)
    (fun x d hd => hd.elim) (fun x d hd => hd.elim) (fun h hh hn d hd => hd.elim) (fun d hd => hd.elim)
  -- the rest of the case
  obtain ⟨S7, hst7⟩ := six_tail_stat env code rp p hp Sp region region hok0 B hst2 hid2 (List.suffix_refl _) A2
    htgt (fun d hd => hd.elim)
    (fun x hx t ht => by
      obtain ⟨t', ht', h⟩ := P0.ent_tag x hx
      rw [ht'] at ht; cases ht; exact h)
    (fun x hx t ht => by
      obtain ⟨t', ht', h⟩ := P1.ent_tag x hx
      rw [P0.tags _ t' (P1.ent_o (A 0) x hx).2 ht'] at ht; cases ht; exact h)
    hs5 hl hc nex s7 hlast hsf7
  exact ⟨S7.to_flat, hst7⟩

/-- **The static law of `[%6 p q r]` toward goals without a need**, `mono` `|` (`runLCS2`): from (RUN) and the
static law of p, q and r. -/
theorem stat_six_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLaw env snd code sup p) (hq : RunLaw env snd code sup q)
    (hr : RunLaw env snd code sup r) (Sp : StatLaw (runLCS2 env snd sup p)) (Sq : StatLaw (runLCS2 env snd sup q))
    (Sr : StatLaw (runLCS2 env snd sup r)) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM)
    (nex : NextL LS) (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal)
    (hsf : softFree s7 = true) (hok0 : StOK s0) (hG : GoalW s0 goal) (hpre : StatPre s0 goal region) :
    Struct s0.g s7.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK s7.g := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps env snd sup p q r goal region s0 s7 nex h hflat
  exact stat_six_main env code _ _ _ p q r hp hq hr Sp Sq Sr goal region s0 hflat hok0 hG hpre st nex s7
    ((twin_sixLast nexCond lazy).toLift hb hsf).2 hsf

/-- The same at `mono` `&` (`runLCHR`). -/
theorem stat_six_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLawH env snd code sup p) (hq : RunLawH env snd code sup q)
    (hr : RunLawH env snd code sup r) (Sp : StatLaw (runH env snd sup p)) (Sq : StatLaw (runH env snd sup q))
    (Sr : StatLaw (runH env snd sup r)) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM)
    (nex : NextL LS) (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal)
    (hsf : softFree s7 = true) (hok0 : StOK s0) (hG : GoalW s0 goal) (hpre : StatPre s0 goal region) :
    Struct s0.g s7.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK s7.g := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps_H env snd sup p q r goal region s0 s7 nex h hflat
  exact stat_six_main env code _ _ _ p q r hp hq hr Sp Sq Sr goal region s0 hflat hok0 hG hpre st nex s7 hb hsf

end Formalization.SkaModel.RunSpec
