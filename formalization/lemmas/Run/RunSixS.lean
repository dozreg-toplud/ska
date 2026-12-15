import lemmas.Run.RunCopyS

/-! # The shape of the code of `[%6 p q r]`, produced (track RN1, 2026-12-11)

`RunSixFork.lean` proves (RUN) of the case on the path of `+fork` from `Struct` of the calls of q and r, taken as
hypotheses.  Here the same facts are PRODUCED: the law `StatLaw` says that a call of `$` leaves `Struct` and
`StatOK`, and the case `[%6 p q r]` has it when p, q and r have it.  (RUN) of a call assumes the static part of
the state (`StatPre`, `RunLaw.lean`), and the static law of the earlier calls of a case gives it: so the theorems
of the case here conclude (RUN) and the static law TOGETHER.

1. `GoalTgt`, `GoalW`, `StatLaw`: the law.
2. Small steps: a hop block in front of a segment (`StructP.hop`), a goal without a need (`Struct.flat`,
   `StructP.to_flat`).
3. `StructP.last`: the last step of the case (`sixLast`: `+copy`, or a hop block, `+kern` at it, `+copy`).
4. `six_tail_stat`: the rest of the case after its two branches (the blocks `yes` and `nuh`, the test, the last
   step), for the two paths that have it (goals without a need, and the goal `%next` without lazy needs).
5. `stat_six_main`, `six_flat`, `six_flat_H`: (RUN) and the static law of the case toward goals without a need.
6. `StructP.ent_mono`, `StructP.region_mono`, `Struct.sure`: more entry blocks, a smaller region, a goal with a
   sure need only.
7. `Forked.struct`, `Forked.statOK`, `Forked.undef`: the three blocks of `+fork-sure`.
8. `stat_six_next_main`, `six_next_simple`, `six_next_simple_H`: (RUN) and the static law of the case toward
   `[%next laz th]` when `laz` has no lazy needs.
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
    have hco := copy_cond hc hokb C
    refine ⟨(StructP.copy hokb hstb S1 hc C htgt hregs (fun _ _ => hnt) hent hO).congrR ?_
        (fun _ _ _ => Iff.rfl),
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
    have K2 := StructP.copy (sa := sa) (sb := ⟨gb1, sb.soft, sb.sofp⟩) (first := ⟨first.laz, jmp0 sb.g.bo⟩)
      (second := ofSure ⟨Need.this r, HoonSet.empty⟩) KF.ok hstk K1' hc C2 htgt
      (fun x hx => by
        rcases hx with hx | hx
        · exact hregs x (Or.inl hx)
        · have := mem_regs_this hx
          exact Or.inl (by omega))
      (fun d _ ht => by have : sb.g.bo < sa.g.bo := htgt _ ht; omega)
      (fun q hq => by cases hq)
      (fun d hd => by
        have h1 : (hopS sb first.th).g.re < gb1.re := KF.re_lt
        have h2 : (hopS sb first.th).g.re = sb.g.re := rfl
        rcases hd with hd | hd
        · have := hO d hd
          show d < gb1.re
          omega
        · show d < gb1.re
          omega)
    refine ⟨K2.congrR ?_ (fun _ _ _ => Iff.rfl), StatOK.copy KF.ok hstk hc C2⟩
    rintro d (hd | ⟨k, tag, h1, h2⟩)
    · exact Or.inl hd
    · -- a proxy made by `+kern` has the `def` `r`
      have hco := copy_cond hc KF.ok C2
      obtain ⟨hr2, Kk, w⟩ := kern_stat hk hok1.nodrop (fun k e h => (hok1.cond k e h).1)
      have hco' : gc.cond = gb1.cond := hco
      have h1' : HoonMap.get gc.cond k = some (d, tag) := h1
      rw [hco'] at h1'
      rcases w.pnew k _ h1' with h3 | ⟨_, _, h3, _⟩
      · have h3' : HoonMap.get sb.g.cond k = some (d, tag) := h3
        rw [h2] at h3'; cases h3'
      · exact Or.inr (h3.trans hr2.symm)

/-! ## 4. The rest of the case after its two branches -/

set_option maxHeartbeats 800000 in
/-- **The blocks `yes` and `nuh` with their tags, in front of a segment whose heads are the `then`s of the two
branches**: the two hop blocks are the heads after.  The requests stay as they are (`hRt`: none that names a
register to account for is at a target). -/
theorem StructP.mid {sa s2 : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region rb : List Nat}
    {R : Nat → Nat → Prop} {O : Nat → Prop} {t0 t1 : Jmp} (hok2 : StOK s2) (hst2 : StatOK s2.g)
    (S2 : StructP sa.g s2.g Ent Reg Sur tgt region (fun h => h = t0.there ∨ h = t1.there) R O)
    (ha0 : t0.args = []) (ha1 : t1.args = []) (ht0 : t0.there < s2.g.bo) (ht1 : t1.there < s2.g.bo)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hid : ∀ i ∈ rb, i < s2.g.id) (hrb : region <:+ rb)
    (hRt : ∀ x d, O d → R x d → ¬ tgt x) :
    StructP sa.g (sixMid s2 t0 t1 rb).g Ent Reg Sur tgt region (fun h => h = s2.g.bo ∨ h = s2.g.bo + 1) R O ∧
      StatOK (sixMid s2 t0 t1 rb).g := by
  have T5 := sixMid_tags s2 t0 t1 rb
  have hle := S2.loc.bo_le
  have hbR : ∀ (th : Jmp), th.args = [] → ∀ r, r ∉ blobRegs (⟨[], [], Termin.hop th⟩ : Blob) :=
    fun th ha r hr => by rw [blobRegs_hop ha] at hr; cases hr
  have Hy := StructP.head (Hd := fun h => h = s2.g.bo ∨ h = t1.there) (R := R) hok2 hst2 S2
    ⟨[], [], Termin.hop t0⟩ htgt
    (fun t ht => by
      have : t = t0.there := by simpa [finTargets] using ht
      exact Or.inl this)
    (fun h hh => hh.imp id Or.inr) (fun r hr => (hbR t0 ha0 r hr).elim) (fun r hr => (hbR t0 ha0 r hr).elim)
    (fun _ _ _ h => Or.inl h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => Or.inl h)
    (fun d hd h hr _ ht => (hRt h d hd hr ht).elim)
  have hoky : StOK (hopS s2 t0) := StOK_hop hok2 ha0 ht0
  have hsty : StatOK (hopS s2 t0).g := hst2.emit _ (fun r hr => by rw [defs_hop ha0] at hr; cases hr)
  have Hn := StructP.head (Hd := fun h => h = s2.g.bo ∨ h = s2.g.bo + 1) (R := R) hoky hsty Hy
    ⟨[], [], Termin.hop t1⟩ htgt
    (fun t ht => by
      have : t = t1.there := by simpa [finTargets] using ht
      exact Or.inr this)
    (fun h hh => hh.elim (fun h => Or.inr (Or.inl h)) Or.inl) (fun r hr => (hbR t1 ha1 r hr).elim)
    (fun r hr => (hbR t1 ha1 r hr).elim) (fun _ _ _ h => Or.inl h) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ h => Or.inl h) (fun d hd h hr _ ht => (hRt h d hd hr ht).elim)
  have hstn : StatOK (hopS (hopS s2 t0) t1).g :=
    hsty.emit _ (fun r hr => by rw [defs_hop ha1] at hr; cases hr)
  have H5 : StructP sa.g (sixMid s2 t0 t1 rb).g Ent Reg Sur tgt region
      (fun h => h = s2.g.bo ∨ h = s2.g.bo + 1) R O :=
    Hn.retag (sixMid s2 t0 t1 rb).g.tags
      (fun x hx => by rw [T5, if_neg (by omega), if_neg (by omega)]; rfl)
      (fun x t hx ht => by
        rw [T5] at ht
        split at ht
        · cases ht; exact Or.inr hrb
        · split at ht
          · cases ht; exact Or.inr hrb
          · exact Or.inl ht)
  exact ⟨H5, (hstn.tag s2.g.bo rb (by show s2.g.bo < s2.g.bo + 1 + 1; omega) hid).tag (s2.g.bo + 1) rb
    (by show s2.g.bo + 1 < s2.g.bo + 1 + 1; omega) hid⟩

/-- **The static part of the state with the blocks `yes` and `nuh` is well formed**, toward the goal `%pick` of
the test: what the call of `p` assumes (`StatPre`). -/
theorem Branches.mid_pre {s0 s2 : GenSf TM} {nex0 nex1 : NextL LS} (B : Branches s0 s2 nex0 nex1)
    (hst2 : StatOK s2.g) {region rb : List Nat} (hid : ∀ i ∈ rb, i < s2.g.id) (hrb : region <:+ rb)
    {Ent Reg Sur tgt O : Nat → Prop}
    (S2 : StructP s0.g s2.g Ent Reg Sur tgt region (fun h => h = nex0.th.there ∨ h = nex1.th.there)
      (fun _ _ => False) O)
    (htgt : ∀ t, tgt t → t < s0.g.bo) (z o : Jmp) :
    StatPre (sixMid s2 nex0.th nex1.th rb) (CGoalL.pick z o) region := by
  obtain ⟨bk0, hbk0, _⟩ := B.b0
  obtain ⟨bk1, hbk1, _⟩ := B.b1
  have ht0 : nex0.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk0]; rfl)
  have ht1 : nex1.th.there < s2.g.bo := unpM_lt B.ok (by rw [hbk1]; rfl)
  exact StatPre.of_flat rfl
    (StructP.mid (rb := rb) B.ok hst2 S2 B.a0 B.a1 ht0 ht1 htgt hid hrb (fun _ _ _ h => h.elim)).2
    (fun i hi => hid i (hrb.subset hi))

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
  obtain ⟨PC, -⟩ := hpm hsf6 hok5 hG5 (B.mid_pre hst2 hid hrb S2 htgt _ _)
  have CP : CopyPre s6 nexCond (mk Sure.bunt [e2] []) := tail_copyPre B rfl hok5 BF PC
  have T5 := sixMid_tags s2 nex0.th nex1.th rb
  -- the blocks `yes` and `nuh` with their tags
  obtain ⟨H5, hst5⟩ := StructP.mid (rb := rb) B.ok hst2 S2 B.a0 B.a1 ht0 ht1 htgt hid hrb (fun _ _ _ h => h.elim)
  -- the test
  obtain ⟨SP, hst6⟩ := Sp (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region _ s6 nexCond hc hsf6 hok5 hG5
    (StatPre.of_flat rfl hst5 (fun i hi => hid i (hrb.subset hi)))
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
/-- **(RUN) and the static law of `[%6 p q r]` toward a goal without a need, after its steps**: `Post`, `RunEq`
(`six_main`), `Struct` and `StatOK` of the case from (RUN) and the static law of the three runs of its parts.
The static law of an earlier call gives what (RUN) of the next call assumes of the state (`StatPre`).  The two branches are two calls toward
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
    (Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex) ∧
      Struct s0.g s7.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK s7.g := by
  have hN : goalNeeds goal = [] := by cases goal <;> first | rfl | cases hflat
  have hGK : GoalOK s0 goal := by cases goal <;> first | exact hG | cases hflat
  have st0 := st
  obtain ⟨h1, h0, hmid, ha0, ha1, hl, hc⟩ := st
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hsf2 : softFree s2 = true := by
    rw [← softFree_congr hmid.soft]; exact (hp _ _ _ _ _ hc trivial).1 hsf6
  obtain ⟨soft0, hqm⟩ := hq goal region s1 s2 nex0 h0 hflat
  have hsf1 : softFree s1 = true := soft0 hsf2
  obtain ⟨_, hrm⟩ := hr goal region s0 s1 nex1 h1 hflat
  obtain ⟨P1, -⟩ := hrm hsf1 hok0 hGK hpre
  have hG1 : GoalOK s1 goal := GoalOK.frame hok0 hGK P1.frame
  -- the shape of the no branch, and the state after it
  have hGW1 : GoalW s1 goal := by cases goal <;> first | exact hG1 | cases hflat
  obtain ⟨S1, hst1⟩ := Sr goal region s0 s1 nex1 h1 hsf1 hok0 hG hpre
  have hnil : ∀ d, ¬ RegOf (goalNeeds goal) d := fun d hd => by
    rw [hN] at hd
    obtain ⟨l, hl, _⟩ := hd
    exact (List.not_mem_nil hl).elim
  have hpre1 : StatPre s1 goal region :=
    StatPre.of_flat hN hst1 (fun i hi => Nat.lt_of_lt_of_le (hpre.rid i hi) S1.loc.id_le)
  obtain ⟨P0, -⟩ := hqm hsf2 P1.ok hG1 hpre1
  obtain ⟨hy, hn, hs5⟩ := hmid.eval P0.ok.nodrop
  subst hy hn
  have B := branches_flat hok0 hGK P1 P0
  -- the shape of the yes branch
  obtain ⟨S0, hst2⟩ := Sq goal region s1 s2 nex0 h0 hsf2 P1.ok hGW1 hpre1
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
  have hpre5 : StatPre s5 (CGoalL.pick (jmp0 s2.g.bo) (jmp0 (s2.g.bo + 1))) region := by
    rw [hs5]; exact B.mid_pre hst2 hid2 (List.suffix_refl _) A2 htgt _ _
  exact ⟨six_main env code rp rq rr p q r hp hq hr goal region s0 hflat hok0 hGK st0 nex s7 hlast hsf7 hpre hpre1
    hpre5, S7.to_flat, hst7⟩

/-- **(RUN) and the static law of `[%6 p q r]` toward goals without a need**, `mono` `|` (`runLCS2`): from (RUN)
and the static law of p, q and r, with no soft call open at the end.  Both branches of the size test of line
4280.  That the case closes no soft call is `six_flat_soft` of `RunSix.lean`. -/
theorem six_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLaw env snd code sup p) (hq : RunLaw env snd code sup q)
    (hr : RunLaw env snd code sup r) (Sp : StatLaw (runLCS2 env snd sup p)) (Sq : StatLaw (runLCS2 env snd sup q))
    (Sr : StatLaw (runLCS2 env snd sup r)) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM)
    (nex : NextL LS) (h : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal)
    (hsf : softFree s7 = true) (hok0 : StOK s0) (hG : GoalW s0 goal) (hpre : StatPre s0 goal region) :
    (Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex) ∧
      Struct s0.g s7.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK s7.g := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps env snd sup p q r goal region s0 s7 nex h hflat
  exact stat_six_main env code _ _ _ p q r hp hq hr Sp Sq Sr goal region s0 hflat hok0 hG hpre st nex s7
    ((twin_sixLast nexCond lazy).toLift hb hsf).2 hsf

/-- The same at `mono` `&` (`runLCHR`). -/
theorem six_flat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLawH env snd code sup p) (hq : RunLawH env snd code sup q)
    (hr : RunLawH env snd code sup r) (Sp : StatLaw (runH env snd sup p)) (Sq : StatLaw (runH env snd sup q))
    (Sr : StatLaw (runH env snd sup r)) (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM)
    (nex : NextL LS) (h : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal)
    (hsf : softFree s7 = true) (hok0 : StOK s0) (hG : GoalW s0 goal) (hpre : StatPre s0 goal region) :
    (Post s0 s7 goal region nex ∧ RunEq env code (Nomm.n6 p q r) goal s0 s7 nex) ∧
      Struct s0.g s7.g (goalNeeds goal) (GoalTgt goal) region nex ∧ StatOK s7.g := by
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
    six_steps_H env snd sup p q r goal region s0 s7 nex h hflat
  exact stat_six_main env code _ _ _ p q r hp hq hr Sp Sq Sr goal region s0 hflat hok0 hG hpre st nex s7 hb hsf

/-! ## 6. More entry blocks, a smaller region, a goal with a sure need only -/

/-- **More entry blocks.**  An old block that the step did not change jumps where it jumped and names what it
named. -/
theorem StructP.ent_mono {ga gb : Gen TM} {Ent Ent' Reg Sur tgt : Nat → Prop} {region : List Nat}
    {Hd : Nat → Prop} {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O)
    (hE : ∀ x, Ent x → Ent' x) : StructP ga gb Ent' Reg Sur tgt region Hd R O := by
  obtain ⟨M, G⟩ := S.spine
  have hOT : ∀ t, OldT ga Ent t → OldT ga Ent' t := fun t ⟨e, b, he, h⟩ => ⟨e, b, hE e he, h⟩
  have hOG : ∀ r, OldG ga Ent r → OldG ga Ent' r := fun r ⟨e, b, he, h⟩ => ⟨e, b, hE e he, h⟩
  -- a block outside the old sets is an old block, as it was
  have hsame : ∀ x b, HoonMap.get gb.blocks x = some b → ¬ (ga.bo ≤ x ∨ Ent x) →
      HoonMap.get ga.blocks x = some b := fun x b hb hn => by
    rw [← S.loc.raw x (Nat.lt_of_not_le (fun h => hn (Or.inl h))) (fun h => hn (Or.inr h))]; exact hb
  refine ⟨⟨S.loc.bo_le, S.loc.re_le, S.loc.id_le, S.loc.tags, fun x hx hn => S.loc.raw x hx (fun h => hn (hE x h)),
      fun x b hb hx t ht => ?edge, fun x b hb hx r hr => ?names, S.loc.cond⟩, S.cdef,
    fun k e hk hn => (S.ctag k e hk hn).imp_right (fun ⟨x, hx, h⟩ => ⟨x, hE x hx, h⟩),
    fun x b hb d hd hlt hr => by
      obtain ⟨x0, b0, hx0, h0⟩ := S.dfr x b hb d hd hlt hr
      exact ⟨x0, b0, hx0.imp_right (hE x0), h0⟩, M, ?seg⟩
  case edge =>
    by_cases h : ga.bo ≤ x ∨ Ent x
    · rcases S.loc.edge x b hb h t ht with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (hOT t h'))
    · exact Or.inr (Or.inr ⟨x, b, hx.resolve_left (fun h' => h (Or.inl h')), hsame x b hb h, ht⟩)
  case names =>
    by_cases h : ga.bo ≤ x ∨ Ent x
    · rcases S.loc.names x b hb h r hr with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (hOG r h'))
    · exact Or.inr (Or.inr ⟨x, b, hx.resolve_left (fun h' => h (Or.inl h')), hsame x b hb h, hr⟩)
  case seg =>
    exact
      { new := G.new
        ex := G.ex
        hd := G.hd
        into := G.into
        closed := G.closed
        side := fun x b hx hxx hb t ht => by
          by_cases h : ga.bo ≤ x ∨ Ent x
          · exact (G.side x b hx h hb t ht).imp_right (hOT t)
          · exact Or.inr ⟨x, b, hxx.resolve_left (fun h' => h (Or.inl h')), hsame x b hb h, ht⟩
        prox := G.prox
        tags := G.tags
        dfm := G.dfm
        n2 := G.n2
        oreq := G.oreq }

/-- **A smaller region**: a tag that ends in the region of the step ends in every suffix of it. -/
theorem StructP.region_mono {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region rb : List Nat}
    {Hd : Nat → Prop} {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt rb Hd R O)
    (hrb : region <:+ rb) : StructP ga gb Ent Reg Sur tgt region Hd R O := by
  obtain ⟨M, G⟩ := S.spine
  exact ⟨S.loc, S.cdef, fun k e hk hn => (S.ctag k e hk hn).imp_left hrb.trans, S.dfr, M,
    { new := G.new
      ex := G.ex
      hd := G.hd
      into := G.into
      closed := G.closed
      side := G.side
      prox := fun x b hx hb k hk e he =>
        ⟨(G.prox x b hx hb k hk e he).1, hrb.trans (G.prox x b hx hb k hk e he).2⟩
      tags := fun x t hx ht => hrb.trans (G.tags x t hx ht)
      dfm := G.dfm
      n2 := G.n2
      oreq := G.oreq }⟩

/-- The shape that a call toward a goal with a sure need only leaves: no entry block, the registers of the need. -/
theorem Struct.sure {ga gb : Gen TM} {sur : Sure LS} {tgt : Nat → Prop} {region : List Nat} {nex : NextL LS}
    (S : Struct ga gb [ofSure sur] tgt region nex) :
    StructP ga gb (fun _ => False) (· ∈ flattenNeed sur.ned) (· ∈ flattenNeed sur.ned) tgt region
      (· = nex.th.there) (ReqAt nex) (fun d => OutDf ga gb region d ∨ d ∈ flattenNeed sur.ned) :=
  (StructP.congr S
    (fun _ => ⟨fun ⟨l, hl, q, hq, _⟩ => (by rw [List.mem_singleton.1 hl] at hq; cases hq), False.elim⟩)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun r ⟨l, hl, hr⟩ => by rw [List.mem_singleton.1 hl, lazyRegs_ofSure] at hr; exact hr)
    (fun r ⟨l, hl, hr⟩ => by rw [List.mem_singleton.1 hl] at hr; exact hr)).congrR
    (fun _ hd => hd.imp_right (fun h => ⟨_, List.mem_singleton.2 rfl, h⟩)) (fun _ _ _ => Iff.rfl)

/-! ## 7. The three blocks of `+fork-sure` -/

/-- A block of the state after `+fork-sure`: one of the three new ones, or an old one. -/
theorem Forked.cases {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th s0.g.bo (s0.g.bo + 1) sur0 sur1) (hok0 : StOK s0) {x : Nat} {b : Blob}
    (hb : HoonMap.get sF.g.blocks x = some b) :
    (x = s0.g.bo + 1 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed sur1.ned).map some, s0.g.bo + 2⟩⟩) ∨
    (x = s0.g.bo ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, s0.g.bo + 2⟩⟩) ∨
    (x = s0.g.bo + 2 ∧ b = ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩) ∨
    (x < s0.g.bo ∧ HoonMap.get s0.g.blocks x = some b) := by
  rw [F.raw] at hb
  by_cases h1 : x = s0.g.bo + 1
  · rw [if_pos h1] at hb; exact Or.inl ⟨h1, (Option.some.inj hb).symm⟩
  rw [if_neg h1] at hb
  by_cases h2 : x = s0.g.bo
  · rw [if_pos h2] at hb; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hb).symm⟩)
  rw [if_neg h2] at hb
  by_cases h3 : x = s0.g.bo + 2
  · rw [if_pos h3] at hb; exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj hb).symm⟩))
  rw [if_neg h3] at hb
  exact Or.inr (Or.inr (Or.inr ⟨(hok0.lab x b hb).1, hb⟩))

/-- The registers of a block that passes a copy to the join: the registers of the copy. -/
theorem copyBlock_regs {n : Need} {j r : Nat}
    (hr : r ∈ blobRegs (⟨[], [], Termin.hop ⟨(flattenNeed n).map some, j⟩⟩ : Blob)) : r ∈ flattenNeed n := by
  simpa [blobRegs, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] using hr

/-- The registers of the join: its parameters. -/
theorem joinBlock_regs {l : List Nat} {t r : Nat}
    (hr : r ∈ blobRegs (⟨l, [], Termin.hop ⟨[], t⟩⟩ : Blob)) : r ∈ l := by
  simpa [blobRegs, Opt.finRegs, Opt.jmpRegs] using hr

/-- A register of the sure part of the one need. -/
theorem surOf_one {laz : Lazy LS} {d : Nat} : SurOf [laz] d ↔ d ∈ flattenNeed laz.sure.ned :=
  ⟨fun ⟨l, hl, h⟩ => by rw [List.mem_singleton.1 hl] at h; exact h, fun h => ⟨laz, List.mem_singleton.2 rfl, h⟩⟩

/-- No block of the state after `+fork-sure` defines a register that is new for the state before. -/
theorem Forked.undef {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th s0.g.bo (s0.g.bo + 1) sur0 sur1) (hok0 : StOK s0) (hG : GoalN s0 laz th) {d : Nat}
    (hd : s0.g.re ≤ d) : Undef sF.g d := by
  intro x b hb hdb
  rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hb0⟩
  · simp [Opt.blockDefs] at hdb
  · simp [Opt.blockDefs] at hdb
  · have : d ∈ flattenNeed laz.sure.ned := by simpa [Opt.blockDefs] using hdb
    have := hG.regs d (mem_lazyRegs.2 (Or.inl this))
    omega
  · have := hok0.defs x b hb0 d (List.mem_append_right _ hdb)
    omega

/-- `+fork-sure` and the new id keep the static part of a well formed state. -/
theorem Forked.statOK {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th s0.g.bo (s0.g.bo + 1) sur0 sur1) (hok0 : StOK s0) (hst0 : StatOK s0.g)
    (hG : GoalN s0 laz th) (hid : s0.g.id ≤ sF.g.id) : StatOK sF.g := by
  have hbo := F.bo
  have hfr : ∀ r, r ∈ flattenNeed sur0.ned ∨ r ∈ flattenNeed sur1.ned → HoonMap.get sF.g.cond r = none :=
    fun r hr => by rw [F.cond]; exact cond_none_of_ge hok0 (F.fresh r hr).1
  refine ⟨fun x b hb r hr => ?_, fun k e hk => by rw [F.cond] at hk ⊢; exact hst0.prox2 k e hk,
    fun o t ht => by rw [F.tags] at ht; have := hst0.taglab o t ht; omega,
    fun o t ht i hi => by rw [F.tags] at ht; have := hst0.tagb o t ht i hi; omega,
    fun k e hk i hi => by rw [F.cond] at hk; have := hst0.tagc k e hk i hi; omega⟩
  rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hb0⟩
  · exact hfr r (Or.inr (by simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, filterMap_id_map_some] using hr))
  · exact hfr r (Or.inl (by simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, filterMap_id_map_some] using hr))
  · have : r ∈ flattenNeed laz.sure.ned := by simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs] using hr
    rw [F.cond]; exact hG.ncond r (mem_lazyRegs.2 (Or.inl this))
  · rw [F.cond]; exact hst0.prox x b hb0 r hr

set_option maxHeartbeats 1600000 in
/-- **The three blocks of `+fork-sure`** (the join, whose parameters are the goal's sure registers, and the two
blocks that pass the copies to it) **are one segment**, with the two blocks as heads and the goal's target as
the target.  The goal's sure registers are accounted for: the join defines them, and nothing else does when no
block defined them before (`hund`). -/
theorem Forked.struct {s0 sF : GenSf TM} {laz : Lazy LS} {th : Jmp} {sur0 sur1 : Sure LS}
    (F : Forked s0 sF laz th s0.g.bo (s0.g.bo + 1) sur0 sur1) (hok0 : StOK s0) (hst0 : StatOK s0.g)
    (hG : GoalN s0 laz th) (hid : s0.g.id ≤ sF.g.id) (hund : ∀ d ∈ flattenNeed laz.sure.ned, Undef s0.g d)
    (region : List Nat) :
    StructP s0.g sF.g (fun _ => False) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
      (fun h => h = s0.g.bo ∨ h = s0.g.bo + 1) (fun _ _ => False) (SurOf [laz]) := by
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s0.g.bo := unpM_lt hok0 (by rw [hbt]; rfl)
  have hbo := F.bo
  have g1 : HoonMap.get sF.g.blocks (s0.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed sur1.ned).map some, s0.g.bo + 2⟩⟩ := by rw [F.raw, if_pos rfl]
  have g0 : HoonMap.get sF.g.blocks s0.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed sur0.ned).map some, s0.g.bo + 2⟩⟩ := by
    rw [F.raw, if_neg (by omega), if_pos rfl]
  have gj : HoonMap.get sF.g.blocks (s0.g.bo + 2) =
      some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [F.raw, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hfr : ∀ r, r ∈ flattenNeed sur0.ned ∨ r ∈ flattenNeed sur1.ned → s0.g.re ≤ r := fun r hr => (F.fresh r hr).1
  refine ⟨⟨by omega, F.re_le, hid, fun x _ => by rw [F.tags], fun x hx _ => ?raw, fun x b hb hx t ht => ?edge,
      fun x b hb hx r hr => ?names, fun k _ _ => by rw [F.cond]⟩,
    fun k e hk hn => (by rw [F.cond, hn] at hk; cases hk), fun k e hk hn => (by rw [F.cond, hn] at hk; cases hk),
    fun x b hb d hd hlt hr => ?dfr, fun x => x = s0.g.bo ∨ x = s0.g.bo + 1 ∨ x = s0.g.bo + 2, ?seg⟩
  case raw =>
    rw [F.raw, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  case edge =>
    rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hlt, _⟩
    · have : t = s0.g.bo + 2 := by simpa [finTargets] using ht
      exact Or.inl (by omega)
    · have : t = s0.g.bo + 2 := by simpa [finTargets] using ht
      exact Or.inl (by omega)
    · have : t = th.there := by simpa [finTargets] using ht
      exact Or.inr (Or.inl this)
    · exact hx.elim (fun h => by omega) False.elim
  case names =>
    rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hlt, _⟩
    · exact Or.inl (hfr r (Or.inr (copyBlock_regs hr)))
    · exact Or.inl (hfr r (Or.inl (copyBlock_regs hr)))
    · exact Or.inr (Or.inl ⟨laz, List.mem_singleton.2 rfl, mem_lazyRegs.2 (Or.inl (joinBlock_regs hr))⟩)
    · exact hx.elim (fun h => by omega) False.elim
  case dfr =>
    rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hb0⟩
    · simp [Opt.blockDefs] at hd
    · simp [Opt.blockDefs] at hd
    · have : d ∈ flattenNeed laz.sure.ned := by simpa [Opt.blockDefs] using hd
      exact (hr ⟨laz, List.mem_singleton.2 rfl, mem_lazyRegs.2 (Or.inl this)⟩).elim
    · exact ⟨x, b, Or.inl rfl, hb0, hd⟩
  case seg =>
    exact
      { new := fun x hx => by omega
        ex := fun x hx => by
          rcases hx with rfl | rfl | rfl
          · rw [g0]; rfl
          · rw [g1]; rfl
          · rw [gj]; rfl
        hd := fun h hh => Or.inl (hh.elim Or.inl (fun h' => Or.inr (Or.inl h')))
        into := fun x b hx hb t ht => by
          rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hlt, _⟩
          · have : t = s0.g.bo + 2 := by simpa [finTargets] using ht
            exact Or.inl (Or.inr (Or.inr this))
          · have : t = s0.g.bo + 2 := by simpa [finTargets] using ht
            exact Or.inl (Or.inr (Or.inr this))
          · have : t = th.there := by simpa [finTargets] using ht
            exact Or.inr this
          · omega
        closed := fun x b hx hb t ht hMt => by
          rcases F.cases hok0 hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hb0⟩
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inr h))
          · have := (hok0.lab x b hb0).2 t ht
            omega
        side := fun x b hx hxx hb t ht => by
          rcases F.cases hok0 hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hlt, _⟩
          · exact (hx (Or.inr (Or.inl h))).elim
          · exact (hx (Or.inl h)).elim
          · exact (hx (Or.inr (Or.inr h))).elim
          · exact hxx.elim (fun h => by omega) False.elim
        prox := fun x b hx hb k hk e he => by
          exfalso
          rw [F.cond] at he
          rcases F.cases hok0 hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hlt, _⟩
          · rw [cond_none_of_ge hok0 (hfr k (Or.inr (copyBlock_regs hk)))] at he; cases he
          · rw [cond_none_of_ge hok0 (hfr k (Or.inl (copyBlock_regs hk)))] at he; cases he
          · rw [hG.ncond k (mem_lazyRegs.2 (Or.inl (joinBlock_regs hk)))] at he; cases he
          · omega
        tags := fun x t hx ht => by
          rw [F.tags] at ht
          have := hst0.taglab x t ht
          omega
        dfm := fun d hd h hh => by
          have hdj : d ∈ Opt.blockDefs (⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ : Blob) := by
            simpa [Opt.blockDefs] using surOf_one.1 hd
          have hJ : DefTo sF.g.blocks (fun _ _ => False) (· = th.there) d (s0.g.bo + 2) :=
            DefTo.here gj (Or.inl hdj)
          rcases hh with rfl | rfl
          · refine DefTo.step g0 (by omega) (fun t ht => ?_)
            have : t = s0.g.bo + 2 := by simpa [finTargets] using ht
            rw [this]; exact hJ
          · refine DefTo.step g1 (by omega) (fun t ht => ?_)
            have : t = s0.g.bo + 2 := by simpa [finTargets] using ht
            rw [this]; exact hJ
        n2 := fun d hd x b hb hdb => by
          rcases F.cases hok0 hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hb0⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact (hund d (surOf_one.1 hd) x b hb0 hdb).elim
        oreq := fun d _ x hr => hr.elim }

/-! ## 8. The case toward `[%next laz th]` when `laz` has no lazy needs -/

set_option maxHeartbeats 1600000 in
/-- **The static law of the case on the path of `+fork-sure`, after its steps.**  The three blocks of
`+fork-sure` are a segment (`Forked.struct`); the two branches are calls toward its two heads, in the region of
the branches, with the copies of the goal's sure need as their needs; the rest is `six_tail_stat`.  The goal's
sure registers are accounted for (the join defines them); every proxy has a tag that ends in the region. -/
theorem stat_six_next_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (Sp : StatLaw rp) (Sq : StatLaw rq)
    (Sr : StatLaw rr) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true)
    {s0 : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS} {rid : Nat} {sF : GenSf TM} {nex1 : NextL LS}
    {s2 : GenSf TM} {nex0 : NextL LS} {s3 : GenSf TM} {res : Lazy LS × Nat × Nat} {s5 : GenSf TM}
    {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixNSteps env.cod rp rq rr p laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy
      nexCond s6)
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (sixLast nexCond lazy) s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) (hok0 : StOK s0) (hG : GoalN s0 laz th)
    (hpre : StatPre s0 (CGoalL.next laz th) region) :
    (PostN s0 s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s0 s7 nex) ∧
      Struct s0.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨F, hrid, hidF⟩ := st.hf.eval hok0 hG
  obtain rfl := F.o0_eq
  obtain rfl := F.o1_eq
  have hsuf : region <:+ rid :: region := List.suffix_cons _ _
  have hreF := F.re_le
  have hlt : ∀ d, SurOf [laz] d → d < s0.g.re := fun d hd => hG.regs d (mem_lazyRegs.2 (Or.inl (surOf_one.1 hd)))
  have htgt : ∀ t, t = th.there → t < s0.g.bo := fun t ht => by
    obtain ⟨bt, hbt, _⟩ := hG.th_blk
    rw [ht]; exact unpM_lt hok0 (by rw [hbt]; rfl)
  -- the state after the three blocks, for the no branch
  have hstF : StatOK sF.g := F.statOK hok0 hpre.st hG (by omega)
  have hidF' : ∀ i ∈ rid :: region, i < sF.g.id := fun i hi => by
    rcases List.mem_cons.1 hi with h | h
    · omega
    · have := hpre.rid i h; omega
  have hpre1 : StatPre sF (CGoalL.next (ofSure sur1) (jmp0 (s0.g.bo + 1))) (rid :: region) :=
    StatPre.of_sure hstF hidF' (fun d ⟨l, hl, hd⟩ => by
      rw [List.mem_singleton.1 hl, lazyRegs_ofSure] at hd
      exact F.undef hok0 hG (F.fresh d (Or.inr hd)).1)
      (F.sh1.noPNN (hpre.norm laz (List.mem_singleton.2 rfl)).1)
  -- the state after the no branch, for the yes branch: no block defines a register of its copy
  have hpre0 : softFree s2 = true → GoalN sF (ofSure sur1) (jmp0 (s0.g.bo + 1)) →
      StatPre s2 (CGoalL.next (ofSure sur0) (jmp0 s0.g.bo)) (rid :: region) := fun hsf2 G1 => by
    obtain ⟨S1, hst2⟩ := Sr _ (rid :: region) sF s2 nex1 st.h1 hsf2 F.ok G1 hpre1
    exact StatPre.of_sure hst2 (fun i hi => Nat.lt_of_lt_of_le (hidF' i hi) S1.loc.id_le) (fun d ⟨l, hl, hd⟩ => by
      rw [List.mem_singleton.1 hl, lazyRegs_ofSure] at hd
      intro x b hb hdb
      obtain ⟨x0, b0, _, hb0, hd0⟩ := S1.dfr x b hb d hdb (F.fresh d (Or.inl hd)).2 (fun ⟨l', hl', hd'⟩ => by
        rw [List.mem_singleton.1 hl', lazyRegs_ofSure] at hd'
        exact F.apart d hd hd')
      exact F.undef hok0 hG (F.fresh d (Or.inl hd)).1 x0 b0 hb0 hd0)
      (F.sh0.noPNN (hpre.norm laz (List.mem_singleton.2 rfl)).1)
  -- the three blocks and the two branches, from what the path hands back
  have mid : NextMid s0 sF s2 s3 s5 laz th s0.g.bo (s0.g.bo + 1) sur0 sur1 rid region nex0 nex1 res →
      StructP s0.g s3.g (fun _ => False) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
        (fun h => h = nex0.th.there ∨ h = nex1.th.there) (fun _ _ => False) (SurOf [laz]) ∧ StatOK s3.g ∧
      (∀ i ∈ rid :: region, i < s3.g.id) := by
    intro M
    obtain ⟨-, -, -, G1, P1, G0, P0, -, -, -, hsf3, hsf2, -⟩ := M
    have Fs := F.struct hok0 hpre.st hG (by omega) (fun d hd => hpre.undef d
      ⟨laz, List.mem_singleton.2 rfl, mem_lazyRegs.2 (Or.inl hd)⟩) region
    -- the no branch
    obtain ⟨S1, hst2⟩ := Sr _ (rid :: region) sF s2 nex1 st.h1 hsf2 F.ok G1 hpre1
    have S1' := (Struct.sure S1).region_mono hsuf
    have hO1 : ∀ d, (OutDf sF.g s2.g (rid :: region) d ∨ d ∈ flattenNeed sur1.ned) → s0.g.re ≤ d := fun d hd => by
      rcases hd with ⟨k, tag, hk, hn, _⟩ | hd
      · rcases S1.cdef k (d, tag) hk hn with h | ⟨l, hl, h⟩
        · have : sF.g.re ≤ d := h
          omega
        · rw [List.mem_singleton.1 hl] at h; exact (F.fresh d (Or.inr h)).1
      · exact (F.fresh d (Or.inr hd)).1
    have A1 := StructP.seq0 (Hd := fun h => h = nex1.th.there ∨ h = s0.g.bo) (R := fun _ _ => False)
      (O := SurOf [laz]) hok0 F.ok P1.ok Fs S1' htgt (fun t ht => Or.inr ht) (fun h hh => Or.inl hh)
      (fun h hh => hh.imp id Or.inl) (fun r hr => Or.inl (F.fresh r (Or.inr hr)).1) (fun d _ hr => Or.inr hr)
      (fun d hd => Or.inl (F.fresh d (Or.inr hd)).1)
      (fun d hd => Or.inr ⟨hd, by have := hlt d hd; omega⟩) (fun x d _ hr => hr.elim)
      (fun x d hd h2 _ => by have := hlt d hd; have := hO1 d h2; omega) (fun x d _ hr => hr.elim)
      (fun h hh hn d hd => ⟨hd, fun x hr => hr.elim⟩) (fun d _ h hr => hr.elim)
    -- the yes branch: no block defines a register of its copy
    obtain ⟨S0, hst3⟩ := Sq _ (rid :: region) s2 s3 nex0 st.h0 hsf3 P1.ok G0 (hpre0 hsf2 G1)
    have S0' := (Struct.sure S0).region_mono hsuf
    have hre12 := P1.re_le
    have hO0 : ∀ d, (OutDf s2.g s3.g (rid :: region) d ∨ d ∈ flattenNeed sur0.ned) → s0.g.re ≤ d := fun d hd => by
      rcases hd with ⟨k, tag, hk, hn, _⟩ | hd
      · rcases S0.cdef k (d, tag) hk hn with h | ⟨l, hl, h⟩
        · have : s2.g.re ≤ d := h
          omega
        · rw [List.mem_singleton.1 hl] at h; exact (F.fresh d (Or.inl h)).1
      · exact (F.fresh d (Or.inl hd)).1
    have A2 := StructP.seq0 (Hd := fun h => h = nex0.th.there ∨ h = nex1.th.there) (R := fun _ _ => False)
      (O := SurOf [laz]) hok0 P1.ok P0.ok A1 S0' htgt (fun t ht => Or.inr ht) (fun h hh => Or.inl hh)
      (fun h hh => hh.imp id Or.inl) (fun r hr => Or.inl (F.fresh r (Or.inl hr)).1) (fun d _ hr => Or.inr hr)
      (fun d hd => Or.inl (F.fresh d (Or.inl hd)).1)
      (fun d hd => Or.inr ⟨hd, by have := hlt d hd; omega⟩) (fun x d _ hr => hr.elim)
      (fun x d hd h2 _ => by have := hlt d hd; have := hO0 d h2; omega) (fun x d _ hr => hr.elim)
      (fun h hh hn d hd => ⟨hd, fun x hr => hr.elim⟩) (fun d _ h hr => hr.elim)
    exact ⟨A2, hst3, fun i hi =>
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hidF' i hi) S1.loc.id_le) S0.loc.id_le⟩
  -- (RUN) of the path; the state before the test is well formed
  have hM := six_next_main env code rp rq rr p q r hp hq hr laz th region hnone st nex s7 hlast hsf7 hok0 hG hpre1
    hpre0 (fun M => by
      obtain ⟨A2, hst3, hid3⟩ := mid M
      rw [M.s5_eq, M.res_eq]
      exact M.B.mid_pre hst3 hid3 hsuf A2 htgt _ _)
  obtain ⟨A2, hst3, hid3⟩ := mid hM.2.2.1
  obtain ⟨hf, h1, h0, hsect, hl, hc⟩ := st
  obtain ⟨-, -, -, G1, P1, G0, P0, hres, hs5, B, hsf3, hsf2, hsfF⟩ := hM.2.2.1
  subst hres
  -- the rest of the case
  obtain ⟨S7, hst7⟩ := six_tail_stat env code rp p hp Sp region (rid :: region) hok0 B hst3
    hid3 hsuf A2 htgt hlt
    (fun x hx t ht => by
      obtain ⟨t', ht', h | ⟨q, hq, _⟩⟩ := P0.ent_tag x hx
      · rw [ht'] at ht; cases ht; exact hsuf.trans h
      · cases hq)
    (fun x hx t ht => by
      obtain ⟨t', ht', h | ⟨q, hq, _⟩⟩ := P1.ent_tag x hx
      · rw [P0.tags _ t' (unpM_lt P1.ok (P1.ent x hx).2) ht'] at ht; cases ht; exact hsuf.trans h
      · cases hq)
    hs5 hl hc nex s7 hlast hsf7
  refine ⟨⟨hM.1, hM.2.1⟩, (S7.congrR ?_ (fun _ _ _ => Iff.rfl)).ent_mono (fun _ h => h.elim), hst7, hM.2.2.2⟩
  rintro d (⟨k, tag, hk, hn, hnr⟩ | hd)
  · rcases S7.ctag k (d, tag) hk hn with h | ⟨_, h, _⟩
    · exact (hnr h).elim
    · exact h.elim
  · exact hd

/-- **(RUN) and the static law of `[%6 p q r]` toward `[%next laz th]` when `laz` has no lazy needs**, `mono` `|`
(`sixNextSimpleCS`, the model of lines 4241 to 4285): from (RUN) and the static law of the runs of p, q and r,
with no soft call open at the end.  That the path closes no soft call is `six_next_simple_soft` of
`RunSixNext.lean`. -/
theorem six_next_simple (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (Sp : StatLaw rp) (Sq : StatLaw rq)
    (Sr : StatLaw rr) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextSimpleCS env.cod rp rq rr p laz th region s0 = some (nex, s7)) (hsf : softFree s7 = true)
    (hok0 : StOK s0) (hG : GoalN s0 laz th) (hpre : StatPre s0 (CGoalL.next laz th) region) :
    (PostN s0 s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s0 s7 nex) ∧
      Struct s0.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6, st, hb⟩ :=
    sixN_steps env.cod rp rq rr p laz th region s0 s7 nex h
  exact stat_six_next_main env code rp rq rr p q r hp hq hr Sp Sq Sr laz th region hnone st nex s7
    ((twin_sixLast nexCond lazy).toLift hb hsf).2 hsf hok0 hG hpre

/-- The same at `mono` `&`, for the model `sixNextSimpleC` over runs on the code alone. -/
theorem six_next_simple_H (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawG (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNG (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNG (fun g rg => liftS (rr g rg)) env code r) (Sp : StatLaw (fun g rg => liftS (rp g rg)))
    (Sq : StatLaw (fun g rg => liftS (rq g rg))) (Sr : StatLaw (fun g rg => liftS (rr g rg))) (laz : Lazy LS)
    (th : Jmp) (region : List Nat) (hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true)
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextSimpleC env.cod rp rq rr p laz th region) s0 = some (nex, s7)) (hsf : softFree s7 = true)
    (hok0 : StOK s0) (hG : GoalN s0 laz th) (hpre : StatPre s0 (CGoalL.next laz th) region) :
    (PostN s0 s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s0 s7 nex) ∧
      Struct s0.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s0.g.bo ≤ nex.th.there := by
  obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6, st, hb⟩ :=
    sixN_steps_H env.cod rp rq rr p laz th region s0 s7 nex h
  exact stat_six_next_main env code _ _ _ p q r hp hq hr Sp Sq Sr laz th region hnone st nex s7 hb hsf hok0 hG hpre

end Formalization.SkaModel.RunSpec
