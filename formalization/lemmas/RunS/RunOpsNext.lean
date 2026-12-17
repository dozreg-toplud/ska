import lemmas.RunS.RunCollapseLaw
import lemmas.RunS.RunForl
import lemmas.RunS.RunMono
import lemmas.RunS.RunSixSoft
import lemmas.RunS.RunHintStep
import lemmas.RunS.RunDirect
import lemmas.RunS.RunConsLaw

/-!
# `[%3 p]`, `[%4 p]` and `[%5 p q]` toward a goal with a need (track RN1, Fable)

The half `next` of the laws of the three nomms that hand an atom to the goal's need through
`+collapse-lazy-atom` (Hoon line 6012).  Each is: (COLLAPSE) (`collapse_lawS` of `RunCollapseLaw.lean`), which
turns the goal's need into one register `r` at a block `o`; a new block that computes into `r` and jumps to `o`
(through the blocks of `+forl` for the loobeans); the parts toward the registers of the new block.

* Section 1: steps shared by the three (`CallExt.postN`, `oneB_next`, `RunS_agree_riders`, the step of
  `+collapse-lazy-atom` as a call, the step for a need that asks nothing).
* Section 2: `+collapse-lazy-atom` reading `sofp.gen` is the plain one in a state with no soft label.
* Section 3: `[%4 p]`.  Section 4: `[%3 p]`.  Section 5: `[%5 p q]`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Shared steps -/

/-- A world old for a list of needs is old for its tail. -/
theorem WOld.tail {w : World σ} {s : GenSf TM} {l : Lazy LS} {ls : List (Lazy LS)} (h : WOld w s (l :: ls)) :
    WOld w s ls :=
  ⟨h.store, fun q hq => ⟨(h.frames q hq).1, fun r hr => ⟨((h.frames q hq).2 r hr).1,
    fun l' hl => ((h.frames q hq).2 r hr).2 l' (List.mem_cons_of_mem _ hl)⟩⟩⟩

/-- **A state that only adds blocks and registers, with the need of a new register at a new block, is what a
call toward a goal with a sure need hands back** (`CallExt.post` of `RunInc.lean` toward a need). -/
theorem CallExt.postN {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) (hok1 : StOK s1)
    (surG : Sure LS) (thG : Jmp)
    (rA ob : Nat) (hA1 : s1.g.re ≤ rA) (hA3 : rA < s3.g.re) (hAc : HoonMap.get s3.g.cond rA = none)
    (hob : s1.g.bo ≤ ob) (hblk : ∃ b, HoonMap.get (unpM s3.g) ob = some b ∧ b.par = [])
    (hsoft : HoonMap.get s3.soft ob = none) (hJ : Jmps s1 s3 (fun t => t = thG.there))
    (hD : Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG))) (hO : NoDef s3 rA) :
    PostN s1 s3 (ofSure surG) thG region ⟨ofSure (lazyReg rA), jmp0 ob⟩ where
  ok := X.ok
  bo_le := X.bo_le
  re_le := X.re_le
  frame := fun o ho _ _ _ => X.frame o ho
  soft_keys := fun o ho h => by rw [X.soft_old o ho]; exact h
  soft_old := fun o ho _ => X.soft_old o ho
  sofp_old := fun l hl _ => X.sofp_old l hl
  cond_old := X.cond_old
  keep := fun o b hb => ⟨b, by rw [X.frame o (unpM_lt hok1 (by rw [hb]; rfl))]; exact hb, rfl⟩
  th_args := rfl
  th_new := Or.inl hob
  th_blk := hblk
  ent := fun q hq => by cases hq
  th_soft := hsoft
  regs := fun r hr => by
    rw [lazyRegs_ofSure] at hr
    have e : r = rA := by simpa [lazyReg, flattenNeed] using hr
    rw [e]; exact ⟨Or.inl hA1, hA3⟩
  nodup := by rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
  ncond := fun r hr => by
    rw [lazyRegs_ofSure] at hr
    have e : r = rA := by simpa [lazyReg, flattenNeed] using hr
    rw [e]; exact hAc
  cond := fun k e h => (X.cond k e h).imp id (fun h' => ⟨h'.1, Or.inl h'.2⟩)
  tags := X.tags
  ent_tag := fun q hq => by cases hq
  blk := fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq
  lax := laxOK_iff.2 ⟨rfl, fun e he => by cases he⟩
  norm := ⟨trivial, fun q hq => by cases hq⟩
  keys := keysOK_ofSure _
  lab_new := fun q hq => by cases hq
  req_old := ReqOld.of_eq (fun o ho => X.soft_old o ho)
  th_lax := fun h _ => absurd h (by show ¬ ob < s1.g.bo; omega)
  defs := hD
  once := fun x hx => by
    rw [lazyRegs_ofSure] at hx
    have e : x = rA := by simpa [lazyReg, flattenNeed] using hx
    rw [e]; exact hO
  jumps := hJ

/-- **One part toward the register `rA` of the block `ob`, toward a goal with a need** (`oneB_flat` of
`RunInc.lean` toward a need): from the state `s3` that holds the block, which `sa` was brought to by steps that
together are a call toward the goal's need.  The run of the code handed back is the run of `p` and then the run of
`s3` from the block with the product in `rA`. -/
theorem oneB_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop}
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p)
    (region : List Nat) {sa s3 sb : GenSf TM} {laz : Lazy LS} {th : Jmp}
    (rA ob : Nat) (Pq : PostN sa s3 laz th region ⟨ofSure (lazyReg rA), jmp0 ob⟩) (hp3 : pre s3)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) region s3 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      OracleOK w.O code env.need → FitsS code sup p subj →
      (∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true) →
      (nommF libT (A 0) code n w.trace subj p).isSome = true →
      ∃ f1, RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) => KS w s3 (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) v f1 rs
          | r => r) := by
  obtain ⟨hpb, Pp, Ep, gb⟩ := hp _ _ region _ sb nex h hp3 Pq.ok Pq.goalN (Ents.ofSure E _ _)
    (StatPre.of_next Pq.norm Pq.keys Pq.lax)
  refine ⟨hpb, Pq.then Pp, gb, ?_⟩
  intro σ w subj rs n f hW hN hRA hO hFp hR hSp
  have hW1 : WOld w s3 (ofSure (lazyReg rA) :: rs.map (·.1)) := WOld.post Pq hW
  have hN1 : NeedsOK s3 (rs.map (·.1)) :=
    fun l hl => ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((ofSure (lazyReg rA), A 0, whole) :: rs) := by
    obtain ⟨hh, ht⟩ := List.pairwise_cons.1 hRA
    refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, ht⟩
    have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
    rcases (Pq.regs x hx).1 with h1 | h1
    · omega
    · exact hh b hb x h1 hx'
  have hL1 : LabApart s3 (ofSure (lazyReg rA)) (ridersE rs ++ w.frames) := fun e he => by cases he
  obtain ⟨f1, hpE⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 hO hFp hR hSp
  exact ⟨f1, hpE⟩

/-- A rider whose noun lacks a part that its sure part names: the run from a block crashes on entry. -/
theorem RunS_rider_crashX {s : GenSf TM} (w : World σ) (t : Nat) (b : Blob)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = []) (hso : HoonMap.get s.soft t = none)
    (X : List Req) (rs : List Rider) (h : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    RunS w s ⟨[], t⟩ (X ++ riders t rs) = some (Tone.two w.trace) := by
  obtain ⟨r, hr, hfalse⟩ := h
  have hq : ∀ m', fillReq m' ⟨t, r.1.sure, r.2.1, r.2.2⟩ = none := fun m' => by
    have h1 := fillReq_isSome HoonMap.empty m' 0 t r.1.sure r.2.1 whole r.2.2
    have h2 : (fillReq HoonMap.empty ⟨0, r.1.sure, r.2.1, whole⟩).isSome = false := hfalse
    rw [h2] at h1
    cases e : fillReq m' ⟨t, r.1.sure, r.2.1, r.2.2⟩ with
    | none => rfl
    | some x => rw [e] at h1; cases h1
  refine RunS_entry_crash w t b _ hb hpar hso ?_
  refine fills_none_of_mem _ _ ⟨t, r.1.sure, r.2.1, r.2.2⟩ ?_ hq
  refine List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ ?_), by simp⟩
  exact List.mem_flatMap.2 ⟨r, hr, by rw [about_eq]; exact List.mem_cons_self⟩

/-- **The requests honoured on entry to a block, replaced by one request and the sure parts of the riders** that
give a store that agrees below `re-gen`: the run under the one request and the riders. -/
theorem RunS_agreeQ_riders {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (Q' : List Req) (q : Req) (rs : List Rider)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1))) (hRA : RidersApart rs)
    (hQ' : ∀ x ∈ Q', x.o = t) (hqo : q.o = t)
    (hq : FRel s.g.re (fills w.store (q :: ridersS t rs)) (fills w.store Q')) :
    RunS w s (jmp0 t) (Q' ++ ridersE rs) = RunS w s (jmp0 t) (q :: riders t rs) := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have n2 : HoonMap.get s.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  refine (RunS_agreeQ hok t ⟨bt, hbt, hpt⟩ hso w (q :: ridersS t rs) Q' (ridersE rs) (fun x hx => ?_) hQ' hq
    (fun e he x hx => ?_)).trans ?_
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hqo
    · simp only [ridersS, List.mem_map] at hx
      obtain ⟨r, _, rfl⟩ := hx; rfl
  · rcases List.mem_append.1 he with h1 | h1
    · have h2 : e ∈ riders t rs := by
        simp only [ridersE, List.mem_flatMap] at h1
        obtain ⟨r, hr, he'⟩ := h1
        exact List.mem_flatMap.2 ⟨r, hr, by rw [about_eq]; exact List.mem_cons_of_mem _ he'⟩
      obtain ⟨rd, hrd, hall⟩ := riders_regs h2
      exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 x (hall x hx)
    · exact ((hW.frames e h1).2 x hx).1
  · refine RunS_reqEq w _ ((ReqEq.refl [q]).append (riders_split _ rs hRA).symm) ?_
    show labs s ([q] ++ (ridersS t rs ++ ridersE rs)) = labs s ([q] ++ riders t rs)
    rw [labs_append, labs_append, labs_append, labs_riders n2, labs_ridersS n2, List.nil_append]

/-- The sure parts of the riders after a value in a register that is new: the store without it, then the
value. -/
theorem fills_head_riders {s : GenSf TM} {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) (o : Nat)
    (m m1 : Regs) (x : Nat) (hx : s.g.re ≤ x) (val : Option Noun)
    (h : fills (HoonMap.put m x val) (ridersS o rs) = some m1) :
    ∃ m0, fills m (ridersS o rs) = some m0 ∧ m1 = HoonMap.put m0 x val := by
  rw [fills_put x val (ridersS o rs) m (fun q hq hin => by
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hN.sure_lt rd hrd _ hin; omega)] at h
  cases e : fills m (ridersS o rs) with
  | none => rw [e] at h; cases h
  | some m0 =>
    rw [e] at h
    have h' : some (HoonMap.put m0 x val) = some m1 := h
    cases h'
    exact ⟨m0, rfl, rfl⟩

/-- The requests at a new block: the product in the register `x`, then the sure parts of the riders. -/
theorem head_reqs {s1 : GenSf TM} (hok : StOK s1) (w : World σ) (x : Nat) (v : Noun) (f1 : Form)
    (rs : List Rider) (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) :
    ((about v s1.g.bo (ofSure (lazyReg x)) f1 ++ riders s1.g.bo rs) ++ w.frames).filter (·.o == s1.g.bo) =
      ⟨s1.g.bo, lazyReg x, v, f1⟩ :: ridersS s1.g.bo rs := by
  have e1 : about v s1.g.bo (ofSure (lazyReg x)) f1 = [⟨s1.g.bo, lazyReg x, v, f1⟩] := by
    rw [about_eq, entries_ofSure]; rfl
  have z1 : w.frames.filter (·.o == s1.g.bo) = [] :=
    filter_o_nil (fun y hy => by have := (hW.frames y hy).1; omega)
  have z2 : ([⟨s1.g.bo, lazyReg x, v, f1⟩] : List Req).filter (·.o == s1.g.bo) =
      [⟨s1.g.bo, lazyReg x, v, f1⟩] := by simp
  rw [e1, List.filter_append, List.filter_append,
    riders_at_self _ rs (fun y hy => by have := hN.ridersE_lt hok y hy; omega), z1, z2, List.append_nil]
  rfl

/-- **The step of `+collapse-lazy-atom` as a call** ((COLLAPSE), `collapse_lawS`, for a target given as a
jump): it hands back the need of the one register `r` at the block `o`, and the run from `o` with `r` holding
the atom `n` is what the goal does with `n`. -/
theorem collapse_stepS {s s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {r o : Nat} (region : List Nat)
    (h : collapseLazyAtomLS ⟨laz, th⟩ s = some (some (r, o), s1)) (hok : StOK s) (hG : GoalN s laz th)
    (hkeys : KeysOK laz) :
    PostN s s1 laz th region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A n, whole⟩ :: riders o rs) =
        KS w s (CGoalL.next laz th) (A n) whole rs := by
  obtain ⟨ta, tt⟩ := th
  have hta : ta = [] := hG.th_args
  subst hta
  obtain ⟨P, R⟩ := collapse_lawS s laz tt r o s1 region h hok hG hkeys
  refine ⟨P, fun w n rs hW hN hRA hLA => ?_⟩
  have J := R w n whole rs hW hN hRA hLA
  rw [riders_cons, riders_cons] at J
  exact J

/-- `+collapse-lazy-atom` hands back `~` only for a need that asks nothing, and then changes nothing. -/
theorem collapseS_none {nex : NextL LS} {s s' : GenSf TM}
    (h : collapseLazyAtomLS nex s = some (Option.none, s')) : s' = s ∧ noneEquivalentL nex.laz = true := by
  have hn : noneEquivalentL nex.laz = true := (collapseS_isNone h).symm
  refine ⟨?_, hn⟩
  unfold collapseLazyAtomLS at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha, hn] at h
    have h' : some ((Option.none : Option (Nat × Nat)), s) = some (Option.none, s') := h
    cases h'; rfl

/-- **The step for a need that asks nothing** (`+collapse-lazy-atom` handed back `~`): a new register, at the
goal's target.  What the run puts into the register is not read. -/
theorem none_stepN {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (region : List Nat) (hok : StOK s)
    (hG : GoalN s laz th) (hst : StatPre s (CGoalL.next laz th) region) (hn : noneEquivalentL laz = true) :
    PostN s (reS s) laz th region ⟨ofSure ⟨Need.this s.g.re, HoonSet.empty⟩, jmp0 th.there⟩ ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS w (reS s) (jmp0 th.there)
          (⟨th.there, ⟨Need.this s.g.re, HoonSet.empty⟩, A n, whole⟩ :: riders th.there rs) =
        KS w s (CGoalL.next laz th) (A n) whole rs := by
  obtain ⟨ta, tt⟩ := th
  have hta : ta = [] := hG.th_args
  subst hta
  have P0 : PostN s (reS s) laz ⟨[], tt⟩ region ⟨laz, ⟨[], tt⟩⟩ :=
    PostN.same region (StOK_re hok) hG hst rfl (Nat.le_succ _) (fun _ => rfl) rfl rfl rfl rfl
  refine ⟨?_, ?_⟩
  · exact
      { ok := P0.ok
        bo_le := P0.bo_le
        re_le := P0.re_le
        frame := P0.frame
        soft_keys := P0.soft_keys
        soft_old := P0.soft_old
        sofp_old := P0.sofp_old
        cond_old := P0.cond_old
        keep := P0.keep
        cond := P0.cond
        tags := P0.tags
        req_old := P0.req_old
        defs := P0.defs
        jumps := P0.jumps
        th_args := rfl
        th_new := Or.inr rfl
        th_blk := hG.th_blk
        ent := fun q hq => by cases hq
        th_soft := hG.th_soft
        regs := fun r hr => by
          rw [mem_regs_thisS hr]; exact ⟨Or.inl (Nat.le_refl _), Nat.lt_succ_self _⟩
        nodup := by rw [lazyRegs_ofSure]; simp [flattenNeed]
        ncond := fun r hr => by rw [mem_regs_thisS hr]; exact cond_none_of_ge hok (Nat.le_refl _)
        ent_tag := fun q hq => by cases hq
        blk := fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq
        lax := laxOK_iff.2 ⟨rfl, fun e he => by cases he⟩
        norm := ⟨trivial, fun q hq => by cases hq⟩
        keys := keysOK_ofSure _
        lab_new := fun q hq => by cases hq
        th_lax := fun _ _ => rfl
        once := fun x hx => by
          rw [mem_regs_thisS hx]; exact (NoDef.of_ge hok (Nat.le_refl _)).same rfl rfl rfl }
  · intro σ w n rs hW hN hRA hLA
    obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
    have hbt : HoonMap.get (unpM s.g) tt = some bt := hbt
    have ht : tt < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
    rw [RunS_reS hok w (jmp0 tt) ht,
      KS_none hok hn rfl hG.th_blk hG.th_soft w (A n) whole rs
        (fun q hq r hr => ((hW.frames q hq).2 r hr).1) hN]
    refine RunS_drop_freshN hok tt ⟨bt, hbt, hpt⟩ hG.th_soft w _ rfl _
      (fun m => ⟨_, fillReq_this _ _ _ _ _, fun k hk => by rw [HoonMap.get_put, if_neg (by omega)]⟩)
      (fun e he y hy => ?_)
    rcases List.mem_append.1 he with h1 | h1
    · obtain ⟨rd, hrd, hall⟩ := riders_regs h1
      exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 y (hall y hy)
    · exact ((hW.frames e h1).2 y hy).1

/-! ## 2. `+collapse-lazy-atom` in a state with no soft label -/

theorem walkEntsS_lift {f : Nat → Sure LS → CMS TM Unit} {g : Nat → Sure LS → CM TM Unit}
    (hf : ∀ o sur (s : GenSf TM), (∀ l, HoonMap.get s.sofp l = none) → f o sur s = liftS (g o sur) s) :
    ∀ (es : List (LazyEnt LS)) (s : GenSf TM), (∀ l, HoonMap.get s.sofp l = none) →
      walkEntsS f es s = liftS (walkEnts g es) s
  | [], _, _ => rfl
  | e :: rest, s, hs => by
    simp only [walkEntsS, walkEnts]
    exact liftP_bind (hf e.o e.sure) (fun _ s hs => walkEntsS_lift hf rest s hs) s hs

/-- At a block that is no soft label the gate of `+collapse-lazy-atom` reading `sofp.gen` is the plain gate. -/
theorem collapseGateS_lift (r o oLaz : Nat) (sur : Sure LS) (s : GenSf TM)
    (hs : ∀ l, HoonMap.get s.sofp l = none) :
    collapseGateS r o oLaz sur s = liftS (collapseGate r o oLaz sur) s := by
  have h1 : ∀ s : GenSf TM, (∀ l, HoonMap.get s.sofp l = none) → sofpGet oLaz s = some (Option.none, s) := by
    intro s hs
    show some (HoonMap.get s.sofp oLaz, s) = _
    rw [hs oLaz]
  unfold collapseGateS collapseGate
  rw [cms_bind_some _ (h1 s hs)]
  refine (cms_bind_some _ (show softLookA Option.none sur.lok s = some ((), s) from rfl)).trans ?_
  refine liftP_bind (fun _ _ => rfl) (fun ⟨ned, lop⟩ s hs => ?_) s hs
  dsimp only
  by_cases hn : ned = Need.none
  · rw [if_pos hn, if_pos hn]; rfl
  · rw [if_neg hn, if_neg hn]
    refine liftP_bind (fun _ _ => rfl) (fun _ s hs => ?_) s hs
    cases ned with
    | none => exact absurd rfl hn
    | this r' =>
      dsimp only
      by_cases e : r = r'
      · rw [if_pos e, if_pos e]; rfl
      · rw [if_neg e, if_neg e]
    | lax g r' h t =>
      dsimp only
      by_cases e : r = r'
      · rw [if_pos e, if_pos e]; rfl
      · rw [if_neg e, if_neg e]
    | pair a b =>
      dsimp only
      refine liftP_bind (fun _ _ => rfl) (fun src s hs => ?_) s hs
      unfold crashNeedS
      rw [cms_bind_some _ (h1 s hs)]
    | both a b c =>
      dsimp only
      refine liftP_bind (fun _ _ => rfl) (fun src s hs => ?_) s hs
      unfold crashNeedS
      rw [cms_bind_some _ (h1 s hs)]

/-- **`+collapse-lazy-atom` reading `sofp.gen` is `+collapse-lazy-atom` without it, in a state with no soft
label.** -/
theorem collapseLS_lift (nex : NextL LS) (s : GenSf TM) (hs : ∀ l, HoonMap.get s.sofp l = none) :
    collapseLazyAtomLS nex s = liftS (collapseLazyAtomL nex) s := by
  unfold collapseLazyAtomLS collapseLazyAtomL
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha, if_pos ha]; rfl
  · rw [if_neg ha, if_neg ha]
    cases hn : noneEquivalentL nex.laz with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine liftP_bind (fun _ _ => rfl) (fun ⟨nedSure, lop⟩ s hs => ?_) s hs
      refine liftP_bind (fun _ _ => rfl) (fun _ s hs => ?_) s hs
      refine liftP_bind (fun _ _ => rfl) (fun ⟨r, there⟩ s hs => ?_) s hs
      dsimp only
      have eL : ∀ (F : GenSf TM → CMS TM (Option (Nat × Nat))), (get >>= F) s = F s s := fun _ => rfl
      have eR : ∀ (G : Gen TM → CM TM (Option (Nat × Nat))), liftS (get >>= G) s = liftS (G s.g) s :=
        fun _ => rfl
      rw [eL, eR]
      by_cases hd : s.g.drop = true
      · rw [if_pos hd, if_pos hd]; rfl
      · rw [if_neg hd, if_neg hd]
        refine liftP_bind (g := fun _ => pure (some (r, there))) (fun s hs => ?_) (fun _ _ _ => rfl) s hs
        unfold walkLazyS walkLazy
        exact liftP_bind (collapseGateS_lift r there there _)
          (fun _ s hs => walkEntsS_lift (fun o sur s hs => collapseGateS_lift r there o sur s hs) _ s hs) s hs

/-- With no soft call open no block is a soft label. -/
theorem sofp_none_of {s : GenSf TM} (hok : StOK s) (h : SoftNone s) : ∀ l, HoonMap.get s.sofp l = none := by
  intro l
  cases hp : HoonMap.get s.sofp l with
  | none => rfl
  | some p =>
    have := hok.sofp _ p hp
    rw [h p.o] at this; cases this

/-- `+collapse-lazy-atom` at `mono` `&`, from a state with no soft call open, is the one that reads
`sofp.gen`. -/
theorem collapse_of_lift {nex : NextL LS} {s s' : GenSf TM} {a : Option (Nat × Nat)} (hok : StOK s)
    (hs : SoftNone s) (h : liftS (collapseLazyAtomL nex) s = some (a, s')) :
    collapseLazyAtomLS nex s = some (a, s') := by
  rw [collapseLS_lift nex s (sofp_none_of hok hs)]; exact h

/-! ## 3. `[%4 p]` toward a goal with a need -/

set_option maxHeartbeats 1600000 in
/-- **The block `[~ [%inc arg pro]~ %hop t]`**, `arg` new and `pro` a register that no rider names: with a cell
in `arg` it crashes with the trace of the entry; with the atom `a` it is the run from `t` with `a+1` in `pro`. -/
theorem inc_hop_run {s1 : GenSf TM} (hok : StOK s1) (pro t : Nat) (bt : Blob)
    (hbt : HoonMap.get (unpM s1.g) t = some bt) (hpt : bt.par = []) (hst : HoonMap.get s1.soft t = none)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    (w : World σ) (v : Noun) (f1 : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA : RidersApart rs)
    (hap : ∀ r ∈ rs, pro ∉ flattenNeed r.1.sure.ned) :
    RunS w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
        (about v s1.g.bo (ofSure (lazyReg s1.g.re)) f1 ++ riders s1.g.bo rs) =
      match v with
      | Noun.cell _ _ => some (Tone.two w.trace)
      | Noun.atom a =>
        RunS w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ :: riders t rs) := by
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s1.g.cond pro = pro := unproxy_fix hpc
  have hb : HoonMap.get (unpM (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩).g) s1.g.bo =
      some ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩ := by
    rw [get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (⟨[], [Pole.inc (unproxy s1.g.cond s1.g.re)
      (unproxy s1.g.cond pro)], Termin.hop (jmp0 t)⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1]
  have hfr : ∀ x, x < s1.g.bo →
      HoonMap.get (unpM (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩).g) x =
        HoonMap.get (unpM s1.g) x := by
    intro x hx
    rw [get_unpM_emitS]
    show (if x = s1.g.bo then _ else _) = _
    rw [if_neg (Nat.ne_of_lt hx)]; rfl
  have hsoB : HoonMap.get (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩).soft s1.g.bo =
      none := hok.soft_none (Nat.le_refl _)
  have hfq : ∀ m, fillReq m ⟨s1.g.bo, lazyReg s1.g.re, v, f1⟩ = some (HoonMap.put m s1.g.re (some v)) :=
    fun m => fillReq_this _ _ _ _ _
  by_cases hD : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false
  · rw [RunS_rider_crashX w s1.g.bo _ hb rfl hsoB _ rs hD]
    cases v with
    | cell a b => rfl
    | atom a => exact (RunS_rider_crashX w t bt hbt hpt hst [_] rs hD).symm
  · have hD' : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr => by
      cases e : hasParts r.1.sure r.2.1 with
      | true => rfl
      | false => exact absurd ⟨r, hr, e⟩ hD
    have hfs : (fills w.store (⟨s1.g.bo, lazyReg s1.g.re, v, f1⟩ :: ridersS s1.g.bo rs)).isSome = true := by
      rw [fills_cons, hfq]
      exact fills_ridersS_isSome s1.g.bo rs _ hD'
    cases hf : fills w.store (⟨s1.g.bo, lazyReg s1.g.re, v, f1⟩ :: ridersS s1.g.bo rs) with
    | none => rw [hf] at hfs; cases hfs
    | some m1 =>
      have hf' : fills (HoonMap.put w.store s1.g.re (some v)) (ridersS s1.g.bo rs) = some m1 := by
        rw [fills_cons, hfq] at hf; exact hf
      have hget : HoonMap.get m1 s1.g.re = some (some v) := zfills_get hN s1.g.bo _ m1 v hf'
      cases v with
      | cell a b =>
        rw [RunS_block w _ _ _ hb hsoB, head_reqs hok w _ _ f1 rs hW hN,
          blockStep_inc_cell _ _ _ _ _ _ _ _ _ m1 _ a b hf hget]
        rfl
      | atom a =>
        show _ = RunS w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ :: riders t rs)
        have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
        have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
        have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
        have eS : ∀ (q0 : Req) (x : Nat), (q0 :: ridersS 0 rs).map (atO x) = atO x q0 :: ridersS x rs := by
          intro q0 x; rw [List.map_cons, ridersS_atO]
        have hf0 : fills w.store ((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) = some m1 := by
          rw [← fills_atO s1.g.bo, eS]; exact hf
        have stepA : RunS w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
              (about (Noun.atom a) s1.g.bo (ofSure (lazyReg s1.g.re)) f1 ++ riders s1.g.bo rs) =
            RunS w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
              ((⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
          rw [about_eq, entries_ofSure]
          refine RunS_reqEq w _ ((ReqEq.refl [⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩]).append
            (riders_split _ rs hRA)) ?_
          rw [labs_sofp (s' := emitS (reS s1) _) (s := s1) rfl, labs_sofp (s' := emitS (reS s1) _) (s := s1) rfl]
          show labs s1 ([_] ++ riders s1.g.bo rs) = labs s1 ([_] ++ (ridersS s1.g.bo rs ++ ridersE rs))
          rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
          rfl
        have stepB : RunS w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
              ((⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) =
            RunS w s1 ⟨[], t⟩ ((((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) ++
              [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ : Req)]).map (atO t) ++ ridersE rs) := by
          have := RunS_viaB_at hok hfr rfl rfl rfl _ hb t bt hbt hpt w
            ((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs)
            (((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) ++
              [⟨0, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩]) (ridersE rs) hEl hFl
            (HoonMap.put m1 pro (some (A (a + 1))))
            (by
              rw [eS]
              show blockStep w.O (A 0) _ (⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩ :: ridersS s1.g.bo rs)
                w.st w.store w.trace ⟨[], s1.g.bo⟩ = _
              rw [blockStep_inc_atom _ _ _ _ _ _ _ _ _ m1 _ a hf hget]
              simp [finStep, jmp0])
            (by
              rw [fills_append, hf0]
              show fills m1 [_] = _
              rw [fills_cons, fillReq_this]; rfl)
          rw [eS] at this
          exact this
        rw [stepA, stepB]
        refine RunS_agreeQ_riders hok t ⟨bt, hbt, hpt⟩ hst w _
          ⟨t, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ rs hW hN hRA (fun x hx => ?_) rfl ?_
        · obtain ⟨x0, _, rfl⟩ := List.mem_map.1 hx; rfl
        · obtain ⟨m0, hm0, e1⟩ := fills_head_riders hN s1.g.bo w.store m1 s1.g.re (Nat.le_refl _) _ hf'
          have eL : fills w.store (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ :: ridersS t rs) =
              some (HoonMap.put m0 pro (some (A (a + 1)))) := by
            rw [fills_cons, fillReq_this]
            show fills (HoonMap.put w.store pro (some (A (a + 1)))) (ridersS t rs) = _
            rw [fills_put pro _ (ridersS t rs) w.store (fun q hq hin => by
              simp only [ridersS, List.mem_map] at hq
              obtain ⟨rd, hrd, rfl⟩ := hq
              exact hap rd hrd hin), fills_ridersS t s1.g.bo, hm0]
            rfl
          have eR : fills w.store ((((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) ++
              [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ : Req)]).map (atO t)) =
              some (HoonMap.put m1 pro (some (A (a + 1)))) := by
            rw [fills_atO, fills_append, hf0]
            show fills m1 [_] = _
            rw [fills_cons, fillReq_this]; rfl
          rw [eL, eR, e1]
          intro k hk
          rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
          by_cases hkp : k = pro
          · rw [if_pos hkp, if_pos hkp]
          · rw [if_neg hkp, if_neg hkp, if_neg (by omega)]

set_option maxHeartbeats 1600000 in
/-- **`[%4 p]` toward a goal with a need** (Hoon lines 4149 to 4160), after the step that made the one register
`pro` at the block `t` of the goal's need (`+collapse-lazy-atom`, or a new register for a need that asks
nothing): the block `[~ [%inc arg pro]~ %hop t]` and `p` toward `arg` at it.  From the law of `p` toward
`%next`. -/
theorem four_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p)
    (region : List Nat) {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} (pro t : Nat)
    (P1 : PostN sa s1 laz th region ⟨ofSure ⟨Need.this pro, HoonSet.empty⟩, jmp0 t⟩) (hp1 : pre s1)
    (R1 : ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) →
      RunS w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A n, whole⟩ :: riders t rs) =
        KS w sa (CGoalL.next laz th) (A n) whole rs)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) region
      (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqN env code sup (Nomm.n4 p) laz th sa sb nex ∧
      Ents E sb nex.laz := by
  have hok1 := P1.ok
  have G1 := P1.goalN
  obtain ⟨bt, hbt, hpt⟩ := G1.th_blk
  have hbt : HoonMap.get (unpM s1.g) t = some bt := hbt
  have hst : HoonMap.get s1.soft t = none := G1.th_soft
  have ht : t < s1.g.bo := unpM_lt hok1 (by rw [hbt]; rfl)
  have hpm : pro ∈ lazyRegs (ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure LS)) := by
    rw [lazyRegs_ofSure]; simp [flattenNeed]
  have hpro : pro < s1.g.re := G1.regs pro hpm
  have hpc : HoonMap.get s1.g.cond pro = none := G1.ncond pro hpm
  have X0 : CallExt s1 (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) region := by
    refine ((CallExt.refl hok1 region).re).emit _ ?_ ?_ ?_ ?_
    · intro x hx
      simp [finTargets, jmp0] at hx
      rw [hx]; exact ht
    · intro x hx
      simp [Opt.blockDefs, Opt.aliasDst] at hx
      show x < s1.g.re + 1
      omega
    · intro x hx
      simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      show x < s1.g.re + 1
      omega
    · intro x hx
      simp [finTargets, jmp0] at hx
      rw [hx]; exact hst
  have Pq : PostN s1 (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩)
      (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 t) region ⟨ofSure (lazyReg s1.g.re), jmp0 s1.g.bo⟩ :=
    X0.postN hok1 _ _ s1.g.re s1.g.bo (Nat.le_refl _) (by show s1.g.re < s1.g.re + 1; omega)
      (cond_none_of_ge hok1 (Nat.le_refl _)) (Nat.le_refl _)
      ⟨_, (by rw [get_unpM_emitS]; exact if_pos rfl), rfl⟩ (hok1.soft_none (Nat.le_refl _))
      (Jmps.emitOf (sa := s1) (s := reS s1) rfl rfl (Nat.le_refl _) _ (fun x hx => by
        simp [finTargets, jmp0] at hx; exact Or.inr hx))
      (Defs.emitOf (sa := s1) (s := reS s1) hok1 rfl rfl rfl _ (fun d hd => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        exact Or.inr ⟨by rw [hd]; exact hpc, by rw [hd]; exact hpm⟩))
      (NoDef.emitOf (sa := s1) (s := reS s1) hok1 (Nat.le_refl _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]; omega))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_next env code rp p hp region s1.g.re s1.g.bo (P1.then Pq)
    (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hFp := hF.four
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
  have hn2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n4 p) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun x =>
        match x with
        | Noun.cell _ _ => some (Tone.two w.trace)
        | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n4 p) with
      | some (Tone.zero u) => KS w sa (CGoalL.next laz th) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | one x => exact hpE
    | two x => exact hpE
    | zero v =>
      refine hpE.trans ?_
      have hW1 : WOld w s1 (rs.map (·.1)) := (WOld.post P1 hW).tail
      have hN1 : NeedsOK s1 (rs.map (·.1)) :=
        fun l hl => ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) P1.re_le,
          fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) P1.bo_le⟩
      have hap : ∀ r ∈ rs, pro ∉ flattenNeed r.1.sure.ned := fun r hr hin => by
        have hx' : pro ∈ lazyRegs r.1 := mem_lazyRegs.2 (Or.inl hin)
        have a := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 pro hx'
        rcases (P1.regs pro hpm).1 with h1 | h1
        · omega
        · exact (List.pairwise_cons.1 hRA).1 r hr pro h1 hx'
      have hrun := inc_hop_run hok1 pro t bt hbt hpt hst hpro hpc w v f1 rs hW1 hN1
        (List.pairwise_cons.1 hRA).2 hap
      cases v with
      | atom a => exact congrArg RunSpec.blur (hrun.trans (R1 w (a + 1) rs hW hN hRA hLA))
      | cell a b => exact congrArg RunSpec.blur hrun

/-- **(RUN) for `[%4 p]` toward every goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open:
from the law of `p` toward `%next`.  The half `next` of the law of `[%4 p]`. -/
theorem four_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNG (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p) :
    RunLawNG (Ents E) AnySoft (runLCS2 env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
  intro laz th region sa sb nex h hps hok hG _ hst
  rw [runLCS2] at h
  obtain ⟨a, s1, h1, h⟩ := bind_some h
  cases a with
  | some x =>
    obtain ⟨r, o⟩ := x
    obtain ⟨⟨pro, th'⟩, s1', h2, h⟩ := bind_some h
    have h2' : some ((r, o), s1) = some ((pro, th'), s1') := h2
    cases h2'
    obtain ⟨arg, s3, h3, h⟩ := bind_some h
    cases (re_eq s1).symm.trans h3
    obtain ⟨oc, s4, h4, h⟩ := bind_some h
    obtain ⟨P1, R1⟩ := collapse_stepS region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
    cases (emit_eq (reS s1) _ P1.ok.nodrop).symm.trans h4
    exact four_next env code PreOK.any _ p hp region r o P1 trivial R1 h
  | none =>
    obtain ⟨e1, hn⟩ := collapseS_none h1
    rw [e1] at h
    obtain ⟨⟨pro, th'⟩, s1', h2, h⟩ := bind_some h
    have h2 : (liftS re >>= fun r => (if th.args = [] then pure (r, th.there) else fun _ => Option.none :
        CMS TM (Nat × Nat))) sa = some ((pro, th'), s1') := h2
    obtain ⟨r0, s2, h21, h2⟩ := bind_some h2
    cases (re_eq sa).symm.trans h21
    rw [if_pos hG.th_args] at h2
    have h2' : some ((sa.g.re, th.there), reS sa) = some ((pro, th'), s1') := h2
    cases h2'
    obtain ⟨arg, s3, h3, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h3
    obtain ⟨oc, s4, h4, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h4
    obtain ⟨P1, R1⟩ := none_stepN region hok hG hst hn
    exact four_next env code PreOK.any _ p hp region sa.g.re th.there P1 trivial R1 h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem four_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNG (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawNG (Ents E) SoftNone (runH env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
  intro laz th region sa sb nex h hps hok hG _ hst
  have h : liftS (runLCHR env snd true sup (Nomm.n4 p) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨a, s1, h1, h⟩ := liftS_bind_some h
  have hso1 : s1.soft = sa.soft := by
    obtain ⟨g', _, e⟩ := liftS_some h1
    rw [e]
  have h1 := collapse_of_lift hok hps h1
  cases a with
  | some x =>
    obtain ⟨r, o⟩ := x
    obtain ⟨⟨pro, th'⟩, s1', h2, h⟩ := liftS_bind_some h
    have h2' : some ((r, o), s1) = some ((pro, th'), s1') := h2
    cases h2'
    obtain ⟨arg, s3, h3, h⟩ := liftS_bind_some h
    cases (re_eq s1).symm.trans h3
    obtain ⟨oc, s4, h4, h⟩ := liftS_bind_some h
    obtain ⟨P1, R1⟩ := collapse_stepS region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
    cases (emit_eq (reS s1) _ P1.ok.nodrop).symm.trans h4
    exact four_next env code PreOK.none (runH env snd sup p) p hp region r o P1
      (PreOK.none.same hso1 hps) R1 h
  | none =>
    obtain ⟨e1, hn⟩ := collapseS_none h1
    rw [e1] at h
    obtain ⟨⟨pro, th'⟩, s1', h2, h⟩ := liftS_bind_some h
    have h2 : liftS (re >>= fun r => (if th.args = [] then pure (r, th.there) else fun _ => Option.none :
        CM TM (Nat × Nat))) sa = some ((pro, th'), s1') := h2
    obtain ⟨r0, s2, h21, h2⟩ := liftS_bind_some h2
    cases (re_eq sa).symm.trans h21
    rw [if_pos hG.th_args] at h2
    have h2' : some ((sa.g.re, th.there), reS sa) = some ((pro, th'), s1') := h2
    cases h2'
    obtain ⟨arg, s3, h3, h⟩ := liftS_bind_some h
    cases (re_eq (reS sa)).symm.trans h3
    obtain ⟨oc, s4, h4, h⟩ := liftS_bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h4
    obtain ⟨P1, R1⟩ := none_stepN region hok hG hst hn
    exact four_next env code PreOK.none (runH env snd sup p) p hp region sa.g.re th.there P1
      (PreOK.none.same (s := sa) rfl hps) R1 h

/-! ## 4. `[%3 p]` toward a goal with a need -/

/-- **The blocks of `+forl` and then one block without a body** (in a state `s2` that has the blocks of
`+forl`): no jump to an old block but to `o`, no write of an old register but of `r`, no write of a register
above the two of `+forl`. -/
theorem forl_fin_facts {s : GenSf TM} (hok : StOK s) (r o : Nat) (hr : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none) (s2 : GenSf TM) (hg : s2.g.blocks = (forlS s r o).g.blocks)
    (hc : s2.g.cond = s.g.cond) (hso : s2.soft = s.soft) (fin : Termin)
    (hfT : ∀ t ∈ finTargets fin, s.g.bo ≤ t) :
    Jmps s (emitS s2 ⟨[], [], fin⟩) (fun t => t = o) ∧
    Defs s (emitS s2 ⟨[], [], fin⟩)
      (fun x => x ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS))) ∧
    ∀ y, s.g.re + 2 ≤ y → NoDef (emitS s2 ⟨[], [], fin⟩) y := by
  have key : ∀ x, NoDef s x → x ≠ r → x ≠ s.g.re → x ≠ s.g.re + 1 → NoDef (emitS s2 ⟨[], [], fin⟩) x := by
    intro x h h1 h2 h3
    have a1 : NoDef (reS (reS s)) x := h.same rfl rfl rfl
    have a2 := a1.emit ⟨[r], [], Termin.hop (jmp0 o)⟩ (fun d hd e => by
      simp [Opt.blockDefs] at hd
      have e' : unproxy s.g.cond d = x := e
      rw [hd, unproxy_fix hrc] at e'; exact h1 e'.symm)
    have a3 := a2.emit ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ (fun d hd e => by
      simp [Opt.blockDefs, Opt.aliasDst] at hd
      have e' : unproxy s.g.cond d = x := e
      rw [hd, unproxy_ge hok (Nat.le_refl _)] at e'; exact h2 e'.symm)
    have a4 := a3.emit ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩
      (fun d hd e => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        have e' : unproxy s.g.cond d = x := e
        rw [hd, unproxy_ge hok (Nat.le_succ _)] at e'; exact h3 e'.symm)
    have a5 : NoDef s2 x := NoDef.same (s := forlS s r o) a4 hg hc hso
    exact a5.emit _ (fun d hd e => by simp [Opt.blockDefs] at hd)
  refine ⟨fun t ht hn h => ?_, fun x hx hn h => key x h (fun e => hn (by
      rw [e, lazyRegs_ofSure]; simp [flattenNeed])) (by omega) (by omega),
    fun y hy => key y (NoDef.of_ge hok (by omega)) (by omega) (by omega) (by omega)⟩
  have a1 : NoJmp (reS (reS s)) t := h.same rfl rfl
  have a2 := a1.emit ⟨[r], [], Termin.hop (jmp0 o)⟩ (fun hm => by
    simp [finTargets, jmp0] at hm; exact hn hm)
  have a3 := a2.emit ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ (fun hm => by
    simp [finTargets] at hm; omega)
  have a4 := a3.emit ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩
    (fun hm => by simp [finTargets] at hm; omega)
  have a5 : NoJmp s2 t := NoJmp.same (s := forlS s r o) a4 hg hso
  exact a5.emit _ (fun hm => by have := hfT t hm; omega)

set_option maxHeartbeats 1600000 in
/-- **The blocks `if0` and `if1` of `+forl` under riders**: the run from `if_i` is the run from `o` with `i`
in `r`, for riders that do not name `r`.  From (FORL), `forl_run`. -/
theorem forl_riders {s1 : GenSf TM} (hok : StOK s1) (r o : Nat) (bt : Blob)
    (hbt : HoonMap.get (unpM s1.g) o = some bt) (hpt : bt.par = []) (hst : HoonMap.get s1.soft o = none)
    (hr : r < s1.g.re) (hrc : HoonMap.get s1.g.cond r = none)
    (w : World σ) (rs : List Rider) (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA : RidersApart rs) (hap : ∀ rd ∈ rs, r ∉ flattenNeed rd.1.sure.ned) :
    RunS w (forlS s1 r o) ⟨[], s1.g.bo + 1⟩ (riders (s1.g.bo + 1) rs) =
        RunS w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A 0, whole⟩ :: riders o rs) ∧
    RunS w (forlS s1 r o) ⟨[], s1.g.bo + 2⟩ (riders (s1.g.bo + 2) rs) =
        RunS w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A 1, whole⟩ :: riders o rs) := by
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have key : ∀ (t x : Nat) (i : Noun), s1.g.bo ≤ t → s1.g.re ≤ x →
      RunS w (forlS s1 r o) ⟨[], t⟩ ((ridersS 0 rs).map (atO t) ++ ridersE rs) =
        RunS w s1 ⟨[], o⟩ ((ridersS 0 rs ++ [(⟨0, ⟨Need.pair (Need.this x) (Need.this r), HoonSet.empty⟩,
          Noun.cell i i, whole⟩ : Req)]).map (atO o) ++ ridersE rs) →
      RunS w (forlS s1 r o) ⟨[], t⟩ (riders t rs) =
        RunS w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, i, whole⟩ :: riders o rs) := by
    intro t x i ht hx hfo
    have n : HoonMap.get (forlS s1 r o).sofp t = none := hok.sofp_none ht
    have e2 : RunS w (forlS s1 r o) ⟨[], t⟩ (riders t rs) =
        RunS w (forlS s1 r o) ⟨[], t⟩ ((ridersS 0 rs).map (atO t) ++ ridersE rs) := by
      rw [ridersS_atO]
      refine RunS_reqEq w _ (riders_split t rs hRA) ?_
      rw [labs_append, labs_ridersS n, labs_riders n, List.nil_append]
    rw [e2, hfo]
    refine RunS_agreeQ_riders hok o ⟨bt, hbt, hpt⟩ hst w _ ⟨o, ⟨Need.this r, HoonSet.empty⟩, i, whole⟩ rs
      hW hN hRA (fun y hy => ?_) rfl ?_
    · obtain ⟨y0, _, rfl⟩ := List.mem_map.1 hy; rfl
    · have eL : fills w.store (⟨o, ⟨Need.this r, HoonSet.empty⟩, i, whole⟩ :: ridersS o rs) =
          (fills w.store (ridersS 0 rs)).map (HoonMap.put · r (some i)) := by
        rw [fills_cons, fillReq_this]
        show fills (HoonMap.put w.store r (some i)) (ridersS o rs) = _
        rw [fills_put r _ (ridersS o rs) w.store (fun q hq hin => by
          simp only [ridersS, List.mem_map] at hq
          obtain ⟨rd, hrd, rfl⟩ := hq
          exact hap rd hrd hin), fills_ridersS o 0]
      have eR : fills w.store ((ridersS 0 rs ++ [(⟨0, ⟨Need.pair (Need.this x) (Need.this r),
            HoonSet.empty⟩, Noun.cell i i, whole⟩ : Req)]).map (atO o)) =
          (fills w.store (ridersS 0 rs)).bind
            (fun m => some (HoonMap.put (HoonMap.put m x (some i)) r (some i))) := by
        rw [fills_atO, fills_append]
        congr 1
      rw [eL, eR]
      cases fills w.store (ridersS 0 rs) with
      | none => trivial
      | some m0 =>
        show Agree s1.g.re (HoonMap.put m0 r (some i)) (HoonMap.put (HoonMap.put m0 x (some i)) r (some i))
        intro k hk
        rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
        by_cases hkr : k = r
        · rw [if_pos hkr, if_pos hkr]
        · rw [if_neg hkr, if_neg hkr, if_neg (by omega)]
  have F := forl_run hok r o bt hbt hpt hst hr hrc w (ridersS 0 rs) (ridersE rs) hEl hFl
  exact ⟨key (s1.g.bo + 1) s1.g.re (A 0) (by omega) (Nat.le_refl _) F.1,
    key (s1.g.bo + 2) (s1.g.re + 1) (A 1) (by omega) (Nat.le_succ _) F.2⟩

/-- (RUN) of `[%3 p]` toward a need that asks nothing is (RUN) of `p` toward it (Hoon line 4124). -/
theorem RunEqN.loob_none {env : CallEnv} {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm}
    {laz : Lazy LS} {th : Jmp} {sa sb : GenSf TM} {nex : NextL LS} (hok : StOK sa) (hG : GoalN sa laz th)
    (hn : noneEquivalentL laz = true) (E : RunEqN env code sup p laz th sa sb nex) :
    RunEqN env code sup (Nomm.n3 p) laz th sa sb nex := by
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
  have hn2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n3 p) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun x => some (Tone.zero (wut x)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := E w subj rs n f hW hN hRA hLA hO hF.three
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  have hpE' : RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
        | some (Tone.zero v) => KS w sa (CGoalL.next laz th) v f1 rs
        | r => r) := hpE
  refine ⟨f1, ?_⟩
  show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n3 p) with
      | some (Tone.zero u) => KS w sa (CGoalL.next laz th) u f1 rs
      | r => r)
  rw [hn2]
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE'
    cases tp with
    | one x => exact hpE'
    | two x => exact hpE'
    | zero v =>
      refine hpE'.trans ?_
      show RunSpec.blur (KS w sa (CGoalL.next laz th) v f1 rs) =
        RunSpec.blur (KS w sa (CGoalL.next laz th) (wut v) f1 rs)
      have K := fun u => KS_none hok hn hG.th_args hG.th_blk hG.th_soft w u f1 rs
        (fun q hq r hr => ((hW.frames q hq).2 r hr).1) hN
      rw [K v, K (wut v)]

set_option maxHeartbeats 1600000 in
/-- **`[%3 p]` toward a goal with a need that asks something** (Hoon lines 4125 to 4132), after the step of
`+collapse-lazy-atom` that made the one register `r` at the block `o`: the blocks of `+forl`, the block
`[~ ~ %clq r' if0 if1]`, and `p` toward `r'` at it.  From the law of `p` toward `%next`. -/
theorem three_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNG (Ents E) pre rp env code sup p)
    (region : List Nat) {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} (r o : Nat)
    (P1 : PostN sa s1 laz th region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩) (hp1 : pre s1)
    (R1 : ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) →
      RunS w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A n, whole⟩ :: riders o rs) =
        KS w sa (CGoalL.next laz th) (A n) whole rs)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (forlS s1 r o).g.re)) (jmp0 (forlS s1 r o).g.bo)) region
      (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re (jmp0 (s1.g.bo + 1))
        (jmp0 (s1.g.bo + 2))⟩) = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqN env code sup (Nomm.n3 p) laz th sa sb nex ∧
      Ents E sb nex.laz := by
  have hok1 := P1.ok
  have G1 := P1.goalN
  obtain ⟨bt, hbt, hpt⟩ := G1.th_blk
  have hbt : HoonMap.get (unpM s1.g) o = some bt := hbt
  have hst : HoonMap.get s1.soft o = none := G1.th_soft
  have ht : o < s1.g.bo := unpM_lt hok1 (by rw [hbt]; rfl)
  have hpm : r ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) := by
    rw [lazyRegs_ofSure]; simp [flattenNeed]
  have hr : r < s1.g.re := G1.regs r hpm
  have hrc : HoonMap.get s1.g.cond r = none := G1.ncond r hpm
  have e2r : (forlS s1 r o).g.re = s1.g.re + 2 := rfl
  have e2b : (forlS s1 r o).g.bo = s1.g.bo + 3 := rfl
  have X12 : CallExt s1 (forlS s1 r o) region := forlS_ext hok1 region r o ht hst hr
  have hok2 := X12.ok
  have X0 : CallExt s1 (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
      (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) region := by
    refine (X12.re).emit _ ?_ ?_ ?_ ?_
    · intro x hx
      simp [finTargets, jmp0] at hx
      show x < (forlS s1 r o).g.bo
      omega
    · intro x hx
      simp [Opt.blockDefs] at hx
    · intro x hx
      simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      show x < (forlS s1 r o).g.re + 1
      omega
    · intro x hx
      simp [finTargets, jmp0] at hx
      rcases hx with rfl | rfl <;> exact hok1.soft_none (by omega)
  have F := forl_fin_facts hok1 r o hr hrc (reS (forlS s1 r o)) rfl rfl rfl
    (Termin.clq (forlS s1 r o).g.re (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2)))
    (fun t ht => by simp [finTargets, jmp0] at ht; omega)
  have Pq : PostN s1 (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
      (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩)
      (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) region
      ⟨ofSure (lazyReg (forlS s1 r o).g.re), jmp0 (forlS s1 r o).g.bo⟩ :=
    X0.postN hok1 _ _ (forlS s1 r o).g.re (forlS s1 r o).g.bo (by omega)
      (by show (forlS s1 r o).g.re < (forlS s1 r o).g.re + 1; omega)
      (cond_none_of_ge hok2 (Nat.le_refl _)) (by omega)
      ⟨_, (by rw [get_unpM_emitS]; exact if_pos rfl), rfl⟩ (hok2.soft_none (Nat.le_refl _))
      F.1 F.2.1 (F.2.2 _ (by omega))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_next env code rp p hp region (forlS s1 r o).g.re (forlS s1 r o).g.bo
    (P1.then Pq) (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hFp := hF.three
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
  have hn2 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n3 p) =
      tbind (nommF libT (A 0) code n w.trace subj p) fun x => some (Tone.zero (wut x)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n3 p) with
      | some (Tone.zero u) => KS w sa (CGoalL.next laz th) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommF libT (A 0) code n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | one x => exact hpE
    | two x => exact hpE
    | zero v =>
      refine hpE.trans ?_
      have hW1 : WOld w s1 (rs.map (·.1)) := (WOld.post P1 hW).tail
      have hN1 : NeedsOK s1 (rs.map (·.1)) :=
        fun l hl => ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) P1.re_le,
          fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) P1.bo_le⟩
      have hRA1 : RidersApart rs := (List.pairwise_cons.1 hRA).2
      have hW2 : WOld w (forlS s1 r o) (rs.map (·.1)) :=
        ⟨fun k x hk => by have := hW1.store k x hk; omega, fun q hq => by
          obtain ⟨a, b⟩ := hW1.frames q hq
          exact ⟨by omega, fun y hy => ⟨by have := (b y hy).1; omega, (b y hy).2⟩⟩⟩
      have hN2 : NeedsOK (forlS s1 r o) (rs.map (·.1)) :=
        fun l hl => ⟨fun y hy => by have := (hN1 l hl).1 y hy; omega,
          fun e he => by have := (hN1 l hl).2 e he; omega⟩
      have hap : ∀ rd ∈ rs, r ∉ flattenNeed rd.1.sure.ned := fun rd hrd hin => by
        have hx' : r ∈ lazyRegs rd.1 := mem_lazyRegs.2 (Or.inl hin)
        have a := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r hx'
        rcases (P1.regs r hpm).1 with h1 | h1
        · omega
        · exact (List.pairwise_cons.1 hRA).1 rd hrd r h1 hx'
      have FR := forl_riders hok1 r o bt hbt hpt hst hr hrc w rs hW1 hN1 hRA1 hap
      have hZ : ZSure 1 (forlS s1 r o).g.re (lazyReg (forlS s1 r o).g.re) := Or.inl ⟨rfl, rfl⟩
      have hu0 : unproxy (forlS s1 r o).g.cond (forlS s1 r o).g.re = (forlS s1 r o).g.re :=
        unproxy_fix (cond_none_of_ge hok2 (Nat.le_refl _))
      have hb3 : HoonMap.get (unpM (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
          (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩).g) (forlS s1 r o).g.bo =
          some ⟨[], [], Termin.clq (forlS s1 r o).g.re (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩ := by
        rw [get_unpM_emitS]
        show (if (forlS s1 r o).g.bo = (forlS s1 r o).g.bo then some (⟨[], [],
          Termin.clq (unproxy (forlS s1 r o).g.cond (forlS s1 r o).g.re) (jmp0 (s1.g.bo + 1))
            (jmp0 (s1.g.bo + 2))⟩ : Blob) else _) = _
        rw [if_pos rfl, hu0]
      have hfr3 : ∀ x, x < (forlS s1 r o).g.bo →
          HoonMap.get (unpM (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
            (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩).g) x = HoonMap.get (unpM (forlS s1 r o).g) x := by
        intro x hx
        rw [get_unpM_emitS]
        show (if x = (forlS s1 r o).g.bo then _ else _) = _
        rw [if_neg (Nat.ne_of_lt hx)]; rfl
      obtain ⟨_, hbz, hbo⟩ := forlS_blk hok1 r o hrc
      show RunSpec.blur (RunS w (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
          (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) ⟨[], (forlS s1 r o).g.bo⟩
          (about v (forlS s1 r o).g.bo (ofSure (lazyReg (forlS s1 r o).g.re)) f1 ++
            riders (forlS s1 r o).g.bo rs)) =
        RunSpec.blur (KS w sa (CGoalL.next laz th) (wut v) whole rs)
      congr 1
      cases v with
      | atom a =>
        exact (zero_via_run hok2 hZ hfr3 rfl rfl rfl _ hb3 (s1.g.bo + 2) _ hbo rfl
          (hok1.soft_none (by omega)) w (Noun.atom a) (Noun.atom a) (slot?_one _) f1 rs hW2 hN2 hRA1
          (fun m2 h1 => by simp [finStep, read, h1, jmp0])).trans (FR.2.trans (R1 w 1 rs hW hN hRA hLA))
      | cell a b =>
        exact (zero_via_run hok2 hZ hfr3 rfl rfl rfl _ hb3 (s1.g.bo + 1) _ hbz rfl
          (hok1.soft_none (by omega)) w (Noun.cell a b) (Noun.cell a b) (slot?_one _) f1 rs hW2 hN2 hRA1
          (fun m2 h1 => by simp [finStep, read, h1, jmp0])).trans (FR.1.trans (R1 w 0 rs hW hN hRA hLA))

/-- **(RUN) for `[%3 p]` toward every goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open:
from the law of `p` toward `%next`.  The half `next` of the law of `[%3 p]`. -/
theorem three_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNG (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p) :
    RunLawNG (Ents E) AnySoft (runLCS2 env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) := by
  intro laz th region sa sb nex h hps hok hG hE hst
  rw [runLCS2] at h
  by_cases hn : noneEquivalentL laz = true
  · rw [if_pos hn] at h
    obtain ⟨hpb, PP, EE, gb⟩ := hp laz th region sa sb nex h hps hok hG hE hst
    exact ⟨hpb, PP, EE.loob_none hok hG hn, gb⟩
  · rw [if_neg hn] at h
    obtain ⟨a, s1, h1, h⟩ := bind_some h
    cases a with
    | none =>
      have h' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, sb) := h
      cases h'
    | some x =>
      obtain ⟨r, o⟩ := x
      obtain ⟨P1, R1⟩ := collapse_stepS region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
      obtain ⟨⟨z, o'⟩, s2, h2, h⟩ := bind_some h
      obtain ⟨e1, e2⟩ := forl_some P1.ok h2
      cases e1
      subst e2
      obtain ⟨r', s3, h3, h⟩ := bind_some h
      cases (re_eq (forlS s1 r o)).symm.trans h3
      obtain ⟨oc, s4, h4, h⟩ := bind_some h
      cases (emit_eq (reS (forlS s1 r o)) _ P1.ok.nodrop).symm.trans h4
      exact three_next env code PreOK.any _ p hp region r o P1 trivial R1 h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem three_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNG (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawNG (Ents E) SoftNone (runH env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) := by
  intro laz th region sa sb nex h hps hok hG hE hst
  have h : liftS (runLCHR env snd true sup (Nomm.n3 p) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  by_cases hn : noneEquivalentL laz = true
  · rw [if_pos hn] at h
    obtain ⟨hpb, PP, EE, gb⟩ := hp laz th region sa sb nex h hps hok hG hE hst
    exact ⟨hpb, PP, EE.loob_none hok hG hn, gb⟩
  · rw [if_neg hn] at h
    obtain ⟨a, s1, h1, h⟩ := liftS_bind_some h
    have hso1 : s1.soft = sa.soft := by
      obtain ⟨g', _, e⟩ := liftS_some h1
      rw [e]
    have h1 := collapse_of_lift hok hps h1
    cases a with
    | none =>
      have h' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, sb) := h
      cases h'
    | some x =>
      obtain ⟨r, o⟩ := x
      obtain ⟨P1, R1⟩ := collapse_stepS region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
      obtain ⟨⟨z, o'⟩, s2, h2, h⟩ := liftS_bind_some h
      obtain ⟨e1, e2⟩ := forl_some P1.ok h2
      cases e1
      subst e2
      obtain ⟨r', s3, h3, h⟩ := liftS_bind_some h
      cases (re_eq (forlS s1 r o)).symm.trans h3
      obtain ⟨oc, s4, h4, h⟩ := liftS_bind_some h
      cases (emit_eq (reS (forlS s1 r o)) _ P1.ok.nodrop).symm.trans h4
      exact three_next env code PreOK.none (runH env snd sup p) p hp region r o P1
        (PreOK.none.same hso1 hps) R1 h

/-! ## 6. The laws of `[%3 p]` and `[%4 p]` -/

/-- **The law of `[%3 p]` from the law of `p`, `mono` `|`** (`runLCS2`), whatever soft calls are open, in every
class of needs. -/
theorem law_three (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : Law (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p) :
    Law (Ents E) AnySoft (runLCS2 env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) :=
  ⟨three_flatS env snd code sup p hp.next, three_nextS env snd code sup p hp.next⟩

/-- **The law of `[%3 p]` from the law of `p`, `mono` `&`** (`runH`). -/
theorem law_three_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : Law (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    Law (Ents E) SoftNone (runH env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) :=
  ⟨three_flatH env snd code sup p hp.next, three_nextH env snd code sup p hp.next⟩

/-- **The law of `[%4 p]` from the law of `p`, `mono` `|`** (`runLCS2`), whatever soft calls are open, in every
class of needs. -/
theorem law_four (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : Law (Ents E) AnySoft (runLCS2 env snd sup p) env code sup p) :
    Law (Ents E) AnySoft (runLCS2 env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) :=
  ⟨four_flatS env snd code sup p hp.next, four_nextS env snd code sup p hp.next⟩

/-- **The law of `[%4 p]` from the law of `p`, `mono` `&`** (`runH`). -/
theorem law_four_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : Law (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    Law (Ents E) SoftNone (runH env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) :=
  ⟨four_flatH env snd code sup p hp.next, four_nextH env snd code sup p hp.next⟩

end Formalization.SkaModel.RunSpec
