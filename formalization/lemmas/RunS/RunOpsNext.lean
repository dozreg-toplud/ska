import lemmas.RunS.RunCollapseLaw
import lemmas.RunS.RunForl
import lemmas.RunS.RunMono
import lemmas.RunS.RunSixSoft
import lemmas.RunS.RunHintStep
import lemmas.RunS.RunDirect
import lemmas.RunS.RunConsLaw
import lemmas.RunS.RunVwComb
import lemmas.RunS.RunFrontVForl
import lemmas.RunS.RunCallVw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. Shared steps -/

/-- A world old for a list of needs is old for its tail. -/
theorem WOld.tail {w : World σ} {s : GenSf TM} {l : Lazy LS} {ls : List (Lazy LS)} (h : WOld w s (l :: ls)) :
    WOld w s ls :=
  ⟨h.store, fun q hq => ⟨(h.frames q hq).1, fun r hr => ⟨((h.frames q hq).2 r hr).1,
    fun l' hl => ((h.frames q hq).2 r hr).2 l' (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩

/-- **A state that only adds blocks and registers, with the need of a new register at a new block, is what a
call toward a goal with a sure need hands back** (`CallExt.post` of `RunInc.lean` toward a need). -/
theorem CallExt.postN {s1 s3 : GenSf TM} {region : List Nat} (X : CallExt s1 s3 region) (hok1 : StOK s1)
    (surG : Sure LS) (thG : Jmp)
    (rA ob : Nat) (hA1 : s1.g.re ≤ rA) (hA3 : rA < s3.g.re) (hAc : HoonMap.get s3.g.cond rA = none)
    (hob : s1.g.bo ≤ ob) (hblk : ∃ b, HoonMap.get (unpM s3.g) ob = some b ∧ b.par = [])
    (hsoft : HoonMap.get s3.soft ob = none) (hcl : CelLab s3 ob) (hJ : Jmps s1 s3 (fun t => t = thG.there))
    (hD : Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG))) (hO : NoDef s3 rA) (hNJ : NoJmp s3 ob)
    (hOw : Own s3 ob) (hEJ : EJ s1.g.bo s1 s3 (fun t => t = thG.there))
    (hB : SoftTop s1 → BornP s1.g.bo s3 ob) (hC : SoftTop s1 → ChainN s1.g.bo s3)
    (hF : FamP s1 s3 (ofSure surG) (ofSure (lazyReg rA)))
    (hNm : Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG))
      (fun o => ∃ q ∈ entries (A 0) (ofSure surG) whole, q.o = o))
    (hV : Total.VwTodo → Total.VwN s1 s3 (ofSure surG) thG ⟨ofSure (lazyReg rA), jmp0 ob⟩) :
    PostN s1 s3 (ofSure surG) thG region ⟨ofSure (lazyReg rA), jmp0 ob⟩ where
  shape := X.shape
  celKeep := X.celKeep
  parKeep := X.parKeep
  entReg := EntReg.ofSure _ _ _
  celG := CelG.ofSure _ hcl
  names := hNm
  fam := hF
  edges := fun _ => hEJ
  born := hB
  chain := hC
  ok := X.ok
  th_nojmp := fun _ => hNJ
  own := ⟨X.owns, fun _ => hOw, OwnG.ofSureNoLax _ _ rfl⟩
  bo_le := X.bo_le
  re_le := X.re_le
  frame := fun o ho _ _ _ => X.frame o ho
  soft_keys := fun o ho h => by rw [X.soft_old o ho]; exact h
  soft_old := fun o ho _ => X.soft_old o ho
  sofp_old := fun l hl _ => X.sofp_old l hl
  cond_old := X.cond_old
  keep := fun o b hb => ⟨b, by rw [X.frame o (unpM_lt hok1 (by rw [hb]; rfl))]; exact hb, rfl⟩
  vw := fun _ hT _ _ => hV hT
  front := fun o b _ hb _ => front_of_eq (X.frame o (unpM_lt hok1 (by rw [hb]; rfl))) hb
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
  normB := ⟨trivial, fun e he => by cases he⟩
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
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {sa s3 sb : GenSf TM} {laz : Lazy LS} {th : Jmp}
    (rA ob : Nat) (Pq : PostN sa s3 laz th region ⟨ofSure (lazyReg rA), jmp0 ob⟩) (hp3 : pre s3)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) region s3 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup p subj →
      (∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true) →
      (nommA libT gul ans n w.trace subj p).isSome = true →
      ∃ f1, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero v) => KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg rA)) (jmp0 ob)) v f1 rs
          | r => r) := by
  obtain ⟨hpb, Pp, Ep, gb⟩ := hp _ _ region _ sb nex h hp3 Pq.ok Pq.goalN (Ents.ofSure E _ _)
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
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
    RunS (gul := gul) w s ⟨[], t⟩ (X ++ riders t rs) = some (Tone.two w.trace) := by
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
    RunS (gul := gul) w s (jmp0 t) (Q' ++ ridersE rs) = RunS (gul := gul) w s (jmp0 t) (q :: riders t rs) := by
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
    (hkeys : KeysOK laz) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q)
    (hnE : ∀ e ∈ laz.ents, NormT e.sure.ned) :
    PostN s s1 laz th region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ ∧ RecK s s1 ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A n, whole⟩ :: riders o rs) =
        KS (gul := gul) w s (CGoalL.next laz th) (A n) whole rs := by
  obtain ⟨ta, tt⟩ := th
  have hta : ta = [] := hG.th_args
  subst hta
  obtain ⟨P, hK, R⟩ := collapse_lawS (gul := gul) s laz tt r o s1 region h hok hG hkeys hsh hnE
  refine ⟨P, hK, fun w n rs hW hN hRA hLA => ?_⟩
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
      RunS (gul := gul) w (reS s) (jmp0 th.there)
          (⟨th.there, ⟨Need.this s.g.re, HoonSet.empty⟩, A n, whole⟩ :: riders th.there rs) =
        KS (gul := gul) w s (CGoalL.next laz th) (A n) whole rs := by
  obtain ⟨ta, tt⟩ := th
  have hta : ta = [] := hG.th_args
  subst hta
  have P0 : PostN s (reS s) laz ⟨[], tt⟩ region ⟨laz, ⟨[], tt⟩⟩ :=
    PostN.same region (StOK_re hok) hG hst rfl (Nat.le_succ _) (fun _ => rfl) rfl rfl rfl rfl
  refine ⟨?_, ?_⟩
  · exact
      { ok := P0.ok
        shape := P0.shape
        celKeep := P0.celKeep
        parKeep := P0.parKeep
        entReg := EntReg.ofSure _ _ _
        celG := CelG.ofSure _ P0.celG.thC
        th_nojmp := P0.th_nojmp
        own := hG.ownP hok (OwnAll.sameF rfl (BFr.of_all (fun _ => rfl))) (Or.inr rfl) (fun _ _ => rfl) (fun q hq => by cases hq)
        bo_le := P0.bo_le
        re_le := P0.re_le
        frame := P0.frame
        soft_keys := P0.soft_keys
        soft_old := P0.soft_old
        sofp_old := P0.sofp_old
        cond_old := P0.cond_old
        keep := P0.keep
        vw := fun _ _ _ _ => Total.VwN.noneReg hok hn rfl rfl rfl rfl (Nat.le_refl _)
        front := P0.front
        cond := P0.cond
        tags := P0.tags
        req_old := P0.req_old
        defs := P0.defs
        jumps := P0.jumps
        edges := P0.edges
        born := P0.born
        chain := P0.chain
        names := Names.sameU (sa := s) (sb := reS s) rfl (fun _ => rfl) rfl _ _
        fam := fun hG => ⟨FamG.ofSureFree (FamHome.reSet.1 hG.1) (fun x hx => by
            have e : x = s.g.re := by simpa [flattenNeed] using hx
            rw [e]; exact fun o c hc hf => NoFam.of_ge hok (Nat.le_refl _) o c hc hf),
          FamFr.reR (FamFr.refl s)⟩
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
        normB := ⟨trivial, fun e he => by cases he⟩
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
    RunS (gul := gul) w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
        (about v s1.g.bo (ofSure (lazyReg s1.g.re)) f1 ++ riders s1.g.bo rs) =
      match v with
      | Noun.cell _ _ => some (Tone.two w.trace)
      | Noun.atom a =>
        RunS (gul := gul) w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ :: riders t rs) := by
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
    | atom a => exact (RunS_rider_crashX (gul := gul) w t bt hbt hpt hst [_] rs hD).symm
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
        show _ = RunS (gul := gul) w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ :: riders t rs)
        have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
        have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
        have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
        have eS : ∀ (q0 : Req) (x : Nat), (q0 :: ridersS 0 rs).map (atO x) = atO x q0 :: ridersS x rs := by
          intro q0 x; rw [List.map_cons, ridersS_atO]
        have hf0 : fills w.store ((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) = some m1 := by
          rw [← fills_atO s1.g.bo, eS]; exact hf
        have stepA : RunS (gul := gul) w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
              (about (Noun.atom a) s1.g.bo (ofSure (lazyReg s1.g.re)) f1 ++ riders s1.g.bo rs) =
            RunS (gul := gul) w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
              ((⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
          rw [about_eq, entries_ofSure]
          refine RunS_reqEq w _ ((ReqEq.refl [⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩]).append
            (riders_split _ rs hRA)) ?_
          rw [labs_sofp (s' := emitS (reS s1) _) (s := s1) rfl, labs_sofp (s' := emitS (reS s1) _) (s := s1) rfl]
          show labs s1 ([_] ++ riders s1.g.bo rs) = labs s1 ([_] ++ (ridersS s1.g.bo rs ++ ridersE rs))
          rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
          rfl
        have stepB : RunS (gul := gul) w (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩
              ((⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) =
            RunS (gul := gul) w s1 ⟨[], t⟩ ((((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) ++
              [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩ : Req)]).map (atO t) ++ ridersE rs) := by
          have := RunS_viaB_at (gul := gul) hok hfr rfl rfl rfl _ hb t bt hbt hpt w
            ((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs)
            (((⟨0, lazyReg s1.g.re, Noun.atom a, f1⟩ : Req) :: ridersS 0 rs) ++
              [⟨0, ⟨Need.this pro, HoonSet.empty⟩, A (a + 1), whole⟩]) (ridersE rs) hEl hFl
            (HoonMap.put m1 pro (some (A (a + 1))))
            (by
              rw [eS]
              show blockStep w.O gul _ (⟨s1.g.bo, lazyReg s1.g.re, Noun.atom a, f1⟩ :: ridersS s1.g.bo rs)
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
/-- **`[%4 p]` toward a goal with a need** (Hoon lines 4149 to 4159), after the step that made the one register
`pro` at the block `t` of the goal's need (`+collapse-lazy-atom`, or a new register for a need that asks
nothing): the block `[~ [%inc arg pro]~ %hop t]` and `p` toward `arg` at it.  From the law of `p` toward
`%next`. -/
theorem four_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} (pro t : Nat)
    (P1 : PostN sa s1 laz th region ⟨ofSure ⟨Need.this pro, HoonSet.empty⟩, jmp0 t⟩) (hp1 : pre s1)
    (R1 : ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, A n, whole⟩ :: riders t rs) =
        KS (gul := gul) w sa (CGoalL.next laz th) (A n) whole rs)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) region
      (emitS (reS s1) ⟨[], [Pole.inc s1.g.re pro], Termin.hop (jmp0 t)⟩) = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n4 p) laz th sa sb nex ∧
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
    refine ((CallExt.refl hok1 region).re).emit (hNew := newOK_hop (t := jmp0 t) List.nodup_nil rfl (by simp [jmp0])
      (jmpOK_nil rfl (par_nil_of_unp ⟨bt, hbt, hpt⟩))) _ ?_ ?_ ?_ ?_
      (hp := fun d hd => by simp [Opt.blockDefs, Opt.aliasDst] at hd; rw [hd]; exact hpc)
      (hcl := by intro x hx; simp [finTargets, jmp0] at hx; rw [hx]; exact G1.cel.thC.same rfl)
      (hfr := (G1.defFresh.same (s' := reS s1) rfl).sub (fun x hx => by
        have e : x = pro := by simpa [Opt.blockDefs, Opt.aliasDst] using hx
        rw [e]; exact hpm))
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
      (CelLab.emitS_new (reS s1) (by ops_celO))
      (Jmps.emitOf (sa := s1) (s := reS s1) rfl rfl (Nat.le_refl _) _ (fun x hx => by
        simp [finTargets, jmp0] at hx; exact Or.inr hx))
      (Defs.emitOf (sa := s1) (s := reS s1) hok1 rfl rfl rfl _ (fun d hd => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        exact Or.inr ⟨by rw [hd]; exact hpc, by rw [hd]; exact hpm⟩))
      (NoDef.emitOf (sa := s1) (s := reS s1) hok1 (Nat.le_refl _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]; omega))
      (NoJmp.emitOf (sa := s1) (s := reS s1) (NoJmp.of_ge hok1 (Nat.le_refl _)) rfl rfl _ (fun hm => by
        have e : s1.g.bo = t := List.mem_singleton.1 hm
        omega))
      ((Own.of_ge hok1 (Nat.le_refl _)).same rfl)
      (EJ.emitOf (sa := s1) (s := reS s1) (StOK_re hok1) rfl rfl _ (fun x hx => by
        simp [finTargets, jmp0] at hx; exact Or.inr hx))
      (fun hs => BornP.same hs (by rfl) _) (fun hs => ChainN.ofSame hs rfl)
      (fun hG => ((FamX.ofEmit (sa := s1) (s := reS s1) (surP := Sure.bunt) hok1 (StOK_re hok1) rfl
        (fun _ => rfl) rfl (Nat.le_succ _) _
        (fun x hx => by
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases hx with rfl | rfl
          · exact Or.inl (Nat.le_refl _)
          · exact Or.inr ⟨hpc, Or.inl (by simp [flattenNeed, ofSure])⟩)
        (fun x hx => Or.inl (by
          have e : x = s1.g.re := by simpa [lazyReg, flattenNeed] using hx
          omega))
        (fun x hx => by simp [Sure.bunt, flattenNeed] at hx)) hG).1)
      ((Names.ofEmit (sa := s1) (s := reS s1) (sur := ⟨Need.this pro, HoonSet.empty⟩) hok1
        (StOK_re hok1) rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => by
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases hx with rfl | rfl
          · exact Or.inl (Nat.le_refl _)
          · exact Or.inr ⟨hpc, by simp [flattenNeed]⟩)).wide (fun _ _ h => h) (fun _ _ h => h.elim))
      (fun _ => Total.VwN.inc (s0 := reS s1) rfl rfl rfl rfl rfl (StOK_re hok1) ht
        (cond_none_of_ge hok1 (Nat.le_refl _)) hpc (by omega))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_next (gul := gul) env code rp p hp region s1.g.re s1.g.bo (P1.then Pq)
    (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hFp := hF.four
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n4 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        match x with
        | Noun.cell _ _ => some (Tone.two w.trace)
        | Noun.atom a => some (Tone.zero (A (a + 1))) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n4 p) with
      | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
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
      have hrun := inc_hop_run (gul := gul) hok1 pro t bt hbt hpt hst hpro hpc w v f1 rs hW1 hN1
        (List.pairwise_cons.1 hRA).2 hap
      cases v with
      | atom a => exact congrArg RunSpec.blur (hrun.trans (R1 w (a + 1) rs hW hN hRA hLA))
      | cell a b => exact congrArg RunSpec.blur hrun

/-- **(RUN) for `[%4 p]` toward every goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open:
from the law of `p` toward `%next`.  The half `next` of the law of `[%4 p]`. -/
theorem four_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
  intro laz th region sa sb nex h hps hok hG hg hst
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
    obtain ⟨P1, hK1, R1⟩ := collapse_stepS (gul := gul) region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
      (fun q hq => hEc.sh _ _ (hg q hq))
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
    cases (emit_eq (reS s1) _ P1.ok.nodrop).symm.trans h4
    exact four_next (gul := gul) env code PreOK.envIf _ p hp region r o P1 (PreOK.envIf _ _ hK1 hps) R1 h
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
    obtain ⟨P1, R1⟩ := none_stepN (gul := gul) region hok hG hst hn
    exact four_next (gul := gul) env code PreOK.envIf _ p hp region sa.g.re th.there P1 (PreOK.envIf.same (s := sa) rfl hps) R1 h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem four_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) := by
  intro laz th region sa sb nex h hps hok hG hg hst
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
    obtain ⟨P1, hK1, R1⟩ := collapse_stepS (gul := gul) region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
      (fun q hq => hEc.sh _ _ (hg q hq))
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
    cases (emit_eq (reS s1) _ P1.ok.nodrop).symm.trans h4
    exact four_next (gul := gul) env code PreOK.none (runH env snd sup p) p hp region r o P1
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
    obtain ⟨P1, R1⟩ := none_stepN (gul := gul) region hok hG hst hn
    exact four_next (gul := gul) env code PreOK.none (runH env snd sup p) p hp region sa.g.re th.there P1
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

/-- (EPI-DOM) of the same blocks (Fable 5.2, run 34): new blocks that jump to new blocks or to `o`; and nothing
jumps to the last of them. -/
theorem forl_fin_ej {s : GenSf TM} (hok : StOK s) (r o : Nat) (ho : o < s.g.bo) (s2 : GenSf TM)
    (hg : s2.g.blocks = (forlS s r o).g.blocks) (hbo : s2.g.bo = s.g.bo + 3) (hso : s2.soft = s.soft)
    (fin : Termin) (hfT : ∀ t ∈ finTargets fin, s.g.bo ≤ t ∧ t < s.g.bo + 3) :
    EJ s.g.bo s (emitS s2 ⟨[], [], fin⟩) (fun t => t = o) ∧ NoJmp (emitS s2 ⟨[], [], fin⟩) (s.g.bo + 3) := by
  refine ⟨EJ.news hok.elt hso (fun x hx => ?_) (fun x b hx hb t ht => ?_), ?_⟩
  · simp only [emitS, HoonMap.get_put]
    rw [if_neg (by omega), hg]
    simp only [forlS, emitS, reS, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [emitS, HoonMap.get_put] at hb
    split at hb
    · cases hb; exact Or.inl (hfT t ht).1
    · rw [hg] at hb
      simp only [forlS, emitS, reS, HoonMap.get_put] at hb
      split at hb
      · cases hb; simp [finTargets] at ht; exact Or.inl (by omega)
      · split at hb
        · cases hb; simp [finTargets] at ht; exact Or.inl (by omega)
        · split at hb
          · cases hb; simp [finTargets, jmp0] at ht; exact Or.inr ht
          · have := (hok.lab x b hb).1; omega
  · have h0 : NoJmp (reS (reS s)) (s.g.bo + 3) := (NoJmp.of_ge hok (by omega)).same rfl rfl
    have h1 : NoJmp (forlS s r o) (s.g.bo + 3) :=
      ((h0.emit ⟨[r], [], Termin.hop (jmp0 o)⟩ (fun hm => by
        have e : s.g.bo + 3 = o := List.mem_singleton.1 hm
        omega)).emit ⟨[], [Pole.imm (A 0) s.g.re], Termin.hop ⟨[some s.g.re], s.g.bo⟩⟩ (fun hm => by
        have e : s.g.bo + 3 = s.g.bo := List.mem_singleton.1 hm
        omega)).emit ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.hop ⟨[some (s.g.re + 1)], s.g.bo⟩⟩
        (fun hm => by
          have e : s.g.bo + 3 = s.g.bo := List.mem_singleton.1 hm
          omega)
    exact (NoJmp.same (s := forlS s r o) (s' := s2) h1 hg hso).emit _ (fun hm => by
      have := (hfT _ hm).2; omega)

set_option maxHeartbeats 1600000 in
/-- **The blocks `if0` and `if1` of `+forl` under riders**: the run from `if_i` is the run from `o` with `i`
in `r`, for riders that do not name `r`.  From (FORL), `forl_run`. -/
theorem forl_riders {s1 : GenSf TM} (hok : StOK s1) (r o : Nat) (bt : Blob)
    (hbt : HoonMap.get (unpM s1.g) o = some bt) (hpt : bt.par = []) (hst : HoonMap.get s1.soft o = none)
    (hr : r < s1.g.re) (hrc : HoonMap.get s1.g.cond r = none)
    (w : World σ) (rs : List Rider) (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA : RidersApart rs) (hap : ∀ rd ∈ rs, r ∉ flattenNeed rd.1.sure.ned) :
    RunS (gul := gul) w (forlS s1 r o) ⟨[], s1.g.bo + 1⟩ (riders (s1.g.bo + 1) rs) =
        RunS (gul := gul) w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A 0, whole⟩ :: riders o rs) ∧
    RunS (gul := gul) w (forlS s1 r o) ⟨[], s1.g.bo + 2⟩ (riders (s1.g.bo + 2) rs) =
        RunS (gul := gul) w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A 1, whole⟩ :: riders o rs) := by
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have key : ∀ (t x : Nat) (i : Noun), s1.g.bo ≤ t → s1.g.re ≤ x →
      RunS (gul := gul) w (forlS s1 r o) ⟨[], t⟩ ((ridersS 0 rs).map (atO t) ++ ridersE rs) =
        RunS (gul := gul) w s1 ⟨[], o⟩ ((ridersS 0 rs ++ [(⟨0, ⟨Need.pair (Need.this x) (Need.this r), HoonSet.empty⟩,
          Noun.cell i i, whole⟩ : Req)]).map (atO o) ++ ridersE rs) →
      RunS (gul := gul) w (forlS s1 r o) ⟨[], t⟩ (riders t rs) =
        RunS (gul := gul) w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, i, whole⟩ :: riders o rs) := by
    intro t x i ht hx hfo
    have n : HoonMap.get (forlS s1 r o).sofp t = none := hok.sofp_none ht
    have e2 : RunS (gul := gul) w (forlS s1 r o) ⟨[], t⟩ (riders t rs) =
        RunS (gul := gul) w (forlS s1 r o) ⟨[], t⟩ ((ridersS 0 rs).map (atO t) ++ ridersE rs) := by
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
  have F := forl_run (gul := gul) hok r o bt hbt hpt hst hr hrc w (ridersS 0 rs) (ridersE rs) hEl hFl
  exact ⟨key (s1.g.bo + 1) s1.g.re (A 0) (by omega) (Nat.le_refl _) F.1,
    key (s1.g.bo + 2) (s1.g.re + 1) (A 1) (by omega) (Nat.le_succ _) F.2⟩

/-- (RUN) of `[%3 p]` toward a need that asks nothing is (RUN) of `p` toward it (Hoon line 4109). -/
theorem RunEqNA.loob_none {env : CallEnv} {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm}
    {laz : Lazy LS} {th : Jmp} {sa sb : GenSf TM} {nex : NextL LS} (hok : StOK sa) (hG : GoalN sa laz th)
    (hn : noneEquivalentL laz = true) (E : RunEqNA ans gul env code sup p laz th sa sb nex) :
    RunEqNA ans gul env code sup (Nomm.n3 p) laz th sa sb nex := by
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x => some (Tone.zero (wut x)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := E w subj rs n f hW hN hRA hLA hO.pred hF.three
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  have hpE' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans n w.trace subj p with
        | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f1 rs
        | r => r) := hpE
  refine ⟨f1, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) with
      | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f1 rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE'
    cases tp with
    | one x => exact hpE'
    | two x => exact hpE'
    | zero v =>
      refine hpE'.trans ?_
      show RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) v f1 rs) =
        RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) (wut v) f1 rs)
      have K := fun u => KS_none (gul := gul) hok hn hG.th_args hG.th_blk hG.th_soft w u f1 rs
        (fun q hq r hr => ((hW.frames q hq).2 r hr).1) hN
      rw [K v, K (wut v)]

set_option maxHeartbeats 1600000 in
/-- **`[%3 p]` toward a goal with a need that asks something** (Hoon lines 4125 to 4133), after the step of
`+collapse-lazy-atom` that made the one register `r` at the block `o`: the blocks of `+forl`, the block
`[~ ~ %clq r' if0 if1]`, and `p` toward `r'` at it.  From the law of `p` toward `%next`. -/
theorem three_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} (r o : Nat)
    (P1 : PostN sa s1 laz th region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩) (hp1 : pre s1)
    (R1 : ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A n, whole⟩ :: riders o rs) =
        KS (gul := gul) w sa (CGoalL.next laz th) (A n) whole rs)
    {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (forlS s1 r o).g.re)) (jmp0 (forlS s1 r o).g.bo)) region
      (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re (jmp0 (s1.g.bo + 1))
        (jmp0 (s1.g.bo + 2))⟩) = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n3 p) laz th sa sb nex ∧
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
    (par_nil_of_unp ⟨bt, hbt, hpt⟩) hrc G1.cel.thC
    (G1.defFresh.sub (fun x hx => by rw [List.mem_singleton.1 hx]; exact hpm))
  have hok2 := X12.ok
  have X0 : CallExt s1 (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
      (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) region := by
    refine (X12.re).emit (hNew := newOK_two (z := jmp0 (s1.g.bo + 1)) (o := jmp0 (s1.g.bo + 2)) List.nodup_nil rfl rfl rfl
      (forlS_noPar s1 r o).1 (forlS_noPar s1 r o).2)
      (hcl := by
        intro t ht; simp [finTargets, jmp0] at ht
        rcases ht with rfl | rfl
        · exact ((forlS_cel s1 r o).1).same rfl
        · exact ((forlS_cel s1 r o).2).same rfl) _ ?_ ?_ ?_ ?_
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
      (CelLab.emitS_new (reS (forlS s1 r o)) opsCel_nil)
      F.1 F.2.1 (F.2.2 _ (by omega))
      (by
        have h0 : NoJmp (reS (reS s1)) (s1.g.bo + 3) := (NoJmp.of_ge hok1 (by omega)).same rfl rfl
        have h1 : NoJmp (forlS s1 r o) (s1.g.bo + 3) :=
          ((h0.emit ⟨[r], [], Termin.hop (jmp0 o)⟩ (fun hm => by
            have e : s1.g.bo + 3 = o := List.mem_singleton.1 hm
            omega)).emit ⟨[], [Pole.imm (A 0) s1.g.re], Termin.hop ⟨[some s1.g.re], s1.g.bo⟩⟩ (fun hm => by
            have e : s1.g.bo + 3 = s1.g.bo := List.mem_singleton.1 hm
            omega)).emit ⟨[], [Pole.imm (A 1) (s1.g.re + 1)], Termin.hop ⟨[some (s1.g.re + 1)], s1.g.bo⟩⟩
            (fun hm => by
              have e : s1.g.bo + 3 = s1.g.bo := List.mem_singleton.1 hm
              omega)
        exact NoJmp.emitOf (sa := forlS s1 r o) (s := reS (forlS s1 r o)) h1 rfl rfl _ (fun hm => by
          rcases List.mem_cons.1 hm with e | e
          · have e' : s1.g.bo + 3 = s1.g.bo + 1 := e
            omega
          · have e' : s1.g.bo + 3 = s1.g.bo + 2 := List.mem_singleton.1 e
            omega))
      ((Own.of_ge hok2 (Nat.le_refl _)).same rfl)
      (forl_fin_ej hok1 r o (by omega) (reS (forlS s1 r o)) rfl rfl rfl _ (fun t ht => by
        simp [finTargets, jmp0] at ht; omega)).1
      (fun hs => BornP.same hs (by rfl) _) (fun hs => ChainN.ofSame hs rfl)
      (fun hG => by
        obtain ⟨a3, f3, k3⟩ := forlS_fam hok1 r o ht hst hr hG.1
          (fun o' c hc => hG.2.1 r (Or.inl (by simp [ofSure, flattenNeed])) o' c hc) hrc
        obtain ⟨a4, f4, k4⟩ := a3.emitRe hok2 (StOK_re hok2) rfl (fun _ => rfl) rfl (Nat.le_succ _)
          ⟨[], [], Termin.clq (forlS s1 r o).g.re (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩
          (fun x hx => Or.inl (by
            have e : x = (forlS s1 r o).g.re := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
            omega))
        refine ⟨FamG.ofSureFree a4 (fun x hx => ?_), f3.trans f4 X12.re_le⟩
        have e : x = (forlS s1 r o).g.re := by simpa [lazyReg, flattenNeed] using hx
        rw [e]; exact k4.noFam (NoFam.of_ge hok2 (Nat.le_refl _)))
      (((forlS_names (Names.refl s1 _ _) (Nat.le_refl _) (Nat.le_refl _) hok1 r o ht hst hr).sameR
          (s' := reS (forlS s1 r o)) rfl (fun _ => rfl) rfl).emitAfter (StOK_re hok2)
        (by show s1.g.bo ≤ s1.g.bo + 1 + 1 + 1; omega)
        ⟨[], [], Termin.clq (forlS s1 r o).g.re (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩
        (fun x hx => Or.inl (by
          have e : x = (forlS s1 r o).g.re := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
          rw [e]; exact Nat.le_trans X12.re_le (Nat.le_of_eq (unproxy_ge hok2 (Nat.le_refl _)).symm))))
      (fun _ => Total.VwG.toN (Total.VwG.forl (s3 := reS (forlS s1 r o)) (sr := [(forlS s1 r o).g.re]) hok1 ht hst hr
        hrc rfl rfl rfl rfl rfl (StOK_re hok2)
        (fun t ht' => by simpa [finTargets, jmp0] using ht')
        (fun j hj => by
          simp [Opt.getJmps, jmp0] at hj
          rcases hj with rfl | rfl <;> rfl)
        (fun x hx => by
          have e : x = (forlS s1 r o).g.re := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
          rw [e]; exact List.mem_singleton.2 (unproxy_ge hok2 (Nat.le_refl _)))))
  obtain ⟨hpb, PP, gb, RUN⟩ := oneB_next (gul := gul) env code rp p hp region (forlS s1 r o).g.re (forlS s1 r o).g.bo
    (P1.then Pq) (hpre.same (s := s1) rfl hp1) h
  refine ⟨hpb, PP, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  have hFp := hF.three
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x => some (Tone.zero (wut x)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) with
      | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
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
          exact ⟨by omega, fun y hy => ⟨by have := (b y hy).1; omega, (b y hy).2⟩⟩, by wold_good⟩
      have hN2 : NeedsOK (forlS s1 r o) (rs.map (·.1)) :=
        fun l hl => ⟨fun y hy => by have := (hN1 l hl).1 y hy; omega,
          fun e he => by have := (hN1 l hl).2 e he; omega⟩
      have hap : ∀ rd ∈ rs, r ∉ flattenNeed rd.1.sure.ned := fun rd hrd hin => by
        have hx' : r ∈ lazyRegs rd.1 := mem_lazyRegs.2 (Or.inl hin)
        have a := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r hx'
        rcases (P1.regs r hpm).1 with h1 | h1
        · omega
        · exact (List.pairwise_cons.1 hRA).1 rd hrd r h1 hx'
      have FR := forl_riders (gul := gul) hok1 r o bt hbt hpt hst hr hrc w rs hW1 hN1 hRA1 hap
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
      show RunSpec.blur (RunS (gul := gul) w (emitS (reS (forlS s1 r o)) ⟨[], [], Termin.clq (forlS s1 r o).g.re
          (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) ⟨[], (forlS s1 r o).g.bo⟩
          (about v (forlS s1 r o).g.bo (ofSure (lazyReg (forlS s1 r o).g.re)) f1 ++
            riders (forlS s1 r o).g.bo rs)) =
        RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) (wut v) whole rs)
      congr 1
      cases v with
      | atom a =>
        exact (zero_via_run (gul := gul) hok2 hZ hfr3 rfl rfl rfl _ hb3 (s1.g.bo + 2) _ hbo rfl
          (hok1.soft_none (by omega)) w (Noun.atom a) (Noun.atom a) (slot?_one _) f1 rs hW2 hN2 hRA1
          (fun m2 h1 => by simp [finStep, read, h1, jmp0])).trans (FR.2.trans (R1 w 1 rs hW hN hRA hLA))
      | cell a b =>
        exact (zero_via_run (gul := gul) hok2 hZ hfr3 rfl rfl rfl _ hb3 (s1.g.bo + 1) _ hbz rfl
          (hok1.soft_none (by omega)) w (Noun.cell a b) (Noun.cell a b) (slot?_one _) f1 rs hW2 hN2 hRA1
          (fun m2 h1 => by simp [finStep, read, h1, jmp0])).trans (FR.1.trans (R1 w 0 rs hW hN hRA hLA))

/-- **(RUN) for `[%3 p]` toward every goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open:
from the law of `p` toward `%next`.  The half `next` of the law of `[%3 p]`. -/
theorem three_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) := by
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
      obtain ⟨P1, hK1, R1⟩ := collapse_stepS (gul := gul) region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
        (fun q hq => hEc.sh _ _ (hE q hq))
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
      obtain ⟨⟨z, o'⟩, s2, h2, h⟩ := bind_some h
      obtain ⟨e1, e2⟩ := forl_some P1.ok h2
      cases e1
      subst e2
      obtain ⟨r', s3, h3, h⟩ := bind_some h
      cases (re_eq (forlS s1 r o)).symm.trans h3
      obtain ⟨oc, s4, h4, h⟩ := bind_some h
      cases (emit_eq (reS (forlS s1 r o)) _ P1.ok.nodrop).symm.trans h4
      exact three_next (gul := gul) env code PreOK.envIf _ p hp region r o P1 (PreOK.envIf _ _ hK1 hps) R1 h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem three_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) := by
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
      obtain ⟨P1, hK1, R1⟩ := collapse_stepS (gul := gul) region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
        (fun q hq => hEc.sh _ _ (hE q hq))
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
      obtain ⟨⟨z, o'⟩, s2, h2, h⟩ := liftS_bind_some h
      obtain ⟨e1, e2⟩ := forl_some P1.ok h2
      cases e1
      subst e2
      obtain ⟨r', s3, h3, h⟩ := liftS_bind_some h
      cases (re_eq (forlS s1 r o)).symm.trans h3
      obtain ⟨oc, s4, h4, h⟩ := liftS_bind_some h
      cases (emit_eq (reS (forlS s1 r o)) _ P1.ok.nodrop).symm.trans h4
      exact three_next (gul := gul) env code PreOK.none (runH env snd sup p) p hp region r o P1
        (PreOK.none.same hso1 hps) R1 h

/-! ## 6. The laws of `[%3 p]` and `[%4 p]` -/

/-- **The law of `[%3 p]` from the law of `p`, `mono` `|`** (`runLCS2`), whatever soft calls are open, in every
class of needs. -/
theorem law_three (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) :=
  ⟨three_flatS env snd code sup p hp.next, three_nextS env snd code sup p hEc hp.next⟩

/-- **The law of `[%3 p]` from the law of `p`, `mono` `&`** (`runH`). -/
theorem law_three_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) :=
  ⟨three_flatH env snd code sup p hp.next, three_nextH env snd code sup p hEc hp.next⟩

/-- **The law of `[%4 p]` from the law of `p`, `mono` `|`** (`runLCS2`), whatever soft calls are open, in every
class of needs. -/
theorem law_four (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) :=
  ⟨four_flatS env snd code sup p hp.next, four_nextS env snd code sup p hEc hp.next⟩

/-- **The law of `[%4 p]` from the law of `p`, `mono` `&`** (`runH`). -/
theorem law_four_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n4 p)) env code sup (Nomm.n4 p) :=
  ⟨four_flatH env snd code sup p hp.next, four_nextH env snd code sup p hEc hp.next⟩

/-! ## 7. `[%5 p q]` toward a goal with a need: shared steps -/

/-- **`q` toward a goal with a need, then `p` toward what `q` handed back from the state of `q` with `re-gen` set
back**: `PostN.then` of `RunSeven.lean` when the base state of the second has `re-gen` set back to `R`, at or
above `re-gen` of the first base. -/
theorem PostN.then_rewN {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq nex : NextL LS}
    {R : Nat} (hR1 : sa.g.re ≤ R) (Pq : PostN sa s1 laz th region nq)
    (Pp : PostN1 (rew s1 R) sb nq.laz nq.th region nex) (hF : FamP sa sb laz nex.laz)
    (hNm : Names sa sb (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o))
    (hV : Total.VwTodo → Total.VwN (rew s1 R) sb nq.laz nq.th nex) :
    PostN sa sb laz th region nex where
  shape := fun hS => Pp.shape ((Pq.shape hS).same rfl)
  celKeep := Pq.celKeep.trans (fun o ho h => Pp.celKeep o ho (h.same rfl)) Pq.bo_le
  parKeep := Pq.parKeep.trans (fun o ho h => Pp.parKeep o ho (h.same rfl)) Pq.bo_le
  entReg := EntReg.trans Pq.entReg Pp.entReg Pq.bo_le hR1
  celG := Pp.celG
  names := hNm
  fam := hF
  born := fun hs => Pp.bornAfter (Pq.ok.lite.same rfl rfl rfl) (n := sa.g.bo) Pq.bo_le
    ((Pq.born hs).tail (s' := rew s1 R) rfl rfl)
  chain := fun hs =>
    (Pq.chain hs).seq (Pp.chain Pq.ok.softTop)
      ((Pp.edges (Pq.ok.elt.same rfl rfl rfl)).base (sa := s1) rfl rfl) Pq.ok Pp.ok Pq.bo_le
      (Pp.softFr Pq.ok.softLt) (fun t ht hn _ => by
        have e : t = nq.th.there := ht
        subst e
        exact (Pq.own.th hn).lp)
  edges := fun hok => (Pq.edges hok).seqT ((Pp.edges (Pq.ok.elt.same rfl rfl rfl)).base (sa := s1) rfl rfl)
    Pq.bo_le (Pq.tgt hok (Nat.le_refl _) ⟨Or.inr rfl, fun a => NoJmp.of_elt hok a⟩)
  defs := fun x hx hn hd => Pp.defs x (Nat.lt_of_lt_of_le hx hR1)
    (fun h => hn ((Pq.regs x h).1.resolve_left (by omega)))
    (NoDef.same (s := s1) (s' := rew s1 R) (Pq.defs x hx hn hd) rfl rfl rfl)
  once := Pp.once
  ok := Pp.ok
  th_nojmp := fun h => Pp.th_nojmp (NoJmp.same (s := s1) (s' := rew s1 R) (by
    rcases Pp.th_new with h' | h'
    · exact NoJmp.of_ge Pq.ok (show s1.g.bo ≤ nex.th.there from h')
    · have e : nex.th.there = nq.th.there := h'
      rw [e] at h ⊢
      exact Pq.th_nojmp h) rfl rfl)
  own := OwnP.trans (show Owns sa (rew s1 R) from Pq.own.old) Pp.own Pq.bo_le
    (fun h1 h2 => by
      have h2x : nex.th.there < s1.g.bo := h2
      have e : nex.th.there = nq.th.there := Pp.th_new.resolve_left (fun h3 => by
        have h3x : s1.g.bo ≤ nex.th.there := h3
        omega)
      rw [e] at h1 ⊢; exact Pq.own.th h1)
  bo_le := Nat.le_trans Pq.bo_le Pp.bo_le
  re_le := Nat.le_trans hR1 Pp.re_le
  frame := fun o ho hl hne hnb => by
    have e1 : HoonMap.get (unpM sb.g) o = HoonMap.get (unpM s1.g) o :=
      Pp.frame o (Nat.lt_of_lt_of_le ho Pq.bo_le) (fun h => by
        have h1 : nq.th.there < sa.g.bo := h ▸ ho
        exact Pq.th_lax h1 (hl (h.trans (Pq.th_new.resolve_left (by omega))))) (fun q hq e => by
        rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
        · omega
        · exact hne e' he' (heq.trans e)) (fun h => hnb (Pq.blk o ho h))
    rw [e1]
    exact Pq.frame o ho hl hne hnb
  th_lax := fun h hl => by
    have h1 : nex.th.there < s1.g.bo := Nat.lt_of_lt_of_le h Pq.bo_le
    have h2 : nex.th.there = nq.th.there := Pp.th_new.resolve_left (fun h3 => by
      have h3' : s1.g.bo ≤ nex.th.there := h3
      omega)
    exact Pp.th_lax h1 (Pq.th_lax (h2 ▸ h) hl)
  jumps := Pq.jumps.trans (Pp.jumps.base (sa := s1) (Nat.le_refl _) rfl rfl) Pq.bo_le (fun t ht h => by
    have h' : t = nq.th.there := h
    rcases Pq.th_new with h2 | h2
    · omega
    · exact h'.trans h2)
  soft_keys := fun o ho h => Pp.soft_keys o (Nat.lt_of_lt_of_le ho Pq.bo_le) (Pq.soft_keys o ho h)
  req_old := ReqOld.trans (sm := rew s1 R) Pq.req_old Pp.req_old Pq.bo_le hR1 (fun r hr => Or.inr hr)
    (fun r hr => (Pq.regs r hr).1)
  soft_old := fun o ho hne => by
    have e1 : HoonMap.get sb.soft o = HoonMap.get s1.soft o :=
      Pp.soft_old o (Nat.lt_of_lt_of_le ho Pq.bo_le) (fun q hq p hp e => by
        rcases Pq.lab_new q hq p hp with h | ⟨e', he', p', hp', hpo⟩
        · omega
        · exact hne e' he' p' hp' (hpo.trans e))
    rw [e1]
    exact Pq.soft_old o ho hne
  sofp_old := fun l hl hne => by
    have e1 : HoonMap.get sb.sofp l = HoonMap.get s1.sofp l :=
      Pp.sofp_old l (Nat.lt_of_lt_of_le hl Pq.bo_le) (fun q hq e => by
        rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
        · omega
        · exact hne e' he' (heq.trans e))
    rw [e1]
    exact Pq.sofp_old l hl hne
  cond_old := fun k hk => by
    have e1 : HoonMap.get sb.g.cond k = HoonMap.get s1.g.cond k := Pp.cond_old k (Nat.lt_of_lt_of_le hk hR1)
    rw [e1]
    exact Pq.cond_old k hk
  keep := fun o b hb => by
    obtain ⟨b1, hb1, hp1⟩ := Pq.keep o b hb
    obtain ⟨b2, hb2, hp2⟩ := Pp.keep o b1 hb1
    exact ⟨b2, hb2, hp2.trans hp1⟩
  vw := fun _ hT hok hG => Pq.toPostN0.vwThen hG (Pq.vw trivial hT hok hG) (hV hT) rfl rfl rfl rfl rfl hR1
  front := fun o b ho hb hne => by
    obtain ⟨K1, h1⟩ := Pq.front o b ho hb hne
    exact front_trans h1 (Pp.front o _ (Nat.lt_of_lt_of_le ho Pq.bo_le) h1 (fun q hq e => by
      rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
      · omega
      · exact hne e' he' (heq.trans e)))
  th_args := Pp.th_args
  th_new := by
    rcases Pp.th_new with h | h
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [h]; exact Pq.th_new
  th_blk := Pp.th_blk
  ent := fun q hq => by
    obtain ⟨h, he⟩ := Pp.ent q hq
    refine ⟨?_, he⟩
    rcases h with h | ⟨e, he', heq⟩
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [← heq]; exact (Pq.ent e he').1
  th_soft := Pp.th_soft
  regs := fun r hr => by
    obtain ⟨h, hlt⟩ := Pp.regs r hr
    refine ⟨?_, hlt⟩
    rcases h with h | h
    · exact Or.inl (Nat.le_trans hR1 h)
    · exact (Pq.regs r h).1
  nodup := Pp.nodup
  ncond := Pp.ncond
  cond := fun k e he => by
    rcases Pp.cond k e he with h | ⟨hk, h⟩
    · rcases Pq.cond k e h with h' | ⟨hk', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨hk', h'⟩
    · refine Or.inr ⟨Nat.le_trans hR1 hk, ?_⟩
      rcases h with h | ⟨q, hq, h⟩
      · exact Or.inl h
      · exact Pq.ent_tag q hq e.2 h
  tags := fun o ho => by
    have e1 : HoonMap.get sb.g.tags o = HoonMap.get s1.g.tags o := Pp.tags o (Nat.lt_of_lt_of_le ho Pq.bo_le)
    rw [e1]
    exact Pq.tags o ho
  ent_tag := fun q hq t ht => by
    rcases Pp.ent_tag q hq t ht with h | ⟨q', hq', h⟩
    · exact Or.inl h
    · exact Pq.ent_tag q' hq' t h
  blk := fun o ho h => Pq.blk o ho (Pp.blk o (Nat.lt_of_lt_of_le ho Pq.bo_le) h)
  lax := Pp.lax
  norm := Pp.norm
  normB := Pp.normB
  keys := Pp.keys
  lab_new := fun q hq p hp => by
    rcases Pp.lab_new q hq p hp with h | ⟨e, he, p', hp', hpo⟩
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [← hpo]; exact Pq.lab_new e he p' hp'

/-- **A new block that only jumps, under riders alone**: the riders are honoured at it on the one side and at its
target on the other (`RunS_via_at` for riders). -/
theorem via_riders {sa sb : GenSf TM} (hok : StOK sa)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hsoft : sb.soft = sa.soft) (hsofp : sb.sofp = sa.sofp) (hcond : sb.g.cond = sa.g.cond)
    (fin : Termin) (ho : HoonMap.get (unpM sb.g) sa.g.bo = some ⟨[], [], fin⟩)
    (t : Nat) (bt : Blob) (hbt : HoonMap.get (unpM sa.g) t = some bt) (hpt : bt.par = [])
    (w : World σ) (RS : List Rider) (hRA : RidersApart RS)
    (hEl : ∀ q ∈ ridersE RS, q.o < sa.g.bo) (hFl : ∀ q ∈ w.frames, q.o < sa.g.bo)
    (hfin : ∀ m2, fills w.store (ridersS sa.g.bo RS) = some m2 →
      finStep w.O gul fin w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩))) :
    RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (riders sa.g.bo RS) = RunS (gul := gul) w sa ⟨[], t⟩ (riders t RS) := by
  have n1 : HoonMap.get sa.sofp sa.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get sa.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have eA : RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (riders sa.g.bo RS) =
      RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ ((ridersS 0 RS).map (atO sa.g.bo) ++ ridersE RS) := by
    rw [ridersS_atO]
    refine RunS_reqEq w _ (riders_split _ RS hRA) ?_
    rw [labs_sofp (s' := sb) (s := sa) hsofp, labs_sofp (s' := sb) (s := sa) hsofp, labs_append,
      labs_ridersS n1, labs_riders n1, List.nil_append]
  have eC : RunS (gul := gul) w sa ⟨[], t⟩ ((ridersS 0 RS).map (atO t) ++ ridersE RS) = RunS (gul := gul) w sa ⟨[], t⟩ (riders t RS) := by
    rw [ridersS_atO]
    refine RunS_reqEq w _ (riders_split _ RS hRA).symm ?_
    rw [labs_append, labs_ridersS n2, labs_riders n2, List.nil_append]
  rw [eA, ← eC]
  exact RunS_via_at (gul := gul) hok hfr hsoft hsofp hcond fin ho t bt hbt hpt w (ridersS 0 RS) (ridersE RS) hEl hFl
    (fun m2 h => hfin m2 (by rw [ridersS_atO] at h; exact h))

/-- Two requests of one register each do what one request of the pair does. -/
theorem reqEq_two (t rQ rP : Nat) (vq vp : Noun) (fq fP : Form) :
    ReqEq [(⟨t, ⟨Need.this rQ, HoonSet.empty⟩, vq, fq⟩ : Req), ⟨t, ⟨Need.this rP, HoonSet.empty⟩, vp, fP⟩]
      [(⟨t, ⟨Need.pair (Need.this rQ) (Need.this rP), HoonSet.empty⟩, Noun.cell vq vp, whole⟩ : Req)] := by
  intro x m
  by_cases hx : t = x
  · subst hx
    rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp), List.filter_nil,
      List.filter_cons_of_pos (by simp), List.filter_nil]
    rw [fills_cons, fillReq_this]
    show fills (HoonMap.put m rQ (some vq)) [_] = _
    rw [fills_cons, fillReq_this, fills_cons, fillReq_two]
  · rw [filter_o_nil (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact hx),
      filter_o_nil (fun q hq => by simp at hq; rw [hq]; exact hx)]

/-- **Two riders of one register each, in front, are one rider of the pair.** -/
theorem riders_two (w : World σ) (s : GenSf TM) (j : Jmp) (hsof : HoonMap.get s.sofp j.there = none)
    (pre : List Req) (rQ rP : Nat) (vq vp : Noun) (fq fP : Form) (rs : List Rider) :
    RunS (gul := gul) w s j (pre ++ riders j.there ((ofSure (lazyReg rQ), vq, fq) :: (ofSure (lazyReg rP), vp, fP) :: rs)) =
    RunS (gul := gul) w s j (pre ++ riders j.there ((ofSure ⟨Need.pair (Need.this rQ) (Need.this rP), HoonSet.empty⟩,
      Noun.cell vq vp, whole) :: rs)) := by
  have e1 : riders j.there ((ofSure (lazyReg rQ), vq, fq) :: (ofSure (lazyReg rP), vp, fP) :: rs) =
      [(⟨j.there, ⟨Need.this rQ, HoonSet.empty⟩, vq, fq⟩ : Req),
        ⟨j.there, ⟨Need.this rP, HoonSet.empty⟩, vp, fP⟩] ++ riders j.there rs := by
    rw [riders_cons, riders_cons]; rfl
  have e2 : riders j.there ((ofSure ⟨Need.pair (Need.this rQ) (Need.this rP), HoonSet.empty⟩,
      Noun.cell vq vp, whole) :: rs) =
      [(⟨j.there, ⟨Need.pair (Need.this rQ) (Need.this rP), HoonSet.empty⟩, Noun.cell vq vp, whole⟩ : Req)] ++
        riders j.there rs := by
    rw [riders_cons]; rfl
  have l1 : labs s [(⟨j.there, ⟨Need.this rQ, HoonSet.empty⟩, vq, fq⟩ : Req),
      ⟨j.there, ⟨Need.this rP, HoonSet.empty⟩, vp, fP⟩] = [] :=
    labs_nil_of (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact hsof)
  have l2 : labs s [(⟨j.there, ⟨Need.pair (Need.this rQ) (Need.this rP), HoonSet.empty⟩, Noun.cell vq vp,
      whole⟩ : Req)] = [] :=
    labs_nil_of (fun q hq => by simp at hq; rw [hq]; exact hsof)
  rw [e1, e2]
  refine RunS_reqEq w j ((ReqEq.refl pre).append ((reqEq_two j.there rQ rP vq vp fq fP).append
    (ReqEq.refl _))) ?_
  rw [labs_append, labs_append, labs_append, labs_append, l1, l2]

/-- **Two riders of the two registers made just before, at the goal's target**: the run from the state with
the two registers, with the goal's need and the two riders, is `K` of the goal in the state before. -/
theorem KS_two_new {s : GenSf TM} (hok : StOK s) {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th)
    (w : World σ) (v vq vp : Noun) (fq fP : Form) (rs : List Rider)
    (hW : WOld w s (laz :: rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1))) :
    KS (gul := gul) w (reS (reS s)) (CGoalL.next laz th) v whole
        ((ofSure (lazyReg (s.g.re + 1)), vq, fq) :: (ofSure (lazyReg s.g.re), vp, fP) :: rs) =
      KS (gul := gul) w s (CGoalL.next laz th) v whole rs := by
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hth : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hsof : HoonMap.get s.sofp th.there = none := hok.not_label (by rw [hbt]; rfl)
  show RunS (gul := gul) w (reS (reS s)) th (about v th.there laz whole ++ riders th.there
    ((ofSure (lazyReg (s.g.re + 1)), vq, fq) :: (ofSure (lazyReg s.g.re), vp, fP) :: rs)) = _
  rw [RunS_reS (StOK_re hok) w th hth, RunS_reS hok w th hth,
    riders_two w s th hsof (about v th.there laz whole) (s.g.re + 1) s.g.re vq vp fq fP rs]
  have e := KS_drop_new (gul := gul) hok hG w v whole (Need.pair (Need.this (s.g.re + 1)) (Need.this s.g.re))
    (Noun.cell vq vp) whole rs hW hN (by intro y hy; simp [flattenNeed] at hy; omega) rfl
  rw [riders_cons] at e
  exact e

/-! ## 8. `[%5 p q]` toward a goal with a need that asks something -/

set_option maxHeartbeats 3200000 in
/-- **`[%5 p q]` toward a goal with a need that asks something** (Hoon lines 4163 to 4194, the case of lines
4183 and 4184), after the two registers and the step of `+collapse-lazy-atom` from the state with them, which made the
one register `r` at the block `o`: the blocks of `+forl`, the block `[~ ~ %eqq r-p r-q if0 if1]`, `q` toward
`r-q` at it, `+past`, `p` toward `r-p`, `+copy`.  The two registers are below `re-gen` of the state `s1` after
`+collapse-lazy-atom`: `pairB_core` is taken from `s1` with `re-gen` set back. -/
theorem five_next (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {sa s1 s4 s5 s6 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} (r o : Nat)
    (hok : StOK sa) (hG : GoalN sa laz th) (hst : StatPre sa (CGoalL.next laz th) region)
    (PC : PostN (reS (reS sa)) s1 laz th region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩) (hp1 : pre s1)
    (RC : ∀ {σ : Type} (w : World σ) (n : Nat) (rs : List Rider),
      WOld w (reS (reS sa)) (laz :: rs.map (·.1)) → NeedsOK (reS (reS sa)) (rs.map (·.1)) →
      RidersApart ((laz, A 0, whole) :: rs) → LabApart (reS (reS sa)) laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s1 (jmp0 o) (⟨o, ⟨Need.this r, HoonSet.empty⟩, A n, whole⟩ :: riders o rs) =
        KS (gul := gul) w (reS (reS sa)) (CGoalL.next laz th) (A n) whole rs)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg (sa.g.re + 1))) (jmp0 (forlS s1 r o).g.bo)) region
      (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1))
        (jmp0 (s1.g.bo + 2))⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg sa.g.re)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n5 p q) laz th sa sb nex ∧
      Ents E sb nex.laz := by
  have hok1 := PC.ok
  have G1 := PC.goalN
  obtain ⟨bt, hbt, hpt⟩ := G1.th_blk
  have hbt : HoonMap.get (unpM s1.g) o = some bt := hbt
  have hst1 : HoonMap.get s1.soft o = none := G1.th_soft
  have ht : o < s1.g.bo := unpM_lt hok1 (by rw [hbt]; rfl)
  have hpm : r ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) := by
    rw [lazyRegs_ofSure]; simp [flattenNeed]
  have hr : r < s1.g.re := G1.regs r hpm
  have hrc : HoonMap.get s1.g.cond r = none := G1.ncond r hpm
  have hre1 : sa.g.re + 1 + 1 ≤ s1.g.re := PC.re_le
  have hbo1 : sa.g.bo ≤ s1.g.bo := PC.bo_le
  have hrn : r ≠ sa.g.re ∧ r ≠ sa.g.re + 1 := by
    rcases (PC.regs r hpm).1 with h | h
    · have h' : sa.g.re + 1 + 1 ≤ r := h
      omega
    · have := hG.regs r h
      omega
  have hcz : ∀ y, sa.g.re ≤ y → y < sa.g.re + 2 → HoonMap.get s1.g.cond y = none := by
    intro y h1 h2
    cases e : HoonMap.get s1.g.cond y with
    | none => rfl
    | some v =>
      rcases PC.cond y v e with h | ⟨h, _⟩
      · have h' : HoonMap.get sa.g.cond y = some v := h
        rw [cond_none_of_ge hok h1] at h'; cases h'
      · have h' : sa.g.re + 1 + 1 ≤ y := h
        omega
  have hdz : ∀ y, sa.g.re ≤ y → y < sa.g.re + 2 → NoDef s1 y := fun y h1 h2 =>
    PC.defs y (by show y < sa.g.re + 1 + 1; omega) (fun h => by have := hG.regs y h; omega)
      ((NoDef.of_ge hok h1).same rfl rfl rfl)
  have e2r : (forlS s1 r o).g.re = s1.g.re + 2 := rfl
  have e2b : (forlS s1 r o).g.bo = s1.g.bo + 3 := rfl
  have X12 : CallExt s1 (forlS s1 r o) region := forlS_ext hok1 region r o ht hst1 hr
    (par_nil_of_unp ⟨bt, hbt, hpt⟩) hrc G1.cel.thC
    (G1.defFresh.sub (fun x hx => by rw [List.mem_singleton.1 hx]; exact hpm))
  have hok2 := X12.ok
  have X13 : CallExt s1 (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1))
      (jmp0 (s1.g.bo + 2))⟩) region := by
    refine X12.emit (hNew := newOK_two (z := jmp0 (s1.g.bo + 1)) (o := jmp0 (s1.g.bo + 2)) List.nodup_nil rfl rfl rfl
      (forlS_noPar s1 r o).1 (forlS_noPar s1 r o).2)
      (hcl := by
        intro t ht; simp [finTargets, jmp0] at ht
        rcases ht with rfl | rfl
        · exact (forlS_cel s1 r o).1
        · exact (forlS_cel s1 r o).2) _ ?_ ?_ ?_ ?_
    · intro x hx
      simp [finTargets, jmp0] at hx
      show x < (forlS s1 r o).g.bo
      omega
    · intro x hx
      simp [Opt.blockDefs] at hx
    · intro x hx
      simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      show x < (forlS s1 r o).g.re
      omega
    · intro x hx
      simp [finTargets, jmp0] at hx
      rcases hx with rfl | rfl <;> exact hok1.soft_none (by omega)
  have F := forl_fin_facts hok1 r o hr hrc (forlS s1 r o) rfl rfl rfl
    (Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2)))
    (fun t ht => by simp [finTargets, jmp0] at ht; omega)
  have hu0 : unproxy s1.g.cond sa.g.re = sa.g.re := unproxy_fix (hcz _ (Nat.le_refl _) (by omega))
  have hu1 : unproxy s1.g.cond (sa.g.re + 1) = sa.g.re + 1 := unproxy_fix (hcz _ (by omega) (by omega))
  have hb3 : HoonMap.get (unpM (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1)
      (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩).g) (forlS s1 r o).g.bo =
      some ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩ := by
    rw [get_unpM_emitS]
    show (if (forlS s1 r o).g.bo = (forlS s1 r o).g.bo then some (⟨[], [],
      Termin.eqq (unproxy s1.g.cond sa.g.re) (unproxy s1.g.cond (sa.g.re + 1)) (jmp0 (s1.g.bo + 1))
        (jmp0 (s1.g.bo + 2))⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1]
  have hfr3 : ∀ x, x < (forlS s1 r o).g.bo →
      HoonMap.get (unpM (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1)
        (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩).g) x = HoonMap.get (unpM (forlS s1 r o).g) x := by
    intro x hx
    rw [get_unpM_emitS]
    show (if x = (forlS s1 r o).g.bo then _ else _) = _
    rw [if_neg (Nat.ne_of_lt hx)]
  have hNd : ∀ y, sa.g.re ≤ y → y < sa.g.re + 2 → NoDef (emitS (forlS s1 r o) ⟨[], [],
      Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) y := fun y h1 h2 =>
    F.2.1 y (by omega) (fun h => by have := mem_regs_thisS h; omega) (hdz y h1 h2)
  have hG3 : GoalN (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1))
      (jmp0 (s1.g.bo + 2))⟩) (ofSure (lazyReg (sa.g.re + 1))) (jmp0 (forlS s1 r o).g.bo) := by
    refine ⟨rfl, ⟨_, hb3, rfl⟩, hok2.soft_none (Nat.le_refl _), fun x hx => (by cases hx), fun y hy => ?_, ?_,
      fun y hy => ?_, fun y hy => ?_, OwnG.ofSure _ ((Own.of_ge hok2 (Nat.le_refl _)).same rfl),
      CelG.ofSure _ (CelLab.emitS_new (forlS s1 r o) opsCel_nil)⟩
    · rw [mem_regs_thisS hy]
      show sa.g.re + 1 < (forlS s1 r o).g.re
      omega
    · rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
    · rw [mem_regs_thisS hy]; exact hcz _ (by omega) (by omega)
    · rw [mem_regs_thisS hy]; exact hNd _ (by omega) (by omega)
  -- the form of the three blocks of `+forl` and of the block of the test (`VwG.forl`), from the state with `re-gen`
  -- set back (`VwG.rewBase`)
  have hOp : Total.VwG (rew s1 sa.g.re) (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1)
      (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) [] o [r] [] (forlS s1 r o).g.bo [sa.g.re + 1, sa.g.re] :=
        Total.VwG.rewBase (sa := rew s1 sa.g.re) (sa' := s1)
          (Total.VwG.forl (s1 := s1) (s3 := forlS s1 r o)
            (fin := Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2)))
            (sr := [sa.g.re + 1, sa.g.re]) hok1 ht hst1 hr hrc rfl rfl rfl rfl rfl hok2
            (fun t ht => by simp [finTargets, jmp0] at ht; omega)
            (fun j hj => by
              simp [Opt.getJmps, jmp0] at hj
              rcases hj with rfl | rfl <;> rfl)
            (fun x hx => by
              simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
              have hu0' : unproxy (forlS s1 r o).g.cond sa.g.re = sa.g.re := hu0
              have hu1' : unproxy (forlS s1 r o).g.cond (sa.g.re + 1) = sa.g.re + 1 := hu1
              rcases hx with rfl | rfl
              · rw [hu0']; simp
              · rw [hu1']; simp))
          rfl rfl rfl rfl rfl (by show sa.g.re ≤ s1.g.re; omega)
  obtain ⟨hpb, _, gb, RUN, _, _, _, _, _, FX, PN, NX, _⟩ := pairB_core (gul := gul) env code hpre hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun x h => unpM_lt hok1 h) (X13.rew (by omega)) (hpre.same (s := s1) rfl hp1)
    sa.g.re (sa.g.re + 1) (forlS s1 r o).g.bo (Nat.le_succ _) (Nat.le_refl _)
    (by show sa.g.re < (forlS s1 r o).g.re; omega) (by omega) (hcz _ (Nat.le_refl _) (by omega))
    (hNd _ (Nat.le_refl _) (by omega)) hG3 h4 h5 h6 h7
    (fun _ => (Own.of_ge hok2 (Nat.le_refl _)).same rfl) (fun hs => ChainN.ofSame (s := rew s1 sa.g.re) hs rfl)
  have VT := pairB_core_vw (gul := gul) env code hpre hE rp rq p q hp hq region
    (s1 := rew s1 sa.g.re) (fun x h => unpM_lt hok1 h) (X13.rew (by omega)) (hpre.same (s := s1) rfl hp1)
    sa.g.re (sa.g.re + 1) (forlS s1 r o).g.bo (Nat.le_succ _) (Nat.le_refl _)
    (by show sa.g.re < (forlS s1 r o).g.re; omega) (by omega) (hcz _ (Nat.le_refl _) (by omega))
    (hNd _ (Nat.le_refl _) (by omega)) hG3 h4 h5 h6 h7
    (fun _ => (Own.of_ge hok2 (Nat.le_refl _)).same rfl) (fun hs => ChainN.ofSame (s := rew s1 sa.g.re) hs rfl)
  have PB : PostN1 (rew s1 sa.g.re) sb (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o) region nex :=
    PN ⟨Need.this r, HoonSet.empty⟩ (jmp0 o) (F.1.base (sa := rew s1 sa.g.re) (Nat.le_refl _) rfl rfl)
      (F.2.1.base (sa := rew s1 sa.g.re) (by show sa.g.re ≤ s1.g.re; omega) rfl rfl rfl)
      (fun h => absurd (show (forlS s1 r o).g.bo < s1.g.bo from h) (by omega))
      ((forl_fin_ej hok1 r o (by omega) (forlS s1 r o) rfl rfl rfl _ (fun t ht => by
        simp [finTargets, jmp0] at ht; omega)).1.base (sa := rew s1 sa.g.re) rfl rfl)
      (fun _ => (forl_fin_ej hok1 r o (by omega) (forlS s1 r o) rfl rfl rfl _ (fun t ht => by
        simp [finTargets, jmp0] at ht; omega)).2)
      (fun hs => BornP.same (s := rew s1 sa.g.re) hs (by rfl) _)
      (fun _ _ _ => hOp)
  have P0 : PostN sa (reS (reS sa)) laz th region ⟨laz, th⟩ :=
    PostN.same region (StOK_re (StOK_re hok)) hG hst rfl (by show sa.g.re ≤ sa.g.re + 1 + 1; omega)
      (fun _ => rfl) rfl rfl rfl rfl
  have P1 : PostN sa s1 laz th region ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩ := P0.then PC
  -- the pass of (HOME): the two registers made before `+collapse-lazy-atom` are in no family behind it (its
  -- frame), so the block of `+forl` and the test are a step in front of the two parts
  have hFam : FamP sa sb laz nex.laz := fun hG0 => by
    obtain ⟨g1, f1⟩ := P1.fam hG0
    obtain ⟨_, fC⟩ := PC.fam (FamG.reSet.1 (FamG.reSet.1 hG0 : FamG (reS sa) laz))
    have hnz : ∀ y, sa.g.re ≤ y → y < sa.g.re + 2 → NoFam s1 y := fun y h1 h2 =>
      fC.noFam (fun o c hc hf => NoFam.of_ge hok h1 o c hc hf) (by show y < sa.g.re + 1 + 1; omega)
    obtain ⟨a3, f3, k3⟩ := forlS_fam hok1 r o ht hst1 hr g1.1
      (fun o' c hc => g1.2.1 r (Or.inl (by simp [ofSure, flattenNeed])) o' c hc) hrc
    have hX : FamX (rew s1 sa.g.re) (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1)
        (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) (ofSure ⟨Need.this r, HoonSet.empty⟩)
        (ofSure (lazyReg (sa.g.re + 1))) (lazyReg sa.g.re) := fun _ => by
      obtain ⟨a4, f4, k4⟩ := a3.emitRe hok2 hok2 rfl (fun _ => rfl) rfl (Nat.le_refl _)
        ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩ (fun x hx => Or.inr (by
          have hx' : x = sa.g.re ∨ x = sa.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
          have e : unproxy (forlS s1 r o).g.cond x = x := unproxy_fix (hcz x (by omega) (by omega))
          rw [e]; exact k3.noFam (hnz x (by omega) (by omega))))
      have hn : ∀ y, sa.g.re ≤ y → y < sa.g.re + 2 → NoFam (emitS (forlS s1 r o) ⟨[], [],
          Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) y := fun y h1 h2 =>
        k4.noFam (k3.noFam (hnz y h1 h2))
      refine ⟨⟨FamG.ofSureFree a4 (fun x hx => ?_),
        FamFr.reL (f3.trans f4 X12.re_le) (by show sa.g.re ≤ s1.g.re; omega)⟩, fun x hx => ?_⟩
      · have e : x = sa.g.re + 1 := by simpa [lazyReg, flattenNeed] using hx
        rw [e]; exact hn _ (by omega) (by omega)
      · have e : x = sa.g.re := by simpa [lazyReg, flattenNeed] using hx
        rw [e]; exact hn _ (by omega) (by omega)
    obtain ⟨g7, f7⟩ := FX ⟨Need.this r, HoonSet.empty⟩ hX (FamG.reSet.1 g1)
    exact ⟨g7, (f1.reR (N := sa.g.re)).trans f7 (Nat.le_refl _)⟩
  have hNm : Names sa sb (fun x => x ∈ lazyRegs laz)
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) := by
    have N1 := P1.names
    have N3 : Names (rew s1 sa.g.re) (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1)
        (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩)
        (fun x => x ∈ lazyRegs (ofSure ⟨Need.this r, HoonSet.empty⟩)) (fun _ => False) :=
      (forlS_names (sa := rew s1 sa.g.re) (s := s1)
        (fun x ep _ _ _ _ hq => (Quiet.reSet (s := s1) (N := sa.g.re)).2 hq)
        (by show sa.g.re ≤ s1.g.re; omega) (Nat.le_refl _) hok1 r o ht hst1 hr).emitAfter hok2
        (by show s1.g.bo ≤ s1.g.bo + 1 + 1 + 1; omega) _ (fun x hx => Or.inl (by
          have hx' : x = sa.g.re ∨ x = sa.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
          have e : unproxy (forlS s1 r o).g.cond x = x := unproxy_fix (hcz x (by omega) (by omega))
          rw [e]; show sa.g.re ≤ x; omega))
    have N7 := NX ⟨Need.this r, HoonSet.empty⟩ N3
    intro x ep hx hr hep hE0 hq
    have q1 : Quiet s1 ep x := N1 x ep hx hr hep hE0 hq
    exact N7 x ep hx (fun hm => hr ((P1.regs x hm).1.resolve_left (by omega)))
      (Nat.lt_of_lt_of_le hep hbo1) (fun ⟨q, hq', e⟩ => by
        rcases (P1.ent q hq').1 with h' | ⟨e', he', heq⟩
        · omega
        · exact hE0 ⟨e', he', heq.trans e⟩) ((Quiet.reSet (s := s1) (N := sa.g.re)).1 q1)
  refine ⟨hpb, PostN.then_rewN (R := sa.g.re) (Nat.le_refl _) P1 PB hFam hNm (fun hT =>
    -- the blocks of `+forl` and of the test, then the view of the tail of the pair (`pairB_core_vw`)
    Total.VwG.toN (laz := ofSure ⟨Need.this r, HoonSet.empty⟩) (th := jmp0 o)
      (hOp.then (VT hT) (by show s1.g.bo ≤ s1.g.bo + 3 + 1; omega) (by show sa.g.re ≤ s1.g.re + 2; omega)
        (fun q hq => by cases hq) (fun l _ h => h)
        (fun x hx => Or.inl (by
          have hx' := Total.mem_sideRegs_nil.1 hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          show sa.g.re ≤ x
          omega)))), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.five
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        tbind (nommA libT gul ans n w.trace subj q) fun y => some (Tone.zero (eqCode x y)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  have hRA1 : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hWB : WOld w (rew s1 sa.g.re) (rs.map (·.1)) :=
    ⟨fun k x hk => hW.store k x hk, fun e he => ⟨Nat.lt_of_lt_of_le (hW.frames e he).1 hbo1,
      fun y hy => ⟨((hW.frames e he).2 y hy).1,
        fun l hl => ((hW.frames e he).2 y hy).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  have hNB : NeedsOK (rew s1 sa.g.re) (rs.map (·.1)) :=
    fun l hl => ⟨(hN l hl).1, fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) hbo1⟩
  obtain ⟨fq, fP, hE1⟩ := RUN w subj rs n f hWB hNB hRA1 hO.pred hFp hFq
    (fun x hx => (ridesOn_five env.cod p q x.1 x.2.1 (hR x hx)).1)
    (fun x hx => (ridesOn_five env.cod p q x.1 x.2.1 (hR x hx)).2) hSp
    (fun vp hvp => by rw [hvp] at hS; exact tbind_isSome _ _ hS)
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) with
      | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := tbind_isSome _ _ hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE1
        cases tq with
        | one x => exact hE1
        | two x => exact hE1
        | zero vq =>
          refine hE1.trans ?_
          show RunSpec.blur (RunS (gul := gul) w (emitS (forlS s1 r o) ⟨[], [], Termin.eqq sa.g.re (sa.g.re + 1)
              (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2))⟩) (jmp0 (forlS s1 r o).g.bo)
              (riders (forlS s1 r o).g.bo
                ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) :: (ofSure (lazyReg sa.g.re), vp, fP) :: rs))) =
            RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) (eqCode vp vq) whole rs)
          congr 1
          -- the two riders of the registers, with the riders
          have rQe : ∀ y, y ∈ lazyRegs (ofSure (lazyReg (sa.g.re + 1) : Sure LS)) → y = sa.g.re + 1 :=
            fun y hy => mem_regs_thisS hy
          have rPe : ∀ y, y ∈ lazyRegs (ofSure (lazyReg sa.g.re : Sure LS)) → y = sa.g.re :=
            fun y hy => mem_regs_thisS hy
          have hmem : ∀ l ∈ ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1),
              l = ofSure (lazyReg (sa.g.re + 1)) ∨ l = ofSure (lazyReg sa.g.re) ∨ l ∈ rs.map (·.1) := by
            intro l hl
            simp only [List.map_cons, List.mem_cons] at hl
            exact hl
          have hW1 : WOld w s1 (((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1)) :=
            ⟨fun k x hk => by have := hW.store k x hk; omega, fun e he => by
              obtain ⟨a, b⟩ := hW.frames e he
              refine ⟨by omega, fun y hy => ⟨by have := (b y hy).1; omega, fun l hl => ?_⟩⟩
              rcases hmem l hl with rfl | rfl | hl
              · intro hx; have := rQe y hx; have := (b y hy).1; omega
              · intro hx; have := rPe y hx; have := (b y hy).1; omega
              · exact (b y hy).2 l (List.mem_cons_of_mem _ hl), by wold_good⟩
          have hN1 : NeedsOK s1 (((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
            rcases hmem l hl with rfl | rfl | hl
            · exact ⟨fun y hy => by rw [rQe y hy]; omega, fun e he => by cases he⟩
            · exact ⟨fun y hy => by rw [rPe y hy]; omega, fun e he => by cases he⟩
            · exact ⟨fun y hy => by have := (hN l hl).1 y hy; omega,
                fun e he => by have := (hN l hl).2 e he; omega⟩
          have hRA' : RidersApart ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs) := by
            refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_,
              List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA1⟩⟩
            · have e1 := rQe x hx
              rcases List.mem_cons.1 hb with rfl | hb
              · have := rPe x hx'; omega
              · have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
            · have e1 := rPe x hx
              have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
          have hap : ∀ rd ∈ ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider), r ∉ flattenNeed rd.1.sure.ned := by
            intro rd hrd hin
            have hx' : r ∈ lazyRegs rd.1 := mem_lazyRegs.2 (Or.inl hin)
            simp only [List.mem_cons] at hrd
            rcases hrd with rfl | rfl | hrd
            · exact hrn.2 (rQe r hx')
            · exact hrn.1 (rPe r hx')
            · have a := (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r hx'
              rcases (PC.regs r hpm).1 with h1 | h1
              · have h1' : sa.g.re + 1 + 1 ≤ r := h1
                omega
              · exact (List.pairwise_cons.1 hRA).1 rd hrd r h1 hx'
          have hN2 : NeedsOK (forlS s1 r o) (((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1)) :=
            fun l hl => ⟨fun y hy => by have := (hN1 l hl).1 y hy; omega,
              fun e he => by have := (hN1 l hl).2 e he; omega⟩
          have hFl2 : ∀ x ∈ w.frames, x.o < (forlS s1 r o).g.bo := fun x hx => by
            have := (hW.frames x hx).1; omega
          have FR := forl_riders (gul := gul) hok1 r o bt hbt hpt hst1 hr hrc w _ hW1 hN1 hRA' hap
          -- the world of (COLLAPSE), in the state with the two registers
          have hWC : WOld w (reS (reS sa)) (laz :: ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1)) :=
            ⟨fun k x hk => by
              have := hW.store k x hk
              show k < sa.g.re + 1 + 1
              omega, fun e he => by
              obtain ⟨a, b⟩ := hW.frames e he
              refine ⟨a, fun y hy => ⟨by have := (b y hy).1; show y < sa.g.re + 1 + 1; omega, fun l hl => ?_⟩⟩
              rcases List.mem_cons.1 hl with rfl | hl
              · exact (b y hy).2 _ List.mem_cons_self
              · rcases hmem l hl with rfl | rfl | hl
                · intro hx; have := rQe y hx; have := (b y hy).1; omega
                · intro hx; have := rPe y hx; have := (b y hy).1; omega
                · exact (b y hy).2 l (List.mem_cons_of_mem _ hl), by wold_good⟩
          have hNC : NeedsOK (reS (reS sa)) (((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
            rcases hmem l hl with rfl | rfl | hl
            · exact ⟨fun y hy => by rw [rQe y hy]; show sa.g.re + 1 < sa.g.re + 1 + 1; omega,
                fun e he => by cases he⟩
            · exact ⟨fun y hy => by rw [rPe y hy]; show sa.g.re < sa.g.re + 1 + 1; omega,
                fun e he => by cases he⟩
            · exact ⟨fun y hy => by have := (hN l hl).1 y hy; show y < sa.g.re + 1 + 1; omega,
                (hN l hl).2⟩
          have hRAC : RidersApart ((laz, A 0, whole) :: (ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs) := by
            refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA'⟩
            have hxl := hG.regs x hx
            simp only [List.mem_cons] at hb
            rcases hb with rfl | rfl | hb
            · have := rQe x hx'; omega
            · have := rPe x hx'; omega
            · exact (List.pairwise_cons.1 hRA).1 b hb x hx hx'
          have hLAC : LabApart (reS (reS sa)) laz (ridersE ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs) ++ w.frames) := hLA
          have hfin : ∀ (t : Nat), (vp = vq → t = s1.g.bo + 1) → (vp ≠ vq → t = s1.g.bo + 2) →
              ∀ m2, fills w.store (ridersS (forlS s1 r o).g.bo ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
                (ofSure (lazyReg sa.g.re), vp, fP) :: rs)) = some m2 →
              finStep w.O gul (Termin.eqq sa.g.re (sa.g.re + 1) (jmp0 (s1.g.bo + 1)) (jmp0 (s1.g.bo + 2)))
                w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩)) := by
            intro t ht1 ht2 m2 hf
            have hf1 : fills (HoonMap.put (HoonMap.put w.store (sa.g.re + 1) (some vq)) sa.g.re (some vp))
                (ridersS (forlS s1 r o).g.bo rs) = some m2 := by
              have hf' : fills w.store ((⟨(forlS s1 r o).g.bo, ⟨Need.this (sa.g.re + 1), HoonSet.empty⟩, vq,
                  fq⟩ : Req) :: ⟨(forlS s1 r o).g.bo, ⟨Need.this sa.g.re, HoonSet.empty⟩, vp, fP⟩ ::
                  ridersS (forlS s1 r o).g.bo rs) = some m2 := hf
              rw [fills_cons, fillReq_this] at hf'
              have hf'' : fills (HoonMap.put w.store (sa.g.re + 1) (some vq))
                  ((⟨(forlS s1 r o).g.bo, ⟨Need.this sa.g.re, HoonSet.empty⟩, vp, fP⟩ : Req) ::
                    ridersS (forlS s1 r o).g.bo rs) = some m2 := hf'
              rw [fills_cons, fillReq_this] at hf''
              exact hf''
            have hno : ∀ x, sa.g.re ≤ x → ∀ q ∈ ridersS (forlS s1 r o).g.bo rs, x ∉ flattenNeed q.sur.ned := by
              intro x hx q hq hin
              simp only [ridersS, List.mem_map] at hq
              obtain ⟨rd, hrd, rfl⟩ := hq
              have := hN.sure_lt rd hrd _ hin
              omega
            have h1 : HoonMap.get m2 (sa.g.re + 1) = some (some vq) := by
              rw [fills_get _ _ _ hf1 (sa.g.re + 1) (hno _ (by omega)), HoonMap.get_put,
                if_neg (by omega), HoonMap.get_put, if_pos rfl]
            have h2 : HoonMap.get m2 sa.g.re = some (some vp) := by
              rw [fills_get _ _ _ hf1 sa.g.re (hno _ (Nat.le_refl _)), HoonMap.get_put, if_pos rfl]
            by_cases hv : vp = vq
            · rw [ht1 hv]; simp [finStep, read, h1, h2, hv, jmp0]
            · rw [ht2 hv]; simp [finStep, read, h1, h2, hv, jmp0]
          obtain ⟨_, hbz, hbo⟩ := forlS_blk hok1 r o hrc
          by_cases hv : vp = vq
          · have hk : eqCode vp vq = A 0 := by simp [eqCode, hv]
            rw [hk]
            exact (via_riders (gul := gul) hok2 hfr3 rfl rfl rfl _ hb3 (s1.g.bo + 1) _ hbz rfl w _ hRA'
              (hN2.ridersE_lt hok2) hFl2 (hfin _ (fun _ => rfl) (fun h => absurd hv h))).trans
              (FR.1.trans ((RC w 0 _ hWC hNC hRAC hLAC).trans
                (KS_two_new hok hG w (A 0) vq vp fq fP rs hW hN)))
          · have hk : eqCode vp vq = A 1 := by simp [eqCode, hv]
            rw [hk]
            exact (via_riders (gul := gul) hok2 hfr3 rfl rfl rfl _ hb3 (s1.g.bo + 2) _ hbo rfl w _ hRA'
              (hN2.ridersE_lt hok2) hFl2 (hfin _ (fun h => absurd h hv) (fun _ => rfl))).trans
              (FR.2.trans ((RC w 1 _ hWC hNC hRAC hLAC).trans
                (KS_two_new hok hG w (A 1) vq vp fq fP rs hW hN)))

/-! ## 9. `[%5 p q]` toward a goal with a need that asks nothing: the block `[~ [%equ r-p r-q]~ %hop then]` -/

/-- The body `[%equ l r]` reads the two registers and goes on. -/
theorem blockStep_equ (O : Oracle σ) (scry : Noun) (l r o : Nat) (fin : Termin) (rqs : List Req) (st : σ)
    (regs regs2 : Regs) (trace : Trace) (x y : Noun) (h : fills regs rqs = some regs2)
    (hl : HoonMap.get regs2 l = some (some x)) (hr : HoonMap.get regs2 r = some (some y)) :
    blockStep O scry ⟨[], [Pole.equ l r], fin⟩ rqs st regs trace ⟨[], o⟩ = finStep O scry fin st regs2 trace := by
  have h' : rqs.foldlM fillReq regs = some regs2 := h
  simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, read, hl, hr]

/-- The two registers after the requests of the two riders in front and of the riders. -/
theorem fills_two_get {s : GenSf TM} {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) (o : Nat) (m m2 : Regs)
    (vq vp : Noun) (fq fP : Form)
    (hf : fills m (ridersS o ((ofSure (lazyReg (s.g.re + 1)), vq, fq) ::
      (ofSure (lazyReg s.g.re), vp, fP) :: rs)) = some m2) :
    HoonMap.get m2 (s.g.re + 1) = some (some vq) ∧ HoonMap.get m2 s.g.re = some (some vp) := by
  have hf1 : fills (HoonMap.put (HoonMap.put m (s.g.re + 1) (some vq)) s.g.re (some vp))
      (ridersS o rs) = some m2 := by
    have hf' : fills m ((⟨o, ⟨Need.this (s.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
        ⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS o rs) = some m2 := hf
    rw [fills_cons, fillReq_this] at hf'
    have hf'' : fills (HoonMap.put m (s.g.re + 1) (some vq))
        ((⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, vp, fP⟩ : Req) :: ridersS o rs) = some m2 := hf'
    rw [fills_cons, fillReq_this] at hf''
    exact hf''
  have hno : ∀ x, s.g.re ≤ x → ∀ q ∈ ridersS o rs, x ∉ flattenNeed q.sur.ned := by
    intro x hx q hq hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hN.sure_lt rd hrd _ hin
    omega
  refine ⟨?_, ?_⟩
  · rw [fills_get _ _ _ hf1 (s.g.re + 1) (hno _ (by omega)), HoonMap.get_put,
      if_neg (by omega), HoonMap.get_put, if_pos rfl]
  · rw [fills_get _ _ _ hf1 s.g.re (hno _ (Nat.le_refl _)), HoonMap.get_put, if_pos rfl]

/-- **A new block with a body, under riders alone**, when the body and the end of the block leave the registers
as the riders made them and jump to `t`: the riders are honoured at the block on the one side and at `t` on the
other.  A rider that lacks a part crashes both runs on entry. -/
theorem viaB_riders {sa sb : GenSf TM} (hok : StOK sa)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hsoft : sb.soft = sa.soft) (hsofp : sb.sofp = sa.sofp) (hcond : sb.g.cond = sa.g.cond)
    (bo : Blob) (ho : HoonMap.get (unpM sb.g) sa.g.bo = some bo) (hpar : bo.par = [])
    (t : Nat) (bt : Blob) (hbt : HoonMap.get (unpM sa.g) t = some bt) (hpt : bt.par = [])
    (hst : HoonMap.get sa.soft t = none)
    (w : World σ) (RS : List Rider) (hRA : RidersApart RS)
    (hEl : ∀ q ∈ ridersE RS, q.o < sa.g.bo) (hFl : ∀ q ∈ w.frames, q.o < sa.g.bo)
    (hstep : ∀ m2, fills w.store (ridersS sa.g.bo RS) = some m2 →
      blockStep w.O gul bo (ridersS sa.g.bo RS) w.st w.store w.trace ⟨[], sa.g.bo⟩ =
        some (.inr (w.st, m2, w.trace, ⟨[], t⟩))) :
    RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (riders sa.g.bo RS) = RunS (gul := gul) w sa ⟨[], t⟩ (riders t RS) := by
  have hsoB : HoonMap.get sb.soft sa.g.bo = none := by rw [hsoft]; exact hok.soft_none (Nat.le_refl _)
  by_cases hD : ∃ r ∈ RS, hasParts r.1.sure r.2.1 = false
  · exact (RunS_rider_crashX (gul := gul) w sa.g.bo bo ho hpar hsoB [] RS hD).trans
      (RunS_rider_crashX w t bt hbt hpt hst [] RS hD).symm
  · have hD' : ∀ r ∈ RS, hasParts r.1.sure r.2.1 = true := fun r hr => by
      cases e : hasParts r.1.sure r.2.1 with
      | true => rfl
      | false => exact absurd ⟨r, hr, e⟩ hD
    have hfs := fills_ridersS_isSome sa.g.bo RS w.store hD'
    cases hf : fills w.store (ridersS sa.g.bo RS) with
    | none => rw [hf] at hfs; cases hfs
    | some m2 =>
      have n1 : HoonMap.get sa.sofp sa.g.bo = none := hok.sofp_none (Nat.le_refl _)
      have n2 : HoonMap.get sa.sofp t = none := hok.not_label (by rw [hbt]; rfl)
      have eA : RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (riders sa.g.bo RS) =
          RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ ((ridersS 0 RS).map (atO sa.g.bo) ++ ridersE RS) := by
        rw [ridersS_atO]
        refine RunS_reqEq w _ (riders_split _ RS hRA) ?_
        rw [labs_sofp (s' := sb) (s := sa) hsofp, labs_sofp (s' := sb) (s := sa) hsofp, labs_append,
          labs_ridersS n1, labs_riders n1, List.nil_append]
      have eC : RunS (gul := gul) w sa ⟨[], t⟩ ((ridersS 0 RS).map (atO t) ++ ridersE RS) =
          RunS (gul := gul) w sa ⟨[], t⟩ (riders t RS) := by
        rw [ridersS_atO]
        refine RunS_reqEq w _ (riders_split _ RS hRA).symm ?_
        rw [labs_append, labs_ridersS n2, labs_riders n2, List.nil_append]
      rw [eA, ← eC]
      exact RunS_viaB_at (gul := gul) hok hfr hsoft hsofp hcond bo ho t bt hbt hpt w (ridersS 0 RS) (ridersS 0 RS)
        (ridersE RS) hEl hFl m2 (by rw [ridersS_atO]; exact hstep m2 hf)
        (by rw [fills_ridersS 0 sa.g.bo]; exact hf)

set_option maxHeartbeats 1600000 in
/-- **`[%5 p q]` toward a goal with a need that asks nothing** (Hoon lines 4163 to 4194, the case of lines 4178
to 4182: `+collapse-lazy-atom` handed back `~`): the block `[~ [%equ r-p r-q]~ %hop then]`, `q` toward `r-q` at
it, `+past`, `p` toward `r-p`, `+copy`.  The block reads the two registers and jumps to the goal's target; the
answer of the comparison is not kept. -/
theorem five_next_none (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {sa s4 s5 s6 sb : GenSf TM} {laz : Lazy LS} {th : Jmp}
    (hok : StOK sa) (hps : pre sa) (hG : GoalN sa laz th) (hn : noneEquivalentL laz = true)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg (sa.g.re + 1))) (jmp0 sa.g.bo)) region
      (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)], Termin.hop (jmp0 th.there)⟩) =
        some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg sa.g.re)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n5 p q) laz th sa sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨ta, tt⟩ := th
  have hta : ta = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM sa.g) tt = some bt := hbt
  have hst1 : HoonMap.get sa.soft tt = none := hG.th_soft
  have ht : tt < sa.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok2 : StOK (reS (reS sa)) := StOK_re (StOK_re hok)
  have X0 : CallExt sa (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
      Termin.hop (jmp0 tt)⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit (hNew := newOK_hop (t := jmp0 tt) List.nodup_nil rfl (by simp [jmp0])
      (jmpOK_nil rfl (par_nil_of_unp ⟨bt, hbt, hpt⟩)))
      (hcl := by intro x hx; simp [finTargets, jmp0] at hx; rw [hx]; exact hG.cel.thC.same rfl) _ ?_ ?_ ?_ ?_
    · intro x hx
      simp [finTargets, jmp0] at hx
      rw [hx]; exact ht
    · intro x hx
      simp [Opt.blockDefs, Opt.aliasDst] at hx
    · intro x hx
      simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      show x < sa.g.re + 1 + 1
      omega
    · intro x hx
      simp [finTargets, jmp0] at hx
      rw [hx]; exact hst1
  have hu0 : unproxy sa.g.cond sa.g.re = sa.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy sa.g.cond (sa.g.re + 1) = sa.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hb : HoonMap.get (unpM (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
      Termin.hop (jmp0 tt)⟩).g) sa.g.bo =
      some ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)], Termin.hop (jmp0 tt)⟩ := by
    rw [get_unpM_emitS]
    show (if sa.g.bo = sa.g.bo then some (⟨[], [Pole.equ (unproxy sa.g.cond sa.g.re)
      (unproxy sa.g.cond (sa.g.re + 1))], Termin.hop (jmp0 tt)⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1]
  have hfr : ∀ x, x < sa.g.bo → HoonMap.get (unpM (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
      Termin.hop (jmp0 tt)⟩).g) x = HoonMap.get (unpM (reS (reS sa)).g) x := by
    intro x hx
    rw [get_unpM_emitS]
    show (if x = sa.g.bo then _ else _) = _
    exact if_neg (Nat.ne_of_lt hx)
  have hND : ∀ y, sa.g.re ≤ y → NoDef (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
      Termin.hop (jmp0 tt)⟩) y := fun y hy =>
    NoDef.emitOf (sa := sa) (s := reS (reS sa)) hok hy rfl rfl rfl _ (by simp [Opt.blockDefs, Opt.aliasDst])
  have hG3 : GoalN (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)], Termin.hop (jmp0 tt)⟩)
      (ofSure (lazyReg (sa.g.re + 1))) (jmp0 sa.g.bo) := by
    refine ⟨rfl, ⟨_, hb, rfl⟩, hok.soft_none (Nat.le_refl _), fun x hx => (by cases hx), fun y hy => ?_, ?_,
      fun y hy => ?_, fun y hy => ?_, OwnG.ofSure _ ((Own.of_ge hok (Nat.le_refl _)).same rfl),
      CelG.ofSure _ (CelLab.emitS_new (reS (reS sa)) (by ops_celO))⟩
    · rw [mem_regs_thisS hy]
      show sa.g.re + 1 < sa.g.re + 1 + 1
      omega
    · rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
    · rw [mem_regs_thisS hy]; exact cond_none_of_ge hok (Nat.le_succ _)
    · rw [mem_regs_thisS hy]; exact hND _ (Nat.le_succ _)
  obtain ⟨hpb, PN, gb, RUN, _, _⟩ := pairB_core (gul := gul) env code hpre hE rp rq p q hp hq region
    (fun o h => unpM_lt hok h) X0 (hpre.same (s := sa) rfl hps) sa.g.re (sa.g.re + 1) sa.g.bo (Nat.le_succ _)
    (Nat.le_refl _) (by show sa.g.re < sa.g.re + 1 + 1; omega) (by omega)
    (cond_none_of_ge hok (Nat.le_refl _)) (hND _ (Nat.le_refl _)) hG3 h4 h5 h6 h7
    (fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl) (fun hs => ChainN.ofSame hs rfl)
  have PB : PostN sa sb laz ⟨[], tt⟩ region nex :=
    (PN laz.sure ⟨[], tt⟩
      (Jmps.emitOf (sa := sa) (s := reS (reS sa)) rfl rfl (Nat.le_refl _) _
        (fun t ht => Or.inr (by simpa [finTargets, jmp0] using ht)))
      (Defs.emitOf (sa := sa) (s := reS (reS sa)) hok rfl rfl rfl _
        (by simp [Opt.blockDefs, Opt.aliasDst]))
      (fun h => absurd (show sa.g.bo < sa.g.bo from h) (Nat.lt_irrefl _))
      (EJ.emitOf (sa := sa) (s := reS (reS sa)) (StOK_re (StOK_re hok)) rfl rfl _
        (fun t ht => Or.inr (by simpa [finTargets, jmp0] using ht)))
      (fun _ => (NoJmp.of_ge hok (Nat.le_refl _)).emitOf (s := reS (reS sa)) rfl rfl _ (fun hm => by
        have e : sa.g.bo = tt := List.mem_singleton.1 hm
        have h1 : tt < sa.g.bo := hG.th_lt hok
        omega))
      (fun hs => BornP.same hs (by rfl) _)
      (FamX.ofEmit (sa := sa) (s := reS (reS sa)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
        (by show sa.g.re ≤ sa.g.re + 1 + 1; omega) _
        (fun x hx => by
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases hx with rfl | rfl
          · exact Or.inl (Nat.le_refl _)
          · exact Or.inl (Nat.le_succ _))
        (fun x hx => Or.inl (by
          have e : x = sa.g.re + 1 := by simpa [lazyReg, flattenNeed] using hx
          omega))
        (fun x hx => Or.inl (by
          have e : x = sa.g.re := by simpa [lazyReg, flattenNeed] using hx
          omega)))
      (Names.ofEmit (sa := sa) (s := reS (reS sa)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
        (Nat.le_refl _) _
        (fun x hx => by
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases hx with rfl | rfl
          · exact Or.inl (Nat.le_refl _)
          · exact Or.inl (Nat.le_succ _)))
      (fun _ _ _ => by
        -- the form of the block `[~ [%equ r-p r-q]~ %hop then]` (`VwG.emit`): it reads the two registers, defines
        -- nothing and hops to the goal's target; the sure need asks nothing
        have hs : flattenNeed laz.sure.ned = [] := by
          have hn' := hn
          unfold noneEquivalentL at hn'
          simp only [Bool.and_eq_true, List.all_eq_true] at hn'
          have h := hn'.1
          unfold sureEmpty at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [h.1]
          rfl
        rw [hs]
        have hbl : renBlob (unproxy (reS (reS sa)).g.cond) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
            Termin.hop (jmp0 tt)⟩ = ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)], Termin.hop (jmp0 tt)⟩ := by
          show (⟨[], [Pole.equ (unproxy sa.g.cond sa.g.re) (unproxy sa.g.cond (sa.g.re + 1))],
            Termin.hop (jmp0 tt)⟩ : Blob) = _
          rw [hu0, hu1]
        exact Total.VwG.emit (s1 := sa) (s0 := reS (reS sa))
          (b := ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)], Termin.hop (jmp0 tt)⟩) (E := []) (t := tt) (gs := [])
          (sr := [sa.g.re + 1, sa.g.re]) rfl rfl rfl rfl rfl hok2 (by show sa.g.bo ≠ 0; omega)
          (fun x hx => by simp [finTargets, jmp0] at hx; rw [hx]; exact ht)
          (fun j hj => by simp [Opt.getJmps, jmp0] at hj; rw [hj])
          (fun i r hr _ _ => by
            rw [hbl] at hr
            rcases Total.readAt_iff.1 hr with ⟨op', hop, h⟩ | ⟨-, h⟩
            · rcases i with _ | i
              · simp at hop
                subst hop
                have h' : r ∈ [sa.g.re, sa.g.re + 1] := h
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢
                exact h'.symm
              · simp at hop
            · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at h)
          (fun x hx => by simpa [finTargets, jmp0] using hx)
          (fun r hr => by cases hr))).unsure hn
  refine ⟨hpb, PB, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.five
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        tbind (nommA libT gul ans n w.trace subj q) fun y => some (Tone.zero (eqCode x y)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  have hRA1 : RidersApart rs := (List.pairwise_cons.1 hRA).2
  obtain ⟨fq, fP, hE1⟩ := RUN w subj rs n f hW.tail hN hRA1 hO.pred hFp hFq
    (fun x hx => (ridesOn_five env.cod p q x.1 x.2.1 (hR x hx)).1)
    (fun x hx => (ridesOn_five env.cod p q x.1 x.2.1 (hR x hx)).2) hSp
    (fun vp hvp => by rw [hvp] at hS; exact tbind_isSome _ _ hS)
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) with
      | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz ⟨[], tt⟩) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := tbind_isSome _ _ hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE1
        cases tq with
        | one x => exact hE1
        | two x => exact hE1
        | zero vq =>
          refine hE1.trans ?_
          show RunSpec.blur (RunS (gul := gul) w (emitS (reS (reS sa)) ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
              Termin.hop (jmp0 tt)⟩) (jmp0 sa.g.bo) (riders sa.g.bo
                ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) :: (ofSure (lazyReg sa.g.re), vp, fP) :: rs))) =
            RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz ⟨[], tt⟩) (eqCode vp vq) whole rs)
          congr 1
          rw [KS_none hok hn rfl ⟨bt, hbt, hpt⟩ hst1 w _ whole rs
            (fun q hq r hr => ((hW.frames q hq).2 r hr).1) hN]
          have rQe : ∀ y, y ∈ lazyRegs (ofSure (lazyReg (sa.g.re + 1) : Sure LS)) → y = sa.g.re + 1 :=
            fun y hy => mem_regs_thisS hy
          have rPe : ∀ y, y ∈ lazyRegs (ofSure (lazyReg sa.g.re : Sure LS)) → y = sa.g.re :=
            fun y hy => mem_regs_thisS hy
          have hmem : ∀ l ∈ ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1),
              l = ofSure (lazyReg (sa.g.re + 1)) ∨ l = ofSure (lazyReg sa.g.re) ∨ l ∈ rs.map (·.1) := by
            intro l hl
            simp only [List.map_cons, List.mem_cons] at hl
            exact hl
          have hNC : NeedsOK (reS (reS sa)) (((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
            rcases hmem l hl with rfl | rfl | hl
            · exact ⟨fun y hy => by rw [rQe y hy]; show sa.g.re + 1 < sa.g.re + 1 + 1; omega,
                fun e he => by cases he⟩
            · exact ⟨fun y hy => by rw [rPe y hy]; show sa.g.re < sa.g.re + 1 + 1; omega,
                fun e he => by cases he⟩
            · exact ⟨fun y hy => by have := (hN l hl).1 y hy; show y < sa.g.re + 1 + 1; omega,
                (hN l hl).2⟩
          have hRA' : RidersApart ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
              (ofSure (lazyReg sa.g.re), vp, fP) :: rs) := by
            refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_,
              List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA1⟩⟩
            · have e1 := rQe x hx
              rcases List.mem_cons.1 hb with rfl | hb
              · have := rPe x hx'; omega
              · have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
            · have e1 := rPe x hx
              have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
          have hstep : ∀ m2, fills w.store (ridersS sa.g.bo ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
                (ofSure (lazyReg sa.g.re), vp, fP) :: rs)) = some m2 →
              blockStep w.O gul ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)], Termin.hop (jmp0 tt)⟩
                (ridersS sa.g.bo ((ofSure (lazyReg (sa.g.re + 1)), vq, fq) ::
                  (ofSure (lazyReg sa.g.re), vp, fP) :: rs)) w.st w.store w.trace ⟨[], sa.g.bo⟩ =
                some (.inr (w.st, m2, w.trace, ⟨[], tt⟩)) := by
            intro m2 hf
            obtain ⟨g1, g2⟩ := fills_two_get hN sa.g.bo w.store m2 vq vp fq fP hf
            rw [blockStep_equ _ _ _ _ _ _ _ _ _ m2 _ vp vq hf g2 g1]
            simp [finStep, jmp0]
          refine (viaB_riders hok2 hfr rfl rfl rfl _ hb rfl tt bt hbt hpt hst1 w _ hRA'
            (hNC.ridersE_lt hok2) (fun x hx => (hW.frames x hx).1) hstep).trans ?_
          rw [RunS_reS (StOK_re hok) w ⟨[], tt⟩ ht, RunS_reS hok w ⟨[], tt⟩ ht]
          refine (riders_two w sa ⟨[], tt⟩ (hok.not_label (by rw [hbt]; rfl)) [] _ _ vq vp fq fP rs).trans ?_
          exact RunS_drop_rider (gul := gul) hok tt ⟨bt, hbt, hpt⟩ hst1 w _ (Noun.cell vq vp) whole rs hW.tail hN
            (fun r hr => by simp [flattenNeed] at hr; omega) rfl

/-! ## 10. `[%5 p q]` toward a goal with a need, at both modes, and the law of `[%5 p q]` -/

/-- **`[%5 p q]` toward a goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open. -/
theorem five_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n5 p q)) env code sup (Nomm.n5 p q) := by
  intro laz th region sa sb nex h hps hok hG hE' hst
  rw [runLCS2] at h
  obtain ⟨rP, s2, h1, h⟩ := bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨rQ, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS sa)).symm.trans h2
  obtain ⟨ob, s3, h3, h⟩ := bind_some h
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  have h7 := (twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7
  have P0 : PostN sa (reS (reS sa)) laz th region ⟨laz, th⟩ :=
    PostN.same region (StOK_re (StOK_re hok)) hG hst rfl (by show sa.g.re ≤ sa.g.re + 1 + 1; omega)
      (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨a, s1, hc, h3⟩ := bind_some h3
  cases a with
  | none =>
    obtain ⟨e1, hn⟩ := collapseS_none hc
    rw [e1] at h3
    have h3 : (if th.args = [] then liftS (emit ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
        Termin.hop (jmp0 th.there)⟩) else fun _ => Option.none : CMS TM Nat) (reS (reS sa)) =
        some (ob, s3) := h3
    rw [if_pos hG.th_args] at h3
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact five_next_none (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps hG hn h4 h5 h6 h7
  | some x =>
    obtain ⟨r, o⟩ := x
    obtain ⟨PC, hKC, RC⟩ := collapse_stepS (gul := gul) region hc (StOK_re (StOK_re hok)) P0.goalN
      (hst.keys laz (by simp [goalNeeds])) (fun q hq p hp c hc => hE.sh sa q (hE' q hq) p hp c hc)
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
    obtain ⟨⟨z, o'⟩, s2, h2, h3⟩ := bind_some h3
    obtain ⟨e1, e2⟩ := forl_some PC.ok h2
    cases e1
    subst e2
    cases (emit_eq (forlS s1 r o) _ PC.ok.nodrop).symm.trans h3
    exact five_next (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region r o hok hG hst PC
      (PreOK.envIf _ _ hKC (PreOK.envIf.same (s := sa) rfl hps)) RC h4 h5 h6 h7

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem five_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n5 p q)) env code sup (Nomm.n5 p q) := by
  intro laz th region sa sb nex h hps hok hG hE' hst
  have h : liftS (runLCHR env snd true sup (Nomm.n5 p q) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨rP, s2, h1, h⟩ := liftS_bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨rQ, s2', h2, h⟩ := liftS_bind_some h
  cases (re_eq (reS sa)).symm.trans h2
  obtain ⟨ob, s3, h3, h⟩ := liftS_bind_some h
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  have P0 : PostN sa (reS (reS sa)) laz th region ⟨laz, th⟩ :=
    PostN.same region (StOK_re (StOK_re hok)) hG hst rfl (by show sa.g.re ≤ sa.g.re + 1 + 1; omega)
      (fun _ => rfl) rfl rfl rfl rfl
  have hps2 : SoftNone (reS (reS sa)) := PreOK.none.same (s := sa) rfl hps
  obtain ⟨a, s1, hc, h3⟩ := liftS_bind_some h3
  have hso1 : s1.soft = sa.soft := by
    obtain ⟨g', _, e⟩ := liftS_some hc
    rw [e]; rfl
  have hc := collapse_of_lift (StOK_re (StOK_re hok)) hps2 hc
  cases a with
  | none =>
    obtain ⟨e1, hn⟩ := collapseS_none hc
    rw [e1] at h3
    have h3 : liftS (if th.args = [] then emit ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
        Termin.hop (jmp0 th.there)⟩ else fun _ => Option.none : CM TM Nat) (reS (reS sa)) =
        some (ob, s3) := h3
    rw [if_pos hG.th_args] at h3
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact five_next_none (gul := gul) env code PreOK.none hE (runH env snd sup p) (runH env snd sup q) p q hp hq region
      hok hps hG hn h4 h5 h6 h7
  | some x =>
    obtain ⟨r, o⟩ := x
    obtain ⟨PC, hKC, RC⟩ := collapse_stepS (gul := gul) region hc (StOK_re (StOK_re hok)) P0.goalN
      (hst.keys laz (by simp [goalNeeds])) (fun q hq p hp c hc => hE.sh sa q (hE' q hq) p hp c hc)
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
    obtain ⟨⟨z, o'⟩, s2, h2, h3⟩ := liftS_bind_some h3
    obtain ⟨e1, e2⟩ := forl_some PC.ok h2
    cases e1
    subst e2
    cases (emit_eq (forlS s1 r o) _ PC.ok.nodrop).symm.trans h3
    exact five_next (gul := gul) env code PreOK.none hE (runH env snd sup p) (runH env snd sup q) p q hp hq region r o
      hok hG hst PC (PreOK.none.same hso1 hps) RC h4 h5 h6 h7

/-- **The law of `[%5 p q]` from the laws of `p` and `q`, `mono` `|`** (`runLCS2`), whatever soft calls are
open, in every class of needs. -/
theorem law_five (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n5 p q)) env code sup (Nomm.n5 p q) :=
  ⟨five_flatS env snd code sup p q hE hp.next hq.next, five_nextS env snd code sup p q hE hp.next hq.next⟩

/-- **The law of `[%5 p q]` from the laws of `p` and `q`, `mono` `&`** (`runH`). -/
theorem law_five_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n5 p q)) env code sup (Nomm.n5 p q) :=
  ⟨five_flatH env snd code sup p q hE hp.next hq.next, five_nextH env snd code sup p q hE hp.next hq.next⟩

end Formalization.SkaModel.RunSpec
