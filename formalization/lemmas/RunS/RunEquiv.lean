import lemmas.RunS.RunPrep
import lemmas.RunS.RunSixPre

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Requests up to order; the hop law and the ops law in rider form (track RN1, 2026-12-10)

(RUN) writes the requests of a run as one list, and a run reads the list block by block (`filter`).  Most of the
bookkeeping of the first proofs was about the place of a request in the list.  This file removes it.

1. `ReqEq L L'`: the two lists do the same to every store at every block.  A run does not tell them apart
   (`Run_reqEq`).  `ReqEq.append`, `ReqEq.swap` (two lists apart in their registers), `riders_split` (**the
   requests of the riders are their sure parts, then their entries**).
2. `hop_law`: **the law of an emitted hop block, in rider form**: the run of the new state from the new block
   with the riders at it is the run of the old state from the target with the riders at the target.
3. `Run_prep`: the run of a state with ops in front of its blocks against the run of the state without them
   (`runFrom_tail_prep` for `Run`), and `entryRel_same` for the blocks where nothing differs.
4. Small facts about `Post`, `NeedsOK`, registers of a need, proxies, maps.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. Requests up to order -/

/-- Two lists of requests do the same to every store at every block. -/
def ReqEq (L L' : List Req) : Prop :=
  ∀ (x : Nat) (m : Regs), fills m (L.filter (·.o == x)) = fills m (L'.filter (·.o == x))

theorem ReqEq.refl (L : List Req) : ReqEq L L := fun _ _ => rfl

theorem ReqEq.symm {L L' : List Req} (h : ReqEq L L') : ReqEq L' L := fun x m => (h x m).symm

theorem ReqEq.trans {A B C : List Req} (h1 : ReqEq A B) (h2 : ReqEq B C) : ReqEq A C :=
  fun x m => (h1 x m).trans (h2 x m)

theorem ReqEq.append {A A' B B' : List Req} (h1 : ReqEq A A') (h2 : ReqEq B B') : ReqEq (A ++ B) (A' ++ B') := by
  intro x m
  rw [List.filter_append, List.filter_append, fills_append, fills_append, h1 x m]
  congr 1; funext m1; exact h2 x m1

/-- No register of a request of `A` is a register of a request of `B`. -/
def Apart (A B : List Req) : Prop :=
  ∀ q ∈ A, ∀ e ∈ B, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned

theorem Apart.symm {A B : List Req} (h : Apart A B) : Apart B A :=
  fun q hq e he r hr hr' => h e he q hq r hr' hr

/-- **Two lists of requests apart in their registers, in either order.** -/
theorem ReqEq.swap {A B : List Req} (h : Apart A B) : ReqEq (A ++ B) (B ++ A) := by
  intro x m
  rw [List.filter_append, List.filter_append]
  exact fills_swap _ _ m (fun q hq e he => h q (List.mem_filter.1 hq).1 e (List.mem_filter.1 he).1)

/-- The same in front of a common tail. -/
theorem ReqEq.swap3 {A B : List Req} (C : List Req) (h : Apart A B) : ReqEq (A ++ (B ++ C)) (B ++ (A ++ C)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact (ReqEq.swap h).append (ReqEq.refl C)

/-- **A run does not tell apart two lists of requests that do the same at every block** and are the same at the
soft labels up to their forms. -/
theorem RunS_reqEqU {s : GenSf TM} (w : World σ) (j : Jmp)
    {L L' : List Req} (h : ReqEq L L') (hl : labsU s L = labsU s L') : RunS (gul := gul) w s j L = RunS (gul := gul) w s j L' := by
  rw [RunS_eq, RunS_eq]
  congr 1
  exact runSoft_frame (fun _ => True) (fun _ _ => rfl) (fun o _ m => (h.append (ReqEq.refl w.frames)) o m)
    (fun o _ => (HSame.of_labsU rfl rfl rfl (by rw [labsU_append, labsU_append, hl]) o).same _ _)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) _ _ _ _ trivial

/-- **A run does not tell apart two lists of requests that do the same at every block** and are the same at the
soft labels. -/
theorem RunS_reqEq {s : GenSf TM} (w : World σ) (j : Jmp)
    {L L' : List Req} (h : ReqEq L L') (hl : labs s L = labs s L') : RunS (gul := gul) w s j L = RunS (gul := gul) w s j L' :=
  RunS_reqEqU (gul := gul) w j h (labsU_of_labs hl)

/-- Two requests name no register in common. -/
def ApartR (q e : Req) : Prop := ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned

theorem ApartR.symm {q e : Req} (h : ApartR q e) : ApartR e q := fun r hr hr' => h r hr' hr

/-- Requests whose registers are all different are apart pairwise. -/
theorem pairwise_of_nodup : ∀ {L : List Req}, (regsOf L).Nodup → L.Pairwise ApartR
  | [], _ => List.Pairwise.nil
  | q :: L, h => by
    have h' : (flattenNeed q.sur.ned ++ regsOf L).Nodup := h
    obtain ⟨_, h2, h3⟩ := List.nodup_append.1 h'
    exact List.Pairwise.cons (fun e he r hr hr' => h3 r hr r (List.mem_flatMap.2 ⟨e, he, hr'⟩) rfl)
      (pairwise_of_nodup h2)

/-- **Requests apart pairwise are honoured alike in any order.** -/
theorem fills_perm {L1 L2 : List Req} (h : L1.Perm L2) : L1.Pairwise ApartR → ∀ m, fills m L1 = fills m L2 := by
  induction h with
  | nil => intro _ _; rfl
  | cons q _ ih =>
    intro hp m
    rw [fills_cons, fills_cons]
    congr 1; funext m1
    exact ih (List.pairwise_cons.1 hp).2 m1
  | swap x y l =>
    intro hp m
    obtain ⟨h1, _⟩ := List.pairwise_cons.1 hp
    have e := fills_swap [y] [x] m (fun q hq e he => by
      simp only [List.mem_singleton] at hq he
      subst hq; subst he
      exact h1 _ (by simp))
    have e1 : ∀ (a b : Req), fills m (a :: b :: l) = (fills m ([a] ++ [b])).bind (fills · l) := fun a b => by
      rw [← fills_append]; rfl
    rw [e1, e1, e]
  | trans h1 _ ih1 ih2 =>
    intro hp m
    rw [ih1 hp m]
    exact ih2 ((h1.pairwise_iff (fun h => ApartR.symm h)).1 hp) m

/-- Two lists of requests, one a reordering of the other, whose registers are all different, do the same at
every block. -/
theorem reqEq_of_perm {L1 L2 : List Req} (h : L1.Perm L2) (hp : L1.Pairwise ApartR) : ReqEq L1 L2 :=
  fun x m => fills_perm (h.filter _) (hp.filter _) m

/-- Whether riders are apart does not depend on their nouns. -/
theorem ridersApart_iff (rs : List Rider) :
    RidersApart rs ↔ (rs.map (·.1)).Pairwise fun a b => ∀ x ∈ lazyRegs a, x ∉ lazyRegs b := by
  unfold RidersApart; rw [List.pairwise_map]

/-- The registers of an entry of a need are registers of the need. -/
theorem entries_regs {v : Noun} {l : Lazy LS} {f : Form} {q : Req} (hq : q ∈ entries v l f) :
    ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs l := by
  intro x hx
  obtain ⟨q', hq', _, hs⟩ := entries_o hq
  exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)

theorem ridersE_cons (l : Lazy LS) (v : Noun) (f : Form) (rs : List Rider) :
    ridersE ((l, v, f) :: rs) = entries v l f ++ ridersE rs := by simp [ridersE]

/-- The registers of an entry of a rider are registers of the rider. -/
theorem ridersE_regs {rs : List Rider} {q : Req} (hq : q ∈ ridersE rs) :
    ∃ r ∈ rs, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs r.1 := by
  simp only [ridersE, List.mem_flatMap] at hq
  obtain ⟨r, hr, hq⟩ := hq
  exact ⟨r, hr, entries_regs hq⟩

/-- **The requests of the riders are their sure parts, then their entries**, when no register is in two riders. -/
theorem riders_split (t : Nat) : ∀ (rs : List Rider), RidersApart rs →
    ReqEq (riders t rs) (ridersS t rs ++ ridersE rs)
  | [], _ => ReqEq.refl _
  | (l, v, f) :: rs, h => by
    obtain ⟨hh, ht⟩ := List.pairwise_cons.1 h
    have ih := riders_split t rs ht
    have hap : Apart (entries v l f) (ridersS t rs) := by
      intro q hq e he x hx hx'
      simp only [ridersS, List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact hh r hr x (entries_regs hq x hx) (mem_lazyRegs.2 (Or.inl hx'))
    rw [riders_cons, about_eq, ridersE_cons]
    show ReqEq ([⟨t, l.sure, v, f⟩] ++ (entries v l f ++ riders t rs))
      ([⟨t, l.sure, v, f⟩] ++ (ridersS t rs ++ (entries v l f ++ ridersE rs)))
    exact (ReqEq.refl _).append (((ReqEq.refl _).append ih).trans (ReqEq.swap3 _ hap))

/-- The registers of a request of a need are registers of the need. -/
theorem about_regs {v : Noun} {t : Nat} {l : Lazy LS} {f : Form} {q : Req} (hq : q ∈ about v t l f) :
    ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs l := by
  intro x hx
  rw [← regsOf_about v t l f]
  simp only [regsOf, List.mem_flatMap]
  exact ⟨q, hq, hx⟩

/-- **Two riders apart in their registers, in either order.** -/
theorem riders_swap (t : Nat) (l1 : Lazy LS) (v1 : Noun) (f1 : Form) (l2 : Lazy LS) (v2 : Noun) (f2 : Form)
    (rs : List Rider) (h : ∀ x ∈ lazyRegs l1, x ∉ lazyRegs l2) :
    ReqEq (riders t ((l1, v1, f1) :: (l2, v2, f2) :: rs)) (riders t ((l2, v2, f2) :: (l1, v1, f1) :: rs)) := by
  rw [riders_cons, riders_cons, riders_cons, riders_cons]
  exact ReqEq.swap3 _ (fun q hq e he x hx hx' => h x (about_regs hq x hx) (about_regs he x hx'))

/-! ## 2. The hop law -/

/-- A request, at the block `o`. -/
def atO (o : Nat) (q : Req) : Req := ⟨o, q.sur, q.v, q.f⟩

theorem fills_atO (o : Nat) : ∀ (S : List Req) (m : Regs), fills m (S.map (atO o)) = fills m S
  | [], _ => rfl
  | q :: S, m => by
    rw [List.map_cons, fills_cons, fills_cons]
    have e : fillReq m (atO o q) = fillReq m q := rfl
    rw [e]
    congr 1; funext m1; exact fills_atO o S m1

theorem filter_atO_self (o : Nat) (S : List Req) : (S.map (atO o)).filter (·.o == o) = S.map (atO o) :=
  List.filter_eq_self.2 (fun q hq => by
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 hq
    simp [atO])

theorem filter_atO_ne {o x : Nat} (h : o ≠ x) (S : List Req) : (S.map (atO o)).filter (·.o == x) = [] :=
  filter_o_nil (fun q hq => by
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 hq
    exact h)

theorem ridersS_atO (o t : Nat) (rs : List Rider) : (ridersS t rs).map (atO o) = ridersS o rs := by
  simp [ridersS, atO]

theorem renBlob_hop (u : Nat → Nat) (j : Jmp) (h : j.args = []) :
    renBlob u ⟨[], [], Termin.hop j⟩ = ⟨[], [], Termin.hop ⟨[], j.there⟩⟩ := by
  cases j; simp only at h; subst h; rfl

theorem labs_ridersS {s : GenSf TM} {t : Nat} (h : HoonMap.get s.sofp t = none) (rs : List Rider) :
    labs s (ridersS t rs) = [] :=
  labs_nil_of (fun q hq => by
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨r, _, rfl⟩ := hq; exact h)

/-- The requests of the riders at soft labels are those of their entries, when the block is no soft label. -/
theorem labs_riders {s : GenSf TM} {t : Nat} (h : HoonMap.get s.sofp t = none) : ∀ (rs : List Rider),
    labs s (riders t rs) = labs s (ridersE rs)
  | [] => rfl
  | (l, v, f) :: rs => by
    rw [riders_cons, ridersE_cons, labs_append, labs_append, labs_riders h rs, about_eq]
    congr 1
    show labs s ([⟨t, l.sure, v, f⟩] ++ entries v l f) = _
    rw [labs_append, labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact h), List.nil_append]

/-- A block at or above `bo-gen` is no soft label. -/
theorem StOK.sofp_none {s : GenSf TM} (hok : StOK s) {o : Nat} (h : s.g.bo ≤ o) : HoonMap.get s.sofp o = none := by
  cases hp : HoonMap.get s.sofp o with
  | none => rfl
  | some p => exact absurd (hok.soft.lab o p hp).1 (Nat.not_lt.2 h)

/-- **An emitted hop block**, the requests `S` honoured at it on the one side and at its target on the other, the
other requests `E` and those of the other frames at old blocks. -/
theorem RunS_hop_at {s : GenSf TM} (hok : StOK s) (th : Jmp) (ha : th.args = [])
    (b : Blob) (hb : HoonMap.get (unpM s.g) th.there = some b) (hpar : b.par = [])
    (w : World σ) (S E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop th⟩) (jmp0 s.g.bo) (S.map (atO s.g.bo) ++ E) =
      RunS (gul := gul) w s th (S.map (atO th.there) ++ E) := by
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have zE : E.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hE q hq))
  have zF : w.frames.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hF q hq))
  have l1 : labs s (S.map (atO s.g.bo)) = [] :=
    labs_nil_of (fun q hq => by obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq; exact hok.sofp_none (Nat.le_refl _))
  have l2 : labs s (S.map (atO th.there)) = [] :=
    labs_nil_of (fun q hq => by
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      exact hok.not_label (o := th.there) (by rw [hb]; rfl))
  rw [jmp_eta th ha]
  refine RunS_hop (s' := emitS s ⟨[], [], Termin.hop ⟨[], th.there⟩⟩) hok
    (fun o ho => by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt ho)]) s.g.bo th.there b
    (by rw [get_unpM_emitS, if_pos rfl]; rfl) (hok.soft_none (Nat.le_refl _)) hb hpar w w rfl rfl rfl _ _
    (fun x _ => HSame.of_labs rfl rfl rfl (by show labs s _ = labs s _; simp only [labs_append, l1, l2]) x) ?_ ?_
  · simp only [List.filter_append, filter_atO_self, filter_atO_ne (Nat.ne_of_gt ht), zE, zF, List.append_nil,
      List.nil_append]
    simp only [fills_append, fills_atO, Option.bind_assoc]
  · intro x hx hxt m
    simp only [List.filter_append, filter_atO_ne (Nat.ne_of_gt hx), filter_atO_ne (Ne.symm hxt)]

/-- **The law of an emitted hop block**, in rider form: the run of the new state from the new block with the
riders at it is the run of the old state from the target with the riders at the target. -/
theorem hop_law {s : GenSf TM} (hok : StOK s) (th : Jmp) (ha : th.args = [])
    (hb : ∃ b, HoonMap.get (unpM s.g) th.there = some b ∧ b.par = [])
    (w : World σ) (rs : List Rider) (hRA : RidersApart rs) (hE : ∀ q ∈ ridersE rs, q.o < s.g.bo)
    (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop th⟩) (jmp0 s.g.bo) (riders s.g.bo rs) = RunS (gul := gul) w s th (riders th.there rs) := by
  obtain ⟨b, hb, hpar⟩ := hb
  have n1 : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get s.sofp th.there = none := hok.not_label (by rw [hb]; rfl)
  rw [RunS_reqEq (s := emitS s ⟨[], [], Termin.hop th⟩) w _ (riders_split _ rs hRA)
      (show labs s _ = labs s _ by rw [labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]),
    RunS_reqEq w _ (riders_split _ rs hRA)
      (by rw [labs_riders n2, labs_append, labs_ridersS n2, List.nil_append])]
  have := RunS_hop_at (gul := gul) hok th ha b hb hpar w (ridersS th.there rs) (ridersE rs) hE hF
  rwa [ridersS_atO, ridersS_atO] at this

/-! ## 3. Ops in front of blocks -/

/-- An entry where nothing differs: the same requests on stores that agree below `N`, no ops. -/
theorem entryRel_same {N : Nat} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) {L L' : List Req} {a a' : Regs}
    (h : fills a L = fills a L') (hA : Agree N a a') :
    EntryRel O scry N (fun _ => True) [] st tr (fills a L) a' L' :=
  entryRel_of_sem (OpsSem.nil N _) O scry st tr L L' L' a a' (FRel.fills _ hA) (fun _ _ => trivial)
    (by rw [List.append_nil]; exact h)

/-- **The run of a state with ops in front of its blocks**, against the run of the state without them, from a
block `o` without parameters that is no block of a bond: the same, when at every block the entry of the one side
is the entry of the other (`EntryRel`), on stores that agree below `re-gen` and meet `P`; at `o` itself from the
store of the world.  The soft calls and the soft labels are the same, no op is in front of the block of a bond,
the requests at soft labels are the same, on registers below `re-gen`. -/
theorem RunS_prep {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp)
    (hcond : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hK : ∀ x e, HoonMap.get s.soft x = some e → K x = [])
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (L L' : List Req)
    (hlab : labsU s (L' ++ w.frames) = labsU s (L ++ w.frames))
    (hreg : ∀ q ∈ labs s (L ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hE : ∀ x, x ≠ o → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' → P a' →
      EntryRel w.O gul s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a'
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O gul s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      w.store ((L' ++ w.frames).filter (·.o == o))) :
    RunS (gul := gul) w s' (jmp0 o) L' = RunS (gul := gul) w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prep hP (fun x => x < s.g.bo ∧ rank x < rank o) K o bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (by rw [hsoft]; exact hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ w.st w.store w.store w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx st tr a a' hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) st tr a a' hA hp
  · intro x hx
    exact hookOK_of hok (Nat.le_refl _) hP _ K w.O gul
      (fun y _ => by rw [hsoft]) hcond (fun y e _ he => hK y e he)
      (fun y e _ _ => by rw [pend_sofp hsofp, pend_of_labsU hlab]) hreg
      (fun y e hy he hk => ⟨hok.soft.out y e he hk, Nat.lt_trans (hrankS y e he hk) hy.2⟩) x hx

/-! ## 4. Small facts that the laws and the cases read -/

theorem Post.ent_o {sa sb : GenSf TM} {g : CGoalL LS} {rg : List Nat} {nx : NextL LS} (P : Post sa sb g rg nx) (v : Noun) (f : Form) (q : Req)
    (hq : q ∈ entries v nx.laz f) : sa.g.bo ≤ q.o ∧ q.o < sb.g.bo := by
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := P.ent q' hq'
  rw [ho] at this
  exact ⟨this.1, this.2.lt P.ok⟩

theorem Post.ent_regs {sa sb : GenSf TM} {g : CGoalL LS} {rg : List Nat} {nx : NextL LS} (P : Post sa sb g rg nx) (v : Noun) (f : Form) (q : Req)
    (hq : q ∈ entries v nx.laz f) (x : Nat) (hx : x ∈ flattenNeed q.sur.ned) : sa.g.re ≤ x ∧ x < sb.g.re := by
  obtain ⟨q', hq', _, hs⟩ := entries_o hq
  exact P.regs x (mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩))

theorem NeedsOK.ridersE_lt {s : GenSf TM} {rs : List Rider} (hN : NeedsOK s (rs.map (·.1)))
    (hok : StOK s) : ∀ q ∈ ridersE rs, q.o < s.g.bo := by
  intro q hq
  simp only [ridersE, List.mem_flatMap] at hq
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨q', hq', ho, _⟩ := entries_o hq
  have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
  rw [ho] at this
  exact this

theorem NeedsOK.sure_lt {s : GenSf TM} {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) :
    ∀ r ∈ rs, ∀ x ∈ flattenNeed r.1.sure.ned, x < s.g.re :=
  fun r hr x hx => (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (mem_lazyRegs.2 (Or.inl hx))

theorem RunNex_eta (w : World σ) (s : GenSf TM) (nex : NextL LS) (v : Noun) (f : Form) (more : List Req)
    (h : nex.th.args = []) :
    RunNex (gul := gul) w s nex v f more = Run (gul := gul) w s ⟨[], nex.th.there⟩ (about v nex.th.there nex.laz f ++ more) := by
  unfold RunNex
  rw [← jmp_eta nex.th h]

theorem lazyRegs_eq (l : Lazy LS) :
    lazyRegs l = flattenNeed l.sure.ned ++ regsOf (entries (A 0) l whole) := by
  unfold lazyRegs
  rw [about_eq, List.flatMap_cons]
  rfl


theorem put_same {ν : Type} (m : TM ν) (k : Nat) (v : ν) (h : HoonMap.get m k = some v) :
    HoonMap.put m k v = m := by
  apply TreapMap.ext
  intro x
  have e : ∀ (m : TM ν) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  rw [e, e, HoonMap.get_put]
  split
  · rename_i hx; rw [hx, h]
  · rfl

theorem liftS_some {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (h : liftS m s = some (a, s')) :
    ∃ g', m s.g = some (a, g') ∧ s' = ⟨g', s.soft, s.sofp⟩ := by
  obtain ⟨h1, h2⟩ := liftS_soft h
  refine ⟨s'.g, h2, ?_⟩
  have h3 := liftS_sofp h
  cases s' with
  | mk g' sf sp => simp only at h1 h3; subst h1; subst h3; rfl

theorem getCond_eq {s s' : GenSf TM} {c : TM (Nat × List Nat)} (h : liftS getCond s = some (c, s')) :
    c = s.g.cond ∧ s' = s := by
  have h' : some (s.g.cond, (⟨s.g, s.soft, s.sofp⟩ : GenSf TM)) = some (c, s') := h
  cases h'
  exact ⟨rfl, rfl⟩

theorem cond_none_of_ge {s : GenSf TM} (hok : StOK s) {x : Nat} (h : s.g.re ≤ x) :
    HoonMap.get s.g.cond x = none := by
  cases e : HoonMap.get s.g.cond x with
  | none => rfl
  | some v => have := (hok.cond x v e).1; omega

theorem unproxy_fix {cond : TM (Nat × List Nat)} {x : Nat} (h : HoonMap.get cond x = none) : unproxy cond x = x := by
  unfold unproxy; rw [h]

theorem lazyRegs_ofSure (s : Sure LS) : lazyRegs (ofSure s) = flattenNeed s.ned := by
  simp [lazyRegs, about, ofSure, entries]

theorem filterMap_id_map_some (l : List Nat) : (l.map some).filterMap id = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem map_some_fix {u : Nat → Nat} {l : List Nat} (h : ∀ x ∈ l, u x = x) :
    (l.map some).map (Option.map u) = l.map some := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Option.map_some, h a (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]

/-- The block of a copy and the join block name no proxy: the open code has them as they are. -/
theorem renBlob_copy (u : Nat → Nat) (l : List Nat) (b : Nat) (h : ∀ x ∈ l, u x = x) :
    renBlob u ⟨[], [], Termin.hop ⟨l.map some, b⟩⟩ = ⟨[], [], Termin.hop ⟨l.map some, b⟩⟩ := by
  simp only [renBlob, renFin, renJmp, List.map_nil, map_some_fix h]

theorem renBlob_joinB (u : Nat → Nat) (l : List Nat) (t : Nat) (h : ∀ x ∈ l, u x = x) :
    renBlob u ⟨l, [], Termin.hop ⟨[], t⟩⟩ = ⟨l, [], Termin.hop ⟨[], t⟩⟩ := by
  simp only [renBlob, renFin, renJmp, List.map_nil, map_fix h]

theorem liftS_bind {α β : Type} (x : CM TM α) (f : α → CM TM β) :
    liftS (x >>= f) = (liftS x >>= fun a => liftS (f a) : CMS TM β) := by
  funext s
  simp only [liftS, bind, StateT.bind]
  cases x s.g <;> rfl

end Formalization.SkaModel.RunSpec
