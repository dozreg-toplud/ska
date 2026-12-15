import lemmas.Run.RunForkUse

/-! # The path of `+fork` in `%6`: the two branches after `+sect` (track RN1, 2026-12-11)

0. What the two calls leave, one after the other: `made_branches` (the proxies that `+sect` threads),
   `cond_none_after`, `ForkedL.raw_after`, `unp_after`, `ents_after`.
1. `ForkedL.thread`: the threading of `+sect` on the path of `+fork`, for either branch: the instance of
   `thread_core` (`RunBranch.lean`) from what the two calls hand back (`PostN`, `Struct`), for the requests of the
   case (old requests, and the needs of the two branches).
2. `ForkedL.run_over`: a run that holds the register forked on, not `0`, in the state after the no branch does
   not see what the yes branch changes.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

/-! ## 0. The two branches, one after the other -/

/-- **The proxies that the two branches made** (`sectMade`, in the state between the branches and the test) are
proxies after both; those of the yes branch are registers that it made, those of the no branch registers that it
made. -/
theorem made_branches {sI sR sQ : GenSf TM} {l1 l0 : Lazy LS} {t1 t0 : Jmp} {rb : List Nat} {nex1 nex0 : NextL LS}
    (P1 : PostN sI sR l1 t1 rb nex1) (P0 : PostN sR sQ l0 t0 rb nex0)
    (hc : ∀ k, k < sR.g.re → HoonMap.get sQ.g.cond k = HoonMap.get sR.g.cond k) (j0 j1 : Jmp) (rb' : List Nat)
    (y : Bool) (k : Nat) (e : Nat × List Nat)
    (h : HoonMap.get (sectMade (sixMid sQ j0 j1 rb').g sI.g.cond sR.g.cond y) k = some e) :
    HoonMap.get sQ.g.cond k = some e ∧
      (if y = true then sR.g.re ≤ k ∧ k < sQ.g.re else sI.g.re ≤ k ∧ k < sR.g.re) := by
  cases y with
  | true =>
    have h' : HoonMap.get (difM sQ.g.cond sR.g.cond) k = some e := h
    obtain ⟨a, b⟩ := get_difM _ _ k e h'
    refine ⟨a, ?_⟩
    rw [if_pos rfl]
    rcases P0.cond k e a with h1 | h1
    · rw [b] at h1; cases h1
    · exact ⟨h1.1, (P0.ok.cond k e a).1⟩
  | false =>
    have h' : HoonMap.get (difM sR.g.cond sI.g.cond) k = some e := h
    obtain ⟨a, b⟩ := get_difM _ _ k e h'
    have hk : sI.g.re ≤ k := by
      rcases P1.cond k e a with h1 | h1
      · rw [b] at h1; cases h1
      · exact h1.1
    have hlt := (P1.ok.cond k e a).1
    refine ⟨by rw [hc k hlt]; exact a, ?_⟩
    rw [if_neg (by decide)]
    exact ⟨hk, hlt⟩

/-- A register of the state before the branches that is no proxy there is none after both. -/
theorem cond_none_after {sI sR sQ : GenSf TM} {l1 l0 : Lazy LS} {t1 t0 : Jmp} {rb : List Nat}
    {nex1 nex0 : NextL LS} (P1 : PostN sI sR l1 t1 rb nex1) (P0 : PostN sR sQ l0 t0 rb nex0) {r : Nat}
    (hlt : r < sI.g.re) (h : HoonMap.get sI.g.cond r = none) : HoonMap.get sQ.g.cond r = none := by
  have := P1.re_le
  cases e : HoonMap.get sQ.g.cond r with
  | none => rfl
  | some v =>
    rcases P0.cond r v e with h0 | h0
    · rcases P1.cond r v h0 with h1 | h1
      · rw [h] at h1; cases h1
      · have := h1.1; omega
    · have := h0.1; omega

/-- A block of the state after `+fork` that is no kid is the same raw block after the two branches. -/
theorem ForkedL.raw_after (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {gR gQ : Gen TM} {t1 t0 : Nat → Prop}
    {rb : List Nat} {nex1 nex0 : NextL LS} (S1 : Struct { gF with id := gF.id + 1 } gR [l1] t1 rb nex1)
    (S0 : Struct gR gQ [l0] t0 rb nex0) {x : Nat} (hx : x < gF.bo) (hn : ∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) :
    HoonMap.get gQ.blocks x = HoonMap.get gF.blocks x := by
  have hb : gF.bo ≤ gR.bo := S1.loc.bo_le
  rw [S0.loc.raw x (by omega) (fun h => by
    obtain ⟨d, hd, e⟩ := (F.ent0 _).1 h; exact (hn d hd).1 e)]
  exact S1.loc.raw x hx (fun h => by obtain ⟨d, hd, e⟩ := (F.ent1 _).1 h; exact (hn d hd).2 e)

/-- The same of the open code. -/
theorem ForkedL.unp_after (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {sR sQ : GenSf TM} {t1 t0 : Jmp}
    {rb : List Nat} {nex1 nex0 : NextL LS}
    (P1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 t1 rb nex1) (P0 : PostN sR sQ l0 t0 rb nex0)
    {x : Nat} (hx : x < gF.bo) (hn : ∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) :
    HoonMap.get (unpM sQ.g) x = HoonMap.get (unpM gF) x := by
  have hb : gF.bo ≤ sR.g.bo := P1.bo_le
  rw [P0.frame x (by omega) (fun q hq e => by
    obtain ⟨d, hd, e'⟩ := (F.ent0 _).1 ⟨l0, List.mem_singleton.2 rfl, q, hq, e⟩; exact (hn d hd).1 e')]
  exact P1.frame x hx (fun q hq e => by
    obtain ⟨d, hd, e'⟩ := (F.ent1 _).1 ⟨l1, List.mem_singleton.2 rfl, q, hq, e⟩; exact (hn d hd).2 e')

/-- **Where the entries and the registers of the needs of the two branches are**: an entry of the yes branch is
at a block that it made or at a yes kid, an entry of the no branch at a block that it made or at a no kid; the
registers are made after the register forked on. -/
theorem ForkedL.ents_after (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {sR sQ : GenSf TM} {t1 t0 : Jmp}
    {rb : List Nat} {nex1 nex0 : NextL LS}
    (P1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 t1 rb nex1) (P0 : PostN sR sQ l0 t0 rb nex0) :
    (∀ v q, q ∈ entries v nex0.laz → (sR.g.bo ≤ q.o ∧ q.o < sQ.g.bo) ∨ ∃ d ∈ L, q.o = d.k0) ∧
    (∀ v q, q ∈ entries v nex1.laz → (gF.bo ≤ q.o ∧ q.o < sR.g.bo) ∨ ∃ d ∈ L, q.o = d.k1) ∧
    (∀ r ∈ lazyRegs nex0.laz, s.g.re < r ∧ r < sQ.g.re) ∧
    (∀ r ∈ lazyRegs nex1.laz, s.g.re < r ∧ r < sQ.g.re) := by
  have hbF := F.bounds
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have hr0 := P0.re_le
  refine ⟨fun v q hq => ?_, fun v q hq => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨q', hq', ho, _⟩ := entries_o hq
    obtain ⟨a, b⟩ := P0.ent q' hq'
    rw [ho] at a b
    rcases a with a | ⟨e, he, heo⟩
    · exact Or.inl ⟨a, unpM_lt P0.ok b⟩
    · exact Or.inr ((F.ent0 _).1 ⟨l0, List.mem_singleton.2 rfl, e, he, heo⟩)
  · obtain ⟨q', hq', ho, _⟩ := entries_o hq
    obtain ⟨a, b⟩ := P1.ent q' hq'
    rw [ho] at a b
    rcases a with a | ⟨e, he, heo⟩
    · exact Or.inl ⟨a, unpM_lt P1.ok b⟩
    · exact Or.inr ((F.ent1 _).1 ⟨l1, List.mem_singleton.2 rfl, e, he, heo⟩)
  · obtain ⟨a, b⟩ := P0.regs r hr
    rcases a with a | a
    · exact ⟨by omega, b⟩
    · exact ⟨(F.regs_range (Or.inl a)).1, b⟩
  · obtain ⟨a, b⟩ := P1.regs r hr
    rcases a with a | a
    · have : gF.re ≤ r := a
      exact ⟨by omega, by omega⟩
    · exact ⟨(F.regs_range (Or.inr a)).1, by omega⟩

/-! ## 1. The threading, for either branch -/

set_option maxHeartbeats 3200000 in
/-- **The threading of `+sect` on the path of `+fork`.**  `sR` is the state after the no branch (toward the copy
`l1` at `bo-gen + 1`), `sQ` after the yes branch (toward `l0` at `bo-gen`), `gS` after the threading.  The
register forked on holds `c`; `y` is the branch that `c` takes, `yb` its block (`yes` or `nuh`).  Every request is
an old one (at a block of the state before the case or at a block made after the branches, on registers of the
state before), or a request of the need of one of the branches, and the requests of the need of the branch taken
are all there.  Then the code after the threading and the code before it run the same from `yb`. -/
theorem ForkedL.thread (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th)
    {sR sQ : GenSf TM} {rid : Nat} {region : List Nat} {nex1 nex0 : NextL LS}
    (P1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 (jmp0 (s.g.bo + 1)) (rid :: region) nex1)
    (S1 : Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (rid :: region) nex1)
    (P0 : PostN sR sQ l0 (jmp0 s.g.bo) (rid :: region) nex0)
    (S0 : Struct sR.g sQ.g [l0] (· = s.g.bo) (rid :: region) nex0)
    (hproxQ : Prox sQ.g)
    (hprox2 : ∀ k e, HoonMap.get sQ.g.cond k = some e → HoonMap.get sQ.g.cond e.1 = none)
    {gS : Gen TM}
    (hsect : sectThread rid s.g.bo (s.g.bo + 1) gF.cond sR.g.cond
      (sixMid sQ nex0.th nex1.th (rid :: region)).g = some ((), gS))
    (y : Bool) (c : Noun) {yb ybO : Nat} {nexY nexO : NextL LS}
    (hyc : (y = true ∧ c = A 0 ∧ yb = sQ.g.bo ∧ nexY = nex0 ∧ ybO = sQ.g.bo + 1 ∧ nexO = nex1) ∨
      (y = false ∧ c ≠ A 0 ∧ yb = sQ.g.bo + 1 ∧ nexY = nex1 ∧ ybO = sQ.g.bo ∧ nexO = nex0))
    {O : Oracle σ} {scry : Noun} {rq : List Req}
    (hrq : ∀ q ∈ rq, ((∀ r ∈ flattenNeed q.sur.ned, r < s.g.re) ∧ (q.o < s.g.bo ∨ sQ.g.bo ≤ q.o)) ∨
      (∃ v, q ∈ about v yb nexY.laz) ∨ (∃ v, q ∈ about v ybO nexO.laz))
    (hhave : ∀ q ∈ about (A 0) yb nexY.laz, ∃ q' ∈ rq, q'.o = q.o ∧ q'.sur = q.sur)
    (st : σ) (m : Regs) (tr : Trace) (hm : HoonMap.get m s.g.re = some (some c)) :
    runFrom O (unpM gS) rq scry st m tr (jmp0 yb) =
      runFrom O (unpM (sixMid sQ nex0.th nex1.th (rid :: region)).g) rq scry st m tr (jmp0 yb) := by
  have hbF := F.bounds
  have hokI : StOK (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM) := by
    have h := F.ok hG
    exact ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses⟩
  have hokR := P1.ok
  have hokQ := P0.ok
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have hb0 := P0.bo_le
  have hr0 := P0.re_le
  have G0 := F.goal0 hok hG
  have G1 := F.goal1 hok hG
  have hk0 : ∀ d ∈ L, s.g.bo + 3 ≤ d.k0 ∧ d.k0 < gF.bo := fun d hd => (F.kid_range hd).1
  have hk1 : ∀ d ∈ L, s.g.bo + 3 ≤ d.k1 ∧ d.k1 < gF.bo := fun d hd => (F.kid_range hd).2.1
  -- the raw kid blocks
  have rawR0 : ∀ d ∈ L, HoonMap.get sR.g.blocks d.k0 = HoonMap.get gF.blocks d.k0 := fun d hd =>
    S1.loc.raw d.k0 (hk0 d hd).2 (fun h => by
      obtain ⟨d', hd', e⟩ := (F.ent1 _).1 h
      exact F.k01 hd hd' e)
  have old0 := F.old0 rawR0
  have old1 := F.old1 (g := gF) (fun _ _ => rfl)
  have hrawF : ∀ x, x < gF.bo → (∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) →
      HoonMap.get sQ.g.blocks x = HoonMap.get gF.blocks x := fun x hx hn => F.raw_after S1 S0 hx hn
  have hfrU : ∀ x, x < gF.bo → (∀ d ∈ L, x ≠ d.k0 ∧ x ≠ d.k1) →
      HoonMap.get (unpM sQ.g) x = HoonMap.get (unpM gF) x := fun x hx hn => F.unp_after P1 P0 hx hn
  -- the registers of the copies are no proxies after the branches
  have ncQ : ∀ r, r ∈ lazyRegs l0 ∨ r ∈ lazyRegs l1 → HoonMap.get sQ.g.cond r = none := fun r hr =>
    cond_none_after P1 P0 (r := r) (F.regs_range hr).2 (by
      rcases hr with hr | hr
      · exact G0.ncond r hr
      · exact G1.ncond r hr)
  -- the proxies that the branches made
  have made : ∀ y1 k e,
      HoonMap.get (sectMade (sixMid sQ nex0.th nex1.th (rid :: region)).g gF.cond sR.g.cond y1) k = some e →
      HoonMap.get sQ.g.cond k = some e ∧
        (if y1 = true then sR.g.re ≤ k ∧ k < sQ.g.re else gF.re ≤ k ∧ k < sR.g.re) := fun y1 k e h =>
    made_branches P1 P0 (fun k hk => S0.loc.cond k hk (fun h => h)) _ _ _ y1 k e h
  -- where the entries and the registers of the needs of the branches are
  obtain ⟨ent0, ent1, reg0, reg1⟩ := F.ents_after P1 P0
  have ha0 := P0.th_args
  have ha1 := P1.th_args
  have ht0 : nex0.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P0.th_blk; exact unpM_lt hokQ (by rw [hb]; rfl)
  have ht1 : nex1.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P1.th_blk
    have := unpM_lt hokR (by rw [hb]; rfl)
    omega
  -- the same of the branch taken and of the other, whichever they are
  have hyb : sQ.g.bo ≤ yb ∧ sQ.g.bo ≤ ybO ∧ yb ≠ ybO := by
    rcases hyc with ⟨_, _, rfl, _, rfl, _⟩ | ⟨_, _, rfl, _, rfl, _⟩ <;> omega
  have entY : ∀ v q, q ∈ entries v nexY.laz → s.g.bo + 3 ≤ q.o := by
    intro v q hq
    rcases hyc with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
    · rcases ent0 v q hq with h | ⟨d, hd, h⟩
      · omega
      · rw [h]; exact (hk0 d hd).1
    · rcases ent1 v q hq with h | ⟨d, hd, h⟩
      · omega
      · rw [h]; exact (hk1 d hd).1
  have entO : ∀ v q, q ∈ entries v nexO.laz → s.g.bo + 3 ≤ q.o := by
    intro v q hq
    rcases hyc with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · rcases ent1 v q hq with h | ⟨d, hd, h⟩
      · omega
      · rw [h]; exact (hk1 d hd).1
    · rcases ent0 v q hq with h | ⟨d, hd, h⟩
      · omega
      · rw [h]; exact (hk0 d hd).1
  have regY : ∀ r ∈ lazyRegs nexY.laz, s.g.re < r ∧ r < sQ.g.re := by
    rcases hyc with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
    · exact reg0
    · exact reg1
  -- no request is at the join
  have hrqJ : rq.filter (·.o == s.g.bo + 2) = [] := by
    refine filter_o_nil (fun q hq => ?_)
    rcases hrq q hq with ⟨_, h⟩ | ⟨v, h⟩ | ⟨v, h⟩
    · omega
    · rw [about_eq, List.mem_cons] at h
      rcases h with rfl | h
      · show yb ≠ s.g.bo + 2; omega
      · have := entY v q h; omega
    · rw [about_eq, List.mem_cons] at h
      rcases h with rfl | h
      · show ybO ≠ s.g.bo + 2; omega
      · have := entO v q h; omega
  -- the requests of the need of the branch taken are there
  have hreq : ∀ x d, ReqAt nexY x d → (∃ q ∈ rq, q.o = x ∧ d ∈ flattenNeed q.sur.ned) ∨
      (x = nexY.th.there ∧ ∃ q ∈ rq, q.o = yb ∧ d ∈ flattenNeed q.sur.ned) := by
    rintro x d ⟨q, hq, hqo, hd⟩
    rw [about_eq, List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨q', hq', ho', hs'⟩ := hhave ⟨yb, nexY.laz.sure, A 0⟩ (by rw [about_eq]; exact List.mem_cons_self ..)
      exact Or.inr ⟨hqo.symm, q', hq', ho', by rw [hs']; exact hd⟩
    · obtain ⟨q', hq', ho', hs'⟩ := hhave q (by rw [about_eq]; exact List.mem_cons_of_mem _ hq)
      exact Or.inl ⟨q', hq', ho'.trans hqo, by rw [hs']; exact hd⟩
  -- a request on a definition that a proxy of the branch taken has from outside is on its spine
  have rqc : ∀ (ga : Gen TM) (hi hiRe : Nat) (Ent G Gd M : Nat → Prop) (E : Nat),
      BranchAt ga sQ.g hi hiRe Ent E (rid :: region) nexY G Gd M → ∀ (Oth : Nat → Prop), gF.re ≤ ga.re →
      (∀ r, Gd r → s.g.re < r) → E < s.g.bo + 3 → (∀ v q, q ∈ entries v nexO.laz → Oth q.o) →
      ∀ q ∈ rq, (q.o < sQ.g.bo ∨ q.o = yb) → ¬ Oth q.o → ∀ r ∈ flattenNeed q.sur.ned,
        r < sQ.g.re ∧ r ≠ s.g.re ∧ (OutAt ga sQ.g hiRe (rid :: region) r → M q.o ∨ q.o = yb) := by
    intro ga hi hiRe Ent G Gd M E B Oth hga hGd hE hOth q hq hqo hnO r hr
    rcases hrq q hq with ⟨hlt, _⟩ | ⟨v, h⟩ | ⟨v, h⟩
    · have := hlt r hr
      refine ⟨by omega, by omega, fun hO => ?_⟩
      rcases B.cdef r hO with h | h
      · omega
      · have := hGd r h; omega
    · have hreg := regY r (about_regs h r hr)
      refine ⟨hreg.2, by omega, fun hO => ?_⟩
      rw [about_eq, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr rfl
      · obtain ⟨q', hq', ho', hs'⟩ := entries_o h
        rcases B.oreq r hO q' (by rw [about_eq]; exact List.mem_cons_of_mem _ hq') (by rw [hs']; exact hr)
          with h1 | h1
        · left; rw [← ho']; exact h1
        · rcases B.th with h2 | h2
          · left; rw [← ho', h1]; exact h2
          · have := entY v q h
            omega
    · rw [about_eq, List.mem_cons] at h
      rcases h with rfl | h
      · exfalso
        rcases hqo with h | h
        · have h' : ybO < sQ.g.bo := h
          omega
        · have h' : ybO = yb := h
          omega
      · exact absurd (hOth v q h) hnO
  rcases hyc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, hc, rfl, rfl, rfl, rfl⟩
  · -- the yes branch
    obtain ⟨M, B⟩ := BranchAt.of_struct hokR hokQ S0
    have hEntk : ∀ x, EntOf [l0] x ↔ ∃ d ∈ L, x = d.kid (A 0) := fun x => by
      rw [F.ent0]; simp [LinkD.kid]
    exact thread_core F hok hG true (A 0) hokQ hproxQ hprox2 ha0 ha1 ht0 ht1 hsect
      (ga' := gF) (hi' := sR.g.bo) (hiRe' := sR.g.re) (Gd' := fun r => r ∈ flattenNeed l1.sure.ned)
      (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) B ⟨by omega, by omega⟩
      ⟨hb1, Nat.le_refl _, Nat.le_refl _, hb0⟩ ⟨hr1, Nat.le_refl _, Nat.le_refl _, hr0⟩
      (Or.inr (Nat.le_refl _)) (Or.inr (Nat.le_refl _))
      (fun x h1 h2 => by
        by_cases h : sR.g.bo ≤ x
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h1, by omega⟩)
      (fun r hr => by
        rcases hr with ⟨l, hl, hr⟩ | hr
        · rw [List.mem_singleton] at hl; subst hl; exact F.regs_range (Or.inl hr)
        · exact F.regs_range (Or.inl (old0.1 r hr)))
      (fun r hr => F.regs_range (Or.inl (mem_lazyRegs.2 (Or.inl hr))))
      (fun r hr => F.regs_range (Or.inr (mem_lazyRegs.2 (Or.inl hr))))
      (fun r h h' => F.apart01 (mem_lazyRegs.2 (Or.inl h)) (mem_lazyRegs.2 (Or.inl h')))
      hEntk
      (fun x hx => by obtain ⟨d, hd, rfl⟩ := (F.ent0 x).1 hx; exact rawR0 d hd)
      hrawF hfrU
      (fun r hr => ncQ r (Or.inl (mem_lazyRegs.2 (Or.inl (by rw [F.sure0]; exact hr)))))
      made
      (fun k d tag h1 h2 h => by
        have hR : HoonMap.get sR.g.cond k = some (d, tag) := by
          rw [← S0.loc.cond k h2 (fun h => h)]; exact h
        rcases S1.cdef k (d, tag) hR (cond_none_of_ge hokI h1) with h3 | ⟨l, hl, h3⟩
        · exact Or.inl ⟨h3, (hokR.cond k _ hR).2⟩
        · rw [List.mem_singleton] at hl; subst hl; exact Or.inr h3)
      hrqJ hreq
      (rqc _ _ _ _ _ _ _ _ B (fun x => (gF.bo ≤ x ∧ x < sR.g.bo) ∨ ∃ d ∈ L, x = d.other (A 0)) hr1
        (fun r hr => (F.regs_range (Or.inl (mem_lazyRegs.2 (Or.inl hr)))).1) (by omega)
        (fun v q hq => by
          rcases ent1 v q hq with h | ⟨d, hd, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨d, hd, by rw [h]; simp [LinkD.other]⟩))
      st m tr hm
  · -- the no branch, seen after the yes branch
    obtain ⟨M, B1⟩ := BranchAt.of_struct hokI hokR S1
    have B := B1.later S0.loc (Nat.le_refl _) (Nat.le_refl _)
      (fun x hx => by
        obtain ⟨d, hd, rfl⟩ := (F.ent1 x).1 hx
        exact ⟨by have := (hk1 d hd).2; omega, fun h => by
          obtain ⟨d', hd', e⟩ := (F.ent0 _).1 h
          exact F.k01 hd' hd e.symm⟩)
      (fun x h1 h2 h => by
        obtain ⟨d, hd, rfl⟩ := (F.ent0 x).1 h
        have := (hk0 d hd).2
        have : gF.bo ≤ d.k0 := h1
        omega)
      ⟨by omega, fun h => by obtain ⟨d, hd, e⟩ := (F.ent0 _).1 h; have := (hk0 d hd).1; omega⟩
      (fun t ht hM => by
        have hn : gF.bo ≤ t := (B1.new t hM).1
        rcases ht with rfl | ht
        · omega
        · obtain ⟨d, hd, rfl⟩ := old0.2 t ht
          have := (F.kid_range hd).2.2.2
          omega)
      (fun r hr => by
        rcases hr with ⟨l, hl, hr⟩ | hr
        · rw [List.mem_singleton] at hl; subst hl
          have := (F.regs_range (Or.inr hr)).2; omega
        · have := (F.regs_range (Or.inr (old1.1 r hr))).2; omega)
      (fun r hr => by have := (F.regs_range (Or.inr (mem_lazyRegs.2 (Or.inl hr)))).2; omega)
      (fun r hr => by
        have h0 : r ∈ lazyRegs l0 := by
          rcases hr with ⟨l, hl, hr⟩ | hr
          · rw [List.mem_singleton] at hl; subst hl; exact hr
          · exact old0.1 r hr
        exact ⟨fun h => by
          have := (F.regs_range (Or.inl h0)).2
          have : gF.re ≤ r := h.1
          omega, fun h => F.apart01 h0 (mem_lazyRegs.2 (Or.inl h))⟩)
    have hEntk : ∀ x, EntOf [l1] x ↔ ∃ d ∈ L, x = d.kid c := fun x => by
      rw [F.ent1]; simp [LinkD.kid, hc]
    exact thread_core F hok hG false c hokQ hproxQ hprox2 ha0 ha1 ht0 ht1 hsect
      (ga' := sR.g) (hi' := sQ.g.bo) (hiRe' := sQ.g.re) (Gd' := fun r => r ∈ flattenNeed l0.sure.ned)
      (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) B ⟨by omega, by omega⟩
      ⟨Nat.le_refl _, hb0, hb1, Nat.le_refl _⟩ ⟨Nat.le_refl _, hr0, hr1, Nat.le_refl _⟩
      (Or.inl (Nat.le_refl _)) (Or.inl (Nat.le_refl _))
      (fun x h1 h2 => by
        by_cases h : sR.g.bo ≤ x
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨h1, by omega⟩)
      (fun r hr => by
        rcases hr with ⟨l, hl, hr⟩ | hr
        · rw [List.mem_singleton] at hl; subst hl; exact F.regs_range (Or.inr hr)
        · exact F.regs_range (Or.inr (old1.1 r hr)))
      (fun r hr => F.regs_range (Or.inr (mem_lazyRegs.2 (Or.inl hr))))
      (fun r hr => F.regs_range (Or.inl (mem_lazyRegs.2 (Or.inl hr))))
      (fun r h h' => F.apart01 (mem_lazyRegs.2 (Or.inl h')) (mem_lazyRegs.2 (Or.inl h)))
      hEntk
      (fun _ _ => rfl)
      hrawF hfrU
      (fun r hr => ncQ r (Or.inr (mem_lazyRegs.2 (Or.inl (by rw [F.sure1]; exact hr)))))
      (fun y1 k e h => by
        have hm' := made y1 k e h
        cases y1 with
        | true => exact ⟨hm'.1, by rw [if_neg (by decide)]; have := hm'.2; rwa [if_pos rfl] at this⟩
        | false => exact ⟨hm'.1, by rw [if_pos rfl]; have := hm'.2; rwa [if_neg (by decide)] at this⟩)
      (fun k d tag h1 h2 h => by
        rcases S0.cdef k (d, tag) h (cond_none_of_ge hokR h1) with h3 | ⟨l, hl, h3⟩
        · exact Or.inl ⟨h3, (hokQ.cond k _ h).2⟩
        · rw [List.mem_singleton] at hl; subst hl; exact Or.inr h3)
      hrqJ hreq
      (rqc _ _ _ _ _ _ _ _ B (fun x => (sR.g.bo ≤ x ∧ x < sQ.g.bo) ∨ ∃ d ∈ L, x = d.other c) (Nat.le_refl _)
        (fun r hr => (F.regs_range (Or.inr (mem_lazyRegs.2 (Or.inl hr)))).1) (by omega)
        (fun v q hq => by
          rcases ent0 v q hq with h | ⟨d, hd, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨d, hd, by rw [h]; simp [LinkD.other, hc]⟩))
      st m tr hm

/-! ## 2. The no branch does not see the yes branch -/

/-- A block of the open code is a raw block renamed, with the same targets. -/
theorem unpM_raw {g : Gen TM} {o : Nat} {b : Blob} (hb : HoonMap.get (unpM g) o = some b) :
    ∃ b0, HoonMap.get g.blocks o = some b0 ∧ b = renBlob (unproxy g.cond) b0 ∧
      finTargets b.fin = finTargets b0.fin := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    cases hb
    exact ⟨b0, rfl, rfl, finTargets_renFin _ _⟩

/-- **A run that holds the register forked on, not `0`, does not see what the yes branch changes.**  `sR` is the
state after the no branch, `sQ` after the yes branch, which changes the kids of the yes side and later blocks;
`E` are requests at those.  From a block of `sR` that is no kid of the yes side, the run in `sQ` with `E` among
the frames is the run in `sR` without. -/
theorem ForkedL.run_over (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th)
    {sR sQ : GenSf TM} {rid : Nat} {region : List Nat} {nex1 nex0 : NextL LS}
    (P1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 (jmp0 (s.g.bo + 1)) (rid :: region) nex1)
    (S1 : Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (rid :: region) nex1)
    (P0 : PostN sR sQ l0 (jmp0 s.g.bo) (rid :: region) nex0)
    (hproxR : Prox sR.g) (hsfR : softFree sR = true) (hsfQ : softFree sQ = true)
    (c : Noun) (hc : c ≠ A 0) (w : World σ) (hm : HoonMap.get w.store s.g.re = some (some c))
    (E : List Req) (hE : ∀ q ∈ E, sR.g.bo ≤ q.o ∨ ∃ d ∈ L, q.o = d.k0)
    (rq : List Req) (hrq : ∀ q ∈ rq ++ w.frames, s.g.re ∉ flattenNeed q.sur.ned)
    (t : Jmp) (ht : t.there < sR.g.bo) (htk : ∀ d ∈ L, t.there ≠ d.k0) :
    Run { w with frames := E ++ w.frames } sQ t rq = Run w sR t rq := by
  have hbF := F.bounds
  have hokR := P1.ok
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hoth : ∀ d : LinkD, d.other c = d.k0 := fun d => by simp [LinkD.other, hc]
  have old1 := F.old1 (g := gF) (fun _ _ => rfl)
  rw [Run_softFree _ _ _ _ hsfQ, Run_softFree _ _ _ _ hsfR]
  congr 1
  show runFrom w.O (unpM sQ.g) (rq ++ (E ++ w.frames)) (A 0) w.st w.store w.trace t =
    runFrom w.O (unpM sR.g) (rq ++ w.frames) (A 0) w.st w.store w.trace t
  refine runFrom_avoid (rc := s.g.re) c (fun x => x < sR.g.bo ∧ ∀ d ∈ L, x ≠ d.k0) ?_ ?_ ?_ ?_ ?_ _ _ _ _
    ⟨ht, htk⟩ hm
  · -- the open code of the two states
    intro o ho
    exact P0.frame o ho.1 (fun q hq e => by
      obtain ⟨d, hd, e'⟩ := (F.ent0 _).1 ⟨l0, List.mem_singleton.2 rfl, q, hq, e⟩
      exact ho.2 d hd e')
  · -- the requests
    intro o ho m
    have z : E.filter (·.o == o) = [] := filter_o_nil (fun q hq e => by
      rcases hE q hq with h | ⟨d, hd, h⟩
      · have := ho.1; omega
      · exact ho.2 d hd (e ▸ h))
    rw [List.filter_append, List.filter_append (l₁ := E), z, List.nil_append, ← List.filter_append]
  · -- no block defines the register forked on
    intro o b ho hb
    obtain ⟨b0, hg, rfl, _⟩ := unpM_raw hb
    refine keeps_of_defs ?_
    rw [blockDefs_renBlob]
    intro h
    obtain ⟨d, hd, e⟩ := List.mem_map.1 h
    have hnc := hproxR o b0 hg d (List.mem_append_left _ hd)
    have ed : d = s.g.re := by unfold unproxy at e; rw [hnc] at e; exact e
    rw [ed] at hd
    by_cases hx : gF.bo ≤ o ∨ EntOf [l1] o
    · rcases S1.loc.names o b0 hg hx _ (blockDefs_sub hd) with h | h | h
      · have h' : gF.re ≤ s.g.re := h
        omega
      · obtain ⟨l, hl, hr⟩ := h
        rw [List.mem_singleton] at hl; subst hl
        have := (F.regs_range (Or.inr hr)).1; omega
      · have := (F.regs_range (Or.inr (old1.1 _ h))).1; omega
    · have hlt : o < gF.bo := Nat.lt_of_not_le (fun h => hx (Or.inl h))
      rw [S1.loc.raw o hlt (fun h => hx (Or.inr h))] at hg
      exact F.raw_keeps hok hG o b0 hg hd
  · exact fun q hq _ => hrq q hq
  · -- where the blocks jump
    intro o b ho hb
    obtain ⟨rank, hrank⟩ := hokR.acyc
    have htl := unpM_targets hokR rank hrank hb
    by_cases hx : gF.bo ≤ o ∨ EntOf [l1] o
    · -- a block of the no branch
      left
      intro t' ht'
      refine ⟨(htl.2 t' ht').1, fun d hd e => ?_⟩
      obtain ⟨b0, hg, _, eT⟩ := unpM_raw hb
      rw [eT] at ht'
      rcases S1.loc.edge o b0 hg hx t' ht' with h | h | h
      · have h' : gF.bo ≤ t' := h
        have := (F.kid_range hd).1.2; omega
      · have h' : t' = s.g.bo + 1 := h
        have := (F.kid_range hd).1.1; omega
      · obtain ⟨d', hd', e'⟩ := old1.2 t' h
        exact (F.barg_ne hd' hd).1 (e' ▸ e)
    · have hlt : o < gF.bo := Nat.lt_of_not_le (fun h => hx (Or.inl h))
      have hbF' : HoonMap.get (unpM gF) o = some b := by
        have e : HoonMap.get (unpM sR.g) o = HoonMap.get (unpM gF) o :=
          P1.frame o hlt (fun q hq e => hx (Or.inr ⟨l1, List.mem_singleton.2 rfl, q, hq, e⟩))
        rw [← e]
        exact hb
      by_cases h3 : s.g.bo ≤ o ∧ o < s.g.bo + 3
      · -- a copy or the join
        left
        intro t' ht'
        refine ⟨(htl.2 t' ht').1, fun d hd e => ?_⟩
        obtain ⟨b0, hg, _, eT⟩ := unpM_raw hbF'
        rw [eT] at ht'
        obtain ⟨r0, r1, r2⟩ := F.raw_three
        have hk := (F.kid_range hd).1.1
        have hth : th.there < s.g.bo := by
          obtain ⟨bt, hbt, _⟩ := hG.th_blk
          exact unpM_lt hok (by rw [hbt]; rfl)
        have hcase : o = s.g.bo ∨ o = s.g.bo + 1 ∨ o = s.g.bo + 2 := by omega
        rcases hcase with e1 | e1 | e1
        · rw [e1, r0] at hg; cases hg
          simp only [finTargets, List.mem_singleton] at ht'
          omega
        · rw [e1, r1] at hg; cases hg
          simp only [finTargets, List.mem_singleton] at ht'
          omega
        · rw [e1, r2] at hg; cases hg
          simp only [finTargets, List.mem_singleton] at ht'
          omega
      · -- an older block, or a block of a link
        have hD : ¬ ((s.g.bo ≤ o ∧ o < s.g.bo + 3) ∨ ∃ d ∈ L, o = d.other c) := by
          rintro (h | ⟨d, hd, h⟩)
          · exact h3 h
          · rw [hoth] at h; exact ho.2 d hd h
        rcases F.taken hok hG c o b hbF' hD with h | ⟨z, o', e, h⟩
        · left
          intro t' ht'
          exact ⟨(htl.2 t' ht').1, fun d hd e => h t' ht' (Or.inr ⟨d, hd, by rw [hoth]; exact e⟩)⟩
        · right
          refine ⟨z, o', e, ⟨(htl.2 _ (by rw [e]; exact finTargets_brz_mem _ c z o')).1, fun d hd e' =>
            h (Or.inr ⟨d, hd, by rw [hoth]; exact e'⟩)⟩⟩

end Formalization.SkaModel.RunSpec
