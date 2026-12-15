import lemmas.Run.RunForkStep

/-! # (RUN) for `[%6 p q r]` toward a goal with lazy needs: the path of `+fork` (track RN1, 2026-12-11)

The case `[%6 *]` of `$` under `[%next laz then]` where `+fork` copies the need for the two branches (Hoon lines
4214 to 4240; the model `sixNextForkCS`, `Ska/SccLoopSoft.lean`):

    rCond = re;  [g0 g1] = (fork goal rCond);  r toward g1;  q toward g0;  (sect ..);  past-fork;
    o = (emit [~ ~ %brn rCond yes nuh]);  lazy = (lazy-shut o lazy);  p toward [%next this+rCond o];  copy

1. `ShutPost`, `shut_law`: **the law of `+lazy-shut`** (Hoon line 5037): the need as it is, or `+kern` at the
   block and the one register.
2. `brn_law`, `brn_crash_law`: the block that branches on the test, in rider form.
3. `TailF`, `six_fork_tail`: the rest of the case after `+sect`: the block that branches, `+lazy-shut`, the test
   toward the register, `+copy`.  From (RUN) for `p`.
4. The state after `+sect`: `SectOut.isSome`, `keep_other`, `BranchFork.covers`, `ForkedL.sect_out`.
5. `SixFSteps`, `sixF_steps`, `sixF_steps_H`: the model step by step, in both modes.
6. `six_fork_main`: `PostN` and `RunEqN` of the `%6` on this path from (RUN) for `p`, `q`, `r`; the shape of the
   code of the two branches (`Struct`) and the clauses on proxies are hypotheses still.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `+lazy-shut` -/

/-- **What `+lazy-shut` at the block `o` leaves**, from the state `s` to `s'`, of the need `laz` with `laz'`.
`laz'` is `laz`, or one new register that is no proxy (then `+kern` ran at `o`).  A block other than `o` that
holds no entry of the need has the same open code; every block has ops in front and nothing else new; a new proxy
has the tag of the block of an entry of the need. -/
structure ShutPost (s s' : GenSf TM) (o : Nat) (laz laz' : Lazy LS) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  bo : s'.g.bo = s.g.bo
  re_le : s.g.re ≤ s'.g.re
  tags : s'.g.tags = s.g.tags
  frame : ∀ x, x ≠ o → (∀ q ∈ entries (A 0) laz, q.o ≠ x) → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re ≤ k ∧ ∃ q ∈ entries (A 0) laz, q.o ≠ o ∧ HoonMap.get s.g.tags q.o = some e.2)
  shape : laz' = laz ∨ ∃ r, laz' = ofSure ⟨Need.this r, HoonSet.empty⟩ ∧ s.g.re ≤ r ∧ r < s'.g.re ∧
    HoonMap.get s'.g.cond r = none
  /-- the run from `o` under the need handed back is the run of the old code from `o` under the need -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List (Lazy LS × Noun)), WOld w s (laz :: rs.map (·.1)) →
    NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0) :: rs) →
    Run w s' (jmp0 o) (about v o laz' ++ riders o rs) = Run w s (jmp0 o) (about v o laz ++ riders o rs)

/-- `+lazy-shut` step by step: nothing, or `+kern` at the block. -/
theorem shut_open {s s' : GenSf TM} {o : Nat} {laz laz' : Lazy LS}
    (h : liftS (lazyShut o laz) s = some (laz', s')) :
    (laz' = laz ∧ s' = s) ∨
      ∃ r gb, kern o laz s.g = some (r, gb) ∧ laz' = ofSure ⟨Need.this r, HoonSet.empty⟩ ∧ s' = ⟨gb, s.soft, s.sofp⟩ := by
  unfold lazyShut at h
  by_cases hbig : (!(lazyBig (softLess noSoft laz))) = true
  · rw [if_pos hbig] at h
    have h' : some (laz, s) = some (laz', s') := h
    cases h'
    exact Or.inl ⟨rfl, rfl⟩
  · rw [if_neg hbig, liftS_bind] at h
    obtain ⟨r, s2, hk, h⟩ := bind_some h
    simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨gb, hk0, rfl⟩ := liftS_some hk
    exact Or.inr ⟨r, gb, hk0, rfl, rfl⟩

/-- **The law of `+lazy-shut`** (Hoon line 5037), in a state with no soft call open, at a block `o` without
parameters, for a need that is a goal of the state at `o`. -/
theorem shut_law {s s' : GenSf TM} {o : Nat} {laz laz' : Lazy LS}
    (h : liftS (lazyShut o laz) s = some (laz', s')) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz (jmp0 o)) : ShutPost s s' o laz laz' := by
  rcases shut_open h with ⟨rfl, rfl⟩ | ⟨r, gb, hk0, rfl, rfl⟩
  · exact ⟨hok, rfl, rfl, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun x b hb => ⟨[], hb⟩, fun k e h => Or.inl h,
      Or.inl rfl, fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨KP, KR⟩ := kern_law s o laz r gb hk0 hsf hok hG
    refine ⟨KP.ok, rfl, KP.bo, Nat.le_of_lt KP.re_lt, KP.tags, KP.frame, KP.keep, fun k e h => ?_,
      Or.inr ⟨r, rfl, by rw [KP.r_eq]; exact Nat.le_refl _, by rw [KP.r_eq]; exact KP.re_lt, KP.ncond⟩,
      fun w v rs hW hN hRA => KR w v rs hW hN hRA⟩
    rcases KP.cond k e h with h | ⟨a, b⟩
    · exact Or.inl h
    · exact Or.inr ⟨Nat.le_of_lt a, b⟩

/-! ## 2. The block that branches on the test, in rider form -/

/-- The riders at a block, the first of them the one register. -/
theorem riders_this (t rc : Nat) (c : Noun) (rs : List (Lazy LS × Noun)) :
    riders t ((ofSure ⟨Need.this rc, HoonSet.empty⟩, c) :: rs) =
      (⟨t, ⟨Need.this rc, HoonSet.empty⟩, c⟩ : Req) :: riders t rs := by
  rw [riders_cons, about_eq, entries_ofSure]; rfl

/-- **The law of the block that branches on the test** (`[~ ~ %brn rc yes nuh]`, Hoon line 4275), emitted in the
state `s`: the run from it with the register `rc` riding on `c` (`0` or `1`) and the riders `rs` is the run of
`s` from the block of that side, `rc` holding `c`, the riders at that block. -/
theorem brn_law {s : GenSf TM} (hsf : softFree s = true) (hok : StOK s) (rc y n : Nat)
    (hrc : HoonMap.get s.g.cond rc = none) (c : Noun) (t : Nat) (hc : (c = A 0 ∧ t = y) ∨ (c = A 1 ∧ t = n))
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = [])
    (w : World σ) (rs : List (Lazy LS × Noun)) (hRA : RidersApart rs)
    (hS : ∀ r ∈ rs, rc ∉ flattenNeed r.1.sure.ned) (hE : ∀ q ∈ ridersE rs, q.o < s.g.bo)
    (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    Run w (emitS s ⟨[], [], Termin.brn rc (jmp0 y) (jmp0 n)⟩) (jmp0 s.g.bo)
        (riders s.g.bo ((ofSure ⟨Need.this rc, HoonSet.empty⟩, c) :: rs)) =
      Run (w.holding rc c) s (jmp0 t) (riders t rs) := by
  obtain ⟨b, hb, hpar⟩ := hb
  have hS' : ∀ q ∈ ridersS t rs, rc ∉ flattenNeed q.sur.ned := by
    intro q hq
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact hS r hr
  rw [riders_this]
  show Run w _ _ ([(⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ : Req)] ++ riders s.g.bo rs) = _
  rw [Run_reqEq (by rw [softFree_emitS]; exact hsf) w _
      ((ReqEq.refl [(⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ : Req)]).append (riders_split _ rs hRA)),
    Run_reqEq hsf (w.holding rc c) _ (riders_split t rs hRA)]
  have := Run_brn_at hsf hok rc y n hrc c t hc b hb hpar w (ridersS t rs) (ridersE rs) hS' hE hF
  rw [ridersS_atO, ridersS_atO] at this
  exact this

/-- **The same, the test neither `0` nor `1`**: the run crashes with the trace it started with. -/
theorem brn_crash_law {s : GenSf TM} (hsf : softFree s = true) (rc y n : Nat)
    (hrc : HoonMap.get s.g.cond rc = none) (c : Noun) (h0 : c ≠ A 0) (h1 : c ≠ A 1)
    (w : World σ) (rs : List (Lazy LS × Noun)) (hRA : RidersApart rs)
    (hS : ∀ r ∈ rs, rc ∉ flattenNeed r.1.sure.ned) (hE : ∀ q ∈ ridersE rs, q.o < s.g.bo)
    (hF : ∀ q ∈ w.frames, q.o < s.g.bo) :
    Run w (emitS s ⟨[], [], Termin.brn rc (jmp0 y) (jmp0 n)⟩) (jmp0 s.g.bo)
        (riders s.g.bo ((ofSure ⟨Need.this rc, HoonSet.empty⟩, c) :: rs)) = some (Tone.two w.trace) := by
  have hS' : ∀ q ∈ ridersS s.g.bo rs, rc ∉ flattenNeed q.sur.ned := by
    intro q hq
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact hS r hr
  rw [riders_this]
  show Run w _ _ ([(⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ : Req)] ++ riders s.g.bo rs) = _
  rw [Run_reqEq (by rw [softFree_emitS]; exact hsf) w _
      ((ReqEq.refl [(⟨s.g.bo, ⟨Need.this rc, HoonSet.empty⟩, c⟩ : Req)]).append (riders_split _ rs hRA))]
  have := Run_brn_crash hsf rc y n hrc c h0 h1 w (ridersS s.g.bo rs) (ridersE rs) hS' hE hF
  rw [ridersS_atO] at this
  exact this

/-! ## 3. The rest of the case after `+sect` -/

/-- What the rest of the case hands back, from the state `sS` after `+sect` to `s7` with `nex`, for the register
`rc` of the test and the need `lazy` of the two branches.  An old block that holds no entry of the need has the
same open code; a new proxy has a tag that ends in the region or is the tag of the block of such an entry. -/
structure TailF (sS s7 : GenSf TM) (rc : Nat) (lazy : Lazy LS) (region : List Nat) (nex : NextL LS) : Prop where
  ok : StOK s7
  bo_le : sS.g.bo ≤ s7.g.bo
  re_le : sS.g.re ≤ s7.g.re
  frame : ∀ x, x < sS.g.bo → (∀ q ∈ entries (A 0) lazy, q.o ≠ x) →
    HoonMap.get (unpM s7.g) x = HoonMap.get (unpM sS.g) x
  keep : ∀ x b, HoonMap.get (unpM sS.g) x = some b → ∃ b', HoonMap.get (unpM s7.g) x = some b' ∧ b'.par = b.par
  th_args : nex.th.args = []
  th_new : sS.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s7.g) nex.th.there = some b ∧ b.par = []
  ent : ∀ x ∈ entries (A 0) nex.laz, (HoonMap.get (unpM s7.g) x.o).isSome = true ∧
    (sS.g.bo ≤ x.o ∨ ∃ e ∈ entries (A 0) lazy, e.o = x.o)
  regs : ∀ x ∈ lazyRegs nex.laz, x < s7.g.re ∧ (sS.g.re ≤ x ∨ x = rc ∨ x ∈ lazyRegs lazy)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s7.g.cond x = none
  cond : ∀ k e, HoonMap.get s7.g.cond k = some e → HoonMap.get sS.g.cond k = some e ∨
    (sS.g.re ≤ k ∧ (region <:+ e.2 ∨ ∃ q ∈ entries (A 0) lazy, HoonMap.get sS.g.tags q.o = some e.2))
  tags : ∀ o t, o < sS.g.bo → HoonMap.get sS.g.tags o = some t → HoonMap.get s7.g.tags o = some t
  ent_tag : ∀ x ∈ entries (A 0) nex.laz, ∃ t, HoonMap.get s7.g.tags x.o = some t ∧
    (region <:+ t ∨ ∃ e ∈ entries (A 0) lazy, e.o = x.o)

/-- The steps of the rest of the case after `+sect`: the state with the block that branches is well formed, the
goal of `+lazy-shut` and what it leaves, the goal of the test and what the test hands back, the two needs before
`+copy`. -/
structure TailMid (sS s5' s6 : GenSf TM) (rc yes nuh : Nat) (lazy lazy' : Lazy LS) (region : List Nat)
    (nexCond : NextL LS) : Prop where
  ok5 : StOK (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
  G5 : GoalN (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) lazy (jmp0 sS.g.bo)
  SP : ShutPost (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) s5' sS.g.bo lazy lazy'
  GC : GoalN s5' (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)
  PC : PostN s5' s6 (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo) region nexCond
  CP : CopyPre s6 nexCond lazy'

/-- **The block that branches on the register `rc`** (Hoon line 4275): the state with it is well formed, and the
need of the two branches is a goal at it. -/
theorem brn_ok {sS : GenSf TM} (hokS : StOK sS) (rc yes nuh : Nat) (hrc : rc < sS.g.re)
    (hby : ∃ b, HoonMap.get (unpM sS.g) yes = some b ∧ b.par = [])
    (hbn : ∃ b, HoonMap.get (unpM sS.g) nuh = some b ∧ b.par = [])
    {lazy : Lazy LS} (hLent : ∀ q ∈ entries (A 0) lazy, (HoonMap.get (unpM sS.g) q.o).isSome = true)
    (hLreg : ∀ x ∈ lazyRegs lazy, x < sS.g.re) (hLnd : (lazyRegs lazy).Nodup)
    (hLnc : ∀ x ∈ lazyRegs lazy, HoonMap.get sS.g.cond x = none) :
    StOK (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) ∧
      GoalN (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) lazy (jmp0 sS.g.bo) := by
  obtain ⟨byes, hbyes, hpary⟩ := hby
  obtain ⟨bnuh, hbnuh, hparn⟩ := hbn
  have hyes : yes < sS.g.bo := unpM_lt hokS (by rw [hbyes]; rfl)
  have hnuh : nuh < sS.g.bo := unpM_lt hokS (by rw [hbnuh]; rfl)
  have hok5 : StOK (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) :=
    StOK_emit hokS _
      (by
        intro t ht
        have : t = yes ∨ t = nuh := by simpa [finTargets, jmp0] using ht
        rcases this with rfl | rfl
        · exact hyes
        · exact hnuh)
      (by intro x hx; simp [Opt.blockDefs] at hx)
      (by
        intro x hx
        have : x = rc := by simpa [Opt.finRegs, Opt.jmpRegs, jmp0] using hx
        rw [this]; exact hrc)
  have U5 : ∀ x, HoonMap.get (unpM (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g) x =
      if x = sS.g.bo then some (renBlob (unproxy sS.g.cond) ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
      else HoonMap.get (unpM sS.g) x := get_unpM_emitS sS _
  have old5 : ∀ x, (HoonMap.get (unpM sS.g) x).isSome = true →
      HoonMap.get (unpM (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g) x =
        HoonMap.get (unpM sS.g) x := fun x hx => by rw [U5, if_neg (Nat.ne_of_lt (unpM_lt hokS hx))]
  have G5 : GoalN (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) lazy (jmp0 sS.g.bo) :=
    ⟨rfl, ⟨_, by
        show HoonMap.get (unpM (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g) sS.g.bo = _
        rw [U5, if_pos rfl], rfl⟩,
      fun q hq => by rw [old5 _ (hLent q hq)]; exact hLent q hq, hLreg, hLnd, hLnc⟩
  exact ⟨hok5, G5⟩

set_option maxHeartbeats 1600000 in
/-- **The rest of the case after `+sect`** (Hoon lines 4275 to 4285): the block that branches on the register
`rc`, `+lazy-shut` of the need `lazy` of the branches at it, the test `p` toward `[%next this+rc o]`, `+copy`,
when no soft call is open at the end.  From (RUN) for `p`: what is handed back (`TailF`), and the run of the
whole from `then.nex` is the reference of `p`, then the run of the state `sS` from the block of the side that
the product takes, `rc` holding the product and `lazy` riding; a product that is neither `0` nor `1` crashes. -/
theorem six_fork_tail (env : CallEnv) (code : Bell → Option Nomm)
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm) (hp : RunLawNG rp env code p)
    (region : List Nat) {sS : GenSf TM} (hokS : StOK sS) (rc yes nuh : Nat) (hrc : rc < sS.g.re)
    (hrcn : HoonMap.get sS.g.cond rc = none)
    (hby : ∃ b, HoonMap.get (unpM sS.g) yes = some b ∧ b.par = [])
    (hbn : ∃ b, HoonMap.get (unpM sS.g) nuh = some b ∧ b.par = [])
    {lazy : Lazy LS} (hLent : ∀ q ∈ entries (A 0) lazy, (HoonMap.get (unpM sS.g) q.o).isSome = true)
    (hLtag : ∀ q ∈ entries (A 0) lazy, (HoonMap.get sS.g.tags q.o).isSome = true)
    (hLreg : ∀ x ∈ lazyRegs lazy, x < sS.g.re) (hLrc : rc ∉ lazyRegs lazy) (hLnd : (lazyRegs lazy).Nodup)
    (hLnc : ∀ x ∈ lazyRegs lazy, HoonMap.get sS.g.cond x = none) (hpair : ∀ n, PairOK n lazy.sure.ned)
    {o : Nat} {s5 : GenSf TM}
    (he : liftS (emit ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) sS = some (o, s5))
    {lazy' : Lazy LS} {s5' : GenSf TM} (hshut : liftS (lazyShut o lazy) s5 = some (lazy', s5'))
    {nexCond : NextL LS} {s6 : GenSf TM}
    (hc : rp (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region s5' = some (nexCond, s6))
    (hpre5 : StatPre s5' (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region)
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (copyL nexCond lazy') s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) :
    softFree sS = true ∧ TailF sS s7 rc lazy region nex ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)) (n : Nat),
      WOld w sS (ofSure ⟨Need.this rc, HoonSet.empty⟩ :: lazy :: rs.map (·.1)) → NeedsOK sS (rs.map (·.1)) →
      RidersApart ((ofSure ⟨Need.this rc, HoonSet.empty⟩, A 0) :: (lazy, A 0) :: rs) →
      OracleOK w.O code env.need → Fits code p subj →
      (∀ x ∈ (lazy, subj) :: rs, ridesOn env.cod p x.1 x.2 = true) →
      (nommF libT (A 0) code n w.trace subj p).isSome = true →
      RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) =>
              if v = A 0 then Run (w.holding rc v) sS (jmp0 yes) (riders yes ((lazy, subj) :: rs))
              else if v = A 1 then Run (w.holding rc v) sS (jmp0 nuh) (riders nuh ((lazy, subj) :: rs))
              else some (Tone.two w.trace)
          | x => x)) ∧
    TailMid sS s5' s6 rc yes nuh lazy lazy' region nexCond := by
  obtain ⟨softp, hpm⟩ := hp _ _ _ s5' s6 nexCond hc
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hsf5' : softFree s5' = true := softp hsf6
  have hsf5 : softFree s5 = true := by rw [← softFree_congr (liftS_soft hshut).1]; exact hsf5'
  have hsfS : softFree sS = true := by rw [← softFree_congr (liftS_soft he).1]; exact hsf5
  rw [emit_eq sS _ hokS.nodrop] at he
  cases he
  obtain ⟨byes, hbyes, hpary⟩ := hby
  obtain ⟨bnuh, hbnuh, hparn⟩ := hbn
  have hyes : yes < sS.g.bo := unpM_lt hokS (by rw [hbyes]; rfl)
  have hnuh : nuh < sS.g.bo := unpM_lt hokS (by rw [hbnuh]; rfl)
  -- the state with the block that branches
  obtain ⟨hok5, G5⟩ := brn_ok hokS rc yes nuh hrc ⟨byes, hbyes, hpary⟩ ⟨bnuh, hbnuh, hparn⟩ hLent hLreg hLnd hLnc
  have U5 : ∀ x, HoonMap.get (unpM (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g) x =
      if x = sS.g.bo then some (renBlob (unproxy sS.g.cond) ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
      else HoonMap.get (unpM sS.g) x := get_unpM_emitS sS _
  have old5 : ∀ x, (HoonMap.get (unpM sS.g) x).isSome = true →
      HoonMap.get (unpM (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g) x =
        HoonMap.get (unpM sS.g) x := fun x hx => by rw [U5, if_neg (Nat.ne_of_lt (unpM_lt hokS hx))]
  -- `+lazy-shut`
  have SP := shut_law hshut hsf5 hok5 G5
  have hb5' : s5'.g.bo = sS.g.bo + 1 := SP.bo
  have hr5' : sS.g.re ≤ s5'.g.re := SP.re_le
  have tag5 : s5'.g.tags = sS.g.tags := SP.tags
  have keepS5 : ∀ x, (HoonMap.get (unpM sS.g) x).isSome = true → (HoonMap.get (unpM s5'.g) x).isSome = true :=
    fun x hx => by
      cases hb : HoonMap.get (unpM sS.g) x with
      | none => rw [hb] at hx; cases hx
      | some b =>
        obtain ⟨K, hK⟩ := SP.keep x b (by rw [old5 x hx]; exact hb)
        rw [hK]; rfl
  have nc5 : ∀ x, x < sS.g.re → HoonMap.get sS.g.cond x = none → HoonMap.get s5'.g.cond x = none :=
    fun x hx hn => by
      cases e : HoonMap.get s5'.g.cond x with
      | none => rfl
      | some v =>
        rcases SP.cond x v e with h | h
        · have h' : HoonMap.get sS.g.cond x = some v := h
          rw [hn] at h'; cases h'
        · have h' : sS.g.re ≤ x := h.1
          omega
  -- the need handed on by `+lazy-shut`
  have L'ent : ∀ q ∈ entries (A 0) lazy', q ∈ entries (A 0) lazy := by
    rcases SP.shape with rfl | ⟨r, rfl, _⟩
    · exact fun q h => h
    · exact fun q h => by cases h
  have L'reg : ∀ x ∈ lazyRegs lazy', x < s5'.g.re ∧ (sS.g.re ≤ x ∨ x ∈ lazyRegs lazy) := by
    rcases SP.shape with rfl | ⟨r, rfl, h1, h2, _⟩
    · exact fun x hx => ⟨by have := hLreg x hx; omega, Or.inr hx⟩
    · exact fun x hx => by rw [mem_regs_this hx]; exact ⟨h2, Or.inl h1⟩
  have L'nd : (lazyRegs lazy').Nodup := by
    rcases SP.shape with rfl | ⟨r, rfl, _⟩
    · exact hLnd
    · rw [lazyRegs_ofSure]; simp [flattenNeed]
  have L'nc : ∀ x ∈ lazyRegs lazy', HoonMap.get s5'.g.cond x = none := by
    rcases SP.shape with rfl | ⟨r, rfl, _, _, h3⟩
    · exact fun x hx => nc5 x (hLreg x hx) (hLnc x hx)
    · exact fun x hx => by rw [mem_regs_this hx]; exact h3
  have L'rc : rc ∉ lazyRegs lazy' := by
    rcases SP.shape with rfl | ⟨r, rfl, h1, _⟩
    · exact hLrc
    · intro h
      have := mem_regs_this h
      have h1' : sS.g.re ≤ r := h1
      omega
  have L'pair : ∀ n, PairOK n lazy'.sure.ned := by
    rcases SP.shape with rfl | ⟨r, rfl, _⟩
    · exact hpair
    · exact fun n => pairOK_this n r
  -- the test, toward the register
  have noent : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have GC : GoalN s5' (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo) := by
    obtain ⟨K, hK⟩ := SP.keep sS.g.bo _ (by rw [U5, if_pos rfl])
    exact ⟨rfl, ⟨_, hK, rfl⟩, fun q hq => (noent q hq).elim, fun x hx => by rw [mem_regs_this hx]; omega,
      by rw [lazyRegs_ofSure]; simp [flattenNeed], fun x hx => by rw [mem_regs_this hx]; exact nc5 rc hrc hrcn⟩
  obtain ⟨PC, EC⟩ := hpm hsf6 SP.ok GC hpre5
  have hb6 := PC.bo_le
  have hr6 := PC.re_le
  have keep56 : ∀ x, (HoonMap.get (unpM s5'.g) x).isSome = true → (HoonMap.get (unpM s6.g) x).isSome = true :=
    fun x hx => by
      cases hb : HoonMap.get (unpM s5'.g) x with
      | none => rw [hb] at hx; cases hx
      | some b =>
        obtain ⟨b', hb', _⟩ := PC.keep x b hb
        rw [hb']; rfl
  have nc6 : ∀ x, x < s5'.g.re → HoonMap.get s5'.g.cond x = none → HoonMap.get s6.g.cond x = none :=
    fun x hx hn => by
      cases e : HoonMap.get s6.g.cond x with
      | none => rfl
      | some v =>
        rcases PC.cond x v e with h | h
        · rw [hn] at h; cases h
        · have := h.1; omega
  have regC : ∀ x ∈ lazyRegs nexCond.laz, (s5'.g.re ≤ x ∨ x = rc) ∧ x < s6.g.re := fun x hx => by
    obtain ⟨a, b⟩ := PC.regs x hx
    exact ⟨a.imp_right mem_regs_this, b⟩
  have entC : ∀ q ∈ entries (A 0) nexCond.laz, s5'.g.bo ≤ q.o := fun q hq => by
    rcases (PC.ent q hq).1 with a | ⟨e, he, _⟩
    · exact a
    · exact (noent e he).elim
  have apartC : ∀ x ∈ lazyRegs nexCond.laz, x ∉ lazyRegs lazy' := fun x hx hx' => by
    rcases (regC x hx).1 with h | h
    · have := (L'reg x hx').1; omega
    · rw [h] at hx'; exact L'rc hx'
  -- `+copy`
  have CP : CopyPre s6 nexCond lazy' :=
    { goal := ⟨PC.th_args, PC.th_blk, fun q hq => (PC.ent q hq).2, fun x hx => (PC.regs x hx).2, PC.nodup,
        PC.ncond⟩
      ent := fun q hq => keep56 _ (keepS5 _ (hLent q (L'ent q hq)))
      regs := fun x hx => by have := (L'reg x hx).1; omega
      nodup := List.nodup_append.2 ⟨PC.nodup, L'nd, fun a ha b hb e => apartC a ha (by rw [e]; exact hb)⟩
      ncond := fun x hx => nc6 x (L'reg x hx).1 (L'nc x hx)
      merge := MergeOK.of_keys (fun q hq e he => by
        have a := entC q hq
        have b := unpM_lt hokS (hLent e (L'ent e he))
        omega) (L'pair _) }
  have Lc := copy_law hlast hsf6 PC.ok CP
  have hb7 := Lc.bo_le
  have hr7 := Lc.re_le
  have tagS6 : ∀ x t, x < sS.g.bo → HoonMap.get sS.g.tags x = some t → HoonMap.get s6.g.tags x = some t :=
    fun x t hx h => PC.tags x t (by omega) (by rw [tag5]; exact h)
  refine ⟨hsfS, ⟨Lc.ok, by omega, by omega, ?frame, ?keep, Lc.th_args, by have := Lc.th_new; omega, Lc.th_blk,
    ?ent, ?regs, Lc.nodup, Lc.ncond, ?cond, ?tags, ?enttag⟩, ?run, ⟨hok5, G5, SP, GC, PC, CP⟩⟩
  case frame =>
    intro x hx hno
    rw [Lc.frame x (by omega) (fun q hq => hno q (L'ent q hq)),
      PC.frame x (by omega) (fun q hq => (noent q hq).elim), SP.frame x (Nat.ne_of_lt hx) hno, U5,
      if_neg (Nat.ne_of_lt hx)]
  case keep =>
    intro x b hb
    have hx : (HoonMap.get (unpM sS.g) x).isSome = true := by rw [hb]; rfl
    obtain ⟨K, hK⟩ := SP.keep x b (by rw [old5 x hx]; exact hb)
    obtain ⟨b1, hb1, hp1⟩ := PC.keep x _ hK
    obtain ⟨b2, hb2, hp2⟩ := Lc.keep x _ hb1
    exact ⟨b2, hb2, by rw [hp2, hp1]⟩
  case ent =>
    intro x hx
    obtain ⟨hex, e, he, heo⟩ := Lc.ent x hx
    refine ⟨hex, ?_⟩
    rcases he with he | he
    · have := entC e he
      exact Or.inl (by omega)
    · exact Or.inr ⟨e, L'ent e he, heo⟩
  case regs =>
    intro x hx
    obtain ⟨hlt, h⟩ := Lc.regs x hx
    refine ⟨hlt, ?_⟩
    rcases h with h | h | h
    · exact Or.inl (by omega)
    · rcases (regC x h).1 with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h')
    · rcases (L'reg x h).2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  case cond =>
    intro k e h
    rcases Lc.cond k e h with h | ⟨hk, q, hq, htag⟩
    · rcases PC.cond k e h with h | ⟨hk, h | ⟨q, hq, _⟩⟩
      · rcases SP.cond k e h with h | ⟨hk, q, hq, _, htag⟩
        · exact Or.inl h
        · exact Or.inr ⟨hk, Or.inr ⟨q, hq, htag⟩⟩
      · exact Or.inr ⟨by omega, Or.inl h⟩
      · exact (noent q hq).elim
    · have hq' := L'ent q hq
      refine Or.inr ⟨by omega, Or.inr ⟨q, hq', ?_⟩⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hLtag q hq')
      have h6 := tagS6 q.o t (unpM_lt hokS (hLent q hq')) ht
      rw [h6] at htag
      rw [ht]; exact htag
  case tags =>
    intro x t hx h
    rw [Lc.tags]; exact tagS6 x t hx h
  case enttag =>
    intro x hx
    obtain ⟨_, e, he, heo⟩ := Lc.ent x hx
    rw [← heo, Lc.tags]
    rcases he with he | he
    · obtain ⟨t, ht, hreg | ⟨q, hq, _⟩⟩ := PC.ent_tag e he
      · exact ⟨t, ht, Or.inl hreg⟩
      · exact (noent q hq).elim
    · have he' := L'ent e he
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hLtag e he')
      exact ⟨t, tagS6 e.o t (unpM_lt hokS (hLent e he')) ht, Or.inr ⟨e, he', rfl⟩⟩
  case run =>
    intro σ w subj rs n hW hN hRA hO hFp hRp hSp
    obtain ⟨hA1, hRA2⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hA2, hRA3⟩ := List.pairwise_cons.1 hRA2
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < sS.g.re := fun l hl => (hN l hl).1
    have rlt' : ∀ a ∈ rs, ∀ x ∈ lazyRegs a.1, x < sS.g.re := fun a ha =>
      rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩)
    have rcT : rc ∈ lazyRegs (ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure LS)) := by
      rw [lazyRegs_ofSure]; simp [flattenNeed]
    have rrc : ∀ a ∈ rs, rc ∉ lazyRegs a.1 := fun a ha h => hA1 a (List.mem_cons_of_mem _ ha) rc rcT h
    have bF : ∀ x ∈ w.frames, x.o < sS.g.bo := fun x hx => (hW.frames x hx).1
    have fr : ∀ y ∈ w.frames, ∀ x ∈ flattenNeed y.sur.ned, x < sS.g.re ∧ x ≠ rc ∧ x ∉ lazyRegs lazy ∧
        ∀ l ∈ rs.map (·.1), x ∉ lazyRegs l := fun y hy x hx => by
      obtain ⟨h1, h2⟩ := (hW.frames y hy).2 x hx
      exact ⟨h1, fun e => h2 _ (List.mem_cons_self ..) (by rw [e]; exact rcT),
        h2 lazy (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        fun l hl => h2 l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))⟩
    have ridL' : ∀ a ∈ rs, ∀ x ∈ lazyRegs lazy', x ∉ lazyRegs a.1 := fun a ha x hx hx' => by
      rcases (L'reg x hx).2 with h | h
      · have := rlt' a ha x hx'; omega
      · exact hA2 a ha x h hx'
    -- the last step: the need of the test, the need of the branches riding
    have stepA : RunNex w s7 nex subj (riders nex.th.there rs) =
        RunNex w s6 nexCond subj (riders nexCond.th.there ((lazy', subj) :: rs)) := by
      have hW6 : WOld w s6 (nexCond.laz :: lazy' :: rs.map (·.1)) := by
        refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
        refine ⟨by have := bF y hy; omega, fun x hx => ?_⟩
        obtain ⟨hx0, hx1, hx2, hx3⟩ := fr y hy x hx
        refine ⟨by omega, fun l hl => ?_⟩
        simp only [List.mem_cons] at hl
        rcases hl with hl | hl | hl
        · rw [hl]; intro hm
          rcases (regC x hm).1 with h | h
          · omega
          · exact hx1 h
        · rw [hl]; intro hm
          rcases (L'reg x hm).2 with h | h
          · omega
          · exact hx2 h
        · exact hx3 l hl
      have hN6 : NeedsOK s6 (rs.map (·.1)) := fun l hl =>
        ⟨fun x hx => by have := rlt l hl x hx; omega, fun y hy => keep56 _ (keepS5 _ ((hN l hl).2 y hy))⟩
      have hRA6 : RidersApart ((nexCond.laz, A 0) :: (lazy', A 0) :: rs) :=
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
            simp only [List.mem_cons] at ha
            rcases ha with ha | ha
            · rw [ha] at hx'; exact apartC x hx hx'
            · rcases (regC x hx).1 with h | h
              · have := rlt' a ha x hx'; omega
              · rw [h] at hx'; exact rrc a ha hx',
          List.pairwise_cons.2 ⟨fun a ha x hx hx' => ridL' a ha x hx hx', hRA3⟩⟩
      have := Lc.run w subj rs hW6 hN6 hRA6
      rw [riders_cons, riders_cons] at this
      exact this
    -- the premises of the call on the test
    have hRp' : ∀ x ∈ (lazy', subj) :: rs, ridesOn env.cod p x.1 x.2 = true := by
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]
        rcases SP.shape with e | ⟨r, e, _⟩
        · rw [e]; exact hRp _ (List.mem_cons_self ..)
        · rw [e]
          have hh : hasParts (⟨Need.this r, HoonSet.empty⟩ : Sure LS) subj = true := by
            unfold hasParts; rw [fillReq_this]; rfl
          show (hasParts (⟨Need.this r, HoonSet.empty⟩ : Sure LS) subj || _) = true
          rw [hh]; rfl
      · exact hRp x (List.mem_cons_of_mem _ hx)
    have hW5 : WOld w s5' (ofSure ⟨Need.this rc, HoonSet.empty⟩ :: lazy' :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      refine ⟨by have := bF y hy; omega, fun x hx => ?_⟩
      obtain ⟨hx0, hx1, hx2, hx3⟩ := fr y hy x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm; exact hx1 (mem_regs_this hm)
      · rw [hl]; intro hm
        rcases (L'reg x hm).2 with h | h
        · omega
        · exact hx2 h
      · exact hx3 l hl
    have hN5 : NeedsOK s5' (lazy' :: rs.map (·.1)) := by
      intro l hl
      rcases List.mem_cons.1 hl with hl | hl
      · rw [hl]
        exact ⟨fun x hx => (L'reg x hx).1, fun y hy => keepS5 _ (hLent y (L'ent y hy))⟩
      · exact ⟨fun x hx => by have := rlt l hl x hx; omega, fun y hy => keepS5 _ ((hN l hl).2 y hy)⟩
    have hRA5 : RidersApart ((ofSure ⟨Need.this rc, HoonSet.empty⟩, A 0) :: (lazy', subj) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rw [mem_regs_this hx] at hx'
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'; exact L'rc hx'
          · exact rrc a ha hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => ridL' a ha x hx hx', hRA3⟩⟩
    have hpE : RunSpec.blur (RunNex w s6 nexCond subj (riders nexCond.th.there ((lazy', subj) :: rs))) =
        RunSpec.blur (match nommF libT (A 0) code n w.trace subj p with
          | some (Tone.zero v) => K w s5' (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) v
              ((lazy', subj) :: rs)
          | x => x) :=
      EC w subj ((lazy', subj) :: rs) n hW5 hN5 hRA5 hO hFp hRp' hSp
    -- from the goal of the test back over `+lazy-shut` to the block that branches
    have hWk : WOld w (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
        (lazy :: ofSure ⟨Need.this rc, HoonSet.empty⟩ :: rs.map (·.1)) := by
      refine ⟨hW.store, fun y hy => ?_⟩
      refine ⟨by have := bF y hy; show y.o < sS.g.bo + 1; omega, fun x hx => ?_⟩
      obtain ⟨hx0, hx1, hx2, hx3⟩ := fr y hy x hx
      refine ⟨hx0, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; exact hx2
      · rw [hl]; intro hm; exact hx1 (mem_regs_this hm)
      · exact hx3 l hl
    have hNk : NeedsOK (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
        (ofSure ⟨Need.this rc, HoonSet.empty⟩ :: rs.map (·.1)) := by
      intro l hl
      rcases List.mem_cons.1 hl with hl | hl
      · rw [hl]
        exact ⟨fun x hx => by rw [mem_regs_this hx]; exact hrc, fun y hy => (noent y hy).elim⟩
      · exact ⟨rlt l hl, fun y hy => by rw [old5 _ ((hN l hl).2 y hy)]; exact (hN l hl).2 y hy⟩
    have lazyT : ∀ x ∈ lazyRegs lazy, x ∉ lazyRegs (ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure LS)) :=
      fun x hx hx' => by rw [mem_regs_this hx'] at hx; exact hLrc hx
    have hRAk : ∀ v, RidersApart ((lazy, A 0) :: (ofSure ⟨Need.this rc, HoonSet.empty⟩, v) :: rs) := fun v =>
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'; exact lazyT x hx hx'
          · exact hA2 a ha x hx hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          rw [mem_regs_this hx] at hx'; exact rrc a ha hx', hRA3⟩⟩
    have stepK : ∀ v, K w s5' (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) v
          ((lazy', subj) :: rs) =
        Run w (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) (jmp0 sS.g.bo)
          (riders sS.g.bo ((ofSure ⟨Need.this rc, HoonSet.empty⟩, v) :: (lazy, subj) :: rs)) := by
      intro v
      have e1 : K w s5' (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) v
            ((lazy', subj) :: rs) =
          Run w s5' (jmp0 sS.g.bo)
            (riders sS.g.bo ((ofSure ⟨Need.this rc, HoonSet.empty⟩, v) :: (lazy', subj) :: rs)) := by
        rw [riders_cons]; rfl
      rw [e1, Run_reqEq hsf5' w _ (riders_swap sS.g.bo _ v lazy' subj rs
          (fun x hx hx' => by rw [mem_regs_this hx] at hx'; exact L'rc hx')),
        Run_reqEq hsf5 w _ (riders_swap sS.g.bo _ v lazy subj rs
          (fun x hx hx' => by rw [mem_regs_this hx] at hx'; exact hLrc hx')),
        riders_cons, riders_cons sS.g.bo lazy]
      exact SP.run w subj ((ofSure ⟨Need.this rc, HoonSet.empty⟩, v) :: rs) hWk hNk (hRAk v)
    -- the block that branches
    have hRAb : RidersApart ((lazy, subj) :: rs) :=
      (ridersApart_iff ((lazy, subj) :: rs)).2 ((ridersApart_iff ((lazy, A 0) :: rs)).1 hRA2)
    have hSb : ∀ a ∈ (lazy, subj) :: rs, rc ∉ flattenNeed a.1.sure.ned := by
      intro a ha h
      rcases List.mem_cons.1 ha with ha | ha
      · rw [ha] at h; exact hLrc (mem_lazyRegs.2 (Or.inl h))
      · exact rrc a ha (mem_lazyRegs.2 (Or.inl h))
    have hEb : ∀ q ∈ ridersE ((lazy, subj) :: rs), q.o < sS.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact unpM_lt hokS (hLent q' hq')
      · exact hN.ridersE_lt hokS q h
    show RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) = _
    rw [stepA, hpE]
    cases hpv : nommF libT (A 0) code n w.trace subj p with
    | none => rfl
    | some tp =>
      cases tp with
      | zero v =>
        show RunSpec.blur (K w s5' (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) v
            ((lazy', subj) :: rs)) =
          RunSpec.blur (if v = A 0 then Run (w.holding rc v) sS (jmp0 yes) (riders yes ((lazy, subj) :: rs))
            else if v = A 1 then Run (w.holding rc v) sS (jmp0 nuh) (riders nuh ((lazy, subj) :: rs))
            else some (Tone.two w.trace))
        rw [stepK v]
        by_cases hv0 : v = A 0
        · subst hv0
          rw [if_pos rfl, brn_law hsfS hokS rc yes nuh hrcn (A 0) yes (Or.inl ⟨rfl, rfl⟩)
            ⟨byes, hbyes, hpary⟩ w _ hRAb hSb hEb bF]
        · by_cases hv1 : v = A 1
          · subst hv1
            rw [if_neg hv0, if_pos rfl, brn_law hsfS hokS rc yes nuh hrcn (A 1) nuh (Or.inr ⟨rfl, rfl⟩)
              ⟨bnuh, hbnuh, hparn⟩ w _ hRAb hSb hEb bF]
          · rw [if_neg hv0, if_neg hv1, brn_crash_law hsfS rc yes nuh hrcn v hv0 hv1 w _ hRAb hSb hEb bF]
      | _ => rfl

/-! ## 4. The state after `+sect` -/

/-- The raw blocks of the state between the branches and the test. -/
theorem sixMid_raw (s : GenSf TM) (j0 j1 : Jmp) (region : List Nat) (x : Nat) :
    HoonMap.get (sixMid s j0 j1 region).g.blocks x =
      if x = s.g.bo + 1 then some ⟨[], [], Termin.hop j1⟩
      else if x = s.g.bo then some ⟨[], [], Termin.hop j0⟩ else HoonMap.get s.g.blocks x := by
  show HoonMap.get (HoonMap.put (HoonMap.put s.g.blocks s.g.bo _) (s.g.bo + 1) _) x = _
  rw [HoonMap.get_put, HoonMap.get_put]

section sectout

variable {rid : Nat} {Made : Bool → TM (Nat × List Nat)} {g g' : Gen TM} {E0 E1 J : Nat} {b0 b1 bt : Blob}
  {t0 t1 : Jmp} {W : List (Nat × Bool × Nat)}

/-- Every block is there after the threading. -/
theorem SectOut.isSome (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W) {x : Nat}
    (h : (HoonMap.get (unpM g) x).isSome = true) : (HoonMap.get (unpM g') x).isSome = true := by
  rw [isSome_unpM] at h ⊢
  rw [SO.blocks, HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
  by_cases h1 : x = E1
  · rw [if_pos h1]; rfl
  · rw [if_neg h1]
    by_cases h0 : x = E0
    · rw [if_pos h0]; rfl
    · rw [if_neg h0]
      by_cases hJ : x = J
      · rw [if_pos hJ]; rfl
      · rw [if_neg hJ]; exact h

/-- A block other than the three keeps its parameters, when none of them is a proxy. -/
theorem SectOut.keep_other (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hM : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e) {x : Nat} (h0 : x ≠ E0)
    (h1 : x ≠ E1) (hJ : x ≠ J)
    (hp : ∀ b, HoonMap.get g.blocks x = some b → ∀ r ∈ b.par, HoonMap.get g.cond r = none) {b : Blob}
    (hb : HoonMap.get (unpM g) x = some b) : ∃ b', HoonMap.get (unpM g') x = some b' ∧ b'.par = b.par := by
  rw [get_unpM] at hb ⊢
  rw [SO.raw_other h0 h1 hJ]
  cases hr : HoonMap.get g.blocks x with
  | none => rw [hr] at hb; cases hb
  | some bb =>
    rw [hr] at hb
    have hb' : some (renBlob (unproxy g.cond) bb) = some b := hb
    cases hb'
    refine ⟨_, rfl, ?_⟩
    show bb.par.map (unproxy g'.cond) = bb.par.map (unproxy g.cond)
    exact List.map_congr_left (fun r hr' => by
      rw [unproxy_fix (SO.cond_none hM (hp bb hr r hr')), unproxy_fix (hp bb hr r hr')])

end sectout

/-- **The fork of the two branches holds the requests of both needs**: for every request of the need of the yes
branch at `yes` there is one of the fork at the same block with the same need, and the same for the no branch at
`nuh`, when no entry of either is at `yes` or `nuh`. -/
theorem BranchFork.covers {e : ForkE LS} {yes nuh : Nat} {l0 l1 : Lazy LS} (B : BranchFork e yes nuh l0 l1)
    (hyn : yes ≠ nuh) (h0y : ∀ q ∈ entries (A 0) l0, q.o ≠ yes ∧ q.o ≠ nuh)
    (h1y : ∀ q ∈ entries (A 0) l1, q.o ≠ yes ∧ q.o ≠ nuh) (v : Noun) :
    (∀ q ∈ about (A 0) yes l0, ∃ q' ∈ aboutForks v [e], q'.o = q.o ∧ q'.sur = q.sur) ∧
    (∀ q ∈ about (A 0) nuh l1, ∃ q' ∈ aboutForks v [e], q'.o = q.o ∧ q'.sur = q.sur) := by
  have e0 : ∀ q, q ∈ entries v l0 → q.o ≠ yes ∧ q.o ≠ nuh := fun q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq; rw [← ho]; exact h0y q' hq'
  have e1 : ∀ q, q ∈ entries v l1 → q.o ≠ yes ∧ q.o ≠ nuh := fun q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq; rw [← ho]; exact h1y q' hq'
  constructor
  · intro q hq
    rw [about_eq, List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨Z, hZ, _⟩ := B.at_yes hyn v (fun q hq => (e0 q hq).1) (fun q hq => (e1 q hq).1)
      have hm : (⟨yes, l0.sure, v⟩ : Req) ∈ (aboutForks v [e]).filter (·.o == yes) := by
        rw [hZ]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      exact ⟨_, (List.mem_filter.1 hm).1, rfl, rfl⟩
    · have hq' : reV v q ∈ entries v l0 := by rw [entries_reV]; exact List.mem_map_of_mem hq
      have hm : reV v q ∈ (aboutForks v [e]).filter (·.o == q.o) := by
        rw [B.at_other v q.o (h0y q hq).1 (h0y q hq).2]
        exact List.mem_append_left _ (List.mem_filter.2 ⟨hq', beq_self_eq_true _⟩)
      exact ⟨_, (List.mem_filter.1 hm).1, rfl, rfl⟩
  · intro q hq
    rw [about_eq, List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨Z, hZ, _⟩ := B.at_nuh hyn v (fun q hq => (e0 q hq).2) (fun q hq => (e1 q hq).2)
      have hm : (⟨nuh, l1.sure, v⟩ : Req) ∈ (aboutForks v [e]).filter (·.o == nuh) := by
        rw [hZ]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      exact ⟨_, (List.mem_filter.1 hm).1, rfl, rfl⟩
    · have hq' : reV v q ∈ entries v l1 := by rw [entries_reV]; exact List.mem_map_of_mem hq
      have hm : reV v q ∈ (aboutForks v [e]).filter (·.o == q.o) := by
        rw [B.at_other v q.o (h1y q hq).1 (h1y q hq).2]
        exact List.mem_append_right _ (List.mem_filter.2 ⟨hq', beq_self_eq_true _⟩)
      exact ⟨_, (List.mem_filter.1 hm).1, rfl, rfl⟩

section forkpath

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

/-- **The state after the threading of `+sect` on the path of `+fork`**: `SectOut` for the copies at `bo-gen`
and `bo-gen + 1` and the join at `bo-gen + 2`; the state between the branches and the test and the state after
the threading are well formed; a proxy that a branch made is a proxy between, made after `+fork`; the three raw
blocks before the threading. -/
theorem ForkedL.sect_out (F : ForkedL s gF laz th l0 l1 n0 n1 gm L)
    {sR sQ : GenSf TM} {rid : Nat} {region : List Nat} {nex1 nex0 : NextL LS}
    (P1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 (jmp0 (s.g.bo + 1)) (rid :: region) nex1)
    (S1 : Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (rid :: region) nex1)
    (P0 : PostN sR sQ l0 (jmp0 s.g.bo) (rid :: region) nex0)
    (S0 : Struct sR.g sQ.g [l0] (· = s.g.bo) (rid :: region) nex0)
    {sM : GenSf TM} (hsM : sM = sixMid sQ nex0.th nex1.th (rid :: region)) {gS : Gen TM}
    (hsect : sectThread rid s.g.bo (s.g.bo + 1) gF.cond sR.g.cond sM.g = some ((), gS)) :
    ∃ W, SectOut rid (sectMade sM.g gF.cond sR.g.cond) sM.g gS s.g.bo (s.g.bo + 1) (s.g.bo + 2)
        ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩
        ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩
        ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
        ⟨(flattenNeed n0).map some, s.g.bo + 2⟩ ⟨(flattenNeed n1).map some, s.g.bo + 2⟩ W ∧
      StOK sM ∧ StOK (⟨gS, sQ.soft, sQ.sofp⟩ : GenSf TM) ∧
      (∀ y k e, HoonMap.get (sectMade sM.g gF.cond sR.g.cond y) k = some e →
        HoonMap.get sM.g.cond k = some e ∧ gF.re ≤ k) ∧
      HoonMap.get sM.g.blocks s.g.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩ ∧
      HoonMap.get sM.g.blocks (s.g.bo + 1) =
        some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩ ∧
      HoonMap.get sM.g.blocks (s.g.bo + 2) = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
  have hbF := F.bounds
  have hokQ := P0.ok
  have hokR := P1.ok
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have hb0 := P0.bo_le
  have ht0 : nex0.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P0.th_blk; exact unpM_lt hokQ (by rw [hb]; rfl)
  have ht1 : nex1.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P1.th_blk
    have := unpM_lt hokR (by rw [hb]; rfl)
    omega
  have hokM : StOK sM := by rw [hsM]; exact sixMid_ok hokQ _ _ _ ht0 ht1 P0.th_args P1.th_args
  have h3 : ∀ x, s.g.bo ≤ x → x < s.g.bo + 3 → HoonMap.get sM.g.blocks x = HoonMap.get gF.blocks x :=
    fun x h1 h2 => by
      rw [hsM, sixMid_raw, if_neg (by omega), if_neg (by omega)]
      exact F.raw_after S1 S0 (by omega) (fun d hd => by have := F.kid_range hd; omega)
  obtain ⟨r0, r1, rj⟩ := F.raw_three
  have e0 : HoonMap.get sM.g.blocks s.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩ := by
    rw [h3 _ (Nat.le_refl _) (by omega)]; exact r0
  have e1 : HoonMap.get sM.g.blocks (s.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩ := by
    rw [h3 _ (by omega) (by omega)]; exact r1
  have ej : HoonMap.get sM.g.blocks (s.g.bo + 2) =
      some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩ := by
    rw [h3 _ (by omega) (by omega)]; exact rj
  obtain ⟨W, SO⟩ := sectThread_law rid s.g.bo (s.g.bo + 1) gF.cond sR.g.cond sM.g gS hsect e0 rfl e1 rfl ej
    (by show s.g.bo ≠ s.g.bo + 2; omega) (by show s.g.bo + 1 ≠ s.g.bo + 2; omega) (by omega)
  have hMd : ∀ y k e, HoonMap.get (sectMade sM.g gF.cond sR.g.cond y) k = some e →
      HoonMap.get sM.g.cond k = some e ∧ gF.re ≤ k := fun y k e h => by
    rw [hsM] at h ⊢
    have h2 := made_branches P1 P0 (fun k hk => S0.loc.cond k hk (fun h => h)) _ _ _ y k e h
    refine ⟨h2.1, ?_⟩
    cases y with
    | true =>
      have := h2.2
      rw [if_pos rfl] at this
      omega
    | false =>
      have := h2.2
      rw [if_neg (by decide)] at this
      exact this.1
  refine ⟨W, SO, hokM, ?_, hMd, e0, e1, ej⟩
  exact SO.ok (sf := sQ.soft) ⟨hokM.nodrop, hokM.lab, hokM.acyc, hokM.defs, hokM.cond, hokM.uses⟩ e0 rfl e1 rfl ej
    rfl rfl (by omega) (by show s.g.bo ≠ s.g.bo + 2; omega) (by show s.g.bo + 1 ≠ s.g.bo + 2; omega)
    (fun y k e h => (hMd y k e h).1)

end forkpath

/-! ## 5. The steps of the model -/

/-- The steps of the path up to the block that branches: `+fork` on the register `re-gen`, the two branches
toward the copies in their region, `+sect`, the need of the branches after `+past-fork`, the block. -/
structure SixFSteps (cod : Bell → Option Bool) (rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s : GenSf TM) (g0 g1 : NextL LS) (gF : Gen TM)
    (nex1 : NextL LS) (sR : GenSf TM) (nex0 : NextL LS) (sQ : GenSf TM) (res : Lazy LS × Nat × Nat)
    (sS : GenSf TM) (lazy : Lazy LS) (o : Nat) (s5 : GenSf TM) : Prop where
  hf : forkL ⟨laz, th⟩ s.g.re { s.g with re := s.g.re + 1 } = some ((g0, g1), gF)
  h1 : rr (CGoalL.next g1.laz g1.th) (gF.id :: region) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ = some (nex1, sR)
  h0 : rq (CGoalL.next g0.laz g0.th) (gF.id :: region) sR = some (nex0, sQ)
  hsect : liftS (sect nex0 nex1 g0.th.there g1.th.there (gF.id :: region) gF.cond sR.g.cond) sQ = some (res, sS)
  hl : pastFork cod res.1 p = some lazy
  he : liftS (emit ⟨[], [], Termin.brn s.g.re (jmp0 res.2.1) (jmp0 res.2.2)⟩) sS = some (o, s5)

/-- The path of the model at `mono` `|`, step by step. -/
theorem sixF_steps (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextForkCS cod rp rq rr p laz th region s = some (nex, s7)) :
    ∃ g0 g1 gF nex1 sR nex0 sQ res sS lazy o s5 lazy' s5' nexCond s6,
      SixFSteps cod rq rr p laz th region s g0 g1 gF nex1 sR nex0 sQ res sS lazy o s5 ∧
      lazyShutS o lazy s5 = some (lazy', s5') ∧
      rp (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o)) region s5' = some (nexCond, s6) ∧
      liftS (copyL nexCond lazy') s6 = some (nex, s7) := by
  unfold sixNextForkCS at h
  obtain ⟨rc, sa, e1, h⟩ := bind_some h
  have e1' : some (s.g.re, reS s) = some (rc, sa) := e1
  cases e1'
  obtain ⟨⟨g0, g1⟩, sF, e2, h⟩ := bind_some h
  obtain ⟨gF, hf, rfl⟩ := liftS_some e2
  obtain ⟨rid, sI, e3, h⟩ := bind_some h
  have e3' : some (gF.id, (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (rid, sI) := e3
  cases e3'
  obtain ⟨cB, sI', e5, h⟩ := bind_some h
  obtain ⟨ecB, esI⟩ := getCond_eq e5
  rw [ecB, esI] at h
  obtain ⟨nex1, sR, h1, h⟩ := bind_some h
  obtain ⟨cW, sR', e6, h⟩ := bind_some h
  obtain ⟨ecW, esR⟩ := getCond_eq e6
  rw [ecW, esR] at h
  obtain ⟨nex0, sQ, h0, h⟩ := bind_some h
  obtain ⟨res, sS, hs, h⟩ := bind_some h
  obtain ⟨lazy, sS', hl, h⟩ := bind_some h
  obtain ⟨hl', eS⟩ := liftO_eq _ _ _ _ hl
  rw [eS] at h
  obtain ⟨o, s5, he, h⟩ := bind_some h
  obtain ⟨lazy', s5', hshut, h⟩ := bind_some h
  obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
  exact ⟨g0, g1, gF, nex1, sR, nex0, sQ, res, sS, lazy, o, s5, lazy', s5', nexCond, s6,
    ⟨hf, h1, h0, hs, hl', he⟩, hshut, hc, h⟩

/-- The path of the model at `mono` `&`, step by step: the same steps, every one on the code alone. -/
theorem sixF_steps_H (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextForkC cod rp rq rr p laz th region) s = some (nex, s7)) :
    ∃ g0 g1 gF nex1 sR nex0 sQ res sS lazy o s5 lazy' s5' nexCond s6,
      SixFSteps cod (fun g rg => liftS (rq g rg)) (fun g rg => liftS (rr g rg)) p laz th region s g0 g1 gF nex1
        sR nex0 sQ res sS lazy o s5 ∧
      liftS (lazyShut o lazy) s5 = some (lazy', s5') ∧
      liftS (rp (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o)) region) s5' =
        some (nexCond, s6) ∧
      liftS (copyL nexCond lazy') s6 = some (nex, s7) := by
  unfold sixNextForkC at h
  rw [liftS_bind] at h
  obtain ⟨rc, sa, e1, h⟩ := bind_some h
  have e1' : some (s.g.re, reS s) = some (rc, sa) := e1
  cases e1'
  rw [liftS_bind] at h
  obtain ⟨⟨g0, g1⟩, sF, e2, h⟩ := bind_some h
  obtain ⟨gF, hf, rfl⟩ := liftS_some e2
  try dsimp only at h
  rw [liftS_bind] at h
  obtain ⟨rid, sI, e3, h⟩ := bind_some h
  have e3' : some (gF.id, (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (rid, sI) := e3
  cases e3'
  try dsimp only at h
  rw [liftS_bind] at h
  obtain ⟨cB, sI', e5, h⟩ := bind_some h
  obtain ⟨ecB, esI⟩ := getCond_eq e5
  rw [ecB, esI] at h
  rw [liftS_bind] at h
  obtain ⟨nex1, sR, h1, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨cW, sR', e6, h⟩ := bind_some h
  obtain ⟨ecW, esR⟩ := getCond_eq e6
  rw [ecW, esR] at h
  rw [liftS_bind] at h
  obtain ⟨nex0, sQ, h0, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨res, sS, hs, h⟩ := bind_some h
  obtain ⟨lz, yes, nuh⟩ := res
  try dsimp only at h
  rw [liftS_bind] at h
  obtain ⟨lazy, sS', hl, h⟩ := bind_some h
  obtain ⟨hl', eS⟩ := liftO_eq _ _ _ _ hl
  rw [eS] at h
  rw [liftS_bind] at h
  obtain ⟨o, s5, he, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨lazy', s5', hshut, h⟩ := bind_some h
  rw [liftS_bind] at h
  obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
  exact ⟨g0, g1, gF, nex1, sR, nex0, sQ, (lz, yes, nuh), sS, lazy, o, s5, lazy', s5', nexCond, s6,
    ⟨hf, h1, h0, hs, hl', he⟩, hshut, hc, h⟩

/-- **No soft call is open on the way when none is open at the end**: every step of the path keeps the soft
calls or is a run that has (RUN). -/
theorem sixF_soft {env : CallEnv} {code : Bell → Option Nomm} {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
    {p q r : Nomm} (hp : RunLawNG rp env code p) (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {s : GenSf TM} {g0 g1 : NextL LS} {gF : Gen TM}
    {nex1 : NextL LS} {sR : GenSf TM} {nex0 : NextL LS} {sQ : GenSf TM} {res : Lazy LS × Nat × Nat}
    {sS : GenSf TM} {lazy : Lazy LS} {o : Nat} {s5 : GenSf TM}
    (st : SixFSteps env.cod rq rr p laz th region s g0 g1 gF nex1 sR nex0 sQ res sS lazy o s5)
    {lazy' : Lazy LS} {s5' : GenSf TM} (hshut : liftS (lazyShut o lazy) s5 = some (lazy', s5'))
    {nexCond : NextL LS} {s6 : GenSf TM}
    (hc : rp (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o)) region s5' = some (nexCond, s6))
    {nex : NextL LS} {s7 : GenSf TM} (hlast : liftS (copyL nexCond lazy') s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) :
    softFree s6 = true ∧ softFree s5' = true ∧ softFree s5 = true ∧ softFree sS = true ∧ softFree sQ = true ∧
      softFree sR = true ∧ softFree (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM) = true ∧
      softFree s = true := by
  obtain ⟨hf, h1, h0, hsect, hl, he⟩ := st
  obtain ⟨soft1, -⟩ := hr _ _ _ _ sR nex1 h1
  obtain ⟨softq, -⟩ := hq _ _ _ sR sQ nex0 h0
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hsf5' : softFree s5' = true := (hp _ _ _ s5' s6 nexCond hc).1 hsf6
  have hsf5 : softFree s5 = true := by rw [← softFree_congr (liftS_soft hshut).1]; exact hsf5'
  have hsfS : softFree sS = true := by rw [← softFree_congr (liftS_soft he).1]; exact hsf5
  have hsfQ : softFree sQ = true := by rw [← softFree_congr (liftS_soft hsect).1]; exact hsfS
  have hsfR : softFree sR = true := softq hsfQ
  have hsfI : softFree (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM) = true := soft1 hsfR
  have hsf : softFree s = true := by
    rw [← softFree_congr (s := s) (s' := ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩) rfl]; exact hsfI
  exact ⟨hsf6, hsf5', hsf5, hsfS, hsfQ, hsfR, hsfI, hsf⟩

/-! ## 6. The two branches -/

/-- **What `+fork` and the two branches leave on the path of `+fork`**: `ForkedL`, the state with the new id well
formed, and for each branch its goal, `PostN` and `RunEqN`. -/
structure ForkBr (env : CallEnv) (code : Bell → Option Nomm) (q r : Nomm) (s : GenSf TM) (gF : Gen TM)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (l0 l1 : Lazy LS) (n0 n1 : Need) (gm : Gen TM)
    (L : List LinkD) (nex1 : NextL LS) (sR : GenSf TM) (nex0 : NextL LS) (sQ : GenSf TM) : Prop where
  F : ForkedL s gF laz th l0 l1 n0 n1 gm L
  okI : StOK (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM)
  G1 : GoalN (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM) l1 (jmp0 (s.g.bo + 1))
  P1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 (jmp0 (s.g.bo + 1)) (gF.id :: region) nex1
  E1 : RunEqN env code r l1 (jmp0 (s.g.bo + 1)) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR nex1
  G0 : GoalN sR l0 (jmp0 s.g.bo)
  P0 : PostN sR sQ l0 (jmp0 s.g.bo) (gF.id :: region) nex0
  E0 : RunEqN env code q l0 (jmp0 s.g.bo) sR sQ nex0

set_option maxHeartbeats 1600000 in
/-- **The two branches after `+fork`**, from (RUN) of the runs of q and r, when no soft call is open after the yes
branch and the static part of the state is well formed at each (`hpre1`, `hpre0`): the no branch runs toward the copy at `bo-gen + 1`, the yes branch toward the copy at `bo-gen`, whose
goal is well formed after the no branch. -/
theorem fork_branches (env : CallEnv) (code : Bell → Option Nomm)
    (rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (q r : Nomm) (hq : RunLawNG rq env code q)
    (hr : RunLawNG rr env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    {s : GenSf TM} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM} {L : List LinkD} {gF : Gen TM}
    {nex1 : NextL LS} {sR : GenSf TM} {nex0 : NextL LS} {sQ : GenSf TM}
    (F : ForkedL s gF laz th l0 l1 n0 n1 gm L)
    (h1 : rr (CGoalL.next l1 (jmp0 (s.g.bo + 1))) (gF.id :: region) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ =
      some (nex1, sR))
    (h0 : rq (CGoalL.next l0 (jmp0 s.g.bo)) (gF.id :: region) sR = some (nex0, sQ))
    (hsfQ : softFree sQ = true) (hok : StOK s) (hG : GoalN s laz th)
    (hpre1 : StatPre ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ (CGoalL.next l1 (jmp0 (s.g.bo + 1)))
      (gF.id :: region))
    (hpre0 : StatPre sR (CGoalL.next l0 (jmp0 s.g.bo)) (gF.id :: region)) :
    ForkBr env code q r s gF laz th region l0 l1 n0 n1 gm L nex1 sR nex0 sQ := by
  obtain ⟨soft1, hrm⟩ := hr _ _ _ _ sR nex1 h1
  obtain ⟨softq, hqm⟩ := hq _ _ _ sR sQ nex0 h0
  have hsfR : softFree sR = true := softq hsfQ
  have hbF := F.bounds
  have hbm : gm.bo = s.g.bo + 3 := F.forked.bo
  have htg : gm.tags = s.g.tags := F.forked.tags
  have hcm : gm.cond = s.g.cond := F.forked.cond
  have hokI : StOK (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM) := by
    have h := F.ok hG
    exact ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses⟩
  have G0F := F.goal0 hok hG
  have G1F := F.goal1 hok hG
  have hk0 : ∀ d ∈ L, s.g.bo + 3 ≤ d.k0 ∧ d.k0 < gF.bo := fun d hd => (F.kid_range hd).1
  have hk1 : ∀ d ∈ L, s.g.bo + 3 ≤ d.k1 ∧ d.k1 < gF.bo := fun d hd => (F.kid_range hd).2.1
  -- the no branch, toward the copy at `bo-gen + 1`
  have hP1 : PostN ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR l1 (jmp0 (s.g.bo + 1)) (gF.id :: region) nex1 ∧
      RunEqN env code r l1 (jmp0 (s.g.bo + 1)) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR nex1 :=
    hrm hsfR hokI ⟨G1F.th_args, G1F.th_blk, G1F.ent, G1F.regs, G1F.nodup, G1F.ncond⟩ hpre1
  obtain ⟨P1, E1⟩ := hP1
  have hokR := P1.ok
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have fr1 : ∀ o, o < gF.bo → (∀ d ∈ L, o ≠ d.k1) → HoonMap.get (unpM sR.g) o = HoonMap.get (unpM gF) o :=
    fun o ho hn => P1.frame o ho (fun q hq e => by
      obtain ⟨d, hd, e'⟩ := (F.ent1 _).1 ⟨l1, List.mem_singleton.2 rfl, q, hq, e⟩; exact hn d hd e')
  -- the yes branch, toward the copy at `bo-gen`
  have G0 : GoalN sR l0 (jmp0 s.g.bo) := by
    refine ⟨rfl, ?_, fun q hq => ?_, fun r hr => ?_, G0F.nodup, fun r hr => ?_⟩
    · obtain ⟨b, hb, hp⟩ := G0F.th_blk
      refine ⟨b, ?_, hp⟩
      show HoonMap.get (unpM sR.g) s.g.bo = some b
      rw [fr1 s.g.bo (by omega) (fun d hd => by have := hk1 d hd; omega)]; exact hb
    · obtain ⟨d, hd, e⟩ := (F.ent0 _).1 ⟨l0, List.mem_singleton.2 rfl, q, hq, rfl⟩
      rw [fr1 q.o (by rw [e]; exact (hk0 d hd).2) (fun d' hd' h => F.k01 hd hd' (e.symm.trans h))]
      exact G0F.ent q hq
    · have : r < gF.re := G0F.regs r hr
      omega
    · have hF0 : HoonMap.get gF.cond r = none := G0F.ncond r hr
      have hlt := (F.regs_range (Or.inl hr)).2
      cases e : HoonMap.get sR.g.cond r with
      | none => rfl
      | some v =>
        rcases P1.cond r v e with h | h
        · have h' : HoonMap.get gF.cond r = some v := h
          rw [hF0] at h'; cases h'
        · have : gF.re ≤ r := h.1
          omega
  have hP0 : PostN sR sQ l0 (jmp0 s.g.bo) (gF.id :: region) nex0 ∧
      RunEqN env code q l0 (jmp0 s.g.bo) sR sQ nex0 := hqm hsfQ hokR G0 hpre0
  obtain ⟨P0, E0⟩ := hP0
  exact ⟨F, hokI,
    ⟨G1F.th_args, G1F.th_blk, G1F.ent, G1F.regs, G1F.nodup, G1F.ncond⟩, P1, E1, G0, P0, E0⟩

/-! ## 7. The case -/

/-- **What the path leaves between `+sect` and the test**, for the shape of the code: the blocks `yes` and `nuh`
are `bo-gen` and `bo-gen + 1` of the state after the yes branch; the threading (`SectOut`) from the state `sM`
with these two blocks, its three raw blocks, the two states well formed, the proxies that the branches made; the
register forked on is no proxy; the state with the block that branches is well formed and the need `lazy` of the
two branches is a goal at it; the registers, the entry blocks and the tags of `lazy`. -/
structure ForkMidPre (s : GenSf TM) (gF : Gen TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (n0 n1 : Need)
    (sR sQ : GenSf TM) (res : Lazy LS × Nat × Nat) (sS : GenSf TM) (lazy : Lazy LS) (sM : GenSf TM)
    (W : List (Nat × Bool × Nat)) : Prop where
  yes_eq : res.2.1 = sQ.g.bo
  nuh_eq : res.2.2 = sQ.g.bo + 1
  SO : SectOut gF.id (sectMade sM.g gF.cond sR.g.cond) sM.g sS.g s.g.bo (s.g.bo + 1) (s.g.bo + 2)
    ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩
    ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩
    ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
    ⟨(flattenNeed n0).map some, s.g.bo + 2⟩ ⟨(flattenNeed n1).map some, s.g.bo + 2⟩ W
  rb0 : HoonMap.get sM.g.blocks s.g.bo = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩
  rb1 : HoonMap.get sM.g.blocks (s.g.bo + 1) = some ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩
  rbj : HoonMap.get sM.g.blocks (s.g.bo + 2) = some ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩
  okM : StOK sM
  okS : StOK sS
  made : ∀ y k e, HoonMap.get (sectMade sM.g gF.cond sR.g.cond y) k = some e →
    HoonMap.get sM.g.cond k = some e ∧ gF.re ≤ k
  rcn : HoonMap.get sS.g.cond s.g.re = none
  ok5 : StOK (emitS sS ⟨[], [], Termin.brn s.g.re (jmp0 sQ.g.bo) (jmp0 (sQ.g.bo + 1))⟩)
  G5 : GoalN (emitS sS ⟨[], [], Termin.brn s.g.re (jmp0 sQ.g.bo) (jmp0 (sQ.g.bo + 1))⟩) lazy (jmp0 sS.g.bo)
  lreg : ∀ x ∈ lazyRegs lazy, s.g.re < x ∧ x < sQ.g.re
  lbo : ∀ q ∈ entries (A 0) lazy, s.g.bo + 3 ≤ q.o ∧ q.o < sQ.g.bo + 2
  ltag : ∀ q ∈ entries (A 0) lazy, ∃ t, HoonMap.get sS.g.tags q.o = some t ∧
    (region <:+ t ∨ ∃ q' ∈ entries (A 0) laz, HoonMap.get s.g.tags q'.o = some t)

/-- **What the path leaves between `+sect` and the end**: `ForkMidPre`, the steps of the rest (`TailMid`), and a
proxy at the end is a proxy after `+sect` or a later register. -/
structure ForkMid (s : GenSf TM) (gF : Gen TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (n0 n1 : Need)
    (sR sQ : GenSf TM) (res : Lazy LS × Nat × Nat) (sS : GenSf TM) (lazy lazy' : Lazy LS) (s5' s6 : GenSf TM)
    (nexCond : NextL LS) (s7 sM : GenSf TM) (W : List (Nat × Bool × Nat)) : Prop where
  pre : ForkMidPre s gF laz th region n0 n1 sR sQ res sS lazy sM W
  tail : TailMid sS s5' s6 s.g.re sQ.g.bo (sQ.g.bo + 1) lazy lazy' region nexCond
  tcond : ∀ k e, HoonMap.get s7.g.cond k = some e → HoonMap.get sS.g.cond k = some e ∨ sS.g.re ≤ k

set_option maxHeartbeats 6400000 in
/-- **The path of `+fork` after its steps**: `PostN` and `RunEqN` of the `%6`, with no soft call open in the
final state, and `ForkMid`.  The three runs `rp`, `rq`, `rr` are any runs that have (RUN) toward a goal with a
need.  What `+fork` and the two branches leave (`ForkBr`, from `fork_branches`), the shape of the code of the two
branches (`Struct`) and the clauses on proxies (`Prox`, and no definition of a proxy is a proxy) are hypotheses
here: `stat_six_fork_main` (`RunForkS.lean`) has them from the static law of the runs. -/
theorem six_fork_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawNG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    {s : GenSf TM} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM} {L : List LinkD} {gF : Gen TM}
    {nex1 : NextL LS} {sR : GenSf TM} {nex0 : NextL LS}
    {sQ : GenSf TM} {res : Lazy LS × Nat × Nat} {sS : GenSf TM} {lazy : Lazy LS} {o : Nat} {s5 : GenSf TM}
    (st : SixFSteps env.cod rq rr p laz th region s ⟨l0, jmp0 s.g.bo⟩ ⟨l1, jmp0 (s.g.bo + 1)⟩ gF nex1 sR nex0 sQ
      res sS lazy o s5)
    {lazy' : Lazy LS} {s5' : GenSf TM} (hshut : liftS (lazyShut o lazy) s5 = some (lazy', s5'))
    {nexCond : NextL LS} {s6 : GenSf TM}
    (hc : rp (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o)) region s5' = some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (copyL nexCond lazy') s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) (hok : StOK s) (hG : GoalN s laz th)
    (FB : ForkBr env code q r s gF laz th region l0 l1 n0 n1 gm L nex1 sR nex0 sQ)
    (S1 : Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (gF.id :: region) nex1)
    (S0 : Struct sR.g sQ.g [l0] (· = s.g.bo) (gF.id :: region) nex0)
    (hproxR : Prox sR.g) (hproxQ : Prox sQ.g)
    (hprox2 : ∀ k e, HoonMap.get sQ.g.cond k = some e → HoonMap.get sQ.g.cond e.1 = none)
    (hpre5 : ∀ W sM, sM = sixMid sQ nex0.th nex1.th (gF.id :: region) →
      ForkMidPre s gF laz th region n0 n1 sR sQ res sS lazy sM W →
      StatPre s5' (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o)) region) :
    PostN s s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s s7 nex ∧
      (∃ W sM, sM = sixMid sQ nex0.th nex1.th (gF.id :: region) ∧
        ForkMid s gF laz th region n0 n1 sR sQ res sS lazy lazy' s5' s6 nexCond s7 sM W) ∧
      s.g.bo ≤ nex.th.there := by
  -- no soft call is open on the way
  obtain ⟨hsf6, hsf5', hsf5, hsfS, hsfQ, hsfR, hsfI, hsf⟩ := sixF_soft hp hq hr st hshut hc hlast hsf7
  obtain ⟨hf, h1, h0, hsect, hl, he⟩ := st
  -- `+fork` and the two branches
  have F := FB.F
  have hbF := F.bounds
  have hbm : gm.bo = s.g.bo + 3 := F.forked.bo
  have htg : gm.tags = s.g.tags := F.forked.tags
  have hcm : gm.cond = s.g.cond := F.forked.cond
  have hk0 : ∀ d ∈ L, s.g.bo + 3 ≤ d.k0 ∧ d.k0 < gF.bo := fun d hd => (F.kid_range hd).1
  have hk1 : ∀ d ∈ L, s.g.bo + 3 ≤ d.k1 ∧ d.k1 < gF.bo := fun d hd => (F.kid_range hd).2.1
  have P1 := FB.P1
  have E1 : RunEqN env code r l1 (jmp0 (s.g.bo + 1)) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ sR nex1 := FB.E1
  have hokR := P1.ok
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have P0 := FB.P0
  have E0 : RunEqN env code q l0 (jmp0 s.g.bo) sR sQ nex0 := FB.E0
  have hokQ := P0.ok
  have hb0 := P0.bo_le
  have hr0 := P0.re_le
  obtain ⟨ent0, ent1, reg0, reg1⟩ := F.ents_after P1 P0
  have lt0 : ∀ v q, q ∈ entries v nex0.laz → s.g.bo + 3 ≤ q.o ∧ q.o < sQ.g.bo := fun v q hq => by
    rcases ent0 v q hq with h | ⟨d, hd, h⟩
    · omega
    · have := hk0 d hd; omega
  have lt1 : ∀ v q, q ∈ entries v nex1.laz → s.g.bo + 3 ≤ q.o ∧ q.o < sR.g.bo := fun v q hq => by
    rcases ent1 v q hq with h | ⟨d, hd, h⟩
    · omega
    · have := hk1 d hd; omega
  have ha0 := P0.th_args
  have ha1 := P1.th_args
  have ht0 : nex0.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P0.th_blk; exact unpM_lt hokQ (by rw [hb]; rfl)
  have ht1 : nex1.th.there < sR.g.bo := by
    obtain ⟨b, hb, _⟩ := P1.th_blk; exact unpM_lt hokR (by rw [hb]; rfl)
  -- `+sect`
  have S1' : Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (gF.id :: region) nex1 := S1
  have S0' : Struct sR.g sQ.g [l0] (· = s.g.bo) (gF.id :: region) nex0 := S0
  obtain ⟨_, _, hres, _, hthr⟩ := sect_steps nex0 nex1 _ _ gF.id region _ _ sQ sS res hsect hokQ.nodrop
  subst hres
  have hthr' : sectThread gF.id s.g.bo (s.g.bo + 1) gF.cond sR.g.cond
      (sixMid sQ nex0.th nex1.th (gF.id :: region)).g = some ((), sS.g) := hthr
  obtain ⟨e2, rfl, BF⟩ := pastFork_branch env.cod sQ.g.bo (sQ.g.bo + 1) nex0.laz nex1.laz p lazy hl
  have he' : liftS (emit ⟨[], [], Termin.brn s.g.re (jmp0 sQ.g.bo) (jmp0 (sQ.g.bo + 1))⟩) sS = some (o, s5) := he
  obtain ⟨sM, hsM⟩ : ∃ sM, sM = sixMid sQ nex0.th nex1.th (gF.id :: region) := ⟨_, rfl⟩
  obtain ⟨W, SO, hokM, hokS', hMd, rb0, rb1, rbj⟩ := F.sect_out P1 S1' P0 S0' hsM (by rw [hsM]; exact hthr')
  have hokS : StOK sS := ⟨hokS'.nodrop, hokS'.lab, hokS'.acyc, hokS'.defs, hokS'.cond, hokS'.uses⟩
  have hM : ∀ y k e, HoonMap.get (sectMade sM.g gF.cond sR.g.cond y) k = some e →
      HoonMap.get sM.g.cond k = some e := fun y k e h => (hMd y k e h).1
  have hboM : sM.g.bo = sQ.g.bo + 2 := by rw [hsM]; rfl
  have hreM : sM.g.re = sQ.g.re := by rw [hsM]; rfl
  have hcM : sM.g.cond = sQ.g.cond := by rw [hsM]; rfl
  have hsfM : softFree sM = true := by rw [hsM]; exact hsfQ
  have hboS : sS.g.bo = sQ.g.bo + 2 := by rw [SO.bo, hboM]
  have hreS : sQ.g.re ≤ sS.g.re := by rw [SO.re, hreM]; omega
  have rawM : ∀ x, HoonMap.get sM.g.blocks x =
      if x = sQ.g.bo + 1 then some ⟨[], [], Termin.hop nex1.th⟩
      else if x = sQ.g.bo then some ⟨[], [], Termin.hop nex0.th⟩ else HoonMap.get sQ.g.blocks x := fun x => by
    rw [hsM]; exact sixMid_raw sQ _ _ _ x
  have UM : ∀ x, HoonMap.get (unpM sM.g) x =
      if x = sQ.g.bo + 1 then some (renBlob (unproxy sQ.g.cond) ⟨[], [], Termin.hop nex1.th⟩)
      else if x = sQ.g.bo then some (renBlob (unproxy sQ.g.cond) ⟨[], [], Termin.hop nex0.th⟩)
      else HoonMap.get (unpM sQ.g) x := fun x => by rw [hsM]; exact sixMid_get sQ _ _ _ x
  have tgS : ∀ x, HoonMap.get sS.g.tags x =
      if x = sQ.g.bo + 1 then some (gF.id :: region) else if x = sQ.g.bo then some (gF.id :: region)
      else HoonMap.get sQ.g.tags x := fun x => by
    rw [SO.tags, hsM]; exact sixMid_tags sQ _ _ _ x
  -- every block stays
  have ksF : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → (HoonMap.get (unpM gF) x).isSome = true :=
    fun x h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨b', hb', _⟩ := F.keep hok hG x b hb
      rw [hb']; rfl
  have kFR : ∀ x, (HoonMap.get (unpM gF) x).isSome = true → (HoonMap.get (unpM sR.g) x).isSome = true :=
    fun x h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨b', hb', _⟩ := P1.keep x b hb
      rw [hb']; rfl
  have kRQ : ∀ x, (HoonMap.get (unpM sR.g) x).isSome = true → (HoonMap.get (unpM sQ.g) x).isSome = true :=
    fun x h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨b', hb', _⟩ := P0.keep x b hb
      rw [hb']; rfl
  have kQS : ∀ x, (HoonMap.get (unpM sQ.g) x).isSome = true → (HoonMap.get (unpM sS.g) x).isSome = true :=
    fun x h => by
      have hx := unpM_lt hokQ h
      exact SO.isSome (by rw [UM, if_neg (by omega), if_neg (by omega)]; exact h)
  -- the need of the two branches
  have hEL : ∀ v, entries v (mk Sure.bunt [e2] []) = aboutForks v [e2] := fun v => by
    simp [entries, Lazy.fork, Lazy.bond, aboutBonds]
  have entL : ∀ v q, q ∈ entries v (mk Sure.bunt [e2] []) →
      q.o = sQ.g.bo ∨ q.o = sQ.g.bo + 1 ∨ q ∈ entries v nex0.laz ∨ q ∈ entries v nex1.laz :=
    fun v q hq => BF.blocks v q (by rw [hEL] at hq; exact hq)
  have entLb : ∀ v q, q ∈ entries v (mk Sure.bunt [e2] []) → s.g.bo + 3 ≤ q.o ∧ q.o < sQ.g.bo + 2 :=
    fun v q hq => by
      rcases entL v q hq with h | h | h | h
      · omega
      · omega
      · have := lt0 v q h; omega
      · have := lt1 v q h; omega
  have regL : ∀ x ∈ lazyRegs (mk Sure.bunt [e2] []), s.g.re < x ∧ x < sQ.g.re := fun x hx => by
    rcases BF.regs x hx with h | h
    · exact reg0 x h
    · exact reg1 x h
  have apartN : ∀ x ∈ lazyRegs nex0.laz, x ∉ lazyRegs nex1.laz := fun x hx hx' => by
    obtain ⟨a, _⟩ := P0.regs x hx
    obtain ⟨a', b'⟩ := P1.regs x hx'
    rcases a with a | a
    · omega
    · rcases a' with a' | a'
      · have := (F.regs_range (Or.inl a)).2
        have : gF.re ≤ x := a'
        omega
      · exact F.apart01 a a'
  have nc1Q : ∀ x ∈ lazyRegs nex1.laz, HoonMap.get sQ.g.cond x = none := fun x hx => by
    cases e : HoonMap.get sQ.g.cond x with
    | none => rfl
    | some v =>
      rcases P0.cond x v e with h | h
      · rw [P1.ncond x hx] at h; cases h
      · have := (P1.regs x hx).2
        have := h.1
        omega
  -- the tags and the proxies
  obtain ⟨TagOK, hTag⟩ : ∃ TagOK : List Nat → Prop, ∀ t, TagOK t ↔
      (region <:+ t ∨ ∃ q ∈ entries (A 0) laz, HoonMap.get s.g.tags q.o = some t) := ⟨_, fun _ => Iff.rfl⟩
  have hsuf : ∀ {l : List Nat}, (gF.id :: region) <:+ l → region <:+ l := fun h =>
    (List.suffix_cons gF.id region).trans h
  have tagF : ∀ d ∈ L, ∃ t, HoonMap.get gF.tags d.k0 = some t ∧ HoonMap.get gF.tags d.k1 = some t ∧ TagOK t :=
    fun d hd => by
      obtain ⟨t, h1, h2, h3⟩ := F.spun.tags_kid d hd
      obtain ⟨q, hq, hqo⟩ := F.ob_ent hd
      exact ⟨t, h2, h3, (hTag t).2 (Or.inr ⟨q, hq, by rw [hqo, ← htg]; exact h1⟩)⟩
  have tag1 : ∀ q ∈ entries (A 0) nex1.laz, ∃ t, HoonMap.get sR.g.tags q.o = some t ∧ TagOK t := fun q hq => by
    obtain ⟨t, ht, h | ⟨q', hq', h⟩⟩ := P1.ent_tag q hq
    · exact ⟨t, ht, (hTag t).2 (Or.inl (hsuf h))⟩
    · obtain ⟨d, hd, e⟩ := (F.ent1 _).1 ⟨l1, List.mem_singleton.2 rfl, q', hq', rfl⟩
      obtain ⟨t', _, h3, hT⟩ := tagF d hd
      have h' : HoonMap.get gF.tags q'.o = some t := h
      rw [e, h3] at h'
      obtain rfl := Option.some.inj h'
      exact ⟨_, ht, hT⟩
  have tag0 : ∀ q ∈ entries (A 0) nex0.laz, ∃ t, HoonMap.get sQ.g.tags q.o = some t ∧ TagOK t := fun q hq => by
    obtain ⟨t, ht, h | ⟨q', hq', h⟩⟩ := P0.ent_tag q hq
    · exact ⟨t, ht, (hTag t).2 (Or.inl (hsuf h))⟩
    · obtain ⟨d, hd, e⟩ := (F.ent0 _).1 ⟨l0, List.mem_singleton.2 rfl, q', hq', rfl⟩
      obtain ⟨t', h2, _, hT⟩ := tagF d hd
      rw [e, P1.tags d.k0 t' (hk0 d hd).2 h2] at h
      obtain rfl := Option.some.inj h
      exact ⟨_, ht, hT⟩
  have tag1Q : ∀ q ∈ entries (A 0) nex1.laz, ∃ t, HoonMap.get sQ.g.tags q.o = some t ∧ TagOK t := fun q hq => by
    obtain ⟨t, ht, hT⟩ := tag1 q hq
    exact ⟨t, P0.tags q.o t (lt1 _ q hq).2 ht, hT⟩
  have tagS : ∀ q ∈ entries (A 0) (mk Sure.bunt [e2] []), ∃ t, HoonMap.get sS.g.tags q.o = some t ∧ TagOK t :=
    fun q hq => by
      rcases entL (A 0) q hq with ho | ho | h0 | h1
      · exact ⟨gF.id :: region, by rw [tgS, ho, if_neg (by omega), if_pos rfl],
          (hTag _).2 (Or.inl (List.suffix_cons _ _))⟩
      · exact ⟨gF.id :: region, by rw [tgS, ho, if_pos rfl], (hTag _).2 (Or.inl (List.suffix_cons _ _))⟩
      · obtain ⟨t, ht, hT⟩ := tag0 q h0
        have := lt0 _ q h0
        exact ⟨t, by rw [tgS, if_neg (by omega), if_neg (by omega)]; exact ht, hT⟩
      · obtain ⟨t, ht, hT⟩ := tag1Q q h1
        have := lt1 _ q h1
        exact ⟨t, by rw [tgS, if_neg (by omega), if_neg (by omega)]; exact ht, hT⟩
  have condF : ∀ k e, HoonMap.get gF.cond k = some e →
      HoonMap.get s.g.cond k = some e ∨ (s.g.re ≤ k ∧ TagOK e.2) := fun k e h => by
    rcases F.spun.cond_new k e h with h | ⟨d, hd, hp, _, ht⟩
    · exact Or.inl (by rw [← hcm]; exact h)
    · obtain ⟨q, hq, hqo⟩ := F.ob_ent hd
      have := (F.spun.regs d hd d.p (List.mem_cons_self ..)).1
      have := F.re_lt
      exact Or.inr ⟨by omega, (hTag _).2 (Or.inr ⟨q, hq, by rw [hqo, ← htg]; exact ht⟩)⟩
  have cond1 : ∀ k e, HoonMap.get sR.g.cond k = some e →
      HoonMap.get s.g.cond k = some e ∨ (s.g.re ≤ k ∧ TagOK e.2) := fun k e h => by
    rcases P1.cond k e h with h | ⟨hk, h | ⟨q, hq, h⟩⟩
    · exact condF k e h
    · have : gF.re ≤ k := hk
      exact Or.inr ⟨by omega, (hTag _).2 (Or.inl (hsuf h))⟩
    · have : gF.re ≤ k := hk
      obtain ⟨d, hd, e'⟩ := (F.ent1 _).1 ⟨l1, List.mem_singleton.2 rfl, q, hq, rfl⟩
      obtain ⟨t', _, h3, hT⟩ := tagF d hd
      have h' : HoonMap.get gF.tags q.o = some e.2 := h
      rw [e', h3] at h'
      obtain rfl := Option.some.inj h'
      exact Or.inr ⟨by omega, hT⟩
  have condQ : ∀ k e, HoonMap.get sQ.g.cond k = some e →
      HoonMap.get s.g.cond k = some e ∨ (s.g.re ≤ k ∧ TagOK e.2) := fun k e h => by
    rcases P0.cond k e h with h | ⟨hk, h | ⟨q, hq, h⟩⟩
    · exact cond1 k e h
    · exact Or.inr ⟨by omega, (hTag _).2 (Or.inl (hsuf h))⟩
    · obtain ⟨d, hd, e'⟩ := (F.ent0 _).1 ⟨l0, List.mem_singleton.2 rfl, q, hq, rfl⟩
      obtain ⟨t', h2, _, hT⟩ := tagF d hd
      rw [e', P1.tags d.k0 t' (hk0 d hd).2 h2] at h
      obtain rfl := Option.some.inj h
      exact Or.inr ⟨by omega, hT⟩
  have condS : ∀ k e, HoonMap.get sS.g.cond k = some e →
      HoonMap.get s.g.cond k = some e ∨ (s.g.re ≤ k ∧ TagOK e.2) := fun k e h => by
    by_cases hk : k < gF.re
    · rw [SO.cond_out k (fun y d tag hm => absurd (hMd y k _ hm).2 (by omega)), hcM] at h
      exact condQ k e h
    · rcases SO.cond_key hM k with ⟨e', he', e0, h0, htag, _⟩ | ⟨hn, _⟩
      · have ee : e' = e := Option.some.inj (he'.symm.trans h)
        rw [ee] at htag
        rw [hcM] at h0
        rcases condQ k e0 h0 with hs | ⟨_, hT⟩
        · have := (hok.cond k e0 hs).1; omega
        · exact Or.inr ⟨by omega, by rw [htag]; exact hT⟩
      · rw [hn] at h; cases h
  -- the rest of the case
  have hrcQ : HoonMap.get sQ.g.cond s.g.re = none :=
    cond_none_after P1 P0 (r := s.g.re) (by show s.g.re < gF.re; omega) (F.rc_none hok)
  have hrcn : HoonMap.get sS.g.cond s.g.re = none := SO.cond_none hM (by rw [hcM]; exact hrcQ)
  have hby : ∃ b, HoonMap.get (unpM sS.g) sQ.g.bo = some b ∧ b.par = [] := by
    rw [get_unpM, SO.raw_other (x := sQ.g.bo) (by omega) (by omega) (by omega), rawM, if_neg (by omega),
      if_pos rfl]
    exact ⟨_, rfl, rfl⟩
  have hbn : ∃ b, HoonMap.get (unpM sS.g) (sQ.g.bo + 1) = some b ∧ b.par = [] := by
    rw [get_unpM, SO.raw_other (x := sQ.g.bo + 1) (by omega) (by omega) (by omega), rawM, if_pos rfl]
    exact ⟨_, rfl, rfl⟩
  have hLent : ∀ q ∈ entries (A 0) (mk Sure.bunt [e2] []), (HoonMap.get (unpM sS.g) q.o).isSome = true :=
    fun q hq => by
      rcases entL (A 0) q hq with h | h | h | h
      · obtain ⟨b, hb, _⟩ := hby
        rw [h, hb]; rfl
      · obtain ⟨b, hb, _⟩ := hbn
        rw [h, hb]; rfl
      · exact kQS _ (P0.ent q h).2
      · exact kQS _ (kRQ _ (P1.ent q h).2)
  have hLnd : (lazyRegs (mk Sure.bunt [e2] [])).Nodup := by
    rw [BF.regs_all]
    exact List.nodup_append.2 ⟨P0.nodup, P1.nodup, fun a ha b hb e => by
      subst e; exact apartN a ha hb⟩
  have hLnc : ∀ x ∈ lazyRegs (mk Sure.bunt [e2] []), HoonMap.get sS.g.cond x = none := fun x hx => by
    refine SO.cond_none hM ?_
    rw [hcM]
    rcases BF.regs x hx with h | h
    · exact P0.ncond x h
    · exact nc1Q x h
  have hLreg : ∀ x ∈ lazyRegs (mk Sure.bunt [e2] []), x < sS.g.re := fun x hx => by have := regL x hx; omega
  obtain ⟨hok5, G5⟩ := brn_ok hokS s.g.re sQ.g.bo (sQ.g.bo + 1) (by omega) hby hbn hLent hLreg hLnd hLnc
  have FMP : ForkMidPre s gF laz th region n0 n1 sR sQ
      (mk Sure.bunt [((sQ.g.bo, nex0.laz), (sQ.g.bo + 1, nex1.laz))] [], sQ.g.bo, sQ.g.bo + 1) sS
      (mk Sure.bunt [e2] []) sM W :=
    { yes_eq := rfl
      nuh_eq := rfl
      SO := SO
      rb0 := rb0
      rb1 := rb1
      rbj := rbj
      okM := hokM
      okS := hokS
      made := hMd
      rcn := hrcn
      ok5 := hok5
      G5 := G5
      lreg := regL
      lbo := fun q hq => entLb _ q hq
      ltag := fun q hq => by
        obtain ⟨t, ht, hT⟩ := tagS q hq
        exact ⟨t, ht, (hTag t).1 hT⟩ }
  obtain ⟨_, T, ET, TMd⟩ := six_fork_tail env code rp p hp region hokS s.g.re sQ.g.bo (sQ.g.bo + 1) (by omega) hrcn
    hby hbn hLent (fun q hq => by obtain ⟨t, ht, _⟩ := tagS q hq; rw [ht]; rfl)
    hLreg (fun h => by have := regL _ h; omega) hLnd hLnc
    (fun n => pairOK_none n) he' hshut hc (hpre5 W sM hsM FMP) nex s7 hlast hsf7
  have hle7 := T.bo_le
  have hre7 := T.re_le
  -- an old block that holds no entry of the goal's need
  have rawOld : ∀ o, o < s.g.bo → (∀ q ∈ entries (A 0) laz, q.o ≠ o) →
      HoonMap.get sM.g.blocks o = HoonMap.get s.g.blocks o := fun o ho hne => by
    rw [rawM, if_neg (by omega), if_neg (by omega),
      F.raw_after S1' S0' (by omega) (fun d hd => by have := F.kid_range hd; omega),
      F.raw_other (fun d hd => ⟨fun e => by
        obtain ⟨q, hq, hqo⟩ := F.ob_ent hd
        exact hne q hq (hqo.trans e.symm), fun hx => by have := ((F.lab hd).2 o hx).1; omega⟩)]
    have := F.forked.raw o
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    exact this
  have frS : ∀ o, o < s.g.bo → (∀ q ∈ entries (A 0) laz, q.o ≠ o) →
      HoonMap.get (unpM sS.g) o = HoonMap.get (unpM s.g) o := fun o ho hne => by
    rw [SO.unp_other (x := o) (by omega) (by omega) (by omega) (fun b hb r hr y e hm => by
        rw [rawOld o ho hne] at hb
        have := blobRegs_lt hok hb r hr
        have := (hMd y r e hm).2
        omega),
      UM, if_neg (by omega), if_neg (by omega),
      F.unp_after P1 P0 (by omega) (fun d hd => by have := F.kid_range hd; omega)]
    exact F.frame hG o ho hne
  have keepAll : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → (HoonMap.get (unpM sS.g) x).isSome = true :=
    fun x h => kQS x (kRQ x (kFR x (ksF x h)))
  -- the two branches, for the blocks `yes` and `nuh`
  have B : Branches s sQ nex0 nex1 :=
    { ok := hokQ
      bo_le := by omega
      re_le := by omega
      keep := fun o h => kRQ o (kFR o (ksF o h))
      a0 := ha0
      a1 := ha1
      b0 := P0.th_blk
      b1 := by
        obtain ⟨b, hb, hp⟩ := P1.th_blk
        obtain ⟨b', hb', hp'⟩ := P0.keep _ b hb
        exact ⟨b', hb', by rw [hp', hp]⟩
      e0 := fun x hx => ⟨by have := lt0 _ x hx; omega, (P0.ent x hx).2⟩
      e1 := fun x hx => ⟨by have := lt1 _ x hx; omega, kRQ _ (P1.ent x hx).2⟩
      x01 := fun x hx => by
        have := lt1 _ x hx
        rcases P0.th_new with h | h
        · omega
        · rw [h]; show x.o ≠ s.g.bo; omega
      x10 := fun x hx => by
        rcases P1.th_new with h | h
        · have h' : gF.bo ≤ nex1.th.there := h
          rcases ent0 _ x hx with h2 | ⟨d, hd, h2⟩
          · omega
          · have := hk0 d hd; omega
        · rw [h]; show x.o ≠ s.g.bo + 1
          have := lt0 _ x hx; omega
      r0 := fun x hx => by have := reg0 x hx; omega
      r1 := fun x hx => by have := reg1 x hx; omega
      nd0 := P0.nodup
      nd1 := P1.nodup
      apart := apartN
      nc0 := P0.ncond
      nc1 := nc1Q
      tg0 := fun x hx => by obtain ⟨t, ht, _⟩ := tag0 x hx; rw [ht]; rfl
      tg1 := fun x hx => by obtain ⟨t, ht, _⟩ := tag1Q x hx; rw [ht]; rfl }
  refine ⟨⟨T.ok, by omega, by omega, ?frame, ?keep, T.th_args, Or.inl (by have := T.th_new; omega), T.th_blk,
    ?ent, ?regs, T.nodup, T.ncond, ?cond, ?tags, ?enttag⟩, ?run, ?mid, by have := T.th_new; omega⟩
  case mid =>
    exact ⟨W, sM, hsM, FMP, TMd, fun k e h => (T.cond k e h).imp id (fun h => h.1)⟩
  case frame =>
    intro o ho hne
    rw [T.frame o (by omega) (fun q hq e => by have := entLb _ q hq; omega)]
    exact frS o ho hne
  case keep =>
    intro o b hb
    have ho := unpM_lt hok (by rw [hb]; rfl)
    obtain ⟨b1, hb1', hp1⟩ := F.keep hok hG o b hb
    obtain ⟨b2, hb2, hp2⟩ := P1.keep o b1 hb1'
    obtain ⟨b3, hb3, hp3⟩ := P0.keep o b2 hb2
    have hb4 : HoonMap.get (unpM sM.g) o = some b3 := by
      rw [UM, if_neg (by omega), if_neg (by omega)]; exact hb3
    have hpar : ∀ b0, HoonMap.get sM.g.blocks o = some b0 → ∀ r ∈ b0.par, HoonMap.get sM.g.cond r = none :=
      fun b0 hb0 r hr => by
        rw [rawM, if_neg (by omega), if_neg (by omega)] at hb0
        rw [hcM]
        exact hproxQ o b0 hb0 r (List.mem_append_left _ (List.mem_append_left _ hr))
    obtain ⟨b5, hb5, hp5⟩ := SO.keep_other hM (x := o) (by omega) (by omega) (by omega) hpar hb4
    obtain ⟨b6, hb6, hp6⟩ := T.keep o b5 hb5
    exact ⟨b6, hb6, by rw [hp6, hp5, hp3, hp2, hp1]⟩
  case ent =>
    intro x hx
    obtain ⟨a, b⟩ := T.ent x hx
    refine ⟨Or.inl ?_, a⟩
    rcases b with b | ⟨e, he, heo⟩
    · omega
    · have := entLb _ e he; omega
  case regs =>
    intro x hx
    obtain ⟨a, b⟩ := T.regs x hx
    refine ⟨Or.inl ?_, a⟩
    rcases b with b | b | b
    · omega
    · omega
    · have := regL x b; omega
  case cond =>
    intro k e h
    rcases T.cond k e h with h | ⟨hk, h | ⟨q, hq, htag⟩⟩
    · rcases condS k e h with h | ⟨a, b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, (hTag _).1 b⟩
    · exact Or.inr ⟨by omega, Or.inl h⟩
    · obtain ⟨t, ht, hT⟩ := tagS q hq
      rw [ht] at htag
      obtain rfl := Option.some.inj htag
      exact Or.inr ⟨by omega, (hTag _).1 hT⟩
  case tags =>
    intro o t ho h
    refine T.tags o t (by omega) ?_
    rw [tgS, if_neg (by omega), if_neg (by omega)]
    refine P0.tags o t (by omega) (P1.tags o t (by show o < gF.bo; omega) ?_)
    show HoonMap.get gF.tags o = some t
    rw [F.spun.tags_old o (by omega), htg]; exact h
  case enttag =>
    intro x hx
    obtain ⟨t, ht, h | ⟨e, he, heo⟩⟩ := T.ent_tag x hx
    · exact ⟨t, ht, Or.inl h⟩
    · obtain ⟨t', ht', hT⟩ := tagS e he
      have h7 := T.tags e.o t' (by have := entLb _ e he; omega) ht'
      rw [heo, ht] at h7
      obtain rfl := Option.some.inj h7
      exact ⟨_, ht, (hTag _).1 hT⟩
  case run =>
    intro σ w subj rs fuel hW hN hRA hO hFt hR hS
    obtain ⟨hRh, hRt⟩ := List.pairwise_cons.1 hRA
    have hWf : ∀ y ∈ w.frames, y.o < s.g.bo ∧ ∀ r ∈ flattenNeed y.sur.ned, r < s.g.re ∧ r ∉ lazyRegs laz :=
      fun y hy => ⟨(hW.frames y hy).1, fun x hx =>
        ⟨((hW.frames y hy).2 x hx).1, ((hW.frames y hy).2 x hx).2 laz (List.mem_cons_self ..)⟩⟩
    have bF : ∀ x ∈ w.frames, x.o < s.g.bo := fun x hx => (hW.frames x hx).1
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s.g.re := fun l hl => (hN l hl).1
    have htlt : th.there < s.g.bo := by
      obtain ⟨bt, hbt, _⟩ := hG.th_blk; exact unpM_lt hok (by rw [hbt]; rfl)
    obtain ⟨Pp, f, hA, hPs⟩ := hFt
    obtain ⟨⟨_, hAp⟩, ⟨_, hAq⟩, ⟨_, hAr⟩⟩ := annot_six hA rfl
    have hFp : Fits code p subj := ⟨Pp, _, hAp, hPs⟩
    have hFq : Fits code q subj := ⟨Pp, _, hAq, hPs⟩
    have hFr : Fits code r subj := ⟨Pp, _, hAr, hPs⟩
    have hRp : ∀ x ∈ (mk Sure.bunt [e2] [], subj) :: rs, ridesOn env.cod p x.1 x.2 = true := fun x hx => by
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; simp [ridesOn, hasParts, Lazy.sure, fillReq_bunt]
      · exact ridesOn_sub env.cod _ p x.1 x.2 (fun h => (hinted_six env.cod p q r h).1) (hR x hx)
    have hRq : ∀ x ∈ rs, ridesOn env.cod q x.1 x.2 = true := fun x hx =>
      ridesOn_sub env.cod _ q x.1 x.2 (fun h => (hinted_six env.cod p q r h).2.1) (hR x hx)
    have hRr : ∀ x ∈ rs, ridesOn env.cod r x.1 x.2 = true := fun x hx =>
      ridesOn_sub env.cod _ r x.1 x.2 (fun h => (hinted_six env.cod p q r h).2.2) (hR x hx)
    have needs : ∀ (s' : GenSf TM), s.g.re ≤ s'.g.re →
        (∀ o, (HoonMap.get (unpM s.g) o).isSome = true → (HoonMap.get (unpM s'.g) o).isSome = true) →
        NeedsOK s' (rs.map (·.1)) := fun s' hre hk l hl =>
      ⟨fun x hx => by have := (hN l hl).1 x hx; omega, fun y hy => hk _ ((hN l hl).2 y hy)⟩
    have stH : ∀ (c : Noun) k x, HoonMap.get (w.holding s.g.re c).store k = some x → k ≤ s.g.re :=
      fun c k x hk => by
        have hk' : HoonMap.get (HoonMap.put w.store s.g.re (some c)) k = some x := hk
        rw [HoonMap.get_put] at hk'
        by_cases h : k = s.g.re
        · omega
        · rw [if_neg h] at hk'
          have := hW.store k x hk'
          omega
    have hmH : ∀ c : Noun, HoonMap.get (w.holding s.g.re c).store s.g.re = some (some c) := fun c => by
      show HoonMap.get (HoonMap.put w.store s.g.re (some c)) s.g.re = _
      rw [HoonMap.get_put, if_pos rfl]
    have agr : ∀ (c v' : Noun), Run (w.holding s.g.re c) s th (about v' th.there laz ++ riders th.there rs) =
        Run w s th (about v' th.there laz ++ riders th.there rs) := fun c v' =>
      Run_agree hsf hok w (w.holding s.g.re c) rfl rfl rfl rfl
        (Agree.put_right (Agree.refl _ _) s.g.re (some c) (Nat.le_refl _)) th htlt
        (fun r hr => by rw [hG.th_args] at hr; simp at hr) _
    -- the requests of a run from `yes` or `nuh` under the need of the branches and the riders
    have hrqT : ∀ (c : Noun) (t : Nat), (t = sQ.g.bo ∨ t = sQ.g.bo + 1) →
        ∀ q ∈ riders t ((mk Sure.bunt [e2] [], subj) :: rs) ++ (w.holding s.g.re c).frames,
        ((∀ r ∈ flattenNeed q.sur.ned, r < s.g.re) ∧ (q.o < s.g.bo ∨ sQ.g.bo ≤ q.o)) ∨
          q ∈ about subj sQ.g.bo nex0.laz ∨ q ∈ about subj (sQ.g.bo + 1) nex1.laz := by
      intro c t ht q hq
      rw [List.mem_append, riders_cons, List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · rw [about_eq, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inl ⟨fun r hr => by simp [Lazy.sure, Sure.bunt, flattenNeed] at hr,
            Or.inr (by show sQ.g.bo ≤ t; omega)⟩
        · rw [hEL] at hq
          rcases BF.mem subj q hq with h | h | h
          · exact Or.inl ⟨fun r hr => by rw [h.1] at hr; simp [Sure.bunt, flattenNeed] at hr,
              Or.inr (by have := h.2; omega)⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · obtain ⟨ho, r', hr', hreg⟩ := riders_mem hok hN hq
        exact Or.inl ⟨fun x hx => rlt r'.1 (List.mem_map.2 ⟨r', hr', rfl⟩) x (hreg x hx), by omega⟩
      · obtain ⟨hyo, hyr⟩ := hW.frames q hq
        exact Or.inl ⟨fun x hx => (hyr x hx).1, Or.inl hyo⟩
    obtain ⟨cov0, cov1⟩ := BF.covers (by omega) (fun q hq => by have := lt0 _ q hq; omega)
      (fun q hq => by have := lt1 _ q hq; omega) subj
    have memL : ∀ t q, q ∈ aboutForks subj [e2] → ∀ (fr : List Req),
        q ∈ riders t ((mk Sure.bunt [e2] [], subj) :: rs) ++ fr := fun t q hq fr => by
      rw [riders_cons, about_eq, hEL]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hq))
    -- the rest of the case, on the test
    have hWS : WOld w sS (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩ :: mk Sure.bunt [e2] [] :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun y hy => ?_⟩
      obtain ⟨hyo, hyr⟩ := hW.frames y hy
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hyr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; intro hm
        have := mem_regs_this hm
        omega
      · rw [hl]; intro hm
        have := regL x hm
        omega
      · exact hxl l (List.mem_cons_of_mem _ hl)
    have hRAS : RidersApart ((ofSure ⟨Need.this s.g.re, HoonSet.empty⟩, A 0) :: (mk Sure.bunt [e2] [], A 0) ::
        rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have h1 := mem_regs_this hx
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            have := regL x hx'
            omega
          · have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'
            omega,
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have := regL x hx
          have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'
          omega, hRt⟩⟩
    cases fuel with
    | zero => simp [nommF] at hS
    | succ n =>
    have hn6 : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) =
        tbind (nommF libT (A 0) code n w.trace subj p) fun t =>
          match t with
          | Noun.atom 0 => nommF libT (A 0) code n w.trace subj q
          | Noun.atom 1 => nommF libT (A 0) code n w.trace subj r
          | _ => some (Tone.two w.trace) := rfl
    rw [hn6] at hS
    have hSp := tbind_isSome _ _ hS
    have hT := ET w subj rs n hWS (needs sS (by omega) keepAll) hRAS hO hFp hRp hSp
    show RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n6 p q r) with
        | some (Tone.zero v) => K w s (CGoalL.next laz th) v rs
        | x => x)
    rw [hT, hn6]
    cases hpv : nommF libT (A 0) code n w.trace subj p with
    | none => rw [hpv] at hSp; cases hSp
    | some tp =>
      rw [hpv] at hS
      cases tp with
      | zero v =>
        simp only [tbind] at hS ⊢
        by_cases hv0 : v = A 0
        · -- the yes branch: the threading, the block `yes`, (RUN) for `q`, `+fork`
          subst hv0
          have hSq : (nommF libT (A 0) code n w.trace subj q).isSome = true := hS
          rw [if_pos rfl]
          show RunSpec.blur (Run (w.holding s.g.re (A 0)) sS (jmp0 sQ.g.bo)
              (riders sQ.g.bo ((mk Sure.bunt [e2] [], subj) :: rs))) =
            RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
              | some (Tone.zero v) => K w s (CGoalL.next laz th) v rs
              | x => x)
          have t1 : Run (w.holding s.g.re (A 0)) sS (jmp0 sQ.g.bo)
                (riders sQ.g.bo ((mk Sure.bunt [e2] [], subj) :: rs)) =
              Run (w.holding s.g.re (A 0)) sM (jmp0 sQ.g.bo)
                (riders sQ.g.bo ((mk Sure.bunt [e2] [], subj) :: rs)) := by
            rw [Run_softFree _ _ _ _ hsfS, Run_softFree _ _ _ _ hsfM]
            congr 1
            rw [hsM]
            exact F.thread hok hG P1 S1' P0 S0' hproxQ hprox2 hthr' true (A 0)
              (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (fun q hq => (hrqT (A 0) _ (Or.inl rfl) q hq).imp id
                (Or.imp (fun h => ⟨subj, h⟩) (fun h => ⟨subj, h⟩)))
              (fun q hq => by
                obtain ⟨q', hq', h⟩ := cov0 q hq
                exact ⟨q', memL _ q' hq' _, h⟩) _ _ _ (hmH (A 0))
          obtain ⟨yesEq, _⟩ := mid_runs hok B hsM hsfQ BF (w.holding s.g.re (A 0)) subj rs hN bF hRt
          have hWq : WOld ({ w.holding s.g.re (A 0) with
              frames := entries subj nex1.laz ++ (w.holding s.g.re (A 0)).frames } : World σ) sR
              (l0 :: rs.map (·.1)) := by
            refine ⟨fun k x hk => by have := stH (A 0) k x hk; omega, fun y hy => ?_⟩
            have hy' : y ∈ entries subj nex1.laz ++ w.frames := hy
            rw [List.mem_append] at hy'
            rcases hy' with hy' | hy'
            · obtain ⟨y', hy1, _, hs⟩ := entries_o hy'
              refine ⟨(lt1 _ y hy').2, fun x hx => ?_⟩
              have hxr : x ∈ lazyRegs nex1.laz := mem_lazyRegs.2 (Or.inr ⟨y', hy1, by rw [hs]; exact hx⟩)
              obtain ⟨a, b⟩ := P1.regs x hxr
              refine ⟨b, fun l hl hmem => ?_⟩
              rw [List.mem_cons] at hl
              rcases hl with rfl | hl
              · rcases a with a | a
                · have := (F.regs_range (Or.inl hmem)).2
                  have : gF.re ≤ x := a
                  omega
                · exact F.apart01 hmem a
              · have := (hN l hl).1 x hmem
                have := (reg1 x hxr).1
                omega
            · obtain ⟨hyo, hyr⟩ := hW.frames y hy'
              refine ⟨by omega, fun x hx => ⟨by have := (hyr x hx).1; omega, fun l hl hmem => ?_⟩⟩
              rw [List.mem_cons] at hl
              rcases hl with rfl | hl
              · have := (F.regs_range (Or.inl hmem)).1
                have := (hyr x hx).1
                omega
              · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
          have hqE : RunSpec.blur (RunNex { w.holding s.g.re (A 0) with
                frames := entries subj nex1.laz ++ (w.holding s.g.re (A 0)).frames } sQ nex0 subj
                (riders nex0.th.there rs)) =
              RunSpec.blur (match nommF libT (A 0) code n w.trace subj q with
                | some (Tone.zero v) => K { w.holding s.g.re (A 0) with
                    frames := entries subj nex1.laz ++ (w.holding s.g.re (A 0)).frames } sR
                    (CGoalL.next l0 (jmp0 s.g.bo)) v rs
                | x => x) :=
            E0 _ subj rs n hWq (needs sR (by omega) (fun o h => kFR o (ksF o h)))
              (List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
                have := (F.regs_range (Or.inl hx)).1
                have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'
                omega, hRt⟩) hO hFq hRq hSq
          rw [t1, yesEq, hqE]
          cases nommF libT (A 0) code n w.trace subj q with
          | none => rfl
          | some tq =>
            cases tq with
            | zero v' =>
              have J := F.run0 hsf hok hG hsfR (fun o ho hn => P1.frame o ho hn) (w.holding s.g.re (A 0))
                (entries subj nex1.laz)
                (fun y hy => by
                  obtain ⟨y', hy1, ho, _⟩ := entries_o hy
                  have := (P1.ent y' hy1).1
                  rw [ho] at this
                  exact this)
                v' rs hWf hN hRA (hmH (A 0))
              exact congrArg RunSpec.blur (J.trans (agr (A 0) v'))
            | _ => rfl
        · by_cases hv1 : v = A 1
          · -- the no branch: the threading, the block `nuh`, the yes branch unseen, (RUN) for `r`, `+fork`
            subst hv1
            have hSr : (nommF libT (A 0) code n w.trace subj r).isSome = true := hS
            rw [if_neg hv0, if_pos rfl]
            show RunSpec.blur (Run (w.holding s.g.re (A 1)) sS (jmp0 (sQ.g.bo + 1))
                (riders (sQ.g.bo + 1) ((mk Sure.bunt [e2] [], subj) :: rs))) =
              RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
                | some (Tone.zero v) => K w s (CGoalL.next laz th) v rs
                | x => x)
            have t1 : Run (w.holding s.g.re (A 1)) sS (jmp0 (sQ.g.bo + 1))
                  (riders (sQ.g.bo + 1) ((mk Sure.bunt [e2] [], subj) :: rs)) =
                Run (w.holding s.g.re (A 1)) sM (jmp0 (sQ.g.bo + 1))
                  (riders (sQ.g.bo + 1) ((mk Sure.bunt [e2] [], subj) :: rs)) := by
              rw [Run_softFree _ _ _ _ hsfS, Run_softFree _ _ _ _ hsfM]
              congr 1
              rw [hsM]
              exact F.thread hok hG P1 S1' P0 S0' hproxQ hprox2 hthr' false (A 1)
                (Or.inr ⟨rfl, hv0, rfl, rfl, rfl, rfl⟩)
                (fun q hq => (hrqT (A 1) _ (Or.inr rfl) q hq).imp id
                  (fun h => h.elim (fun h => Or.inr ⟨subj, h⟩) (fun h => Or.inl ⟨subj, h⟩)))
                (fun q hq => by
                  obtain ⟨q', hq', h⟩ := cov1 q hq
                  exact ⟨q', memL _ q' hq' _, h⟩) _ _ _ (hmH (A 1))
            obtain ⟨_, nuhEq⟩ := mid_runs hok B hsM hsfQ BF (w.holding s.g.re (A 1)) subj rs hN bF hRt
            have over : RunNex { w.holding s.g.re (A 1) with
                  frames := entries subj nex0.laz ++ (w.holding s.g.re (A 1)).frames } sQ nex1 subj
                  (riders nex1.th.there rs) =
                RunNex (w.holding s.g.re (A 1)) sR nex1 subj (riders nex1.th.there rs) :=
              F.run_over hok hG P1 S1' P0 hproxR hsfR hsfQ (A 1) hv0 (w.holding s.g.re (A 1)) (hmH (A 1))
                (entries subj nex0.laz)
                (fun y hy => by
                  rcases ent0 _ y hy with h | h
                  · exact Or.inl h.1
                  · exact Or.inr h)
                (about subj nex1.th.there nex1.laz ++ riders nex1.th.there rs)
                (fun y hy hx => by
                  rw [List.mem_append, List.mem_append] at hy
                  rcases hy with (hy | hy) | hy
                  · have := (reg1 _ (about_regs hy _ hx)).1
                    omega
                  · obtain ⟨_, r', hr', hreg⟩ := riders_mem hok hN hy
                    have := rlt r'.1 (List.mem_map.2 ⟨r', hr', rfl⟩) _ (hreg _ hx)
                    omega
                  · have := ((hW.frames y hy).2 _ hx).1
                    omega)
                nex1.th ht1
                (fun d hd => by
                  have := hk0 d hd
                  rcases P1.th_new with h | h
                  · have h' : gF.bo ≤ nex1.th.there := h
                    omega
                  · have h' : nex1.th.there = s.g.bo + 1 := h
                    omega)
            have hWr : WOld (w.holding s.g.re (A 1)) (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM)
                (l1 :: rs.map (·.1)) := by
              refine ⟨fun k x hk => by have := stH (A 1) k x hk; show k < gF.re; omega, fun y hy => ?_⟩
              obtain ⟨hyo, hyr⟩ := hW.frames y hy
              refine ⟨by show y.o < gF.bo; omega, fun x hx =>
                ⟨by have := (hyr x hx).1; show x < gF.re; omega, fun l hl hmem => ?_⟩⟩
              rw [List.mem_cons] at hl
              rcases hl with rfl | hl
              · have := (F.regs_range (Or.inr hmem)).1
                have := (hyr x hx).1
                omega
              · exact (hyr x hx).2 l (List.mem_cons_of_mem _ hl) hmem
            have hrE : RunSpec.blur (RunNex (w.holding s.g.re (A 1)) sR nex1 subj (riders nex1.th.there rs)) =
                RunSpec.blur (match nommF libT (A 0) code n w.trace subj r with
                  | some (Tone.zero v) => K (w.holding s.g.re (A 1)) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩
                      (CGoalL.next l1 (jmp0 (s.g.bo + 1))) v rs
                  | x => x) :=
              E1 _ subj rs n hWr (needs _ (by show s.g.re ≤ gF.re; omega) ksF)
                (List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
                  have := (F.regs_range (Or.inr hx)).1
                  have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'
                  omega, hRt⟩) hO hFr hRr hSr
            rw [t1, nuhEq, over, hrE]
            cases nommF libT (A 0) code n w.trace subj r with
            | none => rfl
            | some tq =>
              cases tq with
              | zero v' =>
                have J : Run (w.holding s.g.re (A 1)) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩
                    (jmp0 (s.g.bo + 1)) (about v' (s.g.bo + 1) l1 ++ riders (s.g.bo + 1) rs) =
                    Run (w.holding s.g.re (A 1)) s th (about v' th.there laz ++ riders th.there rs) :=
                  F.run1 hsf hok hG hsfI (fun _ _ _ => rfl) (w.holding s.g.re (A 1)) []
                    (fun y hy => by cases hy) v' rs hWf hN hRA (A 1) hv0 (hmH (A 1))
                exact congrArg RunSpec.blur (J.trans (agr (A 1) v'))
              | _ => rfl
          · rw [if_neg hv0, if_neg hv1]
            cases v with
            | cell a b => rfl
            | atom a =>
              cases a with
              | zero => exact absurd rfl hv0
              | succ a =>
                cases a with
                | zero => exact absurd rfl hv1
                | succ a => rfl
      | _ => rfl

end Formalization.SkaModel.RunSpec
