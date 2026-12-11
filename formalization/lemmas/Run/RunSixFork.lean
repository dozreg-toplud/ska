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

/-- **The law of `+lazy-shut`** (Hoon line 5037), in a state with no soft call open, at a block `o` without
parameters, for a need that is a goal of the state at `o`. -/
theorem shut_law {s s' : GenSf TM} {o : Nat} {laz laz' : Lazy LS}
    (h : liftS (lazyShut o laz) s = some (laz', s')) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz (jmp0 o)) : ShutPost s s' o laz laz' := by
  unfold lazyShut at h
  by_cases hbig : (!(lazyBig (softLess noSoft laz))) = true
  · rw [if_pos hbig] at h
    have h' : some (laz, s) = some (laz', s') := h
    cases h'
    exact ⟨hok, rfl, rfl, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun x b hb => ⟨[], hb⟩, fun k e h => Or.inl h,
      Or.inl rfl, fun _ _ _ _ _ _ => rfl⟩
  · rw [if_neg hbig, liftS_bind] at h
    obtain ⟨r, s2, hk, h⟩ := bind_some h
    simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨gb, hk0, rfl⟩ := liftS_some hk
    obtain ⟨KP, KR⟩ := kern_law s o laz r gb hk0 hsf hok hG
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
          | x => x)) := by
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
  obtain ⟨PC, EC⟩ := hpm hsf6 SP.ok GC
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
      keys := fun q hq e he => by
        have a := entC q hq
        have b := unpM_lt hokS (hLent e (L'ent e he))
        omega
      pair := L'pair _ }
  have Lc := copy_law hlast hsf6 PC.ok CP
  have hb7 := Lc.bo_le
  have hr7 := Lc.re_le
  have tagS6 : ∀ x t, x < sS.g.bo → HoonMap.get sS.g.tags x = some t → HoonMap.get s6.g.tags x = some t :=
    fun x t hx h => PC.tags x t (by omega) (by rw [tag5]; exact h)
  refine ⟨hsfS, ⟨Lc.ok, by omega, by omega, ?frame, ?keep, Lc.th_args, by have := Lc.th_new; omega, Lc.th_blk,
    ?ent, ?regs, Lc.nodup, Lc.ncond, ?cond, ?tags, ?enttag⟩, ?run⟩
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

end Formalization.SkaModel.RunSpec
